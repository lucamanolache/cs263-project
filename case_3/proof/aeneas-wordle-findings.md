# Aeneas Wordle Translation Findings

## Local Aeneas Version

The project currently pins Aeneas through `flake.lock`:

- Aeneas revision: `1180be60c7a0e642cb442bfe90fe5cd8c1bb853f`
- Commit date: `2026-03-29T10:25:04Z`
- Commit message: `Update the skill files (#889)`
- Local command: `nix develop -c aeneas -version`
- Local output: `aeneas unknown`

Upstream GitHub `main` at the time of checking:

- Aeneas revision: `a2fcf1923d16684cec638f5503da11acd0ef002d`
- Commit date: `2026-04-27T12:33:37Z`
- Commit message: `Merge pull request #959 from N1ark/charon-1102`

So the local pin is about 29 days behind upstream `main`.

## What Worked

Both Wordle crates pass normal Rust type checking:

```sh
nix develop -c cargo check -p wordle_solver
nix develop -c cargo check -p wordle_solver_faster
```

Library-only Charon extraction produced `.llbc` files:

```sh
nix develop -c charon cargo --preset aeneas \
  --dest-file /Users/luca/code/personal/263/rust-programs/wordle_solver/wordle_solver.llbc \
  -- --lib

nix develop -c charon cargo --preset aeneas \
  --dest-file /Users/luca/code/personal/263/rust-programs/wordle_solver_faster/wordle_solver_faster.llbc \
  -- --lib
```

Aeneas then generated partial Lean files:

- `lean-verify/LeanVerify/WordleSolver.lean`
- `lean-verify/LeanVerify/WordleSolverFaster.lean`

## What Failed

The generated Lean files are partial and do not build:

```sh
nix develop -c lake build LeanVerify.WordleSolver
nix develop -c lake build LeanVerify.WordleSolverFaster
```

Both builds fail with generated Lean type errors.

The failures are not primarily about unsafe Rust, concurrency, or nested loop control flow. They are about unsupported or incomplete modeling of richer safe Rust features:

- `String`
- `Vec<String>`
- `HashMap`
- iterator adapters such as `map`, `filter`, `collect`, `cloned`, `copied`, `position`, and `max_by`
- closures
- `f64` / generated `F64`
- derived trait machinery such as `Debug`, `Clone`, `Ord`, and default trait methods

## Why These Features Matter

Aeneas is not just compiling Rust. It translates Rust into a pure model that Lean can reason about. For simple numeric code, the translation is direct. For code like:

```rust
candidates
    .iter()
    .filter(|candidate| score_guess_against_answer(guess, candidate) == pattern)
    .cloned()
    .collect()
```

Aeneas has to model:

- vector allocation and ownership
- string contents and string APIs
- slice and iterator lifetimes
- closure captures
- lazy iterator adapters
- cloning heap-owned strings
- collecting into a new vector

This is safe Rust, but it is a large amount of standard library machinery.

`HashMap` adds more complexity: hashing, buckets, entries, mutation, allocation, and implementation-specific layout. For Wordle letter counts, a fixed `[u8; 26]` is much easier to verify than `HashMap<u8, usize>`.

`f64` is also unsupported in the current Aeneas path. If IEEE semantics are irrelevant, a project can intentionally model `f32`/`f64` as idealized real numbers in Lean, but that should be stated as an assumption. This proves equivalence under the ideal arithmetic model, not under actual Rust IEEE floating-point behavior.

## Relevant Upstream Evidence

These are known issues or active development areas upstream:

- Aeneas issue #828: floats are unsupported.
  - https://github.com/AeneasVerif/aeneas/issues/828
- Aeneas issue #838: string APIs and `collect` can fail translation.
  - https://github.com/AeneasVerif/aeneas/issues/838
- Aeneas PR #947: draft work to add many standard library models, including `Vec`, iterator `map`, and `collect`.
  - https://github.com/AeneasVerif/aeneas/pull/947
- Aeneas PR #956: work on Lean backend trait defaults, related to generated trait errors.
  - https://github.com/AeneasVerif/aeneas/pull/956
- Aeneas README says it supports a subset of safe Rust.
  - https://github.com/AeneasVerif/aeneas/blob/main/README.md#targeted-subset-and-current-limitations

## Practical Workaround Pattern

The usual workaround is not to make Aeneas verify all Rust stdlib internals. Instead:

1. Extract a small verification-oriented core.
2. Avoid unsupported stdlib-heavy constructs in that core.
3. Use fixed-size arrays, explicit loops, and simple scalar types.
4. Mark unsupported functions/types opaque or external.
5. Provide Lean models/axioms for the unsupported boundary.

Aeneas' Lean workflow supports generated files such as `Funs.lean` and `Types.lean`, with hand-written external models in files such as `FunsExternal.lean` and `TypesExternal.lean` when using split extraction.

For this project, the likely shape is:

- Verify core Wordle scoring over `[u8; 5]` and `[Mark; 5]`.
- Prefer `[u8; 26]` frequency counts over `HashMap`.
- Keep `String`, `Vec<String>`, parsing, CLI, benchmarking, and display outside the verified core.
- Hide entropy/floating-point ranking behind an opaque boundary if ideal Real arithmetic is acceptable.

For idealized floating-point, the Lean model could assert that floats map to reals:

```lean
axiom Float64 : Type
axiom Float64.toReal : Float64 -> Real
axiom Float64.add_spec :
  Float64.toReal (add x y) = Float64.toReal x + Float64.toReal y
```

This is a deliberate abstraction. It is useful for proving equivalence of the algorithms under ideal arithmetic, but it is not a proof of IEEE `f64` behavior.
