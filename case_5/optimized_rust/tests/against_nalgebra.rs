use nalgebra::DMatrix;
use symm::{symm, symm_new, Side};

#[test]
fn left_side_matches_nalgebra() {
    let m = 4;
    let n = 3;
    let a = make_symmetric_matrix(m);
    let b = make_matrix(m, n, 13);

    let actual = symm_new(Side::Left, m, n, 1, &a, &b);
    let expected = matrix_to_vec(&(row_major_matrix(&a, m, m) * row_major_matrix(&b, m, n)));

    assert_eq!(actual, expected);
}

#[test]
fn left_side_matches_nalgebra_with_alpha_and_beta() {
    let m = 5;
    let n = 2;
    let alpha = 3;
    let beta = -2;
    let a = make_symmetric_matrix(m);
    let b = make_matrix(m, n, 3);
    let mut actual = make_matrix(m, n, 21);
    let initial_c = actual.clone();

    symm(Side::Left, m, n, alpha, &a, &b, beta, &mut actual);

    let expected_matrix = alpha * (row_major_matrix(&a, m, m) * row_major_matrix(&b, m, n))
        + beta * row_major_matrix(&initial_c, m, n);
    let expected = matrix_to_vec(&expected_matrix);

    assert_eq!(actual, expected);
}

#[test]
fn right_side_matches_nalgebra() {
    let m = 3;
    let n = 4;
    let a = make_symmetric_matrix(n);
    let b = make_matrix(m, n, 8);

    let actual = symm_new(Side::Right, m, n, 1, &a, &b);
    let expected = matrix_to_vec(&(row_major_matrix(&b, m, n) * row_major_matrix(&a, n, n)));

    assert_eq!(actual, expected);
}

#[test]
fn right_side_matches_nalgebra_with_alpha_and_beta() {
    let m = 2;
    let n = 5;
    let alpha = -2;
    let beta = 3;
    let a = make_symmetric_matrix(n);
    let b = make_matrix(m, n, 5);
    let mut actual = make_matrix(m, n, 34);
    let initial_c = actual.clone();

    symm(Side::Right, m, n, alpha, &a, &b, beta, &mut actual);

    let expected_matrix = alpha * (row_major_matrix(&b, m, n) * row_major_matrix(&a, n, n))
        + beta * row_major_matrix(&initial_c, m, n);
    let expected = matrix_to_vec(&expected_matrix);

    assert_eq!(actual, expected);
}

#[test]
#[ignore = "performance benchmark; run with cargo test -p symm --release --test against_nalgebra -- --ignored --nocapture"]
fn benchmark_naive_symm_against_nalgebra() {
    use std::hint::black_box;
    use std::time::Instant;

    let size = 160;
    let runs = 3;
    let a = make_symmetric_matrix(size);
    let b = make_matrix(size, size, 11);
    let matrix_a = row_major_matrix(&a, size, size);
    let matrix_b = row_major_matrix(&b, size, size);

    let start = Instant::now();
    for _ in 0..runs {
        black_box(symm_new(Side::Left, size, size, 1, &a, &b));
    }
    let ours = start.elapsed();

    let start = Instant::now();
    for _ in 0..runs {
        black_box(&matrix_a * &matrix_b);
    }
    let nalgebra = start.elapsed();

    println!("naive symm total: {ours:?}, average: {:?}", ours / runs);
    println!(
        "nalgebra total: {nalgebra:?}, average: {:?}",
        nalgebra / runs
    );
}

fn make_symmetric_matrix(dim: usize) -> Vec<i32> {
    let mut values = vec![0; dim * dim];
    let mut row = 0;

    while row < dim {
        let mut col = row;
        while col < dim {
            let value = ((row * 17 + col * 31 + 7) % 23) as i32 - 11;
            values[row * dim + col] = value;
            values[col * dim + row] = value;
            col += 1;
        }
        row += 1;
    }

    values
}

fn make_matrix(rows: usize, cols: usize, seed: i32) -> Vec<i32> {
    let mut values = Vec::with_capacity(rows * cols);
    let mut i = 0;

    while i < rows * cols {
        values.push(((i as i32 + seed * 19) % 29) - 14);
        i += 1;
    }

    values
}

fn row_major_matrix(values: &[i32], rows: usize, cols: usize) -> DMatrix<i32> {
    DMatrix::from_fn(rows, cols, |row, col| values[row * cols + col])
}

fn matrix_to_vec(matrix: &DMatrix<i32>) -> Vec<i32> {
    let mut values = Vec::with_capacity(matrix.nrows() * matrix.ncols());
    let mut row = 0;

    while row < matrix.nrows() {
        let mut col = 0;
        while col < matrix.ncols() {
            values.push(matrix[(row, col)]);
            col += 1;
        }
        row += 1;
    }

    values
}
