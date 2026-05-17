#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Side {
    Left,
    Right,
}

pub fn symm(
    side: Side,
    m: usize,
    n: usize,
    alpha: i32,
    a: &[i32],
    b: &[i32],
    beta: i32,
    c: &mut [i32],
) {
    let a_dim = match side {
        Side::Left => m,
        Side::Right => n,
    };

    assert_eq!(a.len(), a_dim * a_dim, "A must be square");
    assert_eq!(b.len(), m * n, "B must be m by n");
    assert_eq!(c.len(), m * n, "C must be m by n");
    assert_sym(a, a_dim);

    let mut i = 0;
    while i < m {
        let mut j = 0;
        while j < n {
            let mut sum = 0;

            match side {
                Side::Left => {
                    let mut k = 0;
                    while k < m {
                        sum += a[i * a_dim + k] * b[k * n + j];
                        k += 1;
                    }
                }
                Side::Right => {
                    let mut k = 0;
                    while k < n {
                        sum += b[i * n + k] * a[k * a_dim + j];
                        k += 1;
                    }
                }
            }

            let index = i * n + j;
            c[index] = alpha * sum + beta * c[index];
            j += 1;
        }
        i += 1;
    }
}

pub fn symm_new(side: Side, m: usize, n: usize, alpha: i32, a: &[i32], b: &[i32]) -> Vec<i32> {
    let mut c = vec![0; m * n];
    symm(side, m, n, alpha, a, b, 0, &mut c);
    c
}

pub fn assert_sym(a: &[i32], dim: usize) {
    assert_eq!(a.len(), dim * dim, "A must be square");

    let mut row = 0;
    while row < dim {
        let mut col = row + 1;
        while col < dim {
            assert_eq!(
                a[row * dim + col],
                a[col * dim + row],
                "A must be symmetric at ({row}, {col}) and ({col}, {row})"
            );
            col += 1;
        }
        row += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::{assert_sym, symm, symm_new, Side};

    #[test]
    fn multiplies_symmetric_matrix_on_left() {
        let a = vec![2, -1, 4, -1, 3, 5, 4, 5, -2];
        let b = vec![1, 2, -3, 4, 5, -6];

        assert_eq!(
            symm_new(Side::Left, 3, 2, 1, &a, &b),
            vec![25, -24, 15, -20, -21, 40],
        );
    }

    #[test]
    fn multiplies_symmetric_matrix_on_right() {
        let a = vec![2, -1, 4, -1, 3, 5, 4, 5, -2];
        let b = vec![1, 2, -3, 4, -5, 6];

        assert_eq!(
            symm_new(Side::Right, 2, 3, 1, &a, &b),
            vec![-12, -10, 20, 37, 11, -21],
        );
    }

    #[test]
    fn applies_alpha_and_beta_to_existing_c() {
        let a = vec![2, 1, 1, 3];
        let b = vec![4, 5, 6, 7];
        let mut c = vec![10, 20, 30, 40];

        symm(Side::Left, 2, 2, 2, &a, &b, 1, &mut c);

        assert_eq!(c, vec![38, 54, 74, 92]);
    }

    #[test]
    fn assert_sym_accepts_symmetric_matrix() {
        assert_sym(&[1, 2, 3, 2, 4, 5, 3, 5, 6], 3);
    }

    #[test]
    #[should_panic(expected = "A must be symmetric")]
    fn assert_sym_rejects_asymmetric_matrix() {
        assert_sym(&[1, 2, 3, 9], 2);
    }
}
