pub fn matmul(a: &[i32], b: &[i32], rows: usize, inner: usize, cols: usize) -> Vec<i32> {
    let mut c = zero_matrix(rows * cols);
    let block: usize = 256;
    let mut ii: usize = 0;

    while ii < rows {
        let i_end = min_usize(ii + block, rows);
        let mut kk: usize = 0;

        while kk < inner {
            let k_end = min_usize(kk + block, inner);
            let mut jj: usize = 0;

            while jj < cols {
                let j_end = min_usize(jj + block, cols);
                let mut i: usize = ii;

                while i < i_end {
                    let a_row = i * inner;
                    let c_row = i * cols;
                    let mut k: usize = kk;
                    while k < k_end {
                        let a_value = a[a_row + k];
                        let b_row = k * cols;
                        let mut j: usize = jj;
                        while j < j_end {
                            c[c_row + j] += a_value * b[b_row + j];
                            j += 1;
                        }
                        k += 1;
                    }
                    i += 1;
                }

                jj += block;
            }

            kk += block;
        }

        ii += block;
    }

    c
}

fn zero_matrix(len: usize) -> Vec<i32> {
    let mut values = Vec::new();
    let mut i: usize = 0;

    while i < len {
        values.push(0);
        i += 1;
    }

    values
}

fn min_usize(a: usize, b: usize) -> usize {
    if a < b {
        a
    } else {
        b
    }
}

#[cfg(test)]
mod tests {
    use super::matmul;

    #[test]
    fn multiplies_small_rectangular_matrices() {
        let a = vec![1, 2, 3, 4, 5, 6];
        let b = vec![7, 8, 9, 10, 11, 12];

        assert_eq!(matmul(&a, &b, 2, 3, 2), vec![58, 64, 139, 154]);
    }
}
