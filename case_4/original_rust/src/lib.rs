pub fn matmul(a: &[i32], b: &[i32], rows: usize, inner: usize, cols: usize) -> Vec<i32> {
    let mut c = zero_matrix(rows * cols);
    let mut i: usize = 0;

    while i < rows {
        let mut j: usize = 0;
        while j < cols {
            let mut sum: i32 = 0;
            let mut k: usize = 0;
            while k < inner {
                sum += a[i * inner + k] * b[k * cols + j];
                k += 1;
            }
            c[i * cols + j] = sum;
            j += 1;
        }
        i += 1;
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
