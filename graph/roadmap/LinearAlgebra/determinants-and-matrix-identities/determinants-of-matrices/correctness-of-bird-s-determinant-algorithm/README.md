# Correctness of Bird's determinant algorithm

If an array over a commutative ring has exactly $n^2$ entries, Bird's algorithm applied to that array at size $n$ equals the determinant of the $n$-by-$n$ matrix formed by reading it in row-major order.

## Idea

The equality relates two different representations of the same input. The size condition ensures that splitting the array into rows neither loses nor invents an entry.

## Statements

- [The array result equals the matrix determinant](the-array-result-equals-the-matrix-determinant.md)
