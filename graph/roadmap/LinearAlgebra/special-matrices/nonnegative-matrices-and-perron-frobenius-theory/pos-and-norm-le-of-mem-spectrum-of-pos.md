# The eigenvalue of a positive eigenvector is the Perron root

Let `A` be a real square
matrix with positive entries on a nonempty finite index type, and `w` a vector with positive
entries such that `A w = r w`. Then `r > 0`, and every complex eigenvalue `μ` of `A` (a point of
the spectrum of its complexification) has `‖μ‖ ≤ r`.

## Sources

- derived here from `Matrix.IsIrreducible.perron_frobenius`, whose positive eigenvector has the eigenvalue `r` by `eigenvalue_eq_and_exists_pos_smul_of_pos`.
