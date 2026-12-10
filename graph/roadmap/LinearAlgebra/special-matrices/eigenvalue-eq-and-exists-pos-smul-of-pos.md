# Nonnegative eigenvectors of a positive matrix

Let `A` be a real square matrix with
positive entries on a finite index type, and `w` a vector with positive entries such that
`A w = r w`. If `u` is a nonzero vector with nonnegative entries and `A u = μ u`, then `μ = r` and
`u = c w` for some `c > 0`.

## Sources

- derived here: a positive left eigenvector of `A`, from `IsSupportIrreducible.exists_perron`, has a positive dot product with `u` and with `w`, so `μ` and `r` are both its eigenvalue (`eigenvalue_eq_of_dotProduct_ne_zero`), and `IsSupportIrreducible.eq_smul_of_mulVec_eq_smul` makes `u` a multiple of `w`.
