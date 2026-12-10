# Free and prime-power parts of a finitely generated PID module

Let $R$ be a principal ideal domain and $M$ a finitely generated $R$-module. There exist a nonnegative integer $n$, a finite index set $I$, irreducibles $p_i\in R$, and nonnegative integers $e_i$ such that there is an $R$-linear isomorphism

$$
M\;\cong\; R^n\times\bigoplus_{i\in I}R/(p_i^{e_i}).
$$

The primes need not be distinct. An exponent may be zero, in which case its quotient is zero; the index set may also be empty. The formula specifies an isomorphism, not a distinguished free complement in $M$.

## Sources

- K. Conrad, [*Modules over a PID*](https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf), PDF of 11 November 2026, Theorem 4.1, p. 11, for the free and cyclic torsion decomposition, and Example 5.32, p. 23, for prime-power factors of a nonzero torsion module. The latter uses positive exponents; the declaration permits zero exponents as well.
- Pinned Mathlib: [Module.equiv_free_prod_directSum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/PID.lean#L255 "Module.equiv_free_prod_directSum").
