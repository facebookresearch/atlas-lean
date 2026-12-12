# Associated primes of a principal ideal in a normal domain have height one

Let `R` be a
noetherian integrally closed domain and `a ∈ R` nonzero. Every associated prime `P` of the
`R`-module `R / (a)` has height one.

This is the step behind the fact that a noetherian normal domain is the intersection of its
localizations at the primes of height one. The proof is the determinant trick: with `P` the
annihilator of the class of `c`, the element `c / a` of the fraction field maps the maximal ideal
of `R_P` into `R_P` but does not lie in `R_P`; it cannot map that maximal ideal into itself, since
it would then be integral over `R_P`, so the maximal ideal of `R_P` is principal.

## Sources

- B. Conrad, "Minimal models for elliptic curves", notes, version of 21 November 2015, Theorem 2.6 and its proof, p. 3 ("any normal noetherian domain is the intersection of its localizations at height 1 primes").
