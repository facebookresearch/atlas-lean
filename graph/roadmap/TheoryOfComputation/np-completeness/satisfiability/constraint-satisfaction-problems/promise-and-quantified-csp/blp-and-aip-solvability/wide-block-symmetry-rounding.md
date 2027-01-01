# Wide block-symmetric polymorphisms suffice for BLP+AIP

Let $\mathbb A\to\mathbb B$ be a finite promise template. Suppose that for every positive integer $t$ there is a polymorphism of the template with block-symmetry width at least $t$. Then BLP+AIP solves the decision problem $\mathrm{PCSP}(\mathbb A,\mathbb B)$: it accepts every finite instance that maps homomorphically to $\mathbb A$, and every finite instance it accepts maps homomorphically to $\mathbb B$.

## Depends on

- [Block-symmetry width of an operation](block-symmetry-width.md)
- [Relaxation algorithms and the templates they solve](relaxation-solvability.md)
- [The polymorphism minion Pol(A,B) of a promise template](../polymorphism-minion-of-a-promise-template.md)

## Proof depends on

- [The basic integer program for a homomorphism](basic-integer-program.md)
- [Compatible weights give nonnegative integer multiplicities](compatible-pair-integer-counts.md)

## Sources

- J. Brakensiek, V. Guruswami, M. Wrochna and S. Živný, “The Power of the Combined Basic Linear Programming and Affine Relaxation for Promise Constraint Satisfaction Problems,” SIAM Journal on Computing 49(6), 2020, doi:10.1137/20M1312745, Theorem 4.1, pp. 1239–1240.
