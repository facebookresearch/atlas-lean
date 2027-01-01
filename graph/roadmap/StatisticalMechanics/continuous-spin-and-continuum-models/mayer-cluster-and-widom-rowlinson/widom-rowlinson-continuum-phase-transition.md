# Demixing of the planar Widom–Rowlinson gas

Consider two species of point particles in $\mathbb R^2$ with the same
activity $z>0$. Only unlike particles interact: their distance must be at
least $R>0$.

For each $R$ there is a finite $z_0(R)>0$ such that for every $z>z_0(R)$
there exist two distinct translation-invariant infinite-volume Gibbs measures
$\mu_z^A$ and $\mu_z^B$. Interchanging $A$ and $B$ carries one measure to
the other. Their mean particle counts per unit area satisfy

$$
\rho_A(\mu_z^A)>\rho_B(\mu_z^A),\qquad
\rho_B(\mu_z^B)>\rho_A(\mu_z^B).
$$

## Remarks

The source's claims beyond the statement above.

In the original Peierls argument, Ruelle uses the
[occupied and shaded cell bounds](ruelle-occupied-cells.md) to rule out a single pure phase (*Physical
Review Letters* **27** (1971), p. 1041, right column). Those observables
count cells, not particles. Georgii's survey (§4.1, pp. 16–17, (20) and
Theorem 4.3) gives the particle-density formulation via the wired model.

## Depends on

- [Widom–Rowlinson Gibbs measures](widom-rowlinson-gibbs-measures.md): continuum specification, translations and densities.

## Proof depends on

- [Species excess](widom-rowlinson-species-excess.md): identity for mean particle counts in a unit square.
- [Uniform lower bound on exterior connections](widom-rowlinson-wired-lower-bound.md): positivity independent of the enclosing box.
- [Gibbs limit with a Poisson exterior](widom-rowlinson-gibbs-limit.md): translation invariance and passage to infinite volume.

## Sources

- H.-O. Georgii, [*Phase transition and percolation in Gibbsian particle models*](https://arxiv.org/pdf/math/9910005v1), survey (1999), §4, p. 14, (14)–(16), and §4.1, pp. 16–17, (20), Theorem 4.3 and its historical attribution. Here $J(x)=+\infty$ for $\|x\|_2<R$ and $J(x)=0$ otherwise.
- D. Ruelle, [*Existence of a Phase Transition in a Continuous Classical System*](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B33%5D.pdf), *Physical Review Letters* **27** (1971), pp. 1040–1041, (1)–(2) and the conclusion before the final remark (planar phase coexistence).
