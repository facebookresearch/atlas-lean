# Whether a finite F*-inverse monoid is strongly E*-unitary over finite groups is undecidable

No algorithm decides, for a finite $F^*$-inverse monoid, whether it is strongly $E^*$-unitary over finite groups, whether it is strongly $F^*$-inverse over finite groups, or whether it is a Rees quotient of a finite $F$-inverse monoid by an ideal.

An inverse monoid is ordered by its natural partial order ($s \le t$ when $s = et$ for an idempotent $e$). An inverse monoid $M$ is *$F$-inverse* if each element lies below a unique maximal element, and an inverse monoid $M$ with zero is *$F^*$-inverse* if each non-zero element lies below a unique maximal element. A Rees quotient $S/I$ of an inverse monoid $S$ by an ideal $I$ identifies all elements of $I$ to a zero. Let $M$ be an inverse monoid with zero. A partial homomorphism from $M$ to a group $G$ is a map $\phi\colon M \setminus \{0\} \to G$ with $\phi(st) = \phi(s)\phi(t)$ whenever $st \ne 0$; it is idempotent pure if only idempotents map to $1$. For a class $\mathcal{C}$ of groups, $M$ is strongly $E^*$-unitary over $\mathcal{C}$ if it admits an idempotent pure partial homomorphism to a group in $\mathcal{C}$, and strongly $F^*$-inverse over $\mathcal{C}$ if it admits a partial homomorphism to a group in $\mathcal{C}$ each of whose non-empty fibres has a maximum element. It is undecidable whether a finite $F^*$-inverse monoid is strongly $E^*$-unitary over finite groups (Theorem A.6 of the source).

It is likewise undecidable whether a finite $F^*$-inverse monoid is strongly $F^*$-inverse over finite groups (Theorem A.7), or is a Rees quotient of a finite $F$-inverse monoid by an ideal (Theorem A.8). These are Steinberg's reformulations, in an appendix, of the undecidability of developability of finite rigid pseudogroups.

## Depends on

- [Inverse monoid and inverse semigroup presentations](inverse-monoid-and-semigroup-presentations.md)
- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Developability of finite rigid pseudogroups is undecidable](../../permutation-groups/permutoids-and-developability/developability-of-finite-rigid-pseudogroups-is-undecidable.md)
- [Finite developments of rigid pseudogroups characterize strong E*-unitarity](../algorithmic-problems-for-finite-semigroups/rigid-pseudogroup-finite-development.md)
- [Faithful finite developments characterize strong F*-inverseness for rigid pseudogroups](../algorithmic-problems-for-finite-semigroups/rigid-pseudogroup-faithful-development.md)
- [A common domain point makes every finite development faithful](../algorithmic-problems-for-finite-semigroups/common-point-faithful-development.md)
- [Strong F*-inverseness over finite groups characterizes finite F-inverse Rees quotients](../algorithmic-problems-for-finite-semigroups/strong-f-inverse-finite-rees-quotient.md)

## Expansion

The first clause uses the existing undecidability of finite developability for rigid pseudogroups and Proposition A.3: the partial bijections form a finite inverse monoid with zero, and rigidity is exactly the $F^*$-inverse condition in the restriction order. For the second clause, Proposition A.3 identifies faithful finite developability with strong $F^*$-inverseness over finite groups. The remaining step is to justify that the rigid pseudogroups used in the undecidability reduction have a point in the domain of every nonempty maximal map, so that finite developability implies faithful finite developability on those inputs. The discussion before Theorem A.7 asserts equality of maximal domains, but read literally for all maximal maps this would make every maximal map total, since the identity is maximal and has domain $X$. The common-point criterion needs only a point shared by the nonidentity maximal maps, not equality with the identity's domain. Once the second clause follows, Proposition A.2 gives the third by characterizing strong $F^*$-inverseness over finite groups as representability by a Rees quotient of a finite $F$-inverse monoid.

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups", Forum of Mathematics, Sigma 5 (2017), article e10, https://doi.org/10.1017/fms.2017.6; read in arXiv:1405.4368v2 (with an appendix by B. Steinberg) (Theorems A.6, A.7 and A.8 of the appendix by B. Steinberg in arXiv:1405.4368v2, with the definitions of $F$-inverse, $F^*$-inverse and strongly $F^*$-inverse monoids and Proposition A.2 in that appendix).
