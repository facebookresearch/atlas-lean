# Vanishing of Tate cohomology from degrees one and two

Let $G$ be a finite group and $M$ a $G$-module. If $H^1(H, M) = 0$ and $H^2(H, M) = 0$ for every subgroup $H$ of $G$,
then the [Tate cohomology](tate-cohomology.md) of $G$ with coefficients in $M$ vanishes in every degree:

$$
\hat H^r(G, M) = 0 \quad \text{for all } r \in \mathbb{Z}.
$$

Here $H^1$ and $H^2$ are the ordinary cohomology groups, which agree with $\hat H^1$ and $\hat H^2$.

## Depends on

- [Tate cohomology groups of a finite group](tate-cohomology.md), for $\hat H^r(G, M)$ and for $H^1$, $H^2$ as
  $\hat H^1$, $\hat H^2$

## Proof depends on

- [Periodicity of Tate cohomology for finite cyclic groups](nonempty-periodicity-iso.md), for the case of a cyclic
  group, the first step of the proof
- [The five term exact sequence](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/five-term-exact-sequence.md),
  for the exactness of inflation followed by restriction used in the induction over a solvable group with a normal
  subgroup of cyclic quotient
- [The long exact Tate cohomology sequence of a finite group](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-tate-cohomology-sequence-of-a-finite-group.md)
  and [Induced modules are cohomologically trivial](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/induced-modules-are-cohomologically-trivial.md),
  for the dimension shifting along $0 \to M' \to \mathbb{Z}[G] \otimes M \to M \to 0$ that passes from the degrees
  $r \ge 0$ to the negative degrees
- [Corestriction after restriction on Tate cohomology](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/corestriction-after-restriction-on-tate-cohomology.md),
  for the final step, which restricts to the Sylow subgroups of $G$ and uses that corestriction after restriction is
  multiplication by an index prime to $p$

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, Theorem 3.10, p. 83, with its proof, p. 83, which treats the cyclic case by periodicity, the solvable
  case by induction with inflation–restriction (Proposition 1.34) and norms, the negative degrees by dimension shifting,
  and the general case through the Sylow subgroups (Corollary 1.33).
