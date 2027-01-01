# H² of the integers and the characters of a finite group

Let $G$ be a finite group, and let $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{Q}/\mathbb{Z}$ carry the trivial action of
$G$. The connecting homomorphism of the exact sequence $0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0$
is an isomorphism

$$
\delta \colon H^1(G, \mathbb{Q}/\mathbb{Z}) \xrightarrow{\ \sim\ } H^2(G, \mathbb{Z}),
$$

and since $G$ acts trivially on $\mathbb{Q}/\mathbb{Z}$, $H^1(G, \mathbb{Q}/\mathbb{Z})$ is the group
$\mathrm{Hom}(G, \mathbb{Q}/\mathbb{Z})$ of homomorphisms from $G$ to $\mathbb{Q}/\mathbb{Z}$. This gives a canonical
isomorphism $\mathrm{Hom}(G, \mathbb{Q}/\mathbb{Z}) \cong H^2(G, \mathbb{Z})$.

For trivial coefficients, pinned Mathlib identifies $H^1$ with the homomorphisms out of $G$:
`groupCohomology.H1IsoOfIsTrivial` gives $H^1(G, A) \cong \mathrm{Hom}(G, A)$ for a trivial representation $A$.

## Depends on

- [The long exact cohomology sequence](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-cohomology-sequence.md),
  for the connecting homomorphism $\delta$
- [Cohomology of a finite group with discrete coefficients](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-of-a-finite-group-with-discrete-coefficients.md),
  for $H^1$ and $H^2$ of the finite group $G$

## Proof depends on

- [Vanishing of cohomology on modules uniquely divisible by the primes dividing the order](../continuous-cohomology/profinite-group-cohomology/discrete-coefficients/vanishing-on-modules-uniquely-divisible-by-the-order.md),
  for $H^1(G, \mathbb{Q}) = 0 = H^2(G, \mathbb{Q})$, so that $\delta$ is injective and surjective in the long exact
  sequence

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, Lemma 3.3(c), p. 80, with its proof, p. 80, from the cohomology sequence of $0 \to \mathbb{Z} \to
  \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0$ and Lemma 3.3(a), and with Example 1.18(a) for $H^1$ with trivial
  coefficients.
