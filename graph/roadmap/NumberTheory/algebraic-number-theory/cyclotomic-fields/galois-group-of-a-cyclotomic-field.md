# The Galois group of a cyclotomic field over Q

Let $n \ge 1$ and let $K$ be a number field that is an $n$-th cyclotomic extension of $\mathbb{Q}$: $K$ contains a
primitive $n$-th root of unity $\zeta_n$ and is generated over $\mathbb{Q}$ by the $x \in K$ with $x^n = 1$. Then there is an
isomorphism of groups

$$\operatorname{Gal}(K/\mathbb{Q}) \xrightarrow{\ \sim\ } (\mathbb{Z}/n\mathbb{Z})^\times$$

that sends $\sigma$ to the class $a$ with $\sigma(\zeta_n) = \zeta_n^a$. Here $\operatorname{Gal}(K/\mathbb{Q})$ is the group of
field automorphisms of $K$.

## Sources

- Mathlib, [`IsCyclotomicExtension.Rat.galEquivZMod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Cyclotomic/Galois.lean#L59 "IsCyclotomicExtension.Rat.galEquivZMod"), at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>:
  Proposition 5.8(c), p. 64 ("for each $\sigma \in \operatorname{Gal}(E/F)$, there is an $i \in (\mathbb{Z}/n\mathbb{Z})^\times$ such that
  $\sigma\zeta = \zeta^i$ for all $\zeta$ with $\zeta^n = 1$; the map $\sigma \mapsto [i]$ is an injective homomorphism
  $\operatorname{Gal}(E/F) \to (\mathbb{Z}/n\mathbb{Z})^\times$"); Lemma 5.9, p. 65 ("the homomorphism
  $\operatorname{Gal}(F[\zeta]/F) \to (\mathbb{Z}/n\mathbb{Z})^\times$ is an isomorphism", equivalent to "the $n$th cyclotomic
  polynomial $\Phi_n$ is irreducible"); Theorem 5.10, p. 66 ("The $n$th cyclotomic polynomial $\Phi_n$ is irreducible in
  $\mathbb{Q}[X]$").
- J. S. Milne, *Algebraic Number Theory*, version 3.08 (2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  Theorem 6.4(a), p. 99 ("The field $\mathbb{Q}[\zeta]$ is of degree $\varphi(n)$ over $\mathbb{Q}$").
