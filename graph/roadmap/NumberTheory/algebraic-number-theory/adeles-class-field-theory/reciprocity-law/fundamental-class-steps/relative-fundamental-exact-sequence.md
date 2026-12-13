# The relative fundamental exact sequence

Let $L/K$ be a finite Galois extension of number fields with Galois group $G$. For each place $v$ of $K$ choose a
place $w$ of $L$ above $v$, let $n_v = [L_w : K_v]$ and let $n_0$ be the least common multiple of the $n_v$.
Write $\mathrm{Br}(L/K) = H^2(G, L^\times)$, $\mathrm{Br}(L_w/K_v) = H^2(\mathrm{Gal}(L_w/K_v), L_w^\times)$, and
$\mathrm{inv}_v$ for the local invariant maps. Then the sequence

$$0 \to \mathrm{Br}(L/K) \to \bigoplus_v \mathrm{Br}(L_w/K_v) \xrightarrow{\ \sum_v \mathrm{inv}_v\ } \tfrac{1}{n_0}\mathbb{Z}/\mathbb{Z} \to 0,$$

whose first map has component at $v$ the restriction to $\mathrm{Gal}(L_w/K_v)$ followed by
$L^\times \subseteq L_w^\times$, is exact. When $L/K$ is cyclic, $n_0$ is the degree $[L : K]$, by
[the lcm of the local degrees](cyclic-degree-is-lcm-of-local-degrees.md).

Milne's proof applies the snake lemma to the map, given by restriction, from the
[Brauer–Hasse–Noether exact sequence](../../../../arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)
of $K$ to that of $L$. Since $H^1$ of the multiplicative groups vanishes, the relative Brauer groups are the kernels
of restriction, globally and locally; the image of the local invariant map of $\mathrm{Br}(L_w/K_v)$ is
$\tfrac{1}{n_v}\mathbb{Z}/\mathbb{Z}$.

## Depends on

- [Places of a number field](../../places-of-a-number-field/place.md)
- [Local class field theory: cohomology and the existence theorem](../../../../p-adic-numbers/local-class-field-theory-cohomology.md), for the local invariant maps (its item 2)

## Proof depends on

- [Brauer–Hasse–Noether exact sequence](../../../../arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md), for $K$ and for $L$
- [Local class field theory: cohomology and the existence theorem](../../../../p-adic-numbers/local-class-field-theory-cohomology.md), for the local invariant maps under restriction and their images (its item 2)
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for the inflation–restriction sequences in degree $2$
- [Hilbert's Theorem 90 for the multiplicative group](../../../../../FieldTheory/galois-theory/multiplicative-hilbert-s-theorem-90.md), for $H^1(G, L^\times) = 0$ and its local analogues, which make the relative Brauer groups the kernels of restriction

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Section VIII.4, Corollary 4.3 with its proof (p. 241), stated
  there for every finite extension; the exact sequences at the start of Section VIII.4 (p. 239), from
  Proposition II.1.22.
