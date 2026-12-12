# Manin's Brauer–Manin pairing and Brauer–Manin set

For a proper variety $X$ over a number field $K$, Manin's Brauer–Manin pairing sums local Hasse invariants $\sum_v \operatorname{inv}_v(\mathcal{A}(P_v)) \in \mathbb{Q}/\mathbb{Z}$ over all places $v$ of $K$, cutting out the closed subset $X(\mathbb{A}_K)^{\operatorname{Br}} \subseteq X(\mathbb{A}_K)$ orthogonal to $\operatorname{Br}(X)$.

**Definition (Brauer–Manin pairing and Brauer–Manin set).** Let $K$ be a number field and let $X$ be a proper $K$-variety, so that its adelic point space $X(\mathbb{A}_K) = \prod_{v \in \Omega_K} X(K_v)$ carries the product of the $v$-adic topologies (more generally, for any $K$-variety, the restricted product with respect to an integral model). The **Brauer–Manin pairing** is the map

$$
\langle \cdot, \cdot \rangle_{\mathrm{BM}} \colon X(\mathbb{A}_K) \times \operatorname{Br}(X) \longrightarrow \mathbb{Q}/\mathbb{Z}, \qquad \bigl\langle (P_v)_v,\, \mathcal{A} \bigr\rangle_{\mathrm{BM}} := \sum_{v \in \Omega_K} \operatorname{inv}_v\bigl(\mathcal{A}(P_v)\bigr),
$$

which is well-defined because all but finitely many terms vanish, additive in $\mathcal{A} \in \operatorname{Br}(X)$, and continuous in $(P_v)_v \in X(\mathbb{A}_K)$ for each fixed $\mathcal{A}$. For any subset $B \subseteq \operatorname{Br}(X)$, the **$B$-orthogonal adelic locus** is the closed subset

$$
X(\mathbb{A}_K)^B := \Bigl\{ (P_v)_v \in X(\mathbb{A}_K) \;:\; \bigl\langle (P_v)_v,\, \mathcal{A} \bigr\rangle_{\mathrm{BM}} = 0 \text{ for all } \mathcal{A} \in B \Bigr\}.
$$

Taking $B = \operatorname{Br}(X)$ yields the **Brauer–Manin set** $X(\mathbb{A}_K)^{\operatorname{Br}}$, and taking $B = \operatorname{Br}_1(X)$ yields the **algebraic Brauer–Manin set** $X(\mathbb{A}_K)^{\operatorname{Br}_1}$, satisfying $X(\mathbb{A}_K)^{\operatorname{Br}} \subseteq X(\mathbb{A}_K)^{\operatorname{Br}_1} \subseteq X(\mathbb{A}_K)$. Because constant classes $\mathcal{A} \in \operatorname{Br}_0(X)$ pair trivially with every adelic point by the Brauer–Hasse–Noether reciprocity law, the pairing descends to $\operatorname{Br}(X)/\operatorname{Br}_0(X)$.

## Depends on

- [Cohomological and Azumaya Brauer groups of a scheme](../hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md)
- [Brauer–Hasse–Noether exact sequence](../hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)
- [Almost-everywhere local triviality of Brauer evaluations](../hasse-principle-and-brauer-groups/local-triviality-of-brauer-evaluation-almost-everywhere.md)

## Proof depends on

- [Brauer–Hasse–Noether exact sequence](../hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)
- [Almost-everywhere local triviality of Brauer evaluations](../hasse-principle-and-brauer-groups/local-triviality-of-brauer-evaluation-almost-everywhere.md)

## Sources

- Yuri I. Manin, *Le groupe de Brauer–Grothendieck en géométrie diophantienne*, in *Actes du Congrès International des Mathématiciens (Nice, 1970)*, Tome 1, Gauthier-Villars, 1971, 401–411, <https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.1/ICM1970.1.ocr.pdf>.
- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, §8.2, <https://doi.org/10.1090/gsm/186>.
