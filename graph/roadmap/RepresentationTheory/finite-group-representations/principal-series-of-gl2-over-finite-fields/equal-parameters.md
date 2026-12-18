# Decomposition for two equal diagonal characters

Let $F=\mathbb{F}_q$ be a finite field of odd order and $G=\mathrm{GL}_2(F)$. Take a homomorphism $\mu\colon F^\times\to\mathbb C^\times$. Let $V_{\mu,\mu}$ be induced from the upper triangular subgroup using the character with value $\mu(a)\mu(d)$ on diagonal entries $a,d$. Then there is an isomorphism of complex $G$-representations

$$
V_{\mu,\mu}\cong C_\mu\oplus W_\mu,
$$

where $g$ acts on the line $C_\mu$ by $\mu(\det g)$ and $W_\mu$ is irreducible of dimension $q$.

## Depends on

- [The representation of finite GL₂ induced from two diagonal characters](borel-induced-representation.md).
- [One-dimensional complex representations of finite GL₂ in odd characteristic](determinant-characters.md).
- [Simple module over a ring](../../../Algebra/modules/simple-module.md).
- [Dimension of a finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md).

## Proof depends on

- [Character of the representation induced from two diagonal characters](character.md).
- [Conjugacy classes of GL₂ over a finite field of odd order](conjugacy-classes.md).
- [Order of the general linear group over a finite field](../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md).
- [Dimension of the representation induced from two diagonal characters](degree.md).
- [Frobenius reciprocity: a linear isomorphism between restriction and coinduction hom spaces](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/frobenius-reciprocity.md).
- [Maschke's theorem](../maschke-s-theorem/maschke-decomposition.md).
- [Splitting a sum over conjugacy classes](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/sum-over-classes.md).
- [Parseval / sum-of-squares for characters](../characters-of-representations/character-self-pairing-eq-sum-sq.md).

## Sources

- P. Etingof et al., *Introduction to representation theory*, §5.25.3, Theorem 5.25.2(2), p. 139, proof pp. 139–140.
- A. Prasad, [*Representations of $\mathrm{GL}_2(\mathbb F_q)$ and $\mathrm{SL}_2(\mathbb F_q)$, and some remarks about $\mathrm{GL}_n(\mathbb F_q)$*](https://arxiv.org/pdf/0712.4051v1), §2.3, Theorem 2.8 and its proof, p. 10 (the determinant line and the degree of the other constituent).
