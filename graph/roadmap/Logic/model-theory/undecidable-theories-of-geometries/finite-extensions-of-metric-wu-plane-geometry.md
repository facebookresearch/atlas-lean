# Finite extensions of metric Wu plane geometry true in the real plane are undecidable

A geometric form of Ziegler's theorem: adding to the axioms of metric Wu planes any finite set of axioms true in the real plane leaves an undecidable theory. In particular the theory of metric Wu planes is undecidable.

**Theorem (Beklemishev, Dmitrieva and Makowsky).** Let $T$ be a finite set of sentences in the vocabulary $\tau_{wu}$ of incidence and orthogonality such that the real plane $\Pi_\mathbb{R} \models T$. Then the theory $T \cup \mathrm{WU}$, where $\mathrm{WU}$ is the first-order theory of [metric Wu planes](metric-wu-planes-and-ordered-origami-planes.md), is undecidable (Theorem 3 of the source).

**Corollary.** The first-order theory of metric Wu planes is undecidable ($T = \varnothing$; Corollary 2).

## Depends on


- [Metric Wu planes and ordered origami planes](metric-wu-planes-and-ordered-origami-planes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The Cartesian incidence–orthogonality plane over a field](cartesian-incidence-orthogonality-plane.md)

## Proof depends on


- [Finite subtheories of the theory of the real field are undecidable](finite-subtheories-of-the-real-field-are.md)
- [Coordinate arithmetic from a framed incidence plane](coordinate-arithmetic-from-incidence.md)
- [Truth under the Cartesian plane sentence translation](cartesian-plane-sentence-translation.md)

## Expansion

The Cartesian plane construction and the framed incidence construction specify the structures $PP^*_{wu}(F)$ and $RF^*_{field}(\Pi)$. Theorem 1 still supplies the class-preservation claims: the former is a metric Wu plane when $F$ is a characteristic-zero Pythagorean field (a field in which each sum of two squares is a square), and the latter is a characteristic-zero Pythagorean field when $\Pi$ is a metric Wu plane. The definable round-trip isomorphisms $RF^*_{field}(PP^*_{wu}(F))\cong F$ and $PP^*_{wu}(RF^*_{field}(\Pi))\cong\Pi$ also remain to be accounted for, including changes of frame and preservation of orthogonality in the plane reconstruction.

Equation (2) gives the finite translated set $T'=\{\theta^{field}:\theta\in T\}$ and shows that it holds in $\mathbb R$, since $\Pi_{\mathbb R}=PP^*_{wu}(\mathbb R)$ satisfies $T$. The reverse direction of interpretation requires the computable field-to-plane translation $\varphi\mapsto\varphi^{wu}$ and its truth condition (1), with a universal guard over the frames. Here $\mathit{Par}(\ell_0,m_0,Z_0)$ means that the two lines meet in exactly one point and $Z_0$ is on neither. The remaining entailment step is equation (3): for every field sentence $\varphi$,

$$
T'\cup\mathrm{PF}\models\varphi \quad\Longleftrightarrow\quad T\cup\mathrm{WU}\models\forall \ell_0,m_0,Z_0\,\bigl(\mathit{Par}(\ell_0,m_0,Z_0)\to\varphi^{wu}\bigr),
$$

where $\mathrm{PF}$ is the first-order theory of characteristic-zero Pythagorean fields. Ziegler's theorem applies on the field side by including the finite field and Pythagorean axioms among the real-field truths and using the characteristic-zero clause. The computable guarded translation in (3) transfers that undecidability to the geometric theory.

## Sources

- L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Theorem 3 (the geometric version of Ziegler's theorem) and Corollary 2 in Section 6, "Undecidability", with Theorem 1, the bi-interpretation theorem of Section 5.
