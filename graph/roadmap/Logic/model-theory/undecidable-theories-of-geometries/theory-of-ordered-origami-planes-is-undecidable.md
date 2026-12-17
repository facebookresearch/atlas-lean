# The theory of ordered origami planes is undecidable

Every extension of the theory of ordered metric Wu planes by finitely many axioms true in the ordered real plane is undecidable; in particular the theories of Euclidean ordered metric Wu planes and of ordered origami planes are undecidable.

**Theorem (Beklemishev, Dmitrieva and Makowsky).** Let $T$ be a finite set of sentences in the vocabulary $\tau_{o\text{-}wu}$ of incidence, orthogonality and betweenness such that the ordered real plane $\Pi_\mathbb{R} \models T$. Then the extension $T \cup \mathrm{OWU}$ of the theory $\mathrm{OWU}$ of [ordered metric Wu planes](metric-wu-planes-and-ordered-origami-planes.md) by $T$ is undecidable (Theorem 6 of the source).

**Corollary.** The first-order theories of Euclidean ordered metric Wu planes and of ordered origami planes are undecidable (Corollaries 3 and 4).

The corollary takes $T$ to be (H*5), respectively (H*5) and (H*6), which hold in $\Pi_\mathbb{R}$.

## Depends on

- [Metric Wu planes and ordered origami planes](metric-wu-planes-and-ordered-origami-planes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Finite subtheories of the theory of the real field are undecidable](finite-subtheories-of-the-real-field-are.md)
- [Wu coordinates preserve strict betweenness](wu-coordinates-preserve-betweenness.md)

## Expansion

The coordinate pages give the axis construction, the field-order check conditional on field arithmetic, the point and line correspondence, and the betweenness check under the field and affine-arithmetic hypotheses. The underlying coordinatization must still establish that the axis arithmetic of a metric Wu plane gives a characteristic-zero Pythagorean field (Theorem 1(ii)) and that its ternary operation is $Q(a,x,b)=ax+b$, as used in the affine line reconstruction in Theorem 1(iv). An ordered Pythagorean field is an ordered field in which every sum of two squares is a square. The full bi-interpretation of Theorem 4 still requires the ordered Cartesian-plane interpretation, the rest of the unordered reconstruction (including orthogonality), and definable round-trip isomorphisms for all admissible parameter choices, including preservation of field order on the field round trip.

The semantic transfer requires the ordered analogue of equation (3), using the two interpretations as in the proof of Theorem 3. Let $T$ be a finite set of incidence, orthogonality and betweenness sentences true in the ordered real plane, let $T'=\{\theta^{\mathrm{field}}:\theta\in T\}$ be its translation into the ordered field language, and let $\mathrm{OPF}$ be a finite axiomatization of ordered Pythagorean fields. For each ordered field sentence $\varphi$, the equivalence to establish is

$$
T'\cup\mathrm{OPF}\models\varphi
\quad\Longleftrightarrow\quad
T\cup\mathrm{OWU}\models\forall\ell_0,m_0,Z_0\,\bigl(\mathrm{Par}(\ell_0,m_0,Z_0)\to\varphi^{o\text{-}wu}\bigr).
$$

Here $\mathrm{Par}$ says that $\ell_0,m_0$ meet in exactly one point and $Z_0$ lies on neither line, and $\varphi^{o\text{-}wu}$ is the translation using the coordinate interpretation. The other missing input is the ordered Ziegler theorem, Theorem 5(i): the first-order consequences of any finite set of sentences true in $(\mathbb{R};+,\times,\le)$ are undecidable. It applies to the finite set $T'\cup\mathrm{OPF}$, whose sentences are true in that field. The computable map sending $\varphi$ to the universally closed sentence on the right then transfers undecidability to $T\cup\mathrm{OWU}$.

For Corollaries 3 and 4, take $T$ to consist of (H*5), or of (H*5) and (H*6), respectively. These are finitely many sentences true in the ordered real plane, so the theorem applies directly; no correspondence between these fold axioms and classes of fields is needed.

## Sources

- L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Theorem 6 (the ordered geometric version of Ziegler's theorem), equation (3) with its proof in Section 6 (the technique of Theorem 3), Theorem 4 (ordered metric Wu planes and ordered Pythagorean fields) and Theorem 5 (the ordered version of Ziegler's theorem) in Section 8, and Corollaries 3 and 4 in Section 9 (the theories of Euclidean ordered Wu planes and of ordered Wu origami planes are undecidable).
