# The theory of all finite graphs is hereditarily undecidable

Let $\mathcal{G}_{\mathrm{fin}}$ be the class of all finite nonempty undirected [simple graphs](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) $(V, E)$ (where $E$ is symmetric and irreflexive), viewed in the first-order language $L_G^= = \{E, =\}$ of graphs with equality. Then its first-order theory $\mathrm{Th}(\mathcal{G}_{\mathrm{fin}})$ is hereditarily undecidable in Willard's interpretability sense ([hereditarily undecidable theories](../interpretability-and-hereditary-undecidability.md)): for every finite first-order language $\mathcal{L}_2$ with equality and every [consistent](../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) first-order theory $T_2$ in $\mathcal{L}_2$ (closed under logical consequence), if

$$
\mathrm{Th}(\mathcal{G}_{\mathrm{fin}}) \leq T_2
$$

in the [interpretability ordering](../interpretability-and-hereditary-undecidability.md) (meaning that some subclass $\mathcal{K}_1 \subseteq \mathrm{Mod}(\mathrm{Th}(\mathcal{G}_{\mathrm{fin}}))$ with $\mathrm{Th}(\mathcal{K}_1) = \mathrm{Th}(\mathcal{G}_{\mathrm{fin}})$ is uniformly interpretable with parameters and definable factor relations in $\mathrm{Mod}(T_2)$), then $T_2$ is undecidable: under a Gödel numbering of $\mathcal{L}_2$-sentences computable in both directions, the set of codes of sentences in $T_2$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Willard states this result in Section 1 (p. 2 of the author's copy), citing Lavrov (1963) (not read; unverified). Willard also remarks (Section 1, p. 2) that in all results known to him at the time, hereditary undecidability of a pseudovariety $\mathcal{V}$ of finite algebras is established by showing $\mathrm{Th}(\mathcal{G}_{\mathrm{fin}}) \leq \mathrm{Th}(\mathcal{V})$. Willard (Section 1, p. 1) takes uniform interpretation with parameters and definable factor relations from S. Burris and R. McKenzie, *Decidability and Boolean representations*, Mem. Amer. Math. Soc. 246, 1981 (not read; unverified), and R. McKenzie and M. Valeriote, *The Structure of Decidable Locally Finite Varieties*, Birkhäuser, 1989 (not read; unverified); the linked semantic-embedding prerequisites support the Tyrrell and Burris–Sankappanavar quotient-embedding variant without claiming equivalence with those unread texts. The source leaves the Gödel numbering implicit; the page adds it and reads decidability through multi-stack machines.

## Depends on

- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)
- [Finite simple graph](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Consistent set of formulas](../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every finite structure in a finite language is characterized up to isomorphism by a first-order sentence](finite-structure-isomorphism-sentence.md)
- [Semantic embedding of finite graphs gives undecidability](semantic-embedding-of-finite-graphs-gives-undecidability.md)
- [Soundness and completeness of first-order natural deduction](../../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md)

## Sources

- R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal of Symbolic Logic* 59(4):1254–1262, 1994, doi:10.2307/2275703; read in the author's open-access copy at <https://math.uwaterloo.ca/~rdwillar/documents/Publications/graphs.pdf>: Section 1, pp. 1–2.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer-Verlag, 1981; read in the authors' open-access Millennium Edition (2012 update) at <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf>: Chapter V, §1, Exercise 3, p. 201; Chapter V, §5, Definition 5.13 (p. 242), Definition 5.17 and Theorem 5.18(b) (pp. 244–245).
- I. A. Lavrov, "Effective inseparability of the sets of identically true formulae and finitely refutable formulae for certain elementary theories" (Russian), *Algebra i Logika* 2(1):5–18, 1963 (not read; unverified).
