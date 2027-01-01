# Two-variable sentences of a bordered domino system

Let $\mathcal D = (S, H, V, R, L, U, B)$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md), with tile set $S$, horizontal and vertical matching relations $H, V \subseteq S \times S$, and sets $R, L, U, B \subseteq S$ of tiles allowed on the right, left, top and bottom borders. These are the tiling systems of Definition 18 of the source, which writes the positions of a solution as $0, \ldots, n-1$ by $0, \ldots, m-1$ but states its matching and border conditions with indices running up to $n$ and $m$.

Let $\Sigma_{\mathcal D}$ be the signature with the binary predicates $R_h$ and $R_v$, which carry the grid, and $S_h$ and $S_v$, and with the unary predicates $G$ (grid elements), $O$ (the origin), $E_{\rightarrow}, E_{\leftarrow}, E_{\uparrow}, E_{\downarrow}$ (the right, left, top and bottom borders) and one predicate for each tile $s \in S$, also written $s$; all these predicates are distinct. In the formulas below an empty conjunction is true and an empty disjunction is false.

**Definition.** The sentence $\varphi_1^{\mathcal D}$ over $\Sigma_{\mathcal D}$ has the following conjuncts.

1. Each grid element carries exactly one tile, and successors carry matching tiles: $\forall x\,\bigl(Gx \to \bigvee_{s \in S}(sx \wedge \bigwedge_{s' \in S \setminus \{s\}} \neg s'x)\bigr)$ and $\forall x\,\bigl(Gx \to \bigwedge_{s \in S}\bigl(sx \to (\forall y\,(R_h xy \to \bigvee_{(s,s') \in H} s'y) \wedge \forall y\,(R_v xy \to \bigvee_{(s,s') \in V} s'y))\bigr)\bigr)$.
2. The border predicates mark the borders. For the right border, $\forall x\,\bigl((Gx \wedge E_{\rightarrow}x) \to (\neg\exists y\,R_h xy \wedge \forall y\,(R_v xy \to E_{\rightarrow}y) \wedge \forall y\,(R_v yx \to E_{\rightarrow}y))\bigr)$ and $\forall x\,\bigl((Gx \wedge \neg E_{\rightarrow}x) \to \exists y\,R_h xy\bigr)$. For the left border, the same two sentences with $E_{\leftarrow}$ in place of $E_{\rightarrow}$ and $R_h yx$ in place of $R_h xy$. For the top border, $\forall x\,\bigl((Gx \wedge E_{\uparrow}x) \to (\neg\exists y\,R_v xy \wedge \forall y\,(R_h xy \to E_{\uparrow}y) \wedge \forall y\,(R_h yx \to E_{\uparrow}y))\bigr)$ and $\forall x\,\bigl((Gx \wedge \neg E_{\uparrow}x) \to \exists y\,R_v xy\bigr)$. For the bottom border, the same two sentences with $E_{\downarrow}$ in place of $E_{\uparrow}$ and $R_v yx$ in place of $R_v xy$.
3. There is an origin on the left and bottom borders: $\exists x\,(Ox \wedge E_{\leftarrow}x \wedge E_{\downarrow}x)$.
4. The origin is a grid element, and the grid is closed under both successors: $\forall x\,(Ox \to Gx)$, $\forall x\,(Gx \to \forall y\,(R_h xy \to Gy))$ and $\forall x\,(Gx \to \forall y\,(R_v xy \to Gy))$.
5. Border elements carry border tiles: $\forall x\,(E_{\rightarrow}x \to \bigvee_{s \in R} sx)$, $\forall x\,(E_{\leftarrow}x \to \bigvee_{s \in L} sx)$, $\forall x\,(E_{\uparrow}x \to \bigvee_{s \in U} sx)$ and $\forall x\,(E_{\downarrow}x \to \bigvee_{s \in B} sx)$.
6. The valid sentence $\forall x\,\forall y\,\bigl((S_h xy \vee S_v xy) \to (S_h xy \vee S_v xy)\bigr)$, which puts $S_h$ and $S_v$ into the signature of $\varphi_1^{\mathcal D}$, so that $\mathrm{sig}(\varphi_1^{\mathcal D}) = \Sigma_{\mathcal D}$.

The sentence $\varphi_2^{\mathcal D}$, the *defect sentence* of $\mathcal D$, uses two further unary predicates $P$ and $Q$ and is

$$
\exists x\,(Ox \wedge Qx) \wedge \forall x\,\bigl(Qx \to (\exists y\,(R_h xy \wedge Qy) \vee \exists y\,(R_v xy \wedge Qy) \vee \delta(x))\bigr),
$$

where $\delta(x)$ is $\exists y\,\bigl(R_h xy \wedge \forall x\,(R_v yx \to Px)\bigr) \wedge \exists y\,\bigl(R_v xy \wedge \forall x\,(R_h yx \to \neg Px)\bigr)$. Both sentences use only the variables $x$ and $y$, so they belong to [two-variable logic](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$.

Three details are this page's own. The source writes out item 2 for the right border only and says that the other borders are treated similarly; it asks in item 6 for any valid two-variable sentence that uses $S_h$ and $S_v$; and in item 1 it places the disjunction over $H$, and the one over $V$, outside the universal quantifier over $y$ rather than inside it.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)
- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md), for signatures and $\mathrm{sig}(\cdot)$

## Proof depends on

None.

## Expansion

A good expansion adds a source that writes out the three details above: the mirrored border clauses, the fixed valid sentence of item 6, and the matching condition with its disjunctions inside the quantifiers.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). Numbering of the version read, arXiv:1705.10115v1, <https://arxiv.org/abs/1705.10115v1>: Appendix, the tiling systems of Definition 18, p. 15, and the sentences $\varphi_1$ and $\varphi_2$ built from them, pp. 15–16. The source supplies the base construction; the modification is derived here.
