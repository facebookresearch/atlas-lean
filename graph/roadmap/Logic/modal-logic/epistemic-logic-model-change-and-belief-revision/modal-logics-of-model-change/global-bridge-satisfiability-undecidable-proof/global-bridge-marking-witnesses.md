# Global bridge witnesses for marking an unmarked world

**Lemma (marking step in Areces et al., DALI §4, pp. 11–12).** Let $M=(W,R,V)$ be a relational model, let $s$ be a propositional letter, and let $v\in W$ have no $R$-successor in $V(s)$. For a missing edge $(x,y)\in (W\times W)\setminus R$, let $M^+_{xy}=(W,R\cup\{(x,y)\},V)$. Then $M^+_{xy},v\models\Diamond s$ if and only if $x=v$ and $y\in V(s)$.

## Depends on

- [Relation-changing modal logics](../relation-changing-modal-logics.md)
- [Add rel](../add-rel.md)

## Proof

Global bridge keeps the evaluation world and valuation fixed and adds exactly one missing edge (DALI §2, Definitions 2–3). If $\Diamond s$ holds afterward at $v$, an edge from $v$ to a world in $V(s)$ must be present. None was present before, so it must be the new edge $(x,y)$. Conversely, adding an edge from $v$ to any world in $V(s)$ makes $\Diamond s$ true there.

Thus any world in $V(s)$ can serve as a target: the edge to it is absent by hypothesis, even if another world already has an edge to that same target. The bridge step requires a fresh edge, not a distinct target for each remembered world. This is the marking operation used in the [global bridge translation](global-bridge-translation.md) (journal §4.2.2, Definition 34).

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)), §2, Definitions 2–3, pp. 3–4, and §4, “Global Bridge,” pp. 11–12, including Definition 11.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>, §4.2.2, “Global Bridge,” pp. 21–22 of the [author-hosted copy](https://carlosareces.github.io/content/papers/files/jlc18.pdf), including Definition 34.
