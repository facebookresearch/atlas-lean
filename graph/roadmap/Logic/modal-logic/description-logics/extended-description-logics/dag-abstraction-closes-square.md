# Abstraction followed by refinement forces a missing grid edge

Under the DAG semantics, let $L$ be a fine level with four distinct immediate coarser levels $L_1,\ldots,L_4$. Let $U_1,\ldots,U_4$ be distinct concept names and let $t$ be a role name. For each $i\in\{1,2,3,4\}$, let $q_i$ be a connected conjunctive query whose variables are the four distinct answer variables $x_1,x_2,x_3,x_4$, in that order, with no quantified variables. Here connected means that the undirected graph on these variables obtained from the binary role atoms is connected. Suppose the ontology contains, for each $i$, the concept abstraction $L_i:U_i$ abstracts $L:q_i$ and the concept refinement $L:q_i\land t(x_3,x_4)$ refines $L_i:U_i$, using the same answer order in both statements. Then in any model, for each $i\in\{1,2,3,4\}$ and every assignment $x_k\mapsto d_k$ for $k\in\{1,2,3,4\}$ satisfying all atoms of $q_i$ at $L$, the pair $(d_3,d_4)$ belongs to the interpretation of $t$ at $L$. The values $d_k$ are not required to be distinct.

## Depends on

- [Description logics with abstraction and refinement](description-logics-with-abstraction-and.md)

## Proof depends on

None.

## Sources

- C. Lutz and L. Schulze, "Description Logics with Abstraction and Refinement", KR 2023, doi:10.24963/kr.2023/48; arXiv:2306.03717v3, Section 6.3 and Appendix G, Lemma 23, horizontal-edge induction in the only-if proof.
