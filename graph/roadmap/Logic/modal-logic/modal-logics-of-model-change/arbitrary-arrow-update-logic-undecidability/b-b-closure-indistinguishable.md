# States reached by double b-steps from a state satisfying the grid formula are indistinguishable from it

Let the agents and the propositional variable $p$ be as for the [tiling formula](tiling-formula.md), with its grid formula $\psi_{\mathit{grid}}$, in [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md). For a model $M = (W, R, V)$ and a state $s_0 \in W$, let $[s_0]_M$ be the smallest set of states that contains $s_0$ and contains $s'$ whenever it contains $s$ and $s'$ is reached from $s$ by two steps of $R(b)$; equivalently, the states reached from $s_0$ by $2k$ steps of $R(b)$ for some $k \ge 0$. If $M, s_0 \models \psi_{\mathit{grid}}$, then every state of $[s_0]_M$ is modally indistinguishable from $s_0$: it satisfies in $M$ exactly the formulas of arrow update logic AUL that $s_0$ satisfies.

The page assumes that modal indistinguishability means agreement on all formulas of AUL.

## Remarks

The source defines: "**Definition 6.** Fix a state $s_0$, and let $\mathcal M = (S, R, V)$ be any model that has $s_0$ as one of its states. The set $[s_0]_{\mathcal M}$ is the smallest set of states of $\mathcal M$ such that • $s_0 \in [s_0]_{\mathcal M}$ and • if $s \in [s_0]_{\mathcal M}$ and $(s, s') \in R_b \circ R_b$ then $s' \in [s_0]_{\mathcal M}$." and states "**Lemma 3.** If $\mathcal M, s_0 \models \psi_{\mathit{grid}}$, then all elements of $[s_0]_{\mathcal M}$ are modally indistinguishable from $s_0$." (Section 3.2, accepted manuscript pp. 12–13). It does not define modal indistinguishability; its proof uses the formula $\Box_b\Box_b\delta$ for a "modal formula $\delta$" (accepted manuscript p. 13) and rests on Lemma 2, whose proof uses such a $\delta$ in an update of AUL. The page adds the reading of modal indistinguishability as agreement on the formulas of AUL.

## Depends on

- [The arbitrary arrow update formula of a tiling instance](tiling-formula.md)
- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)

## Proof depends on

- [States two b-steps from a state satisfying the grid formula are indistinguishable from it](two-b-steps-indistinguishable.md)

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 3.2, Definition 6, p. 12, and Lemma 3 and its proof, p. 13.
