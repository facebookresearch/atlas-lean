# States two b-steps from a state satisfying the grid formula are indistinguishable from it

Let the agents $a, b, \mathit{up}, \mathit{down}, \mathit{left}, \mathit{right}$ and the propositional variable $p$ be as for the [tiling formula](tiling-formula.md), with its grid formula $\psi_{\mathit{grid}}$, in [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md). Let $M = (W, R, V)$ be a model and $s_0 \in W$ a state with $M, s_0 \models \psi_{\mathit{grid}}$. Then every state $s$ reached from $s_0$ by two steps of $R(b)$, that is, with $(s_0, t) \in R(b)$ and $(t, s) \in R(b)$ for some state $t$, is modally indistinguishable from $s_0$: every formula of arrow update logic AUL that is true at $s_0$ in $M$ is true at $s$ in $M$, and conversely.

The page assumes that modal indistinguishability means agreement on all formulas of AUL.

## Remarks

The source states: "**Lemma 2.** Suppose $\mathcal M, s_0 \models \psi_{\mathit{grid}}$, and let $s$ be any $b$-$b$-successor of $s_0$. Then $s_0$ and $s$ are modally indistinguishable." (Section 3.2, accepted manuscript p. 12). It does not define modal indistinguishability. Its proof supposes "that there is a modal formula $\delta$ such that $\mathcal M, s_0 \models \delta$ and $\mathcal M, s \not\models \delta$" and continues "Consider the update $U = (\delta, a, \top), (\top, b, \top)$." (accepted manuscript p. 12), an update over which $[\updownarrow]$ quantifies only when $\delta$ is a formula of AUL: "$\mathcal M, w \models [\updownarrow]\varphi$ iff $\mathcal M, w \models [U]\varphi$ for each $U \in \mathcal L_{AUL}$" (Definition 3, accepted manuscript p. 4). The page adds the reading of modal indistinguishability as agreement on the formulas of AUL.

## Depends on

- [The arbitrary arrow update formula of a tiling instance](tiling-formula.md)
- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)

## Proof depends on

None.

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 2, Definition 3, p. 4; Section 3.2, Lemma 2 and its proof, pp. 12–13.
