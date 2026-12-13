# States reached by double b-steps from a model of the grid conditions satisfy the grid formula

Let the agents and the propositional variable $p$ be as for the [tiling formula](tiling-formula.md), with its grid formula $\psi_{\mathit{grid}}$ and grid update $U_{\mathit{grid}}$, in [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md). Let $M = (W, R, V)$ be a model and $s_0 \in W$ a state with

$$
M, s_0 \models \psi_{\mathit{grid}} \wedge [U_{\mathit{grid}}]\psi_{\mathit{grid}}.
$$

Then $M, s \models \psi_{\mathit{grid}}$ for every state $s$ reached from $s_0$ by $2k$ steps of $R(b)$ for some $k \ge 0$, that is, for every state of the set $[s_0]_M$ of [states reached by double $b$-steps](b-b-closure-indistinguishable.md).

## Remarks

The source states: "**Lemma 4.** If $\mathcal M, s_0 \models \psi_{\mathit{grid}} \wedge [U_{\mathit{grid}}]\psi_{\mathit{grid}}$, then all elements of $[s_0]_{\mathcal M}$ satisfy $\psi_{\mathit{grid}}$." (Section 3.2, accepted manuscript p. 13), with $[s_0]_{\mathcal M}$ as in its Definition 6 (accepted manuscript p. 12).

## Depends on

- [The arbitrary arrow update formula of a tiling instance](tiling-formula.md)
- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)

## Proof depends on

- [States reached by double b-steps from a state satisfying the grid formula are indistinguishable from it](b-b-closure-indistinguishable.md)

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 3.2, Definition 6, p. 12, and Lemma 4 and its proof, p. 13.
