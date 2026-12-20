# States two b-steps from a state satisfying the grid formula are indistinguishable from it

Let the agents $a, b, \mathit{up}, \mathit{down}, \mathit{left}, \mathit{right}$ and the propositional variable $p$ be as for the [tiling formula](tiling-formula.md), with its grid formula $\psi_{\mathit{grid}}$, in [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md). Let $M = (W, R, V)$ be a model and $s_0 \in W$ a state with $M, s_0 \models \psi_{\mathit{grid}}$. Then every state $s$ reached from $s_0$ by two steps of $R(b)$, that is, with $(s_0, t) \in R(b)$ and $(t, s) \in R(b)$ for some state $t$, is modally indistinguishable from $s_0$: every formula of arrow update logic AUL that is true at $s_0$ in $M$ is true at $s$ in $M$, and conversely.

The page assumes that modal indistinguishability means agreement on all formulas of AUL.

## Remarks

The source's claims beyond the statement above. The source leaves modal indistinguishability undefined. Its proof of Lemma 2 assumes, for a contradiction, a modal formula $\delta$ that is true at $s_0$ and false at $s$, and then considers the update $U = (\delta, a, \top), (\top, b, \top)$ (accepted manuscript p. 12). The operator $[\updownarrow]$ ranges over this update only if $\delta$ is a formula of AUL, since by Definition 3 a state satisfies $[\updownarrow]\varphi$ when it satisfies $[U]\varphi$ for every $U$ in $\mathcal L_{AUL}$ (accepted manuscript p. 4). The page adds the reading of modal indistinguishability as agreement on the formulas of AUL.

## Depends on

- [The arbitrary arrow update formula of a tiling instance](tiling-formula.md)
- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)

## Proof depends on

None.

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 2, Definition 3, p. 4; Section 3.2, Lemma 2 and its proof, pp. 12–13.
