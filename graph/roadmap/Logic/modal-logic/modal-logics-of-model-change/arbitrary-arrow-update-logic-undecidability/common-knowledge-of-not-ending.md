# In models of the formula of a Turing machine, common knowledge of not ending holds exactly when the machine does not halt

Let the agents $a, \mathit{right}, \mathit{left}, \mathit{up}, \mathit{down}$ and the propositional variables be as for the [formula of a Turing machine](turing-machine-formula.md) $\varphi_T$ in [arbitrary arrow update logic with common knowledge](../arrow-update-logic-and-arbitrary-arrow-update.md), with common knowledge $C$ along paths of length zero or more, and let $T$ be a [Turing machine with a start state $s_0$ and an end state $s_{\mathit{end}}$](turing-machines-with-an-end-state.md) whose state at every time $m \ge 1$ of its [run from the blank tape](halting-from-the-blank-tape.md) differs from $s_0$. If $M$ is a model and $w_0$ a world with $M, w_0 \models \varphi_T$, then $M, w_0 \models C\neg s_{\mathit{end}}$ if and only if $T$ does not halt.

The page assumes, as the source does for all its machines, that the start state does not recur, and reads this as: the state of $T$ at every time $m \ge 1$ differs from $s_0$. It also assumes the reading of $C$ on the page on $\varphi_T$.

## Remarks

The source states: "**Lemma 2.** If $\mathcal M, w_0 \models \varphi_T$, then $\mathcal M, w_0 \models C\neg s_{\mathit{end}}$ if and only if $T$ is non-halting." (Section 4, p. 379). The source assumes for all its machines: "We assume, without loss of generality, that the state $s_0$ doesn’t re-occur." (Section 3, p. 376); the page reads this as a condition on the run.

## Depends on

- [The arbitrary arrow update formula with common knowledge of a Turing machine](turing-machine-formula.md)
- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Turing machines with a start state and an end state](turing-machines-with-an-end-state.md)
- [Halting of a Turing machine from the blank tape](halting-from-the-blank-tape.md)

## Proof depends on

None.

## Sources

- L. B. Kuijer, "Arbitrary arrow update logic with common knowledge is neither RE nor co-RE", in J. Lang (ed.), *Proceedings of the Sixteenth Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2017)*, Electronic Proceedings in Theoretical Computer Science 251, 2017, pp. 373–381, <https://doi.org/10.4204/EPTCS.251.27>; read in the published version as distributed on arXiv (arXiv:1707.08754v1, <https://arxiv.org/abs/1707.08754v1>), whose page numbers are used: Section 2, Definition 4, p. 375; Section 3, p. 376; Section 4, Lemma 2 and its proof, pp. 379–380.
