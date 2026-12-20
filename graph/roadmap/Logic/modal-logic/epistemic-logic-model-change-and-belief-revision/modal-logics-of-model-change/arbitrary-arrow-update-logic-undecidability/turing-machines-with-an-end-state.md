# Turing machines with a start state and an end state

A *Turing machine* with a start state and an end state is a triple $T = (\Lambda, S, \Delta)$, where $\Lambda$ is a finite alphabet with a distinguished symbol $\alpha_0 \in \Lambda$, $S$ is a finite set of states with two distinguished states $s_0, s_{\mathit{end}} \in S$, the start state and the end state, and

$$
\Delta : \Lambda \times S \to \Lambda \times S \times \{\mathit{left}, \mathit{remain}, \mathit{right}\}
$$

is a function, the transition function, defined at every pair. Its components are written $\Delta_1$, $\Delta_2$ and $\Delta_3$: in state $s$, reading $\alpha$ at the head, the machine replaces $\alpha$ by $\Delta_1(\alpha, s)$, enters the state $\Delta_2(\alpha, s)$ and shifts the head as $\Delta_3(\alpha, s)$ indicates. Since $\Delta$ is defined at every pair, the machine does not stop at $s_{\mathit{end}}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. B. Kuijer, "Arbitrary arrow update logic with common knowledge is neither RE nor co-RE", in J. Lang (ed.), *Proceedings of the Sixteenth Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2017)*, Electronic Proceedings in Theoretical Computer Science 251, 2017, pp. 373–381, <https://doi.org/10.4204/EPTCS.251.27>; read in the published version as distributed on arXiv (arXiv:1707.08754v1, <https://arxiv.org/abs/1707.08754v1>), whose page numbers are used: Section 3, Definition 5 and the text after it, p. 376.
