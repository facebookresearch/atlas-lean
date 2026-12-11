# Undecidability for binary tag systems with a prescribed input

Consider binary tag systems with deletion number $\beta$, alphabet $\{b,c\}$, and rules

$$
b\to b,\qquad c\to xyb,\qquad x,y\in\{b,c\}^*,\quad |x|=\beta-1.
$$

The prescribed initial dataword is $yb$. In Neary’s notation the $c$-rule word is $u_0u_1\cdots u_\ell b$: $x$ is its prefix of length $\beta-1$, and $yb$ is the suffix $u_{\beta-1}\cdots u_\ell b$. The final $b$ belongs to the input, even when $y$ is empty. There is no algorithm that decides, for every system of this form on this prescribed input, whether its dataword ever has length less than $\beta$.

## Depends on

- [The binary tag-system halting problem](binary-tag-halting-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting-state appendant in a cyclic simulation](cyclic-tag-halting-state-appendant.md)
- [The two binary simulators for a cyclic tag system](binary-tag-cyclic-simulators.md)
- [The halting problem for single-tape machines is undecidable](../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- Turlough Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), STACS 2015, §3, Lemma 9 and its proof, pp. 655–656.
