# An open pushdown system that reads rows of letters from its stack

Let $\Lambda$ be a finite nonempty set of letters. The [open pushdown system](module-checking.md) $\mathcal S_\Lambda$ is defined as follows.

- *Stack symbols.* There are two, $\circ$ (plain) and $\bullet$ (marked). They have the same nonempty visible part, and only the invisible part says whether the symbol is marked. So the stack content depth is visible, and nothing else of the stack is.
- *Control states.* There are two *trunk* states $t_0$ and $t_1$ with the same visible part, where the invisible part says whether a marked symbol has been pushed, and one state $\lambda$ for each $\lambda \in \Lambda$, which is visible. The initial state is $t_0$.
- *Transitions.* In the trunk states: push $\circ$ and stay in the same state; in $t_0$ also push $\bullet$ and go to $t_1$; and, without changing the stack, go to $\lambda$ for any $\lambda \in \Lambda$. In a state $\lambda$ with a nonempty stack: pop the top symbol and go to $\lambda'$ for any $\lambda' \in \Lambda$. In a state $\lambda$ with empty stack there is no transition.
- *Environment.* All configurations are environment configurations.
- *Propositions.* $\mathsf t$ holds in the trunk states, $\lambda$ in the state $\lambda$, $\mathsf{mk}$ if the top stack symbol is $\bullet$, and $\mathsf{bot}$ if the stack is empty.

The mark is chosen once at most, at any position, and the environment cannot see where it is. After leaving the trunk a run reads one letter, chosen by the environment, for each symbol on the stack, from the top to the bottom, and one more letter when the stack is empty.

## Depends on

- [Module checking](module-checking.md)

## Expansion

A good expansion first compares the system with the one in Section 4.1 of Bozzelli's paper and checks that it is stable in the sense used there.

## Sources

- L. Bozzelli, *New results on pushdown module checking with imperfect information*, in GandALF 2011, Electronic Proceedings in Theoretical Computer Science 54 (2011), 162–177, <https://doi.org/10.4204/EPTCS.54.12>, Section 2, in the numbering of arXiv:1106.1239v1 (not read; unverified), for open pushdown systems.

The system is defined here.
