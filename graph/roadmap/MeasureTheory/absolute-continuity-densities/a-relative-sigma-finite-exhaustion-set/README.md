# A relative sigma-finite exhaustion set

Let $\mu$ and $\nu$ be measures on a measurable space $X$. Mathlib chooses a measurable set $S$ such that $\mu$ restricted to $S$ is sigma-finite (the space is covered by countably many sets of finite restricted mass), and every subset $T$ of $X\setminus S$ with $\nu(T)\ne0$ has $\mu(T)=\infty$. If no such set exists, the construction returns the empty set. The subset $T$ need not be measurable.

## Idea

Outside a successful choice of $S$, any piece of finite $\mu$-mass is invisible to $\nu$. This describes what remains after exhaustion without asserting that the chosen set is unique. If $\mu=0$, the whole space is an admissible choice; the definition need not choose that particular witness.

## Statements

- [Choosing the sigma-finite part relative to a second measure](choosing-the-sigma-finite-part-relative-to-a-sec.md)
