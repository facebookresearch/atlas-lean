# Branching bound of a transition relation

For a nondeterministic Turing machine $M$ with $k\in\mathbb N$ work tapes, consider each
running state $q$, input symbol $\sigma$ and $k$-tuple $\tau$ of work symbols. Each symbol
may also be blank. Let $A(q,\sigma,\tau)$ be the set of actions that the transition
relation allows for these readings in state $q$. The *branching bound* of $M$ is

$$
\sup_{q,\sigma,\tau}|A(q,\sigma,\tau)|\quad\text{in }\mathbb N\cup\{\infty\},
$$

where an infinite set has size $\infty$. The count is of actions, not distinct successor
vertices.
