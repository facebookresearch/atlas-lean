# Solving a word-RAM problem on a parameterized domain

For each instance $x$, specify a list of natural size parameters, an integer input list of length $L(x)$, and a predicate on a verdict and an integer output sequence. Fix a program $P$, a natural slope $b$, a domain of instances, and a real-valued budget $T(x)$. The program solves the problem on that domain within $T$ if for **every** instance in the domain and **every** width admissible for $b$ and its size list, there exists a natural budget $t\le T(x)$ at which the run from instruction zero on the supplied list returns a verdict and final memory satisfying the predicate. Output entry $i\in\mathbb N$ is the signed word in cell $L(x)+i$ of that memory. No size header is added by this definition: the problem specifies the entire list.

## Depends on

- [Bounded execution of a restricted word-RAM program](bounded-word-ram-execution.md)
- [Initial memory for a list of input words](word-ram-input-memory.md)
- [Admissible word widths](admissible-word-width.md)

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`Admissible, output, Problem, Solves`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3275-L3313).
