# Nondeterministic time hierarchy for constructible time bounds

Let $f,g:\mathbb N\to\mathbb N$ be time-constructible bounds. A bound $h$ here is at least linear and its value $h(n)$ in binary can be computed on inputs of length $n$ in time $O(h(n))$. If $f(n+1)=o(g(n))$ as $n\to\infty$, there exists a language $L$ of binary strings such that

$$
L\in\mathrm{NTIME}(g)\setminus\mathrm{NTIME}(f).
$$

Here $\mathrm{NTIME}(h)$ denotes the languages decidable by a nondeterministic multitape Turing machine in time $O(h(n))$.

## Expansion

Separate the constant-overhead universal nondeterministic simulation from the bounded diagonal machine in the proof of Theorem 5. The simulation and the agreement argument along successive extensions of an input need their own graph pages.

## Depends on

- [Nondeterministic time classes](../../../../complexity-classes/time-and-space-complexity-classes/ntime.md)

## Proof depends on

The constant-overhead universal nondeterministic simulation used in the cited proof.

## Sources

- Mark Bun, [“Hierarchy Theorems, Padding, Ladner’s Theorem”](https://cs-people.bu.edu/mbun/courses/535_F23/lectures/lec5.pdf), Boston University, Fall 2023, Definition 2 and Theorem 5, pp. 1 and 3–4.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, chapter on diagonalization; [authors’ web draft](https://theory.cs.princeton.edu/complexity/book.pdf), §3.3, Theorem 3.3; Remark 1.5 for time constructibility.
