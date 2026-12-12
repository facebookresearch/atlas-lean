# Turing-machine decision functions are weak call-by-value computable with polynomial time and linear space

Let $\Sigma$ be a finite alphabet with $\{\mathsf{true}, \mathsf{false}\} \subseteq \Sigma$, let $f : \Sigma^* \to \{\mathsf{true}, \mathsf{false}\}$, and let $T, S : \mathbb{N} \to \mathbb{N}$ with $T, S \in \Omega(n)$: there are a constant $c > 0$ and an $n_0 \in \mathbb{N}$ with $T(n) \ge c\,n$ and $S(n) \ge c\,n$ for all $n \ge n_0$. Suppose that a deterministic single-tape Turing machine in the model of Dal Lago and Accattoli, which starts with its input on its tape and leaves its output on that tape in its final state, computes $f$, with values read as one-letter words, in time $T$ and space $S$. Then $f$ is [computable by $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md), with strings encoded by their Scott encodings, in time $O(\mathrm{poly}(T(n)))$ and space $O(S(n))$: there are a polynomial $p$ and a constant $C$ such that $f$ is computable by $\mathsf{L}$ in time $n \mapsto p(T(n))$ and space $n \mapsto C\,S(n) + C$.

The hypothesis is the source's single-tape machine model; this page asserts nothing about machines with several tapes.

## Depends on

- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

- [Turing machines are simulated by weak call-by-value terms with linear overhead](turing-machines-are-simulated-by-weak-call-by-value-terms-with-linear-overhead.md)

## Expansion

Before this node becomes ready, add or link:

- The deterministic single-tape machine model of Dal Lago and Accattoli, with its tape alphabet, its representation of input and output on the tape, and its time and space measures (statement prerequisite).
- The Scott encoding of strings over $\Sigma$ as terms (Forster, Kunze and Roth, Section 5; Dal Lago and Accattoli, Section 4) (statement prerequisite).

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 1.2 (2) and its proof in Section 6, using Theorem 5.1 (Theorem 2 (2) and Theorem 23 of arXiv:1902.07515v1).
- Ugo Dal Lago and Beniamino Accattoli, "Encoding Turing Machines into the Deterministic Lambda-Calculus", arXiv:1711.10078, 2017: Section 5 and Theorem 5.5, for the single-tape model used here and the term that Theorem 5.1 takes; the published form of this encoding is Accattoli and Dal Lago, RTA 2012, LIPIcs 15, Theorem 6.1, stated for head reduction.
