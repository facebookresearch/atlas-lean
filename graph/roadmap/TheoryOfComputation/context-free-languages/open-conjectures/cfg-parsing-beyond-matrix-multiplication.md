# Context-Free Grammar Recognition Beyond Matrix Multiplication

It is open whether every fixed context-free grammar admits a recognition algorithm running in time $O(n^{\omega - \varepsilon})$ on strings of length $n$, for some $\varepsilon > 0$, where $\omega$ is the exponent of square matrix multiplication; Valiant's 1975 parser runs in matrix-multiplication time.

Let $\omega$ be the exponent of square matrix multiplication over $\mathbb{Q}$, the infimum of the reals $w$ such that $n \times n$ matrices can be multiplied with $O(n^w)$ arithmetic operations. For a context-free grammar $G$ over a finite alphabet $\Sigma$, the recognition problem for $G$ asks, given $w \in \Sigma^n$, whether $w$ is derivable from the start symbol of $G$. Running times are on a word-RAM with $\Theta(\log n)$-bit words; the grammar is fixed, so its size is a constant.

**Question.** Is there a constant $\varepsilon > 0$ such that for every context-free grammar $G$ there is an algorithm that solves the recognition problem for $G$ in time $O(n^{\omega - \varepsilon})$?

Since $\omega$ is an infimum, Valiant's algorithm gives time $O(n^{\omega + \delta})$ for every $\delta > 0$ rather than $O(n^\omega)$. Many subclasses, such as regular and deterministic context-free languages, are recognized in linear time; the question is about all grammars. A related question asks for combinatorial algorithms (avoiding fast matrix multiplication) with running time $O(n^{3-\varepsilon})$.

## Depends on

- [Matrix multiplication exponent](../../algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Proof depends on

None.

## What would settle it

A positive answer is a recognizer with running time $O(n^{\omega-\varepsilon})$ for every grammar, uniform $\varepsilon$; by Abboud, Backurs and Vassilevska Williams it would give faster $k$-Clique detection than $n^{\omega k/3}$ for large $k$. A negative answer needs a superlinear lower bound for a fixed grammar beyond current techniques, or a conditional one, as in the cited sources.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Valiant reduces context-free recognition to Boolean matrix multiplication. Lee shows that a fast parser for a more general problem, with grammar size $\Omega(n^6)$, yields fast Boolean matrix multiplication. Abboud, Backurs and Vassilevska Williams give a constant-size grammar $G_C$ such that recognizing $L(G_C)$ in time $T(n)$ detects $k$-cliques in $n$-vertex graphs in time $O(T(n^{k/3+1}))$, so an $O(n^{\omega-\varepsilon})$ recognizer for $G_C$ would detect $k$-cliques in time $n^{(\omega/3 - \varepsilon/3)k + O(1)}$, below the $n^{\omega k/3}$ bound of the $k$-Clique hypothesis. Vassilevska Williams and Zamir claim, in an unrefereed preprint (arXiv:2611.09764v1), an algorithm detecting $k$-cliques in time $n^{(\omega/3 - c)k}$ for all large enough $k$ and a constant $c > 0$, which would refute that hypothesis; if correct, it removes the conditional evidence above but does not by itself give a faster recognizer for any context-free grammar.

## Sources

- L. G. Valiant, "General context-free recognition in less than cubic time", *Journal of Computer and System Sciences* 10(2) (1975) 308-315, [doi:10.1016/S0022-0000(75)80046-8](https://doi.org/10.1016/S0022-0000(75)80046-8).
- V. Vassilevska Williams, O. Zamir, "The k-Clique hypothesis is dead, for good", unrefereed preprint, arXiv:2611.09764v1.
- L. Lee, "Fast context-free grammar parsing requires fast Boolean matrix multiplication", *Journal of the ACM* 49(1) (2002) 1-15, [doi:10.1145/505241.505242](https://doi.org/10.1145/505241.505242).
- A. Abboud, A. Backurs, V. Vassilevska Williams, "If the current clique algorithms are optimal, so is Valiant's parser", *SIAM Journal on Computing* 47(6) (2018) 2527-2555, [doi:10.1137/16M1061771](https://doi.org/10.1137/16M1061771); arXiv:1504.01431v2, Theorem 1.
