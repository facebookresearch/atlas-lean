# Mutual default negation has exactly two stable models

Let $p=0$ and $q=1$. Let $P$ consist, in order, of $p\leftarrow\mathit{not}\ q$ and $q\leftarrow\mathit{not}\ p$. For every finite set $M$ of natural numbers, $M$ is a stable model of $P$ if and only if $M=\{p\}$ or $M=\{q\}$. The reduct at $\{p\}$ consists only of the fact $p\leftarrow$ and has least model $\{p\}$; the reduct at $\{q\}$ consists only of the fact $q\leftarrow$ and has least model $\{q\}$. The reduct at $\varnothing$ consists of the facts $p\leftarrow$ and $q\leftarrow$, in that order, and has least model $\{p,q\}$. The reduct at $\{p,q\}$ has no rules and has least model $\varnothing$.

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.1 (Proposition 3.1 and its Corollary: a program has no answer set, or only the inconsistent one, or consistent answer sets only) and Section 3.8 (normal programs without answer sets).
- M. Gelfond and V. Lifschitz, "The stable model semantics for logic programming", in *Logic Programming: Proceedings of the Fifth International Conference and Symposium*, MIT Press, 1988, pp. 1070–1080, <https://www.cs.utexas.edu/~vl/papers/stable.ps>, Section 2 (the definition of stable models) and Section 3 (the examples).
