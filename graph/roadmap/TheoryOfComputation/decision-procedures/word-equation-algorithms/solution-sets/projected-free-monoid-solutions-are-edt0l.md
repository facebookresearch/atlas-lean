# Projected solutions of a free-monoid equation form an EDT0L language

Let $U=V$ be a word equation over a finite nonempty alphabet $A$ of constants and a disjoint finite set $\Omega$ of variables. Choose distinct variables $X_1,\ldots,X_k$ from $\Omega$ in the order in which their values are to be read. A solution $\sigma$ fixes the constants, assigns words of $A^*$ (including the empty word) to the variables, and makes $\sigma(U)$ and $\sigma(V)$ equal **as words**. Let $\#$ be a letter outside $A$.

There is a finite alphabet $C\supseteq A\cup\{\#\}$ and a nondeterministic finite automaton $\mathcal A$ over endomorphisms of $C^*$ such that

$$
\{\sigma(X_1)\#\cdots\#\sigma(X_k):\sigma\text{ solves }U=V\}
=\{h(\#):h\in L(\mathcal A)\}.
$$

Here $L(\mathcal A)$ consists of the composites labeling accepting paths, with the last label applied first. Thus the language on the left is EDT0L over $A\cup\{\#\}$. With no selected variables, the empty tuple is encoded by the empty word: the language is $\{\varepsilon\}$ if there is a solution and is empty otherwise. The automaton can be computed in nondeterministic space $O(n\log n)$ bits, where $n=|U|+|V|+|A|+|\Omega|$ for this single equation without constraints.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [EDT0L language](edt0l-language.md)

## Proof depends on

- [Coding self-involuting constants](coding-self-involuting-constants.md)
- [The initial equation with protected variables](initial-equation-with-protected-variables.md)
- [The extended-equation graph and its finite control](extended-equation-graph-and-finite-control.md)
- [An accepting path recovers a solution](accepting-path-recovers-a-solution.md)
- [Every initial solution reaches a final vertex](initial-solution-reaches-a-final-vertex.md)
- [Extracting the selected fields from a final vertex](final-vertex-output-extraction.md)

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015, pp. 134–145. [Full conference version](https://arxiv.org/abs/1502.03426v3), Theorem 2 and its input-size convention, §§1.2–1.3 and 3.1: take one free-monoid factor $A^*$, one equation and no rational constraints. Section 3.1 assumes the ambient monoid is infinite, hence the nonempty alphabet here. Every word in this factor is reduced in the normal form of §3.1.
- The same authors, [journal version](https://doi.org/10.1142/S0218196716500363), *International Journal of Algebra and Computation* 26 (2016), 843–886; [arXiv:1508.02149v2](https://arxiv.org/abs/1508.02149v2), §2, immediately before Corollary 5, for the empty-tuple convention.
