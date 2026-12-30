# Minimal solutions of k-ordered quadratic word equations are linearly bounded

For each fixed $k$, every minimal solution of a $k$-ordered quadratic word equation has length at most a constant depending on $k$ times the length of the equation.

Let $k \ge 1$ be fixed, and let $\alpha = \beta$ be a [$k$-ordered quadratic word equation](k-ordered-quadratic-word-equations.md) over an alphabet $\Sigma$ of constants, under the source's standing convention that $\Sigma$ has at least two letters. A solution is a morphism $h : (\operatorname{var}(\alpha\beta) \cup \Sigma)^* \to \Sigma^*$ that fixes every constant and satisfies $h(\alpha)=h(\beta)$; variables may map to the empty word. Its length is $|h(\alpha)|$. It is **minimal** if no solution $h'$ has $|h'(\alpha)| < |h(\alpha)|$, with erasing solutions included. This is not the [length-minimality among nonerasing solutions](../word-equation-algorithms/minimal-solutions/length-minimal-solution.md) used elsewhere for general word equations.

Writing $n=|\alpha\beta|$, every minimal solution $h$ satisfies

$$
|h(\alpha)| \le n\,2^{2^{O(k^4)}}.
$$

Thus for each fixed $k$ there is a constant $C_k$ such that $|h(\alpha)| \le C_k n$ for every such equation and minimal solution. The estimate does not assert a bound polynomial in both $n$ and a variable input $k$.

## Depends on

- [$k$-ordered quadratic word equations](k-ordered-quadratic-word-equations.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Reducing a quadratic word equation to one in which every variable occurs twice](k-ordered-minimal-solution-steps/quadratic-equations-with-every-variable-twice.md)
- [Decomposing a k-ordered quadratic equation over disjoint variable sets](k-ordered-minimal-solution-steps/decomposition-over-disjoint-variable-sets.md)
- [Chains in minimal solutions of quadratic equations are bounded](k-ordered-minimal-solution-steps/chain-bound-for-quadratic-equations.md)

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Section 2 (solution length and minimality), Proposition 2 (removing once-occurring variables), Proposition 16 (chain and solution-length bounds in terms of the number of twice-occurring variables), Definition 18 and the following proof discussion (decomposition over disjoint sets of at most $k$ variables), and Proposition 19 (the stated bound).
