# Geometric mixture formula

Let $0<p\le 1$. Write $G_p$ for the law in [A geometric measure on the number of failures](a-geometric-measure-on-the-number-of-failures.md),
so $G_p(\{n\})=p(1-p)^n$ for $n=0,1,\ldots$. Let $a$ be a sequence in a real Banach
space, integrable with respect to $G_p$. Then the geometric mixture of its values is

$$
\int_{\mathbb N} a(n)\,G_p(dn)=\sum_{n=0}^\infty p(1-p)^n a(n),
$$

with convergence over finite subsets of $\mathbb N$. The term at zero is $p\,a(0)$,
including when $p=1$.

## Sources

- Mathlib, [`ProbabilityTheory.hasSum_integral_geometricMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Geometric.lean#L110 "ProbabilityTheory.hasSum_integral_geometricMeasure").
