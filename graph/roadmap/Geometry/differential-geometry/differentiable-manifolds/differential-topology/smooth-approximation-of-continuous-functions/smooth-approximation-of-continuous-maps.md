# Smooth approximation of continuous maps

Let $E$ be a finite-dimensional real normed vector space, let $F$ be a real normed vector space, let $I$ be a model with corners on $E$, and let $M$ be a smooth ($C^\infty$) manifold modelled on $I$ that is Hausdorff and $\sigma$-compact. Let $n\in\mathbb{N}\cup\{\infty\}$. Let $f:M\to F$ be continuous and let $\varepsilon:M\to\mathbb{R}$ be continuous with $\varepsilon(x)>0$ for every $x$. Then there is a map $g:M\to F$ that is $C^n$ with respect to $I$ and the trivial model on $F$, such that

1. $\|g(x)-f(x)\|<\varepsilon(x)$ for every $x\in M$, and
2. the support of $g$ is contained in the support of $f$: $g(x)=0$ whenever $f(x)=0$.

Here the support of a function is the set where it is nonzero (not its closure).

## Sources

- Mathlib, [`Continuous.exists_contMDiff_approx`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothApprox.lean#L103 "Continuous.exists_contMDiff_approx").
