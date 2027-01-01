# Strict Jensen inequality for averages

Let $\mu$ be a finite measure on a measurable space $X$, and let $E$ be a real Banach space. Let $S\subseteq E$ be closed and convex. Suppose $g:E\to\mathbb R$ is continuous and strictly convex on $S$ and $f:X\to E$ takes values in $S$ almost everywhere with respect to $\mu$. Assume that $f$ is Bochner integrable and $g\circ f$ is integrable with respect to $\mu$.

Write $A(h)=\mu(X)^{-1}\int_X h\,d\mu$ for the average of an integrable function $h$, with $A(h)=0$ when $\mu(X)=0$. Then at least one of the following holds:

- $f(x)=A(f)$ for $\mu$-almost every $x$.
- $g(A(f))<A(g\circ f)$.

## Sources

- [Mathlib, `StrictConvexOn.ae_eq_const_or_map_average_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Integral.lean#L266-L269).
