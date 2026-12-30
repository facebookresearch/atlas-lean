# Invariant set functions from Følner filters

Let a group $G$ act on a measure space $(X,\Sigma,\mu)$. Suppose that
$\mu(\{x\in X:gx\in A\})=\mu(A)$ for every $g\in G$ and $A\in\Sigma$.
Let $\mathcal F$ be a proper filter on an index set $I$, and let
$F_i\subseteq X$ for $i\in I$. Suppose that along $\mathcal F$ the sets
$F_i$ are eventually measurable with $0<\mu(F_i)<\infty$ and that, for
each $g\in G$,

$$
\frac{\mu(gF_i\mathbin{\triangle}F_i)}{\mu(F_i)}
\longrightarrow 0 \quad\text{along }\mathcal F.
$$

Here $gA=\{gx:x\in A\}$ and $\triangle$ denotes symmetric difference.
On sets outside $\Sigma$, $\mu$ denotes the associated outer measure.

Then there is a function $m:\mathcal P(X)\to[0,\infty]$ such that

- $m(X)=1$;
- $m(A\cup B)=m(A)+m(B)$ whenever $A\subseteq X$ and $B\in\Sigma$ are disjoint;
- $m(gA)=m(A)$ for every $g\in G$ and every $A\subseteq X$.

## Sources

- Mathlib, [`IsFoelner.amenable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L196-L199).
