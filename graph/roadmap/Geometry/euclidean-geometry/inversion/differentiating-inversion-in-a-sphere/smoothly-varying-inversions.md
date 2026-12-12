# Smooth dependence on the centre, radius and point

Let $E$ be a real normed vector space and $F$ a real inner product space. Let $n$ be a nonnegative integer or $\infty$. Suppose $c,x:E\to F$ and $R:E\to\mathbb R$ are of class $C^n$ over $\mathbb R$, and $x(a)\ne c(a)$ for every $a\in E$. Then the map

$$
a\longmapsto I_{c(a),R(a)}\bigl(x(a)\bigr)
$$

is of class $C^n$ on $E$, where $I_{b,r}$ denotes inversion with centre $b$ and real radius parameter $r$. No nonvanishing condition is imposed on $R$.

Source: Mathlib, [`ContDiff.inversion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Calculus.lean#L61 "ContDiff.inversion").
