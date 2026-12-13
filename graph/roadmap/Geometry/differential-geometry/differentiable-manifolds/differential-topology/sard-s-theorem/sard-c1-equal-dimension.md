# Sard's theorem for $C^1$ maps between spaces of equal dimension

Let $n \ge 1$, let $U \subseteq \mathbb{R}^n$ be open, and let $g \colon U \to \mathbb{R}^n$ be continuously differentiable. Then the set of critical values

$$
g\bigl(\{x \in U : \det Dg(x) = 0\}\bigr)
$$

has Lebesgue measure zero in $\mathbb{R}^n$.

## Remarks

The page [Sard's theorem on open subsets of finite-dimensional spaces](sard-euclidean-open.md) assumes that the map is $C^\infty$ and allows different dimensions; when the dimensions of the source and the target are equal, continuous differentiability suffices.

## Expansion

1. *Localization.* Cover $U$ by countably many closed cubes contained in $U$; it suffices to show that the critical values coming from one such cube $Q$ form a null set.
2. *Uniform first-order approximation.* By uniform continuity of $Dg$ on $Q$, for every $\varepsilon > 0$ there is $\delta > 0$ such that on every subcube of $Q$ of side $s \le \delta$, the map $g$ differs from its first-order approximation at any point of the subcube by at most $\varepsilon \sqrt{n}\, s$.
3. *Critical subcubes.* If such a subcube contains a critical point $x_0$, then $Dg(x_0)$ maps it into an affine hyperplane, so $g$ maps the subcube into a slab of width at most $2 \varepsilon \sqrt{n}\, s$ around a hyperplane, inside a ball of radius proportional to $s$. Its image therefore has measure at most $C \varepsilon s^n$, with $C$ depending only on $n$ and a bound for $Dg$ on $Q$.
4. *Summation.* Summing over a grid of subcubes of side $s \le \delta$ bounds the measure of the critical values coming from $Q$ by $C \varepsilon \operatorname{vol}(Q)$; letting $\varepsilon \to 0$ gives measure zero.

## Sources

- Arthur Sard, "The measure of the critical values of differentiable maps", *Bulletin of the American Mathematical Society* 48:883–890, 1942, Theorem 4.1 (the case in which the dimension of the source is at most that of the target, for maps of class $C^q$ with $q \ge 1$).
