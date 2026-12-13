# McKelvey's multidimensional chaos theorem

Let $m\ge 2$, let $n\ge 3$ be odd, and let voters $1,\dots,n$ have Euclidean preferences on $\mathbb{R}^m$ with ideal points $x_1,\dots,x_n$. Let $P$ be the strict majority relation. If the majority core is empty, then for all $x,y\in\mathbb{R}^m$ there is a majority agenda path from $x$ to $y$: a finite sequence $x=z_0,z_1,\dots,z_k=y$ with

$$z_j\,P\,z_{j-1}\qquad\text{for every }j\in\{1,\dots,k\}.$$

## Expansion

1. Observe that if $z$ is far enough from $y$ relative to the ideal points, then every voter strictly prefers $y$ to $z$: whenever $\lVert z-x_i\rVert>\lVert y-x_i\rVert$ for all $i$, unanimity gives $y\,P\,z$. So it suffices to reach, from $x$, points arbitrarily far from the ideal points.
2. Use emptiness of the core to show that for every $z$ there is some direction and some majority coalition such that moving $z$ by reflection across a suitable hyperplane through the coalition's ideal points produces a point in $W(z)$.
3. Prove McKelvey's distance lemma: the reflection steps can be chosen so that the distance from a fixed center increases by at least a fixed positive amount whenever the current point lies outside a fixed bounded region, and from inside that region one can first move outside it.
4. Iterate the lemma to reach from $x$ a point $z$ with $\lVert z-x_i\rVert>\lVert y-x_i\rVert$ for every $i$, and finish with the unanimous step $y\,P\,z$ from step 1.

## Depends on

- [Euclidean spatial voting model and core](euclidean-spatial-voting-model-and-core.md)

## Sources

- Richard D. McKelvey, "Intransitivities in multidimensional voting models and some implications for agenda control", *Journal of Economic Theory* 12(3):472–482, 1976, [doi:10.1016/0022-0531(76)90040-5](https://doi.org/10.1016/0022-0531(76)90040-5).
