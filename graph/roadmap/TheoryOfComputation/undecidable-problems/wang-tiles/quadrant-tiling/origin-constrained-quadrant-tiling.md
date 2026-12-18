# Origin-constrained infinite tiling of the quadrant

An origin-constrained infinite tiling problem fixes the available colors and the forbidden adjacent color pairs, and takes as input a finite prefix of the first column, not only the color at the origin.

**Definition.** Let $C$ be a finite set of colors, and let $H, V \subseteq C \times C$ be the forbidden horizontal and vertical pairs. For a finite nonempty sequence $c_0, \ldots, c_n$ in $C$, a solution is a function

$$
f : \mathbb{N}^2 \to C
$$

such that $f(0, i) = c_i$ for $0 \le i \le n$, $(f(i, j), f(i + 1, j)) \notin H$, and $(f(i, j), f(i, j + 1)) \notin V$ for all $i, j \in \mathbb{N}$. The origin-constrained infinite tiling problem asks whether such a solution exists.

Unlike the [quadrant tiling problem](quadrant-tiling-problem.md), it prescribes a prefix of the first column, and its sets $H$ and $V$ list the forbidden adjacent pairs rather than the allowed ones.

## Depends on

None.

## Proof depends on

None.

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): the opening of Section 6, p. 229.
