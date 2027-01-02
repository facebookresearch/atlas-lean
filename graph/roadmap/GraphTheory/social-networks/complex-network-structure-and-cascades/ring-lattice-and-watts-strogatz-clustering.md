# Clustering coefficient of ring lattices and Watts–Strogatz graphs

For integers $k \ge 1$ and $n > 3k$, the $2k$-regular ring lattice $C(n, 2k)$ has exact local clustering coefficient and global transitivity $C(0) = \frac{3(k - 1)}{2(2k - 1)}$. Under Watts–Strogatz rewiring with fixed $k \ge 1$ and $p \in [0, 1]$, the mean number of links between the neighbours of a vertex is $\frac{3}{2} k(k - 1)(1 - p)^3 + O(1/n)$ (Barrat–Weigt).

## Statement

Let $k \ge 1$ and $n > 3k$ be integers, and let $p \in [0, 1]$.

1. (**Exact ring-lattice clustering.**) In $C(n, 2k)$, every vertex $v$ has degree $2k$, its neighborhood induces exactly $\frac{3}{2} k(k - 1)$ edges, and both its local clustering coefficient $C_v$ and the graph's global transitivity $C = 3 \times (\text{triangles}) / (\text{connected triples})$ equal

    $$
    C(0) = \frac{3(k - 1)}{2(2k - 1)} = \frac{3(K - 2)}{4(K - 1)} \qquad (K = 2k).
    $$

    In particular, $C(0) = 0$ for $k = 1$ and $C(0) \to 3/4$ as $k \to \infty$. The bound $n > 3k$ matters: for instance, $C(5, 4) = K_5$ has $C(0) = 1 > 1/2$.

2. (**Watts–Strogatz clustering, Barrat–Weigt.**) In $\mathrm{WS}(n, 2k, p)$ with fixed $k \ge 1$ and $p \in [0, 1]$, the mean number of links between the neighbours of a vertex is $N_0 (1 - p)^3 + O(1/n)$, with $N_0 = \frac{3}{2} k(k - 1)$. Writing $\tilde{C}(p)$ for that mean divided by $k(2k - 1)$, the number of possible links at the mean degree $2k$,

    $$
    \tilde{C}(p) = \frac{3(k - 1)(1 - p)^3}{2(2k - 1)} + O\!\left(\frac{1}{n}\right) = C(0)(1 - p)^3 + O\!\left(\frac{1}{n}\right).
    $$

3. (**Newman–Watts shortcut transitivity.**) If instead $M \sim \mathrm{Bin}(kn, p)$ independent random shortcuts are added to $C(n, 2k)$ without deleting lattice edges, the limiting global transitivity is

    $$
    C_{\mathrm{NW}}(p) = \frac{3(k - 1)}{2(2k - 1) + 4kp(p + 2)}.
    $$

## Proof idea

For $n > 3k$, two neighbors $v + a$ and $v + b$ ($-k \le a < b \le k$, $a, b \ne 0$) are adjacent in $C(n, 2k)$ if and only if $b - a \le k$, because $n - (b - a) \ge n - 2k > k$. Counting pairs gives $\binom{k}{2}$ with $a, b > 0$, $\binom{k}{2}$ with $a, b < 0$, and $\sum_{d=2}^k (d - 1) = \binom{k}{2}$ with $a < 0 < b$, totaling $\frac{3}{2} k(k - 1)$ edges among $\binom{2k}{2} = k(2k - 1)$ neighbor pairs. Under Watts–Strogatz rewiring, the three coins of an original lattice triangle all fail with probability $(1 - p)^3$, and then the triangle survives. This is sufficient but not necessary: an edge also stays when its coin succeeds and its source is already adjacent to every other vertex, which can happen for $n = 7$, $k = 2$ and $0 < p < 1$. Triangles using at least one rewired edge contribute $O(1)$ total expectation. Each vertex retains its $k$ clockwise half-edges. Incoming choices depend on the current graph, so the number of incoming edges of a fixed vertex is in general not binomial (at $p = 0$ it is the constant $k$), and its mean degree need not be $2k$. For a uniformly sampled vertex the mean degree is exactly $2k$, because rewiring conserves the number $kn$ of edges.

The binomial and Poisson calculation is a heuristic: treat the counterclockwise edges kept as $\mathrm{Bin}(k, 1 - p)$ and the incoming rewired edges as an independent $\mathrm{Poi}(kp)$. This suggests $\operatorname{Var}(d_v) \approx kp(2 - p)$ and

$$
\mathbb{E}\!\left[\binom{d_v}{2}\right] \approx k(2k - 1) + \frac{1}{2} kp(2 - p).
$$

The Newman–Watts formula follows in the same way from $d_v \approx 2k + \mathrm{Poi}(2kp)$.

## Depends on

- [Ring lattice](../watts-strogatz-rewiring/ring-lattice.md)
- [Watts–Strogatz graph law](watts-strogatz-small-world-model.md)
- [Newman–Watts shortcut graph law](../watts-strogatz-rewiring/newman-watts.md)
- [Local clustering coefficient](../local-clustering-coefficient.md)

## Proof depends on

- [Ring lattice](../watts-strogatz-rewiring/ring-lattice.md)
- [Watts–Strogatz graph law](watts-strogatz-small-world-model.md)
- [Newman–Watts shortcut graph law](../watts-strogatz-rewiring/newman-watts.md)
- [Local clustering coefficient](../local-clustering-coefficient.md)

## Remarks

Barrat and Weigt note that a vertex's neighbours then share, on average, $N_0(1 - p)^3 + O(1/N)$ links. They then define $\tilde{C}(p)$ as the average count of links among a vertex's neighbours divided by the average count of links those neighbours could have, and obtain their equation (8), $\tilde{C}(p) = \frac{3(k - 1)}{2(2k - 1)}(1 - p)^3$. They report that its corrections are of order $1/N$ from simulations with $N = 50$ to $8000$. Their denominator is the mean of the number of possible links over the random degrees. The page divides by $k(2k - 1)$, the number of possible links at the mean degree $2k$.

## Sources

- A. Barrat and M. Weigt, ["On the properties of small-world network models"](https://doi.org/10.1007/s100510050067), *The European Physical Journal B* 13 (2000), 547–560, Section 3, Equations (3)–(5).
- M. E. J. Newman, [*Networks: An Introduction*](https://doi.org/10.1093/acprof:oso/9780199206650.001.0001), Oxford University Press, 2010, Section 15.1, Equations (15.7)–(15.10).
- D. J. Watts and S. H. Strogatz, ["Collective dynamics of 'small-world' networks"](https://doi.org/10.1038/30918), *Nature* 393 (1998), 440–442.
