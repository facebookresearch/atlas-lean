# The recurrent tiling problem

A *tile type* is a [Wang tile](../wang-tiles-and-valid-tilings.md) $t$, written as the 4-tuple $(\mathit{left}(t), \mathit{right}(t), \mathit{up}(t), \mathit{down}(t))$ of its colours on its west, east, north and south edges. For a finite set $\Theta$ of tile types, a *tiling* of $\mathbb N \times \mathbb N$ by $\Theta$ is a solution of the [quadrant tiling instance](quadrant-tiling-problem.md) $(\Theta, H_\Theta, V_\Theta)$ with $H_\Theta = \{(s, t) \in \Theta \times \Theta : \mathit{right}(s) = \mathit{left}(t)\}$ and $V_\Theta = \{(s, t) \in \Theta \times \Theta : \mathit{up}(s) = \mathit{down}(t)\}$: a function $\tau : \mathbb N \times \mathbb N \to \Theta$ such that, for all $i, j \in \mathbb N$,

$$
\mathit{right}(\tau(i, j)) = \mathit{left}(\tau(i + 1, j)) \quad\text{and}\quad \mathit{up}(\tau(i, j)) = \mathit{down}(\tau(i, j + 1)).
$$

The *wall* is the first column $\{(0, j) : j \in \mathbb N\}$. The *recurrent tiling problem* asks, given a finite set $\Theta$ of tile types and a tile type $t_0 \in \Theta$, whether some tiling $\tau$ of $\mathbb N \times \mathbb N$ by $\Theta$ has $\tau(0, j) = t_0$ for infinitely many $j \in \mathbb N$.

## Remarks

Gabelaia, Kurucz, Wolter and Zakharyaschev define: "A tile type is a 4-tuple of colours $t = (\mathit{left}(t), \mathit{right}(t), \mathit{up}(t), \mathit{down}(t))$. For a finite set $\Theta$ of tile types and a subset $X \subseteq \omega \times \omega$, we say that $\Theta$ tiles $X$ if there exists a function (called a tiling) $\tau$ from $X$ to $\Theta$ such that, for all $(i, j) \in X$, if $(i, j + 1) \in X$ then $\mathit{up}(\tau(i, j)) = \mathit{down}(\tau(i, j + 1))$ and if $(i + 1, j) \in X$ then $\mathit{right}(\tau(i, j)) = \mathit{left}(\tau(i + 1, j))$." (Section 5.3, p. 21 of the authors' copy), and state the problem: "given a finite set $\Theta$ of tile types and a $t_0 \in \Theta$, decide whether $\Theta$ tiles the $\omega \times \omega$-grid in such a way that $t_0$ occurs infinitely often on the wall." (proof of Theorem 4, p. 24), the wall being made of "the pairs of the form $(0, n)$" (Section 5.1, p. 15).

Harel describes a domino as "a $1 \times 1$ square, fixed in orientation, with edges parallel to the axes of $G$, and with colors associated with its edges. The type of a domino is the set of its four colors in the order (left, right, up, down)." (Section 2, p. 225), and states the same problem as "R5: Given $T$ and $d \in T$, can $T$ tile $G^+$ with $d$ occurring infinitely often in the first column?" (Section 6, p. 236), with "the integer grid $G = Z \times Z$" (p. 225) and "the positive quadrant $G^+$ of $G$" (p. 226).

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [The quadrant tiling problem](quadrant-tiling-problem.md)

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Products of 'transitive' modal logics", *Journal of Symbolic Logic* 70(3):993–1021, 2005, <https://doi.org/10.2178/jsl/1122038925>; read in the authors' copy at <https://kuag19.github.io/homepage/prod.pdf>, whose pages are used: Section 5.1, pp. 14–15 (the wall), Section 5.3, p. 21 (tile types and tilings), and the proof of Theorem 4, p. 24 (the recurrent tiling problem).
- D. Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1):224–248, 1986, <https://doi.org/10.1145/4904.4993>; read in the scan of the published article on the author's home page, <https://www.weizmann.ac.il/math/harel/sites/math.harel/files/users/user56/EffectiveTransformations.pdf>: Section 2, pp. 225–226 (dominoes, tiling and the positive quadrant), and Section 6, p. 236 (problem R5).
