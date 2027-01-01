# A failed sum bound moves a Gaussian integer to the next octagonal stage

**Lemma (Graves, §3, proof of Theorem 1.2, v1 p. 7).** Let $x,y\in\mathbb Z$ with at least one of $x,y$ odd. For integers $k\ge 0$, put $w_{2k}=3\cdot 2^k$ and $w_{2k+1}=4\cdot 2^k$. Let $m$ be the least nonnegative integer for which $\max\{|x|,|y|\}\le w_m-2$. If $|x|+|y|>w_{m+1}-3$, then $x+yi$ belongs to $S_{m+1}\setminus S_m$, where $S_t$ is the set of Gaussian integers with at least one odd coordinate, larger absolute coordinate at most $w_t-2$, and sum of absolute coordinates at most $w_{t+1}-3$.

The sum excludes $x+yi$ from $S_m$. At stage $m+1$ the larger-coordinate bound still holds because $w_{m+1}\ge w_m$. The sum now fits because

$$
|x|+|y|\le 2(w_m-2)=w_{m+2}-4<w_{m+2}-3.
$$

## Depends on

- [The octagonal sets of Gaussian integers with an odd coordinate](odd-coordinate-octagons.md)

## Sources

- Hester Graves, [*The minimal Euclidean function on the Gaussian integers*](https://doi.org/10.1016/j.indag.2022.09.005), *Indagationes Mathematicae* **34** (2023), no. 1, 78–88. [arXiv:2110.13112v1](https://arxiv.org/pdf/2110.13112v1), Definition 1.1, p. 2, and §3, proof of Theorem 1.2, p. 7, case where the normalized sum exceeds $w_{m+1}-3$.
