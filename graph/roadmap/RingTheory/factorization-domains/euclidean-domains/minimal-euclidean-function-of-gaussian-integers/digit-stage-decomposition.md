# Disjoint decomposition of Gaussian digit stages by common powers of two

**Theorem (Graves, Theorem 2.2, v1 p. 2).** For each integer $n\ge 0$, let $B_n$ consist of the Gaussian integers expressible as $\sum_{s=0}^{n} c_s(1+i)^s$ with $c_s\in\{0,1,-1,i,-i\}$. Set $w_{2k}=3\cdot 2^k$ and $w_{2k+1}=4\cdot 2^k$ for integers $k\ge 0$. For each integer $t\ge 0$, let $S_t$ consist of the Gaussian integers $x+yi$ with at least one odd coordinate, $\max\{|x|,|y|\}\le w_t-2$, and $|x|+|y|\le w_{t+1}-3$. Then

$$
B_n\setminus\{0\}=\bigsqcup_{j=0}^{\lfloor n/2\rfloor}2^j S_{n-2j}.
$$

Here $2^j S_{n-2j}$ consists of the multiples $2^j z$ with $z\in S_{n-2j}$. In the summand indexed by $j$, the largest power of two dividing both coordinates is exactly $2^j$.

## Depends on

- [Nonzero elements of Gaussian digit stages are sublevel sets of the least Euclidean function](digit-stage-sublevels.md), for the digit-stage notation.
- [The octagonal sets of Gaussian integers with an odd coordinate](odd-coordinate-octagons.md)

## Sources

- Hester Graves, [*The minimal Euclidean function on the Gaussian integers*](https://doi.org/10.1016/j.indag.2022.09.005), *Indagationes Mathematicae* **34** (2023), no. 1, 78–88. [arXiv:2110.13112v1](https://arxiv.org/pdf/2110.13112v1), §2, Theorem 2.2, pp. 2–4.
