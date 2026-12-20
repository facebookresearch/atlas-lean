# Zudilin's well-poised derivative linear forms in odd zeta values

Let $q$ and $r$ be positive odd integers with $q \ge r + 4$, and let $\mathbf{h} = (h_0; h_1, \dots, h_q)$ be positive integers satisfying $h_1 \le h_2 \le \dots \le h_q < \frac{1}{2} h_0$ and $\sum_{j=1}^{q} h_j \le \frac{q - r}{2} h_0$. Define the rational function

$$
R(t) = (h_0 + 2t)\, \prod_{j=1}^{r} \frac{(t + 1)_{h_j - 1} (t + h_0 - h_j + 1)_{h_j - 1}}{(h_j - 1)!^2} \prod_{j=r+1}^{q} \frac{(h_0 - 2 h_j)!}{(t + h_j)_{h_0 - 2 h_j + 1}}
$$

and the derivative series $F(\mathbf{h}) = \frac{1}{(r - 1)!} \sum_{t = 1 - h_1}^{\infty} R^{(r - 1)}(t)$. Set $m_0 = \max\{h_r - 1,\ h_0 - 2 h_{r+1}\}$ and $m_j = \max\{m_0,\ h_0 - h_1 - h_{r+j}\}$ ($1 \le j \le q - r$). For each prime $p \in (\sqrt{h_0}, m_{q-r}]$ and each integer $k \in [h_{r+1}, h_0 - h_{r+1}]$, define

$$
\nu_{k, p} = \sum_{j=1}^{r} \left(\left\lfloor \frac{k - 1}{p} \right\rfloor + \left\lfloor \frac{h_0 - k - 1}{p} \right\rfloor - \left\lfloor \frac{k - h_j}{p} \right\rfloor - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor - 2\left\lfloor \frac{h_j - 1}{p} \right\rfloor\right) + \sum_{j=r+1}^{q} \left(\left\lfloor \frac{h_0 - 2 h_j}{p} \right\rfloor - \left\lfloor \frac{k - h_j}{p} \right\rfloor - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor\right),
$$

set $\nu_p = \min_{h_{r+1} \le k \le h_0 - h_{r+1}} \nu_{k, p}$, and let $\Phi(\mathbf{h}) = \prod_{\sqrt{h_0} < p \le m_{q-r}} p^{\nu_p}$ (Zudilin 2004, eq. (8.8)–(8.9)). Then

$$
D_{m_1}^r D_{m_2} \cdots D_{m_{q-r}}\, \Phi(\mathbf{h})^{-1}\, F(\mathbf{h}) \in \mathbb{Z}\zeta(q - 2) + \mathbb{Z}\zeta(q - 4) + \dots + \mathbb{Z}\zeta(r + 2) + \mathbb{Z},
$$

where $D_m = \operatorname{lcm}\{1, \dots, m\}$. In particular, taking $r = 3$ eliminates $\zeta(3)$ and produces rational linear forms in $1, \zeta(5), \zeta(7), \dots, \zeta(q - 2)$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Arithmetic cancellation factor $\Phi_n$ via $p$-adic valuations](arithmetic-cancellation-factor-phi.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Arithmetic cancellation factor $\Phi_n$ via $p$-adic valuations](arithmetic-cancellation-factor-phi.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)

## Proof route

Write $R(t)$ as $(h_0 + 2t)$ times a product of Nesterenko elementary bricks $R(a, b; t)$ (Zudilin 2004, §7). Because $\sum_{j=1}^{q} h_j \le \frac{q-r}{2} h_0$, one has $R(t) = O(t^{-2})$ and $R(-t - h_0) = -R(t)$ (since $q + r$ is even). Expanding $R(t) = \sum_{j=r+1}^{q} \sum_{k=h_j}^{h_0 - h_j} B_{jk} (t + k)^{-(j-r)}$ and differentiating $(r-1)$ times shifts pole orders to $j - 1 \in \{r, \dots, q - 1\}$, yielding $F(\mathbf{h}) = \sum_{j=r+1}^{q} A_{j-1} \zeta(j - 1) - A_0$ where $A_r = 0$ by $R(t) = O(t^{-2})$ and $A_{j-1} = 0$ for every odd $j$ by the symmetry $B_{j, h_0 - k} = (-1)^j B_{jk}$. Applying the Leibniz rule together with the $p$-adic brick valuation bounds (Zudilin Lemmas 15–18) establishes $v_p(B_{jk}) \ge -(q - j) + \nu_{k, p}$ for every $p > \sqrt{h_0}$, hence the $\Phi(\mathbf{h})$-reduced integrality inclusion.

## Sources

- W. Zudilin, [*Arithmetic of linear forms involving odd zeta values*](https://doi.org/10.5802/jtnb.447), *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291 ([arXiv:math/0206176v2](https://arxiv.org/abs/math/0206176v2)), §7–§8, Lemmas 15–19.
- W. Zudilin, [*One of the numbers $\zeta(5)$, $\zeta(7)$, $\zeta(9)$, $\zeta(11)$ is irrational*](https://doi.org/10.1070/RM2001v056n04ABEH000427), *Russian Mathematical Surveys* 56 (2001), no. 4, pp. 774–776.
