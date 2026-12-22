# Conway functions

A Conway function maps each positive integer to a rational multiple determined by its residue modulo a fixed modulus, and stops when the orbit starting at $2$ reaches $1$.

**Definition.** Let $\gamma, \alpha_0, \beta_0, \dots, \alpha_{\gamma-1}, \beta_{\gamma-1}$ be positive integers such that $\beta_k \mid \gamma$ and $\beta_k \mid k\alpha_k$ for every $0 \le k < \gamma$. The *Conway function* $F \colon \mathbb{Z}_{>0} \to \mathbb{Z}_{>0}$ defined by this sequence is given for every positive integer $n$ by

$$
F(n) = \frac{n \alpha_k}{\beta_k}, \qquad k = n \bmod \gamma \in \{0, \dots, \gamma - 1\}.
$$

Write $F^0(x) = x$ and $F^{m+1}(x) = F(F^m(x))$ for $m \in \mathbb{N}$. The Conway function $F$ *stops* if there exists $m \in \mathbb{N}$ such that $F^m(2) = 1$.

The *Conway function stopping problem* takes as input a finite sequence of positive integers $\gamma, \alpha_0, \beta_0, \dots, \alpha_{\gamma-1}, \beta_{\gamma-1}$ satisfying $\beta_k \mid \gamma$ and $\beta_k \mid k\alpha_k$ for every $0 \le k < \gamma$, and asks whether the Conway function it defines stops.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 4.2, p. 199; also read in the full version arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Section 4.2.
