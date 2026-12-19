# Flow order agrees with head-drop order on an admissible arc

Let $D$ be the signed head drop on a fixed arc. For a passive pipe use $D(q)=c\operatorname{sgn}(q)|q|^\alpha$ with $c,\alpha>0$, defined on $\mathbb R$ with $D(0)=0$. This includes the lossy bypass of a stopped pump with $\alpha=2$.

For a running pump at fixed speed $\omega$ use $D(q)=-(\lambda q^2+\mu\omega q+\nu\omega^2)$ on the operating interval $[a,b]$, where $0\le a\le b$, $\lambda<0$, $\mu,\nu\ge 0$ and $2\lambda a+\mu\omega<0$; the gain must be nonnegative.

For any admissible flows $x,y$ on the same arc with the same settings,

$$
x<y\quad\Longleftrightarrow\quad D(x)<D(y).
$$

## Depends on

- [Signed head drop for a pipe, running pump or lossy bypass](pipe-and-pump-head-drop.md)

## Proof depends on

- Strict increase of a positive real power on nonnegative inputs (`Real.rpow_lt_rpow` in Mathlib).

## Sources

- M. K. Singh and V. Kekatos, [*On the Flow Problem in Water Distribution Networks: Uniqueness and Solvers*](https://doi.org/10.1109/TCNS.2020.3029150), *IEEE Transactions on Control of Network Systems* **8** (2021), no. 1, 462–474. Locations in [arXiv:1901.03676v2](https://arxiv.org/pdf/1901.03676v2): §II, the operating range following (5), p. 2; §III, (8) and the paragraph on positive exponents following Theorem 1, p. 3.
