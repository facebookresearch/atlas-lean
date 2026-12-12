# Ekeland–Hofer capacities of symplectic ellipsoids

The Ekeland–Hofer capacities of a symplectic ellipsoid are given explicitly by sorting all positive integer multiples of its principal cross-sectional areas, providing higher-order obstructions to symplectic embeddings beyond volume and Gromov width.

For $n \ge 1$ and positive reals $0 < a_1 \le a_2 \le \cdots \le a_n$, define the open **symplectic ellipsoid** in $(\mathbb R^{2n}, \omega_0)$ by

$$
E(a_1, \dots, a_n) = \left\{(x_1, y_1, \dots, x_n, y_n) \in \mathbb R^{2n} : \sum_{j=1}^n \frac{\pi(x_j^2 + y_j^2)}{a_j} < 1\right\}.
$$

Let $N(a_1, \dots, a_n) = (m_1 \le m_2 \le \cdots)$ denote the nondecreasing sequence obtained by arranging the multiset $\{d \cdot a_j : d \in \mathbb Z_{\ge 1},\; 1 \le j \le n\}$ with multiplicity.

1. For every integer $k \ge 1$, the $k$-th Ekeland–Hofer capacity of the ellipsoid equals the $k$-th term of this spectrum:

    $$
    c_k^{\mathrm{EH}}\bigl(E(a_1, \dots, a_n)\bigr) = m_k.
    $$

    In particular, for the ball $B^{2n}(r) = E(\pi r^2, \dots, \pi r^2)$, $c_k^{\mathrm{EH}}(B^{2n}(r)) = \lceil k/n \rceil \cdot \pi r^2$, while for the cylinder $Z^{2n}(r)$, $c_k^{\mathrm{EH}}(Z^{2n}(r)) = k\,\pi r^2$.

2. **Symplectic classification of ellipsoids:** Two ellipsoids $E(a_1, \dots, a_n)$ and $E(b_1, \dots, b_n)$ are symplectomorphic if and only if $(a_1, \dots, a_n) = (b_1, \dots, b_n)$, and any symplectic embedding $E(a_1, \dots, a_n) \hookrightarrow E(b_1, \dots, b_n)$ implies $N_k(a) \le N_k(b)$ for every $k \ge 1$.

## Depends on

- [Symplectic capacity axioms](symplectic-capacity-axioms.md)
- [Ekeland–Hofer capacities](ekeland-hofer-capacities.md)

## Proof depends on

- [Ekeland–Hofer capacities](ekeland-hofer-capacities.md)

## Sources

- I. Ekeland and H. Hofer, *Symplectic topology and Hamiltonian dynamics II*, Math. Z. 203 (1990), 553–567, Proposition 4 and Corollary 1, [doi:10.1007/BF02570756](https://doi.org/10.1007/BF02570756).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.1 (Spectrum of Ekeland–Hofer capacities on ellipsoids).
