# Birkhoff–Hopf contraction theorem in Hilbert's projective metric

Every linear operator $K : \mathbb{R}^m_{>0} \to \mathbb{R}^n_{>0}$ with strictly positive entries is a strict contraction in Hilbert's projective metric $d_H$, with explicit contraction factor $\lambda(K) = \tanh(\Delta(K)/4) < 1$ determined by the projective diameter $\Delta(K)$ of its image.

**Theorem (Birkhoff, 1957; Hopf, 1963).** Let $K \in \mathbb{R}^{n \times m}_{>0}$ be a matrix with strictly positive entries ($K_{ij} > 0$ for all $i, j$), acting on the open positive orthants $\mathbb{R}^m_{>0}$ and $\mathbb{R}^n_{>0}$ equipped with [Hilbert's projective metric](../../../Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/hilbert-metric.md)

$$
d_H(x, y) := \log \frac{\max_j (x_j / y_j)}{\min_j (x_j / y_j)} \qquad (x, y \in \mathbb{R}^m_{>0}).
$$

Define the **projective diameter** of $K(\mathbb{R}^m_{>0})$ by

$$
\Delta(K) := \sup_{x, y \in \mathbb{R}^m_{>0}} d_H(K x, K y) = \max_{1 \le i, i' \le n,\ 1 \le j, j' \le m} \log \frac{K_{ij} K_{i' j'}}{K_{i j'} K_{i' j}} < \infty.
$$

Then for all $x, y \in \mathbb{R}^m_{>0}$,

$$
d_H(K x, K y) \le \lambda(K)\, d_H(x, y), \qquad \text{where } \lambda(K) := \tanh\!\left(\frac{\Delta(K)}{4}\right) = \frac{\sqrt{\eta(K)} - 1}{\sqrt{\eta(K)} + 1} < 1,
$$

with $\eta(K) := e^{\Delta(K)} = \max_{i, i', j, j'} \frac{K_{ij} K_{i' j'}}{K_{i j'} K_{i' j}} \ge 1$.

**Proof sketch.** Fix $x, y \in \mathbb{R}^m_{>0}$, scale so $m := \min_j (x_j / y_j) = 1$ and $M := \max_j (x_j / y_j) = e^{d_H(x, y)}$, and write $x - y \ge 0$, $M y - x \ge 0$. Comparing any two rows $i, i'$ of $K$ reduces the ratio $(K x)_i (K y)_{i'} / ((K x)_{i'} (K y)_i)$ to a fractional linear function of positive weights bounded by $\eta(K)$; concavity of $t \mapsto \log \frac{t + \sqrt{\eta}}{\sqrt{\eta} t + 1}$ yields $d_H(K x, K y) \le \frac{\sqrt{\eta} - 1}{\sqrt{\eta} + 1} \log M = \tanh(\Delta(K)/4)\, d_H(x, y)$.

## Depends on

- [Hilbert's projective metric](../../../Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/hilbert-metric.md)

## Proof depends on

- [Hilbert's projective metric](../../../Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/hilbert-metric.md)

## Sources

- G. Birkhoff, [*Extensions of Jentzsch's theorem*](https://doi.org/10.2307/1992971), Trans. Amer. Math. Soc. 85(1) (1957), 219–227.
- E. Hopf, [*An inequality for positive linear integral operators*](https://doi.org/10.1512/iumj.1963.12.12046), J. Math. Mech. 12(5) (1963), 683–692.
- J. Franklin and J. Lorenz, [*On the scaling of multidimensional matrices*](https://doi.org/10.1016/0024-3795(89)90490-4), Linear Algebra Appl. 114–115 (1989), 717–735: Section 2.
