# Self-adjointness for coordinate-block potentials

Let $N$ and $m$ be positive integers, let $d\in\{1,2,3\}$, and set $n=Nd$. For $1\le k\le m$, let $U_k$ be an orthogonal transformation of $\mathbb R^n$ and let $P_d$ denote projection onto the first $d$ coordinates. Suppose each real measurable potential $V_k$ on $\mathbb R^d$ can be written as $f_k+g_k$, where $g_k\in L^2(\mathbb R^d)$ and $f_k$ is essentially bounded and vanishes at infinity in the following sense: for each $\varepsilon>0$ there is an $R>0$ such that $|f_k(y)|\le\varepsilon$ for almost every $y$ with Euclidean norm $|y|\ge R$. Use Lebesgue measure throughout. Then the operator on $L^2(\mathbb R^n;\mathbb C)$ given by

$$H=-\Delta+\sum_{k=1}^m V_k(P_dU_kx),\qquad D(H)=H^2(\mathbb R^n;\mathbb C),$$

is self-adjoint. Here $\Delta$ is the sum of the second weak coordinate derivatives, the potential terms act by multiplication, and $H^2=W^{2,2}$ is taken componentwise for complex functions.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §11.1, Theorem 11.1, (11.8), p. 277.
