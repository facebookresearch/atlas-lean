# Baur–Strassen theorem: computing a polynomial and all its partial derivatives within a constant factor of circuit size

In reverse-mode algorithmic differentiation, computing all $n$ first-order partial derivatives of a rational function or polynomial simultaneously costs at most a constant factor more arithmetic operations than computing the function itself.

**Theorem (Baur and Strassen, 1983).** Let $\mathbb{F}$ be a field, and consider arithmetic circuits (straight-line programs) over $\{+, -, \times, \div\}$ computing rational functions in $\mathbb{F}(x_1, \dots, x_n)$ (and in particular polynomials in $\mathbb{F}[x_1, \dots, x_n]$ when division-free). Define a *non-scalar* operation to be a multiplication with neither factor in $\mathbb{F}$, or a division whose denominator does not lie in $\mathbb{F}$. If $f \in \mathbb{F}(x_1, \dots, x_n)$ is computed by a circuit with $s_{\mathrm{ns}}$ non-scalar operations and $s_{\mathrm{tot}}$ total arithmetic gates, then there exists a multi-output arithmetic circuit computing the $(n + 1)$-tuple

$$
\left(f, \frac{\partial f}{\partial x_1}, \dots, \frac{\partial f}{\partial x_n}\right)
$$

simultaneously with at most $3 s_{\mathrm{ns}}$ non-scalar operations and at most $5 s_{\mathrm{tot}}$ total arithmetic gates (equivalently, $L_{\mathrm{ns}}(f, \nabla f) \le 3 L_{\mathrm{ns}}(f)$ and $L_{\mathrm{tot}}(f, \nabla f) \le 5 L_{\mathrm{tot}}(f)$).

As a corollary over any field of characteristic $0$ (or characteristic $p \nmid d$), combining Baur–Strassen with Strassen's degree bound yields an $\Omega(n \log d)$ non-scalar complexity lower bound for computing the single power-sum polynomial $\sum_{i=1}^n x_i^d$.

## Depends on

- [Arithmetic circuit](arithmetic-circuit.md)
- [Circuit evaluation](evaluate-3.md)

## Proof depends on

None.

## Expansion

Add planned definition pages extending [division-free arithmetic circuits](arithmetic-circuit.md) (which models division-free arithmetic circuits charging every gate rather than circuits with division gates and non-scalar cost) to arithmetic circuits with divisions over $\mathbb{F}(x_1, \dots, x_n)$, non-scalar operation cost $L_{\mathrm{ns}}$, and formal partial derivatives $\partial / \partial x_i$. Prove the reverse-mode chain-rule induction on the gate sequence $g_1, \dots, g_t$ computing $f = g_t$: inductively compute $\partial g_t / \partial g_k$ from $k = t$ down to $k = 1$ using $\partial g_t / \partial g_k = \sum_{j > k} (\partial g_t / \partial g_j) (\partial g_j / \partial g_k)$. Verify separately that each non-scalar multiplication contributes at most $2$ reverse non-scalar multiplications (and each non-scalar division at most $2$–$3$), giving $L_{\mathrm{ns}}(f, \nabla f) \le 3 s_{\mathrm{ns}}$, while each gate contributes at most $4$ additional gates in the reverse pass, giving $L_{\mathrm{tot}}(f, \nabla f) \le 5 s_{\mathrm{tot}}$.

## Sources

- W. Baur and V. Strassen, "The complexity of partial derivatives", *Theoretical Computer Science* 22(3) (1983), 317–330.
- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer, 1997, Chapter 7, §7.2.
