# Baur–Strassen theorem: computing a polynomial and all its partial derivatives within a constant factor of circuit size

In reverse-mode algorithmic differentiation, computing all $n$ first-order partial derivatives of a rational function or polynomial simultaneously costs at most a constant factor more arithmetic operations than computing the function itself.

**Theorem (Baur and Strassen, 1983).** Let $\mathbb{F}$ be a field, and consider arithmetic circuits (straight-line programs) over $\{+, -, \times, \div\}$ computing rational functions in $\mathbb{F}(x_1, \dots, x_n)$ (and in particular polynomials in $\mathbb{F}[x_1, \dots, x_n]$ when division-free). Define a *non-scalar* operation to be a multiplication with neither factor in $\mathbb{F}$, or a division whose denominator does not lie in $\mathbb{F}$. If $f \in \mathbb{F}(x_1, \dots, x_n)$ is computed by a circuit with $s_{\mathrm{ns}}$ non-scalar operations and $s_{\mathrm{tot}}$ total arithmetic gates, then there exists a multi-output arithmetic circuit computing the $(n + 1)$-tuple

$$
\left(f, \frac{\partial f}{\partial x_1}, \dots, \frac{\partial f}{\partial x_n}\right)
$$

simultaneously with at most $3 s_{\mathrm{ns}}$ non-scalar operations and at most $5 s_{\mathrm{tot}}$ total arithmetic gates (equivalently, $L_{\mathrm{ns}}(f, \nabla f) \le 3 L_{\mathrm{ns}}(f)$ and $L_{\mathrm{tot}}(f, \nabla f) \le 5 L_{\mathrm{tot}}(f)$).

## Depends on

- [Arithmetic circuit](arithmetic-circuit.md)
- [Circuit evaluation](evaluate-3.md)

## Proof depends on

None.

## Expansion

Extend the division-free, every-gate-charged [arithmetic circuits](arithmetic-circuit.md) with planned definition pages for circuits with division gates over $\mathbb{F}(x_1, \dots, x_n)$, non-scalar operation cost $L_{\mathrm{ns}}$, and formal partial derivatives $\partial / \partial x_i$. Prove the reverse-mode chain-rule induction on the gate sequence $g_1, \dots, g_t$ computing $f = g_t$: seed the output adjoint $a_t=1$. For $k<t$ in decreasing order, sum $a_j$ times the local derivative at each direct input slot of $g_j$ fed by $g_k$, counting repeated slots separately. A multiplication costs at most two reverse non-scalar multiplications. For $z=a/b$ with adjoint $u$, compute $v=u/b$ and contribute $v$ to the numerator and $-zv$ to the denominator. This uses at most two non-scalar operations, giving $L_{\mathrm{ns}}(f, \nabla f) \le 3 s_{\mathrm{ns}}$, while each gate contributes at most $4$ additional gates in the reverse pass, giving $L_{\mathrm{tot}}(f, \nabla f) \le 5 s_{\mathrm{tot}}$.

## Sources

- W. Baur and V. Strassen, "The complexity of partial derivatives", *Theoretical Computer Science* 22(3) (1983), 317–330.
- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer, 1997, Chapter 7, §7.2.
