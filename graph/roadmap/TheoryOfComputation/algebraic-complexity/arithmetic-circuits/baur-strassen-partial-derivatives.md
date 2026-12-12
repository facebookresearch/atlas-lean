# Baur–Strassen theorem: computing a polynomial and all its partial derivatives in five times its circuit size

In reverse-mode algorithmic differentiation, computing all $n$ first-order partial derivatives of a multivariate polynomial simultaneously costs at most a constant factor more arithmetic operations than computing the polynomial itself.

**Theorem (Baur and Strassen, 1983).** Let $\mathbb{F}$ be a field and let $f \in \mathbb{F}[x_1, \dots, x_n]$ be a multivariate polynomial computed by an arithmetic circuit (straight-line program over $\{+, -, \times\}$, or with divisions over $\mathbb{F}(x_1, \dots, x_n)$) of size $s$ (counting non-scalar multiplications/divisions, or total gates). Then there exists an arithmetic circuit computing the $(n+1)$-tuple

$$
\left(f, \frac{\partial f}{\partial x_1}, \dots, \frac{\partial f}{\partial x_n}\right)
$$

simultaneously with at most $3s$ non-scalar multiplications/divisions and total gate size at most $5s$.

As a corollary over any field of characteristic $0$ (or characteristic $p \nmid d$), combining Baur–Strassen with Strassen's degree bound yields an $\Omega(n \log d)$ arithmetic circuit lower bound for computing the single power-sum polynomial $\sum_{i=1}^n x_i^d$.

## Depends on

- [Arithmetic circuit](arithmetic-circuit.md)
- [Circuit evaluation](evaluate-3.md)

## Proof depends on

- [Arithmetic circuit](arithmetic-circuit.md)
- [Circuit evaluation](evaluate-3.md)

## Expansion

Define formal partial derivatives $\partial / \partial x_i$ on $\mathbb{F}[x_1, \dots, x_n]$ and multi-output arithmetic circuits. Prove the reverse-mode chain-rule induction on the number of gates $s$: let $g_1, \dots, g_s$ be the gates of a circuit computing $f = g_s$; inductively compute $\partial g_s / \partial g_k$ from $k = s$ down to $k = 1$ using $\partial g_s / \partial g_k = \sum_{j > k} (\partial g_s / \partial g_j) (\partial g_j / \partial g_k)$, noting that each fan-in-2 gate $g_j = u \circ v$ contributes at most two terms (and at most $2$ multiplications and $2$ additions in the reverse pass, or $3$ operations for a division gate). Sum the gate counts to establish the $5s$ total-size and $3s$ multiplicative-size bounds.

## Sources

- W. Baur and V. Strassen, "The complexity of partial derivatives", *Theoretical Computer Science* 22(3) (1983), 317–330.
