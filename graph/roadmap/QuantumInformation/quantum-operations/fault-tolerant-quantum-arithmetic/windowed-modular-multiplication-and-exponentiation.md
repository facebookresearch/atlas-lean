# Windowed modular multiplication and exponentiation

Windowed modular exponentiation partitions the $m$-bit exponent into windows of width $c_e$ and the $n$-bit multiplicand into windows of width $c_m$, merging both into QROM table lookups of size $2^{c_e + c_m}$ followed by a single $n$-bit addition per window pair.

Let $N \ge 3$ be an $n$-bit odd modulus ($2^{n-1} \le N < 2^n$), let $a \in (\mathbb{Z}/N\mathbb{Z})^\times$, let $e = \sum_{j=0}^{m-1} e_j 2^j$ be an $m$-bit quantum exponent register, and fix positive integer window widths $c_e \in \{1, \dots, m\}$ and $c_m \in \{1, \dots, n\}$.

**(1) Exponent and multiplicand windowing.** Decompose the exponent into $M_e = \lceil m / c_e \rceil$ contiguous blocks $e^{(u)} \in \{0, \dots, 2^{c_e} - 1\}$ so that $e = \sum_{u=0}^{M_e - 1} e^{(u)} 2^{u c_e}$, and decompose the $n$-bit register $x \in \{0, \dots, N - 1\}$ into $M_m = \lceil n / c_m \rceil$ blocks $x^{(v)} \in \{0, \dots, 2^{c_m} - 1\}$ so that $x = \sum_{v=0}^{M_m - 1} x^{(v)} 2^{v c_m}$.

**(2) Merged $(c_e, c_m)$ lookup tables and stage structure.** For each exponent window $u \in \{0, \dots, M_e - 1\}$, write $g_u(e^{(u)}) := a^{e^{(u)} 2^{u c_e}} \bmod N \in (\mathbb{Z}/N\mathbb{Z})^\times$ and its modular inverse $g_u^{-1}(e^{(u)}) := (g_u(e^{(u)}))^{-1} \bmod N$. For each multiplicand window $v \in \{0, \dots, M_m - 1\}$, define the forward and inverse classical lookup tables of size $L = 2^{c_e + c_m}$:

$$
T_{u, v}\bigl(e^{(u)}, x^{(v)}\bigr) := \bigl(g_u(e^{(u)}) \cdot x^{(v)} 2^{v c_m}\bigr) \bmod N, \qquad T_{u, v}^{\mathrm{inv}}\bigl(e^{(u)}, y^{(v)}\bigr) := \bigl(g_u^{-1}(e^{(u)}) \cdot y^{(v)} 2^{v c_m}\bigr) \bmod N.
$$

Out-of-place modular multiplication $|e^{(u)}\rangle |x\rangle |0\rangle \mapsto |e^{(u)}\rangle |x\rangle |g_u(e^{(u)}) x \bmod N\rangle$ iterates over $v = 0, \dots, M_m - 1$:

1. Execute a QROM lookup of $T_{u, v}(e^{(u)}, x^{(v)})$ into an $n$-qubit temporary register;
2. Add the temporary register modulo $N$ into the accumulator using a ripple-carry quantum adder;
3. Uncompute the temporary register by measurement-based / QROM unlookup.

Swapping $|x\rangle$ with the accumulator $|y\rangle$ and subtracting the $M_m$ lookup-add stages using $T_{u, v}^{\mathrm{inv}}(e^{(u)}, y^{(v)})$ completes the in-place modular multiplication for window $u$.

## Depends on

- [Quantum read-only memory (QROM) unary-iteration table lookup](qrom-unary-iteration-table-lookup.md)
- [Gidney $4n - 4$ $T$-gate ripple-carry quantum adder](gidney-4n-t-ripple-carry-quantum-adder.md)
- [Reversible modular multiplication by a constant unit](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/reversible-modular-multiplication-by-a-constant-unit.md)

## Proof depends on

- [Quantum read-only memory (QROM) unary-iteration table lookup](qrom-unary-iteration-table-lookup.md)
- [Gidney $4n - 4$ $T$-gate ripple-carry quantum adder](gidney-4n-t-ripple-carry-quantum-adder.md)

## Sources

- C. Gidney and M. Ekerå, *How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits*, Quantum 5 (2021), 433, Section 2. [https://doi.org/10.22331/q-2021-04-15-433](https://doi.org/10.22331/q-2021-04-15-433)
