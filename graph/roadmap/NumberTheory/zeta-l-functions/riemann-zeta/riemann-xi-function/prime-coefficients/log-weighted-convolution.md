# Log-weighted von Mangoldt convolutions

Let $\Lambda$ be the von Mangoldt function. For real arithmetic functions write
$*$ for Dirichlet convolution: $(f*g)(n)=\sum_{ab=n}f(a)g(b)$ over positive
integers $a,b$ for $n\ge1$, with value zero at $n=0$. Write $\Lambda^{*j}$ for
the $j$-fold convolution power, with $\Lambda^{*0}$ equal to $1$ at $1$ and $0$
elsewhere. For each integer $j\ge0$ define the real arithmetic function

$$
D_j=(\Lambda\cdot\log)*\Lambda^{*j},
$$

where the dot denotes pointwise multiplication and $\log$ is the natural
logarithm with value $0$ at $0$.

## Depends on

- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/the-von-mangoldt-function/von-mangoldt-function.md)

## Sources

- Anthropic, *formal-math*, Zeta23 (2026), [`Zeta23.XiPrime.lamLogConv`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Defs.lean#L74-L76). Definition only; the [XiPrime checks](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/comparator-xiprime.json#L4-L12) do not name it separately.
- Mathlib, [`ArithmeticFunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Defs.lean#L48-L52), [`ArithmeticFunction.mul_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Defs.lean#L248-L256), [`ArithmeticFunction.one_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Defs.lean#L103-L107), [`ArithmeticFunction.pmul_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Zeta.lean#L105-L111) and [`ArithmeticFunction.log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean#L48-L53).
