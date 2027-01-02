# Arithmetic AC0: constant-depth arithmetic circuits with division and piecewise computation

Let $\mathbb F$ be a field and let $a,m:\mathbb N\to\mathbb N$ give the input and output counts, either of which may be zero. For each $n\ge 0$, let $f_n$ be a tuple of $m(n)$ rational functions in $a(n)$ variables over $\mathbb F$. The family belongs to **arithmetic $\mathrm{AC}^0_{\mathbb F}$** if there are $k,C,d\in\mathbb N$ such that for every $n$ a circuit computes $f_n$ with at most $C(n+1)^k$ wires and depth at most $d$.

The circuit is a finite directed acyclic graph. As in an [arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md), its sources are variables and field constants. Each internal gate sums or multiplies a nonempty list of operands of arbitrary length, or divides one operand by another. All gates must be defined in the field of rational functions: a divisor must not be identically zero, but it may vanish at individual assignments. Each output names a source or a gate and must equal the corresponding rational function in $f_n$.

Each operand occurrence counts as one wire, including repetitions. Output labels add no wires. Sources have depth zero; each internal gate has depth one more than the maximum depth of its operands. The bound $d$ applies to every gate, even one not used by an output.

In [piecewise arithmetic AC0](piecewise-arithmetic-ac0.md), division must be defined at every input. A $\mathrm{select}$ gate returns the first nonzero operand in order, or zero if all vanish. Univariate polynomial inputs and outputs are represented by coefficient vectors.

## Remarks

The source's claims beyond the statement above.

Functions such as the monic GCD are not rational: $\gcd(x - \alpha, x - \beta)$ is $x - \alpha$ if $\alpha = \beta$ and $1$ otherwise. For example, setting $t = \alpha - \beta$ and $b = t / \mathrm{select}(t, 1)$ (where the divisor is never zero, giving $b = 1$ if $\alpha \ne \beta$ and $b = 0$ if $\alpha = \beta$), the monic GCD $\gcd(x - \alpha, x - \beta) = b + (1 - b)(x - \alpha)$ is computed coefficientwise by a constant-depth piecewise circuit.

Neither extension adds power for polynomials of polynomial degree. A piecewise circuit computing a rational function $f$ can be replaced by an ordinary circuit of the same size, depth and fan-in, and over an infinite field a polynomial of degree $n^{O(1)}$ in $\mathrm{AC}^0_{\mathbb{F}}$ has a division-free $\mathrm{AC}^0_{\mathbb{F}}$ circuit (Strassen's division elimination in constant depth). Division-free circuits of constant depth and polynomial size can be unfolded into formulas of polynomial size, so for such polynomials $\mathrm{AC}^0_{\mathbb{F}}$ is the class of families computed by polynomial-size, constant-depth formulas with unbounded fan-in addition and multiplication gates and field constants on the edges.

## Sources

- ATLAS, `CSLibExt.Complexity.Algebraic.ArithmeticAC0`: `Cslib.Complexity.Algebraic.IsRationalArithmeticAC0` for the symbolic definition and `Cslib.Complexity.Algebraic.IsPiecewiseArithmeticAC0` for the piecewise variant.
- R. Andrews, A. Wigderson, "Constant-Depth Arithmetic Circuits for Linear Algebra Problems", arXiv:2404.10839v2 (2024), Section 2.2, Definitions 2.1–2.4, Lemma 2.5 and Theorem 2.13 (not read; unverified).
- N. Limaye, S. Srinivasan, S. Tavenas, "Superpolynomial lower bounds against low-depth algebraic circuits", ECCC TR21-081 (2021) (not read; unverified).
