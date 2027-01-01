# Piecewise arithmetic AC0

Let $\mathbb F$ be a field and let $a,m:\mathbb N\to\mathbb N$ specify the input and output counts, allowing zero. A family of functions $g_n:\mathbb F^{a(n)}\to\mathbb F^{m(n)}$ is **computable piecewise in $\mathrm{AC}^0_{\mathbb F}$** if there exist $k,C,d\in\mathbb N$ such that for every $n\ge 0$ a piecewise circuit computes $g_n$ using at most $C(n+1)^k$ wires and depth at most $d$.

A piecewise circuit is a finite directed acyclic graph with variables and field constants as sources. A gate may add, multiply or select from a nonempty ordered list of any length, or divide one operand by another. Selection returns the first nonzero entry, or zero if there is none. Unlike [symbolic computation](symbolic-arithmetic-ac0.md), evaluation takes place in $\mathbb F$ at each input. Every gate must be defined on every input, including gates not used by an output. In particular, no divisor may vanish, even when the quotient is not selected. For each assignment $u$, the output labels name sources or gates whose values form the tuple $g_n(u)$.

Each occurrence of an operand contributes one wire, even if repeated. Output labels cost no wires. Sources have depth zero, and each gate has depth one more than the maximum depth of its operands. Every gate must satisfy the depth bound.

## Sources

- ATLAS, `CSLibExt.Complexity.Algebraic.ArithmeticAC0`, `Cslib.Complexity.Algebraic.IsPiecewiseArithmeticAC0`.
- R. Andrews, A. Wigderson, "Constant-Depth Arithmetic Circuits for Linear Algebra Problems", arXiv:2404.10839v2 (2024), Section 2.2, Definitions 2.1–2.4 (not read; unverified).
