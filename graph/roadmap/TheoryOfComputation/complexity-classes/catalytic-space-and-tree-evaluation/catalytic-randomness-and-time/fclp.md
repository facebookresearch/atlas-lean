# Functions in polynomial-time catalytic logspace (FCLP)

A function $f$ from bitstrings to bitstrings belongs to $\mathsf{FCLP}$ if there are a nonnegative integer $d$, a polynomial $p$ with natural-number coefficients and a deterministic machine as in [catalytic space](cspace.md) with the following property. For every input $x$ of length $n$ and every initial catalytic string $\tau\in\{0,1\}^{n^d}$, the machine halts within $p(n)$ steps, outputs the whole string $f(x)$ in place of a decision bit and restores $\tau$.

The [catalytic logspace](cl.md) bounds apply throughout: at most $d\lfloor\log_2(n+1)\rfloor+d$ work cells in total and exactly $n^d$ catalytic bits. The same bounds apply to the empty input, with $0^0=1$.
