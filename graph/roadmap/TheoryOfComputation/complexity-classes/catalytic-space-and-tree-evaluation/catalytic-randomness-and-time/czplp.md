# Zero-error polynomial-time catalytic logspace (CZPLP)

A decision problem $L$ on bitstrings belongs to $\mathsf{CZPLP}$ if it meets the [zero-error catalytic logspace conditions](czpl.md) with a polynomial $p$ with natural-number coefficients as the step bound and $p(n)$ as the number of random bits.

For one fixed machine and nonnegative integer $d$, the work bound is $d\lfloor\log_2(n+1)\rfloor+d$ cells. For every input $x$ of length $n$, initial catalytic string $\tau\in\{0,1\}^{n^d}$ and read-only, one-way random string $\rho\in\{0,1\}^{p(n)}$, the machine halts within $p(n)$ steps and restores $\tau$, even when it gives no answer. It outputs the correct bit $L(x)$ or nothing ($\bot$), with $\bot$ on at most half the random strings for each fixed $x$ and $\tau$.
