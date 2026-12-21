# Polynomial-time catalytic logspace (CLP)

A decision problem $L$ on bitstrings belongs to $\mathsf{CLP}$ exactly when its one-bit answer function $x\mapsto [L(x)]$ belongs to [FCLP](fclp.md).

In other words, some deterministic [catalytic logspace](cl.md) machine and some polynomial $p$ with natural-number coefficients work for every input $x$ of length $n$ and every initial catalytic string $\tau$. With the same nonnegative integer $d$ for all runs, the machine uses at most $d\lfloor\log_2(n+1)\rfloor+d$ work cells and $n^d$ catalytic bits. It halts within $p(n)$ steps with output $[L(x)]$ and with $\tau$ restored.
