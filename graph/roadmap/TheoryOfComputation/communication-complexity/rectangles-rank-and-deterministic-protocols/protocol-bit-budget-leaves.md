# Terminal transcript count with separate bit budgets

For any deterministic binary two-party protocol on arbitrary input types, count the terminal
paths with at most $a$ zero messages and $b$ one messages, for natural budgets $a,b$. There
are at most $\binom{a+b}{b}$ such paths; the count concerns the protocol tree and includes
paths that no input follows. A binary protocol tree attains the bound for each pair of
budgets. Thus when every run obeys the budgets, the same bound applies to the number of
different transcripts that can actually occur.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified). The statement and proof here are this formalization’s own.
