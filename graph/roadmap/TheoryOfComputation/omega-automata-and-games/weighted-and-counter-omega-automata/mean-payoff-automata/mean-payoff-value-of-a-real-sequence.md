# Eval

The limit inferior or superior, in `EReal`, of `n ↦ cesaroMean v n` at infinity.
Index `n` averages the first `n+1` weights.

For a real sequence $v=(v_i)_{i\ge 0}$, `cesaroMean v n` is the average

$$
m_n(v)=\frac{1}{n+1}\sum_{i=0}^{n}v_i \qquad(n\ge 0).
$$

The two modes are $\mathrm{LimInfAvg}$, with value $\liminf_{n\to\infty}m_n(v)$, and $\mathrm{LimSupAvg}$,
with value $\limsup_{n\to\infty}m_n(v)$. Both limits are in the extended reals $[-\infty,+\infty]$ (`EReal`).

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-Payoff Automaton Expressions*, CONCUR 2010, LNCS 6269, pp. 269–283, doi:10.1007/978-3-642-15375-4_19 (not read; unverified). Read in the [authors’ conference copy](https://lsv.ens-paris-saclay.fr/~doyen/papers/Mean-Payoff_Automaton_Expressions.pdf) and [arXiv:1006.1492v1](https://arxiv.org/abs/1006.1492v1), §2, mean-payoff values. Here the prefix length is $n+1$ rather than $n$, and the extended reals allow unbounded sequences.
