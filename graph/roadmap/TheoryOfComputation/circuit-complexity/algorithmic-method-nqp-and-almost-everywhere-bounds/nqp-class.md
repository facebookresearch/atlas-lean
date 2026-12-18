# Nondeterministic quasi-polynomial time

For $k \ge 1$ let $\mathrm{NTIME}[2^{\log^{k} n}]$ be the class of languages decided by nondeterministic multi-tape Turing machines running in time $2^{O(\log^{k} n)}$. **Nondeterministic quasi-polynomial time** is

$$
\mathrm{NQP} = \bigcup_{k \ge 1} \mathrm{NTIME}\bigl[2^{\log^{k} n}\bigr] = \mathrm{NTIME}\bigl[n^{\log^{O(1)} n}\bigr].
$$

Its place between NP and NEXP is [NP ⊆ NQP ⊆ NEXP, with both inclusions strict](nqp-strict-sandwich.md).

## Sources

- C. Murray, R. Williams, "Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for NP and NQP", STOC (2018); SIAM Journal on Computing 49 (2020): the abstract and the opening of Section 1 define $\mathrm{NQP} = \mathrm{NTIME}[n^{\log^{O(1)} n}]$.
