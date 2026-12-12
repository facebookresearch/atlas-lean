# Exact non-trivial SAT implies half-density Gap-UNSAT

Let $\mathcal C$ be a set of Boolean circuit instances and let $s : \mathbb N \to \mathbb N$ be a gate bound. A circuit $c$ with $n$ inputs is **in scope** when $c \in \mathcal C$, $c$ is well formed, and it lists at most $s(n)$ gates. The machine receives the bit encoding obtained after every gate argument ignored by that gate's operation has been replaced by zero.

A time bound $t : \mathbb N \to \mathbb N$ **saves every polynomial** when, for every $k \in \mathbb N$, there is $N$ such that

$$
(n+1)^k t(n) \le 2^n
$$

for every $n \ge N$.

A **non-trivial SAT algorithm** for $(\mathcal C,s)$ is one deterministic machine and one such time bound $t$ whose output on every in-scope circuit is true exactly when the circuit is satisfiable.

For an $n$-input circuit $c$, let $A(c)$ be its number of satisfying assignments. A **half-density Gap-UNSAT answer** is required to be false when $A(c)=0$ and true when $2^n \le 2A(c)$; either answer is allowed between those cases. A **non-trivial half-density Gap-UNSAT algorithm** obeys this promise on every in-scope circuit within a time bound that saves every polynomial.

Every non-trivial SAT algorithm for $(\mathcal C,s)$ is a non-trivial half-density Gap-UNSAT algorithm for $(\mathcal C,s)$. The same machine and the same time bound witness the conclusion.

## Remarks

The source's claims beyond the statement above. Chen–Lyu–Williams define the related acceptance-probability problem in §1.1 as follows:

> CAPP: Given a circuit $C$ of size $S$, estimate the probability that $C$ accepts a uniformly random input within an additive error of $1/S$.

Their Gap-UNSAT formulation uses a two-thirds density threshold; the linked declaration instead formalizes the half-density promise above.

## Sources

- R. Williams, "Improving exhaustive search implies superpolynomial lower bounds", SIAM Journal on Computing 42 (2013) 1218-1244; STOC (2010).
- R. Williams, "Nonuniform ACC circuit lower bounds", Journal of the ACM 61 (2014).
- L. Chen, X. Lyu, R. Williams, "Almost-everywhere circuit lower bounds from non-trivial derandomization", FOCS (2020), [ECCC TR20-150](https://eccc.weizmann.ac.il/report/2020/150/), §1.1.
