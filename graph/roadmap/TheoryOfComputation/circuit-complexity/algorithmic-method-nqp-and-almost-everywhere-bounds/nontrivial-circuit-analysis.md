# Exact non-trivial SAT implies half-density Gap-UNSAT

Let $\mathcal C$ be a set of [circuit instances](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/circuit-satisfiability/circuit-sat-instance.md), and let $s : \mathbb N \to \mathbb N$ be a gate bound. An instance $c=(n,G)$ is **in scope** when $c\in\mathcal C$, it is [well formed](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/circuit-satisfiability/well-formed.md), and $G$ lists at most $s(n)$ gates. The machine receives the bit encoding obtained after every gate argument ignored by that gate's operation has been replaced by zero.

A time bound $t : \mathbb N \to \mathbb N$ **saves every polynomial** when, for every $k \in \mathbb N$, there is $N$ such that

$$
(n+1)^k t(n) \le 2^n
$$

for every $n \ge N$.

The deterministic machine model is Mathlib's multi-stack TM2 with finitely many stacks, labels, and internal states, whose input and output stack alphabets are identified with `Bool`; the other stack alphabets need not be finite. It uses the input, output, and charged-step conventions of the [binary input and output stack ABI](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md), without that page's finiteness condition on the other stack alphabets. A **non-trivial SAT algorithm** for $(\mathcal C,s)$ is such a machine $M$ together with a time bound $t$ that saves every polynomial, such that for every in-scope $c=(n,G)$, the machine halts within $t(n)$ charged steps and outputs the bit encoding of a Boolean $b$ that is true exactly when $c$ is [satisfiable](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/circuit-satisfiability/circuit-sat-feasible.md).

For an $n$-input circuit $c$, let $A(c)$ be its number of satisfying assignments. A **half-density Gap-UNSAT answer** is false when $A(c)=0$ and true when $2^n \le 2A(c)$; either answer is allowed between those cases. A **non-trivial half-density Gap-UNSAT algorithm** for $(\mathcal C,s)$ is a machine $M$ and a time bound $t$ that saves every polynomial such that, on every in-scope $c=(n,G)$, $M$ halts within $t(n)$ charged steps and outputs the bit encoding of a half-density Gap-UNSAT answer for $c$.

If $(\mathcal C,s)$ has a non-trivial SAT algorithm, then it has a non-trivial half-density Gap-UNSAT algorithm.

## Remarks

The source's claims beyond the statement above. Chen–Lyu–Williams (§1.1) use two tasks for a circuit $C$. In CAPP, for $C$ of size $S$, the fraction of all inputs that $C$ accepts is to be approximated with additive error at most $1/S$. Their Gap-UNSAT has the threshold one third: either $C$ accepts no input, or it accepts at least a third of the $2^n$ inputs, and the two cases are to be told apart. The half-density problem above asks this only when at least half of the inputs are accepted.

## Sources

- R. Williams, "Improving exhaustive search implies superpolynomial lower bounds", SIAM Journal on Computing 42 (2013) 1218-1244; STOC (2010).
- R. Williams, "Nonuniform ACC circuit lower bounds", Journal of the ACM 61 (2014).
- L. Chen, X. Lyu, R. Williams, "Almost-everywhere circuit lower bounds from non-trivial derandomization", FOCS (2020), [ECCC TR20-150](https://eccc.weizmann.ac.il/report/2020/150/), §1.1.
