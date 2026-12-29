# Two-counter machine halting reduces to finite-word ND-LTL satisfiability

**Theorem (Decker, Habermehl, Leucker and Thoma).** Fix an infinite data domain $\Delta$. The halting problem for deterministic [two-register Minsky programs](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) started with both counters at $0$ is [many-one reducible](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to satisfiability of [nested data LTL](../nested-data-ltl.md) (ND-LTL) over finite multi-attributed data words.

Explicitly, under standard effective encodings of pairs $(P, s_0)$ (a finite deterministic two-register Minsky program $P$ and an initial instruction label $s_0 \in \mathbb N$) and of triples $(AP, (A, \le), \varphi)$ (finite proposition set $AP$, finite tree-ordered attribute set $(A, \le)$ and ND-LTL position formula $\varphi$ over $(AP, A)$), there is a computable mapping sending $(P, s_0)$ to $(AP, (A, \le), \Theta_{P, s_0})$ such that $\Theta_{P, s_0}$ is satisfied at position $0$ by some nonempty finite multi-attributed data word $w \in (2^{AP} \times \Delta^A)^+$ if and only if $P$ reaches from $\langle s_0, 0, 0 \rangle$ a halting configuration $\langle s, m, n \rangle$ (one for which $P$ has no instruction with source label $s$). Here $A = \{x_{c_1}, \hat x_{c_1}, x_{c_2}, \hat x_{c_2}\}$ has four attributes with $\hat x_{c_1} < x_{c_1}$, $\hat x_{c_2} < x_{c_2}$ and attributes of different counters incomparable.

## Depends on

- [Nested data LTL](../nested-data-ltl.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Reset multi-counter systems](reset-multi-counter-systems.md)
- [Encoding zero-tested finite counter runs in ND-LTL](finite-zero-test-runs-in-nd-ltl.md)

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 5, argument preceding Theorem 5 (p. 12).
