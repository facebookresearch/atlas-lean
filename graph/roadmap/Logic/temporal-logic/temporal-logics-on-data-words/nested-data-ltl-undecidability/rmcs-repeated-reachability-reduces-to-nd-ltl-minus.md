# Repeated control-state reachability in rMCS reduces to infinite-word ND-LTL⁻ satisfiability

**Theorem (Decker, Habermehl, Leucker and Thoma).** Fix an infinite data domain $\Delta$. The [repeated control-state reachability problem for reset multi-counter systems](reset-multi-counter-systems.md) is [many-one reducible](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to satisfiability of the class-past fragment [ND-LTL$^-$](../nested-data-ltl.md) over infinite multi-attributed data words.

Explicitly, under standard effective encodings of pairs $(\mathcal M, q)$ (where $\mathcal M = (Q, C, \delta, Q_0)$ is a finite [reset multi-counter system](reset-multi-counter-systems.md) and $q \in Q$) and of triples $(AP, (A, \le), \varphi)$ (finite proposition set $AP$, finite tree-ordered attribute set $(A, \le)$ and ND-LTL$^-$ position formula $\varphi$ over $(AP, A)$), there is a computable mapping sending $(\mathcal M, q)$ to $(AP, (A, \le), \Psi_{\mathcal M, q})$ with $AP = Q \cup \{\mathit{inc}, \mathit{dec}, \mathit{res}\} \cup C$ and $A = \{x_c, \hat x_c \mid c \in C\}$ ($\hat x_c < x_c$ for each $c \in C$, attributes of distinct counters incomparable) such that $\Psi_{\mathcal M, q}$ is satisfied at position $0$ by some infinite data word $w \in (2^{AP} \times \Delta^A)^\omega$ if and only if $\mathcal M$ has an infinite run visiting $q$ infinitely often.

## Depends on

- [Nested data LTL](../nested-data-ltl.md)
- [Reset multi-counter systems](reset-multi-counter-systems.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Encoding reset multi-counter system runs in ND-LTL⁻](encoding-rmcs-runs-in-nd-ltl-minus.md)

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 5, Lemma 4 and the paragraph preceding Theorem 5 (p. 12).
