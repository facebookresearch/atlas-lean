# Encoding reset multi-counter system runs in ND-LTL⁻

**Lemma (Decker, Habermehl, Leucker and Thoma).** Let $\mathcal M = (Q, C, \delta, Q_0)$ be a [reset multi-counter system](reset-multi-counter-systems.md) (following its naming convention that $Q$, $\mathit{OP} = \{\mathit{inc}, \mathit{dec}, \mathit{res}\}$ and $C$ are pairwise disjoint). Let $AP := Q \cup \mathit{OP} \cup C$, and let $A := \{x_c, \hat x_c \mid c \in C\}$ be the finite attribute set with tree order $\le$ in which $\hat x_c < x_c$ for each $c \in C$ and attributes belonging to distinct counters are incomparable. Fix an infinite data domain $\Delta$.

There exists an [ND-LTL$^-$](../nested-data-ltl.md) position formula $\Phi_{\mathcal M}$ over $(AP, A)$ such that for infinite multi-attributed data words $w \in (2^{AP} \times \Delta^A)^\omega$:

1. If $(w, 0) \models \Phi_{\mathcal M}$, then the string projection $\mathrm{str}(w)$ has the form $\{p_0\}\{p_1\}\cdots$ with $p_i \in AP$ for every $i \in \mathbb N$, and the sequence $\rho = p_0 p_1 \cdots$ is an infinite run of $\mathcal M$.
2. Conversely, for every infinite run $\rho = p_0 p_1 \cdots$ of $\mathcal M$, there exists an infinite data word $w \in (2^{AP} \times \Delta^A)^\omega$ with $\mathrm{str}(w) = \{p_0\}\{p_1\}\cdots$ such that $(w, 0) \models \Phi_{\mathcal M}$.

In particular, $\Phi_{\mathcal M}$ is satisfiable over infinite multi-attributed data words if and only if $\mathcal M$ has an infinite run (Lemma 4 of the source). When $Q_0 = \emptyset$ or $C = \emptyset$, $\mathcal M$ has no infinite run and an unsatisfiable ND-LTL$^-$ formula over $(AP, A)$ witnesses the claim.

## Depends on

- [Nested data LTL](../nested-data-ltl.md)
- [Reset multi-counter systems](reset-multi-counter-systems.md)

## Proof depends on

None.

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 5, Lemma 4 and the arguments following it (p. 12), and Appendix C, proof of Lemma 4 (pp. 20-21).
