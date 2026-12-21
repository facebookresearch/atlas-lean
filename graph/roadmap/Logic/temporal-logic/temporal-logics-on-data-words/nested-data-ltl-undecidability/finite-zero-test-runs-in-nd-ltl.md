# Encoding zero-tested finite counter runs in ND-LTL

**Lemma (Decker, Habermehl, Leucker and Thoma).** Let $\mathcal M = (Q, C, \delta, Q_0)$ be a [reset multi-counter system](reset-multi-counter-systems.md) (following its naming convention that $Q$, $\mathit{OP} = \{\mathit{inc}, \mathit{dec}, \mathit{res}\}$ and $C$ are pairwise disjoint). Let $AP := Q \cup \mathit{OP} \cup C$, and let $A := \{x_c, \hat x_c \mid c \in C\}$ be the finite attribute set with tree order $\le$ in which $\hat x_c < x_c$ for each $c \in C$ and attributes belonging to distinct counters are incomparable. Fix an infinite data domain $\Delta$.

There exists an [ND-LTL](../nested-data-ltl.md) position formula $\Phi_{\mathcal M}^{\mathrm{zt}}$ over $(AP, A)$ such that for nonempty finite multi-attributed data words $w \in (2^{AP} \times \Delta^A)^+$:

1. If $(w, 0) \models \Phi_{\mathcal M}^{\mathrm{zt}}$, then the string projection $\mathrm{str}(w)$ has the form $\{p_0\}\{p_1\}\cdots\{p_{3m}\}$ ($m \in \mathbb N$, $p_i \in AP$) where $\rho = p_0 p_1 \cdots p_{3m}$ is a finite run of $\mathcal M$ that admits a bijection $f_\rho$ from the set of positions $i$ in $\rho$ with $(\rho_i, \rho_{i+1}) = (\mathit{dec}, c)$ for some $c \in C$ onto the set of positions $j$ in $\rho$ with $(\rho_j, \rho_{j+1}) = (\mathit{inc}, c')$ for some $c' \in C$ such that whenever $(\rho_i, \rho_{i+1}) = (\mathit{dec}, c)$, setting $j = f_\rho(i)$ gives $j < i$, $(\rho_j, \rho_{j+1}) = (\mathit{inc}, c)$, and $(\rho_k, \rho_{k+1}) \neq (\mathit{res}, c)$ for all $k$ with $j < k < i$. Equivalently, for every counter $c \in C$, the number of $(\mathit{inc}, c)$ pairs minus the number of $(\mathit{dec}, c)$ pairs in $\rho$ since the previous $(\mathit{res}, c)$ pair (or since the start of $\rho$ if no $(\mathit{res}, c)$ precedes it) is $0$ immediately before every $(\mathit{res}, c)$ pair and at the end of $\rho$.
2. Conversely, for every finite run $\rho = p_0 p_1 \cdots p_{3m}$ of $\mathcal M$ admitting such a bijection $f_\rho$, there exists a finite data word $w \in (2^{AP} \times \Delta^A)^+$ with $\mathrm{str}(w) = \{p_0\}\{p_1\}\cdots\{p_{3m}\}$ such that $(w, 0) \models \Phi_{\mathcal M}^{\mathrm{zt}}$.

When $Q_0 = \emptyset$, $\mathcal M$ has no runs and an unsatisfiable ND-LTL formula witnesses the claim; when $C = \emptyset$ and $Q_0 \neq \emptyset$, the runs of $\mathcal M$ are the single-state sequences $q_0 \in Q_0$ ($m = 0$), which vacuously satisfy the bijection condition.

## Depends on

- [Nested data LTL](../nested-data-ltl.md)
- [Reset multi-counter systems](reset-multi-counter-systems.md)

## Proof depends on

None.

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 5, Lemma 4 and the finite-word zero-test argument preceding Theorem 5 (p. 12), and Appendix C, proof of Lemma 4 (pp. 20-21).
