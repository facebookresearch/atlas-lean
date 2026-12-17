# Nondeterministic SETH (NSETH) barrier against fine-grained reductions

Under Nondeterministic SETH (that $k$-TAUT admits no $O(2^{(1 - \varepsilon) n})$ nondeterministic algorithm), there is no deterministic fine-grained reduction from SETH to 3SUM, APSP, Max-Flow, or any problem with faster $\mathrm{NTIME} \cap \mathrm{coNTIME}$ algorithms.

## Statement

The *Nondeterministic Strong Exponential Time Hypothesis* (NSETH) asserts that for every $\varepsilon > 0$ there exists $k \ge 3$ such that $k$-UNSAT (equivalently $k$-TAUT) on $n$ variables is not in $\mathrm{NTIME}(2^{(1 - \varepsilon) n})$.

Let $B$ be any problem with conjectured deterministic complexity $b(n)$ that belongs to both $\mathrm{NTIME}(b(n)^{1 - \eta})$ and $\mathrm{coNTIME}(b(n)^{1 - \eta})$ for some $\eta > 0$. Then there is no deterministic (or zero-error probabilistic) fine-grained $(2^n, b(n))$-reduction from CNF-SAT with time $2^n$ to $B$ (that is, $B$ is not SETH-hard) unless NSETH fails. In particular, under NSETH, for every $\gamma > 0$:

- 3SUM is not SETH-hard for $T(n) = n^{1.5 + \gamma}$;
- Max-Flow on $m$-edge graphs is not SETH-hard for $T(m) = m^{1 + \gamma}$;
- APSP on $n$-vertex graphs is not SETH-hard for $T(n) = n^{2 + (6 + \omega)/9 + \gamma}$ (in particular for $n^3$, since $\omega < 3$).

## Expansion

Factor the Carmosino–Gao–Impagliazzo–Mihajlin–Paturi–Schneider barrier into three steps:

1. *Nondeterministic simulation of adaptive fine-grained Turing reductions*: prove that if $A \le_{a, b} B$ via a deterministic reduction making adaptive queries with $\sum_i b(n_i)^{1 - \varepsilon} \le a(n)^{1 - \delta}$ and $B$ lies in both $\mathrm{NTIME}(b^{1-\eta})$ and $\mathrm{coNTIME}(b^{1-\eta})$, then $A$ lies in both $\mathrm{NTIME}(a^{1-\delta'})$ and $\mathrm{coNTIME}(a^{1-\delta'})$ by guessing all oracle answers together with both positive and negative certificates.
2. *Fast nondeterministic and co-nondeterministic algorithms*: prove 3SUM lies in $\mathrm{NTIME} \cap \mathrm{coNTIME}$ at time $\tilde{O}(n^{3/2})$, Max-Flow at time $\tilde{O}(m)$, and APSP at time $O(n^{2 + (6 + \omega)/9 + o(1)})$.
3. *Barrier corollary*: deduce that any deterministic fine-grained reduction from SETH to 3SUM, Max-Flow, or APSP at those conjectured complexities refutes NSETH.

## Depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)
- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Proof depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)
- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
