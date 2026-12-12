# Without a word above one half the reduction accepts nothing above one half

If a probabilistic automaton whose initial state has no incoming transition accepts no word with probability greater than $\tfrac12$, then its two-copy reduction automaton accepts no word with probability greater than $\tfrac12$, so that no two-tier sequence has acceptance probability tending to $1$.

**Lemma.** Let $\mathcal{A}$ be a [probabilistic automaton](../probabilistic-automata-and-cut-point-languages.md) over an alphabet $A$, whose initial state $q_0$ has no incoming transition, and let $\mathcal{B}$ be its [two-copy automaton](the-two-copy-automaton-of-the-two-tier-reduction.md) over $A \uplus \{\mathtt{check}, \mathtt{end}\}$. If $P_{\mathcal{A}}(w) \le \tfrac12$ for every word $w \in A^*$, then $P_{\mathcal{B}}(x) \le \tfrac12$ for every word $x \in (A \uplus \{\mathtt{check}, \mathtt{end}\})^*$. Consequently $\sup_x P_{\mathcal{B}}(x) \le \tfrac12 < 1$, and there are no finite words $u, v$ with $\lim_{n \to \infty} P_{\mathcal{B}}\bigl((u v^n)^{2^n}\bigr) = 1$.

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [The two-copy automaton of the two-tier reduction](the-two-copy-automaton-of-the-two-tier-reduction.md)

## Sources

- N. Fijalkow, "Profinite techniques for probabilistic automata and the Markov Monoid algorithm", *Theoretical Computer Science* 680:1–14, 2017, doi:10.1016/j.tcs.2017.04.006; Section 5.1 of the version arXiv:1501.02997v4: the converse direction of the proof of Theorem 7, the case in which every finite word $w$ has $P_{\mathcal{A}}(w) \le \frac12$.
