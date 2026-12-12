# A word above one half gives a two-tier sequence with limit 1

If a probabilistic automaton whose initial state has no incoming transition accepts some word with probability greater than $\tfrac12$, then its two-copy reduction automaton accepts the two-tier sequence $(\mathtt{check}\,(w\,\mathtt{end})^n)^{2^n}$ with probability tending to $1$.

**Lemma.** Let $\mathcal{A}$ be a [probabilistic automaton](../probabilistic-automata-and-cut-point-languages.md) over an alphabet $A$, whose initial state $q_0$ has no incoming transition, and let $\mathcal{B}$ be its [two-copy automaton](the-two-copy-automaton-of-the-two-tier-reduction.md) over $A \uplus \{\mathtt{check}, \mathtt{end}\}$. If $P_{\mathcal{A}}(w) > \tfrac12$ for some word $w \in A^*$, then

$$
\lim_{n \to \infty} P_{\mathcal{B}}\bigl((\mathtt{check} \cdot (w \cdot \mathtt{end})^n)^{2^n}\bigr) = 1 .
$$

So the words $u = \mathtt{check}$ and $v = w \cdot \mathtt{end}$ satisfy $\lim_{n \to \infty} P_{\mathcal{B}}\bigl((u v^n)^{2^n}\bigr) = 1$.

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [The two-copy automaton of the two-tier reduction](the-two-copy-automaton-of-the-two-tier-reduction.md)

## Sources

- N. Fijalkow, "Profinite techniques for probabilistic automata and the Markov Monoid algorithm", *Theoretical Computer Science* 680:1–14, 2017, doi:10.1016/j.tcs.2017.04.006; Section 5.1 of the version arXiv:1501.02997v4: the first direction of the proof of Theorem 7, the case of a finite word $w$ with $P_{\mathcal{A}}(w) > \frac12$, with its computation of the probabilities of winning, losing and going to the next round.
