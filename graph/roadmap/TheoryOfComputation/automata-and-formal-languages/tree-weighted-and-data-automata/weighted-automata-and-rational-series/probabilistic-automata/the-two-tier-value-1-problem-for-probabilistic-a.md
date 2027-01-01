# The two-tier value-1 problem for probabilistic automata is undecidable

No algorithm decides whether, for some finite words $u$ and $v$, a given probabilistic automaton accepts the words
$(u v^n)^{2^n}$ with probability tending to $1$.

Let $\mathcal{A}$ range over [probabilistic automata](../part-01/probabilistic-automata-and-cut-point-languages.md)
with acceptance probabilities $P_{\mathcal{A}}(w)$.

**Theorem.** The following problem is undecidable: given a probabilistic automaton $\mathcal{A}$ whose transition probabilities are rational numbers, given as fractions of integers, are there finite words $u, v$ (the empty word allowed)
such that

$$
\lim_{n \to \infty} P_{\mathcal{A}}\bigl((u v^n)^{2^n}\bigr) = 1 ?
$$

These *two-tier* sequences repeat $v$ a linear number of times and $u v^n$ an exponential number of times. A positive answer implies
that $\mathcal{A}$ has [value 1](../part-01/value-1-problem-for-probabilistic-automata.md), so the
problem asks for a very restricted kind of witness of value $1$; the source reads this as showing that undecidability of the value-1
problem arises when polynomial and exponential behaviors are combined, in contrast with the decidable case of the Markov Monoid
algorithm.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Acceptance of every word with probability at least one half is undecidable for uniform resolvers](uniform-resolvers-with-probability-one-half-are-undecidable.md), in its equivalent form: emptiness, whether some finite word is accepted with probability greater than $\tfrac12$, is undecidable for probabilistic automata with transition probabilities $0$, $\tfrac12$ and $1$ (used without proof in Fijalkow, 2017, proof of Theorem 7, citing A. Paz, *Introduction to Probabilistic Automata*, 1971, and H. Gimbert and Y. Oualhadj, *Probabilistic automata on finite words: decidable and undecidable problems*, 2010).
- [Emptiness reduces to the two-tier value-1 problem for probabilistic automata](emptiness-reduces-to-two-tier-value-1-for-probabilistic-automata.md)

## Expansion

- Prove that every probabilistic automaton can be replaced by one whose initial state has no incoming transitions and which accepts every word with the same probability (stated without proof in Fijalkow, 2017, proof of Theorem 7): add a fresh initial state that is accepting exactly when the old one is and copies the old one's outgoing transitions, so that every transition still leads to an old state; this is computable and keeps the transition probabilities in $\{0, \tfrac12, 1\}$.

## Sources

- N. Fijalkow, "Profinite techniques for probabilistic automata and the Markov Monoid algorithm", *Theoretical Computer Science* 680:1–14, 2017, doi:10.1016/j.tcs.2017.04.006; Section 5 of the version arXiv:1501.02997v4: Theorem 7, "Undecidability of the two-tier value 1 problem", with its proof, in Section 5.1, and the discussion of its significance in Section 5.2 ("Combining the Two Results").
