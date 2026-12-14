# The two-tier value-1 problem for probabilistic automata is undecidable

No algorithm decides whether, for some finite words $u$ and $v$, a given probabilistic automaton accepts the words
$(u v^n)^{2^n}$ with probability tending to $1$.

Let $\mathcal{A}$ range over [probabilistic automata](../probabilistic-automata-and-cut-point-languages.md)
with acceptance probabilities $P_{\mathcal{A}}(w)$.

**Theorem.** The following problem is undecidable: given a probabilistic automaton $\mathcal{A}$ whose transition probabilities are rational numbers, given as fractions of integers, are there finite words $u, v$ (the empty word allowed)
such that

$$
\lim_{n \to \infty} P_{\mathcal{A}}\bigl((u v^n)^{2^n}\bigr) = 1 ?
$$

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The two-copy automaton of the two-tier reduction](the-two-copy-automaton-of-the-two-tier-reduction.md)
- [Strict emptiness of simple probabilistic automata is undecidable](strict-emptiness-of-simple-probabilistic-automat.md)
- [A word above one half gives a two-tier sequence with limit 1](a-word-above-one-half-gives-a-two-tier-sequence.md)
- [Without a word above one half the reduction accepts nothing above one half](without-a-word-above-one-half-the-reduction-acce.md)

## Remarks

The source's claims beyond the statement above.

- "The two-tier value 1 problem seems easier than the value 1 problem as it restricts the set of sequences of finite words to very simple sequences. We call such sequences two-tier, because they exhibit two different behaviours: the word $v$ is repeated a linear number of times, namely $n$, while the word $u \cdot v^n$ is repeated an exponential number of times, namely $2^n$." (Section 5.1, after the statement of Theorem 7.)
- "Note that the proof actually shows that one can replace in the statement of Theorem 7 the value $2^n$ by $f(n)$ for any function $f$ such that $f(n) \ge 2^n$." (Section 5.1, closing remark of the proof of Theorem 7.)
- "The undecidability result says that the undecidability of the value 1 problem arises when polynomial and exponential behaviours are combined." (Section 5.2, "Combining the Two Results".)

## Sources

- N. Fijalkow, "Profinite techniques for probabilistic automata and the Markov Monoid algorithm", *Theoretical Computer Science* 680:1–14, 2017, doi:10.1016/j.tcs.2017.04.006; Section 5 of the version arXiv:1501.02997v4: Theorem 7, "Undecidability of the two-tier value 1 problem", with its proof, in Section 5.1, and the discussion of its significance in Section 5.2 ("Combining the Two Results").
- H. Gimbert and Y. Oualhadj, "Probabilistic automata on finite words: decidable and undecidable problems", in *Automata, Languages and Programming, 37th International Colloquium (ICALP 2010)*, Part II, pp. 527–538, Springer, 2010; read in the version hal-00456538v3: Definition 2 (simple automata) and Theorem 1 (undecidability of strict emptiness for simple automata with cut-point $\tfrac12$).
