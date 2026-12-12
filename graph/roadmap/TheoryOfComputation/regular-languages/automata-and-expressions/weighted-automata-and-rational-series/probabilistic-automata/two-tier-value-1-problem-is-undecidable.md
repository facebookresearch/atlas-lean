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

These *two-tier* sequences repeat $v$ a linear number of times and $u v^n$ an exponential number of times. A positive answer implies
that $\mathcal{A}$ has [value 1](../value-1-problem-for-probabilistic-automata.md), so the
problem asks for a very restricted kind of witness of value $1$; the source reads this as showing that undecidability of the value-1
problem arises when polynomial and exponential behaviors are combined, in contrast with the decidable case of the Markov Monoid
algorithm.

**Reduction.** The proof reduces the strict emptiness problem for simple probabilistic automata, with cut-point $\tfrac12$, to this problem. From a simple automaton $\mathcal{A}$, whose initial state may be taken without ingoing transitions, one builds the [two-copy automaton](the-two-copy-automaton-of-the-two-tier-reduction.md) $\mathcal{B}$, which has transition probabilities $0$, $\tfrac12$ and $1$ and satisfies: some word $w$ has $P_{\mathcal{A}}(w) > \tfrac12$ if and only if some words $u, v$ have $\lim_{n \to \infty} P_{\mathcal{B}}((u v^n)^{2^n}) = 1$. One direction is [the sequence given by a word above one half](a-word-above-one-half-gives-a-two-tier-sequence.md), the other [the bound when no word is above one half](without-a-word-above-one-half-the-reduction-acce.md).

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The two-copy automaton of the two-tier reduction](the-two-copy-automaton-of-the-two-tier-reduction.md)
- [Strict emptiness of simple probabilistic automata is undecidable](strict-emptiness-of-simple-probabilistic-automat.md)
- [A word above one half gives a two-tier sequence with limit 1](a-word-above-one-half-gives-a-two-tier-sequence.md)
- [Without a word above one half the reduction accepts nothing above one half](without-a-word-above-one-half-the-reduction-acce.md)

## Remarks

The source's claims beyond the statement above. "Note that the proof actually shows that one can replace in the statement of Theorem 7 the value $2^n$ by $f(n)$ for any function $f$ such that $f(n) \ge 2^n$." (Section 5.1, closing remark of the proof of Theorem 7.)

## Sources

- N. Fijalkow, "Profinite techniques for probabilistic automata and the Markov Monoid algorithm", *Theoretical Computer Science* 680:1–14, 2017, doi:10.1016/j.tcs.2017.04.006; Section 5 of the version arXiv:1501.02997v4: Theorem 7, "Undecidability of the two-tier value 1 problem", with its proof, in Section 5.1, and the discussion of its significance in Section 5.2 ("Combining the Two Results").
- H. Gimbert and Y. Oualhadj, "Probabilistic automata on finite words: decidable and undecidable problems", in *Automata, Languages and Programming, 37th International Colloquium (ICALP 2010)*, Part II, pp. 527–538, Springer, 2010; read in the version hal-00456538v3: Definition 2 (simple automata) and Theorem 1 (undecidability of strict emptiness for simple automata with cut-point $\tfrac12$).
