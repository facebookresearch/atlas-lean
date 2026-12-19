# Almost-sure emptiness for simple co-Büchi word automata is undecidable

The input is a [simple probabilistic word automaton](simple-probabilistic-word-automata.md)
$A=(Q,q_0,\delta)$ over a finite alphabet $\Sigma$ and a set $F\subseteq Q$. Each entry of the
transition table specifies two equally likely successors, which need not be distinct.

No algorithm decides whether $L_{\mathrm{word}}(A,F)=\varnothing$. Here an infinite word belongs to
this [almost-sure language](almost-sure-co-buchi-word-language.md) when the probability of visiting
$F$ only finitely often on that word is $1$.

## Depends on

- [Simple probabilistic word automata](simple-probabilistic-word-automata.md)
- [Almost-sure co-Büchi language on infinite words](almost-sure-co-buchi-word-language.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the value-1 problem for simple automata](simple-value-one.md)
- [A simple co-Büchi automaton for infinitely many separators](infinitely-many-separators.md)
- [First Borel–Cantelli lemma](../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Second Borel–Cantelli lemma](../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md)

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §§2.3–2.4
  (simplicity and almost-sure emptiness) and Proposition 4.1, pp. 17–18.
