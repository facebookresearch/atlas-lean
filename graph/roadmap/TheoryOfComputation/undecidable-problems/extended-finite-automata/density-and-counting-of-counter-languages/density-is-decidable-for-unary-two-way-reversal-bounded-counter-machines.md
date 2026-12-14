# Density is decidable for unary two-way machines with reversal-bounded counters

Let $2\mathrm{NCM}$ be the automata with the two-way head of [the deterministic
two-way automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-dfa.md), with end-markers on both sides of the input added and a
transition relation, as in [reversal-bounded counter machines](reversal-bounded-counter-machines.md), accepting when they
enter an accepting state, and with, for some $k$, $k$ reversal-bounded counters: counters over the
natural numbers that each transition increments, decrements or leaves alone and whose zero test
it may read, each alternating between increasing and decreasing at most a fixed number of times
in every accepting computation, as in [reversal-bounded counter machines](reversal-bounded-counter-machines.md) but with a
two-way input head. A language $L \subseteq \Sigma^*$ is *dense* if every word of $\Sigma^*$
is an infix of some word of $L$, as in [prefix-dense, suffix-dense and infix-dense
languages](prefix-suffix-and-infix-dense-languages.md).

**Theorem (Ibarra and McQuillan).** Given a $2\mathrm{NCM}$ machine $M$ over a one-letter
input alphabet, it is decidable whether $L(M)$ is dense (Proposition 13).

The decision procedure rests on the result of Ibarra, Jiang, Tran and Wang that every
$2\mathrm{NCM}$ over a one-letter alphabet can be [converted effectively into a finite
automaton](unary-two-way-reversal-bounded-counter-machines-are-finite-automata.md). A language over a one-letter alphabet is dense exactly when it is
infinite, so with the finite automaton above (determinized) density reduces to
[infiniteness](../../../decision-procedures/decision-procedures-for-finite-automata/tm2-decidable-language-infinite.md).

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)
- [Deterministic two-way automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-dfa.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Unary two-way reversal-bounded counter machines are finite automata](unary-two-way-reversal-bounded-counter-machines-are-finite-automata.md)
- [Infiniteness of DFAs is decidable](../../../decision-procedures/decision-procedures-for-finite-automata/tm2-decidable-language-infinite.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23 (2018), pp. 189–199, doi:10.25596/jalc-2018-189; read as arXiv:1903.03018v1, <https://arxiv.org/abs/1903.03018v1>, whose numbering is used here: Proposition 13 and the paragraph before it in Section 3, with its reference [11] for the
  conversion of unary $2\mathrm{NCM}$ machines into finite automata.
