# Density is decidable for unary two-way machines with reversal-bounded counters

Let $2\mathrm{NCM}$ be the two-way nondeterministic finite automata with end-markers on both
sides of the input and, for some $k$, with $k$ reversal-bounded counters: counters over the
natural numbers that each transition increments, decrements or leaves alone and whose zero test
it may read, each alternating between increasing and decreasing at most a fixed number of times
in every accepting computation, as in [reversal-bounded counter machines](reversal-bounded-counter-machines.md) but with a
two-way input head. A language $L \subseteq \Sigma^*$ is *dense* if every word of $\Sigma^*$
is an infix of some word of $L$, as in [prefix-dense, suffix-dense and infix-dense
languages](prefix-suffix-and-infix-dense-languages.md).

**Theorem (Ibarra and McQuillan).** Given a $2\mathrm{NCM}$ machine $M$ over a one-letter
input alphabet, it is decidable whether $L(M)$ is dense (Proposition 13).

The decision procedure rests on a result of Ibarra, Jiang, Tran and Wang, cited by the source
as its reference [11]: every $2\mathrm{NCM}$ accepting a unary language can be converted
effectively into a finite automaton, and density is decidable for the languages of finite
automata.

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)
- [Deterministic two-way automaton](../../../regular-languages/automata-and-expressions/two-way-finite-automata/two-way-dfa.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The effective conversion of a unary $2\mathrm{NCM}$ into a finite automaton, which the source
takes from its reference [11] (Ibarra, Jiang, Tran and Wang).

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23 (2018), pp. 189–199, doi:10.25596/jalc-2018-189; read as arXiv:1903.03018v1, <https://arxiv.org/abs/1903.03018v1>, whose numbering is used here: Proposition 13 and the paragraph before it in Section 3, with its reference [11] for the
  conversion of unary $2\mathrm{NCM}$ machines into finite automata.
