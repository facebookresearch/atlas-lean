# Density is undecidable for unary two-way automata with one counter

Let $2\mathrm{DFA}$ be the two-way deterministic finite automata, a two-way automaton as in [the deterministic two-way automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-dfa.md), with end-markers on both sides of the input added; it accepts when it enters an accepting state; a *two-way deterministic automaton with one unrestricted counter* adds one counter over the natural numbers that each transition increments, decrements or leaves alone and whose zero test the transition may read, with no bound on the number of reversals, as in [reversal-bounded counter machines](reversal-bounded-counter-machines.md) but with a two-way input head and no reversal bound. A language $L \subseteq \Sigma^*$ is *dense* if every word of $\Sigma^*$ is an infix of some word of $L$, as in [prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md).

**Theorem (Ibarra and McQuillan).** It is undecidable, given a two-way deterministic finite
automaton $M$ with one unrestricted counter over a one-letter input alphabet $\{a\}$, whether
$L(M)$ is dense (Proposition 14).

The proof reduces the halting problem for a machine $Z$ with no input and two unrestricted
counters, both initially zero. It uses that such a machine may be assumed to run, when it does
not halt, into an [infinite loop with increasing counter values](halting-of-two-counter-machines-with-unbounded-counters.md); the source
states this right after citing Minsky for the undecidability of halting. On input $a^k$, between its end-markers, $M$
simulates $Z$, holding the first counter of $Z$ in its own counter and the second in the
position of its input head; $M$ accepts if the simulation tries to move past the right
end-marker, and rejects if $Z$ halts. So $L(M) = a^*$ when $Z$ does not halt and $L(M)$ is
finite when it does, and $L(M)$ is dense exactly when $Z$ does not halt.

In the proof the position of the input head serves as the second counter of $Z$. With
reversal-bounded counters instead, density on a one-letter alphabet is
[decidable](density-is-decidable-for-unary-two-way-reversal-bounded-counter-machines.md), while for two reversal-bounded counters over an arbitrary alphabet it
is [undecidable](density-of-two-way-two-counter-machines.md) again.

## Depends on

- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)
- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)
- [Deterministic two-way automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-dfa.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable for two-counter machines whose counters are unbounded when they do not halt](halting-of-two-counter-machines-with-unbounded-counters.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23 (2018), pp. 189–199, doi:10.25596/jalc-2018-189; read as arXiv:1903.03018v1, <https://arxiv.org/abs/1903.03018v1>, whose numbering is used here: Proposition 14 with its proof, and Corollary 12 and Proposition 13 of Section 3 for the
  neighbouring models.
