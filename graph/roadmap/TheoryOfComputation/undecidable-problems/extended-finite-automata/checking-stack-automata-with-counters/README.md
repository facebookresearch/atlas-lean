# Checking stack automata with reversal-bounded counters

Adding two reversal-bounded counters to one-way checking stack automata makes nondeterministic membership and deterministic emptiness undecidable, while deterministic membership stays decidable.

- [Marked](marked.md)
- [Marked Word](marked-word.md)
- [Move](move.md)
- [Stack Instruction](stack-instruction.md)
- [Stack](stack.md)
- [Valid](valid.md)
- [Step](step-2.md)
- [Counter](counter.md)
- [Step](step-3.md)
- [Rule](rule.md)
- [Machine](machine.md)
- [Configuration](configuration-2.md)
- [Initial](initial-2.md)
- [Step](step-4.md)
- [Accepts](accepts.md)
- [Language](language-3.md)
- [One Way](one-way.md)
- [Deterministic](deterministic.md)
- [NCSACM](ncsacm.md)
- [DCSACM](dcsacm.md)
- [NCSA](ncsa.md)
- [DCSA](dcsa.md)
- [Two DCM](two-dcm.md)
- [Membership Problem](membership-problem.md)
- [Emptiness Problem](emptiness-problem.md)
- [Model](model.md)
- [Checking stack automata with reversal-bounded counters](checking-stack-automata-with-reversal-bounded.md)
- [Membership for nondeterministic checking stack automata with two counters is undecidable](membership-for-nondeterministic-checking-stack.md)
- [Testing a fixed word on empty input](fixed-word-empty-input.md)
- [Transition labels preserve emptiness under determinization](transition-label-simulation.md)
- [Undecidability of emptiness for deterministic checking stack automata with two counters](two-counter-emptiness-undecidable.md)
- [The no-read/no-counter restriction](no-read-no-counter.md)
- [Simulating two-way input on a checking stack](input-copy-simulation.md)
- [The lower-bound reduction for two-way counter machines](two-way-counter-source-reduction.md)
- [Letter-bounded emptiness with a checking stack and two counters](letter-bounded-restricted-emptiness.md)

## Comparing the decision problems

Membership asks about one specified word; emptiness asks about all words. Ibarra and McQuillan's Proposition 2 relates nondeterministic membership to deterministic emptiness for **complete** classes: fix the store types and take all machines of the specified mode. It does not assert that the transfer works for subclasses that restrict store instructions according to the position of the input head. For checking stacks with reversal-bounded counters, deterministic membership is nevertheless decidable (Proposition 7).

For one-way deterministic checking stack automata with one reversal-bounded counter, emptiness is decidable under the *no-read/no-decrease* restriction: before the right input end-marker the machine neither reads the inside of the stack nor decreases the counter (Corollary 14). For an unrestricted one-way deterministic checking stack with one reversal-bounded counter, Proposition 12 instead proves an equivalence with emptiness for a two-way **nondeterministic** finite automaton with one reversal-bounded counter and no stack. The paper describes the latter decision problem as open; the equivalence is not a decision procedure.

## Sources

- O. H. Ibarra and I. McQuillan, “Variations of checking stack automata: Obtaining unexpected decidability properties,” *Theoretical Computer Science* 738 (2018), 1–12, [doi:10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). [arXiv:1705.09732v2](https://arxiv.org/abs/1705.09732v2), Section 2, Propositions 2, 7, 9 and 12, and Corollaries 10, 14 and 17.
