# Unrestricted timed synthesis over rational time is undecidable for two-clock winning conditions

Let $A,B$ be finite alphabets. In round $i\ge 1$, Alice chooses $a_i\in A$ and a timestamp $t_i\in\mathbb Q_{\ge 0}$ with $t_i\ge t_{i-1}$, where $t_0=0$. Bob immediately replies with $b_i\in B$. Alice wins if the infinite word $((a_i,b_i),t_i)_{i\ge 1}$ belongs to $L_\omega(W)$, the language accepted by the given nondeterministic timed automaton $W$ in Piórkowski's model.

Here $W$ has two clocks. Its rules read a symbol of $A\times B$, test a guard and reset a subset of the clocks. Clocks start at zero and advance by the elapsed time. Guards are Boolean combinations of comparisons of clocks or clock differences with integers. Each transition consumes a letter. The acceptance condition is the thesis's Büchi condition for infinite runs.

Bob's controller is a deterministic timed automaton with output. It reads the timed input letters and produces one reply on each step. Neither the number of its clocks nor its guard constants are bounded in advance. It is undecidable whether there exists such a controller for which every resulting play lies outside $L_\omega(W)$.

## Depends on

- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md): only the Büchi acceptance condition. The timestamps and guard syntax here follow the thesis.
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Marked reverse run words for timed synthesis](marked-reverse-run-words-for-timed-synthesis.md): the underlying word of the timed run encoding.
- [Finiteness of reachability sets of lossy counter machines is Σ⁰₁-complete](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/finiteness-for-lossy-counter-machines-sigma01-complete.md): the finiteness problem; the four-counter restriction used here is Theorem 8.5 of the thesis.
- [Rational unit intervals for reverse counter runs](rational-unit-intervals-for-reverse-counter-runs.md)
- [Two clocks for reports of a missing copy](two-clocks-for-reports-of-a-missing-copy.md)
- [Bounded storage for reports on reverse runs](bounded-storage-for-reverse-run-reports.md)
- [Perturbing a forgotten first-block time](perturbing-a-forgotten-first-block-time.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Check the four-counter finiteness input and the rational-time guard and acceptance conventions against the thesis. In the separate reduction here use the first report only. The two-clock specification is fixed by the machine; only the controller in the finite case uses the reachability bound. A correct report must work even if the remaining input becomes malformed.

## Related results

- [Region controllers for timed synthesis](region-controllers-for-timed-synthesis.md): the real-time model used for the fixed-clock question, not the definition of this rational-time game.
- [Timed synthesis is decidable for a fixed clock bound](decidability-of-timed-synthesis-with-a-fixed-clock-bound.md): here the fixed bound is on the controller rather than on the specification.
- [One-clock timed synthesis problems are undecidable](one-clock-timed-synthesis-problems-are-undecid.md): the separate 1-resetting model for this choice of players.

## Sources

- R. Piórkowski, [*Tame the Infinite: Simplification Problems for Infinite-State Systems*](https://www.mimuw.edu.pl/media/uploads/doctorates/thesis-radoslaw-piorkowski.pdf), PhD thesis, University of Warsaw (2022), §2.2, pp. 36–37 (infinite runs and acceptance), §§2.5.1–2.5.4, pp. 53–56, especially (2.5) for timestamps and (2.6) for letter-labelled rules; §3.3, Definition 3.7 and Problem 3.8, pp. 68–69; Theorems 8.2 and 8.5, pp. 119–120; §8.3, pp. 122–124, and §8.5, pp. 129–134, Lemmas 8.15–8.17.
- L. Clemente, S. Lasota and R. Piórkowski, [*Timed Games and Deterministic Separability*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol168-icalp2020/LIPIcs.ICALP.2020.121/LIPIcs.ICALP.2020.121.pdf), ICALP 2020, LIPIcs 168, §3, p. 121:6, for the related real-time game. The one-clock claim in §6, Theorem 6.1, p. 121:13, is not used here.
- L. Clemente, S. Lasota and R. Piórkowski, *Timed Games and Deterministic Separability*, [arXiv:2004.12868v1](https://arxiv.org/pdf/2004.12868v1), §1, Theorems 1.1–1.3, pp. 2–3, §3, p. 6, §6, Theorem 6.1, p. 13, and Appendix C, pp. 20–23, for the earlier formulation and reduction outline, not as a proof of the two-clock theorem.
- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [*One-Clock Synthesis Problems*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/LIPIcs.STACS.2026.64/LIPIcs.STACS.2026.64.pdf), STACS 2026, LIPIcs 364, §1, p. 64:2, reference [32], p. 64:21, §6, Theorem 11, pp. 64:12–13, and §7, p. 64:18, for the qualification on the one-clock case.
- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, *One-Clock Synthesis Problems*, [arXiv:2601.04902v1](https://arxiv.org/pdf/2601.04902v1), §1, p. 2, reference [31], p. 30, and §6, Theorem 23 and the 1-resetting convention, p. 21.
