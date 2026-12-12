# Decision problems for timed languages

Undecidable questions about the timed languages that timed automata accept: universality, determinizability, complementability, clock minimization, deterministic membership, opacity, monitorability and timed regularity.

## Clock minimization

- [Undecidability of eliminating one clock over finite timed words](undecidability-of-eliminating-one-clock.md)
- [Universality for finite timed words at a fixed clock bound](finite-word-universality-at-a-fixed-clock-bound.md)
- [Unit-separated pairs in a finite timed word](unit-separated-pairs.md)
- [The unit-pair language needs exactly n clocks](clocks-for-unit-separated-pairs.md)
- [The marker language for clock minimization](clock-minimization-marker-language.md)
- [The marker construction preserves the clock bound](clock-bound-for-the-marker-language.md)
- [Clock lower-bound obligation after a rejected prefix](fixed-prefix-clock-lower-bound.md)

Tripakis showed that no algorithm can both decide whether one clock can be eliminated and construct a witness whenever one exists. Finkel's Theorem 2 rules out even the decision alone for each fixed $n\ge 2$. The one-clock case is different: Ouaknine and Worrell proved decidability of one-clock universality for finite timed words, and Finkel notes that it is decidable whether a one-clock automaton is equivalent to a clock-free one (Remark 3). For timed Büchi automata on infinite words, Finkel's Theorem 10 gives $\Pi^1_1$-hardness of deciding equivalence to an automaton with $n-1$ clocks for every fixed $n\ge 2$. Its words are infinite sequences of positive delays and letters; §2 does not require the sum of the delays to diverge.

Source: O. Finkel, [“Undecidable problems about timed automata”](https://doi.org/10.1007/11867340_14), FORMATS 2006, LNCS 4202, pp. 187–199; [author's version](https://arxiv.org/pdf/0712.1363v1), §§2, 4 and 6 (Tripakis's Problem 5, Theorem 2, Remark 3 and Theorem 10).

## Other decision problems

- [Deterministic membership of one-clock timed automata is undecidable](deterministic-membership-for-one-clock-timed.md)
- [Determinizability and complementability of timed automata are undecidable](determinizability-and-complementability-of-timed.md)
- [For timed Büchi automata, determinizability and complementability are Π¹₁-hard](for-timed-buchi-automata-determinizability-and-c.md)
- [Full and weak timed opacity of timed automata are undecidable](full-and-weak-timed-opacity-are-undecidable.md)
- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Timed monitorability of timed Büchi automata properties is undecidable](timed-monitorability-is-undecidable.md)
- [Timed regularity of the shuffle of two timed regular languages is undecidable](timed-regularity-of-the-shuffle-of-two-timed-reg.md)
- [Universality of one-clock timed automata with silent transitions or Büchi acceptance is undecidable](universality-of-one-clock-timed-automata-with-si.md)
