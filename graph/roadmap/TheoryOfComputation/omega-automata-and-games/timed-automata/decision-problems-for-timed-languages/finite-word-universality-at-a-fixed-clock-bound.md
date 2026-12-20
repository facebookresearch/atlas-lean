# Universality for finite timed words at a fixed clock bound

Fix an integer $n\ge 2$. No algorithm decides, given a timed automaton $\mathcal A$ with $n$ clocks and finite input alphabet $\Sigma$, whether

$$
L(\mathcal A)=(\mathbb R_{>0}\times\Sigma)^*.
$$

The inputs are finite sequences of strictly positive delays and letters, including the empty sequence. The automaton may be nondeterministic, reads one letter on each transition, uses diagonal-free guards and accepts by final states. The question is whether it accepts **every** such word over its own alphabet.

## Proof sketch

Ouaknine and Worrell reduce halting for a two-counter machine to nonuniversality: the timed automaton rejects precisely the timed encodings of halting computations. Their two-clock lower bound applies with strictly positive delays; the alphabet need not be unary.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) (undecidability of halting)

## Sources

- O. Finkel, [“Undecidable problems about timed automata”](https://doi.org/10.1007/11867340_14), FORMATS 2006, LNCS 4202, pp. 187–199; [author's version](https://arxiv.org/pdf/0712.1363v1), §2 and the last sentence of the proof of Theorem 2 (universality for $n$ clocks, $n\ge 2$).
- J. Ouaknine and J. Worrell, [“On the language inclusion problem for timed automata: closing a decidability gap”](https://www.cmi.ac.in/~madhavan/courses/qath-2015/reading/ow-lics04.pdf), LICS 2004, pp. 54–63, Remark 5 and Theorem 21 with footnote 6 and its proof sketch (two clocks; two events suffice for strongly monotonic time).
