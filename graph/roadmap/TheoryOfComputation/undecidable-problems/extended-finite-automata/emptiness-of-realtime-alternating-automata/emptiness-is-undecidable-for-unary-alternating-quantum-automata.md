# Emptiness of unary alternating quantum finite automata is undecidable

No algorithm decides, given a realtime alternating quantum finite automaton over a one-letter
alphabet, whether it accepts some input.

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** The emptiness problem for
realtime [alternating quantum finite automata](alternating-quantum-finite-automata.md) over unary alphabets is undecidable:
there is no algorithm that, given an AQFA $R$ with input alphabet $\{a\}$, decides whether
$R$ accepts some word $a^m$. Instances are finite: the entries of the operation elements are
algebraic numbers, each given by its minimal polynomial over $\mathbb{Q}$ and an isolating
rectangle with rational corners in the complex plane (the source states the theorem without fixing the amplitudes; its examples, as in
[Theorem 4.3](alternating-quantum-automata-recognize-the-unary-squares-language.md), use rational entries).

Unary [NQFAs and UQFAs](quantum-finite-automata.md) recognize only regular languages, so the undecidability comes
from combining the two kinds of branching.

The source's proof runs through a one-way AQFA $O$ that simulates a given Turing machine $M$
on the empty word, a simulation it takes from its reference [34]: after reading the input the
head rests on the right end-marker, the automaton guesses the successive configurations with
existential states and eliminates the wrong guesses with universal ones, and on a halting
configuration it mimics the machine's decision. A realtime AQFA $R$ then runs a number of
steps of that simulation that grows with the length of its unary input. If $M$ accepts the
empty word, $R$ accepts some — indeed infinitely many — sufficiently long unary inputs, and
otherwise it accepts none, so an emptiness test for $R$ would decide whether $M$ accepts the
empty word.

## Depends on

- [Alternating quantum finite automata](alternating-quantum-finite-automata.md)
- [Quantum finite automata](quantum-finite-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

The simulation the proof starts from has no page yet:

- one-way alternating quantum finite automata simulate the computation of a given Turing
  machine on a given input, with the head resting on the right end-marker, the successive
  configurations guessed existentially and the wrong guesses eliminated universally — Abuzer
  Yakaryılmaz, "Quantum alternation", in *Computer Science Symposium in Russia*, Lecture Notes
  in Computer Science 7913, Springer, 2013, pp. 334–346, and *Lobachevskii Journal of
  Mathematics* 37(6), 2016, pp. 637–649, the source's references [34] and [35] (proof
  prerequisite; not yet stated).

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019). Read in arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Theorem 4.4 with its proof, and the paragraph before Theorem 4.3 for the unary
  languages of NQFAs and UQFAs.
