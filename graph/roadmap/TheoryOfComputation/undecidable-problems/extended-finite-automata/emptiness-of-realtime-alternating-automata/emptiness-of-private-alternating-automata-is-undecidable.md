# Emptiness of realtime private alternating automata is undecidable

No algorithm decides, given a [realtime private alternating finite automaton](pafa.md), whether
its [language](language-3.md) is empty.

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** The emptiness problem for
realtime private alternating finite automata is undecidable: no algorithm decides, given a
PAFA $P$, whether some input word is accepted by $P$ with some existential strategy.

Blind alternating automata are the private alternating automata whose universal part always
hands the same state to the existential part, so an existential strategy is one word written
in advance, the certificate ([blind alternating automata are the blind private alternating
automata](blind-alternating-private-iff.md)). The [undecidability of emptiness for blind alternating
automata](emptiness-of-blind-alternating-automata-is-undecidable.md) therefore carries over to private alternating automata.

## Depends on

- [Realtime private alternating finite automaton](pafa.md)
- [Language of a PAFA](language-3.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of blind alternating finite automata is undecidable](emptiness-of-blind-alternating-automata-is-undecidable.md)
- [BAFAs are the blind private alternating automata](blind-alternating-private-iff.md)

## Expansion

The step from the blind case needs a *computable* translation of a blind alternating automaton
into a private alternating one with the same language: the repository's equivalence states the
existence of the translation, not that an algorithm produces it, so the reduction is not
complete until a page states that the translation is effective.

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): the Abstract ("We show that the emptiness problem is undecidable for PAFAs"), Section 1
  and the definition of blind alternating automata as restricted private alternating automata
  in Section 3, with Theorem 3.7.
