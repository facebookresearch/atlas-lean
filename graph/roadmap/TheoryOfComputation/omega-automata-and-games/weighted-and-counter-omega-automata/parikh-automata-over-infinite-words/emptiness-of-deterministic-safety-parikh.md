# Emptiness of deterministic safety and co-Büchi Parikh automata is undecidable

For Parikh automata over infinite words, nonemptiness is NP-complete under reachability and Büchi acceptance but undecidable under safety and co-Büchi acceptance, already for deterministic automata.

**Theorem.** There is no algorithm that decides, given a deterministic safety Parikh automaton, whether its language of infinite words is nonempty; and there is no algorithm that decides, given a deterministic co-Büchi Parikh automaton, whether its language is nonempty (see [Parikh automata over infinite words](parikh-automata-over-infinite-words.md)).

## Depends on

- [Parikh automata over infinite words](parikh-automata-over-infinite-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), for the safety
  condition
- [Whether a counter machine has an infinite run from some configuration is undecidable](../../../equivalence-of-models/counter-machines/infinite-runs-from-arbitrary-configurations.md), for the
  co-Büchi condition
- [Deterministic Parikh automata check infinite runs of counter machines](safe-words-of-parikh-automata-and-counter-machines.md)

## Remarks

The source's claims beyond the statement above.

- Nonemptiness is NP-complete for reachability and for Büchi Parikh automata (Theorem 7 of the source). Universality is coNP-complete for deterministic safety and deterministic co-Büchi Parikh automata, and undecidable for deterministic synchronous reachability, nondeterministic safety, deterministic synchronous Büchi and nondeterministic co-Büchi Parikh automata (Theorem 8).

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, "Parikh Automata over Infinite Words", in *42nd IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2022)*, Leibniz International Proceedings in Informatics 250, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2022, article 40, doi:[10.4230/LIPIcs.FSTTCS.2022.40](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40); read as arXiv:2207.07694v3, whose numbering is used here: Theorem 7 with the proofs of its items 3 and 4 (Appendix C.1), Lemma 3 and Theorem 8.
