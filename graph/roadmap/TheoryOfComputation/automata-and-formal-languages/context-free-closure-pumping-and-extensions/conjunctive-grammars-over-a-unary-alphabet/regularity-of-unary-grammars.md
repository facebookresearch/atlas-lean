# Regularity of unary conjunctive grammars is undecidable

No algorithm decides, for a conjunctive grammar over a one-letter alphabet, whether its language is regular.

**Theorem (Jeż and Okhotin; Theorem 5 of the source).** There is no algorithm that decides, given a [conjunctive grammar](conjunctive-grammars.md) $G$ over the alphabet $\{a\}$, whether $L(G)$ is regular, that is, whether $L(G) \subseteq a^*$ is accepted by a finite automaton. That is, under a standard computable encoding of these grammars by natural numbers, the set of codes of the grammars with a regular language is not decidable.

## Depends on

- [Conjunctive grammars](conjunctive-grammars.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Unary conjunctive grammars for the valid and invalid computations of a Turing machine](unary-grammars-for-computation-histories.md)
- [Unary equations for notations recognized by finite automata](unary-equations-for-finite-automaton-notations.md)
- [The emptiness index set is $\Pi^0_1$-complete](../../../degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md)

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Theorem 5 and its proof in Section 5.
