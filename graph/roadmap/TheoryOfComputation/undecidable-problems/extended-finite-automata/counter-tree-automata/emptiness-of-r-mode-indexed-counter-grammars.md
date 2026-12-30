# Emptiness of indexed counter grammars under R-mode derivation

**Goal.** It is undecidable, for an [indexed counter grammar](indexed-counter-grammar-r-mode.md) $G$ whose words $\beta_i$ in its (T1) and (T2) productions are all powers of $\gamma$, whether $L_R(G)=\emptyset$. Grammars are given by a primcodable encoding, and decidability is meant [as for multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The first source below draws this from the Turing-completeness of indexed counter grammars under R-mode derivation, which it credits to Theorem 5.1 of the second source. Whether that theorem covers the grammars with all $\beta_i$ powers of $\gamma$, and how undecidability of emptiness follows from it, is to be checked there; until then this page states a goal.

## Depends on

- [Indexed counter grammars with R-mode derivations](indexed-counter-grammar-r-mode.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None among the pages.

## Expansion

- Source check: the statement of Theorem 5.1 of Duske, Middendorf and Parchmann, the form of the grammars it uses, and the step from Turing-completeness to the undecidability of emptiness for the class above.

## Sources

- Luisa Herrmann and Richard Mörbitz, "Global one-counter tree automata", *Theoretical Computer Science* 1071, 2026, article 115840, doi:[10.1016/j.tcs.2026.115840](https://doi.org/10.1016/j.tcs.2026.115840), in the numbering of arXiv:2406.15090v1, Section 5.1, p. 10, for the use of this fact and its credit to the second source.
- J. Duske, M. Middendorf and R. Parchmann, *Indexed counter languages*, RAIRO – Theoretical Informatics and Applications 26(1), 1992, pp. 93–113, doi:[10.1051/ita/1992260100931](https://doi.org/10.1051/ita/1992260100931), Theorem 5.1 (not read; unverified).
