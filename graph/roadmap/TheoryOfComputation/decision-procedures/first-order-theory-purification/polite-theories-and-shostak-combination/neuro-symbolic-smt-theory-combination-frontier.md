# Non-disjoint and proof-producing SMT theory combination frontier

Frontier umbrella covering non-disjoint theory combination (Ghilardi), local theory extensions (Sofronie-Stokkermans), and flexible modular proof-production architectures for $\mathrm{DPLL}(T)$ SMT solvers (Barbosa et al.).

This frontier umbrella tracks extensions of classical disjoint theory combination toward non-disjoint theories and modular proof production for SMT solving:

1. **Non-disjoint theory combination (Ghilardi 2004):** Generalizes Nelson–Oppen to theories sharing a common base theory $T_0$ via model-theoretic compatibility conditions (to be verified against Ghilardi 2004, Section 4, when expanding this umbrella into settled nodes).
2. **Local theory extensions (Sofronie-Stokkermans 2005; 2008, Definition 7 and Section 8.1, Lemma 21):** Reduces ground satisfiability in a local theory extension $T_0 \subseteq T_0 \cup K$ hierarchically to the base theory $T_0$ via finite partial-model instantiation $K[G]$, flattening, and purification.
3. **Flexible proof-producing SMT architecture (Barbosa et al. 2022, Sections 2–4 and Section 8, author's copy p. 18):** Designs a modular internal proof-production architecture for industrial-strength SMT solvers (cvc5) that records internal proof trees across preprocessing, SAT solving, and theory combination and supports post-processing into multiple external formats; Section 8 notes that backends targeting the LFSC checker and the Lean 4, Isabelle/HOL, and Coq proof assistants (the latter two via Alethe) are under development.

## Expansion

Expand this frontier umbrella into self-contained settled pages:

1. Ghilardi's non-disjoint combination theorem via $T_0$-compatibility (Ghilardi 2004, *Journal of Automated Reasoning* 33(3–4):221–249, Section 4).
2. Hierarchical reasoning in local theory extensions and their combinations (Sofronie-Stokkermans 2005, *CADE-20*, LNCS 3632; 2008, `arXiv:0810.2653`, Definition 7 and Lemma 21).
3. Modular proof production and post-processing proof backends for $\mathrm{DPLL}(T)$ SMT solvers (Barbosa et al., *IJCAR 2022*, LNCS 13385, pp. 15–35, Sections 2–4 and 8).

## Depends on

- [Polite combination theorem for non-stably-infinite theories](polite-theory-combination-theorem.md)
- [Delayed Theory Combination in DPLL(T)](delayed-theory-combination-in-dpll-t.md)

## Proof depends on

- [Polite combination theorem for non-stably-infinite theories](polite-theory-combination-theorem.md)
- [Delayed Theory Combination in DPLL(T)](delayed-theory-combination-in-dpll-t.md)

## Sources

- S. Ghilardi, "Model-theoretic methods in combined constraint satisfiability", *Journal of Automated Reasoning* 33(3–4):221–249, 2004, [doi:10.1007/s10817-004-6241-5](https://doi.org/10.1007/s10817-004-6241-5) (Section 4: non-disjoint theory combination).
- V. Sofronie-Stokkermans, "Hierarchic reasoning in local theory extensions", in *CADE-20*, LNCS 3632, Springer, 2005, pp. 219–234, [doi:10.1007/11532231_16](https://doi.org/10.1007/11532231_16) (Section 3: local theory extensions and hierarchical reasoning).
- V. Sofronie-Stokkermans, "On combinations of local theory extensions", `arXiv:0810.2653`, 2008, open copy [https://arxiv.org/pdf/0810.2653](https://arxiv.org/pdf/0810.2653) (Definition 7 and Section 8.1, Lemma 21: local theory extensions and hierarchical reduction to $T_0$).
- H. Barbosa, A. Reynolds, G. Kremer, H. Lachnitt, A. Niemetz, A. Nötzli, A. Ozdemir, M. Preiner, A. Viswanathan, S. Viteri, Y. Zohar, C. Tinelli, and C. Barrett, "Flexible proof production in an industrial-strength SMT solver", in *IJCAR 2022*, LNCS 13385, Springer, 2022, pp. 15–35, [doi:10.1007/978-3-031-10769-6_3](https://doi.org/10.1007/978-3-031-10769-6_3), author's copy [https://theory.stanford.edu/~barrett/pubs/BRK+22.pdf](https://theory.stanford.edu/~barrett/pubs/BRK+22.pdf) (Sections 2–4: modular internal proof-production architecture; Section 8, author's copy p. 18: post-processing proof backends under development for LFSC, Lean 4, Isabelle/HOL, and Coq via Alethe).
