# Non-disjoint and proof-producing SMT theory combination frontier

Frontier umbrella covering non-disjoint theory combination (Ghilardi's $T_0$-compatibility), local theory extensions (Sofronie-Stokkermans), and flexible proof production for certifying $\mathrm{DPLL}(T)$ SMT solving independently of search heuristics.

This frontier umbrella tracks extensions of classical disjoint theory combination toward non-disjoint theories and independently certified SMT solving:

1. **Non-disjoint theory combination (Ghilardi 2004):** Generalizes Nelson–Oppen to theories $T_1, T_2$ sharing a universal base theory $T_0 \subseteq T_i$ under $T_0$-compatibility ($T_0$ admits a model completion $T_0^*$ such that every $T_i$-model embeds into a $(T_i \cup T_0^*)$-model), together with local finiteness of $T_0$ for decidability transfer.
2. **Local theory extensions (Sofronie-Stokkermans 2005):** Decides quantifier-free satisfiability in extensions $T_0 \cup K$ by finite hierarchical instantiation of axioms in $K$ reducing to $T_0$.
3. **Flexible proof-producing SMT solving (Barbosa et al. 2022):** Produces modular, machine-checkable proof certificates (such as Alethe and LFSC) for $\mathrm{DPLL}(T)$ solving and theory combination so that soundness is verified independently of internal solver heuristics.

## Expansion

Expand this frontier umbrella into self-contained settled pages:

1. Ghilardi's non-disjoint combination theorem via $T_0$-compatibility and locally finite shared base theories (Ghilardi 2004, *Journal of Automated Reasoning* 33(3–4):221–249, Section 4).
2. Hierarchical reasoning in local theory extensions (Sofronie-Stokkermans 2005, *CADE-20*, LNCS 3632, Section 3).
3. Modular proof production and independent certificate checking for $\mathrm{DPLL}(T)$ SMT solvers (Barbosa et al., "Flexible Proof Production in an Industrial-Strength SMT Solver", *IJCAR 2022*, LNCS 13385, pp. 15–35, `doi:10.1007/978-3-031-10769-6_3`).

## Depends on

- [Polite combination theorem for non-stably-infinite theories](polite-theory-combination-theorem.md)
- [Delayed Theory Combination in DPLL(T)](delayed-theory-combination-in-dpll-t.md)

## Proof depends on

- [Polite combination theorem for non-stably-infinite theories](polite-theory-combination-theorem.md)
- [Delayed Theory Combination in DPLL(T)](delayed-theory-combination-in-dpll-t.md)

## Sources

- S. Ghilardi, "Model-theoretic methods in combined constraint satisfiability", *Journal of Automated Reasoning* 33(3–4):221–249, 2004, [doi:10.1007/s10817-004-6241-5](https://doi.org/10.1007/s10817-004-6241-5) (Section 4: $T_0$-compatible non-disjoint theory combination).
- V. Sofronie-Stokkermans, "Hierarchic reasoning in local theory extensions", in *CADE-20*, LNCS 3632, Springer, 2005, pp. 219–234, [doi:10.1007/11532231_16](https://doi.org/10.1007/11532231_16) (Section 3: local theory extensions).
- H. Barbosa, A. Reynolds, G. Kremer, H. Lachnitt, A. Niemetz, A. Nötzli, A. Ozdemir, M. Preiner, A. Viswanathan, S. Viteri, Y. Zohar, C. Tinelli, and C. Barrett, "Flexible proof production in an industrial-strength SMT solver", in *IJCAR 2022*, LNCS 13385, Springer, 2022, pp. 15–35, [doi:10.1007/978-3-031-10769-6_3](https://doi.org/10.1007/978-3-031-10769-6_3) (Sections 2–4: modular proof production and certificate checking).
