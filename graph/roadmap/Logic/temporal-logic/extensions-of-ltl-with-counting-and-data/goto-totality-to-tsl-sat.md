# Universal GOTO halting reduces to TSL satisfiability over uninterpreted symbols

For each GOTO program $\mathcal G$ one can effectively construct a temporal stream logic formula $\psi_{\mathcal G}$ that is satisfiable in the theory of uninterpreted functions, which imposes no axioms, if and only if $\mathcal G$ halts on every nonnegative integer input.

The construction conjoins the numeral formula $\varphi_{\mathrm{num}}$ of [A TSL formula forces equality on encoded numerals](tsl-uninterpreted-numerals.md), for the constant $z$, unary function $f$, and binary predicate $R$, with the following simulation constraints. Use the program's registers as cells, together with a location cell $q$ and an input counter $i$, all distinct and disjoint from the numeral formula's cells. For the locations $\ell_0,\ldots,\ell_m$, introduce distinct fresh constant symbols $d_0,\ldots,d_m$ and distinct fresh unary predicate symbols $P_0,\ldots,P_m$. Require $P_j(d_k)$ to hold exactly when $j=k$ for $0\le j,k\le m$. At time zero assign $z$ to $i$ and $d_m$ to $q$. At every step from time one onward, if $P_j(q)$ holds for $0\le j<m$, preserve $i$ and perform the instruction at $\ell_j$: use $f$ for increment, $z$ for reset, $R$ for an equality test, and the constant for the selected successor location to update $q$. Registers not assigned by the instruction receive self-updates. At those same steps, if $P_m(q)$ holds, assign $d_0$ to $q$, copy the current $i$ into $v_0$, reset every other register to $z$, and update $i$ to $f(i)$, all simultaneously. Require $P_m(q)$ to hold at infinitely many time steps.

## Depends on

- [Temporal stream logic modulo theories](temporal-stream-logic-modulo-theories.md)
- [GOTO programs with increment, reset, and equality jumps](goto-programs.md)
- [A TSL formula forces equality on encoded numerals](tsl-uninterpreted-numerals.md)

## Proof depends on

- [Satisfies At check](satisfies-at-check.md)
- [Satisfies At update](satisfies-at-update.md)

## Sources

- Bernd Finkbeiner, Philippe Heim and Noemi Passing, "Temporal Stream Logic modulo Theories", FoSSaCS (2022), doi:10.1007/978-3-030-99253-8_17; full version arXiv:2104.14988v2, Section 5, pp. 12–13, and Appendix C, GOTO-to-TSL construction and Lemma 12, pp. 31–33.
