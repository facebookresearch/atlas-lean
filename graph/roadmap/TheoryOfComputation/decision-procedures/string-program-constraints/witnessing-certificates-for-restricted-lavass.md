# Witnessing certificates for restricted LAVASS

A restricted labelled affine VASS has a non-empty language if and only if it has a witnessing certificate, an abstract run through a finite abstraction of its configurations, with counter values kept as residues, from which a concrete accepting run is obtained by pumping simple loops.

## Depends on

- [Restricted labelled affine VASS](restricted-labelled-affine-vass.md)

## Proof depends on

None.

## Expansion

This node still needs its statements and proofs broken down; the source parts are these.

The abstraction (Section 4.2, Definition 10): an abstract configuration stores a control state, for each counter pair the residues of the two counters modulo a loop length $\ell_i$ (or the actual values when $\ell_i = \top$, with $\bot$ for a counter not yet initialised), the differences between consecutive $y$-counters up to a bound $U_i$, and the lengths $\ell_1, \dots, \ell_d$, with bounds $M_i$ and $U_i$ given by explicit formulas in $|Q|$; the abstract transition relation updates them.

The certificates (Section 4.3): a reachability certificate is an abstract configuration path with positions $X, Y, L$ satisfying conditions (a)–(f); the set of $y$-constraints it induces, each of the form $y_i - y_{i+1} = \delta_i$ or $y_i - y_{i+1} \ge \delta_i$; and the extra conditions that make it a witnessing certificate (a simple path up to position $Y(a)$, the bound $n - Y(a) \le 2 d M_{d+1}$ on the remaining length $n - Y(a)$ of a path of length $n$, with $M_{d+1}$ from Definition 10 and $a$ the largest index with $\ell_a \ne \top$, a final abstract configuration respecting the induced $y$-constraints, and $\mathrm{val}(\pi(R), x_a) \le \mathrm{val}(\pi(R), y_a)$).

The equivalence: Theorem 11 (Section 4.3), Proposition 12 (a witnessing certificate gives a run in $L(V)$, by pumping the loops at the positions $L$ from the last counter pair to the first; Appendix A.3) and Proposition 13 (an accepting run gives a witnessing certificate; Section 5, with Lemma 14 and the removal of loops).

The proof of Proposition 9 writes $2 M_{d+1}$ for that bound, while Section 4.3 and the proof of Proposition 13 have $2 d M_{d+1}$. A good expansion states Definition 10 and the three certificate notions with the source's exact bounds, then Theorem 11, Proposition 12 and Proposition 13 as pages of their own, with Lemma 14 and the loop-removal argument as the pages Proposition 13 depends on.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 4 (4.1 key observations, 4.2 abstract configurations, Definition 10, 4.3 witnessing certificates, Theorem 11), Section 5 (Propositions 12 and 13, Lemma 14) and Appendix A.3.
