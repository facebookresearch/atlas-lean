# Abstract configurations of a restricted LAVASS

In [Witnessing certificates for restricted LAVASS](../witnessing-certificates-for-restricted-lavass.md): The abstraction (Section 4.2, Definition 10): an abstract configuration stores a control state, for each counter pair the residues of the two counters modulo a loop length $\ell_i$ (or the actual values when $\ell_i = \top$, with $\bot$ for a counter not yet initialised), the differences between consecutive $y$-counters up to a bound $U_i$, and the lengths $\ell_1, \dots, \ell_d$, with bounds $M_i$ and $U_i$ given by explicit formulas in $|Q|$; the abstract transition relation updates them.

## Depends on

- [Restricted labelled affine VASS](../restricted-labelled-affine-vass.md)
- [Labelled affine vector addition systems with states](../labelled-affine-vector-addition-systems-with-states.md)

## Proof depends on

None.

## Expansion

This page becomes ready once:

- The exact definition, with the source's formulas for the bounds $M_i$ and $U_i$ and its abstract transition relation, from a source read first-hand (statement prerequisite; not yet stated)

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi 10.4230/LIPIcs.STACS.2024.29, Section 4.2, Definition 10 (not read; unverified).
