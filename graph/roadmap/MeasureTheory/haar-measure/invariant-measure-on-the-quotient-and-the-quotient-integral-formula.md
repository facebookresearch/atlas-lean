# Invariant measure on the quotient and the quotient integral formula

Let $G$ be a locally compact Hausdorff group with a countable basis of open sets and $H$ a closed subgroup, with [modular functions](modular-character.md) $\Delta_G$ and $\Delta_H$ (defined with right Haar measures). The space $H\backslash G$ of right cosets, with the quotient topology and the action of $G$ by right translation, carries a nonzero right $G$-invariant regular Borel measure if and only if

$$
\Delta_G|_H = \Delta_H ,
$$

for instance when $G$ and $H$ are both unimodular. Such a measure is then unique up to a positive scalar. Given right Haar measures $dg$ on $G$ and $dh$ on $H$, exactly one such measure $d\dot g$ satisfies

$$
\int_G f(g)\, dg = \int_{H\backslash G} \int_H f(h\dot g)\, dh\, d\dot g \qquad \text{for every } f \in C_c(G),
$$

where the inner integral is the [average](averaging-onto-compactly-supported-functions-on-the-quotient.md) of $f$ over the coset $\dot g$.

## Depends on

- [Haar measure](is-haar-measure.md), for the right Haar measures
- [Modular function of a locally compact group](modular-character.md), for the modular functions
- [Regular measure](../measures/regular-measures/radon-measures/regular.md), for regular Borel measures
- [Averaging onto compactly supported functions on the quotient](averaging-onto-compactly-supported-functions-on-the-quotient.md), for the inner integral

## Proof depends on

- [Averaging onto compactly supported functions on the quotient](averaging-onto-compactly-supported-functions-on-the-quotient.md), for defining the measure on $H\backslash G$ through the averaging map
- [Existence of Haar measure](existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md), for the Haar measures
- [Uniqueness of regular left-invariant measures up to a scalar](existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md), for the uniqueness of Haar measure up to a scalar

## Sources

- P. Garrett, "Unitary representations of topological groups", notes, 3 August 2014, <https://www-users.cse.umn.edu/~garrett/m/repns/notes_2014-15/06a_unitary_of_top.pdf>: §4, Definition [4.0.3] (modular function) and Theorem [4.0.6], p. 8 (existence exactly when the modular functions agree on $H$, uniqueness up to scalars, and the normalization by the integration formula on $C_c(G)$), for locally compact Hausdorff countably based groups (standing assumption, p. 1 and p. 5), with right Haar measures and right cosets.
