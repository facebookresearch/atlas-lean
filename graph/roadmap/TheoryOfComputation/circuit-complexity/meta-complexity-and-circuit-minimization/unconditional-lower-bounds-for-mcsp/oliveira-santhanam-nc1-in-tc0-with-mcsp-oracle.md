# Oliveira–Santhanam: NC1 is contained in TC0 with an MCSP oracle

All circuit classes here are non-uniform, as in the source: "whenever we talk about circuit classes such as $\mathrm{AC}^0$, $\mathrm{ACC}^0$, and $\mathrm{TC}^0$, we mean non-uniform circuit classes" (Section 5).

**Theorem (Oliveira–Santhanam).** $\mathrm{NC}^1 \subseteq (\mathrm{TC}^0)^{\mathrm{MCSP}}$: every function computed by polynomial-size formulas is computed by polynomial-size constant-depth threshold circuits with [MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md) oracle gates.

## Expansion

A good expansion defines $\mathrm{TC}^0$ circuits with oracle gates and proves the inclusion as Oliveira and Santhanam do.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [NC](../../../complexity-classes/time-and-space-complexity-classes/nc.md)

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", *46th International Colloquium on Automata, Languages, and Programming (ICALP 2019)*, LIPIcs 132, 66:1–66:15, https://doi.org/10.4230/LIPIcs.ICALP.2019.66: Section 5, p. 66:8 ("Combined with the inclusion $\mathrm{NC}^1 \subseteq (\mathrm{TC}^0)^{\mathrm{MCSP}}$ of [25], Corollary 5.1 yields the following.").
- I. C. Oliveira and R. Santhanam, "Conspiracies between learning algorithms, circuit lower bounds, and pseudorandomness", *32nd Computational Complexity Conference (CCC 2017)*, LIPIcs 79, article 18, https://doi.org/10.4230/LIPIcs.CCC.2017.18; cited by Golovnev et al. as [25]; not read.
