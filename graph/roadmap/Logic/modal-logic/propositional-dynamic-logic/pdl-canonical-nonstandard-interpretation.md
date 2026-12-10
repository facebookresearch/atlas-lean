# The canonical nonstandard PDL interpretation

The worlds of the canonical interpretation $N$ are the inclusion-maximal Segerberg-consistent
sets of PDL formulas. For every formula $\psi$ and every program $\alpha$, put

$$
\begin{aligned}
\llbracket \psi \rrbracket_N &= \{u : \psi \in u\},\\
u R_\alpha^N v &\quad\Longleftrightarrow\quad \text{for every formula }\chi,\ [\alpha]\chi \in u \ \,\Rightarrow\, \chi \in v.
\end{aligned}
$$

These assignments make $N$ a nonstandard PDL interpretation. In particular the construction
interprets programs that are tests by the identity on worlds containing the guard; its
iteration relation is not required to be the standard reflexive-transitive closure.

## Depends on

- [Lindenbaum's lemma for the Segerberg system](segerberg-lindenbaum.md)
- [Nonstandard interpretations for the PDL completeness proof](pdl-nonstandard-interpretation.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §7.1, Lemmas 7.2–7.4 and Theorem 7.5, pp. 204–208 (including Lemma 7.4(iii), the test case).
