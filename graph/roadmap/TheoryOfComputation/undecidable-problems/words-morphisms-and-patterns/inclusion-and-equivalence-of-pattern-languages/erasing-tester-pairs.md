# Freydenberger–Reidenbach tester pairs for erasing equivalence

This proof obligation concerns the tester pairs used in the binary part of Nowotka and Wiedenhöft's erasing-equivalence construction. Let $A$ be the input two-counter automaton. For $1\le i\le\mu$, the terminal-free patterns $\gamma_i,\delta_i$ are those of Freydenberger and Reidenbach. They occur in the two blocks

$$
\widehat{\beta}_i=x_i\gamma_i x_i\delta_i x_i,
\qquad \ddot{\beta}_i=x_i\eta_i x_i,
$$

where $x_i$ is a fresh variable and $\eta_i=z_i z'_i z'_i z_i$. The index $\mu+1$ is additional: there $\gamma_{\mu+1}$ and $\delta_{\mu+1}$ are single fresh variables and $\eta_{\mu+1}=z_{\mu+1}^4$.

## Expansion

Separate the choice of the nonempty suffix block by the length constraints from the tests supplied by the pairs $\gamma_i,\delta_i$. In the case where the two length-one variables $z,z'$ have distinct images, identify the original tests on the candidate computation encoding and on the auxiliary word. Keep the extra pair for equal images of $z,z'$ separate from the imported pairs.

## Depends on

- [Pattern languages with length constraints](pattern-languages-with-length-constraints.md)
- [Emptiness of nondeterministic two-counter automata without input](two-counter-automaton-emptiness.md)

## Proof depends on

The verification of the individual tester pairs is the proof obligation to expand here.

## Sources

- Dirk Nowotka and Max Wiedenhöft, [“The Equivalence Problem of E-Pattern Languages with Length Constraints Is Undecidable”](https://doi.org/10.4230/LIPIcs.CPM.2025.4), CPM 2025, proof of Theorem 8, pp. 4:8–4:9 (the two blocks, the imported pairs, and the additional pair).
- The source for the imported pairs identified there as reference [11] is Dominik D. Freydenberger and Daniel Reidenbach, [“Bad News on Decision Problems for Patterns”](https://doi.org/10.1016/j.ic.2009.04.002), *Information and Computation* 208 (2010), 83–96.
