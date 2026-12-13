# Arithmetical accepting-run codes for real-time one-counter automata

Fix $\Omega=\{a,b,E,A,B,F,0\}$ and the effective numbering of real-time Büchi one-counter automata over $\Omega$. A run starts in the initial state with counter zero, reads one letter at each step and accepts if a designated state recurs infinitely often.

Runs can be coded by infinite binary words so that the predicate $R(z,\sigma,r)$ saying that $r\in\{0,1\}^\omega$ codes an accepting run of automaton $C_z$ on $\sigma\in\Omega^\omega$ is arithmetical in its arguments. In particular, $\sigma\in L(C_z)$ holds exactly when such an $r$ exists. The arithmetical predicate checks a **given** run; the existential quantifier choosing a run is not part of that predicate.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [Arithmetical predicates and the analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, Definition 3.5, the observation immediately before Theorem 3.9, and its use in the first paragraph of the proof, pp. 346, 348–349; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).
