# Finite rectangular-tape configurations stabilize to loops and tentacles

For the planar [rectangular-tape automaton $G_e$](rectangular-tape-automaton.md), start from a configuration with finite support relative to the blank background. After finitely many steps, the remaining red zones are rectangular loops and the remaining green zones are tentacles, meaning green zones obeying the tape-extension rules. This is an eventual shape assertion about the zones, not an assertion that the whole configuration is fixed thereafter.

## Depends on

- [Favereau and Salo's rectangular-tape automaton](rectangular-tape-automaton.md)

## Expansion

Break out the finite erasure argument for green zones, the classification of the red marker patterns, and the erasure of an invalid finite red component. The proof of Lemma 7 omits the intermediate spiral argument for the red zones; it should be supplied before this result becomes a formalization task.

## Sources

- T. Favereau and V. Salo, "Descriptive Complexity of Sensitivity of Cellular Automata", in *Cellular Automata and Discrete Complex Systems*, Springer, 2025, pp. 123–138, [doi:10.1007/978-3-032-01570-9_9](https://doi.org/10.1007/978-3-032-01570-9_9); read in [arXiv:2504.05012v2](https://arxiv.org/abs/2504.05012v2), §4.2, Lemma 7 and Figures 3–4.
