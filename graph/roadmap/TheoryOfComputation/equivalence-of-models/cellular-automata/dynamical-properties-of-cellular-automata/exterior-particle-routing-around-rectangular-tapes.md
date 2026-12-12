# Exterior particle routing around stabilized rectangular tapes

For the planar [rectangular-tape automaton $G_e$](rectangular-tape-automaton.md) started from a finite configuration, Favereau and Salo's routing lemma sends particles from outside the initial finite configuration to meet at a specified position of its region exterior to the red zones, after those zones have stabilized to rectangular loops. The source obtains the starting positions by tracing the two particle trajectories backward around the rectangles, with a right-moving particle to the left of the left-moving one before the meeting. Their starting positions can be placed far enough away for the red zones to stabilize first. The assertion concerns a target outside the red zones, not entry into the protected interior of a red loop.

## Depends on

- [Favereau and Salo's rectangular-tape automaton](rectangular-tape-automaton.md)

## Proof depends on

- [Finite rectangular-tape configurations stabilize to loops and tentacles](rectangular-tape-zones-stabilize.md)

## Expansion

State the elementary backward trajectory checks for straight motion, splitting around a rectangular loop, and rejoining. Keep the timing requirement that the particles reach the stabilized region after the red-zone erasure stage.

## Sources

- T. Favereau and V. Salo, "Descriptive Complexity of Sensitivity of Cellular Automata", in *Cellular Automata and Discrete Complex Systems*, Springer, 2025, pp. 123–138, [doi:10.1007/978-3-032-01570-9_9](https://doi.org/10.1007/978-3-032-01570-9_9); read in [arXiv:2504.05012v2](https://arxiv.org/abs/2504.05012v2), §4.2, Lemma 8 with its proof, and the accessible-zone argument in Lemma 9.
