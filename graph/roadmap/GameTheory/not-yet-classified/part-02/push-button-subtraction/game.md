# Game with a live or spent button

The position $(n,b)$ stores the heap size and whether
the button remains available. Removing one through the active cap ($k_1$ if live, $k_2$ if
spent) preserves the flag. A live button also allows a move to $(n,\mathrm{false})$ without
removing anything. Normal play ends only when there is no legal move.

## Sources

- E. Duchêne, M. Heinrich, U. Larsson and A. Parreau, [*The switch operators and push-the-button games: a sequential compound over rulesets*](https://arxiv.org/pdf/1707.07966v2), arXiv:1707.07966v2 (21 December 2017), Definition 2.0.1, p. 5, and Theorem 4.2.4, p. 15.
