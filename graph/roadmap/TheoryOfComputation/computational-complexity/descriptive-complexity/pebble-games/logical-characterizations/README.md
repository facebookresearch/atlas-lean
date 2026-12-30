# Finite-variable logic, pebble games and refinement

Let $k\ge 1$ be an integer. On two finite structures of the same relational signature with
nonempty domains, player II wins the bijective game with $k$ pebble pairs from the empty
board exactly when the structures agree on every counting sentence with at most $k$ variable
names. From two tuples of the same length $s\le k$ with matching labels, the corresponding
condition is agreement on counting formulas with free variables among the $s$ assigned names.

## Idea

The same label can move many times. The number of labels limits how many pairs the players
can keep on the board at once, not how long they can play. The distinction between the two
games is when player II must commit to a reply: before seeing the chosen element in the
bijective game, after seeing it in the plain game.

## Statements

- [Counting logic and bijective play](bijective-play.md)
- [Matching one-variable extensions of counting types](matching-one-variable-extensions.md)
- [Counting formulas at winning positions](counting-formulas-at-winning-positions.md)
- [First-order logic and plain play](plain-play.md)
- [Two-variable counting logic and vertex refinement](vertex-refinement.md)
- [Counting logic and coordinatewise tuple refinement](tuple-refinement.md)

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §2, pp. 4–6, game rules and Theorems 2.1–2.4.
