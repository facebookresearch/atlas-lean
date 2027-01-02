# Forced games of Magic: The Gathering simulate a universal Turing machine

Let $U$ be [Rogozhin's universal Turing machine](../../turing-machines/universal-machines/small-universal-turing-and-register-machines/rogozhin-small-universal-turing-machines.md)
with $2$ states and $18$ symbols. There is an algorithm that, given a configuration of $U$ with finitely many cells that are not
blank, computes a [forced game state](forced-game-states-of-magic-the-gathering.md) of Magic: The Gathering, built with
tournament-legal cards, such that:

- if $U$ halts from this configuration, then the game ends with a win for a designated player;
- otherwise the game continues forever with forced actions and is a draw.

## Expansion

- Check the statement and the direction of each claim against Sections 3 and 4 of the source.
- List the cards of the construction with the rules text used, and state for each its role: the triggered abilities that act
  as the transition table, the effect that removes the token of toughness $2$, the counters that move the head, and the
  phasing that switches between the two states.
- Add a page for one simulated step of $U$, in terms of
  [A Turing machine tape as a set of colored tokens with numbers](turing-tapes-as-sets-of-colored-tokens.md), and one for the detection of the halting state.

## Depends on

- [Forced game states of Magic: The Gathering](forced-game-states-of-magic-the-gathering.md)
- [Rogozhin's small universal Turing machines](../../turing-machines/universal-machines/small-universal-turing-and-register-machines/rogozhin-small-universal-turing-machines.md)

## Proof depends on

- [A Turing machine tape as a set of colored tokens with numbers](turing-tapes-as-sets-of-colored-tokens.md)

## Sources

- Alex Churchill, Stella Biderman and Austin Herrick, "Magic: The Gathering is Turing complete", in *10th International
  Conference on Fun with Algorithms (FUN 2021)*, Leibniz International Proceedings in Informatics 157, paper 9, pp.
  9:1–9:19, 2020, doi:[10.4230/LIPIcs.FUN.2021.9](https://doi.org/10.4230/LIPIcs.FUN.2021.9), Sections 3 and 4 (not read;
  unverified).
