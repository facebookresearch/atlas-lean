# Forced game states of Magic: The Gathering

The model is a two-player game of Magic: The Gathering, played under the Comprehensive Rules of the game in their version of
August 2018 with tournament-legal decks of standard size. A **game state** records everything the rules need to continue
the game: the cards in each zone, the permanents with their current characteristics and counters, the life totals, the
active player, the current step, and the spells and abilities on the stack. A game state is written as a finite word, and
any number that a player chooses must be given in binary notation.

A game state is **forced** if from it on no player ever has a choice between two different continuations: at each later
moment the rules leave exactly one way to continue, neither hidden information nor a random event matters, and the play
is determined. The **outcome** of a forced game state is a win for one of the two players, or a draw. By the rules a loop that
consists of forced actions only and never ends is a draw.

## Expansion

- Check the version of the rules, the binary-notation convention and the notion of a forced game against Section 2 of the
  source.
- State which parts of the rules determine the transition from one game state to the next, and that this transition is
  computable for forced game states.

## Depends on

None.

## Sources

- Alex Churchill, Stella Biderman and Austin Herrick, "Magic: The Gathering is Turing complete", in *10th International
  Conference on Fun with Algorithms (FUN 2021)*, Leibniz International Proceedings in Informatics 157, paper 9, pp.
  9:1–9:19, 2020, doi:[10.4230/LIPIcs.FUN.2021.9](https://doi.org/10.4230/LIPIcs.FUN.2021.9), Section 2 (not read;
  unverified).
