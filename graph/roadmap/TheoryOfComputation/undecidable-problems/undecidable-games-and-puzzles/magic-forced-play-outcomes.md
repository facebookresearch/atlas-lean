# Forced-play outcomes in Magic: The Gathering

A position is a state reachable in a two-player game of Magic: The Gathering under the August 2018 Comprehensive Rules. The outcome problem takes the state **after** setup as input, not the players' deck lists or opening hands. Play is *forced from this position* if neither player has a nontrivial decision for the rest of the game. In the deterministic instances considered here, neither chance nor hidden information affects the outcome. The question is whether the first player wins, the second player wins, or the game is a draw. Rule 104.4b assigns a draw to a loop of mandatory actions with no way to stop it.

There is one encoding convention in addition to the game rules: whenever a player specifies an integer, the player must write it in standard binary notation. Churchill, Biderman and Herrick explain why with a position in which the player who names the larger number wins. Allowing arbitrary expressions for well-defined numbers could make even that comparison noncomputable; an integer written in binary does not require interpreting such an expression.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Churchill, S. Biderman and A. Herrick, [“Magic: The Gathering Is Turing Complete”](https://doi.org/10.4230/LIPIcs.FUN.2021.9), *FUN 2021*, LIPIcs 157 (2020), article 9: abstract and §1 (forced play), §2 (choosing numbers), §4.6 (the draw rule), §5.2 (reaching the position) and ref. [16] (August 2018 Comprehensive Rules).
