# Normal-play winner in cyclic order

For a circuit represented by a list of positive
weights, `Wins` means that the player on turn can force the last move. At the head of weight
$a$ that player chooses any residual $r\lt a$; only a positive residual is retained for a later
lap. The empty list has no winning move.

## Sources

- Éric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/pdf/1208.0722v1), arXiv:1208.0722v1, 3 August 2012, Definition 2 and §2, remove-then-move play.
