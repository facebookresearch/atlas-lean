# Winning as Left under normal play

For a row $S$ of any natural length $n$, the Boolean flag is true when Left moves next and
false when Right moves next. Against the zero game (the empty set of ones), Left can win as
starter if $S\not\le0$, and as responder if $0\le S$. These predicates satisfy the legal-move
recursions: Left needs one winning choice, whereas all of Right's choices must be covered.

## Sources

- A. Bonato, M. A. Huggan and R. J. Nowakowski, [*The game of Flipping Coins*](https://arxiv.org/pdf/2102.13225v1), arXiv:2102.13225v1 (25 February 2021), §§1–3, normal outcomes and comparison to zero.
