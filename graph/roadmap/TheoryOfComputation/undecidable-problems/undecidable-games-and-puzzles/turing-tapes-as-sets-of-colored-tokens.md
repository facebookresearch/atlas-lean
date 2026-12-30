# A Turing machine tape as a set of colored tokens with numbers

Let $\Gamma$ be a finite tape alphabet with a blank symbol. A *token* is a triple of a symbol of $\Gamma$, a color, green or
white, and a natural number, its *toughness*. Let $T \colon \mathbb{Z} \to \Gamma$ be a tape, $h \in \mathbb{Z}$ the position of the head
and $I \subset \mathbb{Z}$ a finite interval that contains $h$ and every cell with a symbol other than the blank. The
tokens of $(T, h, I)$ are, for each $c \in I$, the symbol $T(c)$ with toughness $|c - h| + 2$, green if $c < h$ and
white if $c > h$; the token of the head cell $h$, the only one of toughness $2$, can have either color.

Suppose that a machine in this configuration writes $s'$ and moves its head to the left. The tokens of the new
configuration, for the interval $I \cup \{h - 1\}$, are obtained from the old ones by these operations:

1. remove the token of toughness $2$, whose symbol is the symbol that the machine reads;
2. add a white token with the symbol $s'$ and toughness $2$;
3. add $1$ to the toughness of each white token and subtract $1$ from the toughness of each green token;
4. if there is now no token of toughness $2$, add one with the blank symbol, of either color.

For a move to the right the same holds for $I \cup \{h + 1\}$ with the two colors exchanged.

Thus the position of the head is not stored: a step of the machine consists of operations that treat all tokens of one color
alike and single out only the token with the smallest toughness.

## Expansion

A good expansion adds a page for the control: how the state of the machine and the symbol on the removed token determine
the token that is added and the direction.

## Depends on

None.

## Sources

- The result is derived here. The representation of a tape by creature tokens is that of Alex Churchill, Stella Biderman and
  Austin Herrick, "Magic: The Gathering is Turing complete", in *10th International Conference on Fun with Algorithms (FUN
  2021)*, Leibniz International Proceedings in Informatics 157, paper 9, pp. 9:1–9:19, 2020,
  doi:[10.4230/LIPIcs.FUN.2021.9](https://doi.org/10.4230/LIPIcs.FUN.2021.9), Section 3 (not read; unverified).
