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

## Depends on

None.

## Proof depends on

- The cells outside $I$ hold the blank, and $I\cup\{h-1\}$ and $I\cup\{h+1\}$ are intervals containing every cell that is not blank after the step, as $h\in I$ (plain text).
- Arithmetic of the toughness after a move to the left: for $c>h$, $(c-h+2)+1=(c-(h-1))+2$; for $c<h$, $(h-c+2)-1=((h-1)-c)+2$, which is $2$ exactly when $c=h-1$; and the white token added with toughness $2$ ends with $3=|h-(h-1)|+2$; symmetrically for a move to the right (plain text).
- One token per represented cell: on each side of the head the toughness $|c-h|+2$ is injective in $c$, the colours distinguish the two sides, and the head token is the only one of toughness $2$; the shifts by $+1$ on one colour and $-1$ on the other keep the toughnesses within each colour distinct, so the operations give a set with exactly one token for each cell of the new interval (plain text).

## Expansion

- Formalize the statement, derived here. The control, how the state and the symbol on the removed token determine the added token and the direction, is on [Running a Turing machine on colored tokens](running-a-turing-machine-on-colored-tokens.md).

## Sources

- The result is derived here. The representation of a tape by creature tokens is that of Alex Churchill, Stella Biderman and
  Austin Herrick, "Magic: The Gathering is Turing complete", in *10th International Conference on Fun with Algorithms (FUN
  2021)*, Leibniz International Proceedings in Informatics 157, paper 9, pp. 9:1–9:19, 2020,
  doi:[10.4230/LIPIcs.FUN.2021.9](https://doi.org/10.4230/LIPIcs.FUN.2021.9), Section 3 (not read; unverified).
