# Internal squares in binary words

Every binary word of length at least four contains a nonempty square factor. Every binary word of length at least six contains a nonempty *internal* square factor: it has the form $P Q^2 R$ with $P,Q,R$ all nonempty.

Over $\{0,1\}$, Saarela gives the following precise exception set for the non-erasing pattern languages of $x^2y^2$ and $xy^2z$, where $x,y,z$ are distinct variables:

$$
L_{NE}(x^2 y^2)\setminus L_{NE}(xy^2z)=\{0011,1100\}.
$$

## Depends on

- [Square word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-word-square.md)
- [Non-erasing pattern language](non-erasing-language.md)

## Proof depends on

This result has no separate proof prerequisites.

## Sources

- Aleksi Saarela, [“Hardness Results for Constant-Free Pattern Languages and Word Equations”](https://doi.org/10.4230/LIPIcs.ICALP.2020.140), ICALP 2020, §2, Example 5, p. 140:5 (the length bounds, internal square, and two exceptions).
