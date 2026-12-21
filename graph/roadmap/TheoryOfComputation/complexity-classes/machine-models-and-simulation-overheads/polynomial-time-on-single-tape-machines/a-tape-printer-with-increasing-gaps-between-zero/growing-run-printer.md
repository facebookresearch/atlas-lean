# Printer for growing unary blocks

Control `0` emits a bit, `3` seeks the end to
add a bonus tally, `4` installs the divider, `5` returns to the latest bit, and `6` seeks
the end to deposit a copied tally. Symbols `3` and `4` are the tally and divider.

## Sources

- Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 3(b), p. 17, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for the stream, not a transition table. The printer on a two-sided tape with literal output cells is defined here.
