# Two-pass word triplicator

States `0` and `3` pick source bits for the first and second
passes. The pairs `4,5` and `7,8` carry a bit rightward; `6` and `9` return to the cursor.
State `10` seeks the left edge. Symbols `3,4` mark the cursor and `5,6` tag the middle copy.

## Sources

- Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 2(a), p. 16, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for a semi-infinite one-tape machine computing $w \mapsto www$. The two-pass transition table on an integer-indexed tape is defined here.
