# Is Depth Annotated Step

A line `(C, d)` of a depth-annotated resolution derivation from `F`, given the earlier lines:
either `C` is a clause of `F` and `d = 0`; or `C` is the resolvent on a variable `x` of the clauses
of two earlier lines, the first containing `x` and the second its negation, and `d` is one more than
the larger of their depths; or `C` contains every literal of the clause of an earlier line
(weakening) and `d` is one more than that line's depth.
