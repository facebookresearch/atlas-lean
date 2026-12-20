# Conjunction powers defeat a fixed number of forehead cylinder intersections

Let $g$ be a Boolean predicate on tuples of $k$ players' inputs from a finite alphabet.
Suppose some rejected tuple has the following property: for each player there is an accepted
tuple agreeing with it on every other player's input. For every finite cover index set
there is a finite set of copy positions such that the conjunction of $g$ across the copies
cannot be covered exactly by that many cylinder intersections. Each such intersection
requires one local predicate per player to hold, and that predicate sees all positions of
the other players but none of that player's inputs. Covers need not be disjoint.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
