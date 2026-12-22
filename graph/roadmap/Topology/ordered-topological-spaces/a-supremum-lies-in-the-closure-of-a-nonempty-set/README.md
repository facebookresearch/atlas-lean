# A supremum lies in the closure of a nonempty set

In a linear order with its order topology, if $a$ is the least upper bound of a nonempty subset $S$, then $a$ is in the closure of $S$.

## Idea

The least upper bound need not itself be a member. Nevertheless no neighbourhood of it can miss every member. Reversing the order gives the corresponding statement for greatest lower bounds.

## Statements

- [A least upper bound belongs to the closure (`IsLUB.mem_closure`)](a-least-upper-bound-belongs-to-the-closure.md)

## In Mathlib

- [A greatest lower bound of a nonempty subset lies in its closure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/IsLUB.lean#L56 "IsGLB.mem_closure")
