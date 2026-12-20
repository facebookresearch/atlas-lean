# Continuity of monotone functions

Let $X$ and $Y$ be linear orders with their order topologies and suppose that $Y$ is densely ordered. A nondecreasing function $f:X\to Y$ whose range is dense in $Y$ is continuous.

## Idea

A jump would skip a whole interval of target values. Density of the target order makes room for a nonempty open interval in such a gap, contradicting density of the range.

## Statements

- [Dense range rules out jumps of a monotone function (`Monotone.continuous_of_denseRange`)](dense-range-rules-out-jumps-of-a-monotone-functi.md)

## In Mathlib

- [Normal functions between well-orders are continuous in the order topologies](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/IsNormal.lean#L33 "Order.IsNormal.continuous")
- [A nondecreasing map between linear orders with their order topologies has only countably many discontinuities if the target is second countable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Monotone.lean#L165 "Monotone.countable_not_continuousAt")
