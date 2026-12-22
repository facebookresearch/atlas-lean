# Normal functions between linear orders

For linear orders $A,B$, a function $f:A\to B$ is normal if it is strictly increasing and satisfies this limit condition: whenever $a$ is not minimal and has no immediate predecessor, every upper bound of the values $f(x)$ for $x<a$ is at least $f(a)$.

## Sources

- Mathlib, [`Order.IsNormal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/IsNormal.lean#L41 "Order.IsNormal").
