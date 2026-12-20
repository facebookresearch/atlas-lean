# Normal functions between linear orders

For linear orders $A,B$, a function $f:A\to B$ is normal if it is strictly increasing and satisfies this limit condition: whenever $a$ is not minimal and has no immediate predecessor, every upper bound of the values $f(x)$ for $x<a$ is at least $f(a)$.

## Idea

Strict increase already makes $f(a)$ an upper bound for the earlier images. The limit condition prevents a jump above their least upper bound.

## Statements

- [Normal functions between linear orders (`Order.IsNormal`)](normal-functions-between-linear-orders.md).
