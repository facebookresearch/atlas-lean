# Sampling in two stages with probability mass functions

Given a probability mass function $p$ on a type $A$ and a probability mass function $f(a)$ on $B$ for each $a∈A$, their bind assigns $b∈B$ the sum over $a$ of $p(a)f(a)(b)$. The masses are extended nonnegative reals and the sum is the unordered sum over all of $A$. The result is a probability mass function on $B$: its masses sum to one.

## Idea

Sampling first from $p$ and then from the chosen conditional law hides the intermediate value. The sum collects all intermediate choices producing the same output.

## Statements

- [Binding a probability mass function to a family of discrete laws](binding-a-probability-mass-function-to-a-family.md) (`PMF.bind`)
