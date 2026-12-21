# A shared hidden set for a collection of branching-program blocks

Let the candidate program blocks and input variables form finite sets. For each variable
specify the blocks in which no state reads it. Fix natural numbers $k,r$, where $k$ does
not exceed the number $b$ of blocks. If the sum over variables of $\binom{a}{k}$, with $a$
the number of blocks avoiding that variable, is at least $r\binom{b}{k}$, one can select
$k$ distinct blocks and $r$ distinct variables such that none of these blocks reads any
selected variable. Thus these blocks can all be simulated by a player missing precisely
those variables. No minimum size for either finite input type is assumed.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified). The statement and proof here are this formalization’s own.
