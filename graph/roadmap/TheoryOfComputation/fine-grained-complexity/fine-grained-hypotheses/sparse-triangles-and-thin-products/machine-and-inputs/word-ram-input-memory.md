# Initial memory for a list of input words

At width $W\in\mathbb N$, let $(z_0,\ldots,z_{L-1})$ be the integer list supplied to a restricted word-RAM program. Its starting memory has the word for $z_i$ modulo $2^W$ at each integer address $0\le i<L$, and zero everywhere else, including negative addresses. The empty list therefore starts with all cells zero. The list is loaded before the first instruction; loading it takes no program steps.

## Depends on

None.

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`loadWords`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L44-L46).
- anthropics/formal-math, [`The machine`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/docs/MACHINE.md#L32-L45).
