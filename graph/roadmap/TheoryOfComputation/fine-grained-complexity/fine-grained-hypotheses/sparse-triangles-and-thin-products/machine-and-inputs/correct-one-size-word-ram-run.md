# Correctness of one run on a size-indexed problem

A one-size problem specifies, for each natural size $n$ and each instance $x$ of that size, an integer input list $z$, an acceptance condition $Y(x)$, and a condition $A(x,o)$ on an output sequence $o:\mathbb N\to\mathbb Z$. By default the acceptance condition is true, and the output condition imposes no restriction unless specified.

A program solves $x$ at width $W$ within $t$ steps if its run from instruction zero on the list $(n,z_0,\ldots,z_{L-1})$, where $L$ is the length of $z$, returns a verdict $v$ and memory $m$ within that budget. The verdict must be accept exactly when $Y(x)$ holds. Independently of that verdict, $A(x,o)$ must hold for the sequence whose $i$th entry is the signed value in cell $1+L+i$ of $m$. A function problem with the default acceptance condition must accept and supply its specified answer immediately after the input.

## Depends on

- [Bounded execution of a restricted word-RAM program](bounded-word-ram-execution.md)
- [Initial memory for a list of input words](word-ram-input-memory.md)

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`Problem, Problem.SolvedBy`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L53-L63).
