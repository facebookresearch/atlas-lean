# The wrapped machine of a code outputs the value where the code is defined

Let $c$ be a code for a partial recursive function on lists of natural numbers and let $n,m\in\mathbb N$ be such that the evaluation of $c$ at the one-element list $[n]$ is defined and gives $[m]$. Nothing is assumed about the evaluation of $c$ at other lists. Then the [wrapped machine](fwd-tm.md) of $c$, started with the binary digits of $n$ on its input stack (least significant first, with $1$ read as true and $0$ as false, and no digits for $0$) and with all other stacks empty, halts in its initial internal state with the binary digits of $m$ on its output stack and all other stacks empty.

For a code that is defined at every $[n]$ this is the page [The wrapped machine computes the function a code evaluates](tm2-computable-of-code.md). Where the evaluation is not defined, the wrapped machine does not halt, by the page [The wrapped machine of a code halts exactly where the code is defined](tm2-halts-on-fwd-tm-iff.md).

## Depends on

- [The wrapped machine of a code](fwd-tm.md)

## Proof depends on

- [The program of the wrapped machine](fwd-prog.md)
- [Pre-phase of the wrapped machine](pre-phase.md)
- [Post-phase of the wrapped machine](post-phase.md)
- The four-stack machine that evaluates codes halts exactly where the code is defined, with the value on its main stack (`Turing.PartrecToTM2.tr_eval` in Mathlib)

## Expansion

State the result in the library next to the two pages named above. The proof of the page on halting reaches the same final configuration.

## Sources

The statement in this form and its proof are derived here.
