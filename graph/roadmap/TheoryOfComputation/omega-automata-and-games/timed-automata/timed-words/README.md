# Timed words and timed languages

A *timed word* over a finite alphabet $\Sigma$ is a pair $(\sigma, \tau)$ of an infinite word $\sigma = \sigma_0 \sigma_1 \cdots \in \Sigma^\omega$ and a time sequence $\tau$ of the chosen convention; letter $\sigma_n$ occurs at stamp $\tau_n$. The time stamps are positive and unbounded above, and are strictly increasing by default or nondecreasing in the weak convention.

## Idea

Timed words record both the letters and when they occur. The weak convention allows events to share a time stamp. Untime forgets the stamps; [Membership in Untime](../mem-untime-iff.md) describes which words remain.

## Statements

- [Timed word](timed-word.md)
- [Time sequence](time-sequence.md)
- [Timed language](timed-language.md)
- [Untime](untime.md)

## Remarks

Alur and Dill and the automata pages using their notation number events from 1. Their event $i\ge1$ is event $i-1$ here, for both the letter and its stamp. In their run notation $\tau_0=0$ is the clock origin before any event, not this page’s first stamp.

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994: Definition 3.1 (time sequences, timed words and timed languages), the remark after it on weakly monotone time sequences, and Definition 3.3 (Untime).
