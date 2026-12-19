# Step errors in line-number traces of guarded two-counter machines

A two-counter machine has lines $0,\ldots,k-1$, with a stop instruction on the last line. A configuration is a line number and two natural-number counters, initially $(0,0,0)$. An increment or decrement changes the indicated counter by one and advances to the next line; a decrement at zero leaves the counter at zero. A test branches to one of two lines according as the tested counter is zero or nonzero, without changing either counter. Stop has no successor. In a *decrement-guarded* machine, the only transition into a decrement on line $j$ is the nonzero branch of the preceding test of that same counter; its zero branch skips to $j+1$.

Let $w$ be a finite or infinite word of line numbers. A position $n$ with a following letter has a *step error* in the following cases:

- The instruction at $w_n$ is stop.
- It is an increment or decrement and $w_{n+1}\ne w_n+1$.
- It tests counter $i$. Count the increments and decrements of $i$ in $w_0\cdots w_n$. If the counts are equal, an error means that $w_{n+1}$ is not the zero target; if they are unequal, it means that $w_{n+1}$ is not the nonzero target.

This test uses all the letters through position $n$, whether or not the earlier steps were correct. There is no test at the last letter of a finite word.

## Depends on

This node has no prerequisites.

## Proof depends on

None.

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, [“Parikh Automata over Infinite Words”](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), FSTTCS 2022, Appendix A, pp. 40:16–40:17 (machine instructions, guarded decrements, and errors before Lemma 20).
