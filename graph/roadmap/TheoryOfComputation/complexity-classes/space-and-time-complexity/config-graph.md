# Configuration graph at a given space bound

Let $M$ be a nondeterministic Turing machine with a read-only input, $k\in\mathbb N$ two-way
work tapes and a write-only output. Let $x$ be an input word of length $n$ and
$S:\mathbb N\to\mathbb N$ any function. Neither the set of states nor the alphabet need be
finite. The definition does not require $M$ to halt or to respect the budget $S$.

The *configuration graph* $G_{M,x}$ for $S$ is the directed graph on
[all configurations within the budget](vertex.md), reachable or not. A vertex records the
state, the input and work head positions and the work-tape contents. On each work tape an
interval must cover cell $0$, the head and every non-blank cell, with at most $S(n)$ cells
in total across these intervals.

There is an edge $C\to C'$ exactly when some full configurations on $x$ project to $C$ and
$C'$ after forgetting the output, and the second is obtained from the first by one action.
The first must be in a running state, and the transition relation must allow the action
for that state and the symbols under the input and work heads. The action specifies the
next state (possibly halt), optional writes under the work heads, head moves and an optional
output symbol. Each head moves at most one cell; an attempt to move beyond either blank end
of the input leaves the input head there.
