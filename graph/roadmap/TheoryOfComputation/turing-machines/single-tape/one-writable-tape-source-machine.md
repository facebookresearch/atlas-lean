# The one-writable-tape source machine and its outcome

Fix an input alphabet $X$.

**The source.** A *source* $M$ over $X$ consists of: a finite set $Q$ of states, a start state $q_0\in Q$ and a halting predicate $\mathrm{halted}:Q\to\{\mathrm{false},\mathrm{true}\}$; a finite tape alphabet $A$; a number $r\in\mathbb N$ of read-only heads; a *program* that maps a state, the symbol scanned on the writable tape and the $r$ symbols the read-only heads scan to a next state, a write-move over $A$ on the writable tape and a direction for each read-only head; and a *symbol oracle* $\mathrm{sensor}$, which takes a word $x$ over $X$, a *tag* and an integer $i$ and returns a symbol of $A$. A tag is either absent, written $\ast$, or one of the $r$ read-only heads: $\mathrm{sensor}(x,\ast,i)$ is the initial content of cell $i$ of the writable tape, and $\mathrm{sensor}(x,j,i)$ is the symbol that the read-only head $j$ reads at position $i$. The oracle takes no simulation cap.

**Configurations.** A configuration of $M$ is a state, a two-way tape over $A$ — the writable tape, whose cells are indexed by $\mathbb Z$ — and a position in $\mathbb Z$ for each of the $r$ read-only heads. The read-only positions range over all of $\mathbb Z$ and are not confined to any interval.

**Frozen halting.** The *move* of $M$ at a state $q$, a scanned writable symbol $a$ and scanned read-only symbols is the program's action when $\mathrm{halted}(q)$ is false. When $\mathrm{halted}(q)$ is true it is instead the action that keeps the state $q$, writes $a$ back into the scanned cell and moves no head: a halting state freezes the configuration.

**Running.** On the input $x$ the initial configuration has state $q_0$, the writable tape with head at $0$ and contents $i\mapsto\mathrm{sensor}(x,\ast,i)$, and every read-only head at $0$. One step takes the move for the current state, for the symbol scanned on the writable tape and for the symbols $\mathrm{sensor}(x,j,p_j)$ at the current read-only positions $p_j$; it passes to that move's next state, performs that move's write-move on the writable tape and adds the displacement of that move's direction for head $j$ to $p_j$. Write $M$ *at time* $n$ on $x$ for the configuration reached from the initial configuration in $n$ steps, so that time $0$ is the initial configuration.

**The outcome.** The *outcome* of $M$ on $x$ after $n$ steps is the pair consisting of the state of $M$ at time $n$ and the value of $\mathrm{halted}$ at that state.

## Depends on

- [Two-way tapes and head moves](two-way-tapes-and-head-moves.md)

## Proof depends on

None.

## Sources

- OpenAI, [the source machine, its configurations, frozen halting, its runs and its outcome](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L150-L202), in `lean/ComparatorChallenges/OneTapeSpace.lean` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
