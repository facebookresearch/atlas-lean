# Checked multiplication and division with four stopwatches

Let $n\ge2$ be an integer. Use four stopwatches $a,b,u,z$ with $a,b\in[0,1]$, $u=z=0$. Write $A$ for the entry value of $a$. Choose either $v=A/n$ or $v=nA$.

There is a finite call-free game fragment in which Achilles proposes two successive values in $[0,1]$ by delays. The tortoise can challenge each proposal immediately or let it pass. For $v\le1$, proposing $v$ twice either reaches the normal exit with $(a,b,u,z)=(v,b,0,0)$ in time $2v$, or lets Achilles force a target within $n+2$ time units from entry on a challenge. The tortoise can prevent both target and exit by challenging the first incorrect proposal. In particular, for $v>1$ no legal first proposal can pass a correct challenge.

Run $u$ alone to the first proposed value. The first challenge checks $a=nu$ for division or $u=na$ for multiplication, discarding $b$ as scratch. On continuation reset $a$, run it alone to the second proposed value and offer a challenge checking $a=u$. On the second continuation reset $u$ and exit, preserving $b$ throughout the normal path.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md), with rates zero and one, integer rectangular guards and full observation.
- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md) for history-dependent choices.

## Proof depends on

- [Checking an integer ratio of two stopwatches](checking-an-integer-ratio-of-two-stopwatches.md) with equality, including the case of multiplier one for the second challenge.
- The stopwatch $z$ enforces urgency at each choice by the tortoise. A challenge goes to a separate test with no normal exit.

## Expansion

Check the allowed reset and rate conventions in the source. Keep the second data value only on normal paths. Account for both proposal delays before bounding challenge time.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, *Improved undecidability results for reachability games on recursive timed automata*, DOI 10.4204/EPTCS.161.21, for the game problem. The construction here is derived separately.
