# A geometric time budget for checked counter instructions

Consider a deterministic two-counter machine starting at zero, with decrements used only on positive counters. At the beginning of step $k$, encode its counters $c,d$ by

$$
x=2^{-(k+c)}3^{-(k+d)},\qquad y=2^{-k},\qquad u=z=0.
$$

There is an effective simulation by a finite four-stopwatch reachability game without calls. For an ordinary instruction, divide $y$ by two and divide $x$ by the following factor, both by checked scaling:

| Instruction | Divisor of $x$ |
| --- | ---: |
| Increment $c$ | 12 |
| Decrement positive $c$ | 3 |
| Increment $d$ | 18 |
| Decrement positive $d$ | 2 |
| Test without updating either counter | 6 |

Before a test update Achilles declares the outcome and the tortoise may immediately challenge it by a terminal counter test on the entry values. Continuation follows the declared branch. A conditional decrement may be split into a test and a separate decrement. A halt location is a target, as are successful responses to challenges.

With correct choices and no challenge each instruction takes less than $2y$ time measured with the entry value of $y$. From $(1,1,0,0)$ at the first instruction, Achilles can force a target within $30$ time units if and only if the machine halts.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md), with rates zero and one, integer rectangular guards and full observation.
- [Two-counter machines](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) with increment, guarded decrement and tests for zero.
- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md) for history-dependent choices.

## Proof depends on

- [Checked multiplication and division with four stopwatches](checked-scaling-with-four-stopwatches.md)
- [Testing a counter by bounded-time multiplication](testing-a-counter-by-bounded-time-multiplication.md)
- [Closed form of a finite geometric sum](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md)
- Reachability requires visiting a target at some finite step. An infinite play that never visits one does not win for Achilles, even with bounded elapsed time.

## Expansion

Check the reachability convention in the source. Make control transfers urgent, duplicate the finite tests where needed and distinguish a normal continuation from the terminal response to a challenge.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, *Improved undecidability results for reachability games on recursive timed automata*, DOI 10.4204/EPTCS.161.21, for the game problem. The construction here is derived separately.
