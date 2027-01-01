# Testing a counter by bounded-time multiplication

For nonnegative integers $k,c,d$ let four stopwatches have values

$$
x=2^{-(k+c)}3^{-(k+d)},\qquad y=2^{-k},\qquad u=z=0.
$$

For either counter $c$ or $d$ and either assertion that it is zero or that it is positive, there is an effective finite call-free test game. If the assertion is true Achilles can force a target within $20$ time units; if it is false the tortoise can prevent the target forever. The test need not restore the input values.

While $y<1$, multiply $x$ by six and $y$ by two using checked scaling. At $y=1$ take $n=3$ to test $c$ and $n=2$ to test $d$. Achilles may either multiply $x$ by $n$ using checked scaling and repeat, or finish. For a zero assertion the finish guard is $x=1$. For a positive assertion require $x<1$ and then run the terminal test $1<nx$ with the stopwatch holding $y=1$ as the first operand. Only a successful finish or a successful response to a challenge reaches a target.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md), with rates zero and one, integer rectangular guards and full observation.
- [Two-counter machines](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) with increment, guarded decrement and tests for zero.

## Proof depends on

- [Checked multiplication and division with four stopwatches](checked-scaling-with-four-stopwatches.md)
- [Checking an integer ratio of two stopwatches](checking-an-integer-ratio-of-two-stopwatches.md) with strict inequality.
- [Closed form of a finite geometric sum](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md)
- Unique prime factorization distinguishes the powers of two from the powers of three.

## Expansion

Check the counter encoding against the source. A multiplier larger than one may be attempted even when its result would exceed one; in this case every legal proposal can be challenged. Bound the time of the last challenged operation separately.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, *Improved undecidability results for reachability games on recursive timed automata*, DOI 10.4204/EPTCS.161.21, for the game problem. The construction here is derived separately.
