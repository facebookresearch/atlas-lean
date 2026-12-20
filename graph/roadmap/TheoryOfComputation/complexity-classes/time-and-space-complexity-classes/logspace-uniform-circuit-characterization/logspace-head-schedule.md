# A logarithmic-space head schedule for quadratic oblivious simulation

Let $M$ be a deterministic multitape Turing machine in the textbook model
with a read-only input tape, a fixed finite number of read/write tapes
including the output tape, and a finite state set and tape alphabet. Suppose
$M$ produces a single decision bit within a polynomial number of steps on
all inputs. Choose a clock budget $B(n)=a(n+2)^d$ that bounds that time and
$n+2$, for fixed positive integers $a,d$.

There is a decision-equivalent oblivious simulator $\widetilde M$ with a
common running time $S(n)=O(B(n)^2)$ on the inputs of length $n$. From $1^n$
one can compute $S(n)$ in binary, and from $1^n$, a tape number and a binary
step index $0\le i\le S(n)$ one can compute the position of that tape's head
at step $i$, using $O(\log B(n))$ work space. This includes the input and
output heads. Acceptance can be recorded in the final control state.

## Proof sketch

Copy the input in a length-determined pass and simulate the original tapes,
including the input and output, on tracks with head markers. Reserve a sweep
interval of length $O(B(n))$. To perform one simulated step, gather the
marked symbols, apply the fixed transition table, then update symbols and
move the *markers*, all in a fixed number of full sweeps. After a simulated
halt, leave the answer unchanged and finish the remaining sweeps before
writing the single output bit. Neither the marker moves nor the decision
bit dictate a physical head move.

The copy, preparation of the sweep boundary, sweeps, and final output
therefore have a length-driven control path. For the boundary and clock,
use binary counters and a separately marked sweep tape: count the unary
length, compute the fixed polynomial, and place the right boundary by a
counted scan. The scheduler keeps the counter contents, the phase, the
control for those counters, and the physical head positions; these take
$O(\log B(n))$ bits in total. It can tell when a head meets a boundary without
retaining the tape payload. Thus it can replay the head moves and count
steps, including during initialization and output. This is a property of
this simulation, not an inference from obliviousness alone.

## Depends on

- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)

## Proof depends on

- [Oblivious simulation of a Turing machine in quadratic time](../../../computability/turing-machines/multi-tape-and-multi-stack/oblivious-simulation-in-quadratic-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, Remark 1.7 and
  [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009), pp. 109–110
  (proof of Theorem 6.6), p. 112 (Theorem 6.15 and Exercise 6.4 reference);
  [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Claim 1.9, Remark 1.10, Chapter 1 Exercise 8, and the proof sketch and
  footnote 3 of Theorem 6.7 (the stronger scheduling property).
