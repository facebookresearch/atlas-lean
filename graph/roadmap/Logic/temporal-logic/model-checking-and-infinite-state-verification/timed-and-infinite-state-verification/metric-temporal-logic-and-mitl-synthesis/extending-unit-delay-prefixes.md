# Extending a unit-delay timing without changing earlier times

Let $M$ be a finite message set. Start with an empty first-in, first-out
channel. A write $m!$ appends an occurrence of $m\in M$ at the tail.
A read $m?$ removes the head occurrence and is allowed only if its label
is $m$. Call a finite word of actions executable if each action is allowed
when it is reached. In particular, repeated copies of one message are
matched to reads in their order of arrival.

For a prefix of length $k>0$, call real times
$0\le t_1<\cdots<t_k$ admissible when both conditions hold:

- If the read at $j$ removes the occurrence written at $i$, then $t_j=t_i+1$.
- If the occurrence written at $i$ is still in the channel after action $k$,
  then $t_i+1>t_k$.

The empty timing is admissible for the empty prefix.

For every executable word of length $n\ge 0$, every $0\le k\le n$ and
every admissible timing of its first $k$ actions, there is an admissible
timing of the whole word with those first $k$ times unchanged. If the
prescribed times are rational, all the times can be taken rational.
The channel need not be empty at the end.

## Depends on

- [Deterministic channel machines](deterministic-channel-machines.md), for the channel operations.

## Proof depends on

None beyond elementary order and arithmetic.

## Expansion

Separate the step for appending a message from the step for removing the
head. Check the strict deadline condition at the end of every prefix,
including one ending in a write.

## Sources

- H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties*,
  TIME 2019, LIPIcs 147, article 20, doi:10.4230/LIPIcs.TIME.2019.20,
  proof of Theorem 13, pp. 20:11–12, for the unit-delay convention.
  The prefix extension and rational timing assertions are derived here.
