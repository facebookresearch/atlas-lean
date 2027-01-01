# Unit-delay timings of the runs of a channel

Let $M$ be a finite set of messages and let $a_1,\dots,a_n$, $n\ge1$, be a sequence of actions, each a write $m!$ or a read $m?$ with $m\in M$. Call it *executable* if its actions can be carried out in this order on a first-in, first-out channel that is empty at the start, as in the [semantics of channel machines](deterministic-channel-machines.md): each $m!$ appends $m$ to the tail, and each $m?$ removes the message $m$ from the head.

The sequence is executable if and only if $a_1$ is a write and there are real numbers $0\le\tau_1<\dots<\tau_n$ such that for all $1\le i<j\le n$

1. if $i=1$ and $a_j$ is a read, then $\tau_j-\tau_i\ge1$;
2. if $a_j$ is a read, then $\tau_j-\tau_i\le1$ or $\tau_j-\tau_{i+1}\ge1$;
3. if $a_j=m?$ and $a_i\ne m!$, then $\tau_j-\tau_i\ne1$;
4. if $a_i$ is a write, then $\tau_j-\tau_i\le1$ or $\tau_{j-1}-\tau_i\ge1$;
5. if $a_i=m!$ and $a_j\ne m?$, then $\tau_j-\tau_i\ne1$.

For such numbers every read takes place exactly one time unit after the write of the message that it removes.

## Depends on

- [Deterministic channel machines](deterministic-channel-machines.md)

## Proof depends on

None.

## Expansion

A good expansion gives one page to the choice of the times along an executable sequence, and one to the converse: the reads are the images of an initial segment of the writes under the shift by one time unit.

## Sources

- H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties*, TIME 2019, LIPIcs 147, article 20, <https://doi.org/10.4230/LIPIcs.TIME.2019.20>, the proof of Theorem 14, pp. 20:12–13, for the encoding of a channel by delays of exactly one time unit (not read; unverified). The five conditions and their proof are derived here.
