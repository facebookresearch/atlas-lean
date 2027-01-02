# Aswal-Chatterji-Sen linked domains are dictatorial

Gibbard-Satterthwaite dictatorship holds on far smaller preference domains than all linear orders: on any linked domain, every unanimous strategy-proof voting rule is dictatorial.

**Setting.** Let $X$ be finite with $|X|=m\ge 3$ and let $D$ be a set of linear orders on $X$. Alternatives $a\ne b$ are *connected* if $D$ contains an order ranking $a$ first and $b$ second and an order ranking $b$ first and $a$ second. $D$ is *linked* if the alternatives can be enumerated $a_1,\dots,a_m$ so that $a_1$ and $a_2$ are connected and each $a_j$ with $j\ge 3$ is connected to at least two of $a_1,\dots,a_{j-1}$. For $N=\{1,\dots,n\}$, a social choice function $f:D^N\to X$ is *unanimous* if $f(\succ)=a$ whenever $a$ is ranked first by every voter, and strategy-proof as usual.

**Theorem (Aswal-Chatterji-Sen 2003).** If $D$ is linked, every unanimous strategy-proof $f:D^N\to X$ is dictatorial: there is $d\in N$ with

$$
f(\succ)=\text{the }\succ_d\text{-top alternative}\quad\text{for every profile } \succ\in D^N .
$$

## Expansion

- For two voters, show that a unanimous strategy-proof rule resolves opposed tops on a pair of connected alternatives in a fixed way. On one pair alone this can still be an anonymous tie-break, so no dictator follows yet.
- Start with the first three alternatives of the enumeration. They are pairwise connected, which ties the contests of the three pairs together and forces one voter to decide all of them. Extend this voter's power along the enumeration: a later alternative is connected to two alternatives that this voter already controls, and these two connections are enough. The two earlier alternatives need not be connected to each other.
- Extend from two voters to any number by the standard induction merging voters.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Aswal, Chatterji and Sen (2003), Dictatorial domains, Economic Theory 22, 45-62](https://doi.org/10.1007/s00199-002-0285-8)
