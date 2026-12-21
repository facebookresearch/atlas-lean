# Second-level upper bound for oracle-succinct MCSP

Let $A$ and $B$ be fixed languages of bitstrings. Assume $B\le_T^p A$, meaning that a deterministic polynomial-time algorithm with oracle $A$ decides $B$. Then

$$B\text{-}\mathrm{succ}.\mathrm{MCSP}^A\in(\Sigma_2^p)^A.$$

Here the input is a circuit $C$ on $m+1$ bits with oracle $B$. In its truth table, the first $2^m$ bits give a Boolean function on $m$ bits and the last $2^m$ bits give a binary threshold $s$, most significant bit first. Membership asks whether an $A$-oracle circuit of size at most $s$ computes that function. The size conventions are gate count including oracle gates, wire count, or bit length in a standard circuit encoding, taken separately.

The class on the right uses an existential string followed by a universal string, both polynomially bounded in the length of the description of $C$, and a polynomial-time predicate with access to $A$.

## Depends on

- [Oracle-succinct presentation of a language](oracle-succinct-presentation-of-a-language.md)
- [Oracle circuit minimization MCSP^A and MKTP^A](oracle-circuit-minimization-mcsp-a.md)
- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)
- [The class $\Sigma_k^p$](../../../complexity-classes/time-and-space-complexity-classes/sigma-k.md)

## Proof depends on

- [Logspace-uniform Boolean circuits characterize textbook polynomial time](../../../complexity-classes/time-and-space-complexity-classes/logspace-uniform-circuit-characterization/logspace-uniform-circuits-characterize-p.md)

## Background

- [Succinct MCSP](../../minimum-circuit-size-problem/succinct-mcsp.md): a different problem, specified by input-output samples rather than a circuit describing an entire instance.

## Sources

- Eric Allender, Dhiraj Holden and Valentine Kabanets, *The Minimum Oracle Circuit Size Problem*, STACS 2015, LIPIcs 30, §2, Definition 1 and the size conventions, p. 25; §2.1, encoding in the proof of Theorem 7, pp. 26–27, and Corollary 8, p. 27, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.21/LIPIcs.STACS.2015.21.pdf>.
