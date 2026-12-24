# Signed prefix counts give the simulated counter values

Let $M$ be a two-counter machine with encoding $S_M$. Let $m\ge 0$ be such that the first $m$ instructions executed by $M$ are all nonhalting. Form the finite prefix $\sigma$ in $S_M$ by recording, for each of those instructions at index $i$, the block $q_i$ for an increment, $q_i r_i$ for a decrement, or $q_i s_i t_i$ for a zero branch. Concatenate the blocks in execution order, without appending the entry state of the next instruction. In particular, $\sigma$ is empty when $m=0$.

Write $\#_{\sigma}P$ for the number of positions of $\sigma$ labeled by $P$, counting repeated visits separately. For each $X\in\{C,D\}$, the value of $X$ after the $m$ instructions is the integer difference $\#_{\sigma}X^+-\#_{\sigma}X^-$.

## Depends on

- [Kripke structure for a two-counter machine](counter-machine-kripke-structure.md)
- [Prefix Count](prefix-count.md)

## Proof depends on

None.

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, "Counting CTL", Logical Methods in Computer Science 9(1), paper 3 (2013), doi:10.2168/LMCS-9(1:3)2013, arXiv:1211.4651v4, Section 4.3, proof of Theorem 4.12, p. 19.
