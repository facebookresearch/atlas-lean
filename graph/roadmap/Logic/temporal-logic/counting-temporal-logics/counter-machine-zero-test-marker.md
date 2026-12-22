# Prefix counts detect entry into a zero-test branch

Let $M$ be a two-counter machine with encoding $S_M$, and let $\sigma$ be any finite prefix, possibly empty, of an infinite run from $q_1$. For a proposition $P$, let $\#_{\sigma}P$ count the positions of $\sigma$ labeled by $P$, with count zero on the empty prefix. Fix $X\in\{C,D\}$. Then $\#_{\sigma}X^{\bar 0}>\#_{\sigma}X^0$ if and only if $\sigma$ is nonempty and its last state is $s_i$ for some instruction $i$ that tests $X$.

## Depends on

- [Kripke structure for a two-counter machine](counter-machine-kripke-structure.md)
- [Prefix Count](prefix-count.md)

## Proof depends on

None.

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, "Counting CTL", Logical Methods in Computer Science 9(1), paper 3 (2013), doi:10.2168/LMCS-9(1:3)2013, arXiv:1211.4651v4, Section 4.3, proof of Theorem 4.12, p. 19.
