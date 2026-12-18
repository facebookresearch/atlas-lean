# Two-counter nonhalting reduces to avoiding bad prefixes in counting CTL

Let $M$ be a two-counter machine with encoding $S_M$ and initial state $q_1$. On a finite run prefix, let $\#P$ count the positions labeled by $P$, with count zero on the empty prefix. All differences below are taken in the integers. Define the counting constraint

$$
B=(\#\mathit{halt}\ge 1)\;\vee\!\bigvee_{X\in\{C,D\}}\left[(\#X^+-\#X^-<0)\;\vee\;\bigl((\#X^+-\#X^->0)\wedge(\#X^{\bar 0}-\#X^0>0)\bigr)\right].
$$

The formula $\mathsf{EG}_{[B]}\bot$ belongs to $\mathrm{CCTL}_{\wedge\pm1}$. Here $\bot$ is false, and the constrained globally formula holds at $q_1$ exactly when some infinite run from $q_1$ has no finite prefix satisfying $B$. In the constrained-until semantics, the test at position $i\ge 0$ counts positions $0,\ldots,i-1$, excluding position $i$ itself.

Starting at instruction $1$ with both counters zero, $M$ never executes a halt instruction if and only if $q_1\models_{S_M}\mathsf{EG}_{[B]}\bot$.

## Depends on

- [Kripke structure for a two-counter machine](counter-machine-kripke-structure.md)
- [Counting CTL](counting-ctl.md)
- [Constraint](constraint.md)
- [Prefix Count](prefix-count.md)
- [Holds](holds.md)
- [Until On Run](until-on-run.md)
- [Semantics](semantics.md)

## Proof depends on

- [Signed prefix counts give the simulated counter values](counter-machine-prefix-balance.md)
- [Prefix counts detect entry into a zero-test branch](counter-machine-zero-test-marker.md)

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, "Counting CTL", Logical Methods in Computer Science 9(1), paper 3 (2013), doi:10.2168/LMCS-9(1:3)2013, arXiv:1211.4651v4, Section 4.3, proof of Theorem 4.12, p. 19; Section 2.2, Definition 2.3 and Remark 2.4, pp. 4–5.
