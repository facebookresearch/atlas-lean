# Tilings of the quadrant with an origin tile encode the infinite runs from a given word

Let $M$ be a nondeterministic Turing machine with a finite set $Q$ of states, an initial state $q_0$, a finite tape alphabet $\Sigma$ that contains a blank $\square$ and an end marker $\triangleright$, and a set $\delta$ of transitions $(q,a)\to(r,b,d)$ with $q,r\in Q$, $a,b\in\Sigma$ and $d\in\{\mathrm L,\mathrm R\}$. A configuration consists of a tape $c\colon\{1,2,\dots\}\to\Sigma$, a head position $p\ge1$ and a state $q$. A step by the transition $(q,c(p))\to(r,b,d)$ writes $b$ into cell $p$, moves the head to $p+1$ or $p-1$ and changes the state to $r$; it is allowed only if the new position is at least $1$. The machine *respects the end marker* if every transition $(q,\triangleright)\to(r,b,d)$ has $b=\triangleright$ and $d=\mathrm R$, and no transition $(q,a)\to(r,\triangleright,d)$ has $a\ne\triangleright$. For a word $w=w_1\cdots w_n$ over $\Sigma\setminus\{\triangleright\}$, the *initial configuration on $w$* has $c(1)=\triangleright$, $c(i+1)=w_i$ for $1\le i\le n$, $c(i)=\square$ for $i\ge n+2$, head position $1$ and state $q_0$; an *infinite run from $w$* is an infinite sequence of configurations that begins with it and in which each term arises from the previous one by a step.

**Statement.** For every machine $M$ that respects the end marker and every such word $w$ one can compute a finite tile system $\mathbb T_w$ for the quadrant $\Gamma$ with an origin constraint, as in [Undecidability of tiling the quadrant with an origin constraint, as a statement](../../../np-completeness/satisfiability/constraint-satisfaction-problems/promise-and-quantified-csp/blp-and-aip-solvability/seeded-quadrant-tiling.md), and a map $\kappa\colon T_w\to\Sigma\times(Q\cup\{\ast\})$ with the following property. For every homomorphism $\tau\colon\Gamma\to\mathbb T_w$ and $t\ge0$, let $c_t$ be the configuration whose cell $i$ contains the first component of $\kappa(\tau(i,t+1))$ and whose head is at the unique $i$ with second component $q\ne\ast$, in the state $q$. Then $c_0,c_1,\dots$ is an infinite run of $M$ from $w$, and $\tau\mapsto(c_t)_{t\ge0}$ is a bijection from the homomorphisms $\Gamma\to\mathbb T_w$ onto the infinite runs of $M$ from $w$.

For the empty word this is the statement on the [infinite runs from the initial configuration](seeded-quadrant-tilings-encode-infinite-runs.md), with the same conventions. In both statements $\square\ne\triangleright$ is the usual convention, but it is not needed: the tile system marks the first column by a component of its own and not by the symbol $\triangleright$.

## Depends on

- [Undecidability of tiling the quadrant with an origin constraint, as a statement](../../../np-completeness/satisfiability/constraint-satisfaction-problems/promise-and-quantified-csp/blp-and-aip-solvability/seeded-quadrant-tiling.md), for the quadrant $\Gamma$ and the tile systems

## Proof depends on

- [Undecidability of tiling the quadrant with an origin constraint, as a statement](../../../np-completeness/satisfiability/constraint-satisfaction-problems/promise-and-quantified-csp/blp-and-aip-solvability/seeded-quadrant-tiling.md), only for the origin, east and north relations of $\Gamma$; the proof uses no other result

## Expansion

Compare the tile system with the reduction in the appendix cited below. No further steps need pages.

## Sources

- Alberto Larrauri, *Ineffectiveness for Search and Undecidability of PCSP Meta-Problems*, FOCS 2025, <https://doi.org/10.1109/FOCS63196.2025.00070>; in arXiv:2504.04639v4, Appendix A.1: background, for a reduction from Turing machines to tilings of the quadrant with an origin constraint.
- The statement for runs from a given word, the bijection and the proof are derived here.
