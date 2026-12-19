# Post Correspondence Problem Decidability for Sizes 3 and 4

Is the Post correspondence problem decidable when instances are restricted to three pairs of words, and when they are restricted to four pairs? Instances with two pairs are decidable, while instances with five pairs are undecidable.

For an integer $k \ge 1$, an instance of $\mathrm{PCP}(k)$ is a finite alphabet $\Sigma$ and $k$ pairs of words $(u_1, v_1), \ldots, (u_k, v_k)$ with $u_i, v_i \in \Sigma^*$. The instance is solvable when there are $m \ge 1$ and indices $i_1, \ldots, i_m \in \{1, \ldots, k\}$ with

$$u_{i_1} u_{i_2} \cdots u_{i_m} = v_{i_1} v_{i_2} \cdots v_{i_m}.$$

**Questions.** (a) Is the set of solvable instances of $\mathrm{PCP}(3)$ decidable? (b) Is the set of solvable instances of $\mathrm{PCP}(4)$ decidable?

The alphabet is part of the instance and may be arbitrary; encoding letters in binary preserves the number of pairs, so restricting to $|\Sigma| = 2$ gives the same questions. Indices may repeat and the solution length $m$ is unbounded. A decision procedure for $\mathrm{PCP}(4)$ would also decide $\mathrm{PCP}(3)$, since an instance with three pairs becomes one with four by repeating a pair.

## Depends on

- [The Post correspondence problem](../post-correspondence-problem/pcp.md)

## Proof depends on

- [The Post correspondence problem is undecidable for five pairs of words](../post-correspondence-problem/the-post-correspondence-problem-is-undecidable-f.md)
- [The Post correspondence problem is undecidable over the binary alphabet](../post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [The Post correspondence problem is undecidable](../post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## What would settle it

For each $k \in \{3, 4\}$, a positive answer is an algorithm deciding solvability of all $\mathrm{PCP}(k)$ instances, and a negative answer is a reduction from an undecidable problem, such as the halting problem for a suitable small universal system, to $\mathrm{PCP}(k)$. Undecidability of $\mathrm{PCP}(4)$ would leave $\mathrm{PCP}(3)$ open, while decidability of $\mathrm{PCP}(4)$ would settle both. Results for restricted instance classes, such as marked or periodic instances, do not settle it.

## Status

As of 2026-12-12, the cited refereed sources state the cases of three and four pairs as open in the versions cited; this page does not certify the present status of either case. Neary proves undecidability for five pairs through binary tag systems, and Halava, Harju and Hirvensalo give a decision procedure for two pairs (the binary generalized problem), following Ehrenfeucht, Karhumäki and Rozenberg. For four pairs, Halava and Salo posted an unrefereed preprint on 2026-12-06, arXiv:2612.09469v1, claiming undecidability for exactly four pairs; as of 2026-12-12 no refereed acceptance of it has been verified, and this page does not rely on it. For three pairs no claim is known to the cited sources, and that case would remain open even if the four-pair claim is confirmed.

## Sources

- T. Neary, "Undecidability in binary tag systems and the Post correspondence problem for five pairs of words", *32nd Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, 2015, doi:10.4230/LIPIcs.STACS.2015.649, Section 1.
- V. Halava, T. Harju and M. Hirvensalo, "Binary (generalized) Post correspondence problem", *Theoretical Computer Science* 276, 2002, doi:10.1016/S0304-3975(01)00157-8.
- V. Halava and V. Salo, "The Post correspondence problem with four pairs", preprint, 2026, arXiv:2612.09469v1 (unrefereed; cited only for the dated status note on the four-pair case).
