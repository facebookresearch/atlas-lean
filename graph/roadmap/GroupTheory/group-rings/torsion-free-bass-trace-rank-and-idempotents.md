# Trace and augmentation rank for torsion-free group rings, as a statement

Let $G$ be any group with no nonidentity element of finite order. This is the statement that, for every positive matrix size, a complex group-ring idempotent matrix has sum of the identity coefficients of its diagonal entries equal to the rank of its augmented complex matrix (augmentation sums all coefficients). On algebraic $K_0(\mathbb C[G])$ the resulting trace equals the integral augmentation rank viewed in $\mathbb C$, and its range is exactly $\mathbb Z\subset\mathbb C$.

Here the matrix presentation of $K_0$ has generators all finite idempotent matrices and relations for block direct sum and for $ab$ and $ba$ both idempotent with $a,b$ rectangular. In addition, for every commutative domain $R$ of characteristic zero, a scalar idempotent of $R[G]$ equals $0$ or $1$. No uniform bound on the supports is used.

For a torsion-free group $G$ and a field $K$, the assertion that $K[G]$ has no idempotents other than $0$ and $1$ is the idempotent conjecture; Gardam (2021) writes that it is one of "Three long-standing open problems on the group rings of torsion-free groups" that "are commonly attributed to Kaplansky". A proof of the statement here, including the idempotent conjecture for every commutative domain of characteristic zero, has been claimed in an OpenAI preprint, "The Bass trace conjecture and the characteristic-zero Kaplansky idempotent conjecture" (24 September 2026), as a consequence of the complex group-ring Bass trace conjecture claimed there.

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Proof depends on

- [Support of the complex Hattori–Stallings trace, as a statement](complex-bass-trace-support.md), the comparison of the module and matrix traces, and the transfer to characteristic-zero coefficient domains.
- [Augmentation rank is the sum of the Hattori–Stallings trace coordinates](augmentation-rank-sum-of-hattori-stallings-coordinates.md)

## Expansion

The augmentation-rank lemma identifies the sum of the Hattori–Stallings trace coordinates with the rank induced by augmentation and gives the matrix formula for the identity-class coordinate. The remaining steps are to combine this formula with the support statement to obtain the torsion-free trace–rank equality and to transfer the scalar idempotent conclusion to arbitrary commutative domains of characteristic zero.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.TorsionFreeBass.torsion_free_corollary` in the challenge file [lean/ComparatorChallenges/BassTorsionFree.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BassTorsionFree.lean#L299-L307), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BassTorsionFree.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- G. Gardam, *A counterexample to the unit conjecture for group rings*, Ann. of Math. (2) 194 (2021), 967–979, <https://doi.org/10.4007/annals.2021.194.3.9>: Section 1; read in [arXiv:2102.11818v4](https://arxiv.org/abs/2102.11818v4).
- A. J. Berrick, I. Chatterji and G. Mislin, *From acyclic groups to the Bass conjecture for amenable groups*, Math. Ann. 329 (2004), 597–621, <https://doi.org/10.1007/s00208-004-0521-6>: Section 1 (Conjecture 1.1, Theorems 1.3–1.4, Lemma 1.5) and Conjecture 2.1; read in the authors' copy, <https://hal.science/hal-00472044v1>.
- OpenAI, *The Bass trace conjecture and the characteristic-zero Kaplansky idempotent conjecture* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Bass-trace-conjecture-for-complex-group-rings-September-24-2026/The-Bass-trace-conjecture-for-complex-group-rings-September-24-2026.pdf). The source is a preprint; no published version is listed.
