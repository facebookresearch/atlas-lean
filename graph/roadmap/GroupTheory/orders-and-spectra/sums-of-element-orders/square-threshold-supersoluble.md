# Supersolvability from the square-normalized order sum

Let $G$ be a finite group. If

$$
\sigma(G)>\frac{31}{144},
$$

then $G$ is supersoluble. The inequality is strict. The group $A_4$, with $\psi=31$ and order $12$, attains the threshold and is not supersoluble; thus the constant cannot be lowered.

The denominator in $\sigma(G)$ is $|G|^2$, not $\psi(C_{|G|})$.

## Depends on

- [Normalization by the square of the group order](square-normalized-sum.md)
- [Supersoluble groups via cyclic normal series](../../soluble-finite-groups/abnormal-supersoluble-factorizations/is-supersoluble.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on

- [Normal quotient bound](normal-quotient-bound.md)
- [Cyclic index at most four above the square-normalized threshold](cyclic-index-at-most-four.md)
- [Cyclic-by-supersoluble groups are supersoluble](cyclic-by-supersoluble.md)
- [Normal core of a subgroup](../../group-basics/cosets-index-and-normality/normal-core.md)
- [The kernel of the action on cosets is the normal core](../../permutation-groups/group-actions/kernel-of-action-on-cosets-is-normal-core.md)
- [A group action is a homomorphism to the symmetric group](../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [A faithful action sends different group elements to different permutations](../../permutation-groups/group-actions/faithful-action-gives-injective-map-to-symmetric-group.md)
- [Subgroups of the symmetric group of degree three are supersoluble](degree-three-subgroups-supersoluble.md)
- [The non-supersoluble subgroups of the symmetric group of degree four](degree-four-subgroups-not-supersoluble.md)
- [The square-normalized element-order sum of the symmetric group of degree four](square-normalized-sum-symmetric-four.md)
- Source step: induction on $|G|$ in the proof of Theorem 1.1(d), Section 2.
- Source step: the choice $C=\langle x\rangle$ for $[G:\langle x\rangle]\in\{1,2\}$, and the choice $C=\operatorname{Core}_G(\langle x\rangle)$ for index $3$ or $4$ when this core is nontrivial (Theorem 1.1(d), proof in Section 2).
- Source step: use the normal quotient bound to apply induction to $G/C$, then use cyclic-by-supersoluble closure (Theorem 1.1(d), proof in Section 2).
- Source step: the core-free cases $\operatorname{Core}_G(\langle x\rangle)=1$ give embeddings in $S_3$ or $S_4$ through the coset action (Theorem 1.1(d), proof in Section 2).
- Source step: the comparison $\sigma(S_4)=67/576<\sigma(A_4)=31/144<\sigma(G)$ in the core-free index-four case (Theorem 1.1(d), proof in Section 2).

## Expansion

Supply proofs of the linked cyclic-index assertion, cyclic-by-supersoluble closure, supersolubility of every subgroup of $S_3$, classification of the non-supersoluble subgroups of $S_4$, and calculation of $\sigma(S_4)$. The induction on $|G|$ and its initial cases are source steps; its nontrivial cyclic normal subgroup reduction uses the linked normal quotient bound, followed by cyclic-by-supersoluble closure. The core-free cases use the linked coset-action results. This proof does not require Lucchini's bound.

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), Theorem 1.1(d).
