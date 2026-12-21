# Positivity of all matrix moments over noncommutative polynomial rings is undecidable

No algorithm decides whether every moment $\operatorname{tr}(A^n)$ of a given square matrix over $\mathbb{Z}\langle z_1, \dots, z_d\rangle$ has nonnegative coefficients, for $d, s \ge 7$.

**Theorem (De les Coves, Graf, Klingler and Netzer).** Let $d, s \ge 7$. The [moment membership problem](moment-membership-problem.md) for $\mathcal{R} = \mathbb{Z}\langle z_1, \dots, z_d\rangle$, the ring of noncommutative polynomials, with $\mathcal{P} = \mathcal{P}_{\mathrm{coeff}}$ and size $s$ is undecidable. This remains true for inputs $A$ whose entries are linear forms in $z_1, \dots, z_d$ (Theorem 24 of arXiv:2404.15053v2).

An input is a matrix $A \in \operatorname{Mat}_s(\mathbb{Z}\langle z_1, \dots, z_d\rangle)$, given by the integer coefficients of its entries. The inputs whose entries are linear forms are the matrices $A = z_1 A_1 + \dots + z_d A_d$ with $A_1, \dots, A_d \in \operatorname{Mat}_s(\mathbb{Z})$, given by these $d$ integer matrices; for them the problem asks whether every product $A_{k_1} \cdots A_{k_n}$ with $n \ge 1$ and $k_1, \dots, k_n \in \{1, \dots, d\}$ has nonnegative trace ([expansion of the moments](moments-of-a-linear-matrix-over-a-free-algebra.md)).

## Remarks

The source's claims beyond the statement above. In the theorem the cone $\mathcal{P}_{\mathrm{coeff}}$ coincides with the polynomials taking entrywise nonnegative values on all tuples of nonnegative integer matrices (a free Pólya theorem, Theorem 22 of the source). Whether the problem is decidable for $\mathcal{R} = \mathbb{Q}$ with $\mathcal{P} = [0, \infty)$, closely related to the [positivity problem for linear recurrence sequences](../../../NumberTheory/linear-recurrences/skolem-positivity-and-bounded-reachability-problems-for-lrs.md), is the central open question of the source, and the source proves decidability for several classes of matrices, among them orthogonal and unitary ones. For commutative polynomial rings the source proves the undecidability of a version with moments twisted by a fixed matrix (Theorem 20): [Positivity of twisted matrix moments over commutative polynomial rings is undecidable](positivity-of-twisted-matrix-moments-over-commutative-polynomial-rings.md).

## Depends on

- [Moments of a matrix and the moment membership problem](moment-membership-problem.md)
- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Moments of a linear matrix over a free algebra expand into traces of products](moments-of-a-linear-matrix-over-a-free-algebra.md): all moments of $z_1 A_1 + \dots + z_d A_d$ lie in $\mathcal{P}_{\mathrm{coeff}}$ exactly when every product of the $A_k$ has nonnegative trace.
- [Positivity of a translation-invariant MPDO for all system sizes is undecidable](../../../QuantumInformation/quantum-states-distances-and-entropy/tensor-network-states/positivity-of-translation-invariant-mpdos.md): the lemma of De las Cuevas, Cubitt, Cirac, Wolf and Pérez-García that no algorithm decides, for seven given $7 \times 7$ integer matrices, whether the periodic diagonal matrix product density operator they define is positive semidefinite for every system size.
- [Positivity of a periodic diagonal matrix product density operator](../../../QuantumInformation/quantum-states-distances-and-entropy/tensor-network-states/periodic-diagonal-mpdo-pos-semidef-iff.md): for integer matrices, the operator for system size $L$ is positive semidefinite exactly when every product of $L$ of the matrices has nonnegative trace.

## Sources

- G. De les Coves, J. Graf, A. Klingler and T. Netzer, "Positive moments forever: Undecidable and decidable cases", *Linear Algebra and its Applications* 722:255–275, 2025, doi:[10.1016/j.laa.2025.05.015](https://doi.org/10.1016/j.laa.2025.05.015); read as arXiv:2404.15053v2 ([arXiv](https://arxiv.org/abs/2404.15053v2)), whose numbering is used (one global counter): the moment membership problem of Section 2, Lemma 16, Theorems 20, 22 and 24 in Section 4, and the conclusion.
