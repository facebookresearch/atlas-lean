# Proper and properly discontinuous group actions

Let a group act on a topological space by transformations continuous for each fixed group element. Suppose subgroups $H$ and $K$ have intersection of finite index in both. The restricted $H$-action is properly discontinuous if and only if the restricted $K$-action is: for each pair of compact sets $A,B$, only finitely many elements of the acting subgroup move $A$ to a set meeting $B$.

## Idea

A subgroup of finite index leaves only finitely many cosets to test. Translating a compact test set by a coset representative preserves compactness, so the finite-intersection test passes through the common subgroup.

## Statements

- [Proper discontinuity for commensurable subgroups (`Subgroup.Commensurable.properlyDiscontinuousSMul_iff`)](proper-discontinuity-and-commensurability.md)
- [Is Proper Map orbit Map](is-proper-map-orbit-map.md) — Shows what properness of the action implies for each orbit map.
- [Is Compact stabilizer](is-compact-stabilizer.md) — Applies the compactness test to the stabilizer of a single point.
- [Proper SMul iff is Compact set Of Pred smul inter self nonempty](proper-smul-iff-is-compact-set-of-pred-s.md) — Replaces finiteness in the discrete-group test by compactness of the transporters of a compact set.
- [Exists subseq tendsto](exists-subseq-tendsto.md) — Extracts convergence of a subsequence of group elements from properness.
- [Is Compact set Of Pred smul inter self nonempty of exists subseq tendsto](is-compact-set-of-pred-smul-inter-self-n.md) — Recovers compact transporters from the subsequence condition under countability and separation assumptions.
- [Proper SMul iff exists subseq tendsto](proper-smul-iff-exists-subseq-tendsto.md) — Expresses the properness test entirely in terms of sequences under the stated hypotheses.
- [Tfae proper SMul](tfae-proper-smul.md) — Compares the action-pair, sequence and compact-transporter tests in one equivalence.
- [Projectivization Setoid eq orbit Rel](projectivization-setoid-eq-orbit-rel.md) — Identifies a projective space as an orbit quotient, illustrating the orbit relation in group actions.
- [The sphere as a quotient of the punctured space](pos-subgroup-orbit-rel-quotient-homeomor.md) — Gives a concrete orbit space for positive rescaling of nonzero vectors.
- [Pos Subgroup Orbit Rel Quotient Homeomorph Sphere apply mk](pos-subgroup-orbit-rel-quotient-homeomor-2.md) — Computes the normalization map from a rescaling orbit to the sphere.
- [Pos Subgroup Orbit Rel Quotient Homeomorph Sphere symm apply](pos-subgroup-orbit-rel-quotient-homeomor-3.md) — Computes the inverse map by taking the orbit of a unit vector.

## In Mathlib

- [Properness of the action-pair map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ProperAction/Basic.lean#L55 "ProperSMul")
- [Proper discontinuity is equivalent to properness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ProperAction/CompactlyGenerated.lean#L95 "properlyDiscontinuousSMul_iff_properSMul") when a discrete group acts on a Hausdorff space $X$, each fixed group element acts continuously, and $X\times X$ is compactly coherent (closedness can be tested on compact subsets).
- [Properness of a topological torsor action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ProperAction/Torsor.lean#L26 "instProperSMul")
- [Properness of each fixed-scalar map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ProperConstSMul.lean#L40 "ProperConstSMul")
