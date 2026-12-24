# Krull–Schmidt theorem for finite groups

Let $G$ be a finite group that is the internal direct product of indecomposable subgroups $G_1, \ldots, G_s$ and also of indecomposable subgroups $H_1, \ldots, H_t$:

$$
G = G_1 \times \cdots \times G_s = H_1 \times \cdots \times H_t.
$$

Then $s = t$, and after renumbering the $H_j$ one has $G_i \cong H_i$ for all $i$. Moreover, for each $r$ with $0 \le r \le s$ the numbering can be chosen so that also $G = G_1 \times \cdots \times G_r \times H_{r+1} \times \cdots \times H_s$.

The finiteness hypothesis can be replaced by the ascending and descending chain conditions on subgroups, as Milne remarks.

This node is still to be broken down.

## Depends on

- [Indecomposable group](indecomposable-group.md), for indecomposable subgroups
- [Recognition of a group as the direct product of two normal subgroups](../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md), for internal direct products of two factors
- [Recognition of a finite internal direct product](../../group-basics/products-and-standard-examples/recognizing-a-finite-internal-direct-product.md), for internal direct products of nonempty finite families of subgroups
- [Normal subgroup](../../group-basics/normal-subgroup.md), for normality of the factors
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for $G_i \cong H_i$
- [Subgroup](../../group-basics/subgroup.md), for the inclusion order in the two chain conditions

## Proof depends on

- [Indecomposable group](indecomposable-group.md), for nontriviality of the factors
- [Criterion by complementary normal subgroups](is-indecomposable-group-iff-normal-compl.md), for the characterization of indecomposability by normal complements
- [Conjugation homomorphism from a group to its automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md), for inner automorphisms
- [Equivariant monoid homomorphism](admissible-homomorphism.md), for endomorphisms equivariant under conjugation
- [First isomorphism theorem for groups with operators](first-isomorphism-theorem-for-groups-with-operators.md), for admissibility of the kernel and image of an equivariant homomorphism
- [Is Admissible conj Act iff normal](is-admissible-conj-act-iff-normal.md), for the equivalence of conjugation invariance and normality

## Expansion

Milne refers the proof to Rotman, *An Introduction to the Theory of Groups*, 4th ed., Theorem 6.36.

The following results are needed for finite groups and, more generally, for groups satisfying both chain conditions on subgroups:

- normal endomorphisms of a group (endomorphisms commuting with all inner automorphisms) and the fact that the projections of an internal direct product onto its factors are normal endomorphisms;
- Fitting's lemma for normal endomorphisms of an indecomposable group that is finite or satisfies both chain conditions on subgroups: each is an automorphism or is nilpotent (some positive iterate is trivial);
- nilpotence of a finite sum of nilpotent normal endomorphisms of an indecomposable group that is finite or satisfies both chain conditions on subgroups, when the sum (pointwise product) is an endomorphism;
- exchange of one indecomposable factor: for each $i$ there is $j$ with $G_i \cong H_j$ and $G = H_j \times \prod_{k \ne i} G_k$.

## Related results

- [Krull–Schmidt theorem for groups with operators](krull-schmidt-theorem-for-groups-with-operators.md)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Theorem 6.31, p. 98 (with the proof referred to Rotman), and Remark 6.33(a), p. 99.
