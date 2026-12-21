# Passing the fixed-base condition to a quotient of the scalars

Let $A,A'$ be commutative unital semirings and equip the same unital semiring $B$ with algebra structures $i:A\to B$ and $i':A'\to B$. Suppose a group $G$ acts on $B$ by unital semiring automorphisms, faithfully with fixed base $A$. If $e:A\to A'$ is a surjective unital homomorphism satisfying $i'(e(a))=i(a)$ for every $a\in A$, the same action on $B$ is faithful with fixed base $A'$. The change is to the scalars, not to $B$.

## Related results

- [Faithful action with the prescribed fixed base](fixed-base-action.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0BRI](https://stacks.math.columbia.edu/tag/0BRI), opening of the proof, for the usual embedded fixed subring over rings. The quotient-scalar assertion for the action on a fixed semiring is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsGaloisGroup.of_ringHom_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Defs.lean#L102 "IsGaloisGroup.of_ringHom_surjective").
