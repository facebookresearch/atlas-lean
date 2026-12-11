# Length under a local change of scalars and the residue-field degree

Let $A\to B$ be a local homomorphism of commutative local rings with identity. Denote their residue fields by $k$ and $l$, respectively, with $k\to l$ induced by the ring map. Give a $B$-module $M$ the compatible $A$-action. Then

$$\ell_A(M)=\ell_B(M)\,\ell_k(l).$$

Here $\ell_k(l)$ is the dimension of $l$ over $k$ interpreted in the extended natural numbers. Neither the residue-field degree nor the length of $M$ over $B$ is required to be finite; the product uses $0\cdot\infty=0$.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.52.12, Tag 02M0](https://stacks.math.columbia.edu/tag/02M0), the case in which the semilocal target is local, the residue-field extension is finite, and the module has finite length over the target. The pinned local-ring formula does not require these two finiteness hypotheses.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (19.10), p. 114, for a local algebra over a field when the scalar map to its residue field is an isomorphism.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [IsLocalRing.length_restrictScalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Length.lean#L54 "IsLocalRing.length_restrictScalars").
