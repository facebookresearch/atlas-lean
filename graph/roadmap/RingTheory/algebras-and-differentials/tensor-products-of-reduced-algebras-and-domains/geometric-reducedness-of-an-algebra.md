# Geometric reducedness of an algebra over a commutative ring

Let $R$ be a commutative ring with identity and let $A$ be an associative unital ring with a homomorphism from $R$ to its center. For each prime ideal $\mathfrak p$ of $R$, write $\kappa(\mathfrak p)$ for its residue field and $\overline{\kappa(\mathfrak p)}$ for an algebraic closure. The algebra $A$ is **geometrically reduced over $R$** if, for every such $\mathfrak p$, the ring

$$ \overline{\kappa(\mathfrak p)}\otimes_R A $$

has no nonzero nilpotent element. The scalars on the left tensor factor come from $R\to\kappa(\mathfrak p)\to\overline{\kappa(\mathfrak p)}$. The definition is a condition on these fibers; $A$ is not required to be commutative or finitely generated.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.43.1 (Tag 030S)](https://stacks.math.columbia.edu/tag/030S), for commutative algebras over a field, using all field extensions. The fiberwise definition for an associative algebra over a commutative ring is the pinned one.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.44.4, Tag 030V](https://stacks.math.columbia.edu/tag/030V), conditions (4) and (5), for the algebraic-closure form of the test on a commutative algebra over a field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.IsGeometricallyReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/GeometricallyReduced.lean#L54 "Algebra.IsGeometricallyReduced").
