# Borel embedding into an interval for void tests

Let $X$ be a complete separable metric space with its Borel σ-algebra, and put $I=[1/4,3/4]$. Last and Penrose use the following embedding in their void-probability argument (not read; unverified).

There is a Borel set $D\subseteq I$ and a bijection $b:X\to D$ such that $b$ and $b^{-1}$ are measurable for the Borel σ-algebras of $X$ and $D$. No continuity of either map is required.

## Expansion

Separate the measurable representation by a Borel set of real numbers from the choice of the specified interval. Include finite and countably infinite spaces as well as uncountable spaces.

## Depends on

- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Composition of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, authors’ version of 21 August 2017, Definition 6.1, p. 46, and Theorem A.19, p. 251 (Borel spaces); first paragraph of the proof of Theorem 6.11, p. 50 (the embedding into $[1/4,3/4]$) (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MeasureTheory.exists_subset_real_measurableEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Polish/EmbeddingReal.lean#L45-L58), for a Borel subset of the real line, without the interval constraint.
