# Transfer of void probabilities and laws under a Borel embedding

Let $X$ be a complete separable metric space, $I=[1/4,3/4]$ and $D\subseteq I$ Borel. Let $b:X\to D$ be a bijection measurable in both directions. For a point process $N$ on $X$, write $b_*N$ for the image on $I$, with counts

$$(b_*N)(C)=N\bigl(b^{-1}(C\cap D)\bigr)\qquad(C\subseteq I\text{ Borel}).$$

The change of space in Last and Penrose’s void-probability argument is the following (not read; unverified). Let $N,N'$ be simple point processes on $X$ whose void probabilities agree for every Borel subset of $X$. The images $b_*N,b_*N'$ are simple point processes with equal void probabilities for every Borel subset of $I$. If their laws on $\mathbf N(I)$ coincide, then $N,N'$ have the same law on $\mathbf N(X)$.

## Expansion

Separate measurability of the map on counting measures, preservation of simplicity, and recovery of the original law. Do not require the image processes to be locally finite on the interval.

## Depends on

- [Borel embedding into an interval for void tests](borel-embedding-into-an-interval.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Point processes and the count σ-algebra](point-process.md)
- [Simple point processes](simple-point-process.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Composition of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Joint counts on disjoint sets determine a point process law](point-process-law-from-disjoint-counts.md)

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, authors’ version of 21 August 2017, §6.3, proof of Theorem 6.11, (6.8) on p. 50 and the first two paragraphs on p. 51 (simplicity of the images, recovery of the laws and agreement on interval void events) (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MeasurableEmbedding.map_apply and MeasurableEmbedding.map_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Map.lean#L269-L290), for individual measures, not the transfer result for point processes.
