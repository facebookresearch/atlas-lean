# Rényi’s characterization of a Poisson process by void probabilities

The following Poisson case of Rényi’s theorem is attributed to Daley and Vere-Jones and to Kallenberg (not read; unverified).

Let $X$ be a complete separable metric space and let $N$ be a simple locally finite point process on $X$. Let $\Lambda$ be a diffuse locally finite Borel measure on $X$, so that $\Lambda(\{x\})=0$ for each $x\in X$ and $\Lambda(A)<\infty$ for every bounded Borel set $A$. If

$$\Pr\{N(A)=0\}=e^{-\Lambda(A)}\qquad\text{for every bounded Borel set }A\subseteq X,$$

then $N$ is a Poisson process with intensity $\Lambda$.

## Expansion

**Source gap.** As cited, Last and Penrose require the exponential void formula on all Borel sets in Theorem 6.10 (not read; unverified). The characterization using only bounded sets has not been verified in the other references.

Record the σ-finiteness of a locally finite intensity and local finiteness of the comparison Poisson random measure. Specify its void probabilities on bounded Borel sets, including those of intensity zero.

## Depends on

- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Point processes and the count σ-algebra](point-process.md)
- [Locally finite point processes](locally-finite-point-process.md)
- [Simple point processes](simple-point-process.md)
- [σ-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Proof depends on

- [Existence of a Poisson random measure](poisson-random-measure-existence.md)
- [Simplicity of a Poisson random measure](poisson-random-measure-simplicity.md)
- [Poisson probability](../../central-limit-theorems/chen-stein-poisson-approximation/poisson-prob.md)
- [Rényi’s theorem for bounded Borel void tests](renyi-bounded-borel-sets.md)

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, authors’ version of 21 August 2017, §6.3, Theorem 6.10, (6.6), p. 50 (all Borel tests); Definitions 2.11 and 2.13 and the paragraph after Definition 2.11, p. 16 (local finiteness and σ-finiteness); Definition 3.1, p. 19, and (1.4), p. 1 (Poisson counts) (not read; unverified). The characterization by bounded tests is derived here.
- D. J. Daley and D. Vere-Jones, An Introduction to the Theory of Point Processes, Volume II: General Theory and Structure, 2nd ed., Springer (2008), Chapter 9, Theorem 9.2.XII, <https://doi.org/10.1007/978-0-387-49835-5> (not read; unverified).
- O. Kallenberg, Random Measures, Theory and Applications, Springer (2017), Chapter 3, <https://doi.org/10.1007/978-3-319-41598-7> (not read; unverified).
