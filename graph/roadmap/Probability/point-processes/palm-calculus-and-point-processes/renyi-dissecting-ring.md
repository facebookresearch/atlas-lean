# Rényi’s theorem for void tests on a dissecting ring

The following ring version of Rényi’s theorem is attributed to Daley and Vere-Jones and to Kallenberg (not read; unverified).

Let $X$ be a complete separable metric space. Let $N,N'$ be simple locally finite point processes on $X$. For the **dissecting ring** $\mathcal R$ assume that its members are bounded Borel subsets of $X$ and that:

- $\varnothing\in\mathcal R$, and $A\cup B$ and $A\setminus B$ belong to $\mathcal R$ whenever $A,B\in\mathcal R$.
- Every open subset of $X$ is a countable union of members of $\mathcal R$.
- Each bounded subset of $X$ is contained in a finite union of members of $\mathcal R$.

If

$$\Pr\{N(R)=0\}=\Pr\{N'(R)=0\}\qquad\text{for every }R\in\mathcal R,$$

then $N$ and $N'$ have the same law on $\mathbf N(X)$.

## Expansion

**Source gap.** No source below has been checked to establish uniqueness under these three ring conditions. It remains to check which convention for a dissecting ring the two unverified references use.

Isolate the extension of void tests from the ring to bounded Borel sets. Specify the algebra on each ring member and the role of local finiteness for decreasing sequences of sets.

## Depends on

- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Point processes and the count σ-algebra](point-process.md)
- [Locally finite point processes](locally-finite-point-process.md)
- [Simple point processes](simple-point-process.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Monotone class theorem](../../../MeasureTheory/measurable-spaces/monotone-class-theorem/generate-monotone-class-eq.md)
- [Continuity of measures from below and from above](../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [Rényi’s theorem for bounded Borel void tests](renyi-bounded-borel-sets.md)

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, authors’ version of 21 August 2017, Definitions 2.11 and 2.13, p. 16 (local finiteness), Definitions 6.6 and 6.8, p. 49 (simplicity), and Theorem A.2, p. 240 (monotone class theorem) (not read; unverified). The result for the ring specified above is derived here.
- O. Kallenberg, Random Measures, Theory and Applications, Springer (2017), Chapter 3, <https://doi.org/10.1007/978-3-319-41598-7> (not read; unverified).
- D. J. Daley and D. Vere-Jones, An Introduction to the Theory of Point Processes, Volume II: General Theory and Structure, 2nd ed., Springer (2008), Chapter 9, Theorem 9.2.XII, <https://doi.org/10.1007/978-0-387-49835-5> (not read; unverified).
