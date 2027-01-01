# From bounded void tests to all Borel sets

Let $X$ be a complete separable metric space and let $N,N'$ be simple locally finite point processes on $X$. For a Borel set $A$ write $v_N(A)=\Pr\{N(A)=0\}$ and define $v_{N'}$ likewise.

The reduction to verify between the bounded tests attributed to Daley and Vere-Jones (not read; unverified) and the all-Borel tests attributed to Last and Penrose is the following.

$$\bigl(\forall B\text{ bounded Borel},\ v_N(B)=v_{N'}(B)\bigr)\quad\Longrightarrow\quad\bigl(\forall A\text{ Borel},\ v_N(A)=v_{N'}(A)\bigr).$$

## Expansion

**Source gap.** As cited, the references cover the two test families and the measure and limit facts separately, not the implication between the tests (not read; unverified).

Specify the bounded exhaustion of each Borel set, including the case of an empty space. Verify the countable intersection identity for the void events and the corresponding probability limit.

## Depends on

- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Point processes and the count σ-algebra](point-process.md)
- [Locally finite point processes](locally-finite-point-process.md)
- [Simple point processes](simple-point-process.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Monotonicity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Continuity from above of a finite measure, real-valued form](../../correlation-inequalities/harris-fkg-bk/harris-inequality/ih-tendsto-measure-real-i-inter.md)

## Sources

- D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes, Volume II: General Theory and Structure*, 2nd ed., Springer (2008), Chapter 9, Theorem 9.2.XII, <https://doi.org/10.1007/978-0-387-49835-5> (not read; unverified).
- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, authors’ version of 21 August 2017, Definition 2.11 and the paragraph following it, p. 16 (bounded sets and exhaustion by balls); Theorem 6.11, (6.7), p. 50 (all Borel tests); Exercise 6.7, p. 57 (bounded Borel void events) (not read; unverified). The implication between the two test conditions is derived here.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [cover by balls of integer radii](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L412-L413), [criterion for a countable union to be null](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/Basic.lean#L115-L118), [continuity from above](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Continuity.lean#L222-L229) and [uniqueness of limits of pointwise equal functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Hausdorff.lean#L196-L198).
