# Vector space of scalar measures

For a σ-algebra $\mathcal S$ on $X$ and $\mathbb F\in\{\mathbb R,\mathbb C\}$, write $M_{\mathbb F}(\mathcal S)$ for the vector space of all $\mathbb F$-valued measures on $(X,\mathcal S)$. Its operations are pointwise: for $E\in\mathcal S$, $a\in\mathbb F$ and $\nu,\eta\in M_{\mathbb F}(\mathcal S)$,

$$(\nu+\eta)(E)=\nu(E)+\eta(E),\qquad (a\nu)(E)=a\nu(E).$$

## Depends on

- [Vector measures, including real and complex measures](scalar-measure.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Sources

- The mathlib Community, [pointwise scalar action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Basic.lean#L232-L245), [pointwise addition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Basic.lean#L280-L292), and the [module structure for vector measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Basic.lean#L360-L364). The real- and complex-valued cases are the specializations used here.
- Richard F. Bass, [*Real Analysis for Graduate Students*](https://draft-r-bass-scholar.media.uconn.edu/wp-content/uploads/sites/3926/2024/12/real-analysis-for-graduate-students_version-50_accessible.pdf), version 5.0 (2024), §12.1, Definition 12.1, p. 103 (signed measures, restricted here to finite real values), and §13.4, Exercise 13.3, p. 116 (definition of a complex measure). The vector-space operations are credited above, not to the exercise.
- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
