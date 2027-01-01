# Borel images and preimages of analytic sets

Let $X$ and $Y$ be Polish spaces and let $f : X \to Y$ be Borel-measurable. If $A \subseteq X$ is [analytic](analytic-set.md), then $f(A)$ is analytic. If $B \subseteq Y$ is analytic, then $f^{-1}(B)$ is analytic.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Proposition 7.40 and its proof (book pp. 165–166). The source states this for Borel spaces; this page states it for Polish spaces.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, special cases: `MeasureTheory.AnalyticSet.image_of_continuous`, `MeasureTheory.AnalyticSet.image_of_continuousOn`, `IsOpen.analyticSet_image`, `MeasurableSet.analyticSet_image` and `MeasureTheory.AnalyticSet.preimage`, in `Mathlib.MeasureTheory.Constructions.Polish.Basic`.
