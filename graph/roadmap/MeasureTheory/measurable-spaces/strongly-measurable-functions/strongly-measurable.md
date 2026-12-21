# Strongly measurable function

Let $\alpha$ be a measurable space and $\beta$ a topological space. A function $f : \alpha \to \beta$ is strongly
measurable if it is the pointwise limit of a sequence of simple functions: there are functions
$f_0, f_1, f_2, \ldots : \alpha \to \beta$, each taking finitely many values with a measurable preimage of every
point, such that $f_n(x) \to f(x)$ for every $x \in \alpha$.

## Sources

- [Mathlib, `MeasureTheory.StronglyMeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean#L63-L66).
