# The geometric law counting failures before success

Let $p∈[0,1]$. For $p>0$ the geometric measure on the natural numbers assigns mass $(1-p)^n p$ to $n$, with the first possible value $n=0$. Mathlib defines the measure at $p=0$ separately as unit mass at zero.

## Idea

Here zero means success on the first trial, not a waiting time of zero trials. The special definition at zero success probability is a convention, not the law of a finite waiting time in that experiment.

## Statements

- [A geometric measure on the number of failures](a-geometric-measure-on-the-number-of-failures.md) (`ProbabilityTheory.geometricMeasure`)
- [Geometric mixture formula](geometric-mixture-formula.md)
