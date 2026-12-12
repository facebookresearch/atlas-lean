# A probability measure composed with a Markov kernel

For a probability measure $\mu$ on $X$
and a Markov kernel $\kappa$ from $X$ to $Y$, `μ.bind κ` is the probability measure
$B \mapsto \int \kappa(x)(B)\, d\mu(x)$ on $Y$.

## Sources

- introduced here, for the measure $\mu\kappa$ of a measure $\mu$ and a Markov kernel $\kappa$, which Mathlib defines as `MeasureTheory.Measure.bind` for measures.
