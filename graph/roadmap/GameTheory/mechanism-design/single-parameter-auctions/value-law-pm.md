# The value law as a probability measure

`valueLawPM r` is `valueLaw r` as a point of
`ProbabilityMeasure ℝ`, with the weak topology. For an a.e.-measurable price map this is
the distribution of `r(U)/U` at a uniform quantile `U ∈ (0, 1]`. Without that measurability,
`Measure.map` on the nonzero quantile law returns a chosen Dirac mass by convention.
