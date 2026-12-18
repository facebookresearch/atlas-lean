# Student Two Sided PValue

Two-sided Student reference p-value for the null value zero, from an `estimate` with
positive standard error `se` and positive real degrees of freedom `df`. Its value is
`P(|Z / √(U / df)| ≥ |estimate / se|)`, where `Z ~ N(0, 1)` is independent of `U ~ χ²(df)`, the
gamma law with shape `df / 2` and rate `1 / 2`. The degrees of freedom need not be integers;
this is a reference tail and asserts no exact sampling law for the estimate.
