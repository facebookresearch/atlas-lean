# Semantic characterization of ZF

An arbitrary structure of the single-binary-relation
language is a model of `ZFTheory` exactly when its relation satisfies extensionality,
pairing, union, power set, inductive-set existence, foundation, and every instance of
separation and partial-function replacement whose formula has all its listed parameters
occurring free. For each such formula, the conditions hold for every parameter assignment.
`φ.Realize` evaluates the formula with the parameter assignment on the left summand and
the distinguished variables on the right.
