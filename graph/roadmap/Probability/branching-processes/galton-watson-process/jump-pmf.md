# Jump PMF

The jump law of the population process with rates `Λ` (each individual of a population of
size `n` is replaced by `j` offspring at rate `Λ n j`). From an active population `A` of size
`n` (`IsActive`), the next event replaces an individual `u` drawn uniformly from `A` by `j`
offspring, with `j` drawn independently with probability `Λ n j / ∑ i, Λ n i`: the law is that
of `replace A u j`. Any other population is kept.
