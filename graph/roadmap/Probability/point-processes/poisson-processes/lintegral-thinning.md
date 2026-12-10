# Expected number of points of a thinning

Let `N` be a counting process and `B` marks, with
`N t` and every `B i` almost everywhere measurable, such that `P {B i = true} = p` and `B i` is
independent of `N t` for every `i`. Then the lower integral of the thinning
`PoissonProcess.thinning N B t`, which keeps the `i`-th point of `N` in `[0, t]` iff `B i`, is `p`
times that of `N t`: for a probability measure `P`, `E[thinning N B t] = p E[N t]`.
