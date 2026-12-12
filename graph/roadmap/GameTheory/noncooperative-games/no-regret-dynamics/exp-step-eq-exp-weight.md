# The exponential fitness step is exponential reweighting by the scaled fitness

For every
fitness function `f`, step `η` and state `p`,
`expStep f η p = MathlibExt.GameTheory.OptimisticHedge.expWeight p (fun i => η * f p i)`.
