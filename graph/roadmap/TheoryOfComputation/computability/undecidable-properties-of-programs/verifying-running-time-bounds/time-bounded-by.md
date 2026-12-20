# Uniform single-tape time bound

For every word `w` over `Input`, `tm` must halt on
`w.map ι` in at most `t w.length` transitions. The budget uses the original word length;
the letter map preserves that length. An injective `ι` represents inclusion of the input
alphabet into the nonblank tape alphabet. Taking `ι = id` ranges over the whole alphabet.
