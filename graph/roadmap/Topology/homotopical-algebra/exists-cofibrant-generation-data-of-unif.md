# Cofibrant generation

Small morphism properties `I` and `J` with uniform relative source smallness give
`CofibrantGenerationData M κ` for a common regular cardinal `κ` when
`I.rlp = trivialFibrations M` and `J.rlp = fibrations M`. In addition to the model
category structure, this uses local smallness and coproducts of the working size.
Iterations of shape `κ.ord.ToType` for every regular `κ` need not be assumed: finite
colimits and coproducts of the working size give all colimits of that size, hence these
iterations. The resulting data store the original `I` and `J`.
