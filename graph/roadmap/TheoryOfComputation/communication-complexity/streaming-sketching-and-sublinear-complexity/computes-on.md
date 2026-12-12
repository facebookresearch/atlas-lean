# A protocol computes a promise function

`ComputesOn p f D` holds when the output
of `p` on every promise pair `(x, y) ∈ D` is `f x y`; outside `D` anything may happen.
This is the promise analogue of `Protocol.Computes`. The total-function case is
`D = Set.univ`.
