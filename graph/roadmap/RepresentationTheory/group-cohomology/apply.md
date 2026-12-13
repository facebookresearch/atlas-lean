# The connecting map on cocycles

Let `0 → X₁ → X₂ → X₃ → 0` be a short complex of
topological representations of a locally compact group `G` satisfying `TopRep.ContShortExact`, and
let `j = i + 1`. Let `z` be a continuous homogeneous `i`-cocycle of `X₃`, let `y` be a continuous
homogeneous `i`-cochain of `X₂` whose image under `X₂ → X₃` is the cochain of `z`, and let `x` be a
continuous homogeneous `j`-cocycle of `X₁` whose cochain is sent by `X₁ → X₂` to the differential
of `y`. Then the connecting map `ContinuousCohomology.δ` sends the class of `z` to the class of `x`.
Here a homogeneous cochain of degree `n` is a `G`-invariant element of `C(G, C(G, …, C(G, X)))`
with `n + 1` arguments. In degree two, the inhomogeneous value at `(g, h)` is the homogeneous
value at `(1, g, g * h)`.
