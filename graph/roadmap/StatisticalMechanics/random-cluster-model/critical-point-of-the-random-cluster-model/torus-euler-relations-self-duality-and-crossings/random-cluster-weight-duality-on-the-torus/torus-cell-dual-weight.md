# Torus Cell Dual Weight

The dual random-cluster weight of a subgraph `K` of the torus, at the given parameter `p`:
 `p ^ (m - k) * (1 - p) ^ (m - (m - k)) * q ^ F`, where `m` is the number of edges of the torus,
 `k` the number of edges of `K` (`ℕ` subtraction) and `F` the face count `torusCellFaceCount L K`,
 the number of components of the dual cut graph of `K`.
