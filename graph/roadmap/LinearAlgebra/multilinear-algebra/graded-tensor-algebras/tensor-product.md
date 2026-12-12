# Tensor Product

The Koszul tensor product of super-Weil algebras `W` on `A` and `W'` on `B` over a field `k`,
for supplied gradings of the parity eigenspaces of `W` and `W'`. Its carrier is the graded tensor
product `W.super.parity.parityPiece ᵍ⊗[k] W'.super.parity.parityPiece`, with the factorwise
parity of `GradedTensorProduct.superCommAlgebra`; its augmentation sends `a ⊗ b` to
`W.augmentation a * W'.augmentation b`; and its order is `W.order + W'.order`.
