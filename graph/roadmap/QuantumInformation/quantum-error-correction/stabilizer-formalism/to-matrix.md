# Matrix of an element

`toMatrix ⟨k, x, z⟩ = i ^ k • X^x Z^z`, where `X^x Z^z` is
`Cslib.CodingTheory.CSS.pauli x z`, sending `|v⟩` to `(-1)^(z · v) |v + x⟩`, and `i ^ k` is
`Complex.I ^ k.val`.
