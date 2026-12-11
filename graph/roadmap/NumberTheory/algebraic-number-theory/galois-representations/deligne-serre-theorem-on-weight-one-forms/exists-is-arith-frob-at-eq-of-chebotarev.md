# Frobenius elements fill the image of a finite Galois representation

Let
`G = Gal(ℚ̄/ℚ)`, let `k` be a field, `φ : G → GL_n(k)` a representation that is continuous for
the discrete topology on `k` (its kernel is open), hence with finite image, and `S` a finite set of
natural numbers. Assume the Chebotarev density theorem in the form `ChebotarevFrob`. Then every
element of `φ(G)` is a Frobenius element `F_{φ,p}` for some prime `p ∉ S`: `φ(σ)` for an
arithmetic Frobenius element `σ` at a maximal ideal of `ℤ̄` over `p`. In particular, if the
coefficients of `det(1 - F_{φ,p} T)` (`Matrix.charpolyRev`) lie in a subfield `k₀` of `k` for every
prime `p ∉ S` and every such Frobenius element, then the coefficients of `det(1 - sT)` lie in `k₀`
for every `s ∈ φ(G)`.

The arithmetic Frobenius elements are as in
`ModularForm.exists_galoisRep_trace_det_frob_of_weight_one`: `σ` satisfies `IsArithFrobAt ℤ σ 𝔭`
for a maximal ideal `𝔭` of `ℤ̄`, the integral closure of `ℤ` in `ℚ̄`, over `p`. In the source `φ`
is unramified outside `S`; the proof does not use this, so it is not a hypothesis here.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, (6.12.1), p. 523.
