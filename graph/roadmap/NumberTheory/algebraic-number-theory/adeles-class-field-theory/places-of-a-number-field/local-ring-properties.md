# The valuation ring of a number field at a prime, inside `ℂ`

Let `K` be a number field,
`σK : K → ℂ` an embedding and `v` a nonzero prime of `𝓞 K`. The image `localRing σK v ⊆ ℂ` of the
valuation ring of `K` at `v` (the localization of `𝓞 K` at `v`) satisfies:
1. it is a discrete valuation ring;
2. its residue field is finite (it is isomorphic to `𝓞 K ⧸ v` by `resEquiv`);
3. `σK x ∈ localRing σK v` for every `x ∈ 𝓞 K`;
4. for every `x ∈ 𝓞 K`, the image of `x` lies in the maximal ideal exactly when `x ∈ v`.

This is the ring `𝒪` of Deligne–Serre's Théorème 6.7 at a place `λ` of a number field.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §6.6, p. 521 (`𝒪` a discrete valuation ring with finite residue field contained in `ℂ`).
