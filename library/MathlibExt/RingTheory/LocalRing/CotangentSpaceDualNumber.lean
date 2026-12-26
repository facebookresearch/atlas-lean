/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.CotangentSpaceKaehler
public import Mathlib.Algebra.DualNumber

/-!
# Tangent vectors of a local algebra as dual-number points

Let `R` be a local `k`-algebra whose residue field is `k`. The `k`-linear forms on the cotangent
space `𝔪/𝔪²` of `R` correspond to the `k`-algebra maps `φ : R → k[ε]`: a form `f` gives
`r ↦ c(r) + f[r - c(r)] ε`, where `c(r) ∈ k` lifts the residue of `r`, and `φ` gives `[m] ↦` the
`ε`-coefficient of `φ m`. Every such `φ` maps `𝔪` into `εk`, since the kernel of its constant term
`R → k` is a maximal ideal.

## Main results

* `IsLocalRing.CotangentSpaceDualNumber.fst_eq_zero_of_mem`.
* `IsLocalRing.CotangentSpaceDualNumber.fst_eq_lift`.
* `IsLocalRing.dualCotangentSpaceEquivAlgHomDualNumber`, with the formulas
  `IsLocalRing.dualCotangentSpaceEquivAlgHomDualNumber_apply_fst`,
  `IsLocalRing.dualCotangentSpaceEquivAlgHomDualNumber_apply_snd` and
  `IsLocalRing.dualCotangentSpaceEquivAlgHomDualNumber_symm_apply_toCotangent`.

Reference: the Stacks project, version of 14 July 2026 (commit `4ac4815`), Tag 0B2D (the algebra
step of its proof, for a local ring with residue field `k`).
-/

public noncomputable section

namespace IsLocalRing

open TrivSqZeroExt CotangentSpaceKaehler

variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]

namespace CotangentSpaceDualNumber

variable (hres : Function.Surjective (algebraMap k (ResidueField R)))

include hres in
-- On `𝔪/𝔪²`, an element of `R` acts as its residue `c(r) ∈ k`.
private lemma smul_eq_lift_smul (r : R) (v : CotangentSpace R) : r • v = lift hres r • v := by
  obtain ⟨n, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
  rw [← algebraMap_smul R (lift hres r), ← sub_eq_zero, ← sub_smul, ← map_smul,
    Ideal.toCotangent_eq_zero, Submodule.coe_smul, smul_eq_mul, pow_two]
  exact Ideal.mul_mem_mul (sub_lift_mem hres r) n.property

-- The dual-number point `r ↦ c(r) + f[r - c(r)] ε` of a form `f` on `𝔪/𝔪²`.
private def toAlgHom (f : Module.Dual k (CotangentSpace R)) : R →ₐ[k] DualNumber k where
  toFun r := inl (lift hres r) + inr (f (derivation hres r))
  map_one' := by
    rw [map_one, Derivation.map_one_eq_zero, map_zero, inr_zero, add_zero, inl_one]
  map_mul' r s := by
    rw [Derivation.leibniz, smul_eq_lift_smul hres r, smul_eq_lift_smul hres s, map_add,
      map_smul, map_smul, map_mul]
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr,
        add_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
  map_zero' := by
    rw [map_zero, map_zero, map_zero, inl_zero, inr_zero, add_zero]
  map_add' r s := by
    rw [map_add, map_add, map_add, inl_add, inr_add]
    abel
  commutes' c := by
    rw [AlgHom.commutes, Algebra.algebraMap_self_apply, Derivation.map_algebraMap, map_zero,
      inr_zero, add_zero]
    rfl

private lemma fst_toAlgHom (f : Module.Dual k (CotangentSpace R)) (r : R) :
    (toAlgHom hres f r).fst = lift hres r := by
  simp [toAlgHom]

private lemma snd_toAlgHom (f : Module.Dual k (CotangentSpace R)) (r : R) :
    (toAlgHom hres f r).snd = f (derivation hres r) := by
  simp [toAlgHom]

/-- For a local `k`-algebra `R`, every `k`-algebra map `φ : R → k[ε]` to the dual numbers maps
the maximal ideal `𝔪` into `εk`: the constant term of `φ m` is `0` for every `m ∈ 𝔪`. -/
theorem fst_eq_zero_of_mem (φ : R →ₐ[k] DualNumber k) {m : R} (hm : m ∈ maximalIdeal R) :
    (φ m).fst = 0 := by
  let ψ : R →ₐ[k] k := (fstHom k k k).comp φ
  -- The constant term of `φ` is a surjection `R → k`, so its kernel is a maximal ideal,
  -- hence `𝔪`.
  have hsurj : Function.Surjective ψ := fun c => ⟨algebraMap k R c, by simp [ψ]⟩
  have hker : RingHom.ker ψ.toRingHom = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ψ.toRingHom hsurj)
  have hmem : m ∈ RingHom.ker ψ.toRingHom := hker ▸ hm
  exact (RingHom.mem_ker).1 hmem

/-- Let `R` be a local `k`-algebra whose residue field is `k`. Every `k`-algebra map
`φ : R → k[ε]` has constant term `c(r)` at `r ∈ R`, the scalar in `k` with the same residue as
`r`. -/
theorem fst_eq_lift (φ : R →ₐ[k] DualNumber k) (r : R) : (φ r).fst = lift hres r := by
  have h := fst_eq_zero_of_mem φ (sub_lift_mem hres r)
  rw [map_sub, fst_sub, AlgHom.commutes, sub_eq_zero] at h
  exact h

-- The `R`-linear map `𝔪 → κ`, `m ↦` the `ε`-coefficient of `φ m`.
private def sndLinear (φ : R →ₐ[k] DualNumber k) : maximalIdeal R →ₗ[R] ResidueField R where
  toFun m := algebraMap k _ (φ m).snd
  map_add' m n := by simp
  map_smul' r m := by
    rw [Submodule.coe_smul, smul_eq_mul, map_mul, snd_mul, fst_eq_lift hres φ,
      fst_eq_zero_of_mem φ m.property, smul_eq_mul, MulOpposite.op_zero, zero_smul, add_zero,
      map_mul, algebraMap_lift]
    rfl

-- The form `[m] ↦` the `ε`-coefficient of `φ m` on `𝔪/𝔪²`.
private def toDual (φ : R →ₐ[k] DualNumber k) : Module.Dual k (CotangentSpace R) :=
  (LinearEquiv.ofBijective (Algebra.linearMap k (ResidueField R))
      ⟨(algebraMap k (ResidueField R)).injective, hres⟩).symm.toLinearMap ∘ₗ
    ((maximalIdeal R • ⊤ : Submodule R (maximalIdeal R)).liftQ (sndLinear hres φ) (by
      refine Submodule.smul_le.2 fun a ha n _ => ?_
      change algebraMap k _ (φ (a • n : maximalIdeal R)).snd = 0
      rw [Submodule.coe_smul, smul_eq_mul, map_mul, snd_mul, fst_eq_zero_of_mem φ ha,
        fst_eq_zero_of_mem φ n.property, zero_smul, MulOpposite.op_zero, zero_smul, add_zero,
        map_zero])).restrictScalars k

private lemma toDual_toCotangent (φ : R →ₐ[k] DualNumber k) (m : maximalIdeal R) :
    toDual hres φ ((maximalIdeal R).toCotangent m) = (φ m).snd := by
  change (LinearEquiv.ofBijective (Algebra.linearMap k (ResidueField R))
      ⟨(algebraMap k (ResidueField R)).injective, hres⟩).symm
    (algebraMap k (ResidueField R) (φ m).snd) = _
  rw [LinearEquiv.symm_apply_eq]
  rfl

end CotangentSpaceDualNumber

open CotangentSpaceDualNumber in
/-- Let `R` be a local `k`-algebra whose residue field is `k`. The `k`-linear forms on the
cotangent space `𝔪/𝔪²` of `R` correspond bijectively to the `k`-algebra maps `R → k[ε]` to the dual
numbers: a form `f` gives the map `r ↦ c(r) + f([r - c(r)]) ε`, where `c(r) ∈ k` has the same
residue as `r`, and a map `φ` gives the form `[m] ↦` the `ε`-coefficient of `φ m`.

This adapts the local step of the proof of Tag 0B2D in the Stacks project (version of 14 July 2026,
commit `4ac4815`), which reads: "Let `(A, 𝔪, κ)` be a local ring over a field `k`. … any
`A`-linear map `ξ : Ω_{A/k} → κ` comes from a unique `k`-algebra map `φ : A → κ[ε]` agreeing with
the canonical map `c : A → κ` modulo `ε`." Here `κ = k`, and every `k`-algebra map `R → k[ε]`
qualifies, since the reduction is automatic (`fst_eq_zero_of_mem`). -/
def dualCotangentSpaceEquivAlgHomDualNumber
    (hres : Function.Surjective (algebraMap k (ResidueField R))) :
    Module.Dual k (CotangentSpace R) ≃ (R →ₐ[k] DualNumber k) where
  toFun f := toAlgHom hres f
  invFun φ := toDual hres φ
  left_inv f := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨m, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    rw [toDual_toCotangent, snd_toAlgHom, derivation_of_mem]
  right_inv φ := by
    refine AlgHom.ext fun r => ?_
    ext
    · rw [fst_toAlgHom, fst_eq_lift hres φ]
    · rw [snd_toAlgHom]
      change toDual hres φ ((maximalIdeal R).toCotangent ⟨_, sub_lift_mem hres r⟩) = _
      rw [toDual_toCotangent, map_sub, snd_sub, AlgHom.commutes, algebraMap_eq_inl, snd_inl,
        sub_zero]

open CotangentSpaceDualNumber in
/-- Let `R` be a local `k`-algebra whose residue field is `k`. The dual-number point of a form
`f` on `𝔪/𝔪²` has constant term `c(r)` at `r ∈ R`, the scalar in `k` with the same residue as
`r`. -/
@[simp]
theorem dualCotangentSpaceEquivAlgHomDualNumber_apply_fst
    (hres : Function.Surjective (algebraMap k (ResidueField R)))
    (f : Module.Dual k (CotangentSpace R)) (r : R) :
    (dualCotangentSpaceEquivAlgHomDualNumber hres f r).fst = lift hres r :=
  fst_toAlgHom hres f r

open CotangentSpaceDualNumber in
/-- Let `R` be a local `k`-algebra whose residue field is `k`. The dual-number point of a form
`f` on `𝔪/𝔪²` has `ε`-coefficient `f([m])` at `m ∈ 𝔪`. -/
@[simp]
theorem dualCotangentSpaceEquivAlgHomDualNumber_apply_snd
    (hres : Function.Surjective (algebraMap k (ResidueField R)))
    (f : Module.Dual k (CotangentSpace R)) (m : maximalIdeal R) :
    (dualCotangentSpaceEquivAlgHomDualNumber hres f m).snd =
      f ((maximalIdeal R).toCotangent m) := by
  change (toAlgHom hres f m).snd = _
  rw [snd_toAlgHom, derivation_of_mem]

open CotangentSpaceDualNumber in
/-- Let `R` be a local `k`-algebra whose residue field is `k`. The form on `𝔪/𝔪²` of a
`k`-algebra map `φ : R → k[ε]` takes the class of `m ∈ 𝔪` to the `ε`-coefficient of `φ m`. -/
@[simp]
theorem dualCotangentSpaceEquivAlgHomDualNumber_symm_apply_toCotangent
    (hres : Function.Surjective (algebraMap k (ResidueField R)))
    (φ : R →ₐ[k] DualNumber k) (m : maximalIdeal R) :
    (dualCotangentSpaceEquivAlgHomDualNumber hres).symm φ ((maximalIdeal R).toCotangent m) =
      (φ m).snd :=
  toDual_toCotangent hres φ m

end IsLocalRing
