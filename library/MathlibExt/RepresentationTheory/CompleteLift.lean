/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.SquareZeroLift
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Lifting a representation of order prime to the residue characteristic over a complete ring

* `MetaMathlibExt.CompleteLift.exists_lift_of_isAdicComplete`: for a finite group `H` whose order
  is invertible in a commutative ring `A` that is `𝔪`-adically complete and separated, every
  homomorphism `H →* GL n (A ⧸ 𝔪)` lifts to `H →* GL n A`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §8.6, p. 526.
-/

@[expose] public section

set_option autoImplicit false

open Matrix MetaMathlibExt.SquareZeroLift

namespace MetaMathlibExt.CompleteLift

variable {n : Type*} [Fintype n] [DecidableEq n]

-- Lifting along a surjective ring map whose kernel has square zero.
theorem exists_lift_of_surjective {B C : Type*} [CommRing B] [CommRing C] (π : B →+* C)
    (hπ : Function.Surjective π) (hker : RingHom.ker π * RingHom.ker π = ⊥) {H : Type*} [Group H]
    [Fintype H] (hH : IsUnit ((Fintype.card H : ℕ) : B)) (ρ : H →* GL n C) :
    ∃ ρ' : H →* GL n B, (GeneralLinearGroup.map (n := n) π).comp ρ' = ρ := by
  set e := RingHom.quotientKerEquivOfSurjective hπ
  obtain ⟨ρ', hρ'⟩ := exists_lift_of_sq_eq_bot (by rw [pow_two]; exact hker)
    (by rwa [Nat.card_eq_fintype_card])
    ((GeneralLinearGroup.map (n := n) (e.symm : C →+* B ⧸ RingHom.ker π)).comp ρ)
  refine ⟨ρ', ?_⟩
  ext x i j
  have h := congrArg (fun φ : H →* GL n (B ⧸ RingHom.ker π) ↦
    ((φ x : GL n (B ⧸ RingHom.ker π)) : Matrix n n (B ⧸ RingHom.ker π)) i j) hρ'
  simp only [MonoidHom.comp_apply, GeneralLinearGroup.map_apply] at h ⊢
  have h2 := congrArg e h
  have h3 : e ((e.symm : C →+* B ⧸ RingHom.ker π) (((ρ x : GL n C) : Matrix n n C) i j)) =
      ((ρ x : GL n C) : Matrix n n C) i j := e.apply_symm_apply _
  rw [h3] at h2
  rw [← h2]
  rfl

variable {A : Type*} [CommRing A]

-- Membership in `I ^ m • ⊤` for the module `A` itself.
theorem mem_pow_smul_top {I : Ideal A} {m : ℕ} {x : A} :
    x ∈ I ^ m • (⊤ : Submodule A A) ↔ x ∈ I ^ m := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

/-- **Lifting a representation of order prime to the residue characteristic over a complete
ring.** Let `H` be a finite group, `A` a commutative ring in which `|H|` is invertible, and `𝔪` an
ideal of `A` for which `A` is `𝔪`-adically complete and separated. Every homomorphism
`ρ : H →* GL n (A ⧸ 𝔪)` lifts to a homomorphism `ρ' : H →* GL n A` whose reduction modulo `𝔪`
is `ρ`.

Deligne and Serre, *Formes modulaires de poids 1*, §8.6, p. 526 ("par un argument standard"). -/
theorem exists_lift_of_isAdicComplete (𝔪 : Ideal A) [IsAdicComplete 𝔪 A] {H : Type*} [Group H]
    [Fintype H] (hH : IsUnit ((Fintype.card H : ℕ) : A)) (ρ : H →* GL n (A ⧸ 𝔪)) :
    ∃ ρ' : H →* GL n A, (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk 𝔪)).comp ρ' = ρ := by
  -- the reductions `A ⧸ 𝔪 ^ (m + 2) → A ⧸ 𝔪 ^ (m + 1)`
  have hle : ∀ m : ℕ, 𝔪 ^ (m + 2) ≤ 𝔪 ^ (m + 1) := fun m ↦ Ideal.pow_le_pow_right (by omega)
  let π : ∀ m : ℕ, (A ⧸ 𝔪 ^ (m + 2)) →+* (A ⧸ 𝔪 ^ (m + 1)) := fun m ↦ Ideal.Quotient.factor (hle m)
  have hπmk : ∀ m (a : A), π m (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := fun m a ↦
    Ideal.Quotient.factor_mk (hle m) a
  have hker : ∀ m, RingHom.ker (π m) * RingHom.ker (π m) = ⊥ := by
    intro m
    refine le_bot_iff.mp (Ideal.mul_le.mpr fun u hu v hv ↦ ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [RingHom.mem_ker, hπmk, Ideal.Quotient.eq_zero_iff_mem] at hu hv
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (by omega) (pow_add 𝔪 (m + 1) (m + 1) ▸ Ideal.mul_mem_mul hu hv)
  have hHm : ∀ k : ℕ, IsUnit ((Fintype.card H : ℕ) : A ⧸ 𝔪 ^ k) := fun k ↦ by
    simpa using hH.map (Ideal.Quotient.mk (𝔪 ^ k))
  have step : ∀ m (σ : H →* GL n (A ⧸ 𝔪 ^ (m + 1))), ∃ σ' : H →* GL n (A ⧸ 𝔪 ^ (m + 2)),
      (GeneralLinearGroup.map (n := n) (π m)).comp σ' = σ := fun m σ ↦
    exists_lift_of_surjective (π m) (Ideal.Quotient.factor_surjective (hle m)) (hker m)
      (hHm (m + 2)) σ
  choose next hnext using step
  -- the compatible lifts modulo `𝔪 ^ (m + 1)`
  let e0 : (A ⧸ 𝔪) ≃+* (A ⧸ 𝔪 ^ (0 + 1)) := Ideal.quotEquivOfEq (by rw [zero_add, pow_one])
  let seq : ∀ m : ℕ, H →* GL n (A ⧸ 𝔪 ^ (m + 1)) := fun m ↦
    Nat.rec (motive := fun m ↦ H →* GL n (A ⧸ 𝔪 ^ (m + 1)))
      ((GeneralLinearGroup.map (n := n) (e0 : A ⧸ 𝔪 →+* A ⧸ 𝔪 ^ (0 + 1))).comp ρ)
      (fun m σ ↦ next m σ) m
  have hseq : ∀ m, (GeneralLinearGroup.map (n := n) (π m)).comp (seq (m + 1)) = seq m :=
    fun m ↦ hnext m (seq m)
  -- representatives of the entries
  let r : ℕ → H → n → n → A := fun m x i j ↦
    Function.surjInv Ideal.Quotient.mk_surjective
      (((seq m x : GL n (A ⧸ 𝔪 ^ (m + 1))) : Matrix n n (A ⧸ 𝔪 ^ (m + 1))) i j)
  have hr : ∀ m x i j, Ideal.Quotient.mk (𝔪 ^ (m + 1)) (r m x i j) =
      ((seq m x : GL n (A ⧸ 𝔪 ^ (m + 1))) : Matrix n n (A ⧸ 𝔪 ^ (m + 1))) i j := fun m x i j ↦
    Function.surjInv_eq Ideal.Quotient.mk_surjective _
  have hr1 : ∀ m x i j, r (m + 1) x i j - r m x i j ∈ 𝔪 ^ (m + 1) := by
    intro m x i j
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hπmk m, hr, hr]
    have h := congrArg (fun φ : H →* GL n (A ⧸ 𝔪 ^ (m + 1)) ↦
      ((φ x : GL n (A ⧸ 𝔪 ^ (m + 1))) : Matrix n n (A ⧸ 𝔪 ^ (m + 1))) i j) (hseq m)
    simpa only [MonoidHom.comp_apply, GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply,
      map_apply] using h
  have hrk : ∀ m k, m ≤ k → ∀ x i j, r k x i j - r m x i j ∈ 𝔪 ^ (m + 1) := by
    intro m k hmk x i j
    induction k, hmk using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have := Ideal.pow_le_pow_right (by omega : m + 1 ≤ k + 1) (hr1 k x i j)
      simpa using (𝔪 ^ (m + 1)).add_mem this ih
  -- the limits
  have hlim : ∀ x i j, ∃ L : A, ∀ k, r k x i j ≡ L [SMOD 𝔪 ^ k • (⊤ : Submodule A A)] :=
    fun x i j ↦ IsPrecomplete.prec (I := 𝔪) inferInstance fun {m k} hmk ↦ by
      rw [SModEq.sub_mem, mem_pow_smul_top, ← neg_sub, neg_mem_iff]
      exact Ideal.pow_le_pow_right (by omega) (hrk m k hmk x i j)
  choose L hL using hlim
  let M : H → Matrix n n A := fun x ↦ Matrix.of (L x)
  -- `M x` reduces to `seq m x` modulo `𝔪 ^ (m + 1)`
  have hM : ∀ m x, (Ideal.Quotient.mk (𝔪 ^ (m + 1))).mapMatrix (M x) =
      ((seq m x : GL n (A ⧸ 𝔪 ^ (m + 1))) : Matrix n n (A ⧸ 𝔪 ^ (m + 1))) := by
    intro m x
    ext i j
    rw [RingHom.mapMatrix_apply, map_apply, ← hr, Ideal.Quotient.eq]
    change L x i j - r m x i j ∈ _
    have h1 := hL x i j (m + 1)
    rw [SModEq.sub_mem, mem_pow_smul_top] at h1
    have := (𝔪 ^ (m + 1)).sub_mem (hr1 m x i j) h1
    rwa [sub_sub_sub_cancel_left] at this
  -- separatedness
  have hsep : ∀ X Y : Matrix n n A, (∀ m, (Ideal.Quotient.mk (𝔪 ^ (m + 1))).mapMatrix X =
      (Ideal.Quotient.mk (𝔪 ^ (m + 1))).mapMatrix Y) → X = Y := by
    intro X Y h
    ext i j
    rw [← sub_eq_zero]
    refine IsHausdorff.haus (I := 𝔪) inferInstance _ fun k ↦ ?_
    rw [SModEq.sub_mem, sub_zero, mem_pow_smul_top]
    have := congrArg (fun Z ↦ Z i j) (h k)
    simp only [RingHom.mapMatrix_apply, map_apply] at this
    exact Ideal.pow_le_pow_right (by omega) (Ideal.Quotient.eq.mp this)
  have hmul : ∀ x y, M (x * y) = M x * M y := fun x y ↦
    hsep _ _ fun m ↦ by rw [map_mul, hM, hM, hM, map_mul, GeneralLinearGroup.coe_mul]
  have hone : M 1 = 1 := hsep _ _ fun m ↦ by rw [hM, map_one, map_one, GeneralLinearGroup.coe_one]
  let ρ' : H → GL n A := fun x ↦
    ⟨M x, M x⁻¹, by rw [← hmul, mul_inv_cancel, hone], by rw [← hmul, inv_mul_cancel, hone]⟩
  refine ⟨MonoidHom.mk' ρ' fun x y ↦ Units.ext (hmul x y), ?_⟩
  ext x i j
  have h := congrArg (fun Z ↦ Z i j) (hM 0 x)
  simp only [RingHom.mapMatrix_apply, map_apply] at h
  change Ideal.Quotient.mk 𝔪 (M x i j) = _
  apply e0.injective
  rw [show e0 (Ideal.Quotient.mk 𝔪 (M x i j)) = Ideal.Quotient.mk _ (M x i j) from
    Ideal.quotEquivOfEq_mk _ _, h]
  rfl

end MetaMathlibExt.CompleteLift
