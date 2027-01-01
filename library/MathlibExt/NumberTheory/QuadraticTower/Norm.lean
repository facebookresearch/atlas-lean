/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Bounds
public import MathlibExt.NumberTheory.QuadraticTower.Detection

/-!
# A norm criterion for totally real, unramified quadratic extensions
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise

section

variable {A : Type*} [CommGroup A] {N V U C : Subgroup A}

private theorem force_equality (hn : N ≤ V) (hv : V ≤ U) (hc : squares U ≤ N)
    (hd : C ⊓ U ≤ squares U) (hsc : squares U ≤ C) (t d : ℕ) (hi : 2 * N.relIndex U = 2 ^ t)
    (hs : (squares U).relIndex U * 2 = 2 ^ d) (hb : C.relIndex V * 2 ^ t ≤ 2 ^ d) :
    N = V := by
  have ht : N.relIndex U ≠ 0 := by
    have : 0 < 2 ^ t := by positivity
    omega
  have hv' : V.relIndex U ≠ 0 := mt (Subgroup.relIndex_eq_zero_of_le_left hn) ht
  have hs' : (squares U).relIndex U ≠ 0 := by
    have : 0 < 2 ^ d := by positivity
    omega
  have hdet : C ⊓ V ≤ squares U := (inf_le_inf_left C hv).trans hd
  have hrel : (squares U).relIndex V ≤ C.relIndex V := by
    have ha : C ⊓ V = squares U := le_antisymm hdet (le_inf hsc (hc.trans hn))
    rw [← Subgroup.inf_relIndex_right C V, ha]
  have hsu := Subgroup.relIndex_mul_relIndex _ _ _ (hc.trans hn) hv
  have hnu := Subgroup.relIndex_mul_relIndex _ _ _ hn hv
  have hpos : 0 < (squares U).relIndex V := by
    apply Nat.pos_of_ne_zero
    exact mt (Subgroup.relIndex_eq_zero_of_le_right hv) hs'
  have hle : N.relIndex U ≤ V.relIndex U := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (squares U).relIndex V * 2 by positivity)
    have hle := (Nat.mul_le_mul_right (2 ^ t) hrel).trans hb
    rw [← hi, ← hs, ← hsu] at hle
    rwa [mul_assoc, mul_right_comm _ 2 (V.relIndex U)]
  exact eq_of_index_le hn (mt (Subgroup.relIndex_eq_zero_of_le_right hv) ht)
    (Nat.le_of_mul_le_mul_right (by rw [hnu, one_mul]; exact hle) (Nat.pos_of_ne_zero hv'))

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

open Classical in
private theorem square_lower [IsTotallyReal K] {S J : Finset (PrimeAt K)} (hj : Disjoint S J)
    (hJ : #J + 1 = finrank ℚ K + #S) :
    (squares (SU (S ∪ J))).relIndex (SU (S ∪ J)) * 2 = 2 ^ (2 * (finrank ℚ K + #S)) := by
  rw [sqIndex_SU, ← pow_succ, card_union_of_disjoint hj]
  congr 1
  omega

private theorem square_box {S : Finset (PrimeAt K)} {U : Subgroup Kˣ} :
    squares U ≤ PosAll K ⊓ tests locSq S := by
  rintro _ ⟨x, _, rfl⟩
  refine ⟨fun φ => ?_, fun v _ => sq_loc v x⟩
  change 0 < φ ((x : K) ^ 2)
  rw [map_pow]
  exact sq_pos_of_ne_zero ((map_ne_zero_iff _ φ.injective).mpr x.ne_zero)

variable [IsGalois K L] {σ : Gal(L/K)}

namespace Quad

variable (h : Quad σ)
include h

private theorem radical : ∃ (a : Kˣ) (z : Lˣ), a ∉ squares ⊤ ∧ z ^ 2 = incl K L a := by
  obtain ⟨y, hy⟩ : ∃ y : L, σ y ≠ y := by
    by_contra! hf
    exact h.ne (AlgEquiv.ext hf)
  let z := _root_.Units.mk0 (σ y - y) (sub_ne_zero.mpr hy)
  have hf : act σ z = -z := by
    apply _root_.Units.ext
    change σ (σ y - y) = -(σ y - y)
    rw [map_sub, ← AlgEquiv.mul_apply, h.mul_self, AlgEquiv.one_apply, neg_sub]
  obtain ⟨a, ha⟩ := h.fixed (x := z ^ 2) (by rw [map_pow, hf, neg_sq])
  refine ⟨a, z, ?_, ha.symm⟩
  rintro ⟨x, _, rfl⟩
  change incl K L (x ^ 2) = z ^ 2 at ha
  rw [map_pow] at ha
  have he := congrArg _root_.Units.val ha
  rw [_root_.Units.val_pow_eq_pow_val, _root_.Units.val_pow_eq_pow_val] at he
  have ht : act σ z = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
    · rw [← show incl K L x = z from _root_.Units.ext e, act_incl]
    · have hh : incl K L x = -z := _root_.Units.ext e
      have hfix : z = incl K L (-x) := by
        apply _root_.Units.ext
        change (z : L) = algebraMap K L (-(x : K))
        rw [map_neg, show algebraMap K L (x : K) = -(z : L) from e, neg_neg]
      rw [hfix, act_incl]
  rw [ht] at hf
  exact neg_ne_self.mpr z.ne_zero (congrArg _root_.Units.val hf.symm)

omit [IsGalois K L] h in
private theorem singles_subset {S J : Finset (PrimeAt K)} [DecidableEq (PrimeAt K)]
    (hs : ∀ v ∈ J, #(fibre L v) = 2) : singlePrimes L (S ∪ J) ⊆ S := by
  intro v hv
  obtain ⟨hv, he⟩ := mem_filter.mp hv
  exact (mem_union.mp hv).resolve_right fun h' => (by decide : (1 : ℕ) ≠ 2)
      (he.symm.trans (hs v h'))

private theorem squares_norm (S : Finset (PrimeAt K)) :
    squares (SU S) ≤ (SU (above L S)).map (nm K L) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨incl K L x, (incl_mem_SU _).mpr hx, h.nm_incl x⟩

private theorem norm_even_subgroup (S : Finset (PrimeAt K)) (he : ∀ w : PrimeAt L, ram K w = 1) :
    (SU (above L S)).map (nm K L) ≤ tests evenAt (singlePrimes L S) ⊓ SU S := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun v hv => ?_, h.nm_mem hx⟩
  obtain ⟨w, rfl⟩ := exists_fibre L v
  exact h.ord_nm_even (mem_filter.mp hv).2 (he w) x

open Classical in
private theorem norm_eq [IsTotallyReal K] [IsTotallyReal L] (hk : DyadicSplit K)
    (he : ∀ w : PrimeAt L, ram K w = 1)
    (hs : ∀ v : PrimeAt K, Dyadic v → #(fibre L v) = 2)
    {S J : Finset (PrimeAt K)} (hS : Large S) (hd : ∀ v : PrimeAt K, Dyadic v → v ∈ S)
    {a : Kˣ} (haS : a ∈ SU S) (ha : a ∉ squares ⊤) {z : Lˣ} (hz : z ^ 2 = incl K L a)
    (hj : Disjoint S J) (hsp : ∀ v ∈ J, #(fibre L v) = 2)
    (hJ : #J + 1 = finrank ℚ K + #S) (ht : (tests locSq J).relIndex (SU S) = 2 ^ #J) :
    (SU (above L (S ∪ J))).map (nm K L) = tests evenAt (singlePrimes L (S ∪ J)) ⊓ SU (S ∪ J) := by
  have hsub : S ⊆ S ∪ J := fun _ h' => mem_union_left J h'
  let I := singlePrimes L (S ∪ J)
  have ho : ∀ v ∈ I, ¬Dyadic v := fun v hv hd' =>
    (by decide : (1 : ℕ) ≠ 2) ((mem_filter.mp hv).2.symm.trans (hs v hd'))
  have hi : I ⊆ S := singles_subset (S := S) hsp
  refine force_equality (C := PosAll K ⊓ tests locSq S) (h.norm_even_subgroup _ he)
    inf_le_right (h.squares_norm _) ?_ square_box (#I) (2 * (finrank ℚ K + #S))
    (h.norm_index (hS.mono hsub) (fun w _ => he w) a (su_mono hsub haS) ha z hz)
    (square_lower hj hJ) (global_bound hk hi ho inf_le_left)
  exact fun _ hx => detect_square hS hd hj ht hx.2 hx.1.1 hx.1.2

theorem norm_of_even [IsTotallyReal K] [IsTotallyReal L] (hk : DyadicSplit K)
    (he : ∀ w : PrimeAt L, ram K w = 1)
    (hs : ∀ v : PrimeAt K, Dyadic v → #(fibre L v) = 2)
    (x : Kˣ) (hx : ∀ v : PrimeAt K, #(fibre L v) = 1 → 2 ∣ ord v x) :
    ∃ y : Lˣ, nm K L y = x := by
  classical
  obtain ⟨a, z, ha, hz⟩ := h.radical
  obtain ⟨S₀, hS₀⟩ := exists_large K
  let S := S₀ ∪ dyadics K ∪ (finite_ord x).toFinset ∪ (finite_ord a).toFinset
  have hS : Large S := hS₀.mono (by intro v hv; simp [S, hv])
  have hd : ∀ v : PrimeAt K, Dyadic v → v ∈ S := by
    intro v hv; simp [S, dyadic_iff, hv]
  have hmem (y : Kˣ) (hy : (finite_ord y).toFinset ⊆ S) : y ∈ SU S := by
    refine mem_SU_iff.mpr fun v hv => ?_
    exact not_not.mp fun h' => hv (hy ((finite_ord y).mem_toFinset.mpr h'))
  have haS := hmem a (by intro v hv; exact mem_union_right _ hv)
  have hxS := hmem x (by intro v hv; exact mem_union_left _ (mem_union_right _ hv))
  have hpos := finrank_pos (R := ℚ) (M := K)
  obtain ⟨J, hj, hsp, hc, ht⟩ := aux_primes h hd haS ha hz (finrank ℚ K + #S - 1) (by omega)
  have hnx : x ∈ (SU (above L (S ∪ J))).map (nm K L) := by
    rw [h.norm_eq hk he hs hS hd haS ha hz hj hsp (by omega) ht]
    exact ⟨fun v hv => hx v (mem_filter.mp hv).2, su_mono subset_union_left hxS⟩
  obtain ⟨y, _, hy⟩ := hnx
  exact ⟨y, hy⟩

end Quad

end NumberField.QuadraticTower.Internal
