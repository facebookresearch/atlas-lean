/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Relation

/-!
# Totally real unramified 2-extensions with prescribed splitting
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset IntermediateField
open scoped Pointwise IntermediateField

section Normal

variable {K L C : Type} [Field K] [Field L] [Field C] [Algebra K L] [Algebra K C]
  [Algebra L C] [IsScalarTower K L C] [Normal K L] [Normal K C]

omit [Normal K C] in
private theorem invariant_map {a : Lˣ} (ha : Invariant K a) {z : C} (hz : z ^ 2 = algebraMap L C a)
    (g : Gal(C/K)) : g z ∈ L⟮z⟯ := by
  obtain ⟨x, _, hx⟩ := mem_squares.mp (ha (g.restrictNormal L))
  have h₁ : (g.restrictNormal L) a = (x : L) ^ 2 * a :=
    congrArg _root_.Units.val (div_eq_iff_eq_mul.mp hx.symm)
  have h₂ : g z ^ 2 = (algebraMap L C x * z) ^ 2 := by
    rw [← map_pow, mul_pow, hz, ← g.restrictNormal_commutes L, h₁, map_mul, map_pow]
  have hm := L⟮z⟯.mul_mem (L⟮z⟯.algebraMap_mem x) (mem_adjoin_simple_self L z)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₂ with h | h
  · rwa [h]
  · rw [h]; exact neg_mem hm

private theorem normal_adjoin_rad {a : Lˣ} (ha : Invariant K a) {z : C} (hz :
    z ^ 2 = algebraMap L C a) :
    Normal K L⟮z⟯ := by
  change Normal K (IntermediateField.restrictScalars K L⟮z⟯)
  refine normal_iff_forall_map_le'.mpr fun g => ?_
  rintro _ ⟨x, hx, rfl⟩
  change g x ∈ L⟮z⟯
  change x ∈ L⟮z⟯ at hx
  refine IntermediateField.adjoin_induction L (motive := fun x _ => g x ∈ L⟮z⟯) ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (rfl : y = z)
    exact invariant_map ha hz g
  · intro y
    rw [← g.restrictNormal_commutes L]; exact IntermediateField.algebraMap_mem _ _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x _ hx; rw [map_inv₀]; exact inv_mem hx
  · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy

end Normal

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [NumberField K]
  [NumberField L] [NumberField M]

def Good (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset (PrimeAt K)) : Prop :=
  IsTotallyReal L ∧ IsGalois K L ∧ IsPGroup 2 Gal(L/K) ∧ (∀ w : PrimeAt L, ram K w = 1) ∧
    ∀ v ∈ T, Split L v

theorem good_refl [IsTotallyReal K] (T : Finset (PrimeAt K)) : Good K T := by
  have h1 : Subsingleton Gal(K/K) := inferInstance
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro x; exact ⟨0, by simp [Subsingleton.elim x 1]⟩
  · intro w
    rw [ram, ram_eq_card, Subgroup.card_eq_one]
    exact Subsingleton.elim _ _
  · intro v _
    obtain ⟨w, rfl⟩ := exists_fibre K v
    exact (split_iff w).mpr (Subsingleton.elim _ _)

section Extension

variable [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [IsGalois K L] [IsGalois L M] [IsGalois K M]

private theorem split_trans (w : PrimeAt M) (h₁ : Split L (below K w)) (h₂ : Split M (below L w)) :
    Split M (below K w) := by
  rw [← below_below K L, split_iff] at h₁
  rw [split_iff] at h₂ ⊢
  refine eq_bot_iff.mpr fun g hg => ?_
  have he : translate g w = w := HeightOneSpectrum.ext hg
  have h₃ := below_translate_res (M := L) g w
  rw [he] at h₃
  have hres : resAut K L M g ∈ MulAction.stabilizer Gal(L/K) (below L w).asIdeal :=
    congrArg HeightOneSpectrum.asIdeal h₃.symm
  rw [h₁, Subgroup.mem_bot, resAut_ker] at hres
  obtain ⟨u, rfl⟩ := hres
  rw [subAut_stab, h₂, Subgroup.mem_bot] at hg
  rw [hg, map_one]; exact one_mem _

omit [IsGalois K L] in
private theorem good_step {T : Finset (PrimeAt K)} (ht : ∀ v : PrimeAt K, Dyadic v → v ∈ T)
    (hL : Good L T) {a : Lˣ} (hn : a ∉ squares ⊤) (he : ∀ w : PrimeAt L, 2 ∣ ord w a)
    (hp : a ∈ PosAll L) (hl : a ∈ tests locSq (above L T))
    {σ : Gal(M/L)} (hσ : Quad σ) {z : Mˣ} (hz : z ^ 2 = incl L M a) : Good M T := by
  obtain ⟨hr, _, hg, hram, hsp⟩ := hL
  have hs (w : PrimeAt M) (hw : below K w ∈ T) : Split M (below K w) := by
    apply split_trans w (hsp _ hw)
    have hloc := hl (below L w) (mem_above.mpr (by rwa [below_below]))
    exact (hσ.split_of_loc hz hn hloc).trans hσ.degree.symm
  refine ⟨hσ.totallyReal hn hp hz, inferInstance, ?_, ?_, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn'⟩ := IsPGroup.iff_card.mp hg
    rw [IsGalois.card_aut_eq_finrank] at hn'
    apply IsPGroup.iff_card.mpr
    refine ⟨n+1, ?_⟩
    rw [IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank K L M, hn', hσ.degree, pow_succ]
  · intro w
    by_cases hv : Dyadic (below L w)
    · have h' := ht _ (dyadic_over K _ hv)
      rw [below_below] at h'
      exact split_ram w (hs w h')
    · rw [ram_trans (M := L), hram, mul_one]
      exact hσ.ram_one hz hn (he _) hv
  · intro v hv
    obtain ⟨w, rfl⟩ := exists_fibre M v
    exact hs _ hv

end Extension

variable {T : Finset (PrimeAt K)}

private theorem good_grow (ht : ∀ v : PrimeAt K, Dyadic v → v ∈ T) (hL : Good L T)
    (h : ¬ ClosedAt L T) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M),
      Good M T ∧ finrank K L < finrank K M := by
  unfold ClosedAt at h
  push Not at h
  obtain ⟨a, hi, he, hp, hl, hn⟩ := h
  have : IsGalois K L := hL.2.1
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) a)
    (show 0 < 2 by decide)
  let M := L⟮z⟯
  have hd : finrank L M = 2 := deg_rad hn hz
  have : FiniteDimensional L M := Module.finite_of_finrank_pos (by omega)
  have : NumberField M := @NumberField.mk M _ inferInstance (Module.Finite.trans L M)
  have : Algebra.IsQuadraticExtension L M := ⟨hd⟩
  have : IsGalois L M := Algebra.IsQuadraticExtension.isGalois L M
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  have : Normal K M := normal_adjoin_rad hi hz
  have : IsGalois K M := IsGalois.mk
  obtain ⟨σ, hs⟩ := quad_of_deg hd
  let y : M := ⟨z, mem_adjoin_simple_self L z⟩
  have hy : y ^ 2 = algebraMap L M a := Subtype.ext hz
  have hy0 : y ≠ 0 := by
    intro h0
    exact (map_ne_zero_iff _ (algebraMap L M).injective).mpr a.ne_zero (by rw [← hy, h0]; norm_num)
  refine ⟨M, inferInstance, inferInstance, inferInstance,
    good_step ht hL hn he hp hl hs (z := _root_.Units.mk0 _ hy0) (_root_.Units.ext hy), ?_⟩
  rw [← finrank_mul_finrank K L M, hd]
  have := finrank_pos (R := K) (M := L)
  omega

theorem maximal_good [IsTotallyReal K] (ht : ∀ v : PrimeAt K, Dyadic v → v ∈ T) (n : ℕ)
    (hb : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L], Good L T → finrank K L < n) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), Good L T ∧ ClosedAt L T := by
  classical
  let P (m : ℕ) := ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
    Good L T ∧ finrank K L = m
  have h₁ : P (finrank K K) := ⟨K, inferInstance, inferInstance, inferInstance, good_refl T, rfl⟩
  obtain ⟨L, _, _, _, hL, hd⟩ := (show P (Nat.findGreatest P n) from Nat.findGreatest_spec
    (hb K (good_refl T)).le h₁)
  refine ⟨L, inferInstance, inferInstance, inferInstance, hL, ?_⟩
  by_contra h
  obtain ⟨M, _, _, _, hM, hlt⟩ := good_grow ht hL h
  have hm : P (finrank K M) := ⟨M, inferInstance, inferInstance, inferInstance, hM, rfl⟩
  exact hlt.not_ge ((Nat.le_findGreatest (hb M hM).le hm).trans_eq hd.symm)

end NumberField.QuadraticTower.Internal
