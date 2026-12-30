/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.LocalExtension

/-!
# Quadratic radicals and prime ideal tests
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset IntermediateField Polynomial
open scoped Pointwise IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

omit [NumberField K] in
theorem irreducible_of_nsq {a : Kˣ} (ha : a ∉ squares ⊤) :
    Irreducible (X ^ 2 - C (a : K)) := by
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
  intro b hb
  have hb0 : b ≠ 0 := fun h => a.ne_zero (by rw [← hb, h]; norm_num)
  exact ha ⟨_root_.Units.mk0 b hb0, trivial, _root_.Units.ext hb⟩

omit [NumberField K] [NumberField L] in
theorem deg_rad {a : Kˣ} (ha : a ∉ squares ⊤) {x : L} (hx : x ^ 2 = algebraMap K L a) :
    finrank K K⟮x⟯ = 2 := by
  have he : aeval x (X ^ 2 - C (a : K)) = 0 := by simp [hx]
  have hm := monic_X_pow_sub_C (a : K) (n := 2) (by decide)
  rw [IntermediateField.adjoin.finrank (show IsIntegral K x from ⟨_, hm, he⟩),
    ← minpoly.eq_of_irreducible_of_monic (irreducible_of_nsq ha) he hm,
    natDegree_X_pow_sub_C]

theorem adjoin_sq {a : Kˣ} (ha : a ∉ squares ⊤) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsGalois K M)
      (σ : Gal(M/K)) (_ : Quad σ) (z : Mˣ), z ^ 2 = incl K M a := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) a)
    (show 0 < 2 by decide)
  let M := K⟮x⟯
  have hd : finrank K M = 2 := deg_rad ha hx
  have : FiniteDimensional K M := Module.finite_of_finrank_pos (by omega)
  have : NumberField M := @NumberField.mk M _ inferInstance (Module.Finite.trans K M)
  have : Algebra.IsQuadraticExtension K M := ⟨hd⟩
  have : IsGalois K M := Algebra.IsQuadraticExtension.isGalois K M
  obtain ⟨σ, hs⟩ := quad_of_deg hd
  let y : M := ⟨x, mem_adjoin_simple_self K x⟩
  have he : y ^ 2 = algebraMap K M a := Subtype.ext hx
  have h0 : y ≠ 0 := by
    intro h
    have hh := (map_ne_zero_iff _ (algebraMap K M).injective).mpr a.ne_zero
    exact hh (by rw [← he, h]; norm_num)
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, σ, hs,
    _root_.Units.mk0 y h0, _root_.Units.ext he⟩

abbrev PosAll (K : Type) [Field K] : Subgroup Kˣ where
  carrier := {x | ∀ φ : K →+* ℝ, 0 < φ x}
  one_mem' := by intro φ; simp
  mul_mem' := by
    intro x y hx hy φ
    rw [_root_.Units.val_mul, map_mul]; exact mul_pos (hx φ) (hy φ)
  inv_mem' := by
    intro x hx φ
    rw [_root_.Units.val_inv_eq_inv_val, map_inv₀]; exact inv_pos.mpr (hx φ)

omit [NumberField K] [NumberField L] in
private theorem real_sq_root [IsTotallyReal K] {a : Kˣ} (hp : a ∈ PosAll K)
    {z : Lˣ} (hz : z ^ 2 = incl K L a) (φ : L →+* ℂ) : (starRingEnd ℂ) (φ z) = φ z := by
  let ψ := φ.comp (algebraMap K L)
  let f := (IsTotallyReal.complexEmbedding_isReal ψ).embedding
  have hf : ((f a : ℝ) : ℂ) = ψ a := by
    exact (IsTotallyReal.complexEmbedding_isReal ψ).coe_embedding_apply a
  have he : φ z ^ 2 = (↑(Real.sqrt (f a)) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hp f).le, hf, ← map_pow]
    exact congrArg φ (congrArg _root_.Units.val hz)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he <;> rw [he] <;> simp

variable [IsGalois K L] {σ : Gal(L/K)}

namespace Quad

variable (h : Quad σ)
include h

theorem totallyReal [IsTotallyReal K] {a : Kˣ} (ha : a ∉ squares ⊤) (hp : a ∈ PosAll K)
    {z : Lˣ} (hz : z ^ 2 = incl K L a) : IsTotallyReal L := by
  constructor
  intro w
  rw [InfinitePlace.isReal_iff]
  let φ := w.embedding
  obtain ⟨τ, hτ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K) φ
    (ComplexEmbedding.conjugate φ) (by
      have h1 := IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap K L))
      ext x
      have h2 := congrArg (fun ψ : K →+* ℂ => ψ x) h1
      simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply] at h2
      exact h2.symm)
  have he (y : L) : φ (τ.symm y) = (starRingEnd ℂ) (φ y) := by
    exact congrArg (fun ψ : L →+* ℂ => ψ y) hτ
  have hfix : act τ.symm z = z := _root_.Units.ext (φ.injective
    ((he z).trans (real_sq_root hp hz φ)))
  rcases h.cases τ.symm with ht | ht
  · ext y
    rw [ComplexEmbedding.conjugate_coe_eq]
    change (starRingEnd ℂ) (φ y) = φ y
    rw [← he, ht]; rfl
  · rw [ht, h.flip hz ha] at hfix
    exact (neg_ne_self.mpr z.ne_zero (congrArg _root_.Units.val hfix)).elim

theorem res_nonsq {a : Kˣ} (ha : a ∉ squares ⊤) {z : Lˣ} (hz : z ^ 2 = incl K L a)
    {b : Kˣ} (hb : b ∉ squares ⊤) (hb' : b * a ∉ squares ⊤) : incl K L b ∉ squares ⊤ := by
  intro hn
  obtain ⟨y, _, hy⟩ := mem_squares.mp hn
  have hf : act σ (y * z) = y * z := by
    rw [map_mul, h.flip hy hb, h.flip hz ha, neg_mul_neg]
  obtain ⟨c, hc⟩ := h.fixed hf
  apply hb'
  refine ⟨c, trivial, incl_inj K L ?_⟩
  change incl K L (c ^ 2) = incl K L (b * a)
  rw [map_pow, hc, mul_pow, hy, hz, map_mul]

theorem separate {S : Finset (PrimeAt K)} (hd : ∀ v : PrimeAt K, Dyadic v → v ∈ S)
    {a : Kˣ} (haS : a ∈ SU S) (ha : a ∉ squares ⊤) {z : Lˣ} (hz : z ^ 2 = incl K L a)
    {b : Kˣ} (hbS : b ∈ SU S) (hb : b ∉ squares ⊤) (hb' : b * a ∉ squares ⊤) :
    ∃ v ∉ S, #(fibre L v) = 2 ∧ b ∉ locSq v := by
  have hbL := h.res_nonsq ha hz hb hb'
  obtain ⟨M, _, _, _, _, τ, hτ, y, hy⟩ := adjoin_sq hbL
  obtain ⟨w, hw, hw'⟩ := exists_nonsplit hτ.degree (above L S)
  have hwS := mt mem_above.mpr hw
  have hwB : incl K L b ∉ locSq w := fun h' => hw' (hτ.split_of_loc hy hbL h')
  have hvB : b ∉ locSq (below K w) := fun h' => hwB (incl_loc w h')
  refine ⟨_, hwS, h.split_of_loc hz ha ?_, hvB⟩
  by_contra hn
  have hba := nonsq_mul (mt (hd _) hwS) (local_unit_iff.mpr (hbS _ hwS))
    (local_unit_iff.mpr (haS _ hwS)) hvB hn
  have hL := incl_loc w hba
  rw [map_mul, ← hz] at hL
  exact hwB ((locSq w).mul_mem_cancel_right (sq_loc w z) |>.mp hL)

end Quad

end NumberField.QuadraticTower.Internal
