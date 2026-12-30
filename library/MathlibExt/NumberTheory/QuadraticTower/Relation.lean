/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Parity

/-!
# Bounding binary relation classes in unramified towers
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module groupCohomology Finset
open scoped Pointwise

variable {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

def ClosedAt (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset (PrimeAt K)) : Prop :=
  ∀ a : Lˣ, Invariant K a → (∀ w : PrimeAt L, 2 ∣ ord w a) →
    a ∈ PosAll L → a ∈ tests locSq (above L T) → a ∈ squares ⊤

omit [NumberField K] in
private theorem translate_loc (g : Gal(L/K)) {w : PrimeAt L} {a : Lˣ} (ha : a ∈ locSq w) :
    act g a ∈ locSq (translate g w) := by
  obtain ⟨y, hy⟩ := loc_iff.mp ha
  refine loc_iff.mpr ⟨act g y, ?_⟩
  rw [← map_pow, ← map_div]
  change Ev (translate g w) (g (↑(a / y ^ 2) : L) - 1) < _
  rw [← map_one g, ← map_sub, val_translate,
    show Ev (translate g w) 2 = Ev w 2 from by simpa only [map_ofNat] using val_translate g w 2]
  exact hy

private theorem loc_index_uniform (hd : DyadicSplit L) (v : PrimeAt L) :
    (locSq v).index ≠ 0 ∧ (locSq v).index ≤ 2 ^ 3 := by
  by_cases hv : Dyadic v
  · exact (idx_bound_two hv hd).symm
  · have h := idx_bound_odd v hv
    exact ⟨ne_zero_of_dvd_ne_zero (by decide) h,
      (Nat.le_of_dvd (by decide) h).trans (by decide)⟩

private theorem loc_test_card (hd : DyadicSplit L) (T : Finset (PrimeAt L)) :
    Finite (Lˣ ⧸ tests locSq T) ∧ Nat.card (Lˣ ⧸ tests locSq T) ≤ 2 ^ (3 * #T) := by
  have hi (v : PrimeAt L) : (locSq v).relIndex ⊤ ≠ 0 ∧ (locSq v).relIndex ⊤ ≤ 2 ^ 3 := by
    rw [Subgroup.relIndex_top_right]; exact loc_index_uniform hd v
  have h := tests_bound (S := T) (U := ⊤) (F := locSq) (d := fun _ => 2 ^ 3) (fun v _ => hi v)
  rw [Subgroup.relIndex_top_right, prod_const, ← pow_mul] at h
  exact ⟨Subgroup.index_ne_zero_iff_finite.mp h.1, h.2⟩

variable [IsGalois K L]

private theorem transfer_loc {W : PrimeAt K → PrimeAt L} (hw : ∀ v, below K (W v) = v)
    {T : Finset (PrimeAt K)} {a : Lˣ} (ha : Invariant K a) (ht : ∀ v ∈ T, a ∈ locSq (W v)) :
    a ∈ tests locSq (above L T) := by
  intro w hw'
  obtain ⟨g, hg⟩ := exists_translate (hw (below K w))
  have hh := translate_loc g (ht _ (mem_above.mp hw'))
  rw [hg] at hh
  have h₂ : act g a / a ∈ locSq w := (show squares ⊤ ≤ locSq w from le_sup_left) (ha g)
  exact (div_div_cancel _ _ : act g a / (act g a / a) = a) ▸ div_mem hh h₂

omit [NumberField K] [NumberField L] [IsGalois K L] in
private theorem transfer_pos {ψ : (K →+* ℂ) → L →+* ℝ}
    (hψ : ∀ f : L →+* ℝ, ∃ g : Gal(L/K), ∀ x, ψ ((Complex.ofRealHom.comp f).comp (algebraMap K L))
      (g x) = f x) {a : Lˣ} (ha : Invariant K a) (ht : ∀ φ, 0 < ψ φ a) : a ∈ PosAll L := by
  intro f
  obtain ⟨g, hg⟩ := hψ f
  let φ := (Complex.ofRealHom.comp f).comp (algebraMap K L)
  rw [← hg]
  obtain ⟨y, _, hy⟩ := mem_squares.mp (ha g)
  have hs : g a = (y : L) ^ 2 * a := congrArg _root_.Units.val (div_eq_iff_eq_mul.mp hy.symm)
  rw [hs, map_mul, map_pow]
  exact mul_pos (sq_pos_of_ne_zero ((map_ne_zero_iff _ (ψ φ).injective).mpr y.ne_zero)) (ht φ)

variable [IsTotallyReal K] [IsTotallyReal L]

omit [IsTotallyReal K] [NumberField K] in
private theorem choose_real : ∃ ψ : (K →+* ℂ) → L →+* ℝ,
    ∀ f : L →+* ℝ, ∃ g : Gal(L/K), ∀ x, ψ ((Complex.ofRealHom.comp f).comp (algebraMap K L))
      (g x) = f x := by
  classical
  let r (f : L →+* ℝ) := (Complex.ofRealHom.comp f).comp (algebraMap K L)
  have h (φ : K →+* ℂ) : ∃ e : L →+* ℝ, ∀ f : L →+* ℝ, r f = φ → r e = φ := by
    by_cases h : ∃ f, r f = φ
    · obtain ⟨e, he⟩ := h; exact ⟨e, fun _ _ => he⟩
    · refine ⟨InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal
        (Classical.arbitrary (InfinitePlace L))), fun f hf => (h ⟨f, hf⟩).elim⟩
  choose ψ hψ using h
  refine ⟨ψ, fun f => ?_⟩
  obtain ⟨g, hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (Complex.ofRealHom.comp (ψ (r f))) (Complex.ofRealHom.comp f) (hψ (r f) f rfl)
  refine ⟨g.symm, fun x => Complex.ofReal_injective ?_⟩
  exact congrArg (fun θ : L →+* ℂ => θ x) hg

omit [IsTotallyReal K] [IsTotallyReal L] [IsGalois K L] [NumberField K] [NumberField L] in
private theorem positive_div {x y : Lˣ} (f : L →+* ℝ) (h : (0 < f x) ↔ (0 < f y)) :
    0 < f (↑(x / y) : L) := by
  rw [_root_.Units.val_div_eq_div_val, map_div₀]
  by_cases hx : 0 < f x
  · exact div_pos hx (h.mp hx)
  have hx' := (map_ne_zero_iff _ f.injective).mpr x.ne_zero
  have hy' := (map_ne_zero_iff _ f.injective).mpr y.ne_zero
  have hy := mt h.mpr hx
  exact div_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hx) hx')
    (lt_of_le_of_ne (le_of_not_gt hy) hy')

private theorem class_rep (hp : IsPGroup 2 Gal(L/K)) (hk : DyadicSplit K)
    (he : ∀ w : PrimeAt L, ram K w = 1) (hd : ∀ v : PrimeAt K, Dyadic v → Split L v)
    (x : Htwo K L) : ∃ (c : cocycles₂ (binary Gal(L/K))) (a : Lˣ) (b : Gal(L/K) → Lˣ)
      (d : ClassGroup (𝓞 K)), H2π _ c = x ∧ Represents c a b ∧ HasParity a d := by
  induction x using H2_induction_on with
  | h c =>
    obtain ⟨a, b, hb⟩ := exists_rep hp hk he hd c
    obtain ⟨u, d, hu⟩ := norm_parity he hb.invariant
    exact ⟨c, _, b, d, rfl, hb.twist u, hu⟩

theorem relation_card (hp : IsPGroup 2 Gal(L/K)) (hk : DyadicSplit K)
    (he : ∀ w : PrimeAt L, ram K w = 1) (hd : ∀ v : PrimeAt K, Dyadic v → Split L v)
    (T : Finset (PrimeAt K)) (hcl : ClosedAt L T) :
    Nat.card (Htwo K L) ≤ classNumber K * (2 ^ finrank ℚ K * 2 ^ (3 * #T)) := by
  classical
  choose c a b d hc hb hd' using class_rep hp hk he hd
  choose W hW using exists_fibre L (K := K)
  obtain ⟨ψ, hψ⟩ := choose_real (K := K) (L := L)
  let R := T.image W
  let U := tests locSq R
  obtain ⟨hfin, hcard⟩ := loc_test_card (dyadic_up hk hd) R
  let F (x : Htwo K L) : ClassGroup (𝓞 K) × ((K →+* ℂ) → Bool) × (Lˣ ⧸ U) :=
    (d x, (fun φ => decide (0 < ψ φ (a x))), ↑(a x))
  have hi : Function.Injective F := by
    intro x y h
    obtain ⟨h₁, h₂, h₃⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    have ha := (hb x).invariant.div (hb y).invariant
    have hp' := hd' x
    rw [h₁] at hp'
    have hx : a x / a y ∈ squares ⊤ := by
      apply hcl _ ha (hp'.div (hd' y))
      · apply transfer_pos hψ ha
        intro φ
        apply positive_div
        simpa using congrFun h₂ φ
      · apply transfer_loc hW ha
        intro v hv
        exact (test_mem.mp (QuotientGroup.eq_iff_div_mem.mp h₃)) _ (mem_image_of_mem W hv)
    exact (hc x).symm.trans ((eq_of_sq (hb x) (hb y) hx).trans (hc y))
  refine (Nat.card_le_card_of_injective F hi).trans ?_
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := K →+* ℂ),
    NumberField.Embeddings.card, show Nat.card Bool = 2 by simp]
  exact Nat.mul_le_mul (le_of_eq (by rw [Nat.card_eq_fintype_card]; rfl))
    (Nat.mul_le_mul_left _ (hcard.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ card_image_le))))

end NumberField.QuadraticTower.Internal
