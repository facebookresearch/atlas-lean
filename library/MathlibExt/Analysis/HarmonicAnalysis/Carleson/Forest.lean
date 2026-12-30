/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Tree

/-!
# Summing trees and Fourier modes

At size `s` the density threshold is `s²`. A generation costs a constant times
the smaller of `s` and `1/s`. The difference between `s/(1+s)` at successive
thresholds pays that cost, so the sum telescopes independently of the grid depth.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- The least simultaneous bound for size and square root of density is attained. -/
private theorem tight {D : ℕ} (τ : ℤ) (m : Point D → ℤ) (a : Tile → ℂ) (P : Finset Tile) :
    ∃ s : ℝ, 0 ≤ s ∧ Size a P s ∧ Density τ m P (s ^ 2) ∧
      ∀ r : ℝ, 0 ≤ r → Size a P r → Density τ m P (r ^ 2) → s ≤ r := by
  classical
  let F := fun t : Tile => Real.sqrt (max (upperEnergy a P t) (densityAt τ m t) / len t.l)
  have he (s : ℝ) (hs : 0 ≤ s) : (∀ t ∈ tops P, F t ≤ s) ↔ Size a P s ∧ Density τ m P (s ^ 2) := by
    have hpos (t : Tile) : 0 < len t.l := by unfold len; positivity
    constructor
    · intro h
      constructor
      · intro t
        by_cases ht : t ∈ tops P
        · apply le_trans (le_max_left _ (densityAt τ m t))
          exact (div_le_iff₀ (hpos t)).mp (Real.sqrt_le_iff.mp (h t ht)).2
        · have hz : (P.filter fun p => p.below t ∧ p.right t.b) = ∅ := by
            refine eq_empty_iff_forall_notMem.mpr fun p hp => ht (mem_tops.mpr ?_)
            exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
          rw [upperEnergy, hz, sum_empty]
          exact mul_nonneg (sq_nonneg _) (hpos _).le
      · intro t ht
        exact (le_max_right _ _).trans ((div_le_iff₀ (hpos t)).mp
          (Real.sqrt_le_iff.mp (h _ (mem_tops.mpr ht))).2)
    · rintro ⟨h₁, h₂⟩ t ht
      exact Real.sqrt_le_iff.mpr ⟨hs, (div_le_iff₀ (hpos t)).mpr
        (max_le (h₁ _) (h₂ _ (mem_tops.mp ht)))⟩
  rcases (tops P).eq_empty_or_nonempty with hem | hn
  · have h := (he 0 le_rfl).mp (by simp [hem])
    exact ⟨0, le_rfl, h.1, h.2, fun _ hr _ _ => hr⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image _ F hn
  have hn' : 0 ≤ F t := Real.sqrt_nonneg _
  have h := (he _ hn').mp hmax
  exact ⟨F t, hn', h.1, h.2, fun r hr hs hd => (he _ hr).mpr ⟨hs, hd⟩ _ ht⟩

private def budget (s : ℝ) : ℝ := s / (1 + s)

private theorem budget_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : budget a ≤ budget b := by
  have hb := ha.trans hab
  rw [budget, budget, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem budget_step {s b d : ℝ} (hs : 0 < s) (hb : 0 < b) (hd : 0 < d)
    (h₁ : d ≤ b) (h₂ : d ≤ s ^ 2) :
    d / s ≤ (6 * (1 + b)) * (budget s - budget (s / 2)) := by
  have hdiff : budget s - budget (s / 2) = s / ((1 + s) * (2 + s)) := by
    unfold budget; field_simp; ring
  rw [hdiff, ← mul_div_assoc, div_le_div_iff₀ hs (by positivity)]
  rcases le_total s 1 with h | h
  · have he : (1 + s) * (2 + s) ≤ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he hd.le, mul_nonneg hb.le (sq_nonneg s)]
  · have he : (1 + s) * (2 + s) ≤ 6 * s ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he hd.le, mul_le_mul_of_nonneg_right h₁ (sq_nonneg s),
      sq_nonneg s]

private theorem remainder_sub {P R T : Finset Tile} {U : Tile → Finset Tile}
    (h : Partition P R T U) : R ⊆ P := by rw [h.cover]; exact subset_union_left

private theorem partition_bound {D : ℕ} {P R T : Finset Tile} {U : Tile → Finset Tile}
    (h : Partition P R T U) (a d : Tile → ℂ) (ν : ℤ) (m : Point D → ℤ)
    (A : ℝ) (hA : ∀ t ∈ T, mass univ (fun x => ‖model a d ν m (U t) x‖) ≤ A * len t.l) :
    mass univ (fun x => ‖model a d ν m P x‖) ≤
      mass univ (fun x => ‖model a d ν m R x‖) + A * ∑ t ∈ T, len t.l := by
  have hb (x : Point D) : ‖model a d ν m P x‖ ≤
      ‖model a d ν m R x‖ + ∑ t ∈ T, ‖model a d ν m (U t) x‖ := by
    unfold model
    rw [h.cover, sum_union h.remainder, sum_biUnion h.separate]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun x _ => hb x))
    (show 0 ≤ len (D + 6) by unfold len; positivity)).trans
  rw [sum_add_distrib, mul_add, sum_comm (s := univ) (t := T), mul_sum (a := A), mul_sum (s := T)]
  exact add_le_add le_rfl (sum_le_sum hA)

/-- Bound for the linearized model at one translation. -/
private theorem model_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {P : Finset Tile},
    Fits B D → P ⊆ tiles B D τ → ∀ {f : Point D → ℂ} {d : Tile → ℂ},
    mass univ (fun x => ‖f x‖ ^ 2) ≤ 1 → (∀ p ∈ P, ‖d p‖ ≤ 1) →
    ∀ (ν : ℤ) (m : Point D → ℤ), mass univ (fun x => ‖model (coeff f) d ν m P x‖) ≤
      C * (1 + |(ν : ℝ)|) ^ 13 := by
  obtain ⟨A, hA, htree⟩ := tree_le
  obtain ⟨B₀, hb, hden⟩ := density_le
  obtain ⟨C, hC, hsel⟩ := select_density
  obtain ⟨E, hE, hpack⟩ := size_packing
  let K := A * (4 * C + E) * (6 * (1 + B₀))
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro B D τ P h hP f d hf hd ν m
  let a := coeff f
  let W := (1 + |(ν : ℝ)|) ^ 13
  have hW : 0 < W := by unfold W; positivity
  have hK : 0 < K := by unfold K; positivity
  let M := fun S => mass univ (fun x => ‖model a d ν m S x‖)
  suffices ∀ S ⊆ P, ∀ b : ℝ, 0 ≤ b → Size a S b → Density τ m S (b ^ 2) →
      M S ≤ K * W * budget b by
    obtain ⟨b, hb, hsize, hδ, _⟩ := tight τ m a P
    exact (this P (Subset.refl _) b hb hsize hδ).trans (mul_le_of_le_one_right (by positivity)
      (by rw [budget, div_le_one (by positivity)]; linarith))
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hS b hb' hbsize hbden
  obtain ⟨s, hs, hsize, hδ, hmin⟩ := tight τ m a S
  have hsub := hS.trans hP
  apply le_trans _ (mul_le_mul_of_nonneg_left (budget_mono hs (hmin b hb' hbsize hbden))
    (by positivity : 0 ≤ K * W))
  rcases hs.eq_or_lt with hz | hs'
  · subst s
    have hzero (x : Point D) : model a d ν m S x = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have hn := coeff_le hsub le_rfl hsize hp
      rw [zero_mul, norm_le_zero_iff] at hn
      simp [term, hn]
    simp only [M, mass, hzero, norm_zero, sum_const_zero, mul_zero, budget, zero_div, le_refl]
  let δ := min B₀ (s ^ 2)
  have hd' : 0 < δ := by unfold δ; positivity
  have hδ' : Density τ m S δ := by
    rintro t ⟨p, hp, ht⟩
    have hl : 0 ≤ len t.l := by unfold len; positivity
    rw [show δ = min _ _ from rfl, min_mul_of_nonneg _ _ hl]
    exact le_min (hden τ m t ⟨p, hsub hp, ht⟩) (hδ t ⟨p, hp, ht⟩)
  obtain ⟨Q, T, U, hpart, hQ, hT⟩ := hsel m hsub ((s / 2) ^ 2) (by positivity)
  have hqs := remainder_sub hpart
  have hsq : Size a Q s := fun t => (upperEnergy_mono hqs a t).trans (hsize t)
  obtain ⟨R, T', U', hpart', hR, hT'⟩ := hpack h (hqs.trans hsub) hf s hs' hsq
  have hrq := remainder_sub hpart'
  have hrs : R ⊂ S := by
    refine ⟨hrq.trans hqs, fun he => ?_⟩
    have hh := hmin (s / 2) (by positivity)
      (fun t => (upperEnergy_mono he a t).trans (hR t))
      (by rintro t ⟨p, hp, ht⟩; exact hQ t ⟨p, hrq (he hp), ht⟩)
    linarith
  have hrem := ih R hrs (hrs.1.trans hS) (s / 2) (by positivity) hR (by
    rintro t ⟨p, hp, ht⟩; exact hQ t ⟨p, hrq hp, ht⟩)
  have ht (t : Tile) (V : Finset Tile) (hV : V ⊆ S) (hv : ∀ p ∈ V, p.below t) :
      M V ≤ A * W * s * δ * len t.l :=
    htree h (hV.trans hsub) t hv hs' hd' (fun t => (upperEnergy_mono hV a t).trans (hsize t))
      (by rintro t ⟨p, hp, hpt⟩; exact hδ' t ⟨p, hV hp, hpt⟩) (fun _ hp => hd _ (hS (hV hp))) ν
  have h₁ := partition_bound hpart a d ν m (A * W * s * δ)
    (fun t hh => ht t (U t) (hpart.subset hh) (hpart.below _ hh))
  have h₂ := partition_bound hpart' a d ν m (A * W * s * δ)
    (fun t hh => ht t (U' t) ((hpart'.subset hh).trans hqs) (hpart'.below _ hh))
  have hsum : (∑ t ∈ T, len t.l) + ∑ t ∈ T', len t.l ≤ (4 * C + E) / s ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hcost : A * W * s * δ * ((∑ t ∈ T, len t.l) + ∑ t ∈ T', len t.l) ≤
      K * W * (budget s - budget (s / 2)) := by
    apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ A * W * s * δ)).trans
    rw [show A * W * s * δ * ((4 * C + E) / s ^ 2) = A * W * (4 * C + E) * (δ / s) by
      field_simp]
    exact (mul_le_mul_of_nonneg_left (budget_step hs' hb hd' (min_le_left _ _) (min_le_right _ _))
      (by positivity : 0 ≤ A * W * (4 * C + E))).trans_eq (by unfold K; ring)
  unfold M at *
  linarith

private theorem sum_model_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ}, Fits B D →
    ∀ (a : ℤ → ℂ) (m : Point D → ℤ) (τ : ℤ) (V : Finset ℤ), 0 < energy B a →
    ∑ ν ∈ V, mass univ (fun x => ‖model (coeff (D := D) (synth B a)) (factor ν) ν m
      (tiles B D τ) x‖) ≤ C * Real.sqrt (energy B a) := by
  obtain ⟨C, hC, hmodel⟩ := model_le
  obtain ⟨E, hE, hmul⟩ := multiplier_le
  obtain ⟨F, hF, hsum⟩ := sum_modes_le
  refine ⟨C * (256 * E) * F, by positivity, ?_⟩
  intro B D h a m τ V ha
  let e := Real.sqrt (energy B a)
  have he : 0 < e := by unfold e; positivity
  let f : Point D → ℂ := synth B a
  let g := fun x => (e : ℂ)⁻¹ * f x
  have hg : mass univ (fun x => ‖g x‖ ^ 2) ≤ 1 := by
    simp only [g, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg he.le, mul_pow]
    rw [mass, ← mul_sum, mul_left_comm, inv_pow]
    have he' : e ^ 2 = energy B a := Real.sq_sqrt ha.le
    change (e ^ 2)⁻¹ * mass (D := D) univ (fun x => ‖synth B a x‖ ^ 2) ≤ 1
    rw [he', mass_synth_sq h, inv_mul_cancel₀ ha.ne']
  let P := tiles B D τ
  have hterm (ν : ℤ) (_ : ν ∈ V) :
      mass univ (fun x => ‖model (coeff f) (factor ν) ν m P x‖) ≤
        C * (256 * E) * e * (1 + |(ν : ℝ)|)⁻¹ ^ 2 := by
    let u := 1 + |(ν : ℝ)|
    have hu : 0 < u := by unfold u; positivity
    let b := 256 * E / u ^ 15
    have hb : 0 < b := by unfold b; positivity
    let d := fun p => (b : ℂ)⁻¹ * factor ν p
    have hd (p : Tile) (hp : p ∈ P) : ‖d p‖ ≤ 1 := by
      have hl := (mem_tiles.mp hp).1.1
      have hm : 0 < maskMass p.l := lt_of_lt_of_le (by norm_num) (maskMass_ge hl)
      have hmul' : ‖multiplier p.l ν‖ * u ^ 15 ≤ E := by
        apply le_trans _ (hmul _ hl ν)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          (le_add_of_nonneg_right (abs_nonneg _)) (by decide : 15 ≤ 33)) (norm_nonneg _)
      unfold d factor
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le,
        inv_mul_le_iff₀ hb, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le,
        div_le_iff₀ hm]
      unfold b
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact hmul'.trans (by nlinarith [mul_le_mul_of_nonneg_left (maskMass_ge hl) hE.le])
    have hh (x : Point D) : model (coeff f) (factor ν) ν m P x =
        (b * e : ℂ) * model (coeff g) d ν m P x := by
      rw [model, model, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      unfold term coeff d g
      rw [pair_mul_left]
      split
      · have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
        have he' := Complex.ofReal_ne_zero.mpr he.ne'
        field_simp
      · rw [mul_zero]
    simp_rw [hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg he.le]
    rw [mass, ← mul_sum, mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (hmodel h (Subset.refl _) hg hd ν m)
      (by positivity : 0 ≤ b * e)).trans_eq
    change b * e * (C * u ^ 13) = C * (256 * E) * e * u⁻¹ ^ 2
    unfold b; field_simp
  apply (sum_le_sum hterm).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hsum V) (by positivity : 0 ≤ C * (256 * E) * e)).trans_eq
    (by unfold e; ring)

/-- For `Fits B D` and any cutoff `m x` in `[-B,B+1]`, the mean modulus of the prefix
is bounded by a uniform constant times the coefficient norm. -/
def GridBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ}, Fits B D → ∀ (a : ℤ → ℂ) (m : Point D → ℤ),
    (∀ x, m x ∈ Icc (-(B : ℤ)) ((B : ℤ) + 1)) →
    mass univ (fun x => ‖gridPrefix B a (m x) x‖) ≤ C * Real.sqrt (energy B a)

/-- The finite maximal inequality on cyclic grids. -/
theorem gridBound : GridBound := by
  obtain ⟨C, hC, hsum⟩ := sum_model_le
  refine ⟨C + 1280, by positivity, ?_⟩
  intro B D h a m hm
  by_cases ha : 0 < energy B a
  · let V := Icc (-(width D : ℤ)) (width D : ℤ)
    let F := fun (τ : ℕ) (ν : ℤ) => model (coeff (D := D) (synth B a)) (factor ν) ν m (tiles B D τ)
    let e := Real.sqrt (energy B a)
    have hw : (0 : ℝ) < width D := by unfold width; positivity
    have hh (x : Point D) : ‖gridPrefix B a (m x) x‖ ≤
        (width D : ℝ)⁻¹ * ∑ τ ∈ range (width D), ∑ ν ∈ V, ‖F τ ν x‖ + 1280 * e := by
      apply (norm_le_norm_sub_add _ _).trans (add_le_add _ (residual_le B a (m x) x))
      rw [gridPrefix_sub_residual h a m x (hm x), norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (sum_le_sum fun τ _ => norm_sum_le _ _)) (by positivity)
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun x _ => hh x))
      (show 0 ≤ len (D + 6) by unfold len; positivity)).trans
    rw [sum_add_distrib, mul_add, ← mul_sum, mul_left_comm, sum_comm,
      mul_sum (s := range (width D))]
    have ht (τ : ℕ) (_ : τ ∈ range (width D)) :
        len (D + 6) * (∑ x, ∑ ν ∈ V, ‖F τ ν x‖) ≤ C * e := by
      rw [sum_comm, mul_sum]; exact hsum h a m τ V ha
    apply (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum ht)
      (inv_nonneg.mpr hw.le)) le_rfl).trans
    rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hw.ne', sum_const,
      card_univ, ZMod.card, nsmul_eq_mul, len, inv_mul_cancel_left₀ (by positivity)]
    unfold e; exact le_of_eq (by ring)
  · have hz (x : Point D) : gridPrefix B a (m x) x = 0 := by
      refine sum_eq_zero fun n hn => ?_
      have hle := single_le_sum (f := fun k => ‖a k‖ ^ 2) (fun k _ => sq_nonneg _)
        (mem_filter.mp hn).1
      have hn' : ‖a n‖ = 0 := sq_eq_zero_iff.mp (le_antisymm (hle.trans (le_of_not_gt ha))
        (sq_nonneg _))
      rw [norm_eq_zero.mp hn', zero_mul]
    simp only [mass, hz, norm_zero, sum_const_zero, mul_zero]; positivity

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
