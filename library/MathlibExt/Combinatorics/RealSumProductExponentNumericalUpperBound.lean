/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RealSumProductExponent
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Bounds
import MathlibExt.NumberTheory.NumberField.MartinetTotallyRealTowers

/-!
# Numerical upper bound for the real sum-product exponent

The real sum-product exponent is at most `199999913 / 100000000`.
-/

namespace MathlibExt.Combinatorics.RealSumProductExponentWanted

open Filter Finset
open scoped Pointwise

noncomputable section

private abbrev Shape (d : ℕ) := Fin d → ℕ

private def wt {d : ℕ} (v : Shape d) := ∑ i, v i

-- Ring with a real embedding and d real coordinates for counting points in boxes.
private structure Frame (d : ℕ) where
  R : Type
  [ring : CommRing R]
  e : R →+* ℝ
  inj : Function.Injective e
  σ : Fin d → R →+* ℝ
  sep : ∀ x y : R, (∀ i, |σ i x - σ i y| < 1) → x = y
  dense : ∀ v : Shape d, ∃ B : Finset R,
    (∀ x ∈ B, ∀ i, |σ i x| < 2 * 512 ^ v i) ∧
    2 ^ d * 512 ^ wt v ≤ 34 ^ d * B.card

attribute [local instance] Frame.ring

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped NNReal ENNReal NumberField

private theorem many_translates {G X : Type} [AddGroup G] [AddAction G X] [MeasurableSpace X]
    {μ : Measure X} [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] [Countable G]
    {D E : Set X} (hf : IsAddFundamentalDomain G D μ) (hE : MeasurableSet E)
    {m n : ℕ} (hvol : μ E = m) (hD : μ D ≤ n) (hm : 0 < m) (hn : 0 < n) :
    ∃ (y : X) (I : Finset G), (∀ g ∈ I, g +ᵥ y ∈ E) ∧ m ≤ n * I.card := by
  classical
  by_contra! h
  let b := (m - 1) / n
  have hbn : b * n < m := lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  have hub : μ E ≤ (b : ℝ≥0∞) * n := by
    rw [← lintegral_indicator_one hE, hf.lintegral_eq_tsum'', tsum_eq_iSup_sum]
    refine iSup_le fun I => ?_
    have hmeas (g : G) (_ : g ∈ I) :
      Measurable (fun x : X => E.indicator (1 : X → ℝ≥0∞) (g +ᵥ x)) :=
      (measurable_one.indicator hE).comp (measurable_const_vadd g)
    rw [← lintegral_finsetSum I hmeas]
    apply le_trans _ (mul_le_mul_right hD (b : ℝ≥0∞))
    rw [← setLIntegral_const]
    refine lintegral_mono fun y => ?_
    let J := I.filter (fun g => g +ᵥ y ∈ E)
    have hj := h y J (fun g hg => (mem_filter.mp hg).2)
    have hj' : J.card ≤ b := by
      apply (Nat.le_div_iff_mul_le hn).mpr
      rw [mul_comm]
      omega
    simp only [Set.indicator_apply, Pi.one_apply, sum_boole]
    exact_mod_cast hj'
  rw [hvol, ← Nat.cast_mul] at hub
  exact hbn.not_ge (by exact_mod_cast hub)

private def Tower : Prop := ∀ N : ℕ, ∃ d ≥ N,
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K),
      Module.finrank ℚ K = d ∧ |(NumberField.discr K : ℝ)| ≤ 1156 ^ d

private theorem frames (ht : Tower) (N : ℕ) : ∃ d ≥ N, Nonempty (Frame d) := by
  classical
  obtain ⟨d, hd, K, fk, nk, tr, hr, hdis⟩ := ht N
  have hcard : Fintype.card (InfinitePlace K) = d := by
    simpa [hr] using (sum_mult_eq (K := K))
  let e : InfinitePlace K ≃ Fin d := Fintype.equivFinOfCardEq hcard
  let σ : InfinitePlace K → (𝓞 K →+* ℝ) := fun w =>
    (embedding_of_isReal (IsTotallyReal.isReal w)).comp (algebraMap (𝓞 K) K)
  let w₀ : InfinitePlace K := Classical.arbitrary _
  refine ⟨d, hd, ⟨⟨𝓞 K, σ w₀, ?_, fun i => σ (e.symm i), ?_, ?_⟩⟩⟩
  · exact (embedding_of_isReal (IsTotallyReal.isReal w₀)).injective.comp
      (show Function.Injective (algebraMap (𝓞 K) K) from fun _ _ h => Subtype.ext h)
  · intro x y he
    have hh (w : InfinitePlace K) : w ((x - y : 𝓞 K) : K) < 1 := by
      have h := he (e w)
      rw [e.symm_apply_apply, ← map_sub, ← Real.norm_eq_abs] at h
      exact (norm_embedding_of_isReal (IsTotallyReal.isReal w) ((x - y : 𝓞 K) : K)) ▸ h
    by_contra hne
    exact (hh w₀).not_ge (one_le_of_lt_one (sub_ne_zero.mpr hne) (fun {w} _ => hh w))
  · intro v
    let r := fun w : InfinitePlace K => (512 : ℝ≥0) ^ v (e w)
    let E := convexBodyLT K r
    have hE : MeasurableSet E := (MeasurableSet.pi (Set.to_countable _) fun _ _ =>
      measurableSet_ball).prod (MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_ball)
    have hv : volume E = ((2 ^ d * 512 ^ wt v : ℕ) : ℝ≥0∞) := by
      have hrr : nrRealPlaces K = d := (IsTotallyReal.finrank K).symm.trans hr
      have hw : ∑ w, v (e w) = wt v := e.sum_comp v
      simp [E, convexBodyLT_volume, convexBodyLTFactor, hrr, r, prod_pow_eq_pow_sum, hw]
    have hD : volume (ZSpan.fundamentalDomain (latticeBasis K)) ≤ ((34 ^ d : ℕ) : ℝ≥0∞) := by
      rw [volume_fundamentalDomain_latticeBasis, IsTotallyReal.nrComplexPlaces_eq_zero,
        pow_zero, one_mul, ← ENNReal.coe_natCast, ENNReal.coe_le_coe]
      rw [← NNReal.coe_le_coe, Real.coe_sqrt, NNReal.coe_natCast, Nat.cast_pow, Nat.cast_ofNat,
        Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul, mul_comm d, pow_mul, show (34 : ℝ) ^ 2 = 1156 by norm_num]
      simpa [Int.norm_eq_abs] using hdis
    let L := mixedEmbedding.integerLattice K
    have : VAddInvariantMeasure L (mixedSpace K) volume :=
      inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (mixedSpace K) volume)
    obtain ⟨y, I, hI, hm⟩ :=
      many_translates (fundamentalDomain_integerLattice K) hE hv hD (by positivity) (by positivity)
    obtain ⟨g₀, hg₀⟩ := card_pos.mp (show 0 < I.card by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hm
      exact (by positivity : 0 < 2 ^ d * 512 ^ wt v).not_ge hm)
    have hex (g : L) : ∃ a : 𝓞 K, mixedEmbedding K (a : K) = g.val := g.property
    choose a ha using hex
    have hai : Function.Injective a := by
      intro g h eq
      apply Subtype.ext
      rw [← ha g, ← ha h, eq]
    let f := fun g : L => a g - a g₀
    have hf : Function.Injective f := fun _ _ h => hai (sub_left_inj.mp h)
    refine ⟨I.image f, ?_, by rwa [card_image_of_injective I hf]⟩
    intro x hx i
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
    let w := e.symm i
    let z : {z : InfinitePlace K // z.IsReal} := ⟨w, IsTotallyReal.isReal w⟩
    have hcoord (u : L) (hu : u ∈ I) : |σ w (a u) + y.1 z| < (512 : ℝ) ^ v i := by
      have hp := (hI u hu).1 z (Set.mem_univ z)
      change u.val.1 z + y.1 z ∈ Metric.ball (0 : ℝ) (r w : ℝ) at hp
      rw [← ha u, mem_ball_zero_iff, Real.norm_eq_abs] at hp
      have hr' : (r w : ℝ) = (512 : ℝ) ^ v i := by simp [r, w]
      rw [hr'] at hp
      exact hp
    change |σ w (a g - a g₀)| < _
    rw [map_sub, ← add_sub_add_right_eq_sub _ _ (y.1 z)]
    exact (abs_sub _ _).trans_lt (by rw [two_mul]; exact add_lt_add (hcoord g hg) (hcoord g₀ hg₀))

-- A family of shapes with a common weight at most 120000 * d.
private theorem shapes : ∀ᶠ d : ℕ in atTop, ∃ S : ℕ, S ≤ 120000 * d ∧
    ∃ V : Finset (Shape d), 230400 ^ d ≤ V.card ∧
      ∀ v ∈ V, wt v = S ∧ ∀ i, v i < 240000 := by
  filter_upwards [eventually_ge_atTop 1000] with d hd
  have he : (240000 * d + 1) * 24 ^ d ≤ 25 ^ d := by
    induction d, hd using Nat.le_induction with
    | base => decide +kernel
    | succ n hn ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, mul_right_comm]
      apply le_trans _ (Nat.mul_le_mul_right _ ih)
      rw [mul_right_comm (240000 * n + 1)]
      have hnum : (240000 * (n + 1) + 1) * 24 ≤ (240000 * n + 1) * 25 := by linarith
      exact Nat.mul_le_mul_right (24 ^ n) hnum
  let T := Fintype.piFinset fun _ : Fin d => range 240000
  have hT (v : Shape d) (hv : v ∈ T) (i : Fin d) : v i < 240000 :=
    mem_range.mp (Fintype.mem_piFinset.mp hv i)
  have ht : ∀ v ∈ T, wt v ∈ range (240000 * d + 1) := by
    intro v hv
    rw [mem_range, Nat.lt_succ_iff]
    simpa [wt, mul_comm] using (sum_le_sum (s := univ) (fun i _ => (hT v hv i).le))
  have hb : (range (240000 * d + 1)).card * 230400 ^ d ≤ T.card := by
    simp only [T, Fintype.card_piFinset, card_range, prod_const, card_univ, Fintype.card_fin]
    rw [show 230400 = 24 * 9600 by rfl, show 240000 ^ d = (25 * 9600) ^ d by rfl, mul_pow, mul_pow,
      ← mul_assoc]
    exact Nat.mul_le_mul_right _ he
  obtain ⟨s, _, hs⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to ht nonempty_range_add_one hb
  let W := T.filter (fun v => wt v = s)
  by_cases h : s ≤ 120000 * d
  · refine ⟨s, h, W, hs, fun v hv => ⟨(mem_filter.mp hv).2, hT _ (mem_filter.mp hv).1⟩⟩
  let g := fun v : Shape d => fun i => 239999 - v i
  refine ⟨239999 * d - s, by omega, W.image g, ?_, ?_⟩
  · rw [card_image_of_injOn]
    · exact hs
    intro v hv w hw heq
    funext i
    have he' : 239999 - v i = 239999 - w i := congrFun heq i
    have := hT _ (mem_filter.mp hv).1 i
    have := hT _ (mem_filter.mp hw).1 i
    omega
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    have hl : ∀ i ∈ univ, v i ≤ 239999 := fun i _ => Nat.le_of_lt_succ (hT v (mem_filter.mp hv).1 i)
    constructor
    · have hh := (mem_filter.mp hv).2
      unfold wt at *
      simp only [g, sum_tsub_distrib univ hl, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, hh, mul_comm]
    · intro i; dsimp [g]; omega

variable {d S : ℕ}

private def Fits (F : Frame d) (v : Shape d) (x : F.R) : Prop :=
  ∀ i, |F.σ i x| < 2 * 512 ^ v i

-- Upper bound for a finite set in a box with scale factor c.
private theorem pack (F : Frame d) (v : Shape d) (c : ℕ) (B : Finset F.R)
    (hB : ∀ x ∈ B, ∀ i, |F.σ i x| < (c : ℝ) * 512 ^ v i) :
    B.card ≤ (2 * c) ^ d * 512 ^ wt v := by
  let r (i : Fin d) : ℤ := c * 512 ^ v i
  let T := Fintype.piFinset (fun i => Ico (-r i) (r i))
  have hT : T.card = (2 * c) ^ d * 512 ^ wt v := by
    have hr (i : Fin d) : (Ico (-r i) (r i)).card = 2 * c * 512 ^ v i := by
      rw [Int.card_Ico, sub_neg_eq_add, ← two_mul]
      rw [show 2 * r i = ((2 * c * 512 ^ v i : ℕ) : ℤ) by simp [r, mul_assoc], Int.toNat_natCast]
    simp only [T, Fintype.card_piFinset, hr, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin, ← prod_pow_eq_pow_sum, wt, mul_pow]
  rw [← hT]
  apply card_le_card_of_injOn (fun x i => ⌊F.σ i x⌋)
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := abs_lt.mp (hB x hx i)
    rw [mem_Ico, Int.le_floor, Int.floor_lt]
    simpa [r] using And.intro h.1.le h.2
  · intro x _ y _ h
    apply F.sep
    intro i
    have h' : ⌊F.σ i x⌋ = ⌊F.σ i y⌋ := congrFun h i
    have a := Int.floor_le (F.σ i x)
    have b := Int.lt_floor_add_one (F.σ i x)
    rw [h'] at a b
    rw [abs_lt]
    constructor <;> linarith [Int.floor_le (F.σ i y), Int.lt_floor_add_one (F.σ i y)]

private def parts (d k : ℕ) : Finset (Shape d) :=
  ((univ : Finset (Fin d)).finsuppAntidiag k).image (fun f : Fin d →₀ ℕ => ⇑f)

private theorem mem_parts {k : ℕ} {u : Shape d} : u ∈ parts d k ↔ wt u = k := by
  constructor
  · intro h
    obtain ⟨f, hf, rfl⟩ := mem_image.mp h
    exact (mem_finsuppAntidiag.mp hf).1
  · intro h
    refine mem_image.mpr ⟨Finsupp.equivFunOnFinite.symm u, mem_finsuppAntidiag.mpr
      ⟨?_, subset_univ _⟩, ?_⟩
    · simpa only [wt, Finsupp.equivFunOnFinite_symm_apply_apply] using h
    · simp

private theorem parts_card {k : ℕ} (hk : k ≤ d) : (parts d k).card ≤ 4 ^ d := by
  apply card_image_le.trans
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]
  refine (Nat.choose_le_two_pow _ _).trans ?_
  rw [show 4 = 2 ^ 2 by rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem part_le (u : Shape d) {k : ℕ} (h : k ≤ wt u) :
    ∃ t ∈ parts d k, t ≤ u := by
  induction k with
  | zero => exact ⟨0, mem_parts.mpr (by simp [wt]), fun _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨t, ht, htu⟩ := ih (by omega)
    have hw := mem_parts.mp ht
    obtain ⟨i, hi⟩ : ∃ i, t i < u i := by
      by_contra! hn
      have : wt u ≤ wt t := sum_le_sum fun i _ => hn i
      omega
    refine ⟨fun j => t j + if j = i then 1 else 0, mem_parts.mpr ?_, ?_⟩
    · simp [wt, sum_add_distrib, show ∑ j, t j = k from hw]
    · intro j
      by_cases hj : j = i
      · subst j; simpa using hi
      · simpa [hj] using htu j

private theorem wt_sub {t v : Shape d} (h : t ≤ v) : wt (v - t) = wt v - wt t :=
  sum_tsub_distrib _ fun i _ => h i

-- Least admissible exponent in each coordinate, defaulting to zero if none exists.
open Classical in
private def lvl (F : Frame d) (x : F.R) : Shape d := fun i =>
  if h : ∃ n : ℕ, |F.σ i x| < 2 * (512 : ℝ) ^ n then Nat.find h else 0

open Classical in
private theorem lvl_spec (F : Frame d) {x : F.R} {v : Shape d} (h : Fits F v x) :
    lvl F x ≤ v ∧ Fits F (lvl F x) x := by
  constructor <;> intro i <;>
    have hi : ∃ n : ℕ, |F.σ i x| < 2 * (512 : ℝ) ^ n := ⟨v i, h i⟩
  · rw [lvl, dite_eq_left hi]; exact Nat.find_min' hi (h i)
  · rw [lvl, dite_eq_left hi]; exact Nat.find_spec hi

-- Points with at least d spare levels in the box of shape v.
open Classical in
private theorem card_spare_le (F : Frame d) (v : Shape d) (B : Finset F.R)
    (hf : ∀ x ∈ B, Fits F v x) (hb : ∀ x ∈ B, wt (lvl F x) + d ≤ wt v) :
    64 ^ d * B.card ≤ 2 ^ d * 512 ^ wt v := by
  let T := (parts d d).filter (fun t => t ≤ v)
  let C := fun t : Shape d => B.filter (Fits F (v - t))
  have hB : B ⊆ T.biUnion C := by
    intro x hx
    obtain ⟨hl, hl'⟩ := lvl_spec F (hf x hx)
    obtain ⟨t, ht, ht'⟩ := part_le (v - lvl F x) (k := d)
      (by rw [wt_sub hl]; have := hb x hx; omega)
    refine mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨ht, fun i => (ht' i).trans (Nat.sub_le _ _)⟩,
      mem_filter.mpr ⟨hx, ?_⟩⟩
    intro i
    have hi : lvl F x i ≤ (v - t) i := by
      have hh : t i ≤ v i - lvl F x i := ht' i
      have hh' : lvl F x i ≤ v i := hl i
      change lvl F x i ≤ v i - t i
      omega
    exact (hl' i).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by norm_num))
  have hT : T.card ≤ 4 ^ d := (card_filter_le _ _).trans (parts_card le_rfl)
  have hc (t) (ht : t ∈ T) : 512 ^ d * (C t).card ≤ 4 ^ d * 512 ^ wt v := by
    obtain ⟨ht₁, ht₂⟩ := mem_filter.mp ht
    have hdt : wt t ≤ wt v := sum_le_sum fun i _ => ht₂ i
    have he : d + wt (v - t) = wt v := by rw [wt_sub ht₂]; have := mem_parts.mp ht₁; omega
    have hh := pack F (v - t) 2 (C t) (fun x hx => by
      simpa [Fits] using (show Fits F (v - t) x from (mem_filter.mp hx).2))
    apply (Nat.mul_le_mul_left (512 ^ d) hh).trans
    rw [mul_left_comm, ← pow_add, he]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8 ^ d)
  calc
    8 ^ d * (64 ^ d * B.card) = 512 ^ d * B.card := by rw [← mul_assoc, ← mul_pow]; rfl
    _ ≤ 512 ^ d * ∑ t ∈ T, (C t).card :=
      Nat.mul_le_mul_left _ ((card_le_card hB).trans card_biUnion_le)
    _ ≤ ∑ _t ∈ T, 4 ^ d * 512 ^ wt v := by rw [mul_sum]; exact sum_le_sum hc
    _ ≤ 4 ^ d * (4 ^ d * 512 ^ wt v) := by rw [sum_const, smul_eq_mul]; gcongr
    _ = 8 ^ d * (2 ^ d * 512 ^ wt v) := by rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]; rfl

-- For d ≥ 10, a large subset with fewer than d spare levels.
private theorem large_core (F : Frame d) (hd : 10 ≤ d) (v : Shape d) :
    ∃ B : Finset F.R, 2 ^ d * 512 ^ wt v ≤ 36 ^ d * B.card ∧
      ∀ x ∈ B, Fits F v x ∧ wt v < wt (lvl F x) + d := by
  obtain ⟨C, hC, h⟩ := F.dense v
  let p := fun x => wt v < wt (lvl F x) + d
  let B := C.filter p
  let D := C.filter (fun x => ¬p x)
  refine ⟨B, ?_, fun x hx => ⟨hC x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩⟩
  have he : B.card + D.card = C.card := card_filter_add_card_filter_not p
  have hs := card_spare_le F v D (fun x hx => hC x (mem_filter.mp hx).1)
    (fun x hx => le_of_not_gt (mem_filter.mp hx).2)
  have h₁ : 4 * 34 ^ d ≤ 64 ^ d ∧ 4 * 34 ^ d ≤ 3 * 36 ^ d := by
    clear * - hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ, pow_succ, pow_succ]; omega
  have h₂ := (Nat.mul_le_mul_right D.card h₁.1).trans hs
  have h₃ := Nat.mul_le_mul_right B.card h₁.2
  rw [← he, mul_add] at h
  simp only [mul_assoc] at h₂ h₃
  omega

-- Lower bound for a union of boxes of equal weight.
open Classical in
private theorem many_points (F : Frame d) (hd : 10 ≤ d) (V : Finset (Shape d))
    (hV : 230400 ^ d ≤ V.card) (hw : ∀ v ∈ V, wt v = S) :
    ∃ A : Finset F.R, 3200 ^ d * 512 ^ S ≤ A.card ∧ ∀ x ∈ A, ∃ v ∈ V, Fits F v x := by
  choose B hB hb using large_core F hd
  let A := V.biUnion B
  refine ⟨A, ?_, ?_⟩
  · have ho (x : F.R) : (V.filter (fun v => x ∈ B v)).card ≤ 4 ^ d := by
      by_cases h : S - wt (lvl F x) ≤ d
      · apply le_trans _ (parts_card h)
        apply card_le_card_of_injOn (fun v => v - lvl F x)
        · intro v hv
          obtain ⟨hv, hx⟩ := mem_filter.mp hv
          exact mem_parts.mpr (by rw [wt_sub (lvl_spec F (hb v x hx).1).1, hw v hv])
        · intro v hv w hw' he
          have hv' := (lvl_spec F (hb v x (mem_filter.mp hv).2).1).1
          have hw'' := (lvl_spec F (hb w x (mem_filter.mp hw').2).1).1
          funext i
          have hi : v i - lvl F x i = w i - lvl F x i := congrFun he i
          have ha : lvl F x i ≤ v i := hv' i
          have hz : lvl F x i ≤ w i := hw'' i
          omega
      · have hem : V.filter (fun v => x ∈ B v) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro v hv
          obtain ⟨hv, hx⟩ := mem_filter.mp hv
          have := (hb v x hx).2
          rw [hw v hv] at this
          omega
        simp [hem]
    have hsum : ∑ v ∈ V, (B v).card ≤ 4 ^ d * A.card := by
      calc
        _ = ∑ v ∈ V, ∑ x ∈ A, if x ∈ B v then (1 : ℕ) else 0 := by
          refine sum_congr rfl fun v hv => ?_
          rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr
            (show B v ⊆ A from fun x hx => mem_biUnion.mpr ⟨v, hv, hx⟩)]
        _ ≤ ∑ _x ∈ A, 4 ^ d := by
          rw [sum_comm]
          exact sum_le_sum fun x _ => by simpa only [sum_boole, Nat.cast_id] using ho x
        _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 36 ^ d * 4 ^ d)
    calc
      _ = 230400 ^ d * (2 ^ d * 512 ^ S) := by
        rw [← mul_pow, ← mul_assoc, ← mul_pow, ← mul_assoc, ← mul_pow]; rfl
      _ ≤ V.card * (2 ^ d * 512 ^ S) := Nat.mul_le_mul_right _ hV
      _ = ∑ _v ∈ V, 2 ^ d * 512 ^ S := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ V, 36 ^ d * (B v).card := sum_le_sum fun v hv => (hw v hv) ▸ hB v
      _ ≤ _ := by rw [← mul_sum, mul_assoc]; exact Nat.mul_le_mul_left _ hsum
  · intro x hx
    obtain ⟨v, hv, h⟩ := mem_biUnion.mp hx
    exact ⟨v, hv, (hb v x h).1⟩

-- Upper bound for the larger of the sumset and product set in the real image.
open Classical in
private theorem few_sums_products (F : Frame d) (A : Finset F.R)
    (hA : ∀ x ∈ A, ∃ v : Shape d, wt v = S ∧ (∀ i, v i < 240000) ∧ Fits F v x) :
    sumProductMaxCard (A.image F.e) ≤ 3840000 ^ d * 512 ^ (2 * S) := by
  let U := (A + A) ∪ (A * A)
  let T := Fintype.piFinset fun _ : Fin d => range 480000
  let V := T.filter (fun v => wt v = 2 * S)
  let C := fun v : Shape d => U.filter (fun z => ∀ i, |F.σ i z| < 4 * (512 : ℝ) ^ v i)
  have pair (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      x + y ∈ V.biUnion C ∧ x * y ∈ V.biUnion C := by
    obtain ⟨v, hv, hv', h⟩ := hA x hx
    obtain ⟨w, hw, hw', k⟩ := hA y hy
    have ht : v + w ∈ V := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, ?_⟩
      · change v i + w i < 480000
        have := hv' i; have := hw' i; omega
      · unfold wt at *
        simp [sum_add_distrib, hv, hw, two_mul]
    constructor
    · refine mem_biUnion.mpr ⟨v + w, ht, mem_filter.mpr
        ⟨mem_union_left _ (Finset.add_mem_add hx hy), ?_⟩⟩
      intro i
      rw [map_add, Pi.add_apply]
      apply (abs_add_le _ _).trans_lt
      apply (add_lt_add (h i) (k i)).trans_le
      have hl : (512 : ℝ) ^ v i ≤ 512 ^ (v i + w i) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hr : (512 : ℝ) ^ w i ≤ 512 ^ (v i + w i) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · refine mem_biUnion.mpr ⟨v + w, ht, mem_filter.mpr
        ⟨mem_union_right _ (Finset.mul_mem_mul hx hy), ?_⟩⟩
      intro i
      rw [map_mul, abs_mul, Pi.add_apply, pow_add]
      apply (mul_lt_mul_of_nonneg_of_pos' (h i).le (k i) (abs_nonneg _) (by positivity)).trans_le
      exact le_of_eq (by ring)
  have hU : U ⊆ V.biUnion C := by
    intro z hz
    rcases mem_union.mp hz with ha | ha
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp ha
      exact (pair x hx y hy).1
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp ha
      exact (pair x hx y hy).2
  have he : sumProductMaxCard (A.image F.e) ≤ (U.image F.e).card := by
    rw [sumProductMaxCard_eq, ← Finset.image_add, ← Finset.image_mul]
    exact max_le (card_le_card (image_mono F.e subset_union_left))
      (card_le_card (image_mono F.e subset_union_right))
  apply (he.trans card_image_le).trans
  apply (card_le_card hU).trans
  have hc (v) (hv : v ∈ V) : (C v).card ≤ 8 ^ d * 512 ^ (2 * S) := by
    rw [← (mem_filter.mp hv).2]
    apply pack F v 4
    intro z hz i
    simpa using (mem_filter.mp hz).2 i
  apply (card_biUnion_le_card_mul V C _ hc).trans
  apply (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans
  simp only [T, Fintype.card_piFinset, card_range, prod_const, card_univ, Fintype.card_fin,
    ← mul_assoc, ← mul_pow]
  exact le_rfl

private theorem estimate (A : Finset ℝ) (hd : 10 ≤ d) (hS : S ≤ 120000 * d)
    (ha : 3200 ^ d * 512 ^ S ≤ A.card) (hb : sumProductMaxCard A ≤ 3840000 ^ d * 512 ^ (2 * S)) :
    sumProductRatio A ≤ (199999913 : ℝ) / 100000000 := by
  let b : ℝ := 3200 ^ d * 512 ^ S
  have hp : 0 < b := by unfold b; positivity
  have hA : b ≤ A.card := by unfold b; exact_mod_cast ha
  have ha' : 2 ≤ A.card := by
    apply le_trans _ ha
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity : 0 < 512 ^ S))
    exact le_trans (by decide : 2 ≤ 3200 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hcard : (1 : ℝ) < A.card := by exact_mod_cast ha'
  have hmax : 0 < (sumProductMaxCard A : ℝ) := by
    have hn : A.Nonempty := card_pos.mp (by omega)
    have hh : A.card ≤ sumProductMaxCard A := (card_le_card_add_left hn).trans (le_max_left _ _)
    exact_mod_cast (show 0 < sumProductMaxCard A by omega)
  have hm : (sumProductMaxCard A : ℝ) * 2 ^ d ≤ b ^ 2 := by
    have h : (sumProductMaxCard A : ℝ) ≤ 3840000 ^ d * 512 ^ (2 * S) := by exact_mod_cast hb
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ d)).trans
    unfold b
    rw [mul_right_comm, ← mul_pow, mul_pow (3200 ^ d : ℝ), ← pow_mul, ← pow_mul,
      Nat.mul_comm 2 S, Nat.mul_comm d 2, pow_mul (3200 : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) d) (by positivity)
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hb' : b ≤ (2 : ℝ) ^ (12 * d + 9 * S) := by
    rw [pow_add, pow_mul, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) S) (by positivity) (by positivity)
  have h₁ := Real.log_le_log hp hb'
  rw [Real.log_pow] at h₁
  push_cast at h₁
  have hl := Real.log_le_log (by positivity) hm
  rw [Real.log_mul hmax.ne' (by positivity), Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  have hsd : (S : ℝ) ≤ 120000 * d := by exact_mod_cast hS
  rw [sumProductRatio_eq, div_le_iff₀ (Real.log_pos hcard)]
  linarith only [hl, h₁, Real.log_le_log hp hA, mul_le_mul_of_nonneg_right hsd h₂.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h₂.le]

private theorem fromTower (tower : Tower) : bloomSawinSchildkrautZhelezovNumericalUpperBound := by
  by_contra h
  have ht : (199999913 : ℝ) / 100000000 < sumProductExponent := lt_of_not_ge h
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_lt_of_lt_liminf ht
    sumProductLevelMinimum_isBoundedUnder_ge).and (shapes.and (eventually_ge_atTop 10)))
  obtain ⟨d, hd, ⟨F⟩⟩ := frames tower N
  obtain ⟨⟨S, hS, V, hV, hv⟩, hd'⟩ := (hN d hd).2
  obtain ⟨A, ha, hA⟩ := many_points F hd' V hV (S := S) fun v hv' => (hv v hv').1
  have hb := few_sums_products F A (S := S) (by
    intro x hx
    obtain ⟨v, hv', hf⟩ := hA x hx
    exact ⟨v, (hv v hv').1, (hv v hv').2, hf⟩)
  rw [← card_image_of_injective A F.inj] at ha
  have hc : N ≤ (A.image F.e).card := hd.trans ((Nat.lt_two_pow_self (n := d)).le.trans
    ((pow_le_pow_left₀ (by decide : 0 ≤ (2 : ℕ)) (by decide : 2 ≤ (3200 : ℕ)) d).trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 512 ^ S)).trans ha)))
  exact (hN _ hc).1.not_ge ((sumProductLevelMinimum_le_sumProductRatio _).trans
    (estimate _ hd' hS ha hb))

end

/--
**Bloom–Sawin–Schildkraut–Zhelezov numerical upper bound for the real sum-product exponent.** The
real sum-product exponent $C$ satisfies $C \le 199999913/100000000 = 1.99999913$. Here, for a
finite set $A \subset \mathbb{R}$, $A + A$ and $A \cdot A$ are the sets of sums $a + b$ and
products $ab$ with $a, b \in A$, and $M(A) = \max(|A + A|, |A \cdot A|)$; for $n \ge 2$, $m(n)$
is the minimum of $\log M(A) / \log |A|$ over all $A \subset \mathbb{R}$ with $|A| = n$; and
$C = \liminf_{n \to \infty} m(n)$.

Bloom, Sawin, Schildkraut and Zhelezov sketch, in the section "Numerical estimates" of
arXiv:2605.28781, a quantified version of their construction that gives arbitrarily large finite
sets $A \subset \mathbb{R}$ with $M(A) \le |A|^{2 - 0.00000087}$; they call this value
non-optimized. Optimization Problems 84b lists it as the explicit upper bound $1.99999913$.

Source: Paul Erdős and Endre Szemerédi, On sums and products of integers, Studies in Pure
Mathematics (1983), 213-218, https://doi.org/10.1007/978-3-0348-5438-2_19; György Elekes, On the
number of sums and products, Acta Arithmetica 81 (1997), no. 4, 365-367,
https://doi.org/10.4064/aa-81-4-365-367; József Solymosi, On the number of sums and products,
Bulletin of the London Mathematical Society 37 (2005), no. 4, 491-494,
https://doi.org/10.1112/S0024609305004261; József Solymosi, Bounding multiplicative energy by
the sumset, Advances in Mathematics 222 (2009), no. 2, 402-408,
https://doi.org/10.1016/j.aim.2009.04.006; Misha Rudnev and Sophie Stevens, An update on the
sum-product problem, Mathematical Proceedings of the Cambridge Philosophical Society 173 (2022),
no. 2, 411-430, https://arxiv.org/abs/2005.11145; Thomas F. Bloom, A history of the sum-product
problem, https://thomasbloom.org/notes/sumproduct.html; Adam Cushman, A note on the sum-product
problem and the convex sumset problem, arXiv:2512.13849 (2025),
https://arxiv.org/abs/2512.13849; Thomas F. Bloom, Will Sawin, Carl Schildkraut, and Dmitrii
Zhelezov, The sum-product conjecture is false for real numbers, arXiv:2605.28781 (2026),
https://arxiv.org/abs/2605.28781; Optimization Problems, record 84b, Sum-product exponent for
the reals, tables of known upper and lower bounds (source commit
2c1968cd520b60f1cf3cf50749f7285e800e4e15),
https://github.com/teorth/optimizationproblems/blob/2c1968cd520b60f1cf3cf50749f7285e800e4e15/constants/84b.md.
Moved from `OpenConjectures/Combinatorics/RealSumProductExponent`.
-/
public theorem bloomSawinSchildkrautZhelezovNumericalUpperBound_holds :
    bloomSawinSchildkrautZhelezovNumericalUpperBound :=
  fromTower
    MathlibExt.NumberTheory.MartinetTotallyRealTowers.exists_isTotallyReal_abs_discr_le_1156_pow

end MathlibExt.Combinatorics.RealSumProductExponentWanted
