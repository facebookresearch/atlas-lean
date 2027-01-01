/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.Growth
public import MathlibExt.Analysis.ODE.LinearizedSpectralStability
public import MathlibExt.Geometry.TorusCollapse.CoordinateConnection
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Taylor estimates, sign conditions and parametrised curves
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {k d : ℕ} {J : ℕ → ℝ → ℝ} {c r B x : ℝ} {I : Set ℝ}

-- The Taylor polynomial of a given list of derivatives at a centre.
def jetPoly (J : ℕ → ℝ → ℝ) (c : ℝ) (k : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range k, J j c / j.factorial * (x - c) ^ j

private theorem jetPoly_center (J : ℕ → ℝ → ℝ) (c : ℝ) (k : ℕ) : jetPoly J c (k + 1) c = J 0 c := by
  simp [jetPoly, Finset.sum_range_succ']

private theorem jetPoly_deriv (J : ℕ → ℝ → ℝ) (c : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (jetPoly J c (k + 1)) (jetPoly (fun j => J (j + 1)) c k x) x := by
  have h : ∀ j : ℕ, HasDerivAt (fun y => J (j + 1) c / (j + 1).factorial * (y - c) ^ (j + 1))
      (J (j + 1) c / j.factorial * (x - c) ^ j) x := by
    intro j
    convert (((hasDerivAt_id' x).sub_const c).pow (j + 1)).const_mul
      (J (j + 1) c / (j + 1).factorial) using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, mul_one]
    field_simp
  have hd := HasDerivAt.fun_sum (u := Finset.range k) fun j _ => h j
  change HasDerivAt (fun y => jetPoly J c (k + 1) y) _ x
  simpa only [jetPoly, Finset.sum_range_succ', pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one] using hd.add_const (J 0 c)

private theorem jetPoly_error (hI : Convex ℝ I) (hc : c ∈ I) (hr : 0 ≤ r)
    (hsize : ∀ x ∈ I, |x - c| ≤ r)
    (hder : ∀ j < k, ∀ x ∈ I, HasDerivAt (J j) (J (j + 1) x) x)
    (hB : 0 ≤ B) (hbound : ∀ x ∈ I, |J k x| ≤ B) :
    ∀ x ∈ I, |J 0 x - jetPoly J c k x| ≤ B * r ^ k := by
  induction k generalizing J with
  | zero => simpa [jetPoly] using hbound
  | succ k ih =>
    have h₁ := ih (J := fun j => J (j + 1))
      (fun j hj => hder (j + 1) (Nat.succ_lt_succ hj)) hbound
    let f := fun x => J 0 x - jetPoly J c (k + 1) x
    let f' := fun x => J 1 x - jetPoly (fun j => J (j + 1)) c k x
    have hd : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x := fun x hx =>
      ((hder 0 (Nat.succ_pos k) x hx).sub (jetPoly_deriv J c k x)).hasDerivWithinAt
    intro x hx
    have he := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := B * r ^ k)
      (fun z hz => by rw [Real.norm_eq_abs]; exact h₁ z hz) hc hx
    simp only [Real.norm_eq_abs, f, jetPoly_center, sub_self, sub_zero] at he
    rw [pow_succ, ← mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (hsize x hx) (by positivity))

private theorem derivative_between {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ u ∈ Icc a b, HasDerivAt f (g u) u) (ha : |f a| ≤ B) (hb : |f b| ≤ B) :
    ∃ u ∈ Ioo a b, |g u| * (b - a) ≤ 2 * B := by
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  refine ⟨u, hu, ?_⟩
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hab), div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  exact (abs_sub _ _).trans (by linarith)

private theorem monotone_derivative_bound {f g : ℝ → ℝ} (hr : 0 < r)
    (hI : Icc (x - r) (x + r) ⊆ I) (hd : ∀ u ∈ I, HasDerivAt f (g u) u)
    (hm : MonotoneOn g I ∨ AntitoneOn g I)
    (hb : ∀ u ∈ Icc (x - r) (x + r), |f u| ≤ B) : |g x| * r ≤ 2 * B := by
  have hx : x ∈ Icc (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have hL : Icc (x - r) x ⊆ Icc (x - r) (x + r) := Icc_subset_Icc_right hx.2
  have hR : Icc x (x + r) ⊆ Icc (x - r) (x + r) := Icc_subset_Icc_left hx.1
  obtain ⟨a, ha, ha'⟩ := derivative_between (show x - r < x by linarith)
    (fun u hu => hd u (hI (hL hu))) (hb _ (left_mem_Icc.mpr (by linarith))) (hb _ hx)
  obtain ⟨b, hb, hb'⟩ := derivative_between (show x < x + r by linarith)
    (fun u hu => hd u (hI (hR hu))) (hb _ hx) (hb _ (right_mem_Icc.mpr (by linarith)))
  rw [show x - (x - r) = r by ring] at ha'
  rw [add_sub_cancel_left] at hb'
  have haI := hI (hL (Ioo_subset_Icc_self ha))
  have hbI := hI (hR (Ioo_subset_Icc_self hb))
  have hmid : g a ≤ g x ∧ g x ≤ g b ∨ g b ≤ g x ∧ g x ≤ g a := by
    rcases hm with h | h
    · exact Or.inl ⟨h haI (hI hx) ha.2.le, h (hI hx) hbI hb.1.le⟩
    · exact Or.inr ⟨h (hI hx) hbI hb.1.le, h haI (hI hx) ha.2.le⟩
  rw [← le_div_iff₀ hr, abs_le] at ha' hb' ⊢
  rcases hmid with h | h <;> constructor <;> linarith

-- `J 0` is bounded by `B` on `I`, and `J 1, …, J k` are its successive derivatives there, each
-- monotone or antitone.
def TameJets (J : ℕ → ℝ → ℝ) (I : Set ℝ) (k : ℕ) (B : ℝ) : Prop :=
  (∀ x ∈ I, |J 0 x| ≤ B) ∧ (∀ j < k, ∀ x ∈ I, HasDerivAt (J j) (J (j + 1) x) x) ∧
    ∀ j < k, MonotoneOn (J (j + 1)) I ∨ AntitoneOn (J (j + 1)) I

-- If `r > 0`, `j ≤ k` and the window of radius `j * (16 * r)` around `x` lies in `I`, a tame jet
-- satisfies `|J j x| * r ^ j ≤ B / 8 ^ j`.
theorem TameJets.bound (h : TameJets J I k B) (hr : 0 < r) {j : ℕ} (hj : j ≤ k)
    (hI : Icc (x - j * (16 * r)) (x + j * (16 * r)) ⊆ I) :
    |J j x| * r ^ j ≤ B / 8 ^ j := by
  induction j generalizing x with
  | zero => simpa using h.1 x (hI (by simp))
  | succ j ih =>
    have h₁ : Icc (x - 16 * r) (x + 16 * r) ⊆ I := by
      refine (Icc_subset_Icc ?_ ?_).trans hI <;> push_cast <;> nlinarith [Nat.cast_nonneg (α :=
        ℝ) j]
    have h₂ : ∀ u ∈ Icc (x - 16 * r) (x + 16 * r), |J j u| ≤ (B / 8 ^ j) / r ^ j := by
      intro u hu
      rw [le_div_iff₀ (by positivity)]
      apply ih (by omega)
      refine (Icc_subset_Icc ?_ ?_).trans hI <;> push_cast <;> linarith [hu.1, hu.2]
    have h₃ := monotone_derivative_bound (by positivity : 0 < 16 * r) h₁
      (h.2.1 j hj) (h.2.2 j hj) h₂
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h₃
    rw [pow_succ, pow_succ (8 : ℝ), ← div_div, le_div_iff₀ (by norm_num)]
    nlinarith

-- The margin factor for a Taylor window.
def margin (k : ℕ) : ℝ := 1 + k * 16

-- For `r > 0` and `j ≤ k`, the window with the margin factor around `c` contains the window of
-- radius `j * (16 * r)` around every point within `r` of `c`.
theorem inner_margin (hr : 0 < r) {j : ℕ} (hj : j ≤ k)
    (hI : Icc (c - margin k * r) (c + margin k * r) ⊆ I) (hx : x ∈ Icc (c - r) (c + r)) :
    Icc (x - j * (16 * r)) (x + j * (16 * r)) ⊆ I := by
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) hr.le
  unfold margin at hI
  refine (Icc_subset_Icc ?_ ?_).trans hI <;> linarith [hx.1, hx.2]

-- For `B ≥ 0` and `r > 0`, the Taylor polynomial at `c` is within `B / 8 ^ k` of a tame jet at the
-- points within `r` of `c`, if the window of radius `margin k * r` around `c` lies in `I`.
theorem TameJets.error (h : TameJets J I k B) (hB : 0 ≤ B) (hr : 0 < r)
    (hI : Icc (c - margin k * r) (c + margin k * r) ⊆ I) (hx : x ∈ Icc (c - r) (c + r)) :
    |J 0 x - jetPoly J c k x| ≤ B / 8 ^ k := by
  have hsmall : Icc (c - r) (c + r) ⊆ I := by
    intro y hy
    exact inner_margin hr (Nat.zero_le k) hI hy (by simp)
  have hb : ∀ y ∈ Icc (c - r) (c + r), |J k y| ≤ B / 8 ^ k / r ^ k := fun y hy =>
    (le_div_iff₀ (by positivity)).mpr (h.bound hr le_rfl (inner_margin hr le_rfl hI hy))
  have he := jetPoly_error (convex_Icc (c - r) (c + r)) (show c ∈ Icc (c - r) (c + r) from
    ⟨by linarith, by linarith⟩) hr.le (fun y hy => abs_le.mpr (by constructor <;>
      linarith [hy.1, hy.2])) (fun j hj y hy => h.2.1 j hj y (hsmall hy)) (by positivity) hb x hx
  rwa [div_mul_cancel₀ _ (by positivity)] at he

-- The Taylor expansion in coordinates rescaled by a positive radius.
theorem jet_expansion (J : ℕ → ℝ → ℝ) (k : ℕ) (c x : ℝ) (hr : 0 < r) :
    (∑ j : Fin k, J j c / j.val.factorial * r ^ j.val * ((x - c) / r) ^ j.val) =
      jetPoly J c k x := by
  unfold jetPoly
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_pow]; field_simp

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Real

noncomputable section

variable {t k N : ℕ} {A B : Set (Vec 2)} {x y : ℝ}

-- The cutoff distance for the narrow endpoint strips.
def narrow (k : ℕ) : ℝ := ((2 ^ k : ℝ) ^ 3)⁻¹

-- The number of available logarithmic distance bins.
def binCount (k : ℕ) := (1 + k * 16) * (1 + 4 * k) + 1

-- The integer bin index for a positive distance from an endpoint.
def logIndex (k : ℕ) (x : ℝ) := ⌊margin k * (log x - log (narrow k))⌋₊

-- The margin factor is positive.
theorem margin_pos (k : ℕ) : 0 < margin k := by unfold margin; positivity

-- The endpoint cutoff is positive.
theorem narrow_pos (k : ℕ) : 0 < narrow k := by unfold narrow; positivity

private theorem logIndex_lt (hx : narrow k ≤ x)
    (hy : x ≤ 2 * 2 ^ k) : logIndex k x < binCount k := by
  have hp := (narrow_pos _).trans_le hx
  have hlog : log x - log (narrow k) ≤ 1 + 4 * (k : ℝ) := by
    have h₁ := Real.log_le_log hp hy
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h₁
    unfold narrow
    rw [Real.log_inv, Real.log_pow, Real.log_pow]
    push_cast
    have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hnn := mul_nonneg (margin_pos k).le (sub_nonneg.mpr (log_le_log (narrow_pos k) hx))
  unfold logIndex binCount
  rw [Nat.floor_lt hnn]
  push_cast
  have h := mul_le_mul_of_nonneg_left hlog (margin_pos k).le
  unfold margin at h ⊢
  linarith

-- Distances above the cutoff in the same bin have controlled relative separation.
theorem same_logIndex (hx : narrow k ≤ x) (hy : narrow k ≤ y)
    (hxy : logIndex k x = logIndex k y) : x - y ≤ x / margin k := by
  have hp := (narrow_pos _).trans_le hx
  have hq := (narrow_pos _).trans_le hy
  have hm := margin_pos k
  have h₀ : margin k * (log x - log y) ≤ 1 := by
    have h₁ := Nat.lt_floor_add_one (margin k * (log x - log (narrow k)))
    unfold logIndex at hxy
    rw [hxy] at h₁
    have h₂ := Nat.floor_le (mul_nonneg hm.le (sub_nonneg.mpr (log_le_log (narrow_pos k) hy)))
    linarith
  have h₃ := Real.one_sub_inv_le_log_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne', inv_div] at h₃
  have h₄ := (mul_le_mul_of_nonneg_left h₃ hm.le).trans h₀
  field_simp at h₄ ⊢
  linarith

-- Distance to the nearer endpoint for a point of the interval.
def endDistance (a b x : ℝ) := min (x - a) (b - x)

-- The choice of the nearer endpoint, with ties assigned to the left.
def half (a b x : ℝ) : Bool := decide (x - a ≤ b - x)

private theorem endDistance_le {a b x : ℝ} (ha : |a| ≤ 2 ^ k) (hx : |x| ≤ 2 ^ k) :
    endDistance a b x ≤ 2 * 2 ^ k :=
  (min_le_left _ _).trans (by linarith [(abs_le.mp ha).1, (abs_le.mp hx).2])

private theorem endDistance_eq {a b x : ℝ} :
    endDistance a b x = if half a b x then x - a else b - x := by
  simp [endDistance, half, min_def]

-- For two points in the same half of an interval, the distances to the nearer endpoint differ by
-- the distance of the points.
theorem half_distance {a b x y : ℝ} (h : half a b x = half a b y) :
    |x - y| = |endDistance a b x - endDistance a b y| := by
  rw [endDistance_eq, endDistance_eq, h]
  split
  · ring_nf
  · rw [abs_sub_comm x y]; ring_nf

-- A half-interval choice and an optional logarithmic bin index.
abbrev Bin (k : ℕ) := Bool × Option (Fin (binCount k))

-- The interval bin of a point, including the special endpoint bins.
def bin (k : ℕ) (a b x : ℝ) : Bin k :=
  let r := endDistance a b x
  (half a b x, if r < narrow k then none else
    some ⟨logIndex k r % binCount k, Nat.mod_lt _ (Nat.succ_pos _)⟩)

-- For a point of `[a, b]` in an endpoint bin, the distance to the selected endpoint is at most
-- `narrow k`.
theorem bin_none {a b x : ℝ} {s : Bool} (hx : x ∈ Icc a b) (h : bin k a b x = (s, none)) :
    |x - (if s then a else b)| ≤ narrow k := by
  have h₀ : half a b x = s := congrArg Prod.fst h
  have h₁ : endDistance a b x < narrow k := by
    by_contra! hf
    simp [bin, not_lt.mpr hf] at h
  rw [endDistance_eq, h₀] at h₁
  split at h₁ <;> rename_i hg
  · rw [ite_eq_left hg, abs_of_nonneg (sub_nonneg.mpr hx.1)]; exact h₁.le
  · rw [ite_eq_right hg, abs_of_nonpos (sub_nonpos.mpr hx.2)]; linarith

-- When `a` and `x` have absolute value at most `2 ^ k`, a logarithmic bin fixes the nearer endpoint
-- and the bin index, and the distance to that endpoint is at least `narrow k`.
theorem bin_some {a b x : ℝ} {s : Bool} {j : Fin (binCount k)}
    (ha : |a| ≤ 2 ^ k) (hx : |x| ≤ 2 ^ k) (h : bin k a b x = (s, some j)) :
    half a b x = s ∧ narrow k ≤ endDistance a b x ∧ logIndex k (endDistance a b x) = j.val := by
  have hr : narrow k ≤ endDistance a b x := by
    by_contra! h₀
    simp [bin, h₀] at h
  refine ⟨congrArg Prod.fst h, hr, ?_⟩
  have he := congrArg Prod.snd h
  simp only [bin, ite_eq_right (not_lt.mpr hr), Option.some.injEq] at he
  exact (Nat.mod_eq_of_lt (logIndex_lt hr (endDistance_le ha hx))).symm.trans
    (congrArg Fin.val he)

-- The number of interval bins.
def subCount (k : ℕ) := Fintype.card (Bin k)

-- The number of interval bins is twice the logarithmic bin count plus two.
theorem subCount_eq (k : ℕ) : subCount k = 2 * (binCount k + 1) := by
  change Fintype.card (Bool × Option (Fin (binCount k))) = _
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_fin]

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology

noncomputable section

variable {n d k : ℕ} {ι : Type} [Fintype ι] {P : ι → Vec n → ℝ}

-- The indices of tests with nonzero value at the given point.
def active (P : ι → Vec n → ℝ) (x : Vec n) : Finset ι :=
  Finset.univ.filter fun i => P i x ≠ 0

@[simp] private theorem mem_active {x : Vec n} {i : ι} : i ∈ active P x ↔ P i x ≠ 0 := by
  simp [active]

-- A sum of squared products detecting how many tests are nonzero.
def witness (P : ι → Vec n → ℝ) (k : ℕ) (x : Vec n) :=
  ∑ s ∈ Finset.univ.powerset.filter (fun s : Finset ι => k ≤ s.card), (∏ i ∈ s, P i x) ^ 2

private theorem witness_ne {x : Vec n} : witness P k x ≠ 0 ↔ k ≤ (active P x).card := by
  unfold witness
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  push Not
  constructor
  · rintro ⟨s, hs, hp⟩
    have ht : s ⊆ active P x := fun i hi => mem_active.mpr
      ((Finset.prod_ne_zero_iff.mp (show (∏ j ∈ s, P j x) ≠ 0 from
        fun h => hp (by rw [h]; norm_num))) i hi)
    exact (Finset.mem_filter.mp hs).2.trans (Finset.card_le_card ht)
  · intro hk
    exact ⟨active P x, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hk⟩,
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => mem_active.mp hi)⟩

private theorem cost_witness (hP : ∀ i, Cost Finset.univ d (P i)) (k : ℕ) :
    Cost Finset.univ (2 * (Fintype.card ι * d)) (witness P k) := by
  unfold witness
  apply Cost.sum _ (F := fun s x => (∏ i ∈ s, P i x) ^ 2)
  intro s _
  have h := Cost.prod s (w := fun _ => d) (F := P) fun i _ => hP i
  rw [Finset.sum_const, smul_eq_mul] at h
  exact (h.mono (Nat.mul_le_mul_right _ (Finset.card_le_univ _))).pow 2

private theorem active_constant (hP : ∀ i, Continuous (P i)) {T : Set (Vec n)}
    (hc : IsPreconnected T) (hT : ∀ x ∈ T, (active P x).card = k)
    {x y : Vec n} (hx : x ∈ T) (hy : y ∈ T) : active P x = active P y := by
  refine hc.induction₂ (fun x y => active P x = active P y) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy
  intro z hz
  have h : ∀ᶠ w in 𝓝 z, ∀ i ∈ active P z, P i w ≠ 0 :=
    (active P z).eventually_all.mpr fun i hi => (hP i).continuousAt.eventually_ne (mem_active.mp hi)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h, self_mem_nhdsWithin] with w hw hwT
  exact Finset.eq_of_subset_of_card_le (fun i hi => mem_active.mpr (hw i hi))
    (by rw [hT w hwT, hT z hz])

-- Each test vanishes throughout the set or has a constant strict sign there.
def FixedSigns (P : ι → Vec n → ℝ) (T : Set (Vec n)) : Prop :=
  ∀ i, (∀ z ∈ T, P i z = 0) ∨ (∀ z ∈ T, 0 < P i z) ∨ (∀ z ∈ T, P i z < 0)

-- Continuous tests of which a constant number is nonzero have fixed signs on a preconnected set.
theorem signs_of_active (hP : ∀ i, Continuous (P i)) {T : Set (Vec n)}
    (hc : IsPreconnected T) (hT : ∀ x ∈ T, (active P x).card = k) : FixedSigns P T := by
  intro i
  by_cases h : ∃ z ∈ T, P i z = 0
  · obtain ⟨z, hz, hzi⟩ := h
    exact Or.inl fun y hy => by
      by_contra hn
      have hne := mem_active.mpr hn
      rw [active_constant hP hc hT hy hz] at hne
      exact mem_active.mp hne hzi
  · push Not at h
    right
    by_cases hp : ∀ z ∈ T, 0 < P i z
    · exact Or.inl hp
    · push Not at hp
      obtain ⟨z, hz, hzi⟩ := hp
      refine Or.inr fun y hy => ?_
      by_contra! h₀
      obtain ⟨w, hw, hw'⟩ := hc.intermediate_value hz hy (hP i).continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hzi, h₀⟩)
      exact h w hw hw'

-- The slack equation selecting one active-count stratum.
def levelWitness (P : ι → Vec n → ℝ) (k : ℕ) (z : Vec (n + 1)) :=
  witness P (k + 1) (drop z) ^ 2 + (z 0 * witness P k (drop z) - 1) ^ 2

-- A degree bound for the active-count equation.
def levelCost (m d : ℕ) := 2 * (1 + 2 * (m * d))

-- The active-count equation has the asserted degree bound.
theorem cost_levelWitness (hP : ∀ i, Cost Finset.univ d (P i)) (k : ℕ) :
    Cost (shift Finset.univ) (levelCost (Fintype.card ι) d) (levelWitness P k) := by
  exact (((cost_witness hP (k + 1)).drop.mono (Nat.le_add_left _ 1)).pow 2).add
    ((((Cost.proj 0).mul (cost_witness hP k).drop).sub_const 1).pow 2)

private theorem levelWitness_eq {z : Vec (n + 1)} : levelWitness P k z = 0 ↔
    witness P (k + 1) (drop z) = 0 ∧ z 0 * witness P k (drop z) = 1 := by
  unfold levelWitness
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (witness P (k + 1) (drop z)),
      sq_nonneg (z 0 * witness P k (drop z) - 1)]
  · rintro ⟨h, h'⟩; simp [h, h']

-- Projecting the slack equation gives the specified active-count stratum.
theorem active_image (P : ι → Vec n → ℝ) (k : ℕ) :
    {x | (active P x).card = k} = drop '' {z | levelWitness P k z = 0} := by
  ext x
  constructor
  · intro hx
    change (active P x).card = k at hx
    refine ⟨prepend (witness P k x)⁻¹ x, ?_, Fin.tail_cons _ _⟩
    rw [mem_ofPred_eq, levelWitness_eq]; simp only [Fin.tail_cons, Fin.cons_zero]
    exact ⟨by by_contra h; have := witness_ne.mp h; omega,
      inv_mul_cancel₀ (witness_ne.mpr hx.ge)⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h₁, h₂⟩ := levelWitness_eq.mp hz
    have h₃ := witness_ne.mp (right_ne_zero_of_mul_eq_one h₂)
    have h₄ : ¬ k + 1 ≤ (active P (drop z)).card := fun h => witness_ne.mpr h h₁
    exact Nat.le_antisymm (by omega) h₃

-- For `Cost s d f`, a simple-root bound `N` for `s` and degree `max 1 (d + d)` writes the zero set
-- of `f` as a union of `N` preconnected sets, possibly empty.
theorem SimpleBound.pieces {s : Finset (Fin n)} {f : Vec n → ℝ} {N : ℕ}
    (h : SimpleBound s (max 1 (d + d)) N) (hf : Cost s d f) :
    ∃ C : Fin N → Set (Vec n), {x | f x = 0} = ⋃ j, C j ∧ ∀ j, IsPreconnected (C j) := by
  classical
  let Z := {x | f x = 0}
  let D := (fun z => connectedComponentIn Z z) '' Z
  have hex : ∀ c ∈ D, ∃ x ∈ Z, connectedComponentIn Z x = c := fun _ hc => hc
  choose! u hu he using hex
  have hd : D.encard ≤ N := by
    refine h.charge hf u hu ?_
    intro T ht hc a ha b hb h₁ h₂
    exact (he a ha).symm.trans ((connectedComponentIn_eq
      (hc.subset_connectedComponentIn h₁ ht h₂)).trans (he b hb))
  let _ := (finite_of_encard_le_coe hd).fintype
  have hcard : Fintype.card D ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin, ← Set.toFinset_card]
    rw [encard_eq_coe_toFinset_card] at hd
    exact_mod_cast hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let C : Fin N → Set (Vec n) := fun j => if h : ∃ a : D, e a = j then h.choose.val else ∅
  have hC : ∀ a : D, C (e a) = a.val := by
    intro a
    have h : ∃ b : D, e b = e a := ⟨a, rfl⟩
    simp only [C, dite_eq_left h, e.injective h.choose_spec]
  have hD : ∀ j, C j = ∅ ∨ C j ∈ D := by
    intro j
    by_cases hj : ∃ a : D, e a = j
    · obtain ⟨a, rfl⟩ := hj
      rw [hC]; exact Or.inr a.property
    · exact Or.inl (by simp only [C, dite_eq_right hj])
  refine ⟨C, ?_, fun j => ?_⟩
  · ext x
    constructor
    · intro hx
      let a : D := ⟨connectedComponentIn Z x, x, hx, rfl⟩
      exact mem_iUnion.mpr ⟨e a, by rw [hC]; exact mem_connectedComponentIn (show x ∈ Z from hx)⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      rcases hD j with h₀ | ⟨y, -, hy⟩
      · rw [h₀] at hj; exact hj.elim
      · rw [← hy] at hj; exact connectedComponentIn_subset _ _ hj
  · rcases hD j with h₀ | ⟨y, -, hy⟩
    · rw [h₀]; exact isPreconnected_empty
    · rw [← hy]; exact isPreconnected_connectedComponentIn

-- A bound on the number of preconnected pieces in an active-count stratum.
def stratumCount (n m d : ℕ) :=
  rootBound n (n + 1) (max 1 (levelCost m d + levelCost m d))

private theorem stratum_pieces (hP : ∀ i, Cost Finset.univ d (P i)) (k : ℕ) :
    ∃ C : Fin (stratumCount n (Fintype.card ι) d) → Set (Vec n),
      {x | (active P x).card = k} = ⋃ j, C j ∧
      ∀ j, IsPreconnected (C j) ∧ FixedSigns P (C j) := by
  have h := simple_bound (s := shift (Finset.univ : Finset (Fin n))) (r := n) (by simp)
    (max 1 (levelCost (Fintype.card ι) d + levelCost (Fintype.card ι) d))
  obtain ⟨C, he, hc⟩ := h.pieces (cost_levelWitness hP k)
  have he' := active_image P k
  rw [he, image_iUnion] at he'
  refine ⟨fun j => drop '' C j, he', fun j => ?_⟩
  have hpc := (hc j).image drop continuous_id.finTail.continuousOn
  refine ⟨hpc, signs_of_active (fun i => (hP i).diff.continuous) hpc (k := k) ?_⟩
  intro x hx
  exact (show x ∈ {x | (active P x).card = k} by rw [he']; exact mem_iUnion.mpr ⟨j, hx⟩)

-- The total bound on the number of preconnected sign pieces.
def signCount (n m d : ℕ) := (m + 1) * stratumCount n m d

-- Finitely many tests of bounded degree admit a cover of the space by `signCount` preconnected sets
-- on which each test has a fixed sign.
theorem sign_pieces (hP : ∀ i, Cost Finset.univ d (P i)) :
    ∃ C : Fin (signCount n (Fintype.card ι) d) → Set (Vec n), (∀ z, ∃ j, z ∈ C j) ∧
      ∀ j, IsPreconnected (C j) ∧ FixedSigns P (C j) := by
  choose C he hc using stratum_pieces hP
  let E := finProdFinEquiv (m := Fintype.card ι + 1) (n := stratumCount n (Fintype.card ι) d)
  refine ⟨fun j => C (E.symm j).1 (E.symm j).2, fun z => ?_, fun j => hc _ _⟩
  let k : Fin (Fintype.card ι + 1) := ⟨(active P z).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (show z ∈ ⋃ i, C k.val i by rw [← he]; exact rfl)
  exact ⟨E (k, j), by simpa⟩

-- The count of sign pieces grows polynomially for polynomially bounded input data.
theorem Growth.signCount {m d : ℕ → ℕ → ℕ} (hm : Growth m) (hd : Growth d) (n : ℕ) :
    Growth (fun g H => Internal.signCount n (m g H) (d g H)) := by
  have h := (Growth.const 2).mul ((Growth.const 1).add ((Growth.const 2).mul (hm.mul hd)))
  exact (hm.add (.const 1)).mul (((Growth.const 1).max (h.add h)).root n (n + 1))

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology

noncomputable section

variable {d n : ℕ}

export WantedExt.Biology.WilsonCowanStabilityWanted (jacobian)

-- The coordinate matrix of the derivative of a square map: an abbreviation of
-- `WilsonCowanStabilityWanted.jacobian`.
abbrev jac (G : Vec n → Vec n) (z : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  jacobian G z

-- The determinant of the Jacobian matrix.
def detJac (G : Vec n → Vec n) (z : Vec n) := (jac G z).det

-- The Jacobian determinant equals the determinant of the derivative (Mathlib's
-- `LinearMap.det_toMatrix'`).
theorem detJac_eq (G : Vec n → Vec n) (z : Vec n) : detJac G z = (fderiv ℝ G z).det :=
  LinearMap.det_toMatrix' _

private theorem jac_cost {G : Vec n → Vec n} (hG : ∀ i, Cost Finset.univ d (fun z => G z i))
    (i j : Fin n) : Cost Finset.univ d (fun z => jac G z i j) := by
  have hd : Differentiable ℝ G := differentiable_pi.mpr fun i => (hG i).diff
  simp only [jacobian, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  simpa only [fderiv_coord hd] using (hG i).direction (Pi.single j 1)

-- The degree bound of the Jacobian determinant is linear in dimension and degree.
theorem detJac_cost {G : Vec n → Vec n} (hG : ∀ i, Cost Finset.univ d (fun z => G z i)) :
    Cost Finset.univ (n * d) (detJac G) := Cost.det (A := jac G) (jac_cost hG)

-- The vector of Cramer numerators for a given right hand side: Mathlib's `Matrix.cramer` at the
-- Jacobian matrix.
def cramer (G : Vec n → Vec n) (e z : Vec n) := (jac G z).cramer e

private theorem cramer_cost {G : Vec n → Vec n} (hG : ∀ i, Cost Finset.univ d (fun z => G z i))
    (e : Vec n) (j : Fin n) : Cost Finset.univ (n * d) (fun z => cramer G e z j) := by
  simp only [cramer, Matrix.cramer_apply]
  refine Cost.det (A := fun z => (jac G z).updateCol j e) ?_
  intro l m
  by_cases h : m = j
  · simp only [Matrix.updateCol_apply, h, ite_true]; exact .constant _
  · simp only [Matrix.updateCol_apply, ite_eq_right h]; exact jac_cost hG _ _

-- The Cramer vector divided by the Jacobian determinant.
def velocity (G : Vec n → Vec n) (e z : Vec n) := (detJac G z)⁻¹ • cramer G e z

-- At a regular point the derivative maps the velocity to the required vector (Mathlib's
-- `Matrix.mulVec_cramer`, divided by the determinant).
theorem jac_velocity {G : Vec n → Vec n} (e z : Vec n) (hz : detJac G z ≠ 0) :
    fderiv ℝ G z (velocity G e z) = e := by
  have he : fderiv ℝ G z (cramer G e z) = detJac G z • e := by
    simpa only [jac, jacobian, cramer, detJac, LinearMap.toMatrix'_mulVec,
      ContinuousLinearMap.coe_coe] using (jac G z).mulVec_cramer e
  rw [velocity, map_smul, he, inv_smul_smul₀ hz]

-- The map augmenting a system by its initial coordinate.
def augmented (F : Vec (n + 1) → Vec n) (x : Vec (n + 1)) := prepend (x 0) (F x)

-- A point on the first coordinate axis.
def axis (n : ℕ) (t : ℝ) := prepend t (0 : Vec n)

-- The derivative of the axis parametrisation is the first coordinate vector.
theorem axis_deriv (t : ℝ) : HasDerivAt (axis n) (axis n 1) t := by
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact hasDerivAt_id' t
  | succ i => simp only [axis, Fin.cons_succ]; exact hasDerivAt_const _ _

-- An axis value prescribes the initial coordinate and sets the system to zero (Mathlib's
-- `Fin.cons_inj`).
theorem augmented_axis {F : Vec (n + 1) → Vec n} {z : Vec (n + 1)} {t : ℝ} :
    augmented F z = axis n t ↔ z 0 = t ∧ F z = 0 := by
  simp only [augmented, axis, funext_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

-- At a point `z` with invertible derivative, a continuously differentiable map `G` has a local
-- section over a continuous path `l` with `l t = G z` and derivative `v` at `t`; its derivative at
-- `t` is given by Cramer's rule.
theorem inverse_branch {G : Vec n → Vec n} (hG : ContDiff ℝ 1 G) {z : Vec n}
    (hz : detJac G z ≠ 0) {l : ℝ → Vec n} {t : ℝ} {v : Vec n} (hl : HasDerivAt l v t)
    (hlc : Continuous l) (he : G z = l t) :
    ∃ u : ℝ → Vec n, u t = z ∧ HasDerivAt u (velocity G v z) t ∧
      ∀ᶠ r in 𝓝 t, (G (u r) = l r ∧ detJac G (u r) ≠ 0) ∧ ContinuousAt u r := by
  let L := fderiv ℝ G z
  have hk : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr ((det_ne_iff L).mp
    ((detJac_eq G z) ▸ hz))
  have hr : L.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  let e := ContinuousLinearEquiv.ofBijective L hk hr
  have hd : HasFDerivAt G (e : Vec n →L[ℝ] Vec n) z :=
    (hG.differentiable one_ne_zero z).hasFDerivAt
  have hs := hG.contDiffAt.hasStrictFDerivAt hd one_ne_zero
  let w := hs.localInverse G e z
  have hw : HasFDerivAt w (e.symm : Vec n →L[ℝ] Vec n) (l t) :=
    he ▸ hs.to_localInverse.hasFDerivAt
  have he' : e.symm v = velocity G v z :=
    e.injective ((e.apply_symm_apply v).trans (jac_velocity v z hz).symm)
  have hu : w (l t) = z := by rw [← he]; exact hs.localInverse_apply_image
  refine ⟨w ∘ l, hu, ?_, ?_⟩
  · rw [← he']; exact hw.comp_hasDerivAt t hl
  · have hev : ∀ᶠ y in 𝓝 (l t), G (w y) = y := he ▸ hs.eventually_right_inverse
    have hc : Continuous (detJac G) := by
      simp_rw [show detJac G = fun x => (fderiv ℝ G x).det from funext (detJac_eq G)]
      exact ContinuousLinearMap.continuous_det.comp (hG.continuous_fderiv one_ne_zero)
    let φ := hs.toOpenPartialHomeomorph G
    have ht : l t ∈ φ.target := he ▸ hs.image_mem_toOpenPartialHomeomorph_target
    have hne : ∀ᶠ r in 𝓝 t, detJac G (w (l r)) ≠ 0 :=
      (hc.continuousAt.comp (hw.continuousAt.comp hl.continuousAt)).eventually_ne
        (by simpa only [Function.comp_apply, hu] using hz)
    filter_upwards [hl.continuousAt.eventually hev, hne,
      hl.continuousAt (φ.open_target.mem_nhds ht)] with r hr hn hφ
    exact ⟨⟨hr, hn⟩, (φ.continuousAt_symm hφ).comp hlc.continuousAt⟩

-- The regular locus of a system with the initial coordinate as parameter.
def regular (F : Vec (n + 1) → Vec n) :=
  {z | F z = 0} ∩ {z | detJac (augmented F) z ≠ 0}

private theorem regular_section {F : Vec (n + 1) → Vec n} (hG : ContDiff ℝ 1 (augmented F))
    {T : Set (Vec (n + 1))} (hc : IsPreconnected T) (hT : T ⊆ regular F) :
    ∃ u : ℝ → Vec (n + 1), ∀ z ∈ T, u (z 0) = z ∧
      HasDerivAt u (velocity (augmented F) (axis n 1) z) (z 0) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ => 0, by simp⟩
  let U := connectedComponentIn (regular F) z₀
  let p : Vec (n + 1) → ℝ := fun z => z 0
  have hTU : T ⊆ U := hc.subset_connectedComponentIn hz₀ hT
  have hop : IsOpen {z | detJac (augmented F) z ≠ 0} := by
    simp_rw [detJac_eq]
    exact isOpen_ne_fun (ContinuousLinearMap.continuous_det.comp
        (hG.continuous_fderiv one_ne_zero)) continuous_const
  have hinj : InjOn p U := injOn_regular_curve p F (continuous_apply 0) hG hop
    (fun x hx => by rw [← detJac_eq]; exact hx) isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _)
  let u := Function.invFunOn p U
  refine ⟨u, fun z hz => ⟨hinj.leftInvOn_invFunOn (hTU hz), ?_⟩⟩
  obtain ⟨w, hw, hw', hw''⟩ := inverse_branch hG (hT hz).2 (axis_deriv (z 0))
    (Continuous.finCons continuous_id continuous_const) (augmented_axis.mpr ⟨rfl, (hT hz).1⟩)
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hw''
  have hwc : ContinuousOn w (Ioo a b) := fun _ hy => (hs hy).2.continuousWithinAt
  have hsub : w '' Ioo a b ⊆ regular F := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(augmented_axis.mp (hs ht).1.1).2, (hs ht).1.2⟩
  have hsub' := (isPreconnected_Ioo.image w hwc).subset_connectedComponentIn
    (show z ∈ w '' Ioo a b from ⟨z 0, hab, hw⟩) hsub
  rw [← connectedComponentIn_eq (hTU hz)] at hsub'
  apply hw'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hab] with t ht
  have he : p (w t) = t := (augmented_axis.mp (hs ht).1.1).1
  exact (congrArg u he.symm).trans (hinj.leftInvOn_invFunOn (hsub' (mem_image_of_mem _ ht)))

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {n d q : ℕ} {s : Finset (Fin n)} {p : Vec n → ℝ} {V : Vec n → Vec n}

-- Allowing exponentials of all coordinates preserves a cost bound.
theorem Cost.univ (hp : Cost s d p) : Cost Finset.univ d p := by
  induction hp with
  | const => exact .const _
  | proj i => exact .proj i
  | @exp i _ => exact .exp (Finset.mem_univ i)
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ h ih => exact ih.mono h

export MathlibExt.Geometry.TorusCollapse (partialD)

-- The derivative of a scalar function at each point in the direction of a vector field:
-- `TorusCollapse.partialD` in the direction that the field has at that point.
def along (V : Vec n → Vec n) (p : Vec n → ℝ) (x : Vec n) :=
  partialD (V x) p x

-- The derivative along a vector field expands as a sum of coordinate derivatives.
theorem along_eq (V : Vec n → Vec n) (p : Vec n → ℝ) (x : Vec n) :
    along V p x = ∑ i, V x i * fderiv ℝ p x (Pi.single i 1) := by
  have h : V x = ∑ i, V x i • (Pi.single i 1 : Vec n) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  unfold along partialD
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul]

-- Differentiation along a bounded-cost field increases the degree by at most its cost.
private theorem Cost.along (hp : Cost s d p) (hV : ∀ i, Cost s q (fun x => V x i)) :
    Cost s (q + d) (Internal.along V p) := by
  rw [funext (along_eq V p)]
  exact Cost.sum _ (F := fun i x => V x i * fderiv ℝ p x (Pi.single i 1)) fun i _ =>
    (hV i).mul (hp.direction _)

-- Iterated differentiation along the field has a linear degree bound in the order.
theorem Cost.iter_along (hp : Cost s d p) (hV : ∀ i, Cost s q (fun x => V x i)) (j : ℕ) :
    Cost s (j * q + d) ((Internal.along V)^[j] p) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Function.iterate_succ_apply', show (j + 1) * q + d = q + (j * q + d) by ring]
    exact ih.along hV

-- For functions and fields of bounded degree, the next iterated derivative along the field is, on a
-- trajectory, the time derivative of the preceding one.
theorem branch_jet {u : ℝ → Vec n} {t : ℝ} (hu : HasDerivAt u (V (u t)) t)
    (hp : Cost s d p) (hV : ∀ i, Cost s q (fun x => V x i)) (j : ℕ) :
    HasDerivAt (fun r => (along V)^[j] p (u r)) ((along V)^[j + 1] p (u t)) t := by
  rw [Function.iterate_succ_apply']
  exact ((hp.iter_along hV j).diff _).hasFDerivAt.comp_hasDerivAt _ hu

variable {G : Vec n → Vec n}

-- The extension of a point by a reciprocal Jacobian determinant.
def extended (G : Vec n → Vec n) (z : Vec n) := prepend (detJac G z)⁻¹ z

-- The velocity field in the space extended by a reciprocal determinant.
def flow (G : Vec n → Vec n) (e : Vec n) (x : Vec (n + 1)) :=
  prepend (-(x 0 ^ 3 * along (cramer G e) (detJac G) (drop x))) (x 0 • cramer G e (drop x))

-- A degree bound for the extended velocity field.
def flowDegree (n d : ℕ) := 3 + (n * d + n * d)

-- The extended velocity coordinates have the stated degree bound.
theorem flow_cost (hG : ∀ i, Cost Finset.univ d (fun z => G z i)) (e : Vec n) (j : Fin (n + 1)) :
    Cost Finset.univ (flowDegree n d) (fun x => flow G e x j) := by
  cases j using Fin.cases with
  | zero =>
    simp only [flow, Fin.cons_zero]
    have h := ((detJac_cost hG).along (cramer_cost hG e)).drop.univ
    simpa only [neg_one_mul, mul_one, flowDegree] using (((Cost.proj 0).pow 3).mul h).const_mul (-1)
  | succ j =>
    simp only [flow, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    exact ((Cost.proj 0).mul (cramer_cost hG e j).drop.univ).mono (by unfold flowDegree; omega)

private theorem extended_deriv {u : ℝ → Vec n} {e : Vec n} {t : ℝ}
    (hG : ∀ i, Cost Finset.univ d (fun z => G z i)) (hz : detJac G (u t) ≠ 0)
    (hu : HasDerivAt u (velocity G e (u t)) t) :
    HasDerivAt (extended G ∘ u) (flow G e (extended G (u t))) t := by
  have hd := ((detJac_cost hG).diff _).hasFDerivAt.comp_hasDerivAt t hu
  have hi := hd.inv hz
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Function.comp_apply, extended, flow, Fin.cons_zero, Fin.tail_cons, along, partialD]
    convert hi using 1 <;> try rfl
    simp only [velocity, map_smul, smul_eq_mul, Function.comp_apply]
    field_simp
  | succ j =>
    simp only [Function.comp_apply, extended, flow, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
    exact hasDerivAt_pi.mp hu j

-- The lifted regular locus with the reciprocal determinant constraint.
def chartSet (F : Vec (n + 1) → Vec n) := {w | slack F (detJac (augmented F)) w = 0}

-- A chart point is the extension of a regular point.
theorem chart_mem {F : Vec (n + 1) → Vec n} {w : Vec (n + 2)} (hw : w ∈ chartSet F) :
    drop w ∈ regular F ∧ extended (augmented F) (drop w) = w := by
  obtain ⟨hf, hd⟩ := slack_eq_zero.mp hw
  have hn := right_ne_zero_of_mul_eq_one hd
  refine ⟨⟨hf, hn⟩, ?_⟩
  have he : (detJac (augmented F) (drop w))⁻¹ = w 0 := by
    exact mul_right_cancel₀ hn ((inv_mul_cancel₀ hn).trans hd.symm)
  rw [extended, he]
  exact Fin.cons_self_tail w

-- Every regular point extends to a chart point.
theorem extended_mem {F : Vec (n + 1) → Vec n} {z : Vec (n + 1)} (hz : z ∈ regular F) :
    extended (augmented F) z ∈ chartSet F := by
  apply slack_eq_zero.mpr
  simp only [extended, Fin.tail_cons, Fin.cons_zero]
  exact ⟨hz.1, inv_mul_cancel₀ hz.2⟩

-- For an augmented system of bounded degree and a preconnected subset of its lifted chart, a
-- section over the initial coordinate passes through every point of the subset with the prescribed
-- velocity.
theorem chart_section {F : Vec (n + 1) → Vec n}
    (hG : ∀ i, Cost Finset.univ d (fun z => augmented F z i))
    {T : Set (Vec (n + 2))} (hc : IsPreconnected T) (hT : T ⊆ chartSet F) :
    ∃ u : ℝ → Vec (n + 2), ∀ w ∈ T, u (drop w 0) = w ∧
      HasDerivAt u (flow (augmented F) (axis n 1) w) (drop w 0) := by
  have h₁ : drop '' T ⊆ regular F := by
    rintro _ ⟨w, hw, rfl⟩
    exact (chart_mem (hT hw)).1
  obtain ⟨u, hu⟩ := regular_section (contDiff_pi.mpr fun i => (hG i).smooth)
    (hc.image drop continuous_id.finTail.continuousOn) h₁
  refine ⟨extended (augmented F) ∘ u, fun w hw => ?_⟩
  obtain ⟨he, hd⟩ := hu _ (mem_image_of_mem _ hw)
  obtain ⟨hz, ha⟩ := chart_mem (hT hw)
  have he' := (congrArg (extended (augmented F)) he).trans ha
  refine ⟨he', ?_⟩
  have h' := extended_deriv (u := u) (t := drop w 0) (e := axis n 1) hG
    (by rw [he]; exact hz.2) (by rw [he]; exact hd)
  rwa [he'] at h'

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {n d k q t : ℕ} {I : Set ℝ} {J : ℕ → ℝ → ℝ}

-- On an interval, a bounded function whose derivatives of orders `2` to `k + 1` have fixed weak
-- signs gives a tame jet of order `k`.
theorem tame_of_sign {B : ℝ} (hi : I.OrdConnected)
    (hb : ∀ x ∈ I, |J 0 x| ≤ B)
    (hd : ∀ j ≤ k, ∀ x ∈ I, HasDerivAt (J j) (J (j + 1) x) x)
    (hs : ∀ j < k, (∀ x ∈ I, J (j + 2) x ≤ 0) ∨ (∀ x ∈ I, 0 ≤ J (j + 2) x)) :
    TameJets J I k B := by
  refine ⟨hb, fun j hj => hd j hj.le, fun j hj => ?_⟩
  have hc : ContinuousOn (J (j + 1)) I := fun x hx => (hd _ hj x hx).continuousAt.continuousWithinAt
  have he : ∀ x ∈ interior I, HasDerivWithinAt (J (j + 1)) (J (j + 2) x) (interior I) x :=
    fun x hx => (hd _ hj x (interior_subset hx)).hasDerivWithinAt
  rcases hs j hj with h | h
  · exact Or.inr (antitoneOn_of_hasDerivWithinAt_nonpos hi.convex hc he
      fun x hx => h x (interior_subset hx))
  · exact Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg hi.convex hc he
      fun x hx => h x (interior_subset hx))

-- The velocity field of the lifted chart in the initial coordinate direction.
def chartFlow (F : Vec (n + 1) → Vec n) := flow (augmented F) (axis n 1)

variable {F : Vec (n + 1) → Vec n}

-- The chart equation has a uniform degree bound.
theorem chart_cost (hG : ∀ j, Cost Finset.univ d (fun z => augmented F z j)) :
    Cost Finset.univ (2 * max (1 + (n + 1) * d) d) (slack F (detJac (augmented F))) := by
  have hF : ∀ i, Cost Finset.univ d (fun z => F z i) := fun i => by
    simpa only [augmented, Fin.cons_succ] using hG i.succ
  exact (cost_slack hF (detJac_cost hG)).univ

-- On a fixed-sign piece each test has a fixed weak sign.
theorem FixedSigns.either {ι : Type} {P : ι → Vec n → ℝ} {T : Set (Vec n)}
    (h : FixedSigns P T) (i : ι) : (∀ z ∈ T, P i z ≤ 0) ∨ (∀ z ∈ T, 0 ≤ P i z) := by
  rcases h i with h | h | h
  · exact Or.inl fun z hz => (h z hz).le
  · exact Or.inr fun z hz => (h z hz).le
  · exact Or.inl fun z hz => (h z hz).le

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
