/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.CoalescingBrownian
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import MathlibExt.Probability.Process.BrownianStoppedLikelihood
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.BrownianHittingTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# A weak law for the site frequency spectrum of coalescing Brownian motion

`ProbabilityTheory.CoalescingBrownian.totalLength_weakLaw` shows that, for coalescing Brownian
particles started from the grid with spacing `1 / n` on the line or on the circle, `n` times the
total length of the branches supporting exactly `m ≥ 1` particles converges to one in probability.

The proof uses one kernel for both geometries: the bounded continuous even solution of `f'' = a² f`
away from
collision points with boundary value `f 0 = 1`, which is `exp (-a |x|)` on the line and a
hyperbolic cosine on the circle. Along the gap of two labels, discounted at rate `a²`, it is a
martingale until they meet (and, given all drivers below a fixed label `J`, when stopped at the
first of the horizon `T`, mutual collision, or either label hitting a label below `J`). This
controls the discounted time that two labels spend together, and the
second difference in the two endpoints controls the time for which a run is one block. Hence an
inner run has mean length at most `1 / n²`. With `x = n ^ (1 / 16)`, parameter `a = n / x`
(time-discount rate `a²`) and time
horizon `x⁴ / n²`, the discounted sum over the runs away from the ends has mean and second moment
tending to one after scaling, because distant runs are almost uncorrelated and near ones are
short. The runs at the ends have a neighbouring unit gap, which closes well before time `1 / n`.

## Main results

* `ProbabilityTheory.CoalescingBrownian.totalLength_weakLaw`

Source: Y. Shuai, “The site frequency spectrum for coalescing Brownian motion”,
*Stochastic Processes and their Applications* 180 (2025), 104521, Theorem 1.1.
Numbering is that of arXiv:2308.07533v1.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.CoalescingBrownian

section Paths

variable {n : ℕ} {E : Type*}

private lemma attach_ne (y : Fin n → ℝ≥0 → E) {j k : Fin n} (h : k ≠ j) :
    attachPath y j k = y k := by
  simp [attachPath, h]

private lemma attach_congr {y z : Fin n → ℝ≥0 → E} {j : Fin n} (h : ∀ k ≤ j, y k = z k) :
    attachPath y j j = attachPath z j j := by
  classical
  have h₁ (t : ℝ≥0) : (∃ k < j, y j t = y k t) ↔ ∃ k < j, z j t = z k t :=
    exists_congr fun k => and_congr_right fun hk => by rw [h j le_rfl, h k hk.le]
  have h₂ (t : ℝ≥0) : (Finset.univ.filter fun k => k < j ∧ y j t = y k t) =
      Finset.univ.filter fun k => k < j ∧ z j t = z k t :=
    Finset.filter_congr fun k _ => and_congr_right fun hk => by rw [h j le_rfl, h k hk.le]
  funext t
  simp only [attachPath, Function.update_self, h₁, h₂]
  split
  · rename_i hne
    rw [h _ (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1.le, h j le_rfl]
  · rw [h j le_rfl]

private lemma fold_of_notMem (l : List (Fin n)) (y : Fin n → ℝ≥0 → E) {k : Fin n} (h : k ∉ l) :
    l.foldl attachPath y k = y k := by
  induction l generalizing y with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, attach_ne y h.1]

-- Label `j` sees the final paths of the lower labels and its own input path.
private lemma coalesce_eq (x : Fin n → ℝ≥0 → E) (j : Fin n) :
    coalesce x j = attachPath (fun k => if k < j then coalesce x k else x k) j j := by
  obtain ⟨l, r, hlr⟩ := List.append_of_mem (List.mem_finRange j)
  have hp := List.pairwise_lt_finRange n
  rw [hlr, List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨-, ⟨hr, -⟩, hl⟩ := hp
  have key (k : Fin n) (hk : k ∉ r) :
      coalesce x k = attachPath (l.foldl attachPath x) j k := by
    rw [coalesce, hlr, List.foldl_append, List.foldl_cons, fold_of_notMem r _ hk]
  rw [key j fun h => (hr j h).false]
  apply attach_congr
  intro k hk
  rcases hk.eq_or_lt with rfl | hk
  · rw [ite_eq_right (lt_irrefl _), fold_of_notMem l x fun h => (hl k h k (.head _)).false]
  · rw [ite_eq_left hk, key k fun h => (hr k h).not_gt hk, attach_ne _ hk.ne]

variable [TopologicalSpace E] [T2Space E]

private lemma attach_cases {y : Fin n → ℝ≥0 → E} {j : Fin n} (hc : ∀ k ≤ j, Continuous (y k)) :
    ((∀ t, ∀ k < j, y j t ≠ y k t) ∧ attachPath y j j = y j) ∨
    ∃ τ, ∃ k < j, y j τ = y k τ ∧ (∀ u < τ, ∀ i < j, y j u ≠ y i u) ∧
      (∀ u ≤ τ, attachPath y j j u = y j u) ∧ ∀ u, τ ≤ u → attachPath y j j u = y k u := by
  classical
  let K : Set ℝ≥0 := {t | ∃ k < j, y j t = y k t}
  rcases K.eq_empty_or_nonempty with he | hne
  · have h (t : ℝ≥0) (k : Fin n) (hk : k < j) : y j t ≠ y k t := fun h =>
      he.subset (show t ∈ K from ⟨k, hk, h⟩)
    exact .inl ⟨h, congrFun (attachPath_of_no_contact y j fun t ⟨k, hk, e⟩ => h t k hk e) j⟩
  have hK : IsClosed K := by
    have : K = ⋃ k ∈ {k | k < j}, {t | y j t = y k t} := by ext; simp [K]
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun k hk =>
      isClosed_eq (hc j le_rfl) (hc k (le_of_lt hk))
  have hτ : IsLeast K (sInf K) := hK.isLeast_csInf hne (OrderBot.bddBelow _)
  let I := Finset.univ.filter fun k => k < j ∧ y j (sInf K) = y k (sInf K)
  have hI : I.Nonempty := by
    obtain ⟨k, hk, e⟩ := hτ.1
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, e⟩⟩
  have hm := (Finset.mem_filter.mp (I.min'_mem hI)).2
  have hleast : IsLeast {k | k < j ∧ y j (sInf K) = y k (sInf K)} (I.min' hI) :=
    ⟨hm, fun k hk => I.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩
  have after (u : ℝ≥0) (hu : sInf K ≤ u) := attachPath_after y hτ hleast hu
  refine .inr ⟨sInf K, I.min' hI, hm.1, hm.2, fun u hu i hi e => ?_, fun u hu => ?_, after⟩
  · exact (hτ.2 ⟨i, hi, e⟩).not_gt hu
  · rcases hu.eq_or_lt with rfl | hu
    · rw [after _ le_rfl, hm.2]
    · simp only [attachPath, Function.update_self]
      change (if h : I.Nonempty then if sInf K ≤ u then y (I.min' h) u else y j u else y j u) = _
      rw [dite_eq_left hI, ite_eq_right hu.not_ge]

-- The recursion in the form used below: either no lower path is ever met, or the path is
-- its own input up to a first contact and a lower path from then on.
private lemma coalesce_cases {x : Fin n → ℝ≥0 → E} (hx : ∀ k, Continuous (x k)) (j : Fin n)
    (hc : ∀ k < j, Continuous (coalesce x k)) :
    ((∀ t, ∀ k < j, x j t ≠ coalesce x k t) ∧ coalesce x j = x j) ∨
    ∃ τ, ∃ k < j, x j τ = coalesce x k τ ∧ (∀ u < τ, ∀ i < j, x j u ≠ coalesce x i u) ∧
      (∀ u ≤ τ, coalesce x j u = x j u) ∧ ∀ u, τ ≤ u → coalesce x j u = coalesce x k u := by
  have h := attach_cases (y := fun k => if k < j then coalesce x k else x k) (j := j) (by
    intro k _
    by_cases h : k < j
    · simpa only [h, ite_true] using hc k h
    · simpa only [h, ite_false] using hx k)
  rw [← coalesce_eq x j] at h
  have hj : (if j < j then coalesce x j else x j) = x j := ite_eq_right (lt_irrefl _)
  simp only [hj] at h
  have hl {t : ℝ≥0} : (∀ k < j, x j t ≠ (if k < j then coalesce x k else x k) t) ↔
      ∀ k < j, x j t ≠ coalesce x k t :=
    forall₂_congr fun k hk => by rw [ite_eq_left hk]
  simp only [hl] at h
  rcases h with h | ⟨τ, k, hk, h₁, h₂, h₃, h₄⟩
  · exact .inl h
  · simp only [ite_eq_left hk] at h₁ h₄
    exact .inr ⟨τ, k, hk, h₁, h₂, h₃, h₄⟩

private lemma continuous_coalesce {x : Fin n → ℝ≥0 → E} (hx : ∀ k, Continuous (x k))
    (j : Fin n) : Continuous (coalesce x j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases coalesce_cases hx j ih with ⟨-, h⟩ | ⟨τ, k, hk, h₁, -, h₃, h₄⟩
    · rw [h]; exact hx j
    · have : coalesce x j = fun u => if u ≤ τ then x j u else coalesce x k u := by
        funext u
        split
        · exact h₃ u ‹_›
        · exact h₄ u (le_of_not_ge ‹_›)
      rw [this]
      exact (hx j).if_le (ih k hk) continuous_id continuous_const fun u hu => by
        change u = τ at hu; rw [hu, h₁]

private lemma merged_lt {x : Fin n → ℝ≥0 → E} (hx : ∀ k, Continuous (x k)) (j : Fin n) :
    ∀ i < j, ∀ s t, s ≤ t → coalesce x i s = coalesce x j s →
      coalesce x i t = coalesce x j t := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro i hi s t hst he
    rcases coalesce_cases hx j (fun k _ => continuous_coalesce hx k) with
      ⟨h, h'⟩ | ⟨τ, k, hk, h₁, h₂, h₃, h₄⟩
    · rw [h'] at he; exact (h s i hi he.symm).elim
    · have hs : τ ≤ s := by
        by_contra! hs
        rw [h₃ s hs.le] at he
        exact h₂ s hs i hi he.symm
      rw [h₄ s hs] at he
      rw [h₄ t (hs.trans hst)]
      rcases lt_trichotomy i k with h | rfl | h
      · exact ih k hk i h s t hst he
      · rfl
      · exact (ih i hi k h s t hst he.symm).symm

private lemma merged {x : Fin n → ℝ≥0 → E} (hx : ∀ k, Continuous (x k)) {i j : Fin n}
    {s t : ℝ≥0} (hst : s ≤ t) (h : coalesce x i s = coalesce x j s) :
    coalesce x i t = coalesce x j t := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact merged_lt hx j i hij s t hst h
  · rfl
  · exact (merged_lt hx i j hij s t hst h.symm).symm

-- The least label of a block has followed its own input so far.
private lemma eq_input {x : Fin n → ℝ≥0 → E} (hx : ∀ k, Continuous (x k)) {j : Fin n} {t : ℝ≥0}
    (h : ∀ k < j, coalesce x k t ≠ coalesce x j t) : coalesce x j t = x j t := by
  rcases coalesce_cases hx j (fun k _ => continuous_coalesce hx k) with
    ⟨-, h'⟩ | ⟨τ, k, hk, -, -, h₃, h₄⟩
  · rw [h']
  · rcases le_total t τ with ht | ht
    · exact h₃ t ht
    · exact (h k hk (h₄ t ht).symm).elim

private lemma coalesce_start {x : Fin n → ℝ≥0 → E} (hx : ∀ k, Continuous (x k)) (j : Fin n) :
    coalesce x j 0 = x j 0 := by
  rcases coalesce_cases hx j (fun k _ => continuous_coalesce hx k) with
    ⟨-, h'⟩ | ⟨τ, k, hk, -, -, h₃, -⟩
  · rw [h']
  · exact h₃ 0 bot_le

end Paths

section Covers

/-- What the argument uses of the line and of the circle: a projection `proj` from lifted
coordinates, the range of a lifted gap until it closes, and an even kernel that solves
`f'' = a² f` between two consecutive zeros of the projection. -/
private structure Cover (E : Type) [NormedAddCommGroup E] where
  proj : ℝ →+ E
  cont : Continuous proj
  wraps : Prop
  range : ∀ D : ℝ≥0 → ℝ, Continuous D → 0 < D 0 → D 0 < 1 →
    (∀ s t, s ≤ t → proj (D s) = 0 → proj (D t) = 0) →
    ∀ t, 0 ≤ D t ∧ (wraps → D t ≤ 1) ∧ (proj (D t) = 0 → D t = 0 ∨ wraps ∧ D t = 1)
  ker : ℝ → E → ℝ
  ker_cont : ∀ a, Continuous (ker a)
  ker_nonneg : ∀ a y, 0 ≤ ker a y
  ker_le : ∀ a y, 0 ≤ a → ker a y ≤ 1
  ker_zero : ∀ a, ker a 0 = 1
  cell : ∀ a, ∃ c : ℝ → ℤ, Measurable c ∧ ∃ A B : ℤ → ℝ, ∀ w : ℝ≥0 → ℝ, Continuous w →
    ∀ s t, s ≤ t → (∀ u, s ≤ u → u < t → proj (w u) ≠ 0) →
      ker a (proj (w t)) = A (c (w s)) * Real.exp (a * w t) +
        B (c (w s)) * Real.exp (-a * w t)
  start : ∀ a, 0 ≤ a → ∃ α, 0 ≤ α ∧ α ≤ Real.exp (-a) ∧ α ≤ 1 / 2 ∧ ∀ x, 0 ≤ x → x ≤ 1 →
    ker a (proj x) = α * Real.exp (a * x) + (1 - α) * Real.exp (-a * x)

private lemma crosses {w : ℝ≥0 → ℝ} (hw : Continuous w) {s t : ℝ≥0} (hst : s ≤ t) {c : ℝ}
    (h : w s ≤ c ∧ c < w t ∨ w t < c ∧ c ≤ w s) : ∃ u, s ≤ u ∧ u < t ∧ w u = c := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨u, hu, e⟩ := intermediate_value_Icc hst hw.continuousOn ⟨h₁, h₂.le⟩
    exact ⟨u, hu.1, hu.2.lt_of_ne fun h => h₂.ne' (h ▸ e), e⟩
  · obtain ⟨u, hu, e⟩ := intermediate_value_Icc' hst hw.continuousOn ⟨h₁.le, h₂⟩
    exact ⟨u, hu.1, hu.2.lt_of_ne fun h => h₁.ne (h ▸ e), e⟩

private noncomputable def lineCover : Cover ℝ where
  proj := AddMonoidHom.id ℝ
  cont := continuous_id
  wraps := False
  range D hD h₀ _ hp t := by
    simp only [AddMonoidHom.id_apply] at hp
    refine ⟨?_, False.elim, fun h => .inl h⟩
    by_contra! h
    obtain ⟨u, -, hu, e⟩ := crosses hD (zero_le : 0 ≤ t) (.inr ⟨h, h₀.le⟩)
    exact h.ne (hp u t hu.le e)
  ker a y := Real.exp (-a * ‖y‖)
  ker_cont a := by fun_prop
  ker_nonneg a y := (Real.exp_pos _).le
  ker_le a y ha := Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])
  ker_zero a := by simp
  cell a := by
    refine ⟨fun w => if 0 < w then 0 else 1,
      Measurable.ite measurableSet_Ioi measurable_const measurable_const,
      fun k => if k = 0 then 0 else 1, fun k => if k = 0 then 1 else 0, fun w hw s t hst h => ?_⟩
    simp only [AddMonoidHom.id_apply] at h ⊢
    by_cases hs : 0 < w s
    · have : 0 ≤ w t := by
        by_contra! ht
        obtain ⟨u, h₁, h₂, e⟩ := crosses hw hst (.inr ⟨ht, hs.le⟩)
        exact h u h₁ h₂ e
      simp [hs, abs_of_nonneg this]
    · have : w t ≤ 0 := by
        by_contra! ht
        obtain ⟨u, h₁, h₂, e⟩ := crosses hw hst (.inl ⟨not_lt.mp hs, ht⟩)
        exact h u h₁ h₂ e
      simp [hs, abs_of_nonpos this]
  start a ha := ⟨0, le_rfl, (Real.exp_pos _).le, by norm_num, fun x hx _ => by
    simp [abs_of_nonneg hx]⟩

private lemma circle_zero {x : ℝ} : (x : AddCircle (1 : ℝ)) = 0 ↔ ∃ z : ℤ, x = z := by
  rw [AddCircle.coe_eq_zero_iff]
  exact exists_congr fun z => by rw [zsmul_eq_mul, mul_one, eq_comm]

private lemma circle_norm {x : ℝ} {z : ℤ} (h₀ : z ≤ x) (h₁ : x ≤ z + 1) :
    |1 / 2 - ‖(x : AddCircle (1 : ℝ))‖| = |x - z - 1 / 2| := by
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min]
  rcases h₁.eq_or_lt with h | h
  · have : Int.fract x = 0 := by
      rw [h]; exact_mod_cast Int.fract_intCast (z + 1)
    rw [this, h]; norm_num
  · have hf : Int.floor x = z := Int.floor_eq_iff.mpr ⟨h₀, h⟩
    have : Int.fract x = x - z := by rw [Int.fract, hf]
    rw [this]
    rcases le_total (x - z) (1 - (x - z)) with hm | hm
    · rw [min_eq_left hm, abs_sub_comm]
    · rw [min_eq_right hm]; congr 1; ring

private noncomputable def circleCover : Cover (AddCircle (1 : ℝ)) where
  proj := QuotientAddGroup.mk' _
  cont := continuous_quotient_mk'
  wraps := True
  range D hD h₀ h₁ hp t := by
    have hp' (s t : ℝ≥0) (hst : s ≤ t) (h : ∃ z : ℤ, D s = z) : ∃ z : ℤ, D t = z :=
      circle_zero.mp (hp s t hst (circle_zero.mpr h))
    have half (z y : ℤ) : (y : ℝ) ≠ z + 1 / 2 := fun h => by
      have : ((2 * y : ℤ) : ℝ) = ((2 * z + 1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective this
      omega
    have const (s t : ℝ≥0) (hst : s ≤ t) (z : ℤ) (h : D s = z) : D t = z := by
      obtain ⟨y, hy⟩ := hp' s t hst ⟨z, h⟩
      rcases lt_trichotomy y z with hyz | rfl | hyz
      · have : (y : ℝ) + 1 ≤ z := by exact_mod_cast hyz
        obtain ⟨u, h₁, -, e⟩ := crosses hD hst (c := (y : ℝ) + 1 / 2)
          (.inr ⟨by linarith, by linarith⟩)
        obtain ⟨x, hx⟩ := hp' s u h₁ ⟨z, h⟩
        exact (half y x (hx.symm.trans e)).elim
      · exact hy
      · have : (z : ℝ) + 1 ≤ y := by exact_mod_cast hyz
        obtain ⟨u, h₁, -, e⟩ := crosses hD hst (c := (z : ℝ) + 1 / 2)
          (.inl ⟨by linarith, by linarith⟩)
        obtain ⟨x, hx⟩ := hp' s u h₁ ⟨z, h⟩
        exact (half z x (hx.symm.trans e)).elim
    have lo : 0 ≤ D t := by
      by_contra! h
      obtain ⟨u, -, hu, e⟩ := crosses hD (zero_le : 0 ≤ t) (.inr ⟨h, h₀.le⟩)
      have := const u t hu.le 0 (by simpa using e)
      rw [Int.cast_zero] at this; linarith
    have hi : D t ≤ 1 := by
      by_contra! h
      obtain ⟨u, -, hu, e⟩ := crosses hD (zero_le : 0 ≤ t) (.inl ⟨h₁.le, h⟩)
      have := const u t hu.le 1 (by simpa using e)
      rw [Int.cast_one] at this; linarith
    refine ⟨lo, fun _ => hi, fun h => ?_⟩
    obtain ⟨z, hz⟩ := circle_zero.mp h
    rw [hz] at lo hi ⊢
    have h₁ : 0 ≤ z := by exact_mod_cast lo
    have h₂ : z ≤ 1 := by exact_mod_cast hi
    obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    · exact .inl Int.cast_zero
    · exact .inr ⟨trivial, Int.cast_one⟩
  ker a y := Real.cosh (a * (1 / 2 - ‖y‖)) / Real.cosh (a / 2)
  ker_cont a := by fun_prop
  ker_nonneg a y := by positivity
  ker_le a y ha := by
    rw [div_le_one (Real.cosh_pos _), Real.cosh_le_cosh, abs_mul, abs_div]
    have h := AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := y)
    rw [abs_one] at h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_pos (two_pos : (0 : ℝ) < 2)]
    nlinarith [norm_nonneg y, abs_nonneg a]
  ker_zero a := by
    rw [norm_zero, sub_zero, mul_one_div, div_self (Real.cosh_pos _).ne']
  cell a := by
    refine ⟨Int.floor, Int.measurable_floor,
      fun z => Real.exp (-(a * (z + 1 / 2))) / (2 * Real.cosh (a / 2)),
      fun z => Real.exp (a * (z + 1 / 2)) / (2 * Real.cosh (a / 2)), fun w hw s t hst h => ?_⟩
    have h' (u : ℝ≥0) (h₁ : s ≤ u) (h₂ : u < t) (z : ℤ) : w u ≠ z := fun e =>
      h u h₁ h₂ (circle_zero.mpr ⟨z, e⟩)
    have lo : (⌊w s⌋ : ℝ) ≤ w t := by
      by_contra! ht
      obtain ⟨u, h₁, h₂, e⟩ := crosses hw hst (.inr ⟨ht, Int.floor_le _⟩)
      exact h' u h₁ h₂ _ e
    have hi : w t ≤ ⌊w s⌋ + 1 := by
      by_contra! ht
      obtain ⟨u, h₁, h₂, e⟩ := crosses hw hst (.inl ⟨(Int.lt_floor_add_one _).le, ht⟩)
      exact h' u h₁ h₂ (⌊w s⌋ + 1) (by rw [e]; push_cast; rfl)
    change Real.cosh (a * (1 / 2 - ‖(w t : AddCircle (1 : ℝ))‖)) / _ = _
    rw [← Real.cosh_abs, abs_mul, circle_norm lo hi, ← abs_mul, Real.cosh_abs, Real.cosh_eq,
      div_div, add_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring
  start a ha := by
    have hc := Real.cosh_pos (a / 2)
    refine ⟨Real.exp (-(a / 2)) / (2 * Real.cosh (a / 2)), by positivity, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add,
        ← Real.exp_add, show -a + a / 2 = -(a / 2) by ring]
      exact le_add_of_nonneg_right (by positivity)
    · rw [div_le_div_iff₀ (by positivity) two_pos, Real.cosh_eq]
      have : Real.exp (-(a / 2)) ≤ Real.exp (a / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    · intro x h₀ h₁
      change Real.cosh (a * (1 / 2 - ‖(x : AddCircle (1 : ℝ))‖)) / _ = _
      rw [← Real.cosh_abs, abs_mul, circle_norm (z := 0) (by simpa using h₀) (by simpa using h₁),
        ← abs_mul, Real.cosh_abs]
      have e : 1 - Real.exp (-(a / 2)) / (2 * Real.cosh (a / 2)) =
          Real.exp (a / 2) / (2 * Real.cosh (a / 2)) := by
        rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), one_mul,
          Real.cosh_eq]
        ring
      rw [e, Real.cosh_eq (a * _), div_div, add_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← Real.exp_add, ← Real.exp_add, Int.cast_zero]
      congr 3 <;> ring

variable {n : ℕ} {E : Type} [NormedAddCommGroup E]

private lemma exists_lift (C : Cover E) {X : Fin n → ℝ≥0 → ℝ} (hX : ∀ k, Continuous (X k))
    (j : Fin n) : ∃ L : ℝ≥0 → ℝ, Continuous L ∧ L 0 = X j 0 ∧
      ∀ t, C.proj (L t) = coalesce (fun k t => C.proj (X k t)) j t := by
  have hx (k : Fin n) : Continuous fun t => C.proj (X k t) := C.cont.comp (hX k)
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases coalesce_cases hx j (fun k _ => continuous_coalesce hx k) with
      ⟨-, h⟩ | ⟨τ, k, hk, h₁, -, h₃, h₄⟩
    · exact ⟨X j, hX j, rfl, fun t => by rw [h]⟩
    · obtain ⟨L, hL, -, hp⟩ := ih k hk
      refine ⟨fun u => if u ≤ τ then X j u else L u + (X j τ - L τ), ?_, ?_, fun u => ?_⟩
      · refine (hX j).if_le (hL.add continuous_const) continuous_id continuous_const fun u hu => ?_
        change u = τ at hu
        rw [hu]; ring
      · exact ite_eq_left bot_le
      · dsimp only
        split
        · exact (h₃ u ‹_›).symm
        · rw [h₄ u (le_of_not_ge ‹_›), map_add, map_sub, hp, h₁, hp, sub_self, add_zero]

/-- Equal labels fill one of the two arcs between them. -/
private def Arcs (c : Fin n → E) : Prop := ∀ a b, a < b → c a = c b →
  (∀ k, a ≤ k → k ≤ b → c k = c a) ∨ ∀ k, k ≤ a ∨ b ≤ k → c k = c a

private lemma arcs_coalesce (C : Cover E) {X : Fin n → ℝ≥0 → ℝ} (hX : ∀ k, Continuous (X k))
    (h₀ : ∀ i j, i < j → 0 < X j 0 - X i 0 ∧ X j 0 - X i 0 < 1) (t : ℝ≥0) :
    Arcs fun j => coalesce (fun k t => C.proj (X k t)) j t := by
  have hx (k : Fin n) : Continuous fun t => C.proj (X k t) := C.cont.comp (hX k)
  choose L hL hL₀ hp using exists_lift C hX
  have gap (i j : Fin n) (hij : i < j) := C.range (fun t => L j t - L i t)
    ((hL j).sub (hL i)) (by rw [hL₀, hL₀]; exact (h₀ i j hij).1)
    (by rw [hL₀, hL₀]; exact (h₀ i j hij).2) (fun s t hst h => by
      rw [map_sub, hp, hp, sub_eq_zero] at h ⊢
      exact merged hx hst h) t
  intro a b hab h
  dsimp only at h
  obtain ⟨-, -, hz⟩ := gap a b hab
  rcases hz (by rw [map_sub, hp, hp, h, sub_self]) with hz | ⟨hw, hz⟩
  · left; intro k hak hkb
    rcases hak.eq_or_lt with rfl | hak
    · rfl
    rcases hkb.eq_or_lt with rfl | hkb
    · exact h.symm
    dsimp only
    rw [← hp k t, ← hp a t]
    congr 1
    linarith [(gap a k hak).1, (gap k b hkb).1]
  · right; rintro k (hk | hk)
    · rcases hk.eq_or_lt with rfl | hk
      · rfl
      dsimp only
      rw [← hp k t, ← hp a t]
      congr 1
      linarith [(gap k a hk).1, (gap k b (hk.trans hab)).2.1 hw]
    · rcases hk.eq_or_lt with rfl | hk
      · exact h.symm
      dsimp only
      rw [h, ← hp k t, ← hp b t]
      congr 1
      linarith [(gap b k hk).1, (gap a k (hab.trans hk)).2.1 hw]

end Covers

section Blocks

variable {n : ℕ} {E : Type} [NormedAddCommGroup E]

omit [NormedAddCommGroup E] in
-- The first pair of labels must be equal, and unequal to both neighbours, for a run to be a
-- block. Conversely the arcs between equal labels fill the run, unless they fill its complement.
open scoped Classical in
private lemma block_bounds {c : Fin n → E} (h : Arcs c) {p q r s v : Fin n}
    (hpq : p.val + 1 = q.val) (hqr : q ≤ r) (hrs : r.val + 1 = s.val) (hv : v ≤ p ∨ s ≤ v) :
    let K (i j : Fin n) : ℝ := if c i = c j then 1 else 0
    let B : ℝ := if IsBlock c (Finset.univ.filter fun j => q ≤ j ∧ j ≤ r) then 1 else 0
    B ≤ K q r - K p r - K q s + K p s ∧ K q r - K p r - K q s + K p s ≤ B + K p v := by
  intro K B
  have hpr : p < r := by omega
  have hqs : q < s := by omega
  have hps : p < s := by omega
  have hK (i j : Fin n) : 0 ≤ K i j := by dsimp only [K]; split <;> norm_num
  have h₁ {i j : Fin n} (e : c i = c j) : K i j = 1 := ite_eq_left e
  have h₂ {i j : Fin n} (e : c i ≠ c j) : K i j = 0 := ite_eq_right e
  have hB : IsBlock c (Finset.univ.filter fun j => q ≤ j ∧ j ≤ r) →
      c q = c r ∧ c p ≠ c q ∧ c r ≠ c s := by
    rintro ⟨i, -, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have eq := (hi q).mpr ⟨le_rfl, hqr⟩
    have er := (hi r).mpr ⟨hqr, le_rfl⟩
    refine ⟨eq.trans er.symm, fun e => ?_, fun e => ?_⟩
    · have := (hi p).mp (e.trans eq); omega
    · have := (hi s).mp (e.symm.trans er); omega
  by_cases e₁ : c q = c r
  · by_cases e₂ : c p = c q
    · have hB₀ : B = 0 := ite_eq_right fun hb => (hB hb).2.1 e₂
      by_cases e₃ : c r = c s
      · rw [hB₀, h₁ e₁, h₁ (e₂.trans e₁), h₁ (e₁.trans e₃), h₁ (e₂.trans (e₁.trans e₃))]
        constructor <;> linarith [hK p v]
      · rw [hB₀, h₁ e₁, h₁ (e₂.trans e₁), h₂ fun e => e₃ (e₁.symm.trans e),
          h₂ fun e => e₃ (e₁.symm.trans (e₂.symm.trans e))]
        constructor <;> linarith [hK p v]
    · by_cases e₃ : c r = c s
      · have hB₀ : B = 0 := ite_eq_right fun hb => (hB hb).2.2 e₃
        rw [hB₀, h₁ e₁, h₂ fun e => e₂ (e.trans e₁.symm), h₁ (e₁.trans e₃),
          h₂ fun e => e₂ (e.trans (e₃.symm.trans e₁.symm))]
        constructor <;> linarith [hK p v]
      · have hB₁ : B = 1 := by
          apply ite_eq_left
          refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hqr⟩, fun j => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj
            by_contra hn
            rcases lt_or_ge j q with hjq | hjq
            · rcases h j q hjq hj with h | h
              · exact e₂ ((h p (by omega) (by omega)).trans hj)
              · exact e₃ (e₁.symm.trans ((h s (.inr hqs.le)).trans hj).symm)
            · have hrj : r < j := by omega
              rcases h q j (hqr.trans_lt hrj) hj.symm with h | h
              · exact e₃ (e₁.symm.trans (h s hqs.le (by omega)).symm)
              · exact e₂ (h p (.inl (by omega)))
          · rintro ⟨hqj, hjr⟩
            rcases hqr.eq_or_lt with rfl | hqr
            · rw [le_antisymm hjr hqj]
            rcases h q r hqr e₁ with h | h
            · exact h j hqj hjr
            · exact (e₂ (h p (.inl (by omega)))).elim
        rw [hB₁, h₁ e₁, h₂ fun e => e₂ (e.trans e₁.symm), h₂ fun e => e₃ (e₁.symm.trans e)]
        refine ⟨by linarith [hK p s], ?_⟩
        by_cases e₄ : c p = c s
        · rcases h p s hps e₄ with h | h
          · exact (e₂ (h q (by omega) hqs.le).symm).elim
          · rw [h₁ e₄, h₁ (h v hv).symm]; norm_num
        · rw [h₂ e₄]; linarith [hK p v]
  · have hB₀ : B = 0 := ite_eq_right fun hb => e₁ (hB hb).1
    have hqr' : q < r := hqr.lt_of_ne fun e => e₁ (by rw [e])
    by_cases e₂ : c p = c r
    · have e₄ : c p = c s := by
        rcases h p r hpr e₂ with h | h
        · exact (e₁ ((h q (by omega) hqr).trans e₂)).elim
        · exact (h s (.inr (by omega))).symm
      rw [hB₀, h₂ e₁, h₁ e₂, h₂ fun e => e₁ (e.trans (e₄.symm.trans e₂)), h₁ e₄]
      constructor <;> linarith [hK p v]
    · by_cases e₃ : c q = c s
      · have e₄ : c p = c s := by
          rcases h q s hqs e₃ with h | h
          · exact (e₁ (h r hqr (by omega)).symm).elim
          · exact (h p (.inl (by omega))).trans e₃
        rw [hB₀, h₂ e₁, h₂ e₂, h₁ e₃, h₁ e₄]
        constructor <;> linarith [hK p v]
      · rw [hB₀, h₂ e₁, h₂ e₂, h₂ e₃]
        refine ⟨by linarith [hK p s], ?_⟩
        by_cases e₄ : c p = c s
        · rcases h p s hps e₄ with h | h
          · exact (e₁ ((h q (by omega) hqs.le).trans (h r hpr.le (by omega)).symm)).elim
          · rw [h₁ e₄, h₁ (h v hv).symm]; norm_num
        · rw [h₂ e₄]; linarith [hK p v]

omit [NormedAddCommGroup E] in
-- Merging a run with labels at or below `j` closes the gap just above `j` or the outer gap.
private lemma cross_merge {c : Fin n → E} (h : Arcs c) {p j k l z : Fin n} (hpj : p ≤ j)
    (hjk : j < k) (hkl : k ≤ l) (hz : z.val = 0) (e : c p = c k ∨ c p = c l) :
    c j = c k ∨ c z = c l := by
  have hzp : z ≤ p := by omega
  rcases e with e | e
  · rcases h p k (hpj.trans_lt hjk) e with h | h
    · exact .inl ((h j hpj hjk.le).trans e)
    · exact .inr ((h z (.inl hzp)).trans (h l (.inr hkl)).symm)
  · rcases h p l (hpj.trans_lt (hjk.trans_le hkl)) e with h | h
    · exact .inl ((h j hpj (hjk.le.trans hkl)).trans (h k (hpj.trans hjk.le) hkl).symm)
    · exact .inr ((h z (.inl hzp)).trans e)

private lemma run_interior (g : Geometry) {i m : ℕ} {q r : Fin n} (hq : q.val = i)
    (hr : r.val + 1 = i + m) (hi : 0 < i) (hn : i + m < n) :
    run g n i m = Finset.univ.filter fun j => q ≤ j ∧ j ≤ r := by
  ext j
  have hj := j.isLt
  cases g
  · simp only [run, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  · simp only [run, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    rcases lt_or_ge j.val i with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show j.val + n - i = n + (j.val - i) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
      omega

omit [NormedAddCommGroup E] in
-- A run touching the ends still has a neighbouring gap of one grid step.
private lemma run_edge (g : Geometry) {c : Fin n → E} {i m : ℕ} (hm : 0 < m) (hmn : m < n)
    {u v : Fin n} (huv : u.val + 1 = v.val) (hv : v.val = if i = 0 then m else i)
    (h : IsBlock c (run g n i m)) : c u ≠ c v := by
  obtain ⟨k, hk, hb⟩ := h
  have hu := u.isLt
  have hv' := v.isLt
  suffices h : (u ∈ run g n i m ∧ v ∉ run g n i m) ∨ (u ∉ run g n i m ∧ v ∈ run g n i m) by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact fun e => h₂ ((hb v).mp (e.symm.trans ((hb u).mpr h₁)))
    · exact fun e => h₁ ((hb u).mp (e.trans ((hb v).mpr h₂)))
  split at hv
  · subst i
    left
    cases g
    · simp only [run, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [run, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
        Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt]
      omega
  · right
    cases g
    · simp only [run, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
    · simp only [run, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show u.val + n - i = n - 1 by omega, Nat.mod_eq_of_lt (by omega),
        show v.val + n - i = n by omega, Nat.mod_self]
      omega

end Blocks

section Measurability

variable {n : ℕ} {Ω : Type*} {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [SecondCountableTopology E] in
private lemma measurable_random {m : MeasurableSpace Ω} {y : ℝ≥0 → Ω → E} {t : ℝ≥0}
    (hc : ∀ ω, Continuous fun s => y s ω) (hm : ∀ s ≤ t, Measurable (y s)) {R : Ω → ℝ≥0}
    (hR : Measurable R) (hRt : ∀ ω, R ω ≤ t) : Measurable fun ω => y (R ω) ω := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun s ω => y (min s t) ω)
    (fun ω => (hc ω).comp (continuous_id.min continuous_const)) (fun s => hm _ (min_le_right _ _))
  have := h.comp (hR.prodMk measurable_id)
  simpa only [Function.comp_def, Function.uncurry, id_eq, min_eq_left (hRt _)] using this

private lemma measurable_coalesce {m : MeasurableSpace Ω} {x : Fin n → ℝ≥0 → Ω → E}
    (hc : ∀ k ω, Continuous fun s => x k s ω) (j : Fin n) :
    ∀ t : ℝ≥0, (∀ k ≤ j, ∀ s ≤ t, Measurable (x k s)) →
      Measurable fun ω => coalesce (fun k s => x k s ω) j t := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro t hm
    let S k s ω := coalesce (fun k s => x k s ω) k s
    have hS k ω : Continuous fun s => S k s ω := continuous_coalesce (hc · ω) k
    have hSm k (hk : k < j) s (hs : s ≤ t) : Measurable (S k s) :=
      ih k hk s fun i hi u hu => hm i (hi.trans hk.le) u (hu.trans hs)
    let G (ω : Ω) : Set ℝ≥0 := {u | (∃ k < j, x j u ω = S k u ω) ∨ u = t}
    let R (ω : Ω) := sInf (G ω)
    have hG ω : IsLeast (G ω) (R ω) := by
      refine IsClosed.isLeast_csInf ?_ ⟨t, .inr rfl⟩ (OrderBot.bddBelow _)
      have : G ω = (⋃ k ∈ {k | k < j}, {u | x j u ω = S k u ω}) ∪ {t} := by ext; simp [G, or_comm]
      rw [this]
      exact ((Set.toFinite _).isClosed_biUnion fun k _ => isClosed_eq (hc j ω) (hS k ω)).union
        isClosed_singleton
    have hRt ω : R ω ≤ t := (hG ω).2 (.inr rfl)
    have hR : Measurable R := by
      refine measurable_of_Iic fun u => ?_
      rcases le_or_gt t u with htu | hut
      · convert MeasurableSet.univ
        exact Set.eq_univ_of_forall fun ω => (hRt ω).trans htu
      · have : R ⁻¹' Set.Iic u = ⋃ k ∈ {k | k < j}, {ω | ∃ s ≤ u, ‖x j s ω - S k s ω‖ = 0} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_ofPred_eq, norm_eq_zero,
            sub_eq_zero, exists_prop]
          constructor
          · intro h
            rcases (hG ω).1 with ⟨k, hk, e⟩ | e
            · exact ⟨k, hk, _, h, e⟩
            · exact (h.not_gt (e ▸ hut)).elim
          · rintro ⟨k, hk, s, hs, e⟩
            exact ((hG ω).2 (.inl ⟨k, hk, e⟩)).trans hs
        rw [this]
        exact (Set.toFinite _).measurableSet_biUnion fun k hk =>
          measurableSet_exists_le_eq_of_continuous 0 u
            (fun s hs =>
              ((hm j le_rfl s (hs.trans hut.le)).sub (hSm k hk s (hs.trans hut.le))).norm)
            (fun ω => ((hc j ω).sub (hS k ω)).norm)
    have hit k (hk : k < j) : MeasurableSet {ω | x j (R ω) ω = S k (R ω) ω} :=
      measurableSet_eq_fun (measurable_random (hc j) (hm j le_rfl) hR hRt)
        (measurable_random (hS k) (hSm k hk) hR hRt)
    have on k (hk : k < j) ω (h : x j (R ω) ω = S k (R ω) ω) : S j t ω = S k t ω := by
      rcases coalesce_cases (hc · ω) j (fun k _ => hS k ω) with
        ⟨h', -⟩ | ⟨τ, i, hi, h₁, h₂, h₃, h₄⟩
      · exact (h' _ k hk h).elim
      · have hτ : τ = R ω := le_antisymm (not_lt.mp fun hlt => h₂ _ hlt k hk h)
          ((hG ω).2 (.inl ⟨i, hi, h₁⟩))
        exact (h₄ t (hτ.trans_le (hRt ω))).trans
          (merged (hc · ω) (hτ.trans_le (hRt ω)) (h₁.symm.trans (hτ ▸ h)))
    have off ω (h : ∀ k < j, x j (R ω) ω ≠ S k (R ω) ω) : S j t ω = x j t ω := by
      have hr : R ω = t := (hG ω).1.resolve_left fun ⟨k, hk, e⟩ => h k hk e
      rcases coalesce_cases (hc · ω) j (fun k _ => hS k ω) with
        ⟨-, h'⟩ | ⟨τ, i, hi, h₁, -, h₃, -⟩
      · exact congrFun h' t
      · exact h₃ t (hr ▸ (hG ω).2 (.inl ⟨i, hi, h₁⟩))
    intro U hU
    have : (S j t) ⁻¹' U =
        (⋃ k ∈ {k | k < j}, {ω | x j (R ω) ω = S k (R ω) ω} ∩ S k t ⁻¹' U) ∪
        ((⋃ k ∈ {k | k < j}, {ω | x j (R ω) ω = S k (R ω) ω})ᶜ ∩ x j t ⁻¹' U) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_ofPred_eq, exists_prop, not_exists, not_and]
      by_cases h : ∃ k < j, x j (R ω) ω = S k (R ω) ω
      · obtain ⟨k, hk, e⟩ := h
        rw [on k hk ω e]
        refine ⟨fun hu => .inl ⟨k, hk, e, hu⟩, ?_⟩
        rintro (⟨i, hi, e', hu⟩ | ⟨h, -⟩)
        · rwa [← on k hk ω e, on i hi ω e']
        · exact (h k hk e).elim
      · simp only [not_exists, not_and] at h
        rw [off ω h]
        exact ⟨fun hu => .inr ⟨h, hu⟩, fun hu => hu.elim (fun ⟨k, hk, e, _⟩ => (h k hk e).elim)
          And.right⟩
    change MeasurableSet (S j t ⁻¹' U)
    rw [this]
    exact ((Set.toFinite _).measurableSet_biUnion fun k hk =>
      (hit k hk).inter (hSm k hk t le_rfl hU)).union
      (((Set.toFinite _).measurableSet_biUnion fun k hk => hit k hk).compl.inter
        (hm j le_rfl t le_rfl hU))

end Measurability

section Martingales

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

-- The history at time `t`, enlarged by the entire paths of the drivers below `J`.
private noncomputable def past (W : Fin n → ℝ≥0 → Ω → ℝ) (J : ℕ) (t : ℝ≥0) (ω : Ω) :
    Fin n → ℝ≥0 → ℝ := fun r u => if r.val < J then W r u ω else W r (min u t) ω

private lemma measurable_past {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ r t, Measurable (W r t)) (J : ℕ)
    (t : ℝ≥0) : Measurable (past W J t) := by
  refine Measurable.of_eval fun r => Measurable.of_eval fun u => ?_
  unfold past
  split
  · exact hW _ _
  · exact hW _ _

private noncomputable def history {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ r t, Measurable (W r t))
    (J : ℕ) : Filtration ℝ≥0 mΩ where
  seq t := MeasurableSpace.comap (past W J t) inferInstance
  mono' s t hst := by
    have : past W J s = (fun f r u => if r.val < J then f r u else f r (min u s)) ∘
        past W J t := by
      funext ω r u
      simp only [past, Function.comp_apply]
      split
      · rfl
      · rw [min_assoc, min_eq_left hst]
    dsimp only
    rw [this, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono (Measurable.comap_le ?_)
    refine Measurable.of_eval fun r => Measurable.of_eval fun u => ?_
    split
    · exact (measurable_pi_apply u).comp (measurable_pi_apply r)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply r)
  le' t := (measurable_past hW J t).comap_le

private lemma history_apply {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ r t, Measurable (W r t)) (J : ℕ)
    (r : Fin n) {u t : ℝ≥0} (h : r.val < J ∨ u ≤ t) : Measurable[history hW J t] (W r u) := by
  have : W r u = (fun f : Fin n → ℝ≥0 → ℝ => f r u) ∘ past W J t := by
    funext ω
    simp only [past, Function.comp_apply]
    split
    · rfl
    · rw [min_eq_left (h.resolve_left ‹_›)]
  rw [this]
  exact ((measurable_pi_apply u).comp (measurable_pi_apply r)).comp (comap_measurable _)

private lemma iIndepFun_bool {β : Type*} [MeasurableSpace β] {f : Bool → Ω → β}
    [IsProbabilityMeasure P] (h : IndepFun (f false) (f true) P) : iIndepFun f P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  have hS : ∀ S : Finset Bool, S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = {false, true} := by
    decide
  rcases hS S with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · rw [Finset.prod_pair Bool.false_ne_true, Finset.set_biInter_insert,
      Finset.set_biInter_singleton]
    exact h.measure_inter_preimage_eq_mul _ _ (hA false (by simp)) (hA true (by simp))

private lemma increments_indep [IsProbabilityMeasure P] (D : Drivers n P)
    (hW : ∀ r t, Measurable (D.noise r t)) {J : ℕ} {p q : Fin n} (hp : J ≤ p.val)
    (hq : J ≤ q.val) (s : ℝ≥0) :
    IndepFun (past D.noise J s) (fun ω (u : ℝ≥0) =>
      (D.noise p (s + u) ω - D.noise p s ω, D.noise q (s + u) ω - D.noise q s ω)) P := by
  let f (r : Fin n) (b : Bool) (ω : Ω) (u : ℝ≥0) : ℝ :=
    if b then (if r.val < J then 0 else D.noise r (s + u) ω - D.noise r s ω)
    else past D.noise J s ω r u
  have hf (r : Fin n) (b : Bool) : Measurable (f r b) := by
    refine Measurable.of_eval fun u => ?_
    cases b
    · exact (measurable_pi_apply u).comp ((measurable_pi_apply r).comp (measurable_past hW J s))
    · by_cases h : r.val < J
      · simp [f, h]
      · have : (fun ω => f r true ω u) = D.noise r (s + u) - D.noise r s := by
          funext ω; simp [f, h]
        rw [this]
        exact (hW r (s + u)).sub (hW r s)
  have h₁ : iIndepFun (fun r ω => (f r · ω)) P := by
    let g (r : Fin n) (y : ℝ≥0 → ℝ) (b : Bool) (u : ℝ≥0) : ℝ :=
      if b then (if r.val < J then 0 else y (s + u) - y s)
      else if r.val < J then y u else y (min u s)
    have hg (r : Fin n) : Measurable (g r) := by
      refine Measurable.of_eval fun b => Measurable.of_eval fun u => ?_
      cases b <;> by_cases h : r.val < J <;> simp only [g, h, ite_true, ite_false, reduceCtorEq]
        <;> fun_prop
    exact D.independent.comp g hg
  have h₂ (r : Fin n) : iIndepFun (f r) P := by
    apply iIndepFun_bool
    by_cases h : r.val < J
    · have : f r true = fun _ _ => 0 := by funext ω u; simp [f, h]
      rw [this]
      exact indepFun_const_right _ _
    · have h' := (D.brownian r).toIsPreBrownianReal.indepFun_shift s
      have hφ : Measurable fun (y : Set.Iic s → ℝ) (u : ℝ≥0) => y ⟨min u s, min_le_right _ _⟩ :=
        Measurable.of_eval fun u => measurable_pi_apply _
      have := h'.symm.comp hφ measurable_id
      convert this using 1
      · funext ω u; simp [f, past, h]
      · funext ω u; simp [f, h]
  have h := iIndepFun_uncurry' hf h₁ h₂
  let U : Finset (Fin n × Bool) := Finset.univ.filter fun x => x.2 = false
  let V : Finset (Fin n × Bool) := Finset.univ.filter fun x => x.2 = true
  have hUV : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [U, V, Finset.mem_filter] at hx hx'
    rw [hx.2] at hx'
    exact Bool.false_ne_true hx'.2
  have h' := h.indepFun_finset U V hUV fun x => hf x.1 x.2
  have hφ : Measurable fun (y : U → ℝ≥0 → ℝ) (r : Fin n) => y ⟨(r, false), by simp [U]⟩ :=
    Measurable.of_eval fun r => measurable_pi_apply _
  have hψ : Measurable fun (y : V → ℝ≥0 → ℝ) (u : ℝ≥0) =>
      (y ⟨(p, true), by simp [V]⟩ u, y ⟨(q, true), by simp [V]⟩ u) :=
    Measurable.of_eval fun u =>
      ((measurable_pi_apply u).comp (measurable_pi_apply _)).prodMk
        ((measurable_pi_apply u).comp (measurable_pi_apply _))
  have := h'.comp hφ hψ
  convert this using 1
  · funext ω r u; simp [f]
  · funext ω u; simp [f, hp.not_gt, hq.not_gt]

private noncomputable def gapExp (W : Fin n → ℝ≥0 → Ω → ℝ) (p q : Fin n) (c : ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ := Real.exp (c * (W q t ω - W p t ω) - c ^ 2 * t)

private lemma gapExp_martingale [IsProbabilityMeasure P] (D : Drivers n P)
    (hW : ∀ r t, Measurable (D.noise r t)) (h₀ : ∀ r ω, D.noise r 0 ω = 0) {J : ℕ} {p q : Fin n}
    (hpq : p ≠ q) (hp : J ≤ p.val) (hq : J ≤ q.val) (c : ℝ) :
    Martingale (gapExp D.noise p q c) (history hW J) P := by
  let Δ (s u : ℝ≥0) (ω : Ω) : ℝ :=
    Real.exp (c * ((D.noise q (s + u) ω - D.noise q s ω) -
      (D.noise p (s + u) ω - D.noise p s ω)) - c ^ 2 * u)
  have hΔ (s u : ℝ≥0) : Integrable (Δ s u) P ∧ (∫ ω, Δ s u ω ∂P) = 1 := by
    let L (r : Fin n) (b : ℝ) := brownianLikelihood
      (fun t ω => D.noise r (s + t) ω - D.noise r s ω) b u
    have hL (r : Fin n) (b : ℝ) : Integrable (L r b) P ∧ (∫ ω, L r b ω ∂P) = 1 := by
      have := ((D.brownian r).shift s).likelihood_martingale
        (fun t => (hW r (s + t)).sub (hW r s)) b
      exact ⟨this.1.integrable u, (this.2 u).2⟩
    have hi : IndepFun (L q c) (L p (-c)) P := by
      have hg (b : ℝ) : Measurable fun y : ℝ≥0 → ℝ =>
          Real.exp (b * (y (s + u) - y s) - b ^ 2 * u / 2) := by fun_prop
      exact (D.independent.indepFun hpq.symm).comp (hg c) (hg (-c))
    have he : Δ s u = L q c * L p (-c) := by
      funext ω
      simp only [Δ, L, Pi.mul_apply, brownianLikelihood]
      rw [← Real.exp_add]; congr 1; ring
    rw [he]
    refine ⟨hi.integrable_mul (hL q c).1 (hL p (-c)).1, ?_⟩
    have := hi.integral_mul_eq_mul_integral (hL q c).1.aestronglyMeasurable
      (hL p (-c)).1.aestronglyMeasurable
    rw [this, (hL q c).2, (hL p (-c)).2, mul_one]
  have hint (t : ℝ≥0) : Integrable (gapExp D.noise p q c t) P := by
    have : gapExp D.noise p q c t = Δ 0 t := by
      funext ω; simp [gapExp, Δ, h₀]
    rw [this]; exact (hΔ 0 t).1
  have had (t : ℝ≥0) : StronglyMeasurable[history hW J t] (gapExp D.noise p q c t) :=
    ((((history_apply hW J q (.inr le_rfl)).sub (history_apply hW J p (.inr le_rfl))).const_mul
      c).sub measurable_const).exp.stronglyMeasurable
  refine ⟨had, fun s t hst => ?_⟩
  have he : gapExp D.noise p q c t = gapExp D.noise p q c s * Δ s (t - s) := by
    funext ω
    simp only [gapExp, Δ, Pi.mul_apply, add_tsub_cancel_of_le hst]
    rw [← Real.exp_add, NNReal.coe_sub hst]; congr 1; ring
  have hind : Indep (MeasurableSpace.comap (Δ s (t - s)) inferInstance)
      (history hW J s) P := by
    have hg : Measurable fun y : ℝ≥0 → ℝ × ℝ =>
        Real.exp (c * ((y (t - s)).2 - (y (t - s)).1) - c ^ 2 * (t - s : ℝ≥0)) := by fun_prop
    exact ((increments_indep D hW hp hq s).symm.comp hg measurable_id)
  have hΔm : Measurable (Δ s (t - s)) :=
    ((((hW q _).sub (hW q s)).sub ((hW p _).sub (hW p s))).const_mul c).sub
      measurable_const |>.exp
  have hc := condExp_indep_eq hΔm.comap_le ((history hW J).le s)
    (comap_measurable (Δ s (t - s))).stronglyMeasurable hind
  rw [(hΔ s (t - s)).2] at hc
  rw [he]
  refine (condExp_mul_of_stronglyMeasurable_left (had s) (he ▸ hint t) (hΔ s (t - s)).1).trans ?_
  filter_upwards [hc] with ω hω
  simp only [Pi.mul_apply, hω, mul_one]

open MathlibExt.Probability.ContinuousOptionalStoppingWanted in
-- One interval on which the process follows, on countably many events known at its start,
-- a martingale depending on the event.
private lemma condExp_step [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {N : ℝ≥0 → Ω → ℝ} {σ τ : Ω → ℝ≥0} {T : ℝ≥0}
    (hσ : IsStoppingTime F fun ω => (σ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime F fun ω => (τ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω)
    (hT : ∀ ω, τ ω ≤ T) (hNσ : Integrable (fun ω => N (σ ω) ω) P)
    (hNτ : Integrable (fun ω => N (τ ω) ω) P) {ι : Type*} [Countable ι] {G : ι → Set Ω}
    (hG : ∀ i, MeasurableSet[hσ.measurableSpace] (G i)) {M : ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ i, Martingale (M i) F P) (hc : ∀ i ω, Continuous fun t => M i t ω)
    (hcov : ∀ ω, σ ω < τ ω → ∃ i, ω ∈ G i)
    (he : ∀ i, ∀ ω ∈ G i, N (σ ω) ω = M i (σ ω) ω ∧ N (τ ω) ω = M i (τ ω) ω) :
    P[fun ω => N (τ ω) ω | F 0] =ᵐ[P] P[fun ω => N (σ ω) ω | F 0] := by
  have hm : hσ.measurableSpace ≤ mΩ := hσ.measurableSpace_le
  let f ω := N (τ ω) ω - N (σ ω) ω
  have hf : Integrable f P := hNτ.sub hNσ
  have hstop i : (fun ω => M i (σ ω) ω) =ᵐ[P] P[fun ω => M i (τ ω) ω | hσ.measurableSpace] :=
    Martingale.stoppedValue_ae_eq_condExp_of_le_of_continuous
      (hM i) (hc i) hσ hτ (fun ω => WithTop.coe_le_coe.mpr (hστ ω))
      (fun ω => WithTop.coe_le_coe.mpr (hT ω))
  have hiσ i : Integrable (fun ω => M i (σ ω) ω) P := integrable_condExp.congr (hstop i).symm
  have hiτ i : Integrable (fun ω => M i (τ ω) ω) P := by
    have : (fun ω => M i (τ ω) ω) =ᵐ[P] P[M i T | hτ.measurableSpace] :=
      Martingale.stoppedValue_ae_eq_condExp_of_le_of_continuous
        (hM i) (hc i) hτ (isStoppingTime_const F T)
        (fun ω => WithTop.coe_le_coe.mpr (hT ω)) (fun _ => le_rfl)
    exact integrable_condExp.congr this.symm
  have hz i : P[fun ω => M i (τ ω) ω - M i (σ ω) ω | hσ.measurableSpace] =ᵐ[P] 0 := by
    have h₁ := condExp_sub (hiτ i) (hiσ i) hσ.measurableSpace
    have h₂ : P[fun ω => M i (σ ω) ω | hσ.measurableSpace] =ᵐ[P]
        P[fun ω => M i (τ ω) ω | hσ.measurableSpace] :=
      (condExp_congr_ae (hstop i)).trans (condExp_condExp_of_le le_rfl hm)
    filter_upwards [h₁, h₂] with ω h₁ h₂
    refine Eq.trans h₁ ?_
    rw [Pi.sub_apply, h₂, sub_self]; rfl
  have hon i : ∀ᵐ ω ∂P, ω ∈ G i → (P[f | hσ.measurableSpace]) ω = 0 := by
    let g ω := f ω - (M i (τ ω) ω - M i (σ ω) ω)
    have hg : g =ᵐ[P.restrict (G i)] 0 := by
      filter_upwards [ae_restrict_mem (hm _ (hG i))] with ω hω
      simp only [g, f, he i ω hω, Pi.zero_apply]; ring
    have h₁ := (ae_restrict_iff' (hm _ (hG i))).mp (condExp_ae_eq_restrict_zero (hG i) hg)
    have h₂ := condExp_sub hf ((hiτ i).sub (hiσ i)) hσ.measurableSpace
    filter_upwards [h₁, h₂, hz i] with ω h₁ h₂ h₃ hω
    have h₁ := h₁ hω
    have h₃' : (P[(fun ω => M i (τ ω) ω) - (fun ω => M i (σ ω) ω) | hσ.measurableSpace]) ω = 0 := h₃
    have h₂' : (P[g | hσ.measurableSpace]) ω = (P[f | hσ.measurableSpace]) ω -
      (P[(fun ω => M i (τ ω) ω) - (fun ω => M i (σ ω) ω) | hσ.measurableSpace]) ω := h₂
    rw [h₃', sub_zero] at h₂'
    exact h₂'.symm.trans h₁
  have hoff : ∀ᵐ ω ∂P, τ ω ≤ σ ω → (P[f | hσ.measurableSpace]) ω = 0 := by
    have hs : MeasurableSet[hσ.measurableSpace] {ω | τ ω ≤ σ ω} := by
      have := IsStoppingTime.measurableSet_stopping_time_le hτ hσ
      simpa only [WithTop.coe_le_coe] using this
    have hg : f =ᵐ[P.restrict {ω | τ ω ≤ σ ω}] 0 := by
      filter_upwards [ae_restrict_mem (hm _ hs)] with ω hω
      simp only [f, le_antisymm (hστ ω) hω, sub_self, Pi.zero_apply]
    exact (ae_restrict_iff' (hm _ hs)).mp (condExp_ae_eq_restrict_zero hs hg)
  have hzero : P[f | hσ.measurableSpace] =ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr hon, hoff] with ω h₁ h₂
    rcases lt_or_ge (σ ω) (τ ω) with h | h
    · obtain ⟨i, hi⟩ := hcov ω h
      exact h₁ i hi
    · exact h₂ h
  have h₀ : F 0 ≤ hσ.measurableSpace := hσ.le_measurableSpace_of_const_le fun ω =>
    WithTop.coe_le_coe.mpr (zero_le : 0 ≤ σ ω)
  have h₁ : P[f | F 0] =ᵐ[P] 0 := by
    refine (condExp_condExp_of_le h₀ hm).symm.trans ((condExp_congr_ae hzero).trans ?_)
    rw [condExp_zero]
  have h₂ := condExp_sub hNτ hNσ (F 0)
  filter_upwards [h₁, h₂] with ω h₁ h₂
  have : (P[f | F 0]) ω = (P[fun ω => N (τ ω) ω | F 0]) ω - (P[fun ω => N (σ ω) ω | F 0]) ω := h₂
  rw [h₁] at this
  exact (sub_eq_zero.mp this.symm)

end Martingales

section Engine

/-- The first time in `[0, T]` at which a closed condition holds, or `T`. -/
private noncomputable def first (T : ℝ≥0) (Q : ℝ≥0 → Prop) : ℝ≥0 := sInf {t | Q t ∨ T ≤ t}

private lemma first_le_iff {T : ℝ≥0} {Q : ℝ≥0 → Prop} (hc : IsClosed {t | Q t})
    (hm : ∀ s t, s ≤ t → Q s → Q t) (t : ℝ≥0) : first T Q ≤ t ↔ Q t ∨ T ≤ t := by
  have hl : IsLeast {t | Q t ∨ T ≤ t} (first T Q) :=
    (hc.union isClosed_Ici).isLeast_csInf ⟨T, .inr le_rfl⟩ (OrderBot.bddBelow _)
  exact ⟨fun h => hl.1.imp (hm _ _ h) (·.trans h), fun h => hl.2 h⟩

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {E : Type} [NormedAddCommGroup E]

/-- Input positions on the grid, before projection. -/
private noncomputable def input (W : Fin n → ℝ≥0 → Ω → ℝ) (k : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((k.val : ℝ) + 1) / n + W k t ω

/-- The coalesced paths of the projected inputs. -/
private noncomputable def flow (C : Cover E) (W : Fin n → ℝ≥0 → Ω → ℝ) (k : Fin n) (t : ℝ≥0)
    (ω : Ω) : E := coalesce (fun k t => C.proj (input W k t ω)) k t

variable {W : Fin n → ℝ≥0 → Ω → ℝ} (C : Cover E)

omit mΩ in
private lemma input_cont (hc : ∀ r ω, Continuous (W r · ω)) (k : Fin n) (ω : Ω) :
    Continuous fun t => C.proj (input W k t ω) :=
  C.cont.comp (continuous_const.add (hc k ω))

omit mΩ in
private lemma flow_cont (hc : ∀ r ω, Continuous (W r · ω)) (k : Fin n) (ω : Ω) :
    Continuous fun t => flow C W k t ω :=
  continuous_coalesce (fun k => input_cont C hc k ω) k

omit mΩ in
private lemma flow_merged (hc : ∀ r ω, Continuous (W r · ω)) {i j : Fin n} {ω : Ω} {s t : ℝ≥0}
    (hst : s ≤ t) (h : flow C W i s ω = flow C W j s ω) : flow C W i t ω = flow C W j t ω :=
  merged (fun k => input_cont C hc k ω) hst h

omit mΩ in
private lemma flow_start (hc : ∀ r ω, Continuous (W r · ω)) (h₀ : ∀ r ω, W r 0 ω = 0)
    (k : Fin n) (ω : Ω) : flow C W k 0 ω = C.proj (((k.val : ℝ) + 1) / n) := by
  rw [flow, coalesce_start (fun k => input_cont C hc k ω), input, h₀, add_zero]

omit mΩ in
-- A label that is least in its block before `t` is still at its input position at time `t`.
private lemma flow_input (hc : ∀ r ω, Continuous (W r · ω)) {j : Fin n} {ω : Ω} {t : ℝ≥0}
    (h : ∀ u < t, ∀ i < j, flow C W i u ω ≠ flow C W j u ω) :
    flow C W j t ω = C.proj (input W j t ω) := by
  rcases coalesce_cases (fun k => input_cont C hc k ω) j
    (fun k _ => continuous_coalesce (fun k => input_cont C hc k ω) k) with
    ⟨-, h'⟩ | ⟨τ, k, hk, -, -, h₃, h₄⟩
  · exact congrFun h' t
  · rcases le_or_gt t τ with ht | ht
    · exact h₃ t ht
    · exact (h τ ht k hk (h₄ τ le_rfl).symm).elim

omit mΩ in
private lemma flow_arcs (hc : ∀ r ω, Continuous (W r · ω)) (h₀ : ∀ r ω, W r 0 ω = 0) (t : ℝ≥0)
    (ω : Ω) : Arcs fun j => flow C W j t ω := by
  refine arcs_coalesce C (X := fun k t => input W k t ω)
    (fun k => continuous_const.add (hc k ω)) (fun i j hij => ?_) t
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h₁ : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have h₂ : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have h₃ : (0 : ℝ) ≤ i.val := by positivity
  simp only [input, h₀, add_zero, ← sub_div]
  exact ⟨div_pos (by linarith) hn, (div_lt_one hn).mpr (by linarith)⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma flow_adapted (hW : ∀ r t, Measurable (W r t)) (hc : ∀ r ω, Continuous (W r · ω))
    (J : ℕ) (k : Fin n) (t : ℝ≥0) : Measurable[history hW J t] (flow C W k t) :=
  measurable_coalesce (fun k ω => input_cont C hc k ω) k t fun r _ _ hs =>
    C.cont.measurable.comp ((history_apply hW J r (.inr hs)).const_add _)

private lemma flow_known (hW : ∀ r t, Measurable (W r t)) (hc : ∀ r ω, Continuous (W r · ω))
    {J : ℕ} {k : Fin n} (hk : k.val < J) (s t : ℝ≥0) :
    Measurable[history hW J s] (flow C W k t) :=
  measurable_coalesce (fun k ω => input_cont C hc k ω) k t fun r hr _ _ =>
    C.cont.measurable.comp ((history_apply hW J r (.inl (by omega))).const_add _)

/-- The pair `k, l` has merged, or one of them has merged with a label below `J`. -/
private def stopped (C : Cover E) (W : Fin n → ℝ≥0 → Ω → ℝ) (J : ℕ) (k l : Fin n) (ω : Ω)
    (t : ℝ≥0) : Prop := flow C W k t ω = flow C W l t ω ∨
  ∃ p : Fin n, p.val < J ∧ (flow C W p t ω = flow C W k t ω ∨ flow C W p t ω = flow C W l t ω)

/-- Stopped, or the least labels of the two blocks sum to less than `v`. -/
private def lowered (C : Cover E) (W : Fin n → ℝ≥0 → Ω → ℝ) (J : ℕ) (k l : Fin n) (v : ℕ)
    (ω : Ω) (t : ℝ≥0) : Prop := stopped C W J k l ω t ∨
  ∃ p q : Fin n, p.val + q.val < v ∧ flow C W p t ω = flow C W k t ω ∧
    flow C W q t ω = flow C W l t ω

omit mΩ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma lowered_mono (hc : ∀ r ω, Continuous (W r · ω)) (J : ℕ) (k l : Fin n) (v : ℕ)
    (ω : Ω) (s t : ℝ≥0) (hst : s ≤ t) (h : lowered C W J k l v ω s) :
    lowered C W J k l v ω t := by
  rcases h with (h | ⟨p, hp, h⟩) | ⟨p, q, hv, h₁, h₂⟩
  · exact .inl (.inl (flow_merged C hc hst h))
  · exact .inl (.inr ⟨p, hp, h.imp (flow_merged C hc hst) (flow_merged C hc hst)⟩)
  · exact .inr ⟨p, q, hv, flow_merged C hc hst h₁, flow_merged C hc hst h₂⟩

omit mΩ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma lowered_eq (J : ℕ) (k l : Fin n) (v : ℕ) (ω : Ω) (t : ℝ≥0) :
    lowered C W J k l v ω t ↔ flow C W k t ω = flow C W l t ω ∨
      (∃ p ∈ {p : Fin n | p.val < J}, flow C W p t ω = flow C W k t ω ∨
        flow C W p t ω = flow C W l t ω) ∨
      ∃ x ∈ {x : Fin n × Fin n | x.1.val + x.2.val < v}, flow C W x.1 t ω = flow C W k t ω ∧
        flow C W x.2 t ω = flow C W l t ω := by
  simp only [lowered, stopped, or_assoc, Prod.exists, Set.mem_ofPred_eq]

omit mΩ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma lowered_closed (hc : ∀ r ω, Continuous (W r · ω)) (J : ℕ) (k l : Fin n) (v : ℕ)
    (ω : Ω) : IsClosed {t | lowered C W J k l v ω t} := by
  have he (i j : Fin n) : IsClosed {t | flow C W i t ω = flow C W j t ω} :=
    isClosed_eq (flow_cont C hc i ω) (flow_cont C hc j ω)
  simp only [lowered_eq, Set.ofPred_or, Set.ofPred_exists, Set.ofPred_and]
  refine (he k l).union (.union ?_ ?_)
  · have := (Set.toFinite {p : Fin n | p.val < J}).isClosed_biUnion fun p _ =>
      (he p k).union (he p l)
    convert this using 1
    ext t; simp
  · have := (Set.toFinite {x : Fin n × Fin n | x.1.val + x.2.val < v}).isClosed_biUnion
      fun x _ => (he x.1 k).inter (he x.2 l)
    convert this using 1
    ext t
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff, exists_prop]

private lemma lowered_meas (hW : ∀ r t, Measurable (W r t)) (hc : ∀ r ω, Continuous (W r · ω))
    (J : ℕ) (k l : Fin n) (v : ℕ) (t : ℝ≥0) :
    MeasurableSet[history hW J t] {ω | lowered C W J k l v ω t} := by
  have he (i j : Fin n) : MeasurableSet[history hW J t] {ω | flow C W i t ω = flow C W j t ω} :=
    measurableSet_eq_fun (flow_adapted C hW hc J i t) (flow_adapted C hW hc J j t)
  have : {ω | lowered C W J k l v ω t} = {ω | flow C W k t ω = flow C W l t ω} ∪
      ((⋃ p ∈ {p : Fin n | p.val < J}, {ω | flow C W p t ω = flow C W k t ω} ∪
        {ω | flow C W p t ω = flow C W l t ω}) ∪
      ⋃ x ∈ {x : Fin n × Fin n | x.1.val + x.2.val < v}, {ω | flow C W x.1 t ω = flow C W k t ω} ∩
        {ω | flow C W x.2 t ω = flow C W l t ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, lowered_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      exists_prop]
  rw [this]
  exact (he k l).union (((Set.toFinite _).measurableSet_biUnion fun p _ =>
    (he p k).union (he p l)).union ((Set.toFinite _).measurableSet_biUnion fun x _ =>
      (he x.1 k).inter (he x.2 l)))

/-- The discounted kernel of the gap of a pair. -/
private noncomputable def gapKer (C : Cover E) (W : Fin n → ℝ≥0 → Ω → ℝ) (a : ℝ) (k l : Fin n)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(a ^ 2 * t)) * C.ker a (flow C W l t ω - flow C W k t ω)

omit mΩ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma gapKer_bounds {a : ℝ} (ha : 0 ≤ a) (k l : Fin n) (t : ℝ≥0) (ω : Ω) :
    0 ≤ gapKer C W a k l t ω ∧ gapKer C W a k l t ω ≤ Real.exp (-(a ^ 2 * t)) :=
  ⟨mul_nonneg (Real.exp_pos _).le (C.ker_nonneg _ _),
    mul_le_of_le_one_right (Real.exp_pos _).le (C.ker_le _ _ ha)⟩

private lemma gapKer_random (hW : ∀ r t, Measurable (W r t)) (hc : ∀ r ω, Continuous (W r · ω))
    [IsProbabilityMeasure P] {a : ℝ} (ha : 0 ≤ a) (k l : Fin n) {R : Ω → ℝ≥0}
    (hR : Measurable R) {T : ℝ≥0} (hT : ∀ ω, R ω ≤ T) :
    Integrable (fun ω => gapKer C W a k l (R ω) ω) P := by
  have hf (i : Fin n) (t : ℝ≥0) : Measurable (flow C W i t) :=
    (flow_adapted C hW hc 0 i t).mono ((history hW 0).le t) le_rfl
  have hm := measurable_random (y := gapKer C W a k l) (t := T) (fun ω => by
    have h₁ := flow_cont C hc k ω
    have h₂ := flow_cont C hc l ω
    exact (by fun_prop : Continuous fun t : ℝ≥0 => Real.exp (-(a ^ 2 * t))).mul
      ((C.ker_cont a).comp (h₂.sub h₁)))
    (fun s _ => measurable_const.mul ((C.ker_cont a).measurable.comp ((hf l s).sub (hf k s))))
    hR hT
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  have := gapKer_bounds C (W := W) ha k l (R ω) ω
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end Engine

section Pairs

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private lemma measurable_at_stop {β : Type*} [MeasurableSpace β] [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] [SecondCountableTopology β]
    {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → β} (hY : ∀ t, Measurable[F t] (Y t))
    (hc : ∀ ω, Continuous fun t => Y t ω) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime F fun ω => (σ ω : WithTop ℝ≥0)) :
    Measurable[hσ.measurableSpace] fun ω => Y (σ ω) ω := by
  have h : StronglyAdapted F Y := fun t => (hY t).stronglyMeasurable
  exact measurable_stoppedValue (h.isStronglyProgressive_of_continuous hc) hσ

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (C : Cover E)

-- The discounted kernel is a martingale until the pair is stopped. Between two changes of the
-- least labels of the blocks it is a combination of two exponential martingales of fixed drivers.
private lemma pair_condExp [IsProbabilityMeasure P] (D : Drivers n P)
    (hW : ∀ r t, Measurable (D.noise r t)) (hc : ∀ r ω, Continuous (D.noise r · ω))
    (h₀ : ∀ r ω, D.noise r 0 ω = 0) {a : ℝ} (ha : 0 ≤ a) (J : ℕ) (k l : Fin n) (T : ℝ≥0) :
    P[fun ω => gapKer C D.noise a k l (first T (stopped C D.noise J k l ω)) ω | history hW J 0]
      =ᵐ[P] fun _ => C.ker a (C.proj (((l.val : ℝ) - k.val) / n)) := by
  let κ (v : ℕ) (ω : Ω) := first T (lowered C D.noise J k l v ω)
  have hκ (v : ℕ) (ω : Ω) (t : ℝ≥0) : κ v ω ≤ t ↔ lowered C D.noise J k l v ω t ∨ T ≤ t :=
    first_le_iff (lowered_closed C hc J k l v ω) (lowered_mono C hc J k l v ω) t
  have hκT (v : ℕ) (ω : Ω) : κ v ω ≤ T := (hκ v ω T).mpr (.inr le_rfl)
  have hstop (v : ℕ) : IsStoppingTime (history hW J) fun ω => (κ v ω : WithTop ℝ≥0) := by
    intro t
    simp only [WithTop.coe_le_coe, hκ, Set.ofPred_or]
    exact (lowered_meas C hW hc J k l v t).union (MeasurableSet.const _)
  have hκm (v : ℕ) : Measurable (κ v) := measurable_of_Iic fun t => by
    have := (history hW J).le t _ (hstop v t)
    have h : MeasurableSet {ω | κ v ω ≤ t} := by simpa only [WithTop.coe_le_coe] using this
    exact h
  have hint (v : ℕ) := gapKer_random (P := P) C hW hc ha k l (hκm v) (hκT v)
  obtain ⟨c, hcm, A, B, hcell⟩ := C.cell a
  have step (v : ℕ) : P[fun ω => gapKer C D.noise a k l (κ v ω) ω | history hW J 0] =ᵐ[P]
      P[fun ω => gapKer C D.noise a k l (κ (v + 1) ω) ω | history hW J 0] := by
    let ι := {x : Fin n × Fin n // x.1 ≠ x.2 ∧ J ≤ x.1.val ∧ J ≤ x.2.val} × ℤ
    let w (p q : Fin n) (t : ℝ≥0) (ω : Ω) := input D.noise q t ω - input D.noise p t ω
    let d (i : ι) : ℝ := ((i.1.1.2.val : ℝ) - i.1.1.1.val) / n
    let M (i : ι) : ℝ≥0 → Ω → ℝ :=
      (A i.2 * Real.exp (a * d i)) • gapExp D.noise i.1.1.1 i.1.1.2 a +
      (B i.2 * Real.exp (-a * d i)) • gapExp D.noise i.1.1.1 i.1.1.2 (-a)
    let G (i : ι) : Set Ω := {ω | κ (v + 1) ω < κ v ω} ∩ {_ω | i.1.1.1.val + i.1.1.2.val = v} ∩
      {ω | flow C D.noise i.1.1.1 (κ (v + 1) ω) ω = flow C D.noise k (κ (v + 1) ω) ω} ∩
      {ω | flow C D.noise i.1.1.2 (κ (v + 1) ω) ω = flow C D.noise l (κ (v + 1) ω) ω} ∩
      {ω | c (w i.1.1.1 i.1.1.2 (κ (v + 1) ω) ω) = i.2}
    have hfs (i : Fin n) := measurable_at_stop (fun t => flow_adapted C hW hc J i t)
      (flow_cont C hc i) (hstop (v + 1))
    have hws (p q : Fin n) := measurable_at_stop (Y := w p q) (F := history hW J)
      (fun t => ((history_apply hW J q (.inr le_rfl)).const_add _).sub
        ((history_apply hW J p (.inr le_rfl)).const_add _))
      (fun ω => (continuous_const.add (hc q ω)).sub (continuous_const.add (hc p ω)))
      (hstop (v + 1))
    have below (ω : Ω) (u : ℝ≥0) (hu : u < κ v ω) : ¬ lowered C D.noise J k l v ω u := fun h =>
      ((hκ v ω u).mpr (.inl h)).not_gt hu
    refine condExp_step (G := G) (M := M) (hstop (v + 1)) (hstop v) (fun ω => ?_) (hκT v)
      (hint (v + 1)) (hint v) (fun i => ?_) (fun i => ?_) (fun i ω => ?_) (fun ω hω => ?_)
      (fun i ω hω => ?_)
    · refine (hκ _ _ _).mpr (((hκ v ω _).mp le_rfl).imp (Or.imp id ?_) id)
      rintro ⟨p, q, hv, h⟩
      exact ⟨p, q, hv.trans (Nat.lt_succ_self v), h⟩
    · have g₁ : MeasurableSet[(hstop (v + 1)).measurableSpace] {ω | κ (v + 1) ω < κ v ω} := by
        have := (IsStoppingTime.measurableSet_stopping_time_le (hstop v) (hstop (v + 1))).compl
        convert this using 1
        ext ω
        change κ (v + 1) ω < κ v ω ↔ ¬ ((κ v ω : WithTop ℝ≥0) ≤ κ (v + 1) ω)
        rw [WithTop.coe_le_coe, not_le]
      have g₂ : MeasurableSet[(hstop (v + 1)).measurableSpace]
          {ω | c (w i.1.1.1 i.1.1.2 (κ (v + 1) ω) ω) = i.2} :=
        (hcm.comp (hws i.1.1.1 i.1.1.2)) (measurableSet_singleton i.2)
      exact (((g₁.inter (MeasurableSet.const _)).inter
        (measurableSet_eq_fun (hfs i.1.1.1) (hfs k))).inter
        (measurableSet_eq_fun (hfs i.1.1.2) (hfs l))).inter g₂
    · exact ((gapExp_martingale D hW h₀ i.1.2.1 i.1.2.2.1 i.1.2.2.2 a).smul _).add
        ((gapExp_martingale D hW h₀ i.1.2.1 i.1.2.2.1 i.1.2.2.2 (-a)).smul _)
    · have h₁ := hc i.1.1.1 ω
      have h₂ := hc i.1.1.2 ω
      simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gapExp]
      fun_prop
    · have hns := below ω _ hω
      have hs := ((hκ (v + 1) ω _).mp le_rfl).resolve_right fun h =>
        (h.trans_lt hω).not_ge (hκT v ω)
      rcases hs with hs | ⟨p, q, hv, h₁, h₂⟩
      · exact (hns (.inl hs)).elim
      have hpq : p.val + q.val = v := by
        refine le_antisymm (Nat.lt_succ_iff.mp hv) (not_lt.mp fun h => hns (.inr ⟨p, q, h, h₁, h₂⟩))
      have h₃ : p ≠ q ∧ J ≤ p.val ∧ J ≤ q.val := by
        refine ⟨?_, not_lt.mp fun h => ?_, not_lt.mp fun h => ?_⟩
        · rintro rfl; exact hns (.inl (.inl (h₁.symm.trans h₂)))
        · exact hns (.inl (.inr ⟨p, h, .inl h₁⟩))
        · exact hns (.inl (.inr ⟨q, h, .inr h₂⟩))
      exact ⟨(⟨(p, q), h₃⟩, c (w p q (κ (v + 1) ω) ω)), ⟨⟨⟨hω, hpq⟩, h₁⟩, h₂⟩, rfl⟩
    · obtain ⟨⟨⟨p, q⟩, hpq, hp, hq⟩, z⟩ := i
      obtain ⟨⟨⟨⟨hlt, hv⟩, h₁⟩, h₂⟩, hz⟩ := hω
      simp only [Set.mem_ofPred_eq] at hlt hv h₁ h₂ hz
      have hk (t : ℝ≥0) (ht : κ (v + 1) ω ≤ t) := flow_merged C hc ht h₁
      have hl (t : ℝ≥0) (ht : κ (v + 1) ω ≤ t) := flow_merged C hc ht h₂
      have low (i j : Fin n) (hv' : i.val + j.val < v) (u : ℝ≥0) (hu : u < κ v ω)
          (e₁ : flow C D.noise i u ω = flow C D.noise p u ω)
          (e₂ : flow C D.noise j u ω = flow C D.noise q u ω) : False := by
        have hm : max u (κ (v + 1) ω) < κ v ω := max_lt hu hlt
        exact below ω _ hm (.inr ⟨i, j, hv',
          (flow_merged C hc (le_max_left _ _) e₁).trans (hk _ (le_max_right _ _)),
          (flow_merged C hc (le_max_left _ _) e₂).trans (hl _ (le_max_right _ _))⟩)
      have fp (t : ℝ≥0) (ht : t ≤ κ v ω) :
          flow C D.noise p t ω = C.proj (input D.noise p t ω) :=
        flow_input C hc fun u hu i hi e => low i q (by omega) u (hu.trans_le ht) e rfl
      have fq (t : ℝ≥0) (ht : t ≤ κ v ω) :
          flow C D.noise q t ω = C.proj (input D.noise q t ω) :=
        flow_input C hc fun u hu i hi e => low p i (by omega) u (hu.trans_le ht) rfl e
      have hgap (t : ℝ≥0) (hs : κ (v + 1) ω ≤ t) (ht : t ≤ κ v ω) :
          flow C D.noise l t ω - flow C D.noise k t ω = C.proj (w p q t ω) := by
        rw [← hk t hs, ← hl t hs, fp t ht, fq t ht, ← map_sub]
      have key (t : ℝ≥0) (hs : κ (v + 1) ω ≤ t) (ht : t ≤ κ v ω) :
          gapKer C D.noise a k l t ω = M ⟨⟨(p, q), hpq, hp, hq⟩, z⟩ t ω := by
        have hcw := hcell (fun t => w p q t ω)
          ((continuous_const.add (hc q ω)).sub (continuous_const.add (hc p ω))) _ t hs
          fun u h₃ h₄ h₅ => below ω u (h₄.trans_le ht) (.inl (.inl (by
            rw [← hgap u h₃ (h₄.le.trans ht), sub_eq_zero] at h₅
            exact h₅.symm)))
        have hw : w p q t ω = ((q.val : ℝ) - p.val) / n + (D.noise q t ω - D.noise p t ω) := by
          simp only [w, input]; ring
        rw [gapKer, hgap t hs ht, hcw, hz, hw]
        simp only [M, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gapExp]
        rw [mul_add, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, mul_left_comm,
          mul_left_comm _ (B z), ← Real.exp_add, ← Real.exp_add]
        congr 3 <;> ring_nf
      exact ⟨key _ le_rfl hlt.le, key _ hlt.le le_rfl⟩
  have chain (v : ℕ) : P[fun ω => gapKer C D.noise a k l (κ 0 ω) ω | history hW J 0] =ᵐ[P]
      P[fun ω => gapKer C D.noise a k l (κ v ω) ω | history hW J 0] := by
    induction v with
    | zero => rfl
    | succ v ih => exact ih.trans (step v)
  have hzero (ω : Ω) : κ 0 ω = first T (stopped C D.noise J k l ω) := by
    simp only [κ, first, lowered, Nat.not_lt_zero, false_and, exists_false, or_false]
  have hlast (ω : Ω) : κ (2 * n) ω = 0 := by
    refine le_antisymm ((hκ _ ω 0).mpr (.inl (.inr ⟨k, l, ?_, rfl, rfl⟩))) bot_le
    omega
  have hval (ω : Ω) : gapKer C D.noise a k l (κ (2 * n) ω) ω =
      C.ker a (C.proj (((l.val : ℝ) - k.val) / n)) := by
    rw [hlast, gapKer, flow_start C hc h₀, flow_start C hc h₀, ← map_sub, NNReal.coe_zero,
      mul_zero, neg_zero, Real.exp_zero, one_mul, ← sub_div]
    congr 3; ring
  have := chain (2 * n)
  simp only [hzero, hval] at this
  refine this.trans ?_
  rw [condExp_const ((history hW J).le 0)]

end Pairs

section Meetings

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {E : Type} [NormedAddCommGroup E] (C : Cover E) {W : Fin n → ℝ≥0 → Ω → ℝ}

open scoped Classical in
/-- Whether two labels are in one block at a real time. -/
private noncomputable def together (C : Cover E) (W : Fin n → ℝ≥0 → Ω → ℝ) (k l : Fin n) (ω : Ω)
    (t : ℝ) : ℝ := if flow C W k t.toNNReal ω = flow C W l t.toNNReal ω then 1 else 0

/-- The time two labels spend together up to `T`, discounted at rate `a²` and scaled by `a²`. -/
private noncomputable def meet (C : Cover E) (W : Fin n → ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0)
    (k l : Fin n) (ω : Ω) : ℝ :=
  ∫ t in (0 : ℝ)..T, a ^ 2 * Real.exp (-(a ^ 2 * t)) * together C W k l ω t

private lemma integral_discount (a : ℝ) (s t : ℝ) :
    ∫ u in s..t, a ^ 2 * Real.exp (-(a ^ 2 * u)) =
      Real.exp (-(a ^ 2 * s)) - Real.exp (-(a ^ 2 * t)) := by
  have h (u : ℝ) : HasDerivAt (fun u => -Real.exp (-(a ^ 2 * u)))
      (a ^ 2 * Real.exp (-(a ^ 2 * u))) u := by
    have := ((hasDerivAt_id u).const_mul (a ^ 2)).neg.exp.neg
    convert this using 1
    · rfl
    · simp only [Pi.neg_apply, id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    ((by fun_prop : Continuous fun u : ℝ => a ^ 2 * Real.exp (-(a ^ 2 * u))).intervalIntegrable
      _ _)]
  ring

omit mΩ in
private lemma pair_closed (hc : ∀ r ω, Continuous (W r · ω)) (k l : Fin n) (ω : Ω) :
    IsClosed {t | flow C W k t ω = flow C W l t ω} :=
  isClosed_eq (flow_cont C hc k ω) (flow_cont C hc l ω)

omit mΩ in
private lemma meet_eq (hc : ∀ r ω, Continuous (W r · ω)) (a : ℝ) (T : ℝ≥0) (k l : Fin n) (ω : Ω) :
    meet C W a T k l ω =
      Real.exp (-(a ^ 2 * first T fun t => flow C W k t ω = flow C W l t ω)) -
        Real.exp (-(a ^ 2 * T)) := by
  have hf := first_le_iff (T := T) (pair_closed C hc k l ω)
    (fun s t hst h => flow_merged C hc hst h)
  set ρ := first T fun t => flow C W k t ω = flow C W l t ω
  let g (u : ℝ) := a ^ 2 * Real.exp (-(a ^ 2 * u))
  have hg (s t : ℝ) : IntervalIntegrable g volume s t :=
    (by fun_prop : Continuous g).intervalIntegrable _ _
  have hρT : (ρ : ℝ) ≤ T := by exact_mod_cast (hf T).mpr (.inr le_rfl)
  have ne (s : ℝ) : ∀ᵐ x : ℝ, x ≠ s := by simp [ae_iff]
  have h₁ : ∀ᵐ x : ℝ, x ∈ Set.uIoc 0 (ρ : ℝ) → g x * together C W k l ω x = 0 := by
    filter_upwards [ne ρ] with x hx hm
    rw [Set.uIoc_of_le ρ.coe_nonneg] at hm
    have hlt : x.toNNReal < ρ := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hm.1.le]; exact hm.2.lt_of_ne hx
    have : ¬ flow C W k x.toNNReal ω = flow C W l x.toNNReal ω := fun h =>
      ((hf _).mpr (.inl h)).not_gt hlt
    rw [together, ite_eq_right this, mul_zero]
  have h₂ : ∀ᵐ x : ℝ, x ∈ Set.uIoc (ρ : ℝ) T → g x * together C W k l ω x = g x := by
    filter_upwards [ne T] with x hx hm
    rw [Set.uIoc_of_le hρT] at hm
    have h0 : 0 ≤ x := ρ.coe_nonneg.trans hm.1.le
    have hle : ρ ≤ x.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; exact hm.1.le
    have hlt : x.toNNReal < T := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]; exact hm.2.lt_of_ne hx
    rw [together, ite_eq_left (((hf _).mp hle).resolve_right hlt.not_ge), mul_one]
  have i₁ : IntervalIntegrable (fun x => g x * together C W k l ω x) volume 0 ρ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (h₁.mono fun x h hx => (h hx).symm))
  have i₂ : IntervalIntegrable (fun x => g x * together C W k l ω x) volume ρ T :=
    (hg _ _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (h₂.mono fun x h hx => (h hx).symm))
  rw [meet, ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    intervalIntegral.integral_congr_ae h₁, intervalIntegral.integral_congr_ae h₂,
    intervalIntegral.integral_zero, zero_add]
  exact integral_discount a _ _

omit mΩ in
private lemma meet_bounds (hc : ∀ r ω, Continuous (W r · ω)) (a : ℝ) (T : ℝ≥0) (k l : Fin n)
    (ω : Ω) : 0 ≤ meet C W a T k l ω ∧ meet C W a T k l ω ≤ 1 ∧
      meet C W a T k l ω ≤ a ^ 2 * T := by
  have hf := (first_le_iff (T := T) (pair_closed C hc k l ω)
    (fun s t hst h => flow_merged C hc hst h) T).mpr (.inr le_rfl)
  rw [meet_eq C hc]
  have hf' : ((first T fun t => flow C W k t ω = flow C W l t ω : ℝ≥0) : ℝ) ≤ T := by
    exact_mod_cast hf
  have h₁ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hf' (sq_nonneg a)))
  have h₂ : Real.exp (-(a ^ 2 * (first T fun t => flow C W k t ω = flow C W l t ω : ℝ≥0))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h₃ := Real.add_one_le_exp (-(a ^ 2 * (T : ℝ)))
  have h₄ := Real.exp_pos (-(a ^ 2 * (T : ℝ)))
  exact ⟨by linarith, by linarith, by linarith⟩

omit mΩ in
private lemma meet_comm (a : ℝ) (T : ℝ≥0) (k l : Fin n) (ω : Ω) :
    meet C W a T k l ω = meet C W a T l k ω := by
  have (t : ℝ) : together C W k l ω t = together C W l k ω t := by
    by_cases h : flow C W k t.toNNReal ω = flow C W l t.toNNReal ω
    · simp [together, h]
    · simp [together, h, Ne.symm h]
  simp only [meet, this]

open scoped Classical in
omit mΩ in
/-- The absolute difference between the stopped kernel and `a²` times the discounted occupation
time up to horizon `T` is bounded by `exp (-a² T)` plus the indicator that either label hits a
label below `J` by `T`. -/
private lemma meet_sandwich (hc : ∀ r ω, Continuous (W r · ω)) {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0)
    (J : ℕ) (k l : Fin n) (ω : Ω) :
    |gapKer C W a k l (first T (stopped C W J k l ω)) ω - meet C W a T k l ω| ≤
      Real.exp (-(a ^ 2 * T)) + if (∃ p : Fin n, p.val < J ∧
        (flow C W p T ω = flow C W k T ω ∨ flow C W p T ω = flow C W l T ω)) then 1 else 0 := by
  have hs := first_le_iff (T := T) (Q := stopped C W J k l ω)
    (by simpa [lowered] using lowered_closed C hc J k l 0 ω)
    (by simpa [lowered] using lowered_mono C hc J k l 0 ω)
  have hf := first_le_iff (T := T) (pair_closed C hc k l ω)
    (fun s t hst h => flow_merged C hc hst h)
  have hm := meet_bounds C hc a T k l ω
  have hb (t : ℝ≥0) := gapKer_bounds C (W := W) ha k l t ω
  have hE (t : ℝ≥0) : Real.exp (-(a ^ 2 * (t : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hT := Real.exp_pos (-(a ^ 2 * (T : ℝ)))
  split_ifs with h
  · have := hb (first T (stopped C W J k l ω))
    have := hE (first T (stopped C W J k l ω))
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2.1]
  · have hiff (t : ℝ≥0) (ht : t ≤ T) :
        stopped C W J k l ω t ↔ flow C W k t ω = flow C W l t ω := by
      refine ⟨fun h' => h'.resolve_right fun ⟨p, hp, h'⟩ => h ⟨p, hp, ?_⟩, .inl⟩
      exact h'.imp (flow_merged C hc ht) (flow_merged C hc ht)
    have he : first T (stopped C W J k l ω) =
        first T fun t => flow C W k t ω = flow C W l t ω := by
      refine le_antisymm ((hs _).mpr ?_) ((hf _).mpr ?_)
      · exact ((hf _).mp le_rfl).imp .inl id
      · exact ((hs _).mp le_rfl).imp (hiff _ ((hs _).mpr (.inr le_rfl))).mp id
    rw [he, meet_eq C hc, add_zero]
    rcases (hf _).mp le_rfl with h' | h'
    · rw [gapKer, h', sub_self, C.ker_zero, mul_one, sub_sub_cancel, abs_of_pos hT]
    · rw [le_antisymm ((hf _).mpr (.inr le_rfl)) h', sub_self, sub_zero, abs_of_nonneg (hb T).1]
      exact (hb T).2

end Meetings

section Expectations

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (C : Cover E)

omit [IsProbabilityMeasure P] in
private lemma meet_known {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ r t, Measurable (W r t))
    (hc : ∀ r ω, Continuous (W r · ω)) (a : ℝ) (T : ℝ≥0) {J : ℕ} {k l : Fin n} (hk : k.val < J)
    (hl : l.val < J) : Measurable[history hW J 0] (meet C W a T k l) := by
  have hf (ω : Ω) := first_le_iff (T := T) (pair_closed C hc k l ω)
    (fun s t hst h => flow_merged C hc hst h)
  have hρ : Measurable[history hW J 0]
      fun ω => first T fun t => flow C W k t ω = flow C W l t ω := by
    refine measurable_of_Iic fun t => ?_
    have : (fun ω => first T fun t => flow C W k t ω = flow C W l t ω) ⁻¹' Set.Iic t =
        {ω | flow C W k t ω = flow C W l t ω} ∪ {_ω | T ≤ t} := by
      ext ω; exact hf ω t
    rw [this]
    exact (measurableSet_eq_fun (flow_known C hW hc hk 0 t) (flow_known C hW hc hl 0 t)).union
      (MeasurableSet.const _)
  have : meet C W a T k l = fun ω => Real.exp (-(a ^ 2 *
      ((first T fun t => flow C W k t ω = flow C W l t ω : ℝ≥0) : ℝ))) -
        Real.exp (-(a ^ 2 * T)) := funext fun ω => meet_eq C hc a T k l ω
  rw [this]
  exact ((hρ.coe_nnreal_real.const_mul _).neg.exp).sub measurable_const

omit [IsProbabilityMeasure P] in
private lemma flow_meas {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ r t, Measurable (W r t))
    (hc : ∀ r ω, Continuous (W r · ω)) (k : Fin n) (t : ℝ≥0) : Measurable (flow C W k t) :=
  (flow_adapted C hW hc 0 k t).mono ((history hW 0).le t) le_rfl

omit [IsProbabilityMeasure P] in
private lemma meet_meas {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ r t, Measurable (W r t))
    (hc : ∀ r ω, Continuous (W r · ω)) (a : ℝ) (T : ℝ≥0) (k l : Fin n) :
    Measurable (meet C W a T k l) :=
  (meet_known C hW hc a T (J := n) k.isLt l.isLt).mono ((history hW n).le 0) le_rfl

private lemma meet_int {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ r t, Measurable (W r t))
    (hc : ∀ r ω, Continuous (W r · ω)) (a : ℝ) (T : ℝ≥0) (k l : Fin n) :
    Integrable (meet C W a T k l) P :=
  Integrable.of_bound (meet_meas C hW hc a T k l).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    have := meet_bounds C hc a T k l ω
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2.1)

variable (D : Drivers n P) (hW : ∀ r t, Measurable (D.noise r t))
  (hc : ∀ r ω, Continuous (D.noise r · ω)) (h₀ : ∀ r ω, D.noise r 0 ω = 0)

include hW hc in
omit [IsProbabilityMeasure P] in
private lemma stop_meas (J : ℕ) (k l : Fin n) (T : ℝ≥0) :
    Measurable fun ω => first T (stopped C D.noise J k l ω) := by
  refine measurable_of_Iic fun t => ?_
  have h (ω : Ω) := first_le_iff (T := T) (Q := stopped C D.noise J k l ω)
    (by simpa [lowered] using lowered_closed C hc J k l 0 ω)
    (by simpa [lowered] using lowered_mono C hc J k l 0 ω) t
  have : (fun ω => first T (stopped C D.noise J k l ω)) ⁻¹' Set.Iic t =
      {ω | lowered C D.noise J k l 0 ω t} ∪ {_ω | T ≤ t} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, h, Set.mem_union, Set.mem_ofPred_eq, lowered,
      Nat.not_lt_zero, false_and, exists_false, or_false]
  rw [this]
  exact ((history hW J).le t _ (lowered_meas C hW hc J k l 0 t)).union (MeasurableSet.const _)

include hW hc h₀ in
/-- The stopped kernel keeps its mean against anything known from the drivers below `J`. -/
private lemma kernel_mean {a : ℝ} (ha : 0 ≤ a) (J : ℕ) (k l : Fin n) (T : ℝ≥0) {Z : Ω → ℝ}
    (hZ : Measurable[history hW J 0] Z) {b : ℝ} (hb : ∀ ω, |Z ω| ≤ b) :
    ∫ ω, Z ω * gapKer C D.noise a k l (first T (stopped C D.noise J k l ω)) ω ∂P =
      C.ker a (C.proj (((l.val : ℝ) - k.val) / n)) * ∫ ω, Z ω ∂P := by
  let g ω := gapKer C D.noise a k l (first T (stopped C D.noise J k l ω)) ω
  have hT (ω : Ω) : first T (stopped C D.noise J k l ω) ≤ T :=
    (first_le_iff (by simpa [lowered] using lowered_closed C hc J k l 0 ω)
      (by simpa [lowered] using lowered_mono C hc J k l 0 ω) T).mpr (.inr le_rfl)
  have hg : Integrable g P := gapKer_random C hW hc ha k l (stop_meas C D hW hc J k l T) hT
  have hZ' : Measurable Z := hZ.mono ((history hW J).le 0) le_rfl
  have hZg : Integrable (Z * g) P :=
    hg.bdd_mul hZ'.aestronglyMeasurable (ae_of_all _ hb)
  have h := condExp_mul_of_stronglyMeasurable_left (m := history hW J 0) hZ.stronglyMeasurable
    hZg hg
  have h' := pair_condExp C D hW hc h₀ ha J k l T
  calc ∫ ω, Z ω * g ω ∂P = ∫ ω, (P[Z * g | history hW J 0]) ω ∂P :=
        (integral_condExp ((history hW J).le 0)).symm
    _ = ∫ ω, C.ker a (C.proj (((l.val : ℝ) - k.val) / n)) * Z ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h, h'] with ω h h'
        rw [h, Pi.mul_apply, h', mul_comm]
    _ = _ := integral_const_mul _ _

/-- One of two labels has merged by time `T` with a label below `J`. -/
private def hitBelow (C : Cover E) (W : Fin n → ℝ≥0 → Ω → ℝ) (J : ℕ) (T : ℝ≥0) (k l : Fin n) :
    Set Ω := {ω | ∃ p : Fin n, p.val < J ∧
      (flow C W p T ω = flow C W k T ω ∨ flow C W p T ω = flow C W l T ω)}

include hW hc h₀ in
private lemma meet_mean {a : ℝ} (ha : 0 ≤ a) (J : ℕ) (k l : Fin n) (T : ℝ≥0) {Z : Ω → ℝ}
    (hZ : Measurable[history hW J 0] Z) {b : ℝ} (hZ₀ : ∀ ω, 0 ≤ Z ω) (hb : ∀ ω, Z ω ≤ b) :
    |∫ ω, Z ω * meet C D.noise a T k l ω ∂P -
        C.ker a (C.proj (((l.val : ℝ) - k.val) / n)) * ∫ ω, Z ω ∂P| ≤
      Real.exp (-(a ^ 2 * T)) * ∫ ω, Z ω ∂P + b * P.real (hitBelow C D.noise J T k l) := by
  classical
  let g ω := gapKer C D.noise a k l (first T (stopped C D.noise J k l ω)) ω
  have hT (ω : Ω) : first T (stopped C D.noise J k l ω) ≤ T :=
    (first_le_iff (by simpa [lowered] using lowered_closed C hc J k l 0 ω)
      (by simpa [lowered] using lowered_mono C hc J k l 0 ω) T).mpr (.inr le_rfl)
  have hg : Integrable g P := gapKer_random C hW hc ha k l (stop_meas C D hW hc J k l T) hT
  have hZ' : Measurable Z := hZ.mono ((history hW J).le 0) le_rfl
  have hZa (ω : Ω) : |Z ω| ≤ b := by rw [abs_of_nonneg (hZ₀ ω)]; exact hb ω
  have hZi : Integrable Z P := Integrable.of_bound hZ'.aestronglyMeasurable b (ae_of_all _ hZa)
  have hH : MeasurableSet (hitBelow C D.noise J T k l) := by
    have he (p q : Fin n) : MeasurableSet {ω | flow C D.noise p T ω = flow C D.noise q T ω} :=
      measurableSet_eq_fun (flow_meas C hW hc p T) (flow_meas C hW hc q T)
    have : hitBelow C D.noise J T k l = ⋃ p ∈ {p : Fin n | p.val < J},
        {ω | flow C D.noise p T ω = flow C D.noise k T ω} ∪
        {ω | flow C D.noise p T ω = flow C D.noise l T ω} := by
      ext ω; simp [hitBelow]
    rw [this]
    exact (Set.toFinite _).measurableSet_biUnion fun p _ => (he p k).union (he p l)
  have i₁ : Integrable (fun ω => Z ω * meet C D.noise a T k l ω) P :=
    (meet_int C hW hc a T k l).bdd_mul hZ'.aestronglyMeasurable (ae_of_all _ hZa)
  have i₂ : Integrable (fun ω => Z ω * g ω) P :=
    hg.bdd_mul hZ'.aestronglyMeasurable (ae_of_all _ hZa)
  have i₃ : Integrable ((hitBelow C D.noise J T k l).indicator fun _ => b) P :=
    (integrable_const b).indicator hH
  rw [← kernel_mean C D hW hc h₀ ha J k l T hZ hZa, ← integral_sub i₁ i₂]
  refine (abs_integral_le_integral_abs).trans ?_
  have : Real.exp (-(a ^ 2 * T)) * ∫ ω, Z ω ∂P + b * P.real (hitBelow C D.noise J T k l) =
      ∫ ω, (Real.exp (-(a ^ 2 * T)) * Z ω + (hitBelow C D.noise J T k l).indicator
        (fun _ => b) ω) ∂P := by
    rw [integral_add (hZi.const_mul _) i₃, integral_const_mul, integral_indicator_const _ hH,
      smul_eq_mul, mul_comm b]
  rw [this]
  refine integral_mono (i₁.sub i₂).abs ((hZi.const_mul _).add i₃) fun ω => ?_
  have hs := meet_sandwich C hc ha T J k l ω
  have hb₀ : 0 ≤ b := (hZ₀ ω).trans (hb ω)
  change |Z ω * meet C D.noise a T k l ω - Z ω * g ω| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hZ₀ ω), abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left hs (hZ₀ ω)).trans ?_
  rw [mul_add, mul_comm (Z ω)]
  refine add_le_add_right ?_ _
  by_cases h : ω ∈ hitBelow C D.noise J T k l
  · rw [Set.indicator_of_mem h, ite_eq_left (by exact h), mul_one]; exact hb ω
  · rw [Set.indicator_of_notMem h, ite_eq_right (by exact h), mul_zero]

include hW hc h₀ in
private lemma merged_prob {a : ℝ} (ha : 0 ≤ a) (k l : Fin n) (T : ℝ≥0) :
    P.real {ω | flow C D.noise k T ω = flow C D.noise l T ω} ≤
      Real.exp (a ^ 2 * T) * C.ker a (C.proj (((l.val : ℝ) - k.val) / n)) := by
  let A := {ω | flow C D.noise k T ω = flow C D.noise l T ω}
  let g ω := gapKer C D.noise a k l (first T (stopped C D.noise 0 k l ω)) ω
  have hs (ω : Ω) := first_le_iff (T := T) (Q := stopped C D.noise 0 k l ω)
    (by simpa [lowered] using lowered_closed C hc 0 k l 0 ω)
    (by simpa [lowered] using lowered_mono C hc 0 k l 0 ω)
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (flow_meas C hW hc k T) (flow_meas C hW hc l T)
  have hT (ω : Ω) : first T (stopped C D.noise 0 k l ω) ≤ T := (hs ω T).mpr (.inr le_rfl)
  have hg : Integrable g P := gapKer_random C hW hc ha k l (stop_meas C D hW hc 0 k l T) hT
  have h := kernel_mean C D hW hc h₀ ha 0 k l T (Z := fun _ => 1) measurable_const
    (b := 1) (by simp)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  have h₁ : ∫ ω, A.indicator (fun _ => Real.exp (-(a ^ 2 * T))) ω ∂P ≤ ∫ ω, g ω ∂P := by
    refine integral_mono ((integrable_const _).indicator hA) hg fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have hst : stopped C D.noise 0 k l ω (first T (stopped C D.noise 0 k l ω)) := by
        rcases (hs ω _).mp le_rfl with h | h
        · exact h
        · rw [le_antisymm (hT ω) h]; exact .inl hω
      have hst' := hst.resolve_right fun ⟨p, hp, _⟩ => (Nat.not_lt_zero _ hp)
      change _ ≤ gapKer C D.noise a k l _ ω
      rw [gapKer, hst', sub_self, C.ker_zero, mul_one]
      have : ((first T (stopped C D.noise 0 k l ω) : ℝ≥0) : ℝ) ≤ T := by exact_mod_cast hT ω
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left this (sq_nonneg a)))
    · rw [Set.indicator_of_notMem hω]; exact (gapKer_bounds C ha k l _ ω).1
  rw [integral_indicator_const _ hA, smul_eq_mul, h] at h₁
  calc P.real A = Real.exp (a ^ 2 * T) * (P.real A * Real.exp (-(a ^ 2 * T))) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le

include hW hc h₀ in
private lemma apart_prob {a : ℝ} (ha : 0 ≤ a) (k l : Fin n) (T : ℝ≥0) :
    P.real {ω | flow C D.noise k T ω ≠ flow C D.noise l T ω} * (1 - Real.exp (-(a ^ 2 * T))) ≤
      1 - C.ker a (C.proj (((l.val : ℝ) - k.val) / n)) := by
  let A := {ω | flow C D.noise k T ω ≠ flow C D.noise l T ω}
  let g ω := gapKer C D.noise a k l (first T (stopped C D.noise 0 k l ω)) ω
  have hs (ω : Ω) := first_le_iff (T := T) (Q := stopped C D.noise 0 k l ω)
    (by simpa [lowered] using lowered_closed C hc 0 k l 0 ω)
    (by simpa [lowered] using lowered_mono C hc 0 k l 0 ω)
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (flow_meas C hW hc k T) (flow_meas C hW hc l T)).compl
  have hT (ω : Ω) : first T (stopped C D.noise 0 k l ω) ≤ T := (hs ω T).mpr (.inr le_rfl)
  have hg : Integrable g P := gapKer_random C hW hc ha k l (stop_meas C D hW hc 0 k l T) hT
  have h := kernel_mean C D hW hc h₀ ha 0 k l T (Z := fun _ => 1) measurable_const
    (b := 1) (by simp)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  have h₁ : ∫ ω, g ω ∂P ≤
      ∫ ω, (1 - A.indicator (fun _ => 1 - Real.exp (-(a ^ 2 * T))) ω) ∂P := by
    refine integral_mono hg ((integrable_const _).sub ((integrable_const _).indicator hA))
      fun ω => ?_
    have hb := gapKer_bounds C (W := D.noise) ha k l (first T (stopped C D.noise 0 k l ω)) ω
    by_cases hω : ω ∈ A
    · have : first T (stopped C D.noise 0 k l ω) = T := by
        refine le_antisymm (hT ω) (((hs ω _).mp le_rfl).resolve_left fun h => hω ?_)
        exact flow_merged C hc (hT ω) (h.resolve_right fun ⟨p, hp, _⟩ => Nat.not_lt_zero _ hp)
      rw [this] at hb
      change gapKer C D.noise a k l _ ω ≤ _
      rw [Set.indicator_of_mem hω, sub_sub_cancel, this]
      exact hb.2
    · rw [Set.indicator_of_notMem hω, sub_zero]
      exact hb.2.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hA),
    integral_indicator_const _ hA, h, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
    mul_one] at h₁
  linarith

end Expectations

section Kernels

variable {E : Type} [NormedAddCommGroup E] (C : Cover E)

private lemma ker_far {a x y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hx : y ≤ x) (hx' : x ≤ 1 - y) :
    C.ker a (C.proj x) ≤ 2 * Real.exp (-(a * y)) := by
  obtain ⟨α, h₀, h₁, h₂, h⟩ := C.start a ha
  rw [h x (hy.trans hx) (hx'.trans (by linarith))]
  have e₁ : α * Real.exp (a * x) ≤ Real.exp (-(a * y)) := calc
    _ ≤ Real.exp (-a) * Real.exp (a * x) := by gcongr
    _ = Real.exp (-a + a * x) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have e₂ : (1 - α) * Real.exp (-a * x) ≤ Real.exp (-(a * y)) := calc
    _ ≤ 1 * Real.exp (-a * x) := by gcongr; linarith
    _ ≤ _ := by rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  linarith

private lemma ker_near {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 - a * x ≤ C.ker a (C.proj x) := by
  obtain ⟨α, h₀, h₁, h₂, h⟩ := C.start a ha
  rw [h x hx hx']
  have e₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * x)) h₀
  have e₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a * x))
    (by linarith : 0 ≤ 1 - α)
  nlinarith [mul_nonneg h₀ (mul_nonneg ha hx)]

private lemma ker_second {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x + 2 * y ≤ 1) :
    C.ker a (C.proj x) - 2 * C.ker a (C.proj (x + y)) + C.ker a (C.proj (x + 2 * y)) =
      C.ker a (C.proj (x + y)) * (2 * (Real.cosh (a * y) - 1)) := by
  obtain ⟨α, h₀, h₁, h₂, h⟩ := C.start a ha
  rw [h x hx (by linarith), h (x + y) (by linarith) (by linarith), h _ (by linarith) h1,
    Real.cosh_eq]
  have e₁ : Real.exp (a * (x + 2 * y)) = Real.exp (a * (x + y)) * Real.exp (a * y) := by
    rw [← Real.exp_add]; ring_nf
  have e₂ : Real.exp (a * x) = Real.exp (a * (x + y)) * Real.exp (-(a * y)) := by
    rw [← Real.exp_add]; ring_nf
  have e₃ : Real.exp (-a * (x + 2 * y)) = Real.exp (-a * (x + y)) * Real.exp (-(a * y)) := by
    rw [← Real.exp_add]; ring_nf
  have e₄ : Real.exp (-a * x) = Real.exp (-a * (x + y)) * Real.exp (a * y) := by
    rw [← Real.exp_add]; ring_nf
  rw [e₁, e₂, e₃, e₄]; ring

/-- The second difference of the kernel over grid steps, for a run of `m` labels out of `n`. -/
private noncomputable def bump (C : Cover E) (n m : ℕ) (a : ℝ) : ℝ :=
  C.ker a (C.proj (((m : ℝ) - 1) / n)) - 2 * C.ker a (C.proj ((m : ℝ) / n)) +
    C.ker a (C.proj (((m : ℝ) + 1) / n))

private lemma bump_bounds {n m : ℕ} (hm : 0 < m) (hmn : m < n) {a : ℝ} (ha : 0 ≤ a) :
    (1 - a * (m / n)) * (a / n) ^ 2 ≤ bump C n m a ∧
      bump C n m a ≤ (a / n) ^ 2 * Real.exp ((a / n) ^ 2 / 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hm.trans hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have h := ker_second C (x := ((m : ℝ) - 1) / n) (y := 1 / n) ha
    (div_nonneg (by linarith) hn.le) (by positivity) (by
      rw [mul_one_div, ← add_div, div_le_one hn]; linarith)
  have e₁ : ((m : ℝ) - 1) / n + 1 / n = m / n := by ring
  have e₂ : ((m : ℝ) - 1) / n + 2 * (1 / n) = (m + 1) / n := by ring
  rw [e₁, e₂, mul_one_div] at h
  have hx₀ : (0 : ℝ) ≤ m / n := by positivity
  have hx₁ : (m : ℝ) / n ≤ 1 := (div_le_one hn).mpr (by linarith)
  have k₀ := ker_near C ha hx₀ hx₁
  have k₁ := C.ker_le a (C.proj ((m : ℝ) / n)) ha
  have k₂ := C.ker_nonneg a (C.proj ((m : ℝ) / n))
  set u := a / n
  have c₁ : u ^ 2 ≤ 2 * (Real.cosh u - 1) := by
    have hu : 0 ≤ u / 2 := by positivity
    have h₁ := Real.self_le_sinh_iff.mpr hu
    have h₂ := Real.cosh_two_mul (u / 2)
    have h₃ := Real.cosh_sq (u / 2)
    rw [mul_div_cancel₀ u two_ne_zero] at h₂
    nlinarith [mul_self_le_mul_self hu h₁]
  have c₂ : 2 * (Real.cosh u - 1) ≤ u ^ 2 * Real.exp (u ^ 2 / 2) := by
    have h₁ := Real.cosh_le_exp_half_sq u
    have h₂ := Real.add_one_le_exp (-(u ^ 2 / 2))
    have h₃ := Real.exp_pos (u ^ 2 / 2)
    have h₄ : Real.exp (-(u ^ 2 / 2)) * Real.exp (u ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h₂ h₃.le]
  rw [bump, h]
  constructor
  · calc _ ≤ C.ker a (C.proj ((m : ℝ) / n)) * u ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  · calc _ ≤ 1 * (2 * (Real.cosh u - 1)) := by
          gcongr; linarith [sq_nonneg u]
      _ ≤ _ := by rw [one_mul]; exact c₂

end Kernels

section Occupations

variable {n : ℕ} {Ω : Type*} {E : Type} [NormedAddCommGroup E] (C : Cover E)
  {W : Fin n → ℝ≥0 → Ω → ℝ}

/-- The combination of four meeting times that detects the block between `q` and `r`. -/
private noncomputable def cross (C : Cover E) (W : Fin n → ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0)
    (p q r s : Fin n) (ω : Ω) : ℝ :=
  meet C W a T q r ω - meet C W a T p r ω - meet C W a T q s ω + meet C W a T p s ω

private lemma eq_meas (hc : ∀ r ω, Continuous (W r · ω)) (k l : Fin n) (ω : Ω) :
    MeasurableSet {t : ℝ | flow C W k t.toNNReal ω = flow C W l t.toNNReal ω} :=
  measurable_real_toNNReal (pair_closed C hc k l ω).measurableSet

private lemma together_int (hc : ∀ r ω, Continuous (W r · ω)) (a : ℝ) (k l : Fin n) (ω : Ω)
    (s t : ℝ) : IntervalIntegrable
      (fun u => a ^ 2 * Real.exp (-(a ^ 2 * u)) * together C W k l ω u) volume s t := by
  have hg : IntervalIntegrable (fun u : ℝ => a ^ 2 * Real.exp (-(a ^ 2 * u))) volume s t :=
    (by fun_prop : Continuous fun u : ℝ => a ^ 2 * Real.exp (-(a ^ 2 * u))).intervalIntegrable _ _
  have hm : Measurable (together C W k l ω) :=
    Measurable.ite (eq_meas C hc k l ω) measurable_const measurable_const
  rw [intervalIntegrable_iff] at hg ⊢
  refine hg.mul_bdd (c := 1) hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  unfold together
  split_ifs <;> simp

private lemma block_meas (hc : ∀ r ω, Continuous (W r · ω)) (A : Finset (Fin n)) (ω : Ω) :
    MeasurableSet {t : ℝ | IsBlock (fun j => flow C W j t.toNNReal ω) A} := by
  have : {t : ℝ | IsBlock (fun j => flow C W j t.toNNReal ω) A} =
      ⋃ i ∈ A, ⋂ j, {t : ℝ | flow C W j t.toNNReal ω = flow C W i t.toNNReal ω ↔ j ∈ A} := by
    ext t; simp [IsBlock]
  rw [this]
  refine A.measurableSet_biUnion fun i _ => MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ A
  · simpa only [hj, iff_true] using eq_meas C hc j i ω
  · simp only [hj, iff_false]
    exact (eq_meas C hc j i ω).compl

variable {p q r s z : Fin n}

open scoped Classical in
private lemma cross_eq (hc : ∀ r ω, Continuous (W r · ω)) (a : ℝ) (T : ℝ≥0) (ω : Ω) :
    cross C W a T p q r s ω = ∫ t in (0 : ℝ)..T, a ^ 2 * Real.exp (-(a ^ 2 * t)) *
      (together C W q r ω t - together C W p r ω t - together C W q s ω t +
        together C W p s ω t) ∧
    IntervalIntegrable (fun t => a ^ 2 * Real.exp (-(a ^ 2 * t)) *
      (together C W q r ω t - together C W p r ω t - together C W q s ω t +
        together C W p s ω t)) volume 0 T := by
  have hi (k l : Fin n) := together_int C hc a k l ω 0 T
  have h := (((hi q r).sub (hi p r)).sub (hi q s)).add (hi p s)
  simp only [mul_add, mul_sub]
  refine ⟨?_, h⟩
  rw [cross, intervalIntegral.integral_add (((hi q r).sub (hi p r)).sub (hi q s)) (hi p s),
    intervalIntegral.integral_sub ((hi q r).sub (hi p r)) (hi q s),
    intervalIntegral.integral_sub (hi q r) (hi p r)]
  rfl

variable (hc : ∀ r ω, Continuous (W r · ω)) (h₀ : ∀ r ω, W r 0 ω = 0)
  (hpq : p.val + 1 = q.val) (hqr : q ≤ r) (hrs : r.val + 1 = s.val)

include hc h₀ hpq hqr hrs in
/-- The combination of meeting times exceeds the occupation time of the run by at most the
meeting time of the left neighbour with label zero. -/
private lemma cross_le_occupation {a : ℝ} (ha : 0 < a) (T : ℝ≥0) (hz : z.val = 0) (ω : Ω) :
    ENNReal.ofReal (cross C W a T p q r s ω / a ^ 2) ≤
      occupation (fun j t => flow C W j t ω) (Finset.univ.filter fun j => q ≤ j ∧ j ≤ r) +
        ENNReal.ofReal (meet C W a T z p ω / a ^ 2) := by
  classical
  set A := Finset.univ.filter fun j => q ≤ j ∧ j ≤ r
  let S : Set ℝ := {t | IsBlock (fun j => flow C W j t.toNNReal ω) A}
  have hS : MeasurableSet S := block_meas C hc A ω
  obtain ⟨h₁, h₂⟩ := cross_eq C (p := p) (q := q) (r := r) (s := s) hc a T ω
  have h₃ := together_int C hc a z p ω 0 T
  have hfin : volume (S ∩ Set.Ioc 0 (T : ℝ)) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hI : IntervalIntegrable (S.indicator fun _ => a ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
    exact ((integrableOn_const measure_Ioc_lt_top.ne).indicator hS)
  have hv : ∫ t in (0 : ℝ)..T, S.indicator (fun _ => a ^ 2) t =
      volume.real (S ∩ Set.Ioc 0 (T : ℝ)) * a ^ 2 := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_indicator hS,
      Measure.restrict_restrict hS, setIntegral_const, smul_eq_mul]
  have key : cross C W a T p q r s ω - meet C W a T z p ω ≤
      volume.real (S ∩ Set.Ioc 0 (T : ℝ)) * a ^ 2 := by
    rw [h₁, meet, ← intervalIntegral.integral_sub h₂ h₃, ← hv]
    refine intervalIntegral.integral_mono_on T.coe_nonneg (h₂.sub h₃) hI fun t ht => ?_
    have hb := (block_bounds (flow_arcs C hc h₀ t.toNNReal ω) (v := z) hpq hqr hrs
      (.inl (by omega))).2
    have hb' : together C W q r ω t - together C W p r ω t - together C W q s ω t +
        together C W p s ω t - together C W z p ω t ≤ if t ∈ S then 1 else 0 := by
      have e : together C W z p ω t = together C W p z ω t := by
        by_cases h : flow C W z t.toNNReal ω = flow C W p t.toNNReal ω
        · simp [together, h]
        · simp [together, h, Ne.symm h]
      rw [e]
      have : together C W q r ω t - together C W p r ω t - together C W q s ω t +
        together C W p s ω t ≤ (if t ∈ S then 1 else 0) + together C W p z ω t := by
        exact hb
      linarith
    have he : Real.exp (-(a ^ 2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg a) ht.1))
    have he' := Real.exp_pos (-(a ^ 2 * t))
    rw [← mul_sub]
    by_cases h : t ∈ S
    · rw [Set.indicator_of_mem h]
      rw [ite_eq_left h] at hb'
      calc _ ≤ a ^ 2 * Real.exp (-(a ^ 2 * t)) * 1 := by gcongr
        _ ≤ a ^ 2 * 1 * 1 := by gcongr
        _ = a ^ 2 := by ring
    · rw [Set.indicator_of_notMem h]
      rw [ite_eq_right h] at hb'
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hb'
  have ha2 : 0 < a ^ 2 := by positivity
  calc _ ≤ ENNReal.ofReal (volume.real (S ∩ Set.Ioc 0 (T : ℝ)) +
        meet C W a T z p ω / a ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ ha2, add_mul, div_mul_cancel₀ _ ha2.ne']
        linarith
    _ ≤ ENNReal.ofReal (volume.real (S ∩ Set.Ioc 0 (T : ℝ))) +
        ENNReal.ofReal (meet C W a T z p ω / a ^ 2) := ENNReal.ofReal_add_le
    _ ≤ _ := by
        gcongr
        rw [measureReal_def, ENNReal.ofReal_toReal hfin]
        exact measure_mono fun t ht => ⟨ht.2.1.le, ht.1⟩

include hc h₀ hpq hqr hrs in
private lemma occupation_le_cross {a : ℝ} (ha : 0 < a) {T₀ T : ℝ≥0} (hT : T₀ ≤ T) (ω : Ω) :
    volume ({t : ℝ | IsBlock (fun j => flow C W j t.toNNReal ω)
      (Finset.univ.filter fun j => q ≤ j ∧ j ≤ r)} ∩ Set.Ioc 0 (T₀ : ℝ)) ≤
      ENNReal.ofReal (Real.exp (a ^ 2 * T₀) * (cross C W a T p q r s ω / a ^ 2)) := by
  classical
  set A := Finset.univ.filter fun j => q ≤ j ∧ j ≤ r
  let S : Set ℝ := {t | IsBlock (fun j => flow C W j t.toNNReal ω) A}
  have hS : MeasurableSet S := block_meas C hc A ω
  obtain ⟨h₁, h₂⟩ := cross_eq C (p := p) (q := q) (r := r) (s := s) hc a T ω
  have hT' : (T₀ : ℝ) ≤ T := by exact_mod_cast hT
  have hfin : volume (S ∩ Set.Ioc 0 (T₀ : ℝ)) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  let c := a ^ 2 * Real.exp (-(a ^ 2 * T₀))
  have hU : MeasurableSet (S ∩ Set.Ioc 0 (T₀ : ℝ)) := hS.inter measurableSet_Ioc
  have hI : IntervalIntegrable ((S ∩ Set.Ioc 0 (T₀ : ℝ)).indicator fun _ => c) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
    exact ((integrableOn_const measure_Ioc_lt_top.ne).indicator hU)
  have hv : ∫ t in (0 : ℝ)..T, (S ∩ Set.Ioc 0 (T₀ : ℝ)).indicator (fun _ => c) t =
      volume.real (S ∩ Set.Ioc 0 (T₀ : ℝ)) * c := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_indicator hU,
      Measure.restrict_restrict hU, setIntegral_const, smul_eq_mul, Set.inter_assoc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hT')]
  have key : volume.real (S ∩ Set.Ioc 0 (T₀ : ℝ)) * c ≤ cross C W a T p q r s ω := by
    rw [h₁, ← hv]
    refine intervalIntegral.integral_mono_on T.coe_nonneg hI h₂ fun t ht => ?_
    have hb := (block_bounds (flow_arcs C hc h₀ t.toNNReal ω) (v := p) hpq hqr hrs
      (.inl le_rfl)).1
    have hb' : (if t ∈ S then (1 : ℝ) else 0) ≤ together C W q r ω t - together C W p r ω t -
        together C W q s ω t + together C W p s ω t := by
      exact hb
    by_cases h : t ∈ S ∩ Set.Ioc 0 (T₀ : ℝ)
    · rw [Set.indicator_of_mem h]
      rw [ite_eq_left h.1] at hb'
      have : Real.exp (-(a ^ 2 * T₀)) ≤ Real.exp (-(a ^ 2 * t)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg a)))
      calc c = a ^ 2 * Real.exp (-(a ^ 2 * T₀)) * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (by positivity) (le_trans (by split_ifs <;> norm_num) hb')
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha2 : 0 < a ^ 2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ ha2]
  have e : Real.exp (a ^ 2 * T₀) * c = a ^ 2 := by
    rw [mul_left_comm, ← Real.exp_add]; simp
  calc _ = Real.exp (a ^ 2 * T₀) * (volume.real (S ∩ Set.Ioc 0 (T₀ : ℝ)) * c) := by
        rw [mul_left_comm, e]; rfl
    _ ≤ _ := by gcongr

include hc h₀ hpq hqr hrs in
private lemma cross_bounds (a : ℝ) (T : ℝ≥0) (ω : Ω) : 0 ≤ cross C W a T p q r s ω ∧
    cross C W a T p q r s ω ≤ 2 ∧ cross C W a T p q r s ω ≤ 2 * (a ^ 2 * T) := by
  classical
  have b₁ := meet_bounds C hc a T q r ω
  have b₂ := meet_bounds C hc a T p r ω
  have b₃ := meet_bounds C hc a T q s ω
  have b₄ := meet_bounds C hc a T p s ω
  refine ⟨?_, by unfold cross; linarith [b₁.2.1, b₄.2.1, b₂.1, b₃.1],
    by unfold cross; linarith [b₁.2.2, b₄.2.2, b₂.1, b₃.1]⟩
  rw [(cross_eq C hc a T ω).1]
  refine intervalIntegral.integral_nonneg T.coe_nonneg fun t _ => ?_
  have hb := (block_bounds (flow_arcs C hc h₀ t.toNNReal ω) (v := p) hpq hqr hrs
    (.inl le_rfl)).1
  have hb' : (if IsBlock (fun j => flow C W j t.toNNReal ω)
      (Finset.univ.filter fun j => q ≤ j ∧ j ≤ r) then (1 : ℝ) else 0) ≤
      together C W q r ω t - together C W p r ω t -
        together C W q s ω t + together C W p s ω t := by
    exact hb
  exact mul_nonneg (by positivity) (le_trans (by split_ifs <;> norm_num) hb')

end Occupations

section SecondMoment

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (C : Cover E)
  (D : Drivers n P) (hW : ∀ r t, Measurable (D.noise r t))
  (hc : ∀ r ω, Continuous (D.noise r · ω)) (h₀ : ∀ r ω, D.noise r 0 ω = 0)

omit [IsProbabilityMeasure P] in
private lemma cross_known {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ r t, Measurable (W r t))
    (hc : ∀ r ω, Continuous (W r · ω)) (a : ℝ) (T : ℝ≥0) {J : ℕ} {p q r s : Fin n}
    (hp : p.val < J) (hq : q.val < J) (hr : r.val < J) (hs : s.val < J) :
    Measurable[history hW J 0] (cross C W a T p q r s) :=
  (((meet_known C hW hc a T hq hr).sub (meet_known C hW hc a T hp hr)).sub
    (meet_known C hW hc a T hq hs)).add (meet_known C hW hc a T hp hs)

private lemma cross_int {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ r t, Measurable (W r t))
    (hc : ∀ r ω, Continuous (W r · ω)) (a : ℝ) (T : ℝ≥0) (p q r s : Fin n) :
    Integrable (cross C W a T p q r s) P :=
  (((meet_int C hW hc a T q r).sub (meet_int C hW hc a T p r)).sub
    (meet_int C hW hc a T q s)).add (meet_int C hW hc a T p s)

include hW hc h₀ in
private lemma cross_mean {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (J : ℕ) (T : ℝ≥0) {p q r s : Fin n}
    (hpq : p.val + 1 = q.val) (hrs : r.val + 1 = s.val) (hqs : q.val + m = s.val) {Z : Ω → ℝ}
    (hZ : Measurable[history hW J 0] Z) {b : ℝ} (hZ₀ : ∀ ω, 0 ≤ Z ω) (hb : ∀ ω, Z ω ≤ b) :
    |∫ ω, Z ω * cross C D.noise a T p q r s ω ∂P - bump C n m a * ∫ ω, Z ω ∂P| ≤
      4 * Real.exp (-(a ^ 2 * T)) * ∫ ω, Z ω ∂P +
        b * (P.real (hitBelow C D.noise J T q r) + P.real (hitBelow C D.noise J T p r) +
          P.real (hitBelow C D.noise J T q s) + P.real (hitBelow C D.noise J T p s)) := by
  have hZ' : Measurable Z := hZ.mono ((history hW J).le 0) le_rfl
  have hZa (ω : Ω) : ‖Z ω‖ ≤ b := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ₀ ω)]; exact hb ω
  have hi (k l : Fin n) : Integrable (fun ω => Z ω * meet C D.noise a T k l ω) P :=
    (meet_int C hW hc a T k l).bdd_mul hZ'.aestronglyMeasurable (ae_of_all _ hZa)
  have h (k l : Fin n) := meet_mean C D hW hc h₀ ha J k l T hZ hZ₀ hb
  have e : ∫ ω, Z ω * cross C D.noise a T p q r s ω ∂P =
      ∫ ω, Z ω * meet C D.noise a T q r ω ∂P - ∫ ω, Z ω * meet C D.noise a T p r ω ∂P -
        ∫ ω, Z ω * meet C D.noise a T q s ω ∂P + ∫ ω, Z ω * meet C D.noise a T p s ω ∂P := by
    have i₁ : Integrable (fun ω => Z ω * meet C D.noise a T q r ω -
        Z ω * meet C D.noise a T p r ω) P := (hi q r).sub (hi p r)
    have i₂ : Integrable (fun ω => Z ω * meet C D.noise a T q r ω -
        Z ω * meet C D.noise a T p r ω - Z ω * meet C D.noise a T q s ω) P := i₁.sub (hi q s)
    rw [← integral_sub (hi q r) (hi p r), ← integral_sub i₁ (hi q s), ← integral_add i₂ (hi p s)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [cross]; ring
  have h₁ := h q r
  have h₂ := h p r
  have h₃ := h q s
  have h₄ := h p s
  have e₁ : (p.val : ℝ) + 1 = q.val := by exact_mod_cast hpq
  have e₂ : (r.val : ℝ) + 1 = s.val := by exact_mod_cast hrs
  have e₃ : (q.val : ℝ) + m = s.val := by exact_mod_cast hqs
  rw [show (r.val : ℝ) - q.val = m - 1 by linarith] at h₁
  rw [show (r.val : ℝ) - p.val = m by linarith] at h₂
  rw [show (s.val : ℝ) - q.val = m by linarith] at h₃
  rw [show (s.val : ℝ) - p.val = m + 1 by linarith] at h₄
  rw [e, bump]
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

include hW hc h₀ in
private lemma cross_mean_one {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0) {p q r s : Fin n}
    (hpq : p.val + 1 = q.val) (hrs : r.val + 1 = s.val) (hqs : q.val + m = s.val) :
    |∫ ω, cross C D.noise a T p q r s ω ∂P - bump C n m a| ≤
      4 * Real.exp (-(a ^ 2 * T)) := by
  have h := cross_mean C D hW hc h₀ ha 0 T hpq hrs hqs (Z := fun _ => 1) measurable_const
    (b := 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  have e (k l : Fin n) : hitBelow C D.noise 0 T k l = ∅ := by
    ext ω; simp [hitBelow]
  simpa [e] using h

include hW hc h₀ in
private lemma meet_mean_one {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0) (k l : Fin n) :
    ∫ ω, meet C D.noise a T k l ω ∂P ≤
      C.ker a (C.proj (((l.val : ℝ) - k.val) / n)) + Real.exp (-(a ^ 2 * T)) := by
  have h := meet_mean C D hW hc h₀ ha 0 k l T (Z := fun _ => 1) measurable_const
    (b := 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  have e : hitBelow C D.noise 0 T k l = ∅ := by
    ext ω; simp [hitBelow]
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one, e, measureReal_empty,
    add_zero] at h
  linarith [(abs_le.mp h).2]

include hW hc h₀ in
/-- Two labels far apart are unlikely to have merged by time `T`. -/
private lemma far_prob {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) {k l : Fin n}
    (h₁ : y ≤ ((l.val : ℝ) - k.val) / n) (h₂ : ((l.val : ℝ) - k.val) / n ≤ 1 - y) :
    P.real {ω | flow C D.noise k T ω = flow C D.noise l T ω} ≤
      Real.exp (a ^ 2 * T) * (2 * Real.exp (-(a * y))) :=
  (merged_prob C D hW hc h₀ ha k l T).trans
    (mul_le_mul_of_nonneg_left (ker_far C ha hy h₁ h₂) (Real.exp_pos _).le)

include hW hc h₀ in
private lemma hit_prob {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) {j p k l s : Fin n}
    (hjp : j < p) (hpk : p ≤ k) (hpl : p ≤ l) (hks : k ≤ s) (hls : l ≤ s)
    (h₁ : y ≤ ((p.val : ℝ) - j.val) / n) (h₂ : (s.val : ℝ) / n ≤ 1 - y) :
    P.real (hitBelow C D.noise (j.val + 1) T k l) ≤
      3 * (Real.exp (a ^ 2 * T) * (2 * Real.exp (-(a * y)))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  let z : Fin n := ⟨0, j.pos⟩
  have cast {i j : Fin n} (h : i ≤ j) : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
  have hj0 : (0 : ℝ) ≤ j.val := by positivity
  have hz : (z.val : ℝ) = 0 := by simp [z]
  have far (x : Fin n) (hx : p ≤ x) (hxs : x ≤ s) := far_prob C D hW hc h₀ ha T hy (k := z)
    (l := x) (h₁.trans (div_le_div_of_nonneg_right (by linarith [cast hx]) hn.le))
    (le_trans (div_le_div_of_nonneg_right (by linarith [cast hxs]) hn.le) h₂)
  have hjp' := far_prob C D hW hc h₀ ha T hy (k := j) (l := p) h₁
    (le_trans (div_le_div_of_nonneg_right (by linarith [cast (hpk.trans hks)]) hn.le) h₂)
  have hsub : hitBelow C D.noise (j.val + 1) T k l ⊆
      {ω | flow C D.noise j T ω = flow C D.noise p T ω} ∪
      ({ω | flow C D.noise z T ω = flow C D.noise k T ω} ∪
        {ω | flow C D.noise z T ω = flow C D.noise l T ω}) := by
    rintro ω ⟨w, hw, h | h⟩
    · rcases cross_merge (flow_arcs C hc h₀ T ω) (p := w) (j := j) (k := p) (l := k) (z := z)
        (by omega) hjp hpk rfl (.inr h) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases cross_merge (flow_arcs C hc h₀ T ω) (p := w) (j := j) (k := p) (l := l) (z := z)
        (by omega) hjp hpl rfl (.inr h) with h | h
      · exact .inl h
      · exact .inr (.inr h)
  have := (measureReal_mono (μ := P) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))
  linarith [far k hpk hks, far l hpl hls]

include hW hc h₀ in
/-- Two runs with a wide gap between them are almost uncorrelated from above. -/
private lemma cross_far {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0) {y : ℝ} (hy : 0 ≤ y)
    {p q r s p' q' r' s' : Fin n} (hpq : p.val + 1 = q.val) (hqr : q ≤ r)
    (hrs : r.val + 1 = s.val) (hsp : s < p') (hpq' : p'.val + 1 = q'.val) (hqr' : q' ≤ r')
    (hrs' : r'.val + 1 = s'.val) (hqs' : q'.val + m = s'.val)
    (h₁ : y ≤ ((p'.val : ℝ) - s.val) / n) (h₂ : (s'.val : ℝ) / n ≤ 1 - y) :
    ∫ ω, cross C D.noise a T p q r s ω * cross C D.noise a T p' q' r' s' ω ∂P ≤
      (bump C n m a + 4 * Real.exp (-(a ^ 2 * T))) * ∫ ω, cross C D.noise a T p q r s ω ∂P +
        24 * (Real.exp (a ^ 2 * T) * (2 * Real.exp (-(a * y)))) := by
  have hb (ω : Ω) := cross_bounds C hc h₀ hpq hqr hrs a T ω
  have h := cross_mean C D hW hc h₀ ha (s.val + 1) T hpq' hrs' hqs'
    (cross_known C hW hc a T (p := p) (q := q) (r := r) (s := s) (by omega) (by omega)
      (by omega) (by omega)) (fun ω => (hb ω).1) (fun ω => (hb ω).2.1)
  have hp (k l : Fin n) (hk : p' ≤ k) (hl : p' ≤ l) (hk' : k ≤ s') (hl' : l ≤ s') :=
    hit_prob C D hW hc h₀ ha T hy hsp hk hl hk' hl' h₁ h₂
  have g₁ := hp q' r' (by omega) (by omega) (by omega) (by omega)
  have g₂ := hp p' r' (by omega) (by omega) (by omega) (by omega)
  have g₃ := hp q' s' (by omega) (by omega) (by omega) (by omega)
  have g₄ := hp p' s' (by omega) (by omega) (by omega) (by omega)
  linarith [(abs_le.mp h).2]

include hW hc h₀ in
private lemma cross_near {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0)
    {p q r s p' q' r' s' : Fin n} (hpq : p.val + 1 = q.val) (hqr : q ≤ r)
    (hrs : r.val + 1 = s.val) (hqs : q.val + m = s.val) (hpq' : p'.val + 1 = q'.val)
    (hqr' : q' ≤ r') (hrs' : r'.val + 1 = s'.val) :
    ∫ ω, cross C D.noise a T p q r s ω * cross C D.noise a T p' q' r' s' ω ∂P ≤
      2 * (a ^ 2 * T) * (bump C n m a + 4 * Real.exp (-(a ^ 2 * T))) := by
  have hb (ω : Ω) := cross_bounds C hc h₀ hpq hqr hrs a T ω
  have hb' (ω : Ω) := cross_bounds C hc h₀ hpq' hqr' hrs' a T ω
  have hi := cross_int (P := P) C hW hc a T p q r s
  have hi' := cross_int (P := P) C hW hc a T p' q' r' s'
  have h := cross_mean_one C D hW hc h₀ ha T hpq hrs hqs
  calc _ ≤ ∫ ω, 2 * (a ^ 2 * T) * cross C D.noise a T p q r s ω ∂P := by
        refine integral_mono (hi.mul_bdd (c := 2) hi'.aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)) (hi.const_mul _) fun ω => ?_
        · rw [Real.norm_eq_abs, abs_of_nonneg (hb' ω).1]; exact (hb' ω).2.1
        · dsimp only
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hb' ω).2.2 (hb ω).1
    _ = 2 * (a ^ 2 * T) * ∫ ω, cross C D.noise a T p q r s ω ∂P := integral_const_mul _ _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [(abs_le.mp h).2]

end SecondMoment

section Sums

variable {n : ℕ} [NeZero n] {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (C : Cover E)
  (D : Drivers n P) (hW : ∀ r t, Measurable (D.noise r t))
  (hc : ∀ r ω, Continuous (D.noise r · ω)) (h₀ : ∀ r ω, D.noise r 0 ω = 0)

omit mΩ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The scaled meeting-time statistic of the run of `m` labels starting at `i`. -/
private noncomputable def stat (C : Cover E) (W : Fin n → ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0)
    (m i : ℕ) (ω : Ω) : ℝ :=
  cross C W a T (Fin.ofNat n (i - 1)) (Fin.ofNat n i) (Fin.ofNat n (i + m - 1))
    (Fin.ofNat n (i + m)) ω

private lemma labels {m i : ℕ} (hm : 0 < m) (hi : 0 < i) (hin : i + m < n) :
    (Fin.ofNat n (i - 1)).val = i - 1 ∧ (Fin.ofNat n i).val = i ∧
      (Fin.ofNat n (i + m - 1)).val = i + m - 1 ∧ (Fin.ofNat n (i + m)).val = i + m :=
  ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt hin⟩

include hW hc h₀ in
private lemma stat_facts {m i : ℕ} (hm : 0 < m) (hi : 0 < i) (hin : i + m < n) {a : ℝ}
    (ha : 0 ≤ a) (T : ℝ≥0) :
    (∀ ω, 0 ≤ stat C D.noise a T m i ω ∧ stat C D.noise a T m i ω ≤ 2) ∧
    Measurable (stat C D.noise a T m i) ∧ Integrable (stat C D.noise a T m i) P ∧
    |∫ ω, stat C D.noise a T m i ω ∂P - bump C n m a| ≤ 4 * Real.exp (-(a ^ 2 * T)) := by
  obtain ⟨l₁, l₂, l₃, l₄⟩ := labels (n := n) hm hi hin
  refine ⟨fun ω => ?_, ?_, cross_int C hW hc a T _ _ _ _,
    cross_mean_one C D hW hc h₀ ha T (by omega) (by omega) (by omega)⟩
  · have := cross_bounds C hc h₀ (p := Fin.ofNat n (i - 1)) (q := Fin.ofNat n i)
      (r := Fin.ofNat n (i + m - 1)) (s := Fin.ofNat n (i + m)) (by omega)
      (by rw [Fin.le_def]; omega) (by omega) a T ω
    exact ⟨this.1, this.2.1⟩
  · exact (cross_known C hW hc a T (J := n) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)
      (Fin.isLt _)).mono ((history hW n).le 0) le_rfl

include hW hc h₀ in
private lemma stat_pair {m R i j : ℕ} (hm : 0 < m) (hR : m + 1 < R)
    (hi : i ∈ Finset.Ico R (n - R)) (hj : j ∈ Finset.Ico R (n - R)) {a : ℝ} (ha : 0 ≤ a)
    (T : ℝ≥0) (hB : 0 ≤ bump C n m a) :
    ∫ ω, stat C D.noise a T m i ω * stat C D.noise a T m j ω ∂P ≤
      (bump C n m a + 4 * Real.exp (-(a ^ 2 * T))) ^ 2 +
        24 * (Real.exp (a ^ 2 * T) * (2 * Real.exp (-(a * (((R : ℝ) - m - 1) / n))))) +
        if i < j + R ∧ j < i + R then
          2 * (a ^ 2 * T) * (bump C n m a + 4 * Real.exp (-(a ^ 2 * T))) else 0 := by
  rw [Finset.mem_Ico] at hi hj
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy : 0 ≤ ((R : ℝ) - m - 1) / n := by
    have : (m : ℝ) + 1 ≤ R := by exact_mod_cast hR.le
    exact div_nonneg (by linarith) hn.le
  set B₄ := bump C n m a + 4 * Real.exp (-(a ^ 2 * T)) with hB₄
  have hB₄' : 0 ≤ B₄ := by positivity
  set η := Real.exp (a ^ 2 * T) * (2 * Real.exp (-(a * (((R : ℝ) - m - 1) / n))))
  have hη : 0 ≤ η := by positivity
  have mean (i : ℕ) (hi : R ≤ i ∧ i < n - R) : ∫ ω, stat C D.noise a T m i ω ∂P ≤ B₄ := by
    have := (stat_facts C D hW hc h₀ hm (i := i) (by omega) (by omega) ha T).2.2.2
    linarith [(abs_le.mp this).2]
  have far (i j : ℕ) (hi : R ≤ i ∧ i < n - R) (hj : R ≤ j ∧ j < n - R) (hij : i + R ≤ j) :
      ∫ ω, stat C D.noise a T m i ω * stat C D.noise a T m j ω ∂P ≤ B₄ ^ 2 + 24 * η := by
    obtain ⟨l₁, l₂, l₃, l₄⟩ := labels (n := n) (i := i) hm (by omega) (by omega)
    obtain ⟨k₁, k₂, k₃, k₄⟩ := labels (n := n) (i := j) hm (by omega) (by omega)
    have h := cross_far C D hW hc h₀ (m := m) ha T hy (p := Fin.ofNat n (i - 1))
      (q := Fin.ofNat n i) (r := Fin.ofNat n (i + m - 1)) (s := Fin.ofNat n (i + m))
      (p' := Fin.ofNat n (j - 1)) (q' := Fin.ofNat n j) (r' := Fin.ofNat n (j + m - 1))
      (s' := Fin.ofNat n (j + m)) (by omega) (by rw [Fin.le_def]; omega) (by omega)
      (by rw [Fin.lt_def]; omega) (by omega) (by rw [Fin.le_def]; omega) (by omega) (by omega)
      (by
        rw [k₁, l₄]
        refine div_le_div_of_nonneg_right ?_ hn.le
        have : (R : ℝ) + (i + m : ℕ) ≤ ((j - 1 : ℕ) : ℝ) + m + 1 := by exact_mod_cast (by omega)
        linarith)
      (by
        rw [k₄, div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne', one_mul]
        have : ((j + m : ℕ) : ℝ) + R ≤ n + m + 1 := by exact_mod_cast (by omega)
        linarith)
    have h' := mean i hi
    change ∫ ω, stat C D.noise a T m i ω * stat C D.noise a T m j ω ∂P ≤
      B₄ * ∫ ω, stat C D.noise a T m i ω ∂P + 24 * η at h
    nlinarith [mul_le_mul_of_nonneg_left h' hB₄']
  split_ifs with h
  · obtain ⟨l₁, l₂, l₃, l₄⟩ := labels (n := n) (i := i) hm (by omega) (by omega)
    obtain ⟨k₁, k₂, k₃, k₄⟩ := labels (n := n) (i := j) hm (by omega) (by omega)
    have h := cross_near C D hW hc h₀ (m := m) ha T (p := Fin.ofNat n (i - 1))
      (q := Fin.ofNat n i) (r := Fin.ofNat n (i + m - 1)) (s := Fin.ofNat n (i + m))
      (p' := Fin.ofNat n (j - 1)) (q' := Fin.ofNat n j) (r' := Fin.ofNat n (j + m - 1))
      (s' := Fin.ofNat n (j + m)) (by omega) (by rw [Fin.le_def]; omega) (by omega) (by omega)
      (by omega) (by rw [Fin.le_def]; omega) (by omega)
    exact h.trans (le_add_of_nonneg_left (by positivity))
  · rw [add_zero]
    rcases le_or_gt (i + R) j with h' | h'
    · exact far i j hi hj h'
    · simp_rw [mul_comm (stat C D.noise a T m i _)]
      exact far j i hj hi (by omega)

include hW hc h₀ in
/-- The second moment of the sum over the runs away from the ends. -/
private lemma sum_sq {m R : ℕ} (hm : 0 < m) (hR : m + 1 < R) {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0)
    (hB : 0 ≤ bump C n m a) :
    ∫ ω, (∑ i ∈ Finset.Ico R (n - R), stat C D.noise a T m i ω) ^ 2 ∂P ≤
      (n : ℝ) ^ 2 * ((bump C n m a + 4 * Real.exp (-(a ^ 2 * T))) ^ 2 +
        24 * (Real.exp (a ^ 2 * T) * (2 * Real.exp (-(a * (((R : ℝ) - m - 1) / n)))))) +
      n * (2 * R) * (2 * (a ^ 2 * T) * (bump C n m a + 4 * Real.exp (-(a ^ 2 * T)))) := by
  set I := Finset.Ico R (n - R)
  set F := (bump C n m a + 4 * Real.exp (-(a ^ 2 * T))) ^ 2 +
    24 * (Real.exp (a ^ 2 * T) * (2 * Real.exp (-(a * (((R : ℝ) - m - 1) / n)))))
  set G := 2 * (a ^ 2 * T) * (bump C n m a + 4 * Real.exp (-(a ^ 2 * T)))
  have hF : 0 ≤ F := by positivity
  have hG : 0 ≤ G := by positivity
  have facts (i : ℕ) (hi : i ∈ I) := by
    rw [Finset.mem_Ico] at hi
    exact stat_facts C D hW hc h₀ hm (i := i) (by omega) (by omega) ha T
  have hint (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
      Integrable (fun ω => stat C D.noise a T m i ω * stat C D.noise a T m j ω) P :=
    (facts i hi).2.2.1.mul_bdd (c := 2) (facts j hj).2.1.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        have := (facts j hj).1 ω
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  have hcard : (I.card : ℝ) ≤ n := by
    rw [Nat.card_Ico]; exact_mod_cast (show n - R - R ≤ n by omega)
  have near (i : ℕ) : ∑ j ∈ I, (if i < j + R ∧ j < i + R then G else 0) ≤ 2 * R * G := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hG
    have hs : I.filter (fun j => i < j + R ∧ j < i + R) ⊆ Finset.Ico (i + 1 - R) (i + R) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ico]; omega
    have := Finset.card_le_card hs
    rw [Nat.card_Ico] at this
    exact_mod_cast (show _ ≤ 2 * R by omega)
  calc _ = ∑ i ∈ I, ∑ j ∈ I,
        ∫ ω, stat C D.noise a T m i ω * stat C D.noise a T m j ω ∂P := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hint i hi j hj]
        exact Finset.sum_congr rfl fun i hi => integral_finsetSum _ fun j hj => hint i hi j hj
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (F + if i < j + R ∧ j < i + R then G else 0) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          stat_pair C D hW hc h₀ hm hR hi hj ha T hB
    _ ≤ ∑ i ∈ I, (n * F + 2 * R * G) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hcard hF) (near i)
    _ = I.card * (n * F + 2 * R * G) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * (n * F + 2 * R * G) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end Sums

section Lengths

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (C : Cover E)
  (D : Drivers n P) (hW : ∀ r t, Measurable (D.noise r t))
  (hc : ∀ r ω, Continuous (D.noise r · ω)) (h₀ : ∀ r ω, D.noise r 0 ω = 0)

private lemma scale_tendsto (n : ℕ) : Tendsto (fun k : ℕ =>
    Real.exp (1 / ((k : ℝ) + 1)) * (Real.exp ((1 / ((k : ℝ) + 1) / n) ^ 2 / 2) / (n : ℝ) ^ 2 +
      4 * (((k : ℝ) + 1) ^ 2 * Real.exp (-((k : ℝ) + 1) ^ 2)))) atTop
    (𝓝 (1 / (n : ℝ) ^ 2)) := by
  have h₁ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h₂ : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h₃ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h₂
  have h₄ := ((((h₁.div_const (n : ℝ)).pow 2).div_const 2).rexp).div_const ((n : ℝ) ^ 2)
  have := h₁.rexp.mul (h₄.add (h₃.const_mul 4))
  simpa [Function.comp_def, neg_sq] using this

include hW hc h₀ in
/-- A run away from the ends has occupation time below a measurable function whose mean is at
most `1 / n²`. -/
private lemma occupation_mean {m : ℕ} (hm : 0 < m) (hmn : m < n) {p q r s : Fin n}
    (hpq : p.val + 1 = q.val) (hqr : q ≤ r) (hrs : r.val + 1 = s.val)
    (hqs : q.val + m = s.val) : ∃ H : Ω → ℝ≥0∞, Measurable H ∧
      (∀ ω, occupation (fun j t => flow C D.noise j t ω)
        (Finset.univ.filter fun j => q ≤ j ∧ j ≤ r) ≤ H ω) ∧
      ∫⁻ ω, H ω ∂P ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  let b (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let T (k : ℕ) : ℝ≥0 := ((k : ℝ≥0) + 1) ^ 4
  let T₀ (k : ℕ) : ℝ≥0 := (k : ℝ≥0) + 1
  have hb (k : ℕ) : 0 < b k := by positivity
  have hT (k : ℕ) : T₀ k ≤ T k := le_self_pow₀ (by simp [T₀]) (by norm_num)
  have hn : (0 : ℝ) < n := by exact_mod_cast hm.trans hmn
  have e₁ (k : ℕ) : b k ^ 2 * T₀ k = 1 / ((k : ℝ) + 1) := by
    simp only [b, T₀]; push_cast; field_simp
  have e₂ (k : ℕ) : b k ^ 2 * T k = ((k : ℝ) + 1) ^ 2 := by
    simp only [b, T]; push_cast; field_simp
  let G (k : ℕ) (ω : Ω) : ℝ :=
    Real.exp (b k ^ 2 * T₀ k) * (cross C D.noise (b k) (T k) p q r s ω / b k ^ 2)
  have hGm (k : ℕ) : Measurable (G k) :=
    (((cross_known C hW hc (b k) (T k) (J := n) p.isLt q.isLt r.isLt s.isLt).mono
      ((history hW n).le 0) le_rfl).div_const _).const_mul _
  have hGi (k : ℕ) : Integrable (G k) P :=
    ((cross_int C hW hc (b k) (T k) p q r s).div_const _).const_mul _
  have hG₀ (k : ℕ) (ω : Ω) : 0 ≤ G k ω := by
    have := (cross_bounds C hc h₀ hpq hqr hrs (b k) (T k) ω).1
    positivity
  refine ⟨fun ω => liminf (fun k => ENNReal.ofReal (G k ω)) atTop,
    Measurable.liminf fun k => (hGm k).ennreal_ofReal, fun ω => ?_, ?_⟩
  · let S : Set ℝ := {t | IsBlock (fun j => flow C D.noise j t.toNNReal ω)
      (Finset.univ.filter fun j => q ≤ j ∧ j ≤ r)}
    let A (k : ℕ) : Set ℝ := S ∩ Set.Ioc 0 (T₀ k : ℝ)
    have hmono : Monotone A := fun i j hij => Set.inter_subset_inter_right _
      (Set.Ioc_subset_Ioc_right (by
        simp only [T₀]; push_cast; have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith))
    have hU : ⋃ k, A k = S ∩ Set.Ioi 0 := by
      rw [← Set.inter_iUnion]
      congr 1
      ext t
      simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
      refine ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact ⟨k, h, by simp only [T₀]; push_cast; linarith⟩
    have hlim := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hU] at hlim
    have hocc : occupation (fun j t => flow C D.noise j t ω)
        (Finset.univ.filter fun j => q ≤ j ∧ j ≤ r) ≤ volume (S ∩ Set.Ioi 0) := by
      have hs : {t : ℝ | 0 ≤ t ∧ t ∈ S} ⊆ (S ∩ Set.Ioi 0) ∪ {0} := by
        rintro t ⟨h, h'⟩
        rcases h.eq_or_lt with rfl | h
        · exact .inr rfl
        · exact .inl ⟨h', h⟩
      refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
      rw [Real.volume_singleton, add_zero]
    refine hocc.trans ?_
    rw [← hlim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k =>
      occupation_le_cross C hc h₀ hpq hqr hrs (hb k) (hT k) ω)
  · refine (lintegral_liminf_le fun k => (hGm k).ennreal_ofReal).trans ?_
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (scale_tendsto n)
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
    dsimp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi k) (ae_of_all _ (hG₀ k))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := (abs_le.mp (cross_mean_one C D hW hc h₀ (hb k).le (T k) hpq hrs hqs)).2
    have h' := (bump_bounds C hm hmn (hb k).le).2
    have hb2 : 0 < b k ^ 2 := pow_pos (hb k) 2
    simp only [G]
    rw [integral_const_mul, integral_div, e₁]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [div_le_iff₀ hb2]
    rw [e₂] at h
    have e₃ : (Real.exp ((1 / ((k : ℝ) + 1) / n) ^ 2 / 2) / (n : ℝ) ^ 2 +
        4 * (((k : ℝ) + 1) ^ 2 * Real.exp (-((k : ℝ) + 1) ^ 2))) * b k ^ 2 =
        (b k / n) ^ 2 * Real.exp ((b k / n) ^ 2 / 2) +
          4 * Real.exp (-((k : ℝ) + 1) ^ 2) := by
      have : (((k : ℝ) + 1) ^ 2) * b k ^ 2 = 1 := by simp only [b]; field_simp
      rw [add_mul, div_pow (b k)]
      linear_combination 4 * Real.exp (-((k : ℝ) + 1) ^ 2) * this
    rw [e₃]
    have e₄ : -((k : ℝ) + 1) ^ 2 = -(((k : ℝ) + 1) ^ 2) := by ring
    linarith

omit mΩ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A run at an end is no longer a block once a neighbouring unit gap has closed. -/
private lemma edge_length {W : Fin n → ℝ≥0 → Ω → ℝ} (hc : ∀ r ω, Continuous (W r · ω))
    {A : Finset (Fin n)} {u v : Fin n}
    (hA : ∀ c : Fin n → E, IsBlock c A → c u ≠ c v) {t₀ : ℝ≥0} {ω : Ω}
    (h : flow C W u t₀ ω = flow C W v t₀ ω) :
    occupation (fun j t => flow C W j t ω) A ≤ t₀ := by
  have hs : {t : ℝ | 0 ≤ t ∧ IsBlock (fun j => flow C W j t.toNNReal ω) A} ⊆
      Set.Icc 0 (t₀ : ℝ) := by
    rintro t ⟨h0, hb⟩
    refine ⟨h0, not_lt.mp fun hlt => hA _ hb (flow_merged C hc ?_ h)⟩
    exact NNReal.le_toNNReal_of_coe_le hlt.le
  refine (measure_mono hs).trans ?_
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

end Lengths

section Rows

private noncomputable def upper (x : ℝ) : ℝ :=
  Real.exp ((1 / x) ^ 2 / 2) + 4 * (x ^ 2 * Real.exp (-x ^ 2))

private noncomputable def lower (m : ℕ) (x : ℝ) : ℝ := 1 - m / x - 4 * (x ^ 2 * Real.exp (-x ^ 2))

private noncomputable def tiny (m : ℕ) (x : ℝ) : ℝ := Real.exp (x ^ 2 - x ^ 3 + (m + 1))

private noncomputable def spread (m : ℕ) (x : ℝ) : ℝ :=
  upper x ^ 2 + 48 * (x ^ 4 * tiny m x) + 8 * upper x / x ^ 8 -
    2 * (lower m x * (1 - 4 / x ^ 12)) + 1

private noncomputable def loss (m : ℕ) (x : ℝ) : ℝ :=
  2 * (x ^ 2 * tiny m x) + x ^ 2 * Real.exp (-x ^ 2)

variable {n : ℕ} [NeZero n] {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (C : Cover E)
  (D : Drivers n P) (hW : ∀ r t, Measurable (D.noise r t))
  (hc : ∀ r ω, Continuous (D.noise r · ω)) (h₀ : ∀ r ω, D.noise r 0 ω = 0)

/-- The scales of one row: `n = x¹⁶`, rate `n / x`, time `x⁴ / n²` and margin about `x⁴`. -/
private structure Scales (n m R : ℕ) (x : ℝ) : Prop where
  pos : 0 < m
  one : 1 ≤ x
  size : x ^ 16 = n
  margin : m + 1 < R
  wide : x ^ 4 ≤ R
  narrow : (R : ℝ) ≤ 2 * x ^ 4
  low : 0 ≤ lower m x
  room : m < n

private noncomputable def span (n : ℕ) (x : ℝ) : ℝ≥0 := (x ^ 4 / (n : ℝ) ^ 2).toNNReal

omit [NeZero n] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma scale_facts {m R : ℕ} {x : ℝ} (S : Scales n m R x) :
    (0 : ℝ) < n ∧ ((n : ℝ) / x) ^ 2 * span n x = x ^ 2 ∧
    0 ≤ bump C n m (n / x) ∧
    x ^ 2 * (bump C n m (n / x) + 4 * Real.exp (-x ^ 2)) ≤ upper x ∧
    lower m x ≤ x ^ 2 * (bump C n m (n / x) - 4 * Real.exp (-x ^ 2)) ∧
    Real.exp (x ^ 2) * Real.exp (-(n / x * (((R : ℝ) - m - 1) / n))) ≤ tiny m x := by
  have hx : 0 < x := zero_lt_one.trans_le S.one
  have hn : (0 : ℝ) < n := by rw [← S.size]; positivity
  have hT : ((span n x : ℝ≥0) : ℝ) = x ^ 4 / (n : ℝ) ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hb := bump_bounds C S.pos S.room (a := n / x) (by positivity)
  have e₁ : (n : ℝ) / x / n = 1 / x := by field_simp
  have e₂ : (n : ℝ) / x * (m / n) = m / x := by field_simp
  have e₃ : x ^ 2 * (1 / x) ^ 2 = 1 := by field_simp
  rw [e₁, e₂] at hb
  have hexp : 0 ≤ 4 * (x ^ 2 * Real.exp (-x ^ 2)) := by positivity
  have hlow : 0 ≤ 1 - m / x := by have := S.low; unfold lower at this; linarith
  refine ⟨hn, by rw [hT]; field_simp, (mul_nonneg hlow (sq_nonneg _)).trans hb.1, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg x)
    rw [← mul_assoc, e₃, one_mul] at this
    unfold upper; linarith
  · have := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg x)
    rw [mul_left_comm, e₃, mul_one] at this
    unfold lower; linarith
  · rw [tiny, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have e₄ : (n : ℝ) / x * (((R : ℝ) - m - 1) / n) = (R - m - 1) / x := by field_simp
    rw [e₄]
    have h₁ : x ^ 3 - (m + 1) ≤ ((R : ℝ) - m - 1) / x := by
      rw [le_div_iff₀ hx]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [S.wide, S.one]
    linarith

omit [NeZero n] in
private lemma count_facts {m R : ℕ} {x : ℝ} (S : Scales n m R x) (h4 : 4 / x ^ 12 ≤ 1) :
    ((Finset.Ico R (n - R)).card : ℝ) / n ≤ 1 ∧
      1 - 4 / x ^ 12 ≤ ((Finset.Ico R (n - R)).card : ℝ) / n ∧ 0 ≤ 1 - 4 / x ^ 12 := by
  have hx : 0 < x := zero_lt_one.trans_le S.one
  have hn : (0 : ℝ) < n := by rw [← S.size]; positivity
  have h₁ : (2 : ℝ) * R / n ≤ 4 / x ^ 12 := by
    rw [← S.size, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * (R : ℝ) * x ^ 12 ≤ 2 * (2 * x ^ 4) * x ^ 12 := by gcongr; exact S.narrow
      _ = 4 * x ^ 16 := by ring
  have h₂ : 2 * R ≤ n := by
    have := (div_le_one hn).mp (h₁.trans h4)
    exact_mod_cast this
  rw [Nat.card_Ico]
  have h₃ : ((n - R - R : ℕ) : ℝ) = n - 2 * R := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  rw [h₃, sub_div, div_self hn.ne']
  exact ⟨by linarith [show (0 : ℝ) ≤ 2 * R / n by positivity], by linarith, by linarith⟩

include hW hc h₀ in
private lemma row_mean {m R : ℕ} {x : ℝ} (S : Scales n m R x) (h4 : 4 / x ^ 12 ≤ 1) :
    lower m x * (1 - 4 / x ^ 12) ≤ ∫ ω, x ^ 2 / n * ∑ i ∈ Finset.Ico R (n - R),
      stat C D.noise (n / x) (span n x) m i ω ∂P := by
  obtain ⟨hn, hT, hB, hu, hl, -⟩ := scale_facts C S
  obtain ⟨-, c₂, c₃⟩ := count_facts S h4
  have hx : 0 < x := zero_lt_one.trans_le S.one
  have hR := S.margin
  have facts (i : ℕ) (hi : i ∈ Finset.Ico R (n - R)) := by
    rw [Finset.mem_Ico] at hi
    exact stat_facts C D hW hc h₀ S.pos (i := i) (by omega) (by omega)
      (a := n / x) (by positivity) (span n x)
  rw [integral_const_mul, integral_finsetSum _ fun i hi => (facts i hi).2.2.1]
  have h₁ : (Finset.Ico R (n - R)).card * (bump C n m (n / x) - 4 * Real.exp (-x ^ 2)) ≤
      ∑ i ∈ Finset.Ico R (n - R), ∫ ω, stat C D.noise (n / x) (span n x) m i ω ∂P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
    have := (facts i hi).2.2.2
    rw [hT] at this
    linarith [(abs_le.mp this).1]
  calc _ ≤ (x ^ 2 * (bump C n m (n / x) - 4 * Real.exp (-x ^ 2))) *
        (((Finset.Ico R (n - R)).card : ℝ) / n) := mul_le_mul hl c₂ c₃ (S.low.trans hl)
    _ = x ^ 2 / n * ((Finset.Ico R (n - R)).card *
        (bump C n m (n / x) - 4 * Real.exp (-x ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

include hW hc h₀ in
private lemma row_spread {m R : ℕ} {x : ℝ} (S : Scales n m R x) (h4 : 4 / x ^ 12 ≤ 1) :
    ∫ ω, (x ^ 2 / n * ∑ i ∈ Finset.Ico R (n - R),
      stat C D.noise (n / x) (span n x) m i ω - 1) ^ 2 ∂P ≤ spread m x := by
  obtain ⟨hn, hT, hB, hu, hl, ht⟩ := scale_facts C S
  have hx : 0 < x := zero_lt_one.trans_le S.one
  have hR := S.margin
  have hmean := row_mean C D hW hc h₀ S h4
  have hsq := sum_sq C D hW hc h₀ S.pos S.margin (a := n / x) (by positivity) (span n x) hB
  rw [hT] at hsq
  have facts (i : ℕ) (hi : i ∈ Finset.Ico R (n - R)) := by
    rw [Finset.mem_Ico] at hi
    exact stat_facts C D hW hc h₀ S.pos (i := i) (by omega) (by omega)
      (a := n / x) (by positivity) (span n x)
  let F ω := ∑ i ∈ Finset.Ico R (n - R), stat C D.noise (n / x) (span n x) m i ω
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun i hi => (facts i hi).2.1
  have hFi : Integrable F P := integrable_finsetSum _ fun i hi => (facts i hi).2.2.1
  have hF₂ : Integrable (fun ω => F ω ^ 2) P := by
    refine Integrable.of_bound (hFm.pow_const 2).aestronglyMeasurable
      (((Finset.Ico R (n - R)).card * 2 : ℝ) ^ 2) (ae_of_all _ fun ω => ?_)
    have h₁ : 0 ≤ F ω := Finset.sum_nonneg fun i hi => ((facts i hi).1 ω).1
    have h₂ : F ω ≤ (Finset.Ico R (n - R)).card * 2 := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i hi => ((facts i hi).1 ω).2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h₁ h₂ 2
  have e : ∫ ω, (x ^ 2 / n * F ω - 1) ^ 2 ∂P =
      (x ^ 2 / n) ^ 2 * ∫ ω, F ω ^ 2 ∂P - 2 * ∫ ω, x ^ 2 / n * F ω ∂P + 1 := by
    have : ∀ ω, (x ^ 2 / n * F ω - 1) ^ 2 =
        (x ^ 2 / n) ^ 2 * F ω ^ 2 - 2 * (x ^ 2 / n * F ω) + 1 := fun ω => by ring
    simp_rw [this]
    have i₁ : Integrable (fun ω => (x ^ 2 / n) ^ 2 * F ω ^ 2) P := hF₂.const_mul _
    have i₂ : Integrable (fun ω => 2 * (x ^ 2 / n * F ω)) P := (hFi.const_mul _).const_mul _
    have i₃ : Integrable (fun ω => (x ^ 2 / n) ^ 2 * F ω ^ 2 - 2 * (x ^ 2 / n * F ω)) P :=
      i₁.sub i₂
    rw [integral_add i₃ (integrable_const _), integral_sub i₁ i₂, integral_const_mul,
      integral_const_mul]
    simp
  change ∫ ω, (x ^ 2 / n * F ω - 1) ^ 2 ∂P ≤ _
  rw [e]
  set B₄ := bump C n m (n / x) + 4 * Real.exp (-x ^ 2)
  set κ := Real.exp (-(n / x * (((R : ℝ) - m - 1) / n)))
  have hB₄ : 0 ≤ B₄ := by positivity
  have hup : 0 ≤ upper x := (mul_nonneg (sq_nonneg x) hB₄).trans hu
  have h₁ : (x ^ 2 / n) ^ 2 * ∫ ω, F ω ^ 2 ∂P ≤
      upper x ^ 2 + 48 * (x ^ 4 * tiny m x) + 8 * upper x / x ^ 8 := by
    calc _ ≤ (x ^ 2 / n) ^ 2 * ((n : ℝ) ^ 2 * (B₄ ^ 2 + 24 * (Real.exp (x ^ 2) * (2 * κ))) +
          n * (2 * R) * (2 * x ^ 2 * B₄)) := by gcongr
      _ = (x ^ 2 * B₄) ^ 2 + 48 * (x ^ 4 * (Real.exp (x ^ 2) * κ)) +
          4 * x ^ 4 * (R / n) * (x ^ 2 * B₄) := by field_simp; ring
      _ ≤ upper x ^ 2 + 48 * (x ^ 4 * tiny m x) + 4 * x ^ 4 * (2 * x ^ 4 / n) * upper x := by
          gcongr; exact S.narrow
      _ = _ := by rw [← S.size]; field_simp; ring
  unfold spread
  change _ ≤ ∫ ω, x ^ 2 / n * F ω ∂P at hmean
  linarith

include hW hc h₀ in
private lemma row_loss {m R : ℕ} {x : ℝ} (S : Scales n m R x) (h4 : 4 / x ^ 12 ≤ 1) :
    ∫ ω, x ^ 2 / n * ∑ i ∈ Finset.Ico R (n - R),
      meet C D.noise (n / x) (span n x) (Fin.ofNat n 0) (Fin.ofNat n (i - 1)) ω ∂P ≤
        loss m x := by
  obtain ⟨hn, hT, hB, hu, hl, ht⟩ := scale_facts C S
  obtain ⟨c₁, -, -⟩ := count_facts S h4
  have hx : 0 < x := zero_lt_one.trans_le S.one
  have hR := S.margin
  have hR' : (m : ℝ) + 1 ≤ R := by exact_mod_cast hR.le
  have ht₀ : 0 < tiny m x := Real.exp_pos _
  set κ := Real.exp (-(n / x * (((R : ℝ) - m - 1) / n)))
  have hκ : κ ≤ tiny m x := le_trans (le_mul_of_one_le_left (Real.exp_pos _).le
    (Real.one_le_exp (sq_nonneg x))) ht
  rw [integral_const_mul, integral_finsetSum _ fun i _ => meet_int C hW hc _ _ _ _]
  have h₁ : ∑ i ∈ Finset.Ico R (n - R), ∫ ω, meet C D.noise (n / x) (span n x)
      (Fin.ofNat n 0) (Fin.ofNat n (i - 1)) ω ∂P ≤
      (Finset.Ico R (n - R)).card * (2 * κ + Real.exp (-x ^ 2)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    have h := meet_mean_one C D hW hc h₀ (a := n / x) (by positivity) (span n x)
      (Fin.ofNat n 0) (Fin.ofNat n (i - 1))
    have l₁ : (Fin.ofNat n (i - 1)).val = i - 1 := Nat.mod_eq_of_lt (by omega)
    have l₂ : (Fin.ofNat n 0).val = 0 := Nat.zero_mod _
    rw [hT, l₁, l₂, Nat.cast_zero, sub_zero] at h
    have g₁ : (R : ℝ) ≤ ((i - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
    have g₂ : ((i - 1 : ℕ) : ℝ) + R ≤ n := by exact_mod_cast (by omega)
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast S.pos
    have hf := ker_far C (a := n / x) (x := ((i - 1 : ℕ) : ℝ) / n)
      (y := ((R : ℝ) - m - 1) / n) (by positivity) (div_nonneg (by linarith) hn.le)
      (div_le_div_of_nonneg_right (by linarith) hn.le) (by
        rw [div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne', one_mul]; linarith)
    linarith
  calc _ ≤ x ^ 2 / n * ((Finset.Ico R (n - R)).card * (2 * κ + Real.exp (-x ^ 2))) := by gcongr
    _ = x ^ 2 * (2 * κ + Real.exp (-x ^ 2)) * ((Finset.Ico R (n - R)).card / n) := by ring
    _ ≤ x ^ 2 * (2 * tiny m x + Real.exp (-x ^ 2)) * 1 := by gcongr
    _ = loss m x := by unfold loss; ring

include hW hc h₀ in
omit [NeZero n] in
/-- A unit gap closes well before time `1 / n`. -/
private lemma row_edge {m R : ℕ} {x : ℝ} (S : Scales n m R x) {u v : Fin n}
    (huv : u.val + 1 = v.val) :
    P.real {ω | flow C D.noise u (1 / (n * x)).toNNReal ω ≠
      flow C D.noise v (1 / (n * x)).toNNReal ω} ≤ 2 / x ^ 7 := by
  have hx : 0 < x := zero_lt_one.trans_le S.one
  have hn : (0 : ℝ) < n := by rw [← S.size]; positivity
  have h := apart_prob C D hW hc h₀ (a := x ^ 9) (by positivity) u v (1 / (n * x)).toNNReal
  have e₁ : (v.val : ℝ) - u.val = 1 := by rw [← huv]; push_cast; ring
  have e₂ : (x ^ 9) ^ 2 * (((1 : ℝ) / (n * x)).toNNReal : ℝ) = x := by
    rw [Real.coe_toNNReal _ (by positivity), ← S.size]; field_simp
  rw [e₁, e₂] at h
  have h₁ := ker_near C (a := x ^ 9) (x := 1 / n) (by positivity) (by positivity)
    ((div_le_one hn).mpr (by exact_mod_cast (show 1 ≤ n by omega)))
  have e₃ : x ^ 9 * (1 / (n : ℝ)) = 1 / x ^ 7 := by rw [← S.size]; field_simp
  rw [e₃] at h₁
  have h₂ : Real.exp (-x) ≤ 1 / 2 := by
    have := Real.add_one_le_exp x
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [S.one])
  have h₃ : (0 : ℝ) ≤ P.real {ω | flow C D.noise u (1 / (n * x)).toNNReal ω ≠
      flow C D.noise v (1 / (n * x)).toNNReal ω} := measureReal_nonneg
  have e₄ : 2 / x ^ 7 = 2 * (1 / x ^ 7) := by ring
  rw [e₄]
  nlinarith

end Rows

section Limits

private lemma upper_lim : Tendsto upper atTop (𝓝 1) := by
  have h₁ : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  have := (((h₁.pow 2).div_const 2).rexp).add (h₂.const_mul 4)
  change Tendsto (fun x : ℝ => Real.exp ((1 / x) ^ 2 / 2) + 4 * (x ^ 2 * Real.exp (-x ^ 2)))
    atTop (𝓝 1)
  simpa [Function.comp_def] using this

private lemma lower_lim (m : ℕ) : Tendsto (lower m) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun x : ℝ => (m : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  have := (h₁.const_sub 1).sub (h₂.const_mul 4)
  change Tendsto (fun x : ℝ => 1 - m / x - 4 * (x ^ 2 * Real.exp (-x ^ 2))) atTop (𝓝 1)
  simpa [Function.comp_def] using this

private lemma tiny_lim (m k : ℕ) : Tendsto (fun x => x ^ k * tiny m x) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (Real.exp (m + 1)))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    unfold tiny; positivity
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hx₀ : 0 ≤ x := by linarith
    have h₁ := mul_nonneg hx₀ (sub_nonneg.mpr hx)
    have h₂ := mul_nonneg hx₀ h₁
    calc x ^ k * tiny m x ≤ x ^ k * Real.exp ((m + 1) + -x) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hx₀ k)
          nlinarith
      _ = _ := by rw [Real.exp_add]; ring

private lemma pow_lim {k : ℕ} (hk : k ≠ 0) (c : ℝ) :
    Tendsto (fun x : ℝ => c / x ^ k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)

private lemma spread_lim (m : ℕ) : Tendsto (spread m) atTop (𝓝 0) := by
  have h₁ := upper_lim
  have h₂ := (lower_lim m).mul ((pow_lim (k := 12) (by norm_num) 4).const_sub 1)
  have h₃ := (h₁.const_mul 8).mul (pow_lim (k := 8) (by norm_num) 1)
  have := ((((h₁.pow 2).add ((tiny_lim m 4).const_mul 48)).add h₃).sub (h₂.const_mul 2)).add_const 1
  convert this using 2
  · unfold spread; ring
  · norm_num

private lemma loss_lim (m : ℕ) : Tendsto (loss m) atTop (𝓝 0) := by
  have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  have := ((tiny_lim m 2).const_mul 2).add h₂
  change Tendsto (fun x : ℝ => 2 * (x ^ 2 * tiny m x) + x ^ 2 * Real.exp (-x ^ 2)) atTop (𝓝 0)
  simpa [Function.comp_def] using this

end Limits

section Assembly

private lemma exists_regular {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Drivers n P) :
    ∃ W : Drivers n P, (∀ i t, Measurable (W.noise i t)) ∧
      (∀ i ω, Continuous fun t => W.noise i t ω) ∧ (∀ i ω, W.noise i 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ g, D.paths g ω = W.paths g ω := by
  have one (i : Fin n) : ∃ V : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (V t)) ∧ (∀ ω, Continuous (V · ω)) ∧
      (∀ ω, V 0 ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t, D.noise i t ω = V t ω := by
    have hD := D.brownian i
    have hm t := hD.aemeasurable t
    obtain ⟨V, hVm, hVc, hV, -⟩ := (hD.toIsPreBrownianReal.congr
      fun t => (hm t).ae_eq_mk).exists_isBrownianReal_modification fun t => (hm t).measurable_mk
    have hall : ∀ᵐ ω ∂P, ∀ q : ℕ, D.noise i (TopologicalSpace.denseSeq ℝ≥0 q) ω =
        V (TopologicalSpace.denseSeq ℝ≥0 q) ω :=
      ae_all_iff.2 fun q => ((hm _).ae_eq_mk).trans (hV _).symm
    refine ⟨fun t ω => V t ω - V 0 ω, fun t => (hVm t).sub (hVm 0),
      fun ω => (hVc ω).sub continuous_const, fun ω => sub_self _, ?_⟩
    filter_upwards [hall, hD.cont, hD.eval_zero_ae_eq_zero] with ω h₁ h₂ h₃ t
    have he : (D.noise i · ω) = (V · ω) :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer h₂ (hVc ω) (funext h₁)
    have h0 : V 0 ω = 0 := (congrFun he 0).symm.trans h₃
    rw [h0, sub_zero]
    exact congrFun he t
  choose V hVm hVc hV0 hV using one
  have hae : ∀ᵐ ω ∂P, ∀ i t, D.noise i t ω = V i t ω := ae_all_iff.2 hV
  refine ⟨⟨V, fun i => ⟨(D.brownian i).toIsPreBrownianReal.congr
    fun t => (hV i).mono fun ω h => h t,
    ae_of_all _ (hVc i)⟩, D.independent.congr fun i => (hV i).mono fun ω h => funext h⟩,
    hVm, hVc, hV0, ?_⟩
  filter_upwards [hae] with ω hω g
  have : (fun i t => D.noise i t ω) = fun i t => V i t ω := funext fun i => funext (hω i)
  exact congrArg (gridPaths g) this

/-- The total length of the runs of `m` labels, in terms of the covering projection. -/
private noncomputable def runs {n : ℕ} {Ω E : Type*} [NormedAddCommGroup E]
    (y : Fin n → ℝ≥0 → Ω → E)
    (g : Geometry) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, occupation (fun j t => y j t ω) (run g n i m)

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (C : Cover E)

/-- One row: outside four small events the scaled total length is within `3 δ` of one. -/
private lemma row_bound {n : ℕ} [NeZero n] {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Drivers n P) (hW : ∀ r t, Measurable (D.noise r t))
    (hc : ∀ r ω, Continuous (D.noise r · ω)) (h₀ : ∀ r ω, D.noise r 0 ω = 0) (g : Geometry)
    {m R : ℕ} {x δ : ℝ} (S : Scales n m R x) (h4 : 4 / x ^ 12 ≤ 1) (hδ : 0 < δ)
    (he : (m + 1) / x ≤ δ) :
    P {ω | 3 * δ ≤ |(n : ℝ) * (runs (flow C D.noise) g m ω).toReal - 1|} ≤
      ENNReal.ofReal ((m + 1) * (2 / x ^ 7)) +
        ENNReal.ofReal (1 + loss m x - lower m x * (1 - 4 / x ^ 12)) / ENNReal.ofReal δ +
        ENNReal.ofReal (loss m x) / ENNReal.ofReal δ +
        ENNReal.ofReal (spread m x) / ENNReal.ofReal (δ ^ 2) := by
  have hx : 0 < x := zero_lt_one.trans_le S.one
  have hn : (0 : ℝ) < n := by rw [← S.size]; positivity
  have hm := S.pos
  have hmn := S.room
  have hR := S.margin
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  let occ (i : ℕ) (ω : Ω) : ℝ≥0∞ := occupation (fun j t => flow C D.noise j t ω) (run g n i m)
  let mid := Finset.Ico R (n - R)
  let inner := Finset.Ico 1 (n - m)
  let ends := insert 0 (Finset.Ico (n - m) n)
  have hmid : mid ⊆ inner := Finset.Ico_subset_Ico (by omega) (by omega)
  have hsplit : Finset.range n = ends ∪ inner := by
    ext i
    simp only [ends, inner, Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hdisj : Disjoint ends inner := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [ends, inner, Finset.mem_insert, Finset.mem_Ico] at hi hi'
    omega
  have hcard : ends.card ≤ m + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Nat.card_Ico]; omega
  let v (i : ℕ) : Fin n := Fin.ofNat n (if i = 0 then m else i)
  let u (i : ℕ) : Fin n := Fin.ofNat n ((if i = 0 then m else i) - 1)
  have huv (i : ℕ) (hi : i < n) : (u i).val + 1 = (v i).val ∧
      (v i).val = if i = 0 then m else i := by
    have h₁ : (if i = 0 then m else i) < n := by split_ifs <;> omega
    have h₂ : 0 < if i = 0 then m else i := by split_ifs <;> omega
    have e₁ : (v i).val = if i = 0 then m else i := Nat.mod_eq_of_lt h₁
    have e₂ : (u i).val = (if i = 0 then m else i) - 1 := Nat.mod_eq_of_lt (by omega)
    exact ⟨by omega, e₁⟩
  have ends_lt (i : ℕ) (hi : i ∈ ends) : i < n := by
    simp only [ends, Finset.mem_insert, Finset.mem_Ico] at hi; omega
  let t₀ := (1 / (n * x)).toNNReal
  let bad₁ : Set Ω := ⋃ i ∈ ends, {ω | flow C D.noise (u i) t₀ ω ≠ flow C D.noise (v i) t₀ ω}
  have p₁ : P bad₁ ≤ ENNReal.ofReal ((m + 1) * (2 / x ^ 7)) := by
    calc P bad₁ ≤ ∑ i ∈ ends, P {ω | flow C D.noise (u i) t₀ ω ≠ flow C D.noise (v i) t₀ ω} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ ends, ENNReal.ofReal (2 / x ^ 7) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal
            (row_edge C D hW hc h₀ S (huv i (ends_lt i hi)).1)
      _ = ENNReal.ofReal (ends.card * (2 / x ^ 7)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          exact_mod_cast hcard
  -- Each inner run lies below a measurable function with the right mean.
  have hinner (i : ℕ) (hi : i ∈ inner) : run g n i m =
      Finset.univ.filter fun j => Fin.ofNat n i ≤ j ∧ j ≤ Fin.ofNat n (i + m - 1) := by
    rw [Finset.mem_Ico] at hi
    obtain ⟨l₁, l₂, l₃, l₄⟩ := labels (n := n) (i := i) hm (by omega) (by omega)
    exact run_interior g l₂ (by omega) (by omega) (by omega)
  have hH (i : ℕ) (hi : i ∈ inner) : ∃ H : Ω → ℝ≥0∞, Measurable H ∧ (∀ ω, occ i ω ≤ H ω) ∧
      ∫⁻ ω, H ω ∂P ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    simp only [occ, hinner i hi]
    rw [Finset.mem_Ico] at hi
    obtain ⟨l₁, l₂, l₃, l₄⟩ := labels (n := n) (i := i) hm (by omega) (by omega)
    exact occupation_mean C D hW hc h₀ hm hmn (p := Fin.ofNat n (i - 1))
      (s := Fin.ofNat n (i + m)) (by omega) (by rw [Fin.le_def]; omega) (by omega) (by omega)
  choose! H hHm hHo hHi using hH
  let Y ω := (n : ℝ≥0∞) * ∑ i ∈ inner, H i ω
  have hYm : Measurable Y := (Finset.measurable_fun_sum _ hHm).const_mul _
  have hY : ∫⁻ ω, Y ω ∂P ≤ 1 := by
    simp only [Y]
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ hHm), lintegral_finsetSum _ hHm]
    calc _ ≤ (n : ℝ≥0∞) * (n * ENNReal.ofReal (1 / (n : ℝ) ^ 2)) := by
          gcongr
          refine (Finset.sum_le_card_nsmul _ _ _ hHi).trans ?_
          rw [nsmul_eq_mul]
          gcongr
          rw [Nat.card_Ico]; omega
      _ = 1 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn.le, ← ENNReal.ofReal_mul hn.le,
            ← ENNReal.ofReal_one]
          congr 1; field_simp
  let Z ω := x ^ 2 / n * ∑ i ∈ mid, stat C D.noise (n / x) (span n x) m i ω
  let M ω := x ^ 2 / n * ∑ i ∈ mid,
    meet C D.noise (n / x) (span n x) (Fin.ofNat n 0) (Fin.ofNat n (i - 1)) ω
  have facts (i : ℕ) (hi : i ∈ mid) := by
    rw [Finset.mem_Ico] at hi
    exact stat_facts C D hW hc h₀ hm (i := i) (by omega) (by omega)
      (a := n / x) (by positivity) (span n x)
  have hZ₀ ω : 0 ≤ Z ω :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi => ((facts i hi).1 ω).1)
  have hM₀ ω : 0 ≤ M ω := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    (meet_bounds C hc _ _ _ _ ω).1)
  have hZm : Measurable Z := (Finset.measurable_fun_sum _ fun i hi => (facts i hi).2.1).const_mul _
  have hZi : Integrable Z P :=
    (integrable_finsetSum _ fun i hi => (facts i hi).2.2.1).const_mul _
  have hMm : Measurable M :=
    (Finset.measurable_fun_sum _ fun i _ => meet_meas C hW hc _ _ _ _).const_mul _
  have hMi : Integrable M P :=
    (integrable_finsetSum _ fun i _ => meet_int C hW hc _ _ _ _).const_mul _
  have key ω : ENNReal.ofReal (Z ω) ≤ n * ∑ i ∈ mid, occ i ω + ENNReal.ofReal (M ω) := by
    have hscale (f : ℕ → ℝ) (hf : ∀ i ∈ mid, 0 ≤ f i) :
        ENNReal.ofReal (x ^ 2 / n * ∑ i ∈ mid, f i) =
          n * ∑ i ∈ mid, ENNReal.ofReal (f i / (n / x) ^ 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => div_nonneg (hf i hi) (sq_nonneg _),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn.le, ← Finset.sum_div]
      congr 1; field_simp
    simp only [Z, M]
    rw [hscale _ fun i hi => ((facts i hi).1 ω).1,
      hscale _ fun i _ => (meet_bounds C hc _ _ _ _ ω).1, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_right (Finset.sum_le_sum fun i hi => ?_) _
    simp only [occ, hinner i (hmid hi)]
    rw [Finset.mem_Ico] at hi
    obtain ⟨l₁, l₂, l₃, l₄⟩ := labels (n := n) (i := i) hm (by omega) (by omega)
    exact cross_le_occupation C hc h₀ (by omega) (by rw [Fin.le_def]; omega) (by omega)
      (by positivity) (span n x) (Nat.zero_mod _) ω
  have occ_le ω : (n : ℝ≥0∞) * ∑ i ∈ mid, occ i ω ≤ Y ω := by
    simp only [Y]
    gcongr
    exact (Finset.sum_le_sum_of_subset hmid).trans (Finset.sum_le_sum fun i hi => hHo i hi ω)
  let F ω := (Y ω + ENNReal.ofReal (M ω)) - ENNReal.ofReal (Z ω)
  have hFm : Measurable F := (hYm.add hMm.ennreal_ofReal).sub hZm.ennreal_ofReal
  have hloss : ∫⁻ ω, ENNReal.ofReal (M ω) ∂P ≤ ENNReal.ofReal (loss m x) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hMi (ae_of_all _ hM₀)]
    exact ENNReal.ofReal_le_ofReal (row_loss C D hW hc h₀ S h4)
  have hloss₀ : 0 ≤ loss m x := by unfold loss tiny; positivity
  have hlow₀ : 0 ≤ lower m x * (1 - 4 / x ^ 12) := mul_nonneg S.low (count_facts S h4).2.2
  have hF : ∫⁻ ω, F ω ∂P ≤
      ENNReal.ofReal (1 + loss m x - lower m x * (1 - 4 / x ^ 12)) := by
    have hZl : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P = ENNReal.ofReal (∫ ω, Z ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hZi (ae_of_all _ hZ₀)).symm
    simp only [F]
    rw [lintegral_sub hZm.ennreal_ofReal (by rw [hZl]; exact ENNReal.ofReal_ne_top)
      (ae_of_all _ fun ω => (key ω).trans (add_le_add_left (occ_le ω) _)),
      lintegral_add_left hYm, hZl, ENNReal.ofReal_sub _ hlow₀,
      ENNReal.ofReal_add zero_le_one hloss₀, ENNReal.ofReal_one]
    exact tsub_le_tsub (add_le_add hY hloss)
      (ENNReal.ofReal_le_ofReal (row_mean C D hW hc h₀ S h4))
  have p₂ : P {ω | ENNReal.ofReal δ ≤ F ω} ≤
      ENNReal.ofReal (1 + loss m x - lower m x * (1 - 4 / x ^ 12)) / ENNReal.ofReal δ :=
    (meas_ge_le_lintegral_div hFm.aemeasurable hδ' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right hF _)
  have p₃ : P {ω | ENNReal.ofReal δ ≤ ENNReal.ofReal (M ω)} ≤
      ENNReal.ofReal (loss m x) / ENNReal.ofReal δ :=
    (meas_ge_le_lintegral_div hMm.ennreal_ofReal.aemeasurable hδ' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right hloss _)
  have p₄ : P {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((Z ω - 1) ^ 2)} ≤
      ENNReal.ofReal (spread m x) / ENNReal.ofReal (δ ^ 2) := by
    refine (meas_ge_le_lintegral_div ((hZm.sub_const 1).pow_const 2).ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right ?_ _)
    have hZ₂ : Integrable (fun ω => (Z ω - 1) ^ 2) P := by
      let b : ℝ := x ^ 2 / n * (mid.card * 2)
      refine Integrable.of_bound ((hZm.sub_const 1).pow_const 2).aestronglyMeasurable
        ((b + 1) ^ 2) (ae_of_all _ fun ω => ?_)
      have h₂ : Z ω ≤ b := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun i hi => ((facts i hi).1 ω).2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [hZ₀ ω]) (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hZ₂ (ae_of_all _ fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (row_spread C D hW hc h₀ S h4)
  refine (measure_mono (t := bad₁ ∪ {ω | ENNReal.ofReal δ ≤ F ω} ∪
    {ω | ENNReal.ofReal δ ≤ ENNReal.ofReal (M ω)} ∪
    {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((Z ω - 1) ^ 2)}) ?_).trans
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add p₁ p₂)) p₃)) p₄))
  intro ω hω
  by_contra hgood
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hgood
  obtain ⟨⟨⟨g₁, g₂⟩, g₃⟩, g₄⟩ := hgood
  have hends : (n : ℝ≥0∞) * ∑ i ∈ ends, occ i ω ≤ ENNReal.ofReal δ := by
    have h (i : ℕ) (hi : i ∈ ends) : occ i ω ≤ t₀ := by
      have hi' := ends_lt i hi
      refine edge_length C hc (fun c hb => run_edge g hm hmn (huv i hi').1 (huv i hi').2 hb) ?_
      by_contra hne
      exact g₁ (Set.mem_biUnion (by exact hi) hne)
    calc _ ≤ (n : ℝ≥0∞) * ((m + 1 : ℕ) * (t₀ : ℝ≥0∞)) := by
          gcongr
          refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
          rw [nsmul_eq_mul]
          gcongr
      _ = ENNReal.ofReal ((m + 1) / x) := by
          change (n : ℝ≥0∞) * ((m + 1 : ℕ) * ENNReal.ofReal (1 / (n * x))) = _
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (m + 1),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hn.le]
          congr 1; push_cast; field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal he
  have hL : runs (flow C D.noise) g m ω = ∑ i ∈ ends, occ i ω + ∑ i ∈ inner, occ i ω := by
    rw [runs, hsplit, Finset.sum_union hdisj]
  have hZδ : |Z ω - 1| < δ := abs_lt_of_sq_lt_sq
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp g₄) hδ.le
  have hup : (n : ℝ≥0∞) * runs (flow C D.noise) g m ω ≤ ENNReal.ofReal (δ + (δ + Z ω)) := by
    rw [hL, mul_add, ENNReal.ofReal_add hδ.le (by linarith [hZ₀ ω]),
      ENNReal.ofReal_add hδ.le (hZ₀ ω)]
    refine add_le_add hends ?_
    have h₁ : (n : ℝ≥0∞) * ∑ i ∈ inner, occ i ω ≤ Y ω := by
      simp only [Y]
      gcongr with i hi
      exact hHo i hi ω
    exact h₁.trans (le_self_add.trans (tsub_le_iff_right.mp g₂.le))
  have hfin : (n : ℝ≥0∞) * runs (flow C D.noise) g m ω ≠ ⊤ :=
    (hup.trans_lt ENNReal.ofReal_lt_top).ne
  have hr : (n : ℝ) * (runs (flow C D.noise) g m ω).toReal =
      ((n : ℝ≥0∞) * runs (flow C D.noise) g m ω).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h₁ : (n : ℝ) * (runs (flow C D.noise) g m ω).toReal ≤ δ + (δ + Z ω) := by
    rw [hr]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith [hZ₀ ω]) hup
  have h₂ : Z ω ≤ (n : ℝ) * (runs (flow C D.noise) g m ω).toReal + δ := by
    rw [hr, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hδ.le),
      ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal hfin]
    refine (key ω).trans (add_le_add ?_ g₃.le)
    gcongr
    rw [runs, hsplit]
    exact Finset.sum_le_sum_of_subset (hmid.trans Finset.subset_union_right)
  rw [abs_lt] at hZδ
  have : |(n : ℝ) * (runs (flow C D.noise) g m ω).toReal - 1| < 3 * δ := by
    rw [abs_lt]; constructor <;> linarith [hZδ.1, hZδ.2]
  exact (this.trans_le hω).false

/-- The size `n ^ (1 / 16)`, from which the scales of row `n` are built. -/
private noncomputable def root (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 16 : ℝ)

private lemma root_lim : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma scales_eventually {m : ℕ} (hm : 0 < m) :
    ∀ᶠ n in atTop, Scales n m ⌈root n ^ 4⌉₊ (root n) := by
  filter_upwards [root_lim.eventually_ge_atTop ((m : ℝ) + 2), eventually_gt_atTop m,
    root_lim.eventually ((lower_lim m).eventually_const_le zero_lt_one)] with n h₁ h₂ h₃
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : 1 ≤ root n := by linarith
  have h4 : root n ≤ root n ^ 4 := le_self_pow₀ h1 (by norm_num)
  refine ⟨hm, h1, ?_, ?_, Nat.le_ceil _, ?_, h₃, h₂⟩
  · rw [root, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  · rw [Nat.lt_ceil]; push_cast; linarith
  · have := Nat.ceil_lt_add_one (show 0 ≤ root n ^ 4 by positivity)
    linarith

private lemma runs_weakLaw {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (D : ∀ n, Drivers n (P n)) (hW : ∀ n r t, Measurable ((D n).noise r t))
    (hc : ∀ n r ω, Continuous ((D n).noise r · ω)) (h₀ : ∀ n r ω, (D n).noise r 0 ω = 0)
    (g : Geometry) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n =>
      P n {ω | ε ≤ |(n : ℝ) * (runs (flow C (D n).noise) g m ω).toReal - 1|}) atTop (𝓝 0) := by
  have hδ : 0 < ε / 3 := by positivity
  have zero {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n => ENNReal.ofReal (f (root n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hf.comp root_lim)
  have hdiv {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
      Tendsto (fun n => ENNReal.ofReal (f (root n)) / ENNReal.ofReal c) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const (zero hf) (.inr (ENNReal.ofReal_pos.mpr hc).ne')
  have l₁ : Tendsto (fun x : ℝ => ((m : ℝ) + 1) * (2 / x ^ 7)) atTop (𝓝 0) := by
    simpa using (pow_lim (k := 7) (by norm_num) 2).const_mul ((m : ℝ) + 1)
  have l₂ : Tendsto (fun x => 1 + loss m x - lower m x * (1 - 4 / x ^ 12)) atTop (𝓝 0) := by
    have := ((loss_lim m).const_add 1).sub
      ((lower_lim m).mul ((pow_lim (k := 12) (by norm_num) 4).const_sub 1))
    simpa using this
  have hsum := (((zero l₁).add (hdiv l₂ hδ)).add (hdiv (loss_lim m) hδ)).add
    (hdiv (spread_lim m) (pow_pos hδ 2))
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  have e₁ : ∀ᶠ n in atTop, 4 / root n ^ 12 ≤ 1 :=
    root_lim.eventually ((pow_lim (k := 12) (by norm_num) 4).eventually_le_const zero_lt_one)
  have e₂ : ∀ᶠ n in atTop, ((m : ℝ) + 1) / root n ≤ ε / 3 := root_lim.eventually
    ((by simpa using pow_lim (k := 1) one_ne_zero ((m : ℝ) + 1) :
      Tendsto (fun x : ℝ => ((m : ℝ) + 1) / x) atTop (𝓝 0)).eventually_le_const hδ)
  filter_upwards [scales_eventually hm, e₁, e₂] with n S h4 he
  have : NeZero n := ⟨(hm.trans S.room).ne'⟩
  have := row_bound C (D n) (hW n) (hc n) (h₀ n) g S h4 hδ he
  rwa [show 3 * (ε / 3) = ε by ring] at this

private lemma line_eq {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Drivers n P) (hm : 0 < m) (hmn : m < n) (ω : Ω) :
    W.totalLength .line m ω = runs (flow lineCover W.noise) .line m ω := by
  simp only [Drivers.totalLength, Drivers.branchLength, hm, hmn, and_self, ite_true]
  rfl

private lemma circle_eq {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Drivers n P) (hm : 0 < m) (hmn : m < n) (ω : Ω) :
    W.totalLength .circle m ω = runs (flow circleCover W.noise) .circle m ω := by
  simp only [Drivers.totalLength, Drivers.branchLength, hm, hmn, and_self, ite_true]
  rfl

end Assembly

/-- **Weak law for the site frequency spectrum of coalescing Brownian motion.** Start `n` coalescing
Brownian particles from the ordered grid on the line or on the circle (`Drivers n`), and let `Lₙ,ₘ`
(`totalLength g m`) be the total length of the branches of their genealogy that support exactly `m`
particles. On the line and on the circle, for each fixed `m ≥ 1`, `n Lₙ,ₘ` converges to one in
probability. Only each row's law enters this formulation; no coupling between different sample sizes
is assumed. The real deviation uses `Lₙ,ₘ.toReal`; zero is assigned to the finitely many rows
`n ≤ m`. Almost-sure finiteness in each proper row is the separate assertion `properLength_regular`,
not a conclusion of this limit.

Source: Y. Shuai, “The site frequency spectrum for coalescing Brownian motion”, *Stochastic
Processes and their Applications* 180 (2025), 104521, Theorem 1.1 (numbering of
arXiv:2308.07533v1). -/
public theorem totalLength_weakLaw {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (D : ∀ n, Drivers n (P n)) (g : Geometry) {m : ℕ} (hm : 0 < m) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      P n {ω | ε ≤ |(n : ℝ) * ((D n).totalLength g m ω).toReal - 1|}) atTop (𝓝 0) := by
  intro ε hε
  choose W hW hc h₀ hae using fun n => exists_regular (D n)
  have h : Tendsto (fun n =>
      P n {ω | ε ≤ |(n : ℝ) * ((W n).totalLength g m ω).toReal - 1|}) atTop (𝓝 0) := by
    cases g
    · refine (runs_weakLaw lineCover P W hW hc h₀ .line hm hε).congr' ?_
      filter_upwards [eventually_gt_atTop m] with n hn
      simp only [line_eq (W n) hm hn]
    · refine (runs_weakLaw circleCover P W hW hc h₀ .circle hm hε).congr' ?_
      filter_upwards [eventually_gt_atTop m] with n hn
      simp only [circle_eq (W n) hm hn]
  refine h.congr fun n => measure_congr ?_
  filter_upwards [hae n] with ω hω
  have : (D n).totalLength g m ω = (W n).totalLength g m ω := by
    simp only [Drivers.totalLength, Drivers.branchLength, hω g]
  exact iff_of_eq (by rw [this])

end ProbabilityTheory.CoalescingBrownian
