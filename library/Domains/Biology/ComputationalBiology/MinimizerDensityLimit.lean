/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RandomMinimizerDensity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimizers at fixed word length and growing window width

A charged context has its leftmost minimum at one of the two endpoints. Restricting to a
prefix or suffix bounds the two endpoint probabilities separately. Once the globally least
word occurs before the last start, charging is equivalent to that word occurring at zero.
Testing disjoint blocks bounds the remaining probability without assuming independence of
overlapping words.
-/

namespace Domains.Biology.ComputationalBiology.MinimizerDensityLimit

open Finset Filter Topology Asymptotics
open scoped BigOperators
open Domains.Biology.ComputationalBiology.ModMinimizer
open Domains.Biology.ComputationalBiology.ForwardSchemeDensity
open Domains.Biology.ComputationalBiology.RandomMinimizerDensity

variable {α : Type*} {k v w : ℕ} (ord : (Fin k → α) → ℝ)

private theorem restrict_min {a b : ℕ} (c : Fin (w + k) → α)
    (e : Fin (v + k) ↪ Fin (w + k)) (he : ∀ i, (e i).val = a + i.val)
    (ha : a + v ≤ w) (hb : b ≤ v) (hp : minimizerPos ord c = a + b) :
    minimizerPos ord (c ∘ e) = b := by
  have spec := minimizerPos_spec ord c (by omega)
  rw [hp] at spec
  obtain ⟨h, hle, hlt⟩ := spec
  have sub (i : ℕ) (hi : i + k ≤ v + k) :
      tmer (c ∘ e) k i hi = tmer c k (a + i) (by omega) := by
    funext j
    apply congrArg c
    exact Fin.ext (by rw [he]; simp [Nat.add_assoc])
  apply minimizerPos_eq _ _ _ (by omega)
  · intro i hi
    rw [sub, sub]
    exact hle _ _
  · intro i hi hib
    rw [sub, sub]
    exact hlt _ _ (by omega)

variable [Fintype α] [Nonempty α]

private theorem density_antitone (hv : 0 < v) (hw : 0 < w) (hvw : v ≤ w) :
    uniformProb (w + k) (Charged (minimizerScheme hw ord)) ≤
      uniformProb (v + k) (Charged (minimizerScheme hv ord)) := by
  classical
  let L := Fin.castLEEmb (show v + k ≤ w + k by omega)
  let R : Fin (v + k) ↪ Fin (w + k) :=
    ⟨fun i => ⟨w - v + i.val, by have := i.isLt; omega⟩,
      fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let X (p : ℕ) (c : Fin (v + k) → α) : ℝ := if minimizerPos ord c = p then 1 else 0
  rw [uniformProb_eq_expect, uniformProb_eq_expect]
  calc
    _ ≤ 𝔼 c : Fin (w + k) → α, (X 0 (c ∘ L) + X v (c ∘ R)) := by
      refine expect_le_expect fun c _ => ?_
      rw [charged_minimizerScheme_iff_minimizerPos]
      by_cases h : minimizerPos ord c = 0
      · have hl := restrict_min ord c L (a := 0) (fun i => (Nat.zero_add i.val).symm)
          (by omega) (Nat.zero_le v) h
        simp only [X, h, hl, true_or, ↓reduceIte]
        split <;> norm_num
      by_cases h' : minimizerPos ord c = w
      · have hr := restrict_min ord c R (a := w - v) (fun _ => rfl) (by omega) le_rfl
          (by omega)
        simp only [X, h', hr, or_true, ↓reduceIte]
        split <;> norm_num
      simp only [X, h, h', or_self, ↓reduceIte]
      split_ifs <;> norm_num
    _ = _ := by
      rw [expect_add_distrib, expect_comp_embedding L (X 0), expect_comp_embedding R (X v),
        ← expect_add_distrib]
      refine expect_congr rfl fun c _ => ?_
      rw [charged_minimizerScheme_iff_minimizerPos]
      dsimp only [X]
      split_ifs <;> first | norm_num; done | omega

private theorem miss_blocks (μ : Fin k → α) [DecidableEq α] (m : ℕ) :
    (𝔼 s : Fin m × Fin k → α, if ∀ i, (fun j => s (i, j)) ≠ μ then (1 : ℝ) else 0) ≤
      ((Fintype.card {x : Fin k → α // x ≠ μ} : ℝ) / Fintype.card (Fin k → α)) ^ m := by
  let A := {s : Fin m × Fin k → α // ∀ i, (fun j => s (i, j)) ≠ μ}
  let f (s : A) (i : Fin m) : {x : Fin k → α // x ≠ μ} := ⟨_, s.property i⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext ⟨i, j⟩
    exact congrFun (congrArg Subtype.val (congrFun h i)) j
  have hcard := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_fun, Fintype.card_fin] at hcard
  rw [expect_eq_sum_div_card, sum_boole, card_univ, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.curry (Fin m) (Fin k) α), Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem density_bounds [DecidableEq α] (hinj : Function.Injective ord)
    (μ : Fin k → α) (hμ : ∀ x, ord μ ≤ ord x) (hw : 0 < w) (m : ℕ) (hm : m * k < w) :
    let d := uniformProb (w + k) (Charged (minimizerScheme hw ord))
    let p := 1 / (Fintype.card α : ℝ) ^ k
    p ≤ d ∧ d ≤ p + ((Fintype.card {x : Fin k → α // x ≠ μ} : ℝ) /
      Fintype.card (Fin k → α)) ^ m := by
  classical
  let e := Fin.castLEEmb (show k ≤ w + k by omega)
  let B : Fin m × Fin k ↪ Fin (w + k) :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))
  let X (x : Fin k → α) : ℝ := if x = μ then 1 else 0
  let Y (s : Fin m × Fin k → α) : ℝ := if ∀ i, (fun j => s (i, j)) ≠ μ then 1 else 0
  have hX : (𝔼 c : Fin (w + k) → α, X (c ∘ e)) = 1 / (Fintype.card α : ℝ) ^ k := by
    rw [expect_comp_embedding e X, expect_eq_sum_div_card]
    simp [X]
  have first (c : Fin (w + k) → α) : tmer c k 0 (by omega) = c ∘ e := by
    funext j
    apply congrArg c
    exact Fin.ext (Nat.zero_add _)
  dsimp only
  rw [uniformProb_eq_expect, ← hX]
  constructor
  · refine expect_le_expect fun c _ => ?_
    rw [charged_minimizerScheme_iff_minimizerPos]
    by_cases hc : c ∘ e = μ
    · have h0 : minimizerPos ord c = 0 := by
        apply minimizerPos_eq _ _ _ (by omega) _ (by intros; omega)
        intro z hz
        rw [first, hc]
        exact hμ _
      simp [X, hc, h0]
    · simp only [X, hc, ↓reduceIte]
      split <;> norm_num
  calc
    _ ≤ 𝔼 c : Fin (w + k) → α, (X (c ∘ e) + Y (c ∘ B)) := by
      refine expect_le_expect fun c _ => ?_
      have hit (hc : Charged (minimizerScheme hw ord) c) (i : Fin m)
          (hi : (fun j => (c ∘ B) (i, j)) = μ) : c ∘ e = μ := by
        have hz : k * i.val + k ≤ m * k := by
          simpa [Nat.succ_mul, Nat.mul_comm k] using Nat.mul_le_mul_right k i.isLt
        have eq : tmer c k (k * i.val) (by omega) = μ := by
          rw [← hi]
          funext j
          apply congrArg c
          exact Fin.ext (Nat.add_comm _ _)
        have spec := minimizerPos_spec ord c (by omega)
        rcases (charged_minimizerScheme_iff_minimizerPos hw ord c).mp hc with h | h
        · rw [h] at spec
          obtain ⟨_, hle, _⟩ := spec
          have h' := hle (k * i.val) (by omega)
          rw [eq, first] at h'
          exact hinj (le_antisymm h' (hμ _))
        · rw [h] at spec
          obtain ⟨_, _, hlt⟩ := spec
          have h' := hlt (k * i.val) (by omega) (by omega)
          rw [eq] at h'
          exact (not_lt_of_ge (hμ _) h').elim
      dsimp only [X, Y]
      by_cases hc : Charged (minimizerScheme hw ord) c
      · by_cases hx : c ∘ e = μ
        · simp only [hc, hx, ↓reduceIte]
          split <;> norm_num
        have hy : ∀ i, (fun j => (c ∘ B) (i, j)) ≠ μ := fun i hi => hx (hit hc i hi)
        rw [ite_eq_left hc, ite_eq_right hx, ite_eq_left hy, zero_add]
      · simp only [hc, ↓reduceIte]
        split_ifs <;> norm_num
    _ ≤ _ := by
      rw [expect_add_distrib, expect_comp_embedding B Y]
      exact add_le_add le_rfl (miss_blocks μ m)

/-- For fixed `k` (including zero) over a finite nonempty alphabet, an injective real ranking
of the `k`-mers gives a total order. The densities of its leftmost minimizers are non-increasing
on positive widths, are bounded below by `1 / σ^k`, and converge to that floor, where `σ` is
the alphabet size. The density factor is at least `(w + 1) / σ^k` at each positive width `w`.
The case `σ = 1` is included here in addition to the article's `σ ≥ 2`.

Source: ATLAS article `af_1def90ada61a5c336f9eb0d7`, citing [G. Marçais, D. DeBlasio and
C. Kingsford, *Asymptotically optimal minimizers schemes* (Propositions 5–7 and
Theorem 2)][marcais2018asymptotically] (not read; unverified). -/
public theorem minimizer_density_large_windows (hinj : Function.Injective ord) :
    ∃ d : ℕ → ℝ, (∀ w (hw : 0 < w), HasDensity (minimizerScheme hw ord) (d w)) ∧
      AntitoneOn d (Set.Ici 1) ∧
      (∀ w : ℕ, 0 < w → 1 / (Fintype.card α : ℝ) ^ k ≤ d w ∧
        ((w : ℝ) + 1) / (Fintype.card α : ℝ) ^ k ≤ d w * (w + 1)) ∧
      Tendsto d atTop (𝓝 (1 / (Fintype.card α : ℝ) ^ k)) := by
  classical
  obtain ⟨μ, _, hmin⟩ := univ.exists_min_image ord univ_nonempty
  have hμ := fun x => hmin x (mem_univ _)
  let d (w : ℕ) := if hw : 0 < w then uniformProb (w + k) (Charged (minimizerScheme hw ord))
    else 0
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [show d w = _ from dite_eq_left hw]
    exact (isForward_minimizerScheme hw ord).hasDensity
  · intro v hv w hw hvw
    change 1 ≤ v at hv
    change 1 ≤ w at hw
    simpa only [d, dite_eq_left (show 0 < v from hv), dite_eq_left (show 0 < w from hw)] using
      density_antitone ord hv hw hvw
  · intro w hw
    have h := (density_bounds ord hinj μ hμ hw 0 (by simpa)).1
    simp only [d, dite_eq_left hw]
    refine ⟨h, ?_⟩
    convert mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (w : ℝ) + 1) using 1
    ring
  · let q := (Fintype.card {x : Fin k → α // x ≠ μ} : ℝ) / Fintype.card (Fin k → α)
    have hq : q < 1 := by
      apply (div_lt_one (by positivity : (0 : ℝ) < Fintype.card (Fin k → α))).mpr
      exact_mod_cast Fintype.card_subtype_lt (p := fun x => x ≠ μ) (x := μ) (by simp)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [q]; positivity) hq
    obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    refine ⟨m * k + 1, fun w hw => ?_⟩
    have hw' : 0 < w := by omega
    obtain ⟨hlo, hhi⟩ := density_bounds ord hinj μ hμ hw' m hw
    rw [Real.dist_eq, show d w = _ from dite_eq_left hw', abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hhi) hm

-- The same character window can be viewed as more starts of shorter words. Keep the selected
-- start: forwardness and charging depend only on its numerical value.
private theorem widen {t : ℕ} (hvw : v ≤ w) (h : v + t = w + k)
    (f : (Fin (v + t - 1) → α) → Fin v) (hf : IsForward f) :
    ∃ g : (Fin (w + k - 1) → α) → Fin w, IsForward g ∧
      HasDensity g (uniformProb (v + t) (Charged f)) := by
  classical
  let g (s : Fin (w + k - 1) → α) := Fin.castLE hvw (f (s ∘ Fin.cast (congrArg (· - 1) h)))
  have hg : IsForward (k := k) g := fun c => hf (c ∘ Fin.cast h)
  refine ⟨g, hg, ?_⟩
  have he : uniformProb (w + k) (Charged g) = uniformProb (v + t) (Charged f) := by
    rw [uniformProb_eq_expect, uniformProb_eq_expect]
    refine Fintype.expect_equiv (Equiv.arrowCongr (finCongr h.symm) (Equiv.refl α)) _ _ ?_
    intro c
    exact if_congr Iff.rfl rfl rfl
  rw [← he]
  exact hg.hasDensity

omit [Nonempty α]

private theorem small_factor (hσ : 2 ≤ Fintype.card α) (k : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∃ d : ℝ, (∃ f : (Fin (w + k - 1) → α) → Fin w,
      IsForward f ∧ HasDensity f d) ∧ 0 ≤ d ∧ d * (w + 1) ≤ 9 := by
  classical
  have hσ' : (1 : ℝ) < Fintype.card α := by exact_mod_cast hσ
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 3 hσ').eventually (ge_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop (2 * N + 3)] with w hw
  let v := (w - 1) / 2
  let t := w + k - v
  have hv : 0 < v := by dsimp [v]; omega
  have hvt : v + 1 ≤ t := by dsimp [t, v]; omega
  have he : v + t = w + k := by dsimp [t, v]; omega
  have hvw : v ≤ w := by dsimp [v]; omega
  have hwv : (w : ℝ) + 1 ≤ 3 * ((v : ℝ) + 1) := by
    exact_mod_cast (show w + 1 ≤ 3 * (v + 1) by dsimp [v]; omega)
  -- Average over orders on the longer words. The repeated-word term costs at most 1/(v+1).
  have hrep := uniformProb_hasRepeatedTmer_le (α := α) (v + t) t
  rw [show v + t + 1 - t = v + 1 by omega, Nat.cast_add, Nat.cast_one] at hrep
  have hpow : ((v : ℝ) + 1) ^ 3 ≤ (Fintype.card α : ℝ) ^ t := by
    have h := hN (v + 1) (by dsimp [v]; omega)
    simp only [Nat.cast_add, Nat.cast_one] at h
    exact ((div_le_one (by positivity)).mp h).trans (pow_le_pow_right₀ hσ'.le hvt)
  obtain ⟨π, _, hπ⟩ := exists_le_of_expect_le univ_nonempty
    (expect_uniformProb_charged_bounds (α := α) (k := t) hv).2
  let d := uniformProb (v + t) (Charged (minimizerScheme hv (randomOrder π)))
  have hd : 0 ≤ d := by unfold d uniformProb; positivity
  refine ⟨d, widen hvw he _ (isForward_minimizerScheme hv (randomOrder π)), hd, ?_⟩
  have hb : d ≤ 3 / ((v : ℝ) + 1) := by
    calc
      d ≤ _ := hπ
      _ ≤ ((v : ℝ) + 1) ^ 2 / ((v : ℝ) + 1) ^ 3 + 2 / ((v : ℝ) + 1) := by
        exact add_le_add (hrep.trans (by gcongr)) le_rfl
      _ = _ := by field_simp; ring
  calc
    _ ≤ 3 / ((v : ℝ) + 1) * (3 * ((v : ℝ) + 1)) := by gcongr
    _ = 9 := by field_simp; ring

/-- For a fixed word length `k` over a finite alphabet of size at least two, there are forward
local schemes at every positive width `w` whose density factors are `O(√w)`. We use fewer
starts of longer words in the same window and choose a deterministic order by averaging.

Source: ATLAS article `af_1def90ada61a5c336f9eb0d7`, citing [G. Marçais, D. DeBlasio and
C. Kingsford, *Asymptotically optimal minimizers schemes* (Propositions 5–7 and
Theorem 2)][marcais2018asymptotically] (not read; unverified). -/
public theorem exists_forward_densityFactor_isBigO_sqrt (hσ : 2 ≤ Fintype.card α) (k : ℕ) :
    ∃ d : ℕ → ℝ, (∀ w : ℕ, 0 < w → ∃ f : (Fin (w + k - 1) → α) → Fin w,
      IsForward f ∧ HasDensity f (d w)) ∧
      (fun w : ℕ => d w * (w + 1)) =O[atTop] (fun w : ℕ => Real.sqrt w) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (small_factor hσ k)
  have hall (w : ℕ) : ∃ d : ℝ, (0 < w → ∃ f : (Fin (w + k - 1) → α) → Fin w,
      IsForward f ∧ HasDensity f d) ∧ (N ≤ w → 0 ≤ d ∧ d * (w + 1) ≤ 9) := by
    by_cases h : N ≤ w
    · obtain ⟨d, hf, hd⟩ := hN w h
      exact ⟨d, fun _ => hf, fun _ => hd⟩
    by_cases hw : 0 < w
    · have hf := isForward_minimizerScheme hw (fun _ : Fin k → α => 0)
      exact ⟨_, fun _ => ⟨_, hf, hf.hasDensity⟩, fun h' => (h h').elim⟩
    exact ⟨0, fun h' => (hw h').elim, fun h' => (h h').elim⟩
  choose d hd using hall
  refine ⟨d, fun w => (hd w).1, isBigO_iff.mpr ⟨9, ?_⟩⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with w hw hw'
  obtain ⟨h0, hb⟩ := (hd w).2 hw
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ d w * (w + 1)),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hw1 : 1 ≤ Real.sqrt w := Real.one_le_sqrt.mpr (by exact_mod_cast hw')
  exact hb.trans (le_mul_of_one_le_right (by norm_num) hw1)

end Domains.Biology.ComputationalBiology.MinimizerDensityLimit
