/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Flatness from a nontrivial relative commutant

AimPL, Set theory and C* algebras, Problem 1.4: is a nonprincipal ultrafilter `U` on `ℕ` with
`B(H)' ∩ B(H)^U ≠ ℂ I` flat? The list adds that the reverse implication is true
(Farah-Phillips-Steprāns). `nontrivialRelativeCommutantFlat_holds` proves the implication, which is
one direction of Theorem 25 of E. Chetcuti and B. Zamora-Aviles, *On the commutant of B(H) in its
ultrapower*, Israel J. Math. 255 (2023), no. 1, 423-451, arXiv:2108.02168.

Source: AimPL: Set theory and C* algebras, Section 1 (Ultrapowers), Problem 1.4,
http://aimpl.org/settheorycstar/1/. UnsolvedMath record UM-20001461
(`AIM-FUNCTIONAL_ANALYSIS-0020`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`H = ℓ²(ℕ)`, a separable infinite-dimensional Hilbert space. The norm ultrapower `B(H)^U` is the
algebra of bounded sequences of operators modulo those with `‖xₙ‖ → 0` along `U`, and `B(H)` sits in
it as the constant sequences. A class `[xₙ]` lies in the relative commutant `B(H)' ∩ B(H)^U` exactly
when `‖xₙ a - a xₙ‖ → 0` along `U` for every operator `a`, and it equals `c · 1` exactly when
`‖xₙ - c · 1‖ → 0` along `U`; the hypothesis is stated through representatives in this way.
Nonprincipal means `U ≤ cofinite`. Flatness is the list's definition (`hₙ` nonincreasing with values
in `[0, 1]`, `hₙ 0 = 1`, `hₙ j → 0`, and `sup_j |hₙ j - hₙ (f j)| → 0` along `U` for every strictly
increasing `f`, the paper's `ℕ↑`), which is Farah-Phillips-Steprāns Definition 3.2 and
Chetcuti-Zamora-Aviles Proposition 10 with `ℕ` indexed from `0`.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatUltrafilterRelativeCommutantAIMFunctionalAnalysisProblem20Wanted

open Filter Topology

/-- An ultrafilter `U` on `ℕ` is *flat* (Farah-Phillips-Steprāns; the definition of AimPL Problem
1.4): there are nonincreasing functions `hₙ : ℕ → [0, 1]` with `hₙ 0 = 1` and `hₙ j → 0` as
`j → ∞`, such that for every strictly increasing `f : ℕ → ℕ`, `sup_j |hₙ j - hₙ (f j)| → 0` as
`n → U`. -/
def IsFlat (U : Ultrafilter ℕ) : Prop :=
  ∃ h : ℕ → ℕ → ℝ, (∀ n j, h n j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ n, Antitone (h n)) ∧
    (∀ n, h n 0 = 1) ∧ (∀ n, Tendsto (h n) atTop (𝓝 0)) ∧
    ∀ f : ℕ → ℕ, StrictMono f →
      Tendsto (fun n => ⨆ j, |h n j - h n (f j)|) (U : Filter ℕ) (𝓝 0)

/-- AimPL Problem 1.4, answered yes: let `H = ℓ²(ℕ)`. If `U` is a nonprincipal ultrafilter on `ℕ`
and the relative commutant `B(H)' ∩ B(H)^U` of the diagonal copy of `B(H)` in its norm ultrapower
is not `ℂ I` (some bounded sequence `(xₙ)` of operators asymptotically commutes along `U` with every
fixed operator but is not asymptotically scalar along `U`), then `U` is flat. -/
def nontrivialRelativeCommutantFlat : Prop :=
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite →
    (∃ x : ℕ → (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
      (∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) ∧
      (∀ a : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
        Tendsto (fun n => ‖x n * a - a * x n‖) (U : Filter ℕ) (𝓝 0)) ∧
      ∀ c : ℂ, ¬ Tendsto (fun n => ‖x n - c • (1 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ]
        lp (fun _ : ℕ => ℂ) 2)‖) (U : Filter ℕ) (𝓝 0)) →
    IsFlat U

section Helpers

open scoped InnerProductSpace InnerProduct
open ContinuousLinearMap

private noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2
private noncomputable abbrev Op := H →L[ℂ] H

private noncomputable def basisVec (i : ℕ) : H := lp.single 2 i 1

private lemma norm_basisVec (i : ℕ) : ‖basisVec i‖ = 1 := by
  simp [basisVec, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

private lemma inner_basisVec (i : ℕ) (x : H) : ⟪basisVec i, x⟫_ℂ = x i := by
  simp [basisVec, lp.inner_single_left, RCLike.inner_apply]

private lemma ext_basisVec {a b : Op} (h : ∀ i, a (basisVec i) = b (basisVec i)) : a = b := by
  refine lp.ext_continuousLinearMap (by norm_num) fun i => ?_
  apply ContinuousLinearMap.ext
  intro c
  change a (lp.single 2 i c) = b (lp.single 2 i c)
  have hs : lp.single 2 i c = c • basisVec i := by simp [basisVec, ← lp.single_smul]
  rw [hs, map_smul, map_smul, h]

private noncomputable def mask (s : Set ℕ) : Op := by
  classical
  let g (x : H) (i : ℕ) := if i ∈ s then x i else 0
  have hg (x : H) (i : ℕ) : ‖g x i‖ ≤ ‖x i‖ := by
    dsimp [g]
    split <;> simp
  let A : H →ₗ[ℂ] H :=
    { toFun := fun x => ⟨g x, (lp.memℓp x).mono' (hg x)⟩
      map_add' := fun x y => lp.ext (funext fun i => by
        change g (x + y) i = g x i + g y i
        by_cases hi : i ∈ s <;> simp [g, hi])
      map_smul' := fun c x => lp.ext (funext fun i => by
        change g (c • x) i = c • g x i
        by_cases hi : i ∈ s <;> simp [g, hi, lp.coeFn_smul]) }
  exact A.mkContinuous 1 fun x => by simpa using lp.norm_mono (by norm_num) (hg x)

open Classical in
private lemma mask_apply (s : Set ℕ) (x : H) (i : ℕ) :
    (mask s x) i = if i ∈ s then x i else 0 := by
  classical
  rfl

private lemma norm_mask_le (s : Set ℕ) (x : H) : ‖mask s x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  classical
  rw [mask_apply]
  split <;> simp

private lemma opNorm_mask_le (s : Set ℕ) : ‖mask s‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by simpa using norm_mask_le s x

private lemma mask_mul (s t : Set ℕ) : mask s * mask t = mask (s ∩ t) := by
  classical
  ext x : 1
  apply lp.ext
  funext i
  change (mask s (mask t x)) i = (mask (s ∩ t) x) i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [mask_apply, hs, ht]

open Classical in
private lemma mask_basisVec (s : Set ℕ) (i : ℕ) :
    mask s (basisVec i) = if i ∈ s then basisVec i else 0 := by
  classical
  apply lp.ext
  funext j
  rw [mask_apply]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj]
      have hji : j ≠ i := fun heq => hj (heq.symm ▸ hi)
      exact (lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 i 1 hji).symm
  · rw [ite_eq_right hi]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj]
      have hji : j ≠ i := fun heq => hi (heq ▸ hj)
      exact lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 i 1 hji
    · rw [ite_eq_right hj]
      rfl

private noncomputable def synthesize {v : ℕ → H} (hv : Orthonormal ℂ v) : H →ₗᵢ[ℂ] H :=
  hv.orthogonalFamily.linearIsometry

private lemma synthesize_basisVec {v : ℕ → H} (hv : Orthonormal ℂ v) (i : ℕ) :
    synthesize hv (basisVec i) = v i := by
  simp [synthesize, basisVec, OrthogonalFamily.linearIsometry_apply_single]

private lemma orthonormal_basisVec : Orthonormal ℂ basisVec := by
  refine ⟨norm_basisVec, fun i j hij => ?_⟩
  change ⟪basisVec i, basisVec j⟫_ℂ = 0
  rw [inner_basisVec]
  exact lp.single_apply_ne _ _ _ hij

private noncomputable def reindex (f : ℕ → ℕ) (hf : Function.Injective f) : H →ₗᵢ[ℂ] H :=
  synthesize (orthonormal_basisVec.comp f hf)

private lemma reindex_basisVec (f : ℕ → ℕ) (hf : Function.Injective f) (i : ℕ) :
    reindex f hf (basisVec i) = basisVec (f i) :=
  synthesize_basisVec (orthonormal_basisVec.comp f hf) i

private noncomputable def tail (j : ℕ) : Op := mask (Set.Ici j)

private lemma tail_zero : tail 0 = 1 := by
  classical
  apply ext_basisVec
  intro i
  simp [tail, mask_basisVec, one_apply_eq_self]

private lemma norm_mul_mask_le (a : Op) (s : Set ℕ) : ‖a * mask s‖ ≤ ‖a‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (opNorm_mask_le _))

private lemma norm_mul_mask_mono (a : Op) {s t : Set ℕ} (hst : s ⊆ t) :
    ‖a * mask s‖ ≤ ‖a * mask t‖ := by
  simpa only [mul_assoc, mask_mul, Set.inter_eq_right.mpr hst]
    using norm_mul_mask_le (a * mask t) s

private lemma tendsto_zero_iff_lt {F : Filter ℕ} {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) :
    Tendsto r F (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ n in F, r n < ε := by
  simp only [Metric.tendsto_nhds, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hr _)]

private lemma interval_index_exists {m : ℕ → ℕ} (hm : StrictMono m) (h0 : m 0 = 0)
    (j : ℕ) : ∃ i, j ∈ Set.Ico (m i) (m (i + 1)) := by
  have he : ∃ i, j < m (i + 1) := ⟨j, (Nat.lt_succ_self j).trans_le (hm.id_le _)⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  rcases hi : Nat.find he with _ | i
  · simp [h0]
  · exact le_of_not_gt (Nat.find_min he (by omega : i < Nat.find he))

private lemma interval_index_unique {m : ℕ → ℕ} (hm : StrictMono m) {j i k : ℕ}
    (hi : j ∈ Set.Ico (m i) (m (i + 1))) (hk : j ∈ Set.Ico (m k) (m (k + 1))) : i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact (not_lt_of_ge (hm.monotone (by omega : i + 1 ≤ k) |>.trans hk.1) hi.2).elim
  · exact h
  · exact (not_lt_of_ge (hm.monotone (by omega : k + 1 ≤ i) |>.trans hi.1) hk.2).elim

/-- Choose cut points with nondecreasing block lengths and room for the given map. -/
private def cutPoints (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => max (f (cutPoints f (k + 1)))
      (cutPoints f (k + 1) + (cutPoints f (k + 1) - cutPoints f k) + 1)

private lemma cutPoints_step (f : ℕ → ℕ) (i : ℕ) :
    cutPoints f (i + 1) + (cutPoints f (i + 1) - cutPoints f i) + 1 ≤
      cutPoints f (i + 2) := by
  rw [cutPoints.eq_3]
  exact le_max_right _ _

private lemma cutPoints_mono (f : ℕ → ℕ) : StrictMono (cutPoints f) := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero =>
    change 0 < 1
    omega
  | succ i =>
    change cutPoints f (i + 1) < cutPoints f (i + 2)
    have h := cutPoints_step f i
    omega

private lemma cutPoints_lengths (f : ℕ → ℕ) :
    Monotone (fun i => cutPoints f (i + 1) - cutPoints f i) := by
  apply monotone_nat_of_le_succ
  intro i
  change cutPoints f (i + 1) - cutPoints f i ≤ cutPoints f (i + 2) - cutPoints f (i + 1)
  have h := cutPoints_step f i
  omega

private lemma scale_of_uniform_drops (U : Ultrafilter ℕ) (s : ℕ → ℕ → ℝ)
    (hs : ∀ n, Antitone (s n)) (hpos : ∀ n j, 0 ≤ s n j)
    (hdecay : ∀ n, Tendsto (s n) atTop (𝓝 0))
    (hbase : ∃ δ > 0, ∀ᶠ n in (U : Filter ℕ), δ < s n 0)
    (hdrop : ∀ f : ℕ → ℕ, StrictMono f → ∀ ε > 0,
      ∀ᶠ n in (U : Filter ℕ), ∀ j, s n j - s n (f j) ≤ ε) : IsFlat U := by
  obtain ⟨δ, hδ, hbase⟩ := hbase
  let h (n j : ℕ) := if δ < s n 0 then s n j / s n 0 else if j = 0 then 1 else 0
  have hr n j : h n j ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hn : δ < s n 0
    · have hz := hδ.trans hn
      simp only [h, ite_eq_left hn, Set.mem_Icc]
      exact ⟨div_nonneg (hpos n j) hz.le, (div_le_one hz).2 (hs n (Nat.zero_le j))⟩
    · simp only [h, ite_eq_right hn]
      split <;> exact ⟨by norm_num, by norm_num⟩
  have hm n : Antitone (h n) := by
    intro i j hij
    by_cases hn : δ < s n 0
    · simpa [h, hn] using div_le_div_of_nonneg_right (hs n hij) (hpos n 0)
    · by_cases hj : j = 0
      · have hi : i = 0 := by omega
        simp [h, hn, hj, hi]
      · simpa [h, hn, hj] using (hr n i).1
  have hz n : h n 0 = 1 := by
    by_cases hn : δ < s n 0
    · simp [h, hn, (hδ.trans hn).ne']
    · simp [h, hn]
  have ht n : Tendsto (h n) atTop (𝓝 0) := by
    by_cases hn : δ < s n 0
    · simpa [h, hn] using (hdecay n).div_const (s n 0)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun j hj => ?_)
      simp [h, hn, show j ≠ 0 by omega]
  refine ⟨h, hr, hm, hz, ht, fun f hf => ?_⟩
  have hb n : BddAbove (Set.range fun j => |h n j - h n (f j)|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨j, rfl⟩
    change |h n j - h n (f j)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (hm n (show j ≤ f j from hf.id_le j)))]
    linarith [(hr n j).2, (hr n (f j)).1]
  apply (tendsto_zero_iff_lt fun n => (abs_nonneg _).trans (le_ciSup (hb n) 0)).2
  intro ε hε
  filter_upwards [hbase, hdrop f hf (δ * (ε / 2)) (by positivity)] with n hn hd
  have h₀ := hδ.trans hn
  refine lt_of_le_of_lt (ciSup_le fun j => ?_) (by linarith : ε / 2 < ε)
  rw [abs_of_nonneg (sub_nonneg.mpr (hm n (show j ≤ f j from hf.id_le j)))]
  simp only [h, ite_eq_left hn, ← sub_div]
  apply (div_le_iff₀ h₀).2
  exact (hd j).trans (by nlinarith)

private lemma uniform_drops_of_intervals {U : Ultrafilter ℕ} {s : ℕ → ℕ → ℝ}
    (hs : ∀ n, Antitone (s n))
    (hd : ∀ m : ℕ → ℕ, StrictMono m → m 0 = 0 →
      Monotone (fun i => m (i + 1) - m i) → ∀ ε > 0,
      ∀ᶠ n in (U : Filter ℕ), ∀ i, s n (m i) - s n (m (i + 1)) ≤ ε)
    (f : ℕ → ℕ) (hf : StrictMono f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in (U : Filter ℕ), ∀ j, s n j - s n (f j) ≤ ε := by
  let m := cutPoints f
  have hm : StrictMono m := cutPoints_mono f
  filter_upwards [hd m hm rfl (cutPoints_lengths f) (ε / 2) (by positivity)] with n hn j
  obtain ⟨i, hi, hj⟩ := interval_index_exists hm rfl j
  have hfj : f j ≤ m (i + 2) := (hf.monotone hj.le).trans (le_max_left _ _)
  linarith [hs n hi, hs n hfj, hn i, hn (i + 1)]

private noncomputable def blockMove (m f : ℕ → ℕ) (hm : StrictMono m) (h0 : m 0 = 0)
    (j : ℕ) : ℕ :=
  let i := (interval_index_exists hm h0 j).choose
  m (f i) + (j - m i)

private lemma blockMove_apply {m f : ℕ → ℕ} {hm : StrictMono m} {h0 : m 0 = 0}
    {i j : ℕ} (hj : j ∈ Set.Ico (m i) (m (i + 1))) :
    blockMove m f hm h0 j = m (f i) + (j - m i) := by
  unfold blockMove
  rw [interval_index_unique hm (interval_index_exists hm h0 j).choose_spec hj]

private lemma blockMove_mem {m f : ℕ → ℕ} {hm : StrictMono m} {h0 : m 0 = 0}
    (hl : Monotone (fun i => m (i + 1) - m i)) (hf : StrictMono f)
    {i j : ℕ} (hj : j ∈ Set.Ico (m i) (m (i + 1))) :
    blockMove m f hm h0 j ∈ Set.Ico (m (f i)) (m (f i + 1)) := by
  rw [blockMove_apply hj]
  have hh : m (i + 1) - m i ≤ m (f i + 1) - m (f i) :=
    hl (show i ≤ f i from hf.id_le i)
  obtain ⟨h₁, h₂⟩ := hj
  constructor <;> omega

private lemma blockMove_injective {m f : ℕ → ℕ} {hm : StrictMono m} {h0 : m 0 = 0}
    (hl : Monotone (fun i => m (i + 1) - m i)) (hf : StrictMono f) :
    Function.Injective (blockMove m f hm h0) := by
  intro j k he
  obtain ⟨i, hi⟩ := interval_index_exists hm h0 j
  obtain ⟨l, hk⟩ := interval_index_exists hm h0 k
  have hj' := blockMove_mem (hm := hm) (h0 := h0) hl hf hi
  have hk' := blockMove_mem (hm := hm) (h0 := h0) hl hf hk
  rw [← he] at hk'
  have hil := hf.injective (interval_index_unique hm hj' hk')
  subst l
  rw [blockMove_apply hi, blockMove_apply hk] at he
  have hji := hi.1
  have hki := hk.1
  omega

private lemma block_shift_bound (a : Op) (v : H →ₗᵢ[ℂ] H) (s t : Set ℕ)
    (hv : mask t * v.toContinuousLinearMap * mask s = v.toContinuousLinearMap * mask s) :
    ‖a * mask s‖ ≤ ‖a * mask t‖ + ‖a * v.toContinuousLinearMap - v.toContinuousLinearMap * a‖ := by
  let V := v.toContinuousLinearMap
  apply opNorm_le_bound _ (by positivity)
  intro x
  have hx : ‖mask s x‖ ≤ ‖x‖ := norm_mask_le _ _
  have hvx : mask t (v (mask s x)) = v (mask s x) := by
    exact congrArg (fun b : Op => b x) hv
  have hV : ‖v (mask s x)‖ ≤ ‖x‖ := by simpa using hx
  calc
    ‖(a * mask s) x‖ = ‖v (a (mask s x))‖ := (v.norm_map _).symm
    _ ≤ ‖a (v (mask s x))‖ + ‖(a * V - V * a) (mask s x)‖ := by
      simpa [V, mul_apply_eq_comp, comp_apply, norm_sub_rev] using
        (norm_le_insert' (v (a (mask s x))) (a (v (mask s x))))
    _ ≤ (‖a * mask t‖ + ‖a * V - V * a‖) * ‖x‖ := by
      rw [add_mul]
      apply add_le_add
      · have hh := (a * mask t).le_opNorm_of_le hV
        change ‖a (mask t (v (mask s x)))‖ ≤ _ at hh
        rwa [hvx] at hh
      · exact (a * V - V * a).le_opNorm_of_le hx

private lemma flat_of_decay (U : Ultrafilter ℕ) (a : ℕ → Op)
    (hc : ∀ b : Op, Tendsto (fun n => ‖a n * b - b * a n‖) (U : Filter ℕ) (𝓝 0))
    (hd : ∀ n, Tendsto (fun j => ‖a n * tail j‖) atTop (𝓝 0))
    (hn : ∃ δ > 0, ∀ᶠ n in (U : Filter ℕ), δ < ‖a n‖) : IsFlat U := by
  classical
  let s (n j : ℕ) := ‖a n * tail j‖
  have hs (n : ℕ) : Antitone (s n) := fun _ _ hij =>
    norm_mul_mask_mono (a n) (fun _ hk => hij.trans hk)
  by_cases h : ∀ m : ℕ → ℕ, StrictMono m → m 0 = 0 →
      Monotone (fun i => m (i + 1) - m i) → ∀ ε > 0,
      ∀ᶠ n in (U : Filter ℕ), ∀ i, s n (m i) - s n (m (i + 1)) ≤ ε
  · apply scale_of_uniform_drops U s hs (fun n j => norm_nonneg _) hd
    · simpa [s, tail_zero] using hn
    · exact uniform_drops_of_intervals hs h
  push Not at h
  obtain ⟨m, hm, h0, hl, δ, hδ, hbad⟩ := h
  -- A tail drop yields a large norm on the interval between the two cut points.
  let B (i : ℕ) : Set ℕ := Set.Ico (m i) (m (i + 1))
  let b (n i : ℕ) := ‖a n * mask (B i)‖
  let t (n j : ℕ) := ⨆ i : Set.Ici j, b n i
  have hB (n j : ℕ) : BddAbove (Set.range fun i : Set.Ici j => b n i) :=
    ⟨‖a n‖, by rintro _ ⟨i, rfl⟩; exact norm_mul_mask_le _ _⟩
  have hb (n j : ℕ) (i : ℕ) (hi : j ≤ i) : b n i ≤ t n j :=
    le_ciSup (hB n j) ⟨i, hi⟩
  have ht (n j : ℕ) : 0 ≤ t n j := (norm_nonneg _).trans (hb n j j le_rfl)
  refine scale_of_uniform_drops U t (fun n i j hij => ?_) ht (fun n => ?_) ⟨δ, hδ, ?_⟩
    (fun f hf ε hε => ?_)
  · have : Nonempty (Set.Ici j) := ⟨⟨j, Set.mem_Ici.mpr le_rfl⟩⟩
    exact ciSup_le fun k => hb n i k (hij.trans k.property)
  · apply (tendsto_zero_iff_lt (ht n)).2
    intro ε hε
    filter_upwards [(tendsto_zero_iff_lt fun j => norm_nonneg (a n * tail j)).1 (hd n) ε hε]
      with j hj
    have : Nonempty (Set.Ici j) := ⟨⟨j, Set.mem_Ici.mpr le_rfl⟩⟩
    refine (ciSup_le fun k => ?_).trans_lt hj
    exact norm_mul_mask_mono (a n) fun _ hmember =>
      k.property.trans ((hm.id_le k).trans hmember.1)
  · filter_upwards [hbad] with n hn
    obtain ⟨i, hi⟩ := hn
    have hid : tail (m i) - tail (m (i + 1)) = mask (B i) := by
      apply ext_basisVec
      intro j
      simp only [sub_apply, tail, mask_basisVec, Set.mem_Ici, B, Set.mem_Ico]
      by_cases hj : m (i + 1) ≤ j
      · simp [hj, (hm.monotone (Nat.le_succ i)).trans hj, Nat.not_lt.mpr hj]
      · simp [hj, Nat.lt_of_not_ge hj]
    have hle : s n (m i) - s n (m (i + 1)) ≤ b n i := by
      have hlt := norm_sub_norm_le (a n * tail (m i)) (a n * tail (m (i + 1)))
      simpa only [← mul_sub, hid] using hlt
    exact hi.trans_le (hle.trans (hb n 0 i (Nat.zero_le i)))
  · -- The embedding moves each block into its image block under the index map.
    let g := blockMove m f hm h0
    let v := reindex g (blockMove_injective hl hf)
    have hv (i : ℕ) :
        mask (B (f i)) * v.toContinuousLinearMap * mask (B i) =
          v.toContinuousLinearMap * mask (B i) := by
      apply ext_basisVec
      intro j
      change mask (B (f i)) (v (mask (B i) (basisVec j))) = v (mask (B i) (basisVec j))
      rw [mask_basisVec]
      split_ifs with hj
      · rw [show v (basisVec j) = basisVec (g j) from reindex_basisVec _ _ _,
          mask_basisVec, ite_eq_left (show g j ∈ B (f i) from blockMove_mem hl hf hj)]
      · simp
    filter_upwards [(tendsto_zero_iff_lt fun n =>
      norm_nonneg (a n * v.toContinuousLinearMap - v.toContinuousLinearMap * a n)).1
        (hc v.toContinuousLinearMap) ε hε] with n hn j
    have : Nonempty (Set.Ici j) := ⟨⟨j, Set.mem_Ici.mpr le_rfl⟩⟩
    apply sub_le_iff_le_add.mpr
    refine ciSup_le fun k => ?_
    refine (block_shift_bound (a n) v (B k) (B (f k)) (hv k)).trans ?_
    rw [add_comm ε]
    exact add_le_add (hb n (f j) (f k) (hf.monotone k.property)) hn.le

private lemma eventually_norm_coord_lt (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (x : H) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in (U : Filter ℕ), ‖x j‖ < ε := by
  have hs : Summable (fun j => ‖x j‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  apply hU
  filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const (by positivity : 0 < ε ^ 2)]
    with j hj
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hj

private lemma bounded_complex_limit (U : Ultrafilter ℕ) (z : ℕ → ℂ) (C : ℝ)
    (hC : ∀ n, ‖z n‖ ≤ C) :
    ∃ c : ℂ, ‖c‖ ≤ C ∧ Tendsto z (U : Filter ℕ) (𝓝 c) := by
  have hball : Metric.closedBall (0 : ℂ) C ∈ U.map z := by
    change {n | z n ∈ Metric.closedBall (0 : ℂ) C} ∈ (U : Filter ℕ)
    exact Eventually.of_forall fun n => by simpa [Metric.mem_closedBall, dist_zero_right] using hC n
  obtain ⟨c, hc, ht⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds' _ hball
  exact ⟨c, by simpa [Metric.mem_closedBall, dist_zero_right] using hc, ht⟩

private noncomputable def weight (i : ℕ) : ℝ := (1 / 2) ^ i

private lemma weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

private lemma weight_antitone : Antitone weight := by
  apply antitone_nat_of_succ_le
  intro i
  unfold weight
  rw [pow_succ]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) i]

private lemma weight_summable : Summable weight :=
  summable_geometric_of_norm_lt_one (by norm_num)

-- A single subsequence makes all the compressed matrices diagonal up to decaying errors.
private lemma sparse_coordinates (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (x : ℕ → Op) (c : ℕ → ℂ)
    (hc : ∀ n, Tendsto (fun j => (x n (basisVec j)) j) (U : Filter ℕ) (𝓝 (c n))) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ n i, n ≤ i → ‖(x n (basisVec (f i))) (f i) - c n‖ ≤ weight i ^ 2 * weight i) ∧
      (∀ n i j, i ≠ j → n ≤ max i j →
        ‖(x n (basisVec (f i))) (f j)‖ ≤ weight i ^ 2 * weight j) := by
  let P (i : ℕ) (g : ∀ j < i, ℕ) (k : ℕ) : Prop :=
    (∀ j (hj : j < i), g j hj < k) ∧
    (∀ n ≤ i, ‖(x n (basisVec k)) k - c n‖ ≤ weight i ^ 2 * weight i) ∧
    ∀ j (hj : j < i) n, n ≤ i →
      ‖(x n (basisVec (g j hj))) k‖ ≤ weight j ^ 2 * weight i ∧
      ‖(x n (basisVec k)) (g j hj)‖ ≤ weight i ^ 2 * weight j
  have hP (i : ℕ) (g : ∀ j < i, ℕ) : ∃ k, P i g k := by
    have hprev : ∀ᶠ k in (U : Filter ℕ), ∀ j (hj : j < i), g j hj < k := by
      have hfin : ∀ᶠ k in (U : Filter ℕ), ∀ j : Fin i, g j j.isLt < k := by
        apply (Filter.eventually_all.2 _)
        intro j
        exact (hU.trans_eq Nat.cofinite_eq_atTop) (eventually_gt_atTop _)
      exact hfin.mono fun k hk j hj => hk ⟨j, hj⟩
    have hdiag : ∀ᶠ k in (U : Filter ℕ),
        ∀ n : Fin (i + 1), ‖(x n (basisVec k)) k - c n‖ ≤ weight i ^ 2 * weight i := by
      apply Filter.eventually_all.2
      intro n
      exact ((Metric.tendsto_nhds.1 (hc n)) _
        (mul_pos (sq_pos_of_pos (weight_pos i)) (weight_pos i))).mono
        fun k hk => le_of_lt (by simpa [dist_eq_norm] using hk)
    have hoff : ∀ᶠ k in (U : Filter ℕ), ∀ j : Fin i, ∀ n : Fin (i + 1),
        ‖(x n (basisVec (g j j.isLt))) k‖ ≤ weight j ^ 2 * weight i ∧
        ‖(x n (basisVec k)) (g j j.isLt)‖ ≤ weight i ^ 2 * weight j := by
      apply Filter.eventually_all.2
      intro j
      apply Filter.eventually_all.2
      intro n
      filter_upwards [eventually_norm_coord_lt U hU (x n (basisVec (g j j.isLt)))
        (mul_pos (sq_pos_of_pos (weight_pos j)) (weight_pos i)),
        eventually_norm_coord_lt U hU (((x n)†) (basisVec (g j j.isLt)))
        (mul_pos (sq_pos_of_pos (weight_pos i)) (weight_pos j))] with k hcol hrow
      refine ⟨hcol.le, ?_⟩
      have heq : ‖(x n (basisVec k)) (g j j.isLt)‖ = ‖(((x n)†) (basisVec (g j j.isLt))) k‖ := by
        rw [← inner_basisVec, ← inner_basisVec, ← adjoint_inner_left]
        exact norm_inner_symm (𝕜 := ℂ) _ _
      rw [heq]
      exact hrow.le
    exact ((hprev.and (hdiag.and hoff)).mono fun k ⟨hp, hd, ho⟩ =>
      show P i g k from ⟨hp, fun n hn => hd ⟨n, by omega⟩,
        fun j hj n hn => ho ⟨j, hj⟩ ⟨n, by omega⟩⟩).exists
  let f (i : ℕ) : ℕ := Nat.strongRecOn i fun j g => (hP j g).choose
  have hf (i : ℕ) : P i (fun j _ => f j) (f i) := by
    have heq : f i = (hP i fun j _ => f j).choose := by
      unfold f
      rw [Nat.strongRecOn_eq]
    rw [heq]
    exact (hP i _).choose_spec
  refine ⟨f, fun i j hij => (hf j).1 i hij, fun n i hn => (hf i).2.1 n hn, ?_⟩
  intro n i j hij hn
  rcases lt_or_gt_of_ne hij with h | h
  · rw [max_eq_right h.le] at hn
    exact ((hf j).2.2 i h n hn).1
  · rw [max_eq_left h.le] at hn
    exact ((hf i).2.2 j h n hn).2

private lemma decay_of_columns (a : Op) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i ≥ N, ‖a (basisVec i)‖ ≤ weight i ^ 2 * C) :
    Tendsto (fun j => ‖a * tail j‖) atTop (𝓝 0) := by
  let D := ∑' i, weight i
  have hD : 0 ≤ D := tsum_nonneg fun i => (weight_pos i).le
  have hb (j : ℕ) (hj : N ≤ j) : ‖a * tail j‖ ≤ weight j * C * D := by
    apply opNorm_le_bound _ (mul_nonneg (mul_nonneg (weight_pos j).le hC) hD)
    intro y
    have hsum := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) (tail j y)).mapL a
    have hs := weight_summable.hasSum.mul_left (weight j * C * ‖y‖)
    rw [mul_assoc (weight j * C) D ‖y‖, mul_comm D ‖y‖, ← mul_assoc]
    refine hsum.norm_le_of_bounded hs fun i => ?_
    by_cases hi : j ≤ i
    · have he : lp.single 2 i ((tail j y) i) = y i • basisVec i := by
        simp [tail, mask_apply, hi, basisVec, ← lp.single_smul]
      rw [he, map_smul, norm_smul]
      calc
        ‖y i‖ * ‖a (basisVec i)‖ ≤ ‖y‖ * (weight i ^ 2 * C) :=
          mul_le_mul (lp.norm_apply_le_norm (by norm_num) y i) (ha i (hj.trans hi))
            (norm_nonneg _) (norm_nonneg _)
        _ ≤ (weight j * C * ‖y‖) * weight i := by
          have hw := weight_antitone hi
          have h := mul_le_mul_of_nonneg_right hw
            (mul_nonneg (mul_nonneg (weight_pos i).le hC) (norm_nonneg y))
          nlinarith
    · simpa [tail, mask_apply, hi] using
        mul_nonneg (mul_nonneg (mul_nonneg (weight_pos j).le hC) (norm_nonneg y)) (weight_pos i).le
  have hw : Tendsto weight atTop (𝓝 0) :=
    weight_summable.tendsto_atTop_zero
  exact squeeze_zero' (Eventually.of_forall fun j => norm_nonneg (a * tail j))
    ((eventually_ge_atTop N).mono fun j hj => hb j hj) (by
      simpa using (hw.mul_const C).mul_const D)

private lemma decay_of_sparse_compression (x : ℕ → Op) (c : ℕ → ℂ) (f : ℕ → ℕ)
    (hf : Function.Injective f)
    (hd : ∀ n i, n ≤ i → ‖(x n (basisVec (f i))) (f i) - c n‖ ≤ weight i ^ 2 * weight i)
    (ho : ∀ n i j, i ≠ j → n ≤ max i j →
      ‖(x n (basisVec (f i))) (f j)‖ ≤ weight i ^ 2 * weight j) :
    let v : Op := (reindex f hf).toContinuousLinearMap
    ∀ n, Tendsto (fun j => ‖(v† * x n * v - c n • (1 : Op)) * tail j‖) atTop (𝓝 0) := by
  intro v n
  let a := v† * x n * v - c n • (1 : Op)
  let w : H := ⟨fun i => (weight i : ℂ), by
    apply memℓp_gen
    have hs : Summable (fun i : ℕ => ((1 / 4 : ℝ) ^ i)) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    convert hs using 1
    ext i
    simp only [Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat]
    rw [abs_of_pos (weight_pos i), Real.rpow_ofNat, weight, ← pow_mul, Nat.mul_comm i 2, pow_mul]
    norm_num⟩
  apply decay_of_columns a n ‖w‖ (norm_nonneg _)
  intro i hi
  have hw (j : ℕ) : ‖w j‖ = weight j := by
    change ‖(weight j : ℂ)‖ = weight j
    simp [abs_of_pos (weight_pos j)]
  have hm : ‖a (basisVec i)‖ ≤ ‖((weight i ^ 2 : ℝ) : ℂ) • w‖ := by
    apply lp.norm_mono (by norm_num)
    intro j
    rw [lp.coeFn_smul]
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (sq_nonneg (weight i)), hw]
    have hb : (a (basisVec i)) j =
        (x n (basisVec (f i))) (f j) - c n * (basisVec i) j := by
      have hv k : v (basisVec k) = basisVec (f k) := reindex_basisVec f hf k
      change ((v†) (x n (v (basisVec i))) - c n • basisVec i) j = _
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hv]
      congr 1
      rw [← inner_basisVec, adjoint_inner_right, hv, inner_basisVec]
    rw [hb]
    rcases eq_or_ne j i with rfl | hji
    · rw [show basisVec j j = 1 from lp.single_apply_self 2 j 1, mul_one]
      exact hd n j hi
    · rw [show basisVec i j = 0 from lp.single_apply_ne 2 i 1 hji, mul_zero, sub_zero]
      exact ho n i j hji.symm (hi.trans (le_max_left i j))
  simpa [norm_smul, abs_of_nonneg (sq_nonneg (weight i))] using hm

private lemma flat_of_central (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (hx : ∃ x : ℕ → Op, (∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) ∧
      (∀ b : Op, Tendsto (fun n => ‖x n * b - b * x n‖) (U : Filter ℕ) (𝓝 0)) ∧
      ∀ c : ℂ, ¬ Tendsto (fun n => ‖x n - c • (1 : Op)‖) (U : Filter ℕ) (𝓝 0)) :
    IsFlat U := by
  obtain ⟨x, ⟨C, hC⟩, hcomm, hnonscalar⟩ := hx
  have hdiag (n j : ℕ) : ‖(x n (basisVec j)) j‖ ≤ C :=
    (lp.norm_apply_le_norm (by norm_num) _ j).trans
      (((x n).unit_le_opNorm (basisVec j) (norm_basisVec j).le).trans (hC n))
  choose c hc hlim using fun n => bounded_complex_limit U (fun j => (x n (basisVec j)) j) C
    (hdiag n)
  obtain ⟨f, hf, hd, ho⟩ := sparse_coordinates U hU x c hlim
  let v := reindex f hf.injective
  let V := v.toContinuousLinearMap
  let a (n : ℕ) := V† * x n * V - c n • (1 : Op)
  let y (n : ℕ) := x n - c n • (1 : Op)
  have hV : V† * V = 1 := V.isometry_iff_adjoint_comp_self.mp v.isometry
  -- Centrality makes the compression asymptotically agree with the uncompressed operator.
  have hp : Tendsto (fun n => ‖a n - y n‖) (U : Filter ℕ) (𝓝 0) := by
    have he (n : ℕ) : a n - y n = V† * (x n * V - V * x n) := by
      simp only [a, y, sub_sub_sub_cancel_right, mul_sub, ← mul_assoc, hV, one_mul]
    simp_rw [he]
    exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (Eventually.of_forall fun n => norm_mul_le _ _)
      (by simpa using (hcomm V).const_mul ‖V†‖)
  have hay : Tendsto (fun n => a n - y n) (U : Filter ℕ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hp
  have hy (b : Op) (n : ℕ) : y n * b - b * y n = x n * b - b * x n := by
    have h₁ : (c n • (1 : Op)) * b = c n • b := by
      apply ContinuousLinearMap.ext
      intro z
      rfl
    have h₂ : b * (c n • (1 : Op)) = c n • b := by
      apply ContinuousLinearMap.ext
      intro z
      exact b.map_smul (c n) z
    simp only [y, sub_mul, mul_sub, h₁, h₂, sub_sub_sub_cancel_right]
  have ha (b : Op) : Tendsto (fun n => ‖a n * b - b * a n‖) (U : Filter ℕ) (𝓝 0) := by
    have h' := ((hay.mul_const b).sub (hay.const_mul b)).add
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hcomm b))
    have he (n : ℕ) : (a n - y n) * b - b * (a n - y n) + (x n * b - b * x n) =
        a n * b - b * a n := by
      rw [← hy b n, sub_mul, mul_sub]
      abel
    simpa only [he, zero_mul, mul_zero, sub_zero, add_zero, norm_zero] using h'.norm
  obtain ⟨L, _, hL⟩ := bounded_complex_limit U c C hc
  have hnon : ¬ Tendsto (fun n => ‖a n‖) (U : Filter ℕ) (𝓝 0) := by
    intro ha0
    have h' := (tendsto_zero_iff_norm_tendsto_zero.mpr ha0).sub hay
    have hy0 : Tendsto y (U : Filter ℕ) (𝓝 0) := by
      simpa only [sub_sub_cancel, sub_zero] using h'
    have hz := hy0.add ((hL.sub (tendsto_const_nhds (x := L))).smul (tendsto_const_nhds
      (x := (1 : Op))))
    have he (n : ℕ) : y n + (c n - L) • (1 : Op) = x n - L • (1 : Op) := by
      unfold y
      rw [_root_.sub_smul (c n) L (1 : Op)]
      abel
    apply hnonscalar L
    simpa only [he, sub_self, _root_.zero_smul ℂ (1 : Op), zero_add, norm_zero] using hz.norm
  apply flat_of_decay U a ha (decay_of_sparse_compression x c f hf.injective hd ho)
  rw [tendsto_zero_iff_lt (fun n => norm_nonneg (a n))] at hnon
  push Not at hnon
  obtain ⟨ε, hε, hfreq⟩ := hnon
  refine ⟨ε / 2, by positivity, ?_⟩
  exact hfreq.mono fun n hn =>
    (by linarith : ε / 2 < ε).trans_le hn

end Helpers

/--
Resolved true: for every nonprincipal ultrafilter `U` on `ℕ`, a nontrivial relative commutant
`B(H)' ∩ B(H)^U` forces `U` to be flat. Chetcuti and Zamora-Aviles quote the question of Farah,
Phillips and Steprāns ('If an ultrafilter α satisfies F_α(B(H)) ≠ ℂ, does it follow that α is
flat?') and 'give a positive answer'; their Theorem 25 states that F_α(B(H)) is non-trivial if and
only if α is flat, the converse being Farah-Phillips-Steprāns, Math. Ann. 347 (2010), Theorem 4.1.
Source: AimPL: Set theory and C* algebras, Section 1 (Ultrapowers), Problem 1.4,
http://aimpl.org/settheorycstar/1/; resolution: E. Chetcuti and B. Zamora-Aviles, On the commutant
of B(H) in its ultrapower, Israel J. Math. 255 (2023), no. 1, 423-451, arXiv:2108.02168, Theorem 25
(for every α ∈ βω \ ω, F_α(B(H)) is non-trivial if and only if α is flat) and the introduction
(positive answer to question 2 of Farah-Phillips-Steprāns); ℕ↑ = strictly increasing maps (§2),
flatness as in Proposition 10, https://doi.org/10.1007/s11856-022-2463-7.
-/
public theorem nontrivialRelativeCommutantFlat_holds : nontrivialRelativeCommutantFlat
    := by
  intro U hU hx
  exact flat_of_central U hU hx

end MathlibExt.Analysis.FlatUltrafilterRelativeCommutantAIMFunctionalAnalysisProblem20Wanted
