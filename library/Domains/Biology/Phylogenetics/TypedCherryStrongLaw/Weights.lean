/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Sym
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.Analysis.PSeries
import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.LogCesaroLimit
import MathlibExt.Analysis.Series.AveragingRecursion
import MathlibExt.Analysis.Series.StolzCesaro

/-!
# Propagation of fluctuations in the two-type ERM tree

For normalized nonnegative propagation rows, the largest propagated bounded increment tends to
zero at the subcritical and critical fluctuation scales, including repeated drift eigenvalues.
-/

@[expose] public section

namespace WantedExt.Biology.TypedCherryStrongLawWanted

open Filter Finset
open scoped Topology Matrix

/-- Count coordinates with an additional coordinate `none` for the number of type-zero leaves. -/
abbrev FluctuationIndex := Option ((Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2))

private abbrev Ix := FluctuationIndex
private abbrev Q := Fin 2 → Sym2 (Fin 2) → ℝ
private abbrev Vec := Ix → ℝ
private abbrev Mat := Matrix Ix Ix ℝ

/-- Drift eigenvalue for the type-zero leaf count after subtracting the linear trend. -/
def leafExponent (q : Fin 2 → Sym2 (Fin 2) → ℝ) : ℝ :=
  (2 * q 0 s(0, 0) + q 0 s(0, 1)) - (2 * q 1 s(0, 0) + q 1 s(0, 1)) - 1

/-- Linear part of the split drift, in leaf, cherry and pendant coordinates. -/
noncomputable def typedDriftMatrix (q : Fin 2 → Sym2 (Fin 2) → ℝ) :
    Matrix FluctuationIndex FluctuationIndex ℝ := Matrix.of fun r => match r with
  | none => Pi.single none (leafExponent q)
  | some (.inl (i, s)) => Pi.single none (if i = 0 then q i s else -q i s) + Pi.single r (-2)
  | some (.inr (i, j)) => Pi.single (some (.inl (i, s(j, j)))) 2 +
      Pi.single (some (.inl (i, s(0, 1)))) 1 + Pi.single r (-1)

/-- Propagate a perturbation from size `k` to size `n`. At sizes `n ≤ k` the map is the identity. -/
noncomputable def fluctuationWeight (q : Fin 2 → Sym2 (Fin 2) → ℝ) (k : ℕ) :
    ℕ → Matrix FluctuationIndex FluctuationIndex ℝ
  | 0 => 1
  | n + 1 => if k ≤ n then (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) * fluctuationWeight q k n else 1

private def width : Ix → ℝ
  | some (.inr _) => 3
  | _ => 1

private def InBox (x : Vec) (K : ℝ) := ∀ r, |x r| ≤ width r * K

private lemma step_apply (q : Q) (n : ℕ) (x : Vec) (i : Ix) :
    ((1 + (n : ℝ)⁻¹ • typedDriftMatrix q : Mat) *ᵥ x) i = match i with
    | none => (1 + leafExponent q / n) * x none
    | some (.inl (j, s)) => (1 - 2 / n) * x (some (.inl (j, s))) +
        (if j = 0 then q j s else -q j s) / n * x none
    | some (.inr (j, k)) => (1 - 1 / n) * x (some (.inr (j, k))) +
        (2 * x (some (.inl (j, s(k, k)))) + x (some (.inl (j, s(0, 1))))) / n := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rcases i with _ | (⟨j, s⟩ | ⟨j, k⟩)
  · change x none + (n : ℝ)⁻¹ * (Pi.single none (leafExponent q) ⬝ᵥ x) = _
    rw [single_dotProduct]; ring
  · change x _ + (n : ℝ)⁻¹ * ((Pi.single none (if j=0 then q j s else -q j s) +
        Pi.single (some (.inl (j, s))) (-2)) ⬝ᵥ x) = _
    rw [add_dotProduct, single_dotProduct, single_dotProduct]; ring
  · change x _ + (n : ℝ)⁻¹ * ((Pi.single (some (.inl (j, s(k, k)))) 2 +
        Pi.single (some (.inl (j, s(0, 1)))) 1 + Pi.single (some (.inr (j, k))) (-1)) ⬝ᵥ x) = _
    simp only [add_dotProduct, single_dotProduct]; ring

private lemma row_bounds {q : Q} (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1) :
    (∀ i s, |q i s| ≤ 1) ∧ -3 ≤ leafExponent q := by
  have hu i s : q i s ≤ 1 := (Finset.single_le_sum (fun t _ => hq i t)
    (Finset.mem_univ s)).trans_eq (hs i)
  refine ⟨fun i s => by simpa only [abs_of_nonneg (hq i s)] using hu i s, ?_⟩
  have he : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(0, 1), s(1, 1)} := by decide
  have h := hs 1
  rw [he] at h; simp at h
  unfold leafExponent; linarith [hu 1 s(0, 0), hq 1 s(1, 1), hq 0 s(0, 0), hq 0 s(0, 1)]

private lemma box_step {q : Q} (hq : ∀ i s, |q i s| ≤ 1) (hb : -3 ≤ leafExponent q)
    {n : ℕ} (hn : 2 ≤ n) {x : Vec} {K : ℝ} (hK : 0 ≤ K) (hx : InBox x K) :
    InBox ((1 + (n : ℝ)⁻¹ • typedDriftMatrix q : Mat) *ᵥ x)
      ((1 + max (leafExponent q) 0 / n) * K) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let a := max (leafExponent q) 0
  have ha : 0 ≤ a := le_max_right ..
  have ha' : leafExponent q ≤ a := le_max_left ..
  have hsmall : K ≤ (1 + a / n) * K := by nlinarith [mul_nonneg (div_nonneg ha hn0.le) hK]
  have hleaf : |x none| ≤ K := by simpa [width] using hx none
  have hch (i : Fin 2) (s : Sym2 (Fin 2)) : |x (some (.inl (i, s)))| ≤ K := by
    simpa [width] using hx (some (.inl (i, s)))
  have hpd (i j : Fin 2) : |x (some (.inr (i, j)))| ≤ 3 * K := hx _
  intro r; rw [step_apply]
  rcases r with _ | (⟨i, s⟩ | ⟨i, j⟩)
  · change |(1 + leafExponent q / n) * x none| ≤ 1 * ((1 + a / n) * K)
    rw [one_mul, abs_mul]
    apply mul_le_mul _ hleaf (abs_nonneg _) (by positivity)
    apply abs_le.mpr; constructor
    · have hl : -2 ≤ leafExponent q / n := (le_div_iff₀ hn0).2 (by linarith)
      linarith [div_nonneg ha hn0.le]
    · linarith [div_le_div_of_nonneg_right ha' hn0.le]
  · change |(1 - 2 / (n : ℝ)) * _ + _| ≤ 1 * ((1 + a / n) * K)
    rw [one_mul]; apply le_trans _ hsmall
    have hq' : |if i = 0 then q i s else -q i s| ≤ 1 := by split <;> simpa using hq i s
    have h2 : 0 ≤ 1 - 2 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn0).2 hn')
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hn0, abs_of_nonneg h2]
    calc _ ≤ (1 - 2 / (n : ℝ)) * K + (1 / n) * K := by gcongr; exact hch _ _
      _ ≤ K := by
        rw [show (1 - 2 / (n : ℝ)) * K + (1 / n) * K = K - K / n by ring]
        exact sub_le_self _ (div_nonneg hK hn0.le)
  · change |(1 - 1 / (n : ℝ)) * _ + _| ≤ 3 * ((1 + a / n) * K)
    apply le_trans _ (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 3))
    have h1 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn0).2 (by linarith))
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg h1, abs_div, abs_of_pos hn0]
    have hs : |2 * x (some (.inl (i, s(j, j)))) + x (some (.inl (i, s(0, 1))))| ≤ 3 * K := by
      apply (abs_add_le ..).trans; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]
      linarith [hch i s(j, j), hch i s(0, 1)]
    calc _ ≤ (1 - 1 / (n : ℝ)) * (3 * K) + (3 * K) / n := by gcongr; exact hpd i j
      _ = _ := by ring

private noncomputable def envelope (a : ℝ) (k n : ℕ) := ∏ j ∈ Ico k n, (1 + a / j)

private lemma weight_of_le (q : Q) {k n : ℕ} (hn : n ≤ k) : fluctuationWeight q k n = 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [fluctuationWeight, show ¬ k ≤ n by omega]

private lemma weight_box {q : Q} (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {x : Vec} {K : ℝ} (hK : 0 ≤ K) (hx : InBox x K) :
    InBox (fluctuationWeight q k n *ᵥ x) (envelope (max (leafExponent q) 0) k n * K) := by
  induction n, hkn using Nat.le_induction with
  | base => simpa [weight_of_le q le_rfl, envelope] using hx
  | succ n hkn ih =>
    obtain ⟨habs, hb⟩ := row_bounds hq hs
    have he : 0 ≤ envelope (max (leafExponent q) 0) k n := by unfold envelope; positivity
    have h := box_step habs hb (hk.trans hkn) (mul_nonneg he hK) ih
    rw [fluctuationWeight, ite_eq_left hkn, ← Matrix.mulVec_mulVec]
    simpa only [envelope, prod_Ico_succ_top hkn, mul_assoc, mul_left_comm, mul_comm] using h

private lemma harmonic_range (n : ℕ) :
    (∑ j ∈ range (n + 1), (j : ℝ)⁻¹) = harmonic n := by
  rw [sum_range_succ']; simp [harmonic]

private lemma envelope_le {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    envelope a k n ≤ Real.exp a * ((n : ℝ) / k) ^ a := by
  have hn : 0 < n := hk.trans_le hkn
  have hi : (∑ j ∈ Ico k n, (j : ℝ)⁻¹) ≤ 1 + Real.log n - Real.log k := by
    rw [sum_Ico_eq_sub _ hkn]
    have ht := harmonic_range n
    rw [sum_range_succ] at ht
    have hu := harmonic_le_one_add_log n
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [harmonic_range]
    linarith [log_add_one_le_harmonic b, inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)]
  calc envelope a k n ≤ ∏ j ∈ Ico k n, Real.exp (a / j) :=
      prod_le_prod₀ (fun j _ => by positivity)
        (fun j _ => by simpa [add_comm] using Real.add_one_le_exp (a / j))
    _ = Real.exp (a * (∑ j ∈ Ico k n, (j : ℝ)⁻¹)) := by rw [← Real.exp_sum, Finset.mul_sum]; rfl
    _ ≤ Real.exp (a * (1 + Real.log n - Real.log k)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi ha)
    _ = Real.exp a * ((n : ℝ) / k) ^ a := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) (by positivity),
        ← Real.exp_add]
      congr 1; ring

/-- Each entry of the full drift propagator from size `k ≥ 2` to `n ≥ k` is at most
`3 exp(a) (n/k)^a` in absolute value, where `a = max ρ 0` and `ρ` is the leaf exponent. -/
public theorem fluctuationWeight_entry_bound (q : Fin 2 → Sym2 (Fin 2) → ℝ)
    (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (i j : FluctuationIndex) :
    |fluctuationWeight q k n i j| ≤
      3 * Real.exp (max (leafExponent q) 0) * ((n : ℝ) / k) ^ max (leafExponent q) 0 := by
  have hbox : InBox (Pi.single j 1) 1 := by
    intro t
    have hw : 1 ≤ width t := by rcases t with _ | (_ | _) <;> norm_num [width]
    by_cases h : t = j
    · subst t; simpa using hw
    · simpa [Pi.single_apply, h] using zero_le_one.trans hw
  have h := weight_box hq hs hk hkn (by norm_num : (0 : ℝ) ≤ 1) hbox i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, mul_one] at h
  have ha : 0 ≤ max (leafExponent q) 0 := le_max_right ..
  have hw : width i ≤ 3 := by rcases i with _ | (_ | _) <;> norm_num [width]
  have he := envelope_le (by omega : 0 < k) hkn ha
  have hn : 0 ≤ envelope (max (leafExponent q) 0) k n := by unfold envelope; positivity
  exact h.trans ((mul_le_mul hw he hn (by norm_num)).trans_eq (mul_assoc ..).symm)

private lemma uniform_envelope {q : Q} (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (i j : Ix) :
    |fluctuationWeight q k n i j| ≤
      3 * Real.exp (max (leafExponent q) 0) * (n : ℝ) ^ max (leafExponent q) 0 := by
  apply (fluctuationWeight_entry_bound q hq hs hk hkn i j).trans
  gcongr
  exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ k by omega))

/-- Throughout the subcritical regime the full matrix weights divided by `√n` vanish uniformly
in the injection time and both coordinates. -/
public theorem subcritical_weights_vanish (q : Fin 2 → Sym2 (Fin 2) → ℝ)
    (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1) (hρ : leafExponent q < 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k, 2 ≤ k → k ≤ n → ∀ i j,
      |fluctuationWeight q k n i j| / Real.sqrt n < ε := by
  let a := max (leafExponent q) 0
  have ha : a < 1 / 2 := max_lt hρ (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ht.const_mul (3 * Real.exp a); rw [mul_zero] at h
  intro ε hε
  filter_upwards [h.eventually_lt_const hε, eventually_gt_atTop 0] with n hεn hn k hk hkn i j
  apply (div_le_div_of_nonneg_right (uniform_envelope hq hs hk hkn i j)
    (Real.sqrt_nonneg _)).trans_lt
  change 3 * Real.exp a * (n : ℝ)^a / Real.sqrt n < ε
  rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub (by positivity),
    show a - 1 / 2 = -(1 / 2 - a) by ring]
  exact hεn

/-- At the critical leaf exponent the weights divided by `√(n log n)` vanish uniformly in the
injection time and both coordinates. -/
public theorem critical_weights_vanish (q : Fin 2 → Sym2 (Fin 2) → ℝ)
    (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1) (hρ : leafExponent q = 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k, 2 ≤ k → k ≤ n → ∀ i j,
      |fluctuationWeight q k n i j| / Real.sqrt (n * Real.log n) < ε := by
  have ht := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := ht.const_div_atTop (3 * Real.exp (1 / 2))
  intro ε hε
  filter_upwards [h.eventually_lt_const hε, eventually_gt_atTop 0] with n hεn hn k hk hkn i j
  apply (div_le_div_of_nonneg_right (uniform_envelope hq hs hk hkn i j)
    (Real.sqrt_nonneg _)).trans_lt
  rw [hρ, max_eq_left (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [mul_comm (Real.sqrt n) (Real.sqrt (Real.log n)),
    mul_div_mul_right _ _ (by positivity : Real.sqrt n ≠ 0)]
  exact hεn


private lemma harmonic_tail_div (N : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => ∑ k ∈ range n, c / ((k + N : ℕ) + 1 : ℝ)) atTop atTop := by
  let H (n : ℕ) := ∑ k ∈ range n, 1 / ((k : ℝ) + 1)
  have h : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have ht := (tendsto_atTop_add_const_right _ (-(H N))
    (h.comp (tendsto_add_atTop_nat N))).const_mul_atTop hc
  apply ht.congr; intro n
  change c * (H (n + N) + -H N) = _
  rw [Nat.add_comm n N]; dsimp [H]
  rw [sum_range_add, add_right_comm, add_neg_cancel, zero_add, mul_sum]
  simp [div_eq_mul_inv, Nat.add_comm N]

private lemma deterministic_average {u gain rhs : ℕ → ℝ} {γ β : ℝ} (hγ : 0 < γ)
    (hg : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * gain n) atTop (𝓝 γ))
    (hb : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * rhs n) atTop (𝓝 β))
    (hu : ∀ᶠ n in atTop, u (n + 1) = (1 - gain n) * u n + rhs n) :
    Tendsto u atTop (𝓝 (β / γ)) := by
  have hab : Tendsto (fun n => rhs n / gain n) atTop (𝓝 (β / γ)) := by
    apply (hb.div hg hγ.ne').congr; intro n
    exact mul_div_mul_left _ _ (by positivity : (n : ℝ) + 1 ≠ 0)
  have hge := hg.eventually_const_lt (show γ / 2 < γ by linarith)
  have hle := hg.eventually_lt_const (show γ < γ + 1 by linarith)
  have hn : ∀ᶠ n : ℕ in atTop, γ + 1 ≤ (n : ℝ) + 1 :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hge.and (hle.and (hn.and hu)))
  let a (t : ℕ) := gain (t + N)
  have hlow (t : ℕ) : (γ / 2) / ((t + N : ℕ) + 1 : ℝ) < a t := by
    apply (div_lt_iff₀ (by positivity)).2
    simpa [a, mul_comm] using (hN _ (Nat.le_add_left N t)).1
  have ha (t) : a t ∈ Set.Icc (0 : ℝ) 1 := by
    have ht := (hN _ (Nat.le_add_left N t)).2
    constructor
    · exact (show 0 ≤ (γ / 2) / ((t + N : ℕ) + 1 : ℝ) by positivity).trans (hlow t).le
    · apply le_of_mul_le_mul_left (a := (↑(t + N):ℝ) + 1)
        (by simpa [a] using ht.1.le.trans ht.2.1) (by positivity)
  have hdiv := tendsto_atTop_mono (fun n => sum_le_sum (fun k _ => (hlow k).le))
    (harmonic_tail_div N (half_pos hγ))
  let z (t : ℕ) := rhs (t + N) / a t - β / γ
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa only [z, a, Function.comp_def, sub_self] using
      (hab.comp (tendsto_add_atTop_nat N)).sub_const (β / γ)
  let x (t : ℕ) := u (t + N) - β / γ
  have hx (t) : x (t + 1) = (1 - a t) * x t + a t * z t := by
    have hnz : a t ≠ 0 :=
      ne_of_gt ((by positivity : 0 < (γ / 2) / ((t + N : ℕ) + 1 : ℝ)).trans (hlow t))
    dsimp only [x, z]
    rw [show t + 1 + N = (t + N) + 1 by omega, (hN _ (Nat.le_add_left N t)).2.2.2]
    change (1 - a t) * _ + _ - _ = _
    field_simp [hnz]; ring
  have h := (MetaMathlibExt.tendsto_zero_of_averaging ha hdiv hz hx).add_const (β / γ)
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa [x] using h

private lemma scaled_pair_limit {x z H : ℕ → ℝ} {a b κ c : ℝ}
    (hH : ∀ᶠ n in atTop, 0 < H n) (hR : Tendsto (fun n => H n / H (n + 1)) atTop (𝓝 1))
    (hκ : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - H n / H (n + 1))) atTop (𝓝 κ))
    (hz : Tendsto (fun n => z n / H n) atTop (𝓝 c)) (hγ : 0 < 1 - a - b + κ)
    (hx : ∀ᶠ n : ℕ in atTop, x (n + 1) = (1 + a / n) * (1 + b / n) * x n + z n) :
    Tendsto (fun n : ℕ => x n / ((n : ℝ) * H n)) atTop (𝓝 (c / (1 - a - b + κ))) := by
  let p (n : ℕ) := ((n : ℝ) / (n + 1)) * (1 + a / n) * (1 + b / n)
  let g (n : ℕ) := 1 - p n * (H n / H (n + 1))
  let w (n : ℕ) := z n / (((n : ℝ) + 1) * H (n + 1))
  apply deterministic_average (gain := g) (rhs := w) hγ
  · have hab := tendsto_const_div_atTop_nhds_zero_nat (a * b)
    have ha := ((tendsto_const_nhds (x := 1 - a - b)).sub hab).mul hR
    have h := ha.add hκ; rw [sub_zero, mul_one] at h
    apply h.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [g, p]
    field_simp [show (n : ℝ) ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]; ring
  · have h := hz.mul hR; rw [mul_one] at h
    apply h.congr'; filter_upwards [hH] with n hn
    dsimp [w]; field_simp [hn.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
  · filter_upwards [hx, hH, eventually_gt_atTop 0] with n hn hHn hn0
    dsimp [g, p, w]; rw [hn, Nat.cast_succ]
    field_simp [hHn.ne', show (n : ℝ) ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]; ring

private abbrev harm (n : ℕ) : ℝ := harmonic n

private lemma harm_infty : Tendsto harm atTop atTop := by
  apply tendsto_atTop_mono (fun n => log_add_one_le_harmonic n)
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

private lemma harm_ratio : Tendsto (fun n => harm n / harm (n + 1)) atTop (𝓝 1) := by
  have h := harm_infty.comp (tendsto_add_atTop_nat 1)
  have hr := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop (𝕜 := ℝ)
  have h' := hr.div_atTop h
  have h'' := (tendsto_const_nhds (x := 1)).sub h'; rw [sub_zero] at h''
  apply h''.congr; intro n
  change 1 - ((n + 1 : ℕ):ℝ)⁻¹ / harm (n + 1) = harm n / harm (n + 1)
  have hp : 0 < harm (n + 1) := by exact_mod_cast harmonic_pos (Nat.succ_ne_zero n)
  field_simp [hp.ne']; simp [harm, harmonic_succ]; field_simp; ring

private lemma harm_ratio_rate :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - harm n / harm (n + 1))) atTop (𝓝 0) := by
  apply ((harm_infty.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop).congr; intro n
  have hp : 0 < harm (n + 1) := by exact_mod_cast harmonic_pos (Nat.succ_ne_zero n)
  change (harm (n + 1))⁻¹ = _
  field_simp [hp.ne']; simp [harm, harmonic_succ]; field_simp

private lemma crit_pair_limit {x v : ℕ → ℝ} {c : ℝ} (hv : Tendsto v atTop (𝓝 c))
    (hx : ∀ᶠ n : ℕ in atTop, x (n + 1) = (1 + (1 / 2 : ℝ) / n) ^ 2 * x n + v n) :
    Tendsto (fun n : ℕ => x n / ((n : ℝ) * harm n)) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ => x n / ((n : ℝ) * n)) atTop (𝓝 0) := by
    have hR : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ):ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := 1)).sub
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop (𝕜 := ℝ))
      rw [sub_zero] at h; apply h.congr; intro n
      change 1 - ((n + 1 : ℕ):ℝ)⁻¹ = (n : ℝ) / ((n + 1 : ℕ):ℝ)
      push_cast; field_simp; ring
    have hκ :
        Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - (n : ℝ) / ((n + 1 : ℕ):ℝ))) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr; intro n; push_cast; field_simp; ring
    have h := scaled_pair_limit (a := 1 / 2) (b := 1 / 2) (H := fun n => (n : ℝ))
      (eventually_gt_atTop 0 |>.mono fun n hn => Nat.cast_pos.mpr hn) hR hκ
      (hv.div_atTop tendsto_natCast_atTop_atTop) (by norm_num) (by simpa only [sq] using hx)
    simpa using h
  change Tendsto (fun n : ℕ => x n / ((n : ℝ) * harm n)) _ _
  simp_rw [← div_div]
  apply MetaMathlibExt.stolz_cesaro (strictMono_nat_of_lt_succ fun n => ?_) harm_infty
  · have h := hv.add (ht.const_mul (1 / 4)); rw [mul_zero, add_zero] at h
    apply h.congr'; filter_upwards [hx, eventually_gt_atTop 0] with n hn hpos
    simp only [harm, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      add_sub_cancel_left, hn, Nat.cast_succ]
    field_simp [show (n : ℝ) ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]; ring
  · simp only [harm, Rat.cast_lt, harmonic_succ, Nat.cast_add, Nat.cast_one,
      lt_add_iff_pos_right, inv_pos]; positivity

private def depth : Ix → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

private def diagCoef (q : Q) : Ix → ℝ
  | none => leafExponent q
  | some (.inl _) => -2
  | some (.inr _) => -1

private def lo (i : Ix) : Finset Ix := univ.filter (fun h => depth h < depth i)

private noncomputable def lowSum (q : Q) (i : Ix) (x : Vec) :=
  ∑ h ∈ lo i, typedDriftMatrix q i h * x h

private lemma row_decomp (q : Q) (i j : Ix) : typedDriftMatrix q i j =
    (if j = i then diagCoef q i else 0) +
    (if j ∈ lo i then typedDriftMatrix q i j else 0) := by
  rcases i with _ | (i | i) <;> rcases j with _ | (j | j) <;>
    simp [typedDriftMatrix, diagCoef, lo, depth, Pi.single_apply]

private lemma row_step (q : Q) (n : ℕ) (i : Ix) (x : Vec) :
    (((1 + (n : ℝ)⁻¹ • typedDriftMatrix q : Mat) *ᵥ x) i) =
      (1 + diagCoef q i / n) * x i + lowSum q i x / n := by
  have h := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ =>
    congrArg (· * x j) (row_decomp q i j))
  have had : (typedDriftMatrix q *ᵥ x) i = diagCoef q i * x i + lowSum q i x := by
    change (∑ j, typedDriftMatrix q i j * x j) = _
    rw [h]; simp [add_mul, ite_mul, Finset.sum_add_distrib, lowSum]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  change x i + (n : ℝ)⁻¹ * ((typedDriftMatrix q *ᵥ x) i) = _
  rw [had]; ring

private lemma low_add (q : Q) (i : Ix) (x y : Vec) :
    lowSum q i (fun t => x t + y t) = lowSum q i x + lowSum q i y := by
  simp [lowSum, mul_add, Finset.sum_add_distrib]

private lemma low_mul (q : Q) (i : Ix) (c : ℝ) (x : Vec) :
    lowSum q i (fun t => c * x t) = c * lowSum q i x := by
  simp only [lowSum, Finset.mul_sum]; congr 1; ext t; ring

private lemma low_div (q : Q) (i : Ix) (c : ℝ) (x : Vec) :
    lowSum q i (fun t => x t / c) = lowSum q i x / c := by simp only [div_eq_inv_mul, low_mul]

private noncomputable def covSum (q : Q) (v : ℕ → Mat) (n : ℕ) : Mat :=
  ∑ k ∈ Ico 2 n, fluctuationWeight q (k + 1) n * v k * (fluctuationWeight q (k + 1) n)ᵀ

private lemma covSum_succ (q : Q) (v : ℕ → Mat) {n : ℕ} (hn : 2 ≤ n) :
    covSum q v (n + 1) = (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) * covSum q v n *
      (1 + (n : ℝ)⁻¹ • typedDriftMatrix q)ᵀ + v n := by
  unfold covSum
  rw [sum_Ico_succ_top hn, weight_of_le q le_rfl, Matrix.transpose_one, one_mul, mul_one,
    Finset.mul_sum, Finset.sum_mul]
  congr 1; apply sum_congr rfl; intro k hk
  rw [fluctuationWeight, ite_eq_left (show k + 1 ≤ n from (Finset.mem_Ico.mp hk).2),
    Matrix.transpose_mul]
  simp only [mul_assoc]

private noncomputable def extra (q : Q) (n : ℕ) (s v : Mat) (i j : Ix) :=
    (1 + diagCoef q i / n) * lowSum q j (fun h => s i h) / n +
    (1 + diagCoef q j / n) * lowSum q i (fun h => s h j) / n +
    lowSum q i (fun t => lowSum q j (fun h => s t h)) / n^2 + v i j

private lemma cov_entry_step (q : Q) (n : ℕ) (s v : Mat) (i j : Ix) :
    (((1 + (n : ℝ)⁻¹ • typedDriftMatrix q) * s *
      (1 + (n : ℝ)⁻¹ • typedDriftMatrix q)ᵀ + v : Mat) i j) =
    (1 + diagCoef q i / n) * (1 + diagCoef q j / n) * s i j + extra q n s v i j := by
  let A := (1 + (n : ℝ)⁻¹ • typedDriftMatrix q : Mat)
  have he : (A * s * Aᵀ) i j = (A *ᵥ (fun t => (A *ᵥ (fun h => s t h)) j)) i := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    change (∑ k, A i k * (s * Aᵀ) k j) = ∑ k, A i k * (∑ h, A j h * s k h)
    apply sum_congr rfl; intro k _; rw [Matrix.mul_apply]
    change _ * (∑ h, s k h * A j h) = _ * (∑ h, A j h * s k h)
    congr 1; apply sum_congr rfl; intro h _; exact mul_comm ..
  change (A * s * Aᵀ) i j + v i j = _
  rw [he]
  dsimp only [A]
  simp_rw [row_step]
  rw [low_add, low_mul, low_div]; dsimp [extra]; ring

private lemma extra_div (q : Q) (n : ℕ) (H : ℝ) (s v : Mat) (i j : Ix) :
    extra q n s v i j / H =
    (1 + diagCoef q i / n) * lowSum q j (fun t => s i t / ((n : ℝ) * H)) +
      (1 + diagCoef q j / n) * lowSum q i (fun t => s t j / ((n : ℝ) * H)) +
      lowSum q i (fun t => lowSum q j (fun u => s t u / ((n : ℝ) * H))) / n + v i j / H := by
  simp_rw [low_div]
  dsimp [extra]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma low_limit (q : Q) (i : Ix) (x : ℕ → Vec) (v : Vec)
    (hx : ∀ k ∈ lo i, Tendsto (fun n => x n k) atTop (𝓝 (v k))) :
    Tendsto (fun n => lowSum q i (x n)) atTop (𝓝 (lowSum q i v)) :=
  tendsto_finsetSum _ (fun k hk => (hx k hk).const_mul _)

private lemma deterministic_covariance (q : Q) (M : Mat) (H : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 < H n)
    (hH : Tendsto (fun n => H n / H (n + 1)) atTop (𝓝 1))
    (hrate : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - H n / H (n + 1))) atTop (𝓝 0))
    {hlim : ℝ} (hinv : Tendsto (fun n => (H n)⁻¹) atTop (𝓝 hlim))
    (hspec : ∀ i j, 0 < 1 - diagCoef q i - diagCoef q j ∨
      (i = none ∧ j = none ∧ leafExponent q = 1 / 2 ∧ H = harm)) :
    ∃ S : Mat, ∀ V : ℕ → Mat, (∀ i j, Tendsto (fun n => V n i j) atTop (𝓝 (M i j))) →
      ∀ i j, Tendsto (fun n : ℕ => covSum q V n i j / ((n : ℝ) * H n)) atTop (𝓝 (S i j)) := by
  classical
  let P (i j : Ix) (L : ℝ) := ∀ V : ℕ → Mat, (∀ t u, Tendsto (fun n => V n t u) atTop (𝓝 (M t u))) →
      Tendsto (fun n : ℕ => covSum q V n i j / ((n : ℝ) * H n)) atTop (𝓝 L)
  have go (m : ℕ) : ∀ i j, depth i + depth j = m → ∃ L, P i j L := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i j hij
      let L (t u : Ix) := if h : depth t + depth u < m then (ih _ h t u rfl).choose else 0
      have hL {t u : Ix} (h : depth t + depth u < m) : P t u (L t u) := by
        simpa only [L, dite_eq_left h] using (ih _ h t u rfl).choose_spec
      rcases hspec i j with hstable | ⟨rfl, rfl, hρ, rfl⟩
      · let b := lowSum q j (L i) + lowSum q i (fun t => L t j) + M i j * hlim
        refine ⟨b / (1 - diagCoef q i - diagCoef q j + 0), ?_⟩
        intro V hV
        let S := covSum q V
        let U (n : ℕ) (i j : Ix) := S n i j / ((n : ℝ) * H n)
        have hi (t) (ht : t ∈ lo i) := (Finset.mem_filter.mp ht).2
        have hj (u) (hu : u ∈ lo j) := (Finset.mem_filter.mp hu).2
        have u₁ : Tendsto (fun n => lowSum q j (U n i)) atTop (𝓝 (lowSum q j (L i))) :=
          low_limit _ _ _ _ (fun t ht => hL (by have := hj t ht; omega) V hV)
        have u₂ : Tendsto (fun n => lowSum q i (fun t => U n t j)) atTop
            (𝓝 (lowSum q i (fun t => L t j))) :=
          low_limit _ _ _ _ (fun t ht => hL (by have := hi t ht; omega) V hV)
        have u₃ : Tendsto (fun n => lowSum q i (fun t => lowSum q j (U n t))) atTop
            (𝓝 (lowSum q i (fun t => lowSum q j (L t)))) := by
          apply low_limit; intro t ht
          exact low_limit _ _ _ _ fun u hu => hL (by have := hi t ht; have := hj u hu; omega) V hV
        have ha (i : Ix) : Tendsto (fun n : ℕ => 1 + diagCoef q i / n) atTop (𝓝 1) := by
          simpa using (tendsto_const_div_atTop_nhds_zero_nat (diagCoef q i)).const_add 1
        have hforcing := (((ha i).mul u₁).add ((ha j).mul u₂)).add
          (u₃.div_atTop tendsto_natCast_atTop_atTop)
        have hforcing' := hforcing.add ((hV i j).mul hinv)
        refine scaled_pair_limit (x := fun n => S n i j) (z := fun n => extra q n (S n) (V n) i j)
          hpos hH hrate ?_ (by simpa using hstable) ?_
        · simp_rw [extra_div]
          simpa only [U, b, div_eq_mul_inv, one_mul, add_zero] using hforcing'
        · filter_upwards [eventually_ge_atTop 2] with n hn
          dsimp only [S]; rw [covSum_succ q V hn, cov_entry_step]
      · refine ⟨M none none, ?_⟩; intro V hV
        apply crit_pair_limit (hV none none)
        filter_upwards [eventually_ge_atTop 2] with n hn
        rw [covSum_succ q V hn, cov_entry_step]
        simp [extra, diagCoef, lo, depth, lowSum, hρ, sq]
  choose S hS using (fun i j => go _ i j rfl)
  exact ⟨Matrix.of S, fun V hV i j => hS i j V hV⟩

/-- In the subcritical regime, transporting any entrywise convergent sequence of innovation
covariances and dividing by `n` gives a limit depending only on the limiting matrix. -/
public theorem subcritical_covariance_transport (q : Fin 2 → Sym2 (Fin 2) → ℝ)
    (hρ : leafExponent q < 1 / 2) (M : Matrix FluctuationIndex FluctuationIndex ℝ) :
    ∃ S : Matrix FluctuationIndex FluctuationIndex ℝ,
      ∀ V : ℕ → Matrix FluctuationIndex FluctuationIndex ℝ,
      (∀ i j, Tendsto (fun n => V n i j) atTop (𝓝 (M i j))) → ∀ i j,
      Tendsto (fun n : ℕ => (∑ k ∈ Ico 2 n, fluctuationWeight q (k + 1) n * V k *
        (fluctuationWeight q (k + 1) n)ᵀ) i j / n) atTop (𝓝 (S i j)) := by
  have h := deterministic_covariance q M (fun _ => 1) (by simp) (by simp) (by simp)
    (hlim := 1) (by simp) (fun i j => Or.inl (by
    rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;> dsimp [diagCoef] <;> linarith))
  simpa only [covSum, mul_one] using h

/-- At the critical leaf exponent the corresponding normalization is `n log n`, and once again
the limit of the transported covariance depends only on the limiting innovation covariance. -/
public theorem critical_covariance_transport (q : Fin 2 → Sym2 (Fin 2) → ℝ)
    (hρ : leafExponent q = 1 / 2) (M : Matrix FluctuationIndex FluctuationIndex ℝ) :
    ∃ S : Matrix FluctuationIndex FluctuationIndex ℝ,
      ∀ V : ℕ → Matrix FluctuationIndex FluctuationIndex ℝ,
      (∀ i j, Tendsto (fun n => V n i j) atTop (𝓝 (M i j))) → ∀ i j,
      Tendsto (fun n : ℕ => (∑ k ∈ Ico 2 n, fluctuationWeight q (k + 1) n * V k *
        (fluctuationWeight q (k + 1) n)ᵀ) i j / (n * Real.log n)) atTop (𝓝 (S i j)) := by
  obtain ⟨S, hS⟩ := deterministic_covariance q M harm (harm_infty.eventually_gt_atTop 0)
    harm_ratio harm_ratio_rate harm_infty.inv_tendsto_atTop (by
    intro i j; rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;>
      first | exact Or.inr ⟨rfl, rfl, hρ, rfl⟩ | (left; norm_num [diagCoef, hρ]))
  refine ⟨S, fun V hV i j => ?_⟩
  have hlog : Tendsto (fun n : ℕ => harm n / Real.log n) atTop (𝓝 1) := by
    simpa only [StatMech.OSSS.LogCesaroLimit.harmonicReal_eq] using
      StatMech.OSSS.LogCesaroLimit.harmonicReal_div_log_tendsto_one
  have ht := (hS V hV i j).mul hlog; rw [mul_one] at ht
  apply ht.congr'; filter_upwards [harm_infty.eventually_gt_atTop 0] with n hn
  change covSum q V n i j / ((n : ℝ) * harm n) * (harm n / Real.log n) =
    covSum q V n i j / ((n : ℝ) * Real.log n)
  field_simp [hn.ne']

end WantedExt.Biology.TypedCherryStrongLawWanted
