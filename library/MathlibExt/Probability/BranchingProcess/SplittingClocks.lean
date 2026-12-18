/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A plane splitting tree on a finite time interval

Each binary address has two independent unit exponential hazard budgets. At a birth the old
branch continues on the left with its original birth time, while a new branch starts on the
right at age zero. Running the competing clocks again on the continuing branch uses the
memorylessness of an exponential budget. Only paths reaching the observation time are kept.
See A. Lambert, arXiv:1710.02220v1, pp. 2–4 (properties (⋆) and Figure 1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExt.Probability.ReducedSplitting

/-- An optional list of consecutive-tip depths in left-to-right order. `none` denotes extinction;
`some xs` encodes `xs.length + 1` tips, so `some []` is the surviving singleton. The type
itself imposes no height bound on the list entries.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 2–4, plane order and Figure 1 (depth encoding). -/
abbrev DepthTree := Option (List ℝ)

/-- Join the mother's left subtree to the daughter's right subtree at depth `h`. Two surviving
lists `l,r` give `some (l ++ [h] ++ r)`; a missing subtree is omitted, and two missing
subtrees give `none`. This is the same ordered-list operation as `joinGenealogies` in
`WantedExt.Biology.CriticalBirthDeathSampleWanted`, not an identification of their tree laws.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 2–4, plane order and Figure 1 (depth encoding). -/
def graft (h : ℝ) : DepthTree → DepthTree → DepthTree
  | none, r => r
  | l, none => l
  | some l, some r => some (l ++ h :: r)

/-- For a real hazard `r` and budget `e`, take the infimum of the times `v ∈ [s,T]` with
`e ≤ ∫_s^v r(z) dz`. If there are none, return `T+1` (no ring by the horizon). For a
nonnegative integrable hazard on `[s,T]` the cumulative hazard is continuous, so a
nonempty hitting set contains its first time. -/
noncomputable def clock (r : ℝ → ℝ) (s T e : ℝ) : ℝ := by
  classical
  let hits := {u ∈ Icc s T | e ≤ ∫ z in s..u, r z}
  exact if hits.Nonempty then sInf hits else T + 1

/-- A clock configuration is a function `u : (ℕ × Bool) → ℝ`: `u(v,false)` is the birth
budget and `u(v,true)` the death budget at binary address `v`. The root is `0`; after a
split the continuing mother is at `2v+1` and the new daughter at `2v+2`. The type is just
a coordinate space; independence and the budget distributions come from `clockLaw`. -/
abbrev Clocks := (ℕ × Bool) → ℝ

/-- The product probability law of i.i.d. rate-one exponential budgets indexed by
`(v,flag) ∈ ℕ × Bool`: `false` selects the birth budget, `true` the death budget. Each
coordinate has tail `P(E>e) = exp(−e)` for `e ≥ 0`. Rates of splitting and death enter
through the integrated hazards, not through the distribution of these budgets.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 2, properties (⋆), and p. 5, equation (2) (hazard model;
exponential-budget realization here). -/
noncomputable def clockLaw : Measure Clocks :=
  Measure.infinitePi (fun _ : ℕ × Bool => expMeasure 1)

instance : IsProbabilityMeasure clockLaw := by
  have := isProbabilityMeasure_expMeasure (r := 1) (by norm_num)
  unfold clockLaw
  infer_instance

/-- Explore the plane tree from binary address `v`, birth time `b` and current time `s`, up to
horizon `T`. Fuel zero returns `none` (unexplored, not a surviving tip). With fuel `d+1`,
let `t` be the birth clock for rate `birth(y)` and budget `u(v,false)`, and `z` the death
clock for `μ(y,y−b)` and budget `u(v,true)`, both started at `s`.

If `T ≤ min(t,z)`, return `some []`: even a ring exactly at `T` leaves a tip. Otherwise,
if `t < z`, explore with fuel `d` from time `t` on the left at `2v+1` (mother, birth time
`b`) and on the right at `2v+2` (daughter, birth time `t`). Graft their surviving lists
at depth `T−t`. In every other case return `none`, including a pre-horizon tie.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 2–4, properties (⋆) and Figure 1 (model and orientation, not the fuel
convention). -/
noncomputable def explore (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ) (u : Clocks) :
    ℕ → ℕ → ℝ → ℝ → DepthTree
  | 0, _, _, _ => none
  | d + 1, v, b, s =>
      let t := clock birth s T (u (v, false))
      let z := clock (fun y => μ y (y - b)) s T (u (v, true))
      if T ≤ min t z then some []
      else if t < z then graft (T - t)
        (explore birth μ T u d (2 * v + 1) b t)
        (explore birth μ T u d (2 * v + 2) t t)
      else none

/-- Starting with one root at address `0` and birth and current times both zero, take the
eventual value of `explore birth μ T u d 0 0 0` as the fuel `d` increases. If no value
is eventually constant, return `none`. This definition does not assume stabilization.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 2–4, properties (⋆) and Figure 1 (model and orientation, not the fuel
convention). -/
noncomputable def reducedTree (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ) (u : Clocks) : DepthTree := by
  classical
  exact if h : ∃ g, ∃ D, ∀ d ≥ D, explore birth μ T u d 0 0 0 = g then h.choose else none

/-- A stabilized exploration determines the reduced tree, independently of the chosen cutoff. -/
theorem reducedTree_eq {birth : ℝ → ℝ} {μ : ℝ → ℝ → ℝ} {T : ℝ} {u : Clocks} {g : DepthTree}
    (D : ℕ) (h : ∀ d ≥ D, explore birth μ T u d 0 0 0 = g) : reducedTree birth μ T u = g := by
  classical
  have he : ∃ g, ∃ D, ∀ d ≥ D, explore birth μ T u d 0 0 0 = g := ⟨g, D, h⟩
  obtain ⟨D', h'⟩ := he.choose_spec
  simpa [reducedTree, he] using
    (h' (max D D') (le_max_right ..)).symm.trans (h (max D D') (le_max_left ..))

/-- With zero rate and `e > 0`, the cumulative hazard never reaches `e`, so for any real
`s,T` the clock returns its no-ring value `T+1`. -/
theorem clock_zero {s T e : ℝ} (he : 0 < e) : clock (fun _ => 0) s T e = T + 1 := by
  simp [clock, not_le.mpr he]

/-- For unit rate, if `0 ≤ e` and `s+e ≤ T` then the first time with cumulative hazard at
least `e` is `s+e`. This includes `e = 0` (ring at the start) and `s+e = T`. -/
theorem clock_one {s T e : ℝ} (he : 0 ≤ e) (hT : s + e ≤ T) :
    clock (fun _ => 1) s T e = s + e := by
  have h : {u ∈ Icc s T | e ≤ ∫ _ in s..u, (1 : ℝ)} = Icc (s + e) T := by
    ext u
    simp only [mem_ofPred_eq, mem_Icc, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    constructor
    · rintro ⟨⟨_, hu⟩, h⟩
      exact ⟨by linarith, hu⟩
    · rintro ⟨h, hu⟩
      exact ⟨⟨by linarith, hu⟩, by linarith⟩
  unfold clock
  dsimp only
  rw [h, ite_eq_left (nonempty_Icc.mpr hT), csInf_Icc hT]

/-- For unit rate, if `T < s+e` then `clock (fun _ => 1) s T e = T+1`: no point of `[s,T]`
accumulates the budget `e`. -/
theorem clock_one_miss {s T e : ℝ} (h : T < s + e) : clock (fun _ => 1) s T e = T + 1 := by
  have hm : ¬ {u ∈ Icc s T | e ≤ ∫ _ in s..u, (1 : ℝ)}.Nonempty := by
    rintro ⟨u, ⟨_, hu⟩, he⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at he
    linarith
  unfold clock
  dsimp only
  rw [ite_eq_right hm]

/-- With neither births nor deaths, positive root budgets give exactly one surviving tip,
not extinction. No assumption on any descendant's budgets is necessary. -/
theorem reducedTree_zero_rates (T : ℝ) (u : Clocks) (hb : 0 < u (0, false))
    (hd : 0 < u (0, true)) : reducedTree (fun _ => 0) (fun _ _ => 0) T u = some [] := by
  apply reducedTree_eq 1
  intro d hd'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp [explore, clock_zero hb, clock_zero hd]

private theorem clockBudget_ae_pos (p : ℕ × Bool) : ∀ᵐ u ∂clockLaw, 0 < u p := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have h : (expMeasure 1).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
    norm_num
  rw [ae_iff]
  change clockLaw (Function.eval p ⁻¹' {z : ℝ | ¬ 0 < z}) = 0
  simp only [not_lt]
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ × Bool => expMeasure 1) p).measure_preimage
    measurableSet_Iic.nullMeasurableSet).trans ((measureReal_eq_zero_iff).mp h)

/-- For one root, birth rate zero, death rate one, and `T > 0`, the `clockLaw` probability
that `reducedTree` is not `none` equals `exp(−T)`. Almost surely the birth clock never rings
and survival agrees with the root mortality budget exceeding `T`. A mortality ring at `T`
counts as survival in the recursion but has zero probability.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 2, properties (⋆), and p. 5, equation (2) (hazard model;
exponential-budget realization here). -/
theorem survival_zero_birth_unit_death {T : ℝ} (hT : 0 < T) :
    clockLaw.real {u | reducedTree (fun _ => 0) (fun _ _ => 1) T u ≠ none} = Real.exp (-T) := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hproj : MeasurePreserving (Function.eval (0, true)) clockLaw (expMeasure 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ × Bool => expMeasure 1) (0, true)
  have hn : NullSingletonClass (expMeasure 1) := by
    unfold expMeasure gammaMeasure
    infer_instance
  have hne : ∀ᵐ u ∂clockLaw, u (0, true) ≠ T := by
    rw [ae_iff]
    simp only [not_not]
    change clockLaw (Function.eval (0, true) ⁻¹' {T}) = 0
    exact (hproj.measure_preimage (measurableSet_singleton T).nullMeasurableSet).trans
      (measure_singleton T)
  have he : {u | reducedTree (fun _ => 0) (fun _ _ => 1) T u ≠ none} =ᵐ[clockLaw]
      Function.eval (0, true) ⁻¹' Ioi T := by
    filter_upwards [clockBudget_ae_pos (0, false), clockBudget_ae_pos (0, true), hne]
      with u hb hd hnot
    rcases lt_or_gt_of_ne hnot with h | h
    · have hg : reducedTree (fun _ => 0) (fun _ _ => 1) T u = none := by
        apply reducedTree_eq 1
        intro d hD
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        simp [explore, clock_zero hb, clock_one (s := 0) (T := T) hd.le (by simpa using h.le),
          not_le.mpr h, show ¬ T + 1 < u (0, true) by linarith]
      simp [hg, Function.eval, not_lt.mpr h.le]
    · have hg : reducedTree (fun _ => 0) (fun _ _ => 1) T u = some [] := by
        apply reducedTree_eq 1
        intro d hD
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        simp [explore, clock_zero hb, clock_one_miss (s := 0) (T := T) (e := u (0, true))
          (by simpa using h)]
      simp [hg, Function.eval, h]
  rw [measureReal_congr he, hproj.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one]
  simp [hT.le]

/-- The cylinder on the tree side: exactly `k` adjacent depths falling into their respective
sets in the order mother-left, daughter-right. Extinction belongs to no such cylinder.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 2–4, plane order and Figure 1 (depth encoding). -/
def treeRectangle (k : ℕ) (B : ℕ → Set ℝ) : Set DepthTree :=
  {g | ∃ x : Fin k → ℝ, g = some (List.ofFn x) ∧ ∀ i, x i ∈ B i.val}

/-- The tree-side cylinder over all depths is exactly the `k + 1`-tip event.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 2–4, plane order and Figure 1 (depth encoding). -/
theorem mem_treeRectangle_univ (g : DepthTree) (k : ℕ) :
    g ∈ treeRectangle k (fun _ => univ) ↔ ∃ xs, g = some xs ∧ xs.length = k := by
  constructor
  · rintro ⟨x, rfl, _⟩
    exact ⟨List.ofFn x, rfl, List.length_ofFn⟩
  · rintro ⟨xs, rfl, rfl⟩
    exact ⟨xs.get, by simp, fun _ => trivial⟩

end MathlibExt.Probability.ReducedSplitting
