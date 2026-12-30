/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.SmallSubgroups
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Pointwise
import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.HaarAveraging

/-!
# Escape times and local one-parameter subgroups

In a locally compact group without small subgroups fix a compact neighbourhood of `1` that contains
no nontrivial subgroup. The sets of elements whose first `n` powers stay in this neighbourhood
behave like balls of radius `1 / n`: products, conjugates and square roots are controlled. Every
element close to `1` lies on a one-parameter subgroup that stays close to `1` for a long time, a
theorem of A. M. Gleason and H. Yamabe.
-/

public section

open MeasureTheory Filter Topology
open scoped Pointwise

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

/-! ### One-parameter subgroups -/

/-- Continuous one-parameter subgroups. -/
@[ext] structure Line (G : Type) [Group G] [TopologicalSpace G] where
  /-- The underlying function. -/
  fn : ℝ → G
  /-- The function is additive. -/
  add : ∀ x y, fn (x + y) = fn x * fn y
  /-- The function is continuous. -/
  cont : Continuous fn

section Additive
variable {G : Type} [Group G]

private lemma additive_zpow {a : ℝ → G} (ha : ∀ x y, a (x + y) = a x * a y) (n : ℤ) (t : ℝ) :
    a (n * t) = a t ^ n := by
  let f : Multiplicative ℝ →* G := MonoidHom.mk' (fun x => a x.toAdd) fun _ _ => ha _ _
  simpa [f] using map_zpow f (Multiplicative.ofAdd t) n

variable [TopologicalSpace G]

/-- The value at an integral multiple of a time is a power. -/
lemma Line.zpow (a : Line G) (n : ℤ) (t : ℝ) : a.fn (n * t) = a.fn t ^ n := additive_zpow a.add n t

/-- The value at a natural multiple of a time is a power. -/
lemma Line.npow (a : Line G) (n : ℕ) (t : ℝ) : a.fn (n * t) = a.fn t ^ n := by
  simpa using a.zpow n t

/-- The value at a negative time is the inverse. -/
lemma Line.neg (a : Line G) (t : ℝ) : a.fn (-t) = (a.fn t)⁻¹ := by simpa using a.zpow (-1) t

/-- A one-parameter subgroup starts at `1`. -/
lemma Line.zero (a : Line G) : a.fn 0 = 1 := by simpa using a.zpow 0 0

end Additive

/-! ### Escape sets -/

variable (G : Type) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NoSmallSubgroups G]

private lemma exists_window : ∃ K : Set G, IsCompact K ∧ K ∈ 𝓝 1 ∧
    ∀ A : Subgroup G, (A : Set G) ⊆ K → A = ⊥ := by
  obtain ⟨U, hU, hs⟩ := NoSmallSubgroups.exists_nhds (G := G)
  obtain ⟨K, hK, h1, hKU⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hU)
  exact ⟨K, hK, mem_interior_iff_mem_nhds.mp h1,
    fun A hA => hs A (hA.trans (hKU.trans interior_subset))⟩

/-- A fixed compact neighbourhood of `1` without nontrivial subgroups. -/
noncomputable def win : Set G := (exists_window G).choose

/-- The fixed neighbourhood is compact. -/
lemma isCompact_win : IsCompact (win G) := (exists_window G).choose_spec.1

/-- The fixed neighbourhood is a neighbourhood of `1`. -/
lemma win_mem_nhds : win G ∈ 𝓝 (1 : G) := (exists_window G).choose_spec.2.1

variable {G}

/-- An element all of whose powers lie in the fixed neighbourhood is trivial. -/
lemma eq_one_of_zpow_mem_win {x : G} (h : ∀ j : ℤ, x ^ j ∈ win G) : x = 1 := by
  have := (exists_window G).choose_spec.2.2 (Subgroup.zpowers x) (by rintro _ ⟨j, rfl⟩; exact h j)
  simpa [this] using Subgroup.mem_zpowers x

variable (G) in
/-- The elements whose powers with exponents from `-n` to `n` lie in the fixed neighbourhood. -/
@[expose] def scale (n : ℕ) : Set G := {x | ∀ j : ℤ, j.natAbs ≤ n → x ^ j ∈ win G}

/-- The escape sets decrease. -/
lemma scale_anti {n m : ℕ} (h : m ≤ n) : scale G n ⊆ scale G m := fun _ hx j hj => hx j (hj.trans h)

/-- The escape sets are symmetric. -/
lemma inv_mem_scale {n : ℕ} {g : G} (hg : g ∈ scale G n) : g⁻¹ ∈ scale G n := fun j hj => by
  simpa [inv_zpow] using hg (-j) (by simpa)

private lemma zpow_mem_scale {n m : ℕ} {g : G} (hg : g ∈ scale G (n * m)) {i : ℤ}
    (hi : i.natAbs ≤ n) : g ^ i ∈ scale G m := fun j hj => by
  rw [← zpow_mul]
  exact hg _ (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hi hj)

private lemma pow_mem_scale {n m : ℕ} {g : G} (hg : g ∈ scale G (n * m)) {i : ℕ} (hi : i ≤ n) :
    g ^ i ∈ scale G m := by simpa using zpow_mem_scale hg (i := i) (by simpa)

private lemma mem_scale_of_pow {n : ℕ} {g : G} (h : ∀ i ≤ n, g ^ i ∈ win G)
    (h' : ∀ i ≤ n, g⁻¹ ^ i ∈ win G) : g ∈ scale G n := fun j hj => by
  obtain ⟨i, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using h i (by simpa using hj)
  · simpa using h' i (by simpa using hj)

private lemma additive_mem_scale {a : ℝ → G} (ha : ∀ x y, a (x + y) = a x * a y) {R : ℝ}
    (hR : ∀ t : ℝ, |t| ≤ R → a t ∈ win G) {n : ℕ} {t : ℝ} (ht : n * |t| ≤ R) :
    a t ∈ scale G n := fun j hj => by
  rw [← additive_zpow ha]
  apply hR
  rw [abs_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg t)).trans ht

/-- The one-parameter subgroups that lie in the fixed neighbourhood for `|t| ≤ R`. -/
@[expose] def ball (G : Type) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NoSmallSubgroups G] (R : ℝ) : Set (Line G) :=
  {a | ∀ t : ℝ, |t| ≤ R → a.fn t ∈ win G}

/-- If `a ∈ ball G R` and `n * |t| ≤ R`, then `a t` lies in the escape set of index `n`. -/
lemma mem_scale_of_ball {a : Line G} {R : ℝ} (ha : a ∈ ball G R) {n : ℕ} {t : ℝ}
    (ht : n * |t| ≤ R) : a.fn t ∈ scale G n := additive_mem_scale a.add ha ht

private lemma zpow_mem_win_pow {x : G} {n : ℕ} (hx : x ∈ scale G n) (m : ℕ) {j : ℤ}
    (hj : j.natAbs ≤ m * n) : x ^ j ∈ win G ^ m := by
  induction m generalizing j with
  | zero => simp [show j = 0 by omega]
  | succ m ih =>
    rw [Nat.succ_mul] at hj
    obtain ⟨k, hk, hd⟩ : ∃ k : ℤ, k.natAbs ≤ n ∧ (j - k).natAbs ≤ m * n := by
      by_cases hp : (n : ℤ) ≤ j
      · exact ⟨n, by omega, by omega⟩
      by_cases hm : j ≤ -(n : ℤ)
      · exact ⟨-(n : ℤ), by omega, by omega⟩
      exact ⟨j, by omega, by omega⟩
    rw [pow_succ, ← sub_add_cancel j k, zpow_add]
    exact Set.mul_mem_mul (ih hd) (hx k hk)

variable [IsTopologicalGroup G]

/-- The escape sets are neighbourhoods of `1`. -/
lemma scale_mem_nhds (n : ℕ) : scale G n ∈ 𝓝 (1 : G) := by
  have hh (i : ℤ) : ∀ᶠ x in 𝓝 (1 : G), x ^ i ∈ win G :=
    (continuous_id.zpow i).tendsto _ (by simpa using win_mem_nhds G)
  filter_upwards [(Set.finite_Icc (-(n : ℤ)) n).eventually_all.mpr fun i _ => hh i] with x hx j hj
  exact hx j (Set.mem_Icc.mpr (by omega))

/-- The escape sets contain `1`. -/
lemma one_mem_scale (n : ℕ) : (1 : G) ∈ scale G n := mem_of_mem_nhds (scale_mem_nhds n)

variable [T2Space G]

private lemma isClosed_scale (n : ℕ) : IsClosed (scale G n) := by
  have : scale G n = ⋂ j : ℤ, ⋂ _ : j.natAbs ≤ n, (fun x => x ^ j) ⁻¹' win G := by
    ext x; simp [scale]
  rw [this]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isCompact_win G).isClosed.preimage (continuous_zpow j)

private lemma isCompact_scale {n : ℕ} (hn : 1 ≤ n) : IsCompact (scale G n) :=
  (isCompact_win G).of_isClosed_subset (isClosed_scale n) fun x hx => by simpa using hx 1 (by simpa)

/-- Every neighbourhood of `1` contains an escape set. -/
lemma exists_scale_subset {W : Set G} (hW : W ∈ 𝓝 (1 : G)) : ∃ n : ℕ, scale G n ⊆ W := by
  by_contra! hn
  have hne (n : ℕ) : (scale G (n + 1) ∩ (interior W)ᶜ).Nonempty := by
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (hn (n + 1))
    exact ⟨x, hx, fun h => hx' (interior_subset h)⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => scale G (n + 1) ∩ (interior W)ᶜ)
    (fun n => Set.inter_subset_inter_left _ (scale_anti (Nat.le_succ _))) hne
    ((isCompact_scale le_rfl).inter_right isOpen_interior.isClosed_compl)
    fun n => (isClosed_scale _).inter isOpen_interior.isClosed_compl
  rw [Set.mem_iInter] at hx
  have h1 : x = 1 := eq_one_of_zpow_mem_win fun j => (hx j.natAbs).1 j (Nat.le_succ _)
  exact (hx 0).2 (h1.symm ▸ mem_interior_iff_mem_nhds.mpr hW)

/-- Products of `n` elements of the escape set of index `n * k` are small, for a fixed `k`. -/
lemma exists_scale_pow_subset {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, scale G (n * k) ^ n ⊆ V := by
  obtain ⟨U, hU, hsh⟩ := exists_pow_subset hV
  obtain ⟨k, hk⟩ := exists_scale_subset hU
  exact ⟨k + 1, Nat.succ_pos _, fun n => hsh _ n (one_mem_scale _) (fun _ => inv_mem_scale)
    fun g hg i hi => hk (scale_anti (Nat.le_succ _) (pow_mem_scale hg hi))⟩

/-- Multiplying two elements divides escape times by at most a constant. -/
lemma exists_scale_mul_subset : ∃ c : ℕ, 2 ≤ c ∧ ∀ r : ℕ,
    scale G (c * r) * scale G (c * r) ⊆ scale G r := by
  obtain ⟨d, hd, hw⟩ := exists_scale_pow_subset (win_mem_nhds G)
  refine ⟨2 * d, by omega, fun r => ?_⟩
  have hpow {x y : G} (hx : x ∈ scale G (2 * d * r)) (hy : y ∈ scale G (2 * d * r)) {j : ℕ}
      (hj : j ≤ r) : (x * y) ^ j ∈ win G := by
    have hh : (x * y) ^ j ∈ (scale G (2 * r * d) ^ 2) ^ j := by
      rw [sq, show 2 * r * d = 2 * d * r by ring]
      exact Set.pow_mem_pow (Set.mul_mem_mul hx hy)
    rw [← pow_mul] at hh
    exact hw _ (Set.pow_subset_pow_right (one_mem_scale _) (Nat.mul_le_mul_left 2 hj) hh)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  refine mem_scale_of_pow (fun j hj => hpow hx hy hj) fun j hj => ?_
  rw [mul_inv_rev]
  exact hpow (inv_mem_scale hy) (inv_mem_scale hx) hj

/-- Conjugating by elements of a compact set divides escape times by at most a constant. -/
lemma exists_conj_mem_scale {B : Set G} (hB : IsCompact B) : ∃ k : ℕ, 0 < k ∧ ∀ r : ℕ, ∀ z ∈ B,
    ∀ x ∈ scale G (r * k), z * x * z⁻¹ ∈ scale G r := by
  have hv : ∀ᶠ u : G in 𝓝 1, ∀ z ∈ B, z * u * z⁻¹ ∈ interior (win G) :=
    hB.eventually_forall_of_forall_eventually fun z _ => (isOpen_interior.preimage
      (f := fun p : G × G => p.2 * p.1 * p.2⁻¹) (by fun_prop)).mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mpr (win_mem_nhds G))
  obtain ⟨k, hk⟩ := exists_scale_subset hv
  refine ⟨k + 1, Nat.succ_pos _, fun r z hz x hx j hj => ?_⟩
  rw [conj_zpow]
  exact interior_subset (hk (scale_anti (Nat.le_succ k) (zpow_mem_scale hx hj)) z hz)

/-- Bounded powers of elements of large escape time tend to `1`. -/
lemma tendsto_zpow_of_bounded {ι : Type} {F : Filter ι} {n : ι → ℕ} {g : ι → G}
    (hn : Tendsto n F atTop) (hg : ∀ᶠ i in F, g i ∈ scale G (n i)) (B : ℕ) {j : ι → ℤ}
    (hj : ∀ᶠ i in F, (j i).natAbs ≤ B) : Tendsto (fun i => g i ^ j i) F (𝓝 1) := by
  refine tendsto_def.mpr fun V hV => ?_
  obtain ⟨k, hk⟩ := exists_scale_subset hV
  filter_upwards [hg, hj, hn.eventually_ge_atTop (B * k)] with i hi hj' hn'
  exact hk (zpow_mem_scale (scale_anti hn' hi) hj')

/-! ### Limits of powers -/

/-- An additive function that stays in the fixed neighbourhood for some time is continuous. -/
lemma continuous_of_additive {a : ℝ → G} (ha : ∀ x y, a (x + y) = a x * a y) {R : ℝ} (hR : 0 < R)
    (haR : ∀ t : ℝ, |t| ≤ R → a t ∈ win G) : Continuous a := by
  have h0 : Tendsto a (𝓝 0) (𝓝 1) := by
    refine tendsto_def.mpr fun V hV => ?_
    obtain ⟨k, hk⟩ := exists_scale_subset hV
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < R / (k + 1) by positivity)]
      with t ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, le_div_iff₀ (by positivity)] at ht
    exact hk (additive_mem_scale ha haR (by nlinarith [abs_nonneg t]))
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hh : Tendsto (fun x : ℝ => x - t) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous fun x : ℝ => x - t by fun_prop).tendsto t
  simpa [ContinuousAt, Function.comp_def, ← ha] using (h0.comp hh).mul_const (a t)

private lemma floor_natAbs_le (x : ℝ) : ((⌊x⌋ : ℤ).natAbs : ℝ) ≤ |x| + 1 := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x, neg_le_abs x],
    by linarith [Int.floor_le x, le_abs_self x]⟩

omit [T2Space G] in
/-- Powers of the fixed neighbourhood are compact. -/
lemma isCompact_win_pow (m : ℕ) : IsCompact (win G ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isCompact_singleton
  | succ m ih => rw [pow_succ]; exact ih.mul (isCompact_win G)

variable {ι : Type} {F : Ultrafilter ι} {n : ι → ℕ} {g : ι → G}

/-- Along an ultrafilter, the powers `g ^ ⌊n * t⌋` of elements `g` of escape time at least `n`, with
`n` tending to infinity, converge to a one-parameter subgroup. -/
lemma exists_limit_line (hn : Tendsto n F atTop) (hg : ∀ᶠ i in F, g i ∈ scale G (n i)) :
    ∃ a ∈ ball G 1, ∀ t, Tendsto (fun i => g i ^ ⌊(n i : ℝ) * t⌋) F (𝓝 (a.fn t)) := by
  have hex (t : ℝ) : ∃ x : G, Tendsto (fun i => g i ^ ⌊(n i : ℝ) * t⌋) F (𝓝 x) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (|t| + 1)
    obtain ⟨x, -, hx⟩ := (isCompact_win_pow (G := G) m).ultrafilter_le_nhds'
      (F.map fun i => g i ^ ⌊(n i : ℝ) * t⌋) (by
        change ∀ᶠ i in (F : Filter ι), _
        filter_upwards [hg, hn.eventually_ge_atTop 1] with i hi hni
        apply zpow_mem_win_pow hi
        have hh := floor_natAbs_le (n i * t)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hh
        have hn1 : (1 : ℝ) ≤ n i := by exact_mod_cast hni
        have : ((⌊(n i : ℝ) * t⌋ : ℤ).natAbs : ℝ) ≤ (m : ℝ) * n i := by nlinarith
        exact_mod_cast this)
    exact ⟨x, hx⟩
  choose a ha using hex
  have hadd (x y : ℝ) : a (x + y) = a x * a y := by
    have hj (i : ι) : (⌊(n i : ℝ) * (x + y)⌋ -
        (⌊(n i : ℝ) * x⌋ + ⌊(n i : ℝ) * y⌋)).natAbs ≤ 2 := by
      have h1 := Int.le_floor_add (n i * x) (n i * y)
      have h2 := Int.le_floor_add_floor (n i * x) (n i * y)
      rw [mul_add]
      omega
    have h := (tendsto_zpow_of_bounded hn hg 2 (Eventually.of_forall hj)).mul ((ha x).mul (ha y))
    rw [one_mul] at h
    exact tendsto_nhds_unique (ha _) (h.congr fun i => by
      simp only [← zpow_add, sub_add_cancel])
  have hwin (t : ℝ) (ht : |t| ≤ 1) : a t ∈ win G := by
    apply (isCompact_win G).isClosed.mem_of_tendsto (ha t)
    filter_upwards [hg] with i hi
    apply hi
    have hle := abs_le.mp ht
    have h1 : -(n i : ℤ) ≤ ⌊(n i : ℝ) * t⌋ := Int.le_floor.mpr (by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (n i)])
    have h2 : ⌊(n i : ℝ) * t⌋ ≤ (n i : ℤ) := by
      have : (⌊(n i : ℝ) * t⌋ : ℝ) ≤ n i := (Int.floor_le _).trans (by
        nlinarith [Nat.cast_nonneg (α := ℝ) (n i)])
      exact_mod_cast this
    omega
  exact ⟨⟨a, hadd, continuous_of_additive hadd one_pos hwin⟩, hwin, ha⟩

/-! ### Closeness of elements with close powers -/

/-- Rounding `r ≥ d` down to a multiple of `d` loses at most half of it. -/
lemma le_div_mul {d r : ℕ} (hd : 0 < d) (hr : d ≤ r) : r ≤ 2 * (r / d * d) := by
  have h1 := Nat.div_add_mod r d
  have h2 := Nat.mod_lt r hd
  have h3 := Nat.le_mul_of_pos_left d (Nat.div_pos hr hd)
  rw [mul_comm d] at h1
  omega

/-- For large `r`, elements of the escape set of index `r` with close `r / e`-th powers have a
quotient in the escape set of index `L * r`. -/
lemma exists_close (L : ℕ) : ∃ e : ℕ, 0 < e ∧ ∃ U ∈ 𝓝 (1 : G), ∀ᶠ r : ℕ in atTop,
    ∀ a ∈ scale G r, ∀ b ∈ scale G r, (a ^ (r / e))⁻¹ * b ^ (r / e) ∈ U →
      b * a⁻¹ ∈ scale G (L * r) := by
  borelize G
  obtain ⟨V, hV, hVwin⟩ : ∃ V ∈ 𝓝 (1 : G), V * (V * V⁻¹) ⊆ win G := by
    obtain ⟨U, hU, -, -, hUw⟩ := exists_closed_nhds_one_inv_eq_mul_subset (win_mem_nhds G)
    obtain ⟨V, hV, -, hVi, hVU⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
    refine ⟨V, hV, ?_⟩
    rw [hVi]
    exact (Set.mul_subset_mul (fun v h => hVU ⟨v, h, 1, mem_of_mem_nhds hV, mul_one _⟩) hVU).trans
      hUw
  obtain ⟨d, hd, hdV⟩ := exists_scale_pow_subset hV
  obtain ⟨D, hD, h1, hDV⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hV)
  replace hDV := hDV.trans interior_subset
  let μ := Measure.haarMeasure (⟨⟨D, hD⟩, 1, h1⟩ : TopologicalSpace.PositiveCompacts G)
  have hμ : μ D = 1 := Measure.haarMeasure_self
  have hC := (isCompact_win G).mul (isCompact_win G)
  let ε : ℝ := 1 / (100 * ((L : ℝ) + 1) * d)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hε : 0 < ε := by positivity
  obtain ⟨W, B, hDW, hW, hW1, hB, hWB⟩ := exists_near μ hD hμ hC hε
  obtain ⟨e, he⟩ := exists_scale_subset hB
  have he0 : (0 : ℝ) < (e + 1 : ℕ) := by positivity
  obtain ⟨P, U, hDP, hP, hP1, hU, hPU⟩ := exists_near μ hD hμ hC
    (show 0 < ε / (2 * (e + 1 : ℕ)) by positivity)
  refine ⟨e + 1, Nat.succ_pos _, U ∩ (fun z => z⁻¹) ⁻¹' U,
    inter_mem hU (continuous_inv.continuousAt.preimage_mem_nhds (by simpa)), ?_⟩
  filter_upwards [eventually_ge_atTop d, eventually_ge_atTop (e + 1)] with r hrd hre a ha b hb hab
  set n := r / d
  set m := r / (e + 1)
  have hn : (r : ℝ) ≤ 2 * (n * d) := by exact_mod_cast le_div_mul hd hrd
  have hm : (r : ℝ) ≤ 2 * (m * (e + 1 : ℕ)) := by exact_mod_cast le_div_mul (Nat.succ_pos e) hre
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hwin : scale G r ⊆ win G := fun x hx => by simpa using hx 1 (by simp; omega)
  have hnr : (n : ℝ) ≤ r := by exact_mod_cast Nat.div_le_self r d
  have key (j : ℕ) (hj : j ≤ L * r) : ({b * a⁻¹, a * b⁻¹} : Set G) ^ j ⊆ win G := by
    have hsub : scale G r ^ n * (V * D⁻¹) ⊆ win G := (Set.mul_subset_mul
      ((Set.pow_subset_pow_left (scale_anti (Nat.div_mul_le_self r d))).trans (hdV n))
      (Set.mul_subset_mul_left (Set.inv_subset_inv.mpr hDV))).trans hVwin
    have hC' : scale G r * win G ⊆ win G * win G := Set.mul_subset_mul_right hwin
    refine (pow_subset_of_near μ (S := scale G r) (n := n) (m := m) hD
      (by simp [Measure.real, hμ]) hDV hW hW1 hDW hP hP1 hDP (Nat.div_pos hre (Nat.succ_pos e))
      ?_ hε (one_mem_scale r) (fun _ => inv_mem_scale) hsub ?_ ?_ ?_).trans hsub
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    · intro t ht s hs k hk
      exact hWB _ (he (scale_anti (Nat.le_succ e) (pow_mem_scale
        (scale_anti (Nat.div_mul_le_self r (e + 1)) hs) hk.le))) t (hC' ht)
    · rintro _ (rfl | rfl)
      · exact ⟨a, ha, b, hb, rfl, fun t ht => hPU _ hab.1 t (hC' ht)⟩
      · exact ⟨b, hb, a, ha, rfl, fun t ht => hPU _ (by simpa using hab.2) t (hC' ht)⟩
    · have h3 : (j : ℝ) ≤ L * r := by exact_mod_cast hj
      have h4 : (j : ℝ) * (6 * ε) ≤ L * r * (6 * ε) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have h5 : (L : ℝ) * r * (6 * ε) = 6 * L * r / (100 * ((L : ℝ) + 1) * d) := by
        simp only [ε]; ring
      refine (h4.trans_eq h5).trans_lt ?_
      rw [div_lt_iff₀ (by positivity)]
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith [mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ L + 1 by positivity)]
  exact mem_scale_of_pow (fun j hj => key j hj (Set.pow_mem_pow (by simp)))
    fun j hj => key j hj (Set.pow_mem_pow (by simp))

/-- The integral part of `r / e`, divided by `r`, tends to `1 / e`. -/
lemma tendsto_div_mul {e : ℕ} (he : 0 < e) :
    Tendsto (fun r : ℕ => ((r / e : ℕ) : ℝ) * (1 / (r : ℝ))) atTop (𝓝 (1 / (e : ℝ))) := by
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (one_div_pos.mpr he0).le).comp
    tendsto_natCast_atTop_atTop
  refine h1.congr fun r => ?_
  have : ⌊(1 / (e : ℝ)) * r⌋₊ = r / e := by
    rw [one_div_mul_eq_div, Nat.floor_div_eq_div]
  simp only [Function.comp_apply, this, mul_one_div]

/-- Elements of large escape time are close to their limit one-parameter subgroup on every finer
scale. -/
lemma mul_inv_mem_scale_of_limit (L : ℕ) (hn : Tendsto n F atTop)
    (hg : ∀ᶠ i in F, g i ∈ scale G (n i)) {a : Line G} (ha : a ∈ ball G 1)
    (ht : ∀ t, Tendsto (fun i => g i ^ ⌊(n i : ℝ) * t⌋) F (𝓝 (a.fn t))) :
    ∀ᶠ i in F, g i * (a.fn (1 / (n i : ℝ)))⁻¹ ∈ scale G (L * n i) := by
  obtain ⟨e, he, U, hU, hcl⟩ := exists_close (G := G) L
  have h1 : Tendsto (fun i => a.fn (1 / (n i : ℝ)) ^ (n i / e)) F (𝓝 (a.fn (1 / (e : ℝ)))) := by
    simp only [← a.npow]
    exact (a.cont.tendsto _).comp ((tendsto_div_mul he).comp hn)
  have h2 : Tendsto (fun i => g i ^ (n i / e)) F (𝓝 (a.fn (1 / (e : ℝ)))) :=
    (ht _).congr fun i => by
      rw [mul_one_div, ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div,
        zpow_natCast]
  have h3 := (h1.inv.mul h2).eventually
    (show ∀ᶠ z in 𝓝 ((a.fn (1 / (e : ℝ)))⁻¹ * a.fn (1 / (e : ℝ))), z ∈ U by rwa [inv_mul_cancel])
  filter_upwards [hg, hn.eventually hcl, h3, hn.eventually_gt_atTop 0] with i h1 h2 h3 h4
  have hn0 : (0 : ℝ) < n i := by exact_mod_cast h4
  exact h2 _ (mem_scale_of_ball ha (by rw [abs_of_pos (by positivity)]; field_simp; rfl)) _ h1 h3

/-! ### Square roots -/

private lemma eventually_approx_square (L : ℕ) : ∀ᶠ r : ℕ in atTop, ∀ x ∈ scale G r,
    ∃ y ∈ scale G r, x * (y ^ 2)⁻¹ ∈ scale G (L * r) := by
  by_contra hn
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at h
  choose x hx hy using h
  have hF : Tendsto φ (Ultrafilter.of atTop : Ultrafilter ℕ) atTop :=
    hφ.tendsto_atTop.mono_left (Ultrafilter.of_le _)
  obtain ⟨a, ha, ht⟩ := exists_limit_line hF (Eventually.of_forall hx)
  obtain ⟨i, h1, h2⟩ := ((mul_inv_mem_scale_of_limit L hF (Eventually.of_forall hx) ha ht).and
    (hF.eventually_gt_atTop 0)).exists
  have hr : (0 : ℝ) < φ i := by exact_mod_cast h2
  refine hy i (a.fn (1 / (2 * (φ i : ℝ)))) (mem_scale_of_ball ha ?_) ?_
  · rw [abs_of_pos (by positivity)]
    field_simp
    norm_num
  · rwa [← a.npow, show ((2 : ℕ) : ℝ) * (1 / (2 * (φ i : ℝ))) = 1 / φ i by push_cast; field_simp]

/-- Commutators with small elements multiply large escape times by any given factor. -/
lemma eventually_conj (L : ℕ) : ∃ U ∈ 𝓝 (1 : G), ∀ᶠ r : ℕ in atTop,
    ∀ y ∈ scale G r, ∀ z ∈ U, y * (z * y * z⁻¹)⁻¹ ∈ scale G (L * r) := by
  obtain ⟨B, hB, hB1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨k, hk, hkc⟩ := exists_conj_mem_scale hB
  obtain ⟨e, he, U, hU, hcl⟩ := exists_close (G := G) (L * (2 * k))
  have ht : ∀ᶠ z : G in 𝓝 1, ∀ y ∈ win G, (z * y * z⁻¹)⁻¹ * y ∈ interior U :=
    (isCompact_win G).eventually_forall_of_forall_eventually fun y _ => (isOpen_interior.preimage
      (f := fun p : G × G => (p.1 * p.2 * p.1⁻¹)⁻¹ * p.2) (by fun_prop)).mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mpr hU)
  refine ⟨_, inter_mem hB1 ht, ?_⟩
  obtain ⟨d, hd⟩ := eventually_atTop.1 hcl
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (d * k)] with r hrk hrd y hy z hz
  have hm : r / k * k ≤ r := Nat.div_mul_le_self r k
  have hmr : r / k ≤ r := Nat.div_le_self r k
  refine scale_anti ?_ (hd (r / k) ((Nat.le_div_iff_mul_le hk).mpr hrd) _
    (hkc _ z hz.1 y (scale_anti hm hy)) _ (scale_anti hmr hy) ?_)
  · calc L * r ≤ L * (2 * (r / k * k)) := Nat.mul_le_mul_left L (le_div_mul hk hrk)
      _ = L * (2 * k) * (r / k) := by ring
  · rw [conj_pow]
    have h1 := hy (r / k / e : ℕ) ((Nat.div_le_self _ e).trans hmr)
    rw [zpow_natCast] at h1
    exact interior_subset (hz.2 _ h1)

private lemma eventually_square_step (L : ℕ) : ∃ U ∈ 𝓝 (1 : G), ∀ᶠ r : ℕ in atTop, ∀ z ∈ U,
    ∀ x : G, x * (z ^ 2)⁻¹ ∈ scale G r →
      ∃ y ∈ scale G r, x * ((y * z) ^ 2)⁻¹ ∈ scale G (L * r) := by
  obtain ⟨c, -, hp⟩ := exists_scale_mul_subset (G := G)
  obtain ⟨U, hU, hcon⟩ := eventually_conj (G := G) (c * L)
  obtain ⟨V, hV, -, -, hVU⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  obtain ⟨k, hk⟩ := exists_scale_subset hV
  refine ⟨V, hV, ?_⟩
  filter_upwards [hcon, eventually_approx_square (G := G) (c * L), eventually_ge_atTop k]
    with r h₁ h₂ hr z hz x hx
  obtain ⟨y, hy, he⟩ := h₂ _ hx
  have hcomm := h₁ y hy (y * z) (hVU ⟨_, hk (scale_anti hr hy), _, hz, rfl⟩)
  rw [mul_assoc c] at he hcomm
  refine ⟨y, hy, ?_⟩
  rw [show x * ((y * z) ^ 2)⁻¹ =
    x * (z ^ 2)⁻¹ * (y ^ 2)⁻¹ * (y * (y * z * y * (y * z)⁻¹)⁻¹) by simp only [sq]; group]
  exact hp (L * r) (Set.mul_mem_mul he hcomm)

private lemma image_sq_mem_nhds {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    (fun x : G => x ^ 2) '' W ∈ 𝓝 (1 : G) := by
  obtain ⟨c, hc, hp⟩ := exists_scale_mul_subset (G := G)
  obtain ⟨U, hU, hstep⟩ := eventually_square_step (G := G) c
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hstep
  have hi (j r : ℕ) (hr : r₀ ≤ r) (hrp : 0 < r) (x z : G) (hz : ∀ t ∈ scale G r, t * z ∈ U)
      (hx : x * (z ^ 2)⁻¹ ∈ scale G (c * r)) :
      ∃ t ∈ scale G r, x * ((t * z) ^ 2)⁻¹ ∈ scale G (r + j) := by
    induction j generalizing r z with
    | zero =>
      exact ⟨1, one_mem_scale _, by
        rw [one_mul]; exact scale_anti (Nat.le_mul_of_pos_left _ (by omega)) hx⟩
    | succ j ih =>
      have hl : r + 1 ≤ c * r := by nlinarith
      obtain ⟨y, hy, he⟩ := hr₀ _ (by omega : r₀ ≤ c * r) z
        (by simpa using hz 1 (one_mem_scale _)) x hx
      obtain ⟨w, hw, hh⟩ := ih _ (by omega) (by omega) (y * z)
        (fun t ht => by rw [← mul_assoc]; exact hz _ (hp _ (Set.mul_mem_mul ht hy))) he
      exact ⟨w * y, hp _ (Set.mul_mem_mul hw hy), by
        rw [mul_assoc]; exact scale_anti (by omega) hh⟩
  obtain ⟨k, hk⟩ := exists_scale_subset (inter_mem hW hU)
  let r := max k r₀ + 1
  have hrk : scale G r ⊆ W ∩ U := (scale_anti (by omega)).trans hk
  apply mem_of_superset (scale_mem_nhds (c * r))
  intro x hx
  let B := fun j => scale G r ∩ (fun t : G => x * (t ^ 2)⁻¹) ⁻¹' scale G (r + j)
  have hcl (j : ℕ) : IsClosed (B j) :=
    (isClosed_scale _).inter ((isClosed_scale _).preimage (by fun_prop))
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
    (fun i y hy => ⟨hy.1, scale_anti (Nat.le_succ _) hy.2⟩)
    (fun j => by
      obtain ⟨t, ht, ht'⟩ := hi j r (by omega) (by omega) x 1
        (fun y hy => by simpa using (hrk hy).2) (by simpa)
      exact ⟨t, ht, by simpa using ht'⟩)
    ((isCompact_scale (by omega : 1 ≤ r)).of_isClosed_subset (hcl _) Set.inter_subset_left) hcl
  rw [Set.mem_iInter] at ht
  exact ⟨t, (hrk (ht 0).1).1, (mul_inv_eq_one.mp (eq_one_of_zpow_mem_win fun j =>
    (ht j.natAbs).2 j (by omega))).symm⟩

/-- Elements whose powers of dyadic exponents are small have large escape time. -/
private lemma exists_dyadic : ∃ V ∈ 𝓝 (1 : G), ∀ (x : G) (m : ℕ),
    (∀ j ≤ m, x ^ (2 ^ j : ℕ) ∈ V) → x ∈ scale G (2 ^ m) := by
  obtain ⟨c, hc, hp⟩ := exists_scale_mul_subset (G := G)
  let b := 2 ^ (c + 1)
  have hb : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have hbc : c ≤ b * c := Nat.le_mul_of_pos_left c (by positivity)
  refine ⟨scale G (b * c), scale_mem_nhds _, fun x m hx => ?_⟩
  have hx0 : x ∈ scale G (b * c) := by simpa using hx 0 (Nat.zero_le _)
  induction m with
  | zero => exact scale_anti (by simp only [pow_zero]; omega) hx0
  | succ m ih =>
    by_cases hm : m < c
    · exact scale_anti ((Nat.pow_le_pow_right two_pos (by omega)).trans
        (Nat.le_mul_of_pos_right b (by omega))) hx0
    have hi := ih fun j hj => hx j (by omega)
    let p := 2 ^ (m - c)
    have hpos : 0 < p := by positivity
    have he : p * 2 ^ c = 2 ^ m := by simp only [p]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have he' : p * b = 2 ^ (m + 1) := by simp only [b]; rw [pow_succ, ← mul_assoc, he, pow_succ]
    have hl : x ^ p ∈ scale G (b * c) := hx _ (by omega)
    have hpow {y : G} (hyi : y ∈ scale G (2 ^ m)) (hyl : y ^ p ∈ scale G (b * c)) {j : ℕ}
        (hj : j ≤ 2 ^ (m + 1)) : y ^ j ∈ win G := by
      have hq : j / p ≤ b := Nat.div_le_of_le_mul (hj.trans_eq he'.symm)
      have h1 : y ^ (j % p) ∈ scale G (c * 1) := by
        rw [mul_one]
        exact pow_mem_scale (scale_anti (by rw [← he]; exact Nat.mul_le_mul_left p hb) hyi)
          (Nat.mod_lt j hpos).le
      have h2 : (y ^ p) ^ (j / p) ∈ scale G (c * 1) := by rw [mul_one]; exact pow_mem_scale hyl hq
      have h3 := hp 1 (Set.mul_mem_mul h1 h2) 1 le_rfl
      rwa [zpow_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h3
    exact mem_scale_of_pow (fun j hj => hpow hi hl hj) fun j hj =>
      hpow (inv_mem_scale hi) (by rw [inv_pow]; exact inv_mem_scale hl) hj

/-- Elements close to `1` lie on one-parameter subgroups in a given ball. -/
lemma exists_line_of_mem_nhds (R : ℝ) : ∃ W ∈ 𝓝 (1 : G), ∀ x ∈ W, ∃ a ∈ ball G R, a.fn 1 = x := by
  obtain ⟨V, hV, hdy⟩ := exists_dyadic (G := G)
  obtain ⟨k₀, hk₀⟩ := exists_scale_subset (image_sq_mem_nhds hV)
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge R
  let k := max k₀ k₁
  have hk : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hB : ∀ᶠ x in 𝓝 (1 : G), ∀ j ∈ Set.Iic k, x ^ (2 ^ j : ℕ) ∈ V :=
    (Set.finite_Iic k).eventually_all.mpr fun j _ =>
      (continuous_id.pow _).tendsto 1 (by simpa)
  refine ⟨_, hB, fun x hx => ?_⟩
  have hroot (m : ℕ) : ∃ y : G, y ^ (2 ^ m : ℕ) = x ∧ ∀ j ≤ k + m, y ^ (2 ^ j : ℕ) ∈ V := by
    induction m with
    | zero => exact ⟨x, by simp, fun j hj => hx j hj⟩
    | succ m ih =>
      obtain ⟨y, hy, hyV⟩ := ih
      obtain ⟨z, hz, rfl⟩ := hk₀ (scale_anti ((le_max_left k₀ k₁).trans hk)
        (hdy y k fun j hj => hyV j (by omega)))
      refine ⟨z, by rw [pow_succ', pow_mul]; exact hy, fun j hj => ?_⟩
      cases j with
      | zero => simpa
      | succ j => rw [pow_succ', pow_mul]; exact hyV j (by omega)
  choose y hy hy' using hroot
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hF : Tendsto (fun i : ℕ => 2 ^ (k + i)) (F : Filter ℕ) atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_atTop_mono (Nat.le_add_left · k) tendsto_id)).mono_left (Ultrafilter.of_le _)
  obtain ⟨a, ha, hlim⟩ := exists_limit_line hF
    (Eventually.of_forall fun i => hdy (y i) (k + i) (hy' i))
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨⟨fun t => a.fn (t / 2 ^ k), fun s t => by rw [add_div, a.add],
    a.cont.comp (continuous_id.div_const _)⟩, fun t ht => ha _ ?_, ?_⟩
  · rw [abs_div, abs_of_pos hk0, div_le_one hk0]
    refine (ht.trans hk₁).trans ?_
    exact_mod_cast (le_max_right k₀ k₁).trans hk
  · refine tendsto_nhds_unique (hlim (1 / 2 ^ k)) ((tendsto_const_nhds (x := x)).congr fun i => ?_)
    rw [show ((2 ^ (k + i) : ℕ) : ℝ) * (1 / 2 ^ k) = ((2 ^ i : ℕ) : ℝ) by
      push_cast; rw [pow_add]; field_simp, Int.floor_natCast, zpow_natCast, hy]

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
