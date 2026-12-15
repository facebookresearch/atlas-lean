/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StemCellDivision.Model
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathPaths
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Data.Nat.Log
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The stem count of one founder

For one founder, the model of `Domains.Biology.Dynamics.StemCellDivision.Model` reads the
lifetimes and daughter numbers of the vertices `a = 0, 1, 2, …` of a binary-heap tree, in which
`2 a + 1` and `2 a + 2` are the daughters of `a`. This file takes the canonical tree: a point
`ω : ℕ → ℝ × Fin 3` under the product of countably many copies of
`vertexLaw lam rPlus rMinus = Exp(lam) ⊗ divisionLaw rPlus rMinus`. For `0 < lam`, `0 ≤ rPlus`,
`0 ≤ rMinus` and `rPlus + rMinus ≤ 1`, it proves that the lineage count `treeLineage t ω` of
this tree has, at nonnegative increments, the finite-dimensional laws of the linear birth–death
process with birth rate `rPlus * lam` and death rate `rMinus * lam` from one individual
(`measureReal_pathEvent_treeLineage`), and that at each time `t ≥ 0` the truncated counts are
almost surely eventually equal to it (`ae_eventually_treeCount_eq`).

## Proof outline

1. **Root decomposition.** `graft c` maps the indices of the whole tree into the subtree of the
   daughter `c ∈ {1, 2}` of the root (its values never include `0`), so the `(d + 1)`-generation
   count of the root is a function of the root's vertex `ω 0` and of the `d`-generation counts of
   the two grafted subtrees. Under the product law the three are independent, with laws `vertexLaw`
   and the tree law (`map_root_subtrees`).
2. **Recursion.** Splitting at the root's division time gives a recursion for the laws of the
   truncated counts at finitely many times (`truncProb_succ_cons`). The Markov products of the
   linear birth–death process from one individual solve the same recursion
   (`pathProb_one_cons`, from `prob_eq_first_division`).
3. **Picard bound.** On every box of values the `ℓ¹` distance between the two is at most
   `2 (2 λ T)^d / d!`, where `T` is the last observation time
   (`sum_abs_truncProb_sub_pathProb_le`), so the truncated laws converge to the Markov products
   (`tendsto_truncProb`).
4. **Stabilization.** The truncated counts increase with `d` and the limit laws have total mass
   `1`, so at each time the counts are almost surely eventually constant
   (`ae_eventually_treeCount_eq`); dominated convergence then gives the laws of the lineage
   count.

## Implementation notes

This construction and its proof are derived here; they are not taken from a source.
-/

@[expose] public section

namespace WantedExt.Biology.StemCellDivisionWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability.LinearBirthDeath
open scoped ENNReal

-- The truncated count of a single tree `ω : ℕ → ℝ × Fin 3`, in which vertex `a` reads
-- `ω a`: `treeCount d a t ω` is `truncatedCount` of the family `(i, a) ↦ ω a` at any founder.
noncomputable def treeCount (d a : ℕ) (t : ℝ) (ω : ℕ → ℝ × Fin 3) : ℕ :=
  truncatedCount (fun p (ω : ℕ → ℝ × Fin 3) ↦ ω p.2) d 0 a t ω

-- The truncated count of founder `i` is the truncated count of its own tree
-- `b ↦ ξ (i, b) ω`.
lemma truncatedCount_eq_treeCount {Ω : Type*} (ξ : ℕ × ℕ → Ω → ℝ × Fin 3) (d i a : ℕ)
    (t : ℝ) (ω : Ω) :
    truncatedCount ξ d i a t ω = treeCount d a t (fun b ↦ ξ (i, b) ω) := by
  induction d generalizing a t with
  | zero => rfl
  | succ d ih =>
    simp only [treeCount] at ih ⊢
    simp only [truncatedCount, ih]

-- The recursion of the truncated count at a vertex.
lemma treeCount_succ (d a : ℕ) (t : ℝ) (ω : ℕ → ℝ × Fin 3) :
    treeCount (d + 1) a t ω =
      if t < (ω a).1 then 1
      else if (ω a).2 = 0 then 0
      else if (ω a).2 = 1 then treeCount d (2 * a + 1) (t - (ω a).1) ω
      else treeCount d (2 * a + 1) (t - (ω a).1) ω + treeCount d (2 * a + 2) (t - (ω a).1) ω := by
  simp only [treeCount, truncatedCount]
  split_ifs with h1 h2 h3
  · rfl
  · rw [h2]
  · rw [h3]
  · obtain ⟨⟨_ | _ | n, hn⟩, hη⟩ : ∃ η, (ω a).2 = η := ⟨_, rfl⟩
    · exact absurd hη h2
    · exact absurd hη h3
    · rw [hη]

/-! ### Subtrees -/

-- The vertex of the binary-heap tree below vertex `c ∈ {1, 2}` (a daughter of the root) that
-- corresponds to vertex `a` of the whole tree: `a + c 2^⌊log₂ (a + 1)⌋`.
def graft (c a : ℕ) : ℕ := a + c * 2 ^ Nat.log 2 (a + 1)

lemma graft_zero (c : ℕ) : graft c 0 = c := by simp [graft]

private lemma log_two_mul_add_two (a : ℕ) : Nat.log 2 (2 * a + 2) = Nat.log 2 (a + 1) + 1 := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
  congr 2
  omega

private lemma log_two_mul_add_three (a : ℕ) :
    Nat.log 2 (2 * a + 3) = Nat.log 2 (a + 1) + 1 := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
  congr 2
  omega

lemma graft_two_mul_add_one (c a : ℕ) : graft c (2 * a + 1) = 2 * graft c a + 1 := by
  simp only [graft, show 2 * a + 1 + 1 = 2 * a + 2 by ring, log_two_mul_add_two, pow_succ]
  ring

lemma graft_two_mul_add_two (c a : ℕ) : graft c (2 * a + 2) = 2 * graft c a + 2 := by
  simp only [graft, show 2 * a + 2 + 1 = 2 * a + 3 by ring, log_two_mul_add_three, pow_succ]
  ring

/-- `2 ^ ⌊log₂ (a + 1)⌋ ≤ a + 1 < 2 ^ (⌊log₂ (a + 1)⌋ + 1)`. -/
private lemma pow_log_bounds (a : ℕ) :
    2 ^ Nat.log 2 (a + 1) ≤ a + 1 ∧ a + 1 < 2 ^ Nat.log 2 (a + 1) * 2 :=
  ⟨Nat.pow_log_le_self 2 (by omega), by
    simpa [pow_succ] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (a + 1)⟩

/-- For `c ∈ {1, 2}`, `⌊log₂ (graft c a + 1)⌋ = ⌊log₂ (a + 1)⌋ + 1`. -/
private lemma log_graft {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (a : ℕ) :
    Nat.log 2 (graft c a + 1) = Nat.log 2 (a + 1) + 1 := by
  obtain ⟨h1, h2⟩ := pow_log_bounds a
  rw [Nat.log_eq_iff (by simp)]
  simp only [graft, pow_succ]
  generalize 2 ^ Nat.log 2 (a + 1) = P at *
  constructor <;> nlinarith

lemma graft_injective {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) : Function.Injective (graft c) := by
  intro a a' h
  have hl := log_graft hc1 hc2 a
  rw [h, log_graft hc1 hc2 a'] at hl
  simp only [graft] at h
  rw [show Nat.log 2 (a' + 1) = Nat.log 2 (a + 1) by omega] at h
  omega

lemma graft_one_ne_graft_two (a a' : ℕ) : graft 1 a ≠ graft 2 a' := by
  intro h
  have hl := log_graft le_rfl (by norm_num) a
  rw [h, log_graft (by norm_num) le_rfl a'] at hl
  have hk : Nat.log 2 (a' + 1) = Nat.log 2 (a + 1) := by omega
  simp only [graft, hk] at h
  obtain ⟨h1, h2⟩ := pow_log_bounds a
  obtain ⟨h1', h2'⟩ := pow_log_bounds a'
  rw [hk] at h1' h2'
  generalize 2 ^ Nat.log 2 (a + 1) = P at *
  omega

lemma graft_ne_zero {c : ℕ} (hc1 : 1 ≤ c) (a : ℕ) : graft c a ≠ 0 := by
  have := Nat.one_le_two_pow (n := Nat.log 2 (a + 1))
  simp only [graft]
  nlinarith

-- The truncated count at the vertex `graft c a` of a tree is the truncated count at `a` of the
-- subtree read through `graft c`.
lemma treeCount_graft (c d a : ℕ) (t : ℝ) (ω : ℕ → ℝ × Fin 3) :
    treeCount d (graft c a) t ω = treeCount d a t (ω ∘ graft c) := by
  induction d generalizing a t with
  | zero => rfl
  | succ d ih =>
    rw [treeCount_succ, treeCount_succ, ← graft_two_mul_add_one, ← graft_two_mul_add_two, ih, ih]
    rfl

-- The truncated count at the root with one more generation, in terms of the root's lifetime and
-- number of stem daughters `x` and the two subtrees `L` and `R` of its daughters: `1` before the
-- division, then `0`, the count of `L`, or the counts of `L` and `R` added.
noncomputable def rootStep (d : ℕ) (x : ℝ × Fin 3) (L R : ℕ → ℝ × Fin 3) (t : ℝ) : ℕ :=
  if t < x.1 then 1
  else if x.2 = 0 then 0
  else if x.2 = 1 then treeCount d 0 (t - x.1) L
  else treeCount d 0 (t - x.1) L + treeCount d 0 (t - x.1) R

lemma treeCount_succ_zero (d : ℕ) (t : ℝ) (ω : ℕ → ℝ × Fin 3) :
    treeCount (d + 1) 0 t ω = rootStep d (ω 0) (ω ∘ graft 1) (ω ∘ graft 2) t := by
  rw [treeCount_succ, rootStep, ← treeCount_graft, ← treeCount_graft, graft_zero, graft_zero]

/-! ### The law of a tree -/

-- Under the product law of i.i.d. vertices, the root, the subtree of the left daughter and the
-- subtree of the right daughter are independent, and both subtrees have the law of the whole
-- tree.
theorem map_root_subtrees (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω ↦ (ω 0, (ω ∘ graft 1, ω ∘ graft 2))) =
      μ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  set ν := Measure.infinitePi fun _ : ℕ ↦ μ
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ × Fin 3) ↦ ω i) ν :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hmeas : ∀ i : ℕ, Measurable fun ω : ℕ → ℝ × Fin 3 ↦ ω i := fun i ↦ measurable_pi_apply i
  have hgraft : ∀ c, Measurable fun ω : ℕ → ℝ × Fin 3 ↦ ω ∘ graft c := fun c ↦
    measurable_pi_iff.2 fun b ↦ measurable_pi_apply (graft c b)
  have hmapc : ∀ c, 1 ≤ c → c ≤ 2 → ν.map (fun ω ↦ ω ∘ graft c) = ν := fun c h1 h2 ↦
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ) (graft_injective h1 h2)
  -- the two subtrees are independent
  have hLR : IndepFun (fun ω : ℕ → ℝ × Fin 3 ↦ ω ∘ graft 1) (fun ω ↦ ω ∘ graft 2) ν := by
    have hST : Disjoint (Set.range (graft 1)) (Set.range (graft 2)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨a', h⟩
      exact graft_one_ne_graft_two a a' h.symm
    have h := hind.indepFun_set _ _ hST hmeas
    have hφ : Measurable fun y : Set.range (graft 1) → ℝ × Fin 3 ↦
        fun b ↦ y ⟨graft 1 b, b, rfl⟩ :=
      measurable_pi_iff.2 fun b ↦ measurable_pi_apply _
    have hψ : Measurable fun y : Set.range (graft 2) → ℝ × Fin 3 ↦
        fun b ↦ y ⟨graft 2 b, b, rfl⟩ :=
      measurable_pi_iff.2 fun b ↦ measurable_pi_apply _
    exact h.comp hφ hψ
  -- the root is independent of the pair of subtrees
  have hroot : IndepFun (fun ω : ℕ → ℝ × Fin 3 ↦ ω 0)
      (fun ω ↦ (ω ∘ graft 1, ω ∘ graft 2)) ν := by
    have hST : Disjoint ({0} : Set ℕ) (Set.range (graft 1) ∪ Set.range (graft 2)) := by
      rw [Set.disjoint_singleton_left]
      rintro (⟨a, h⟩ | ⟨a, h⟩)
      · exact graft_ne_zero le_rfl a h
      · exact graft_ne_zero (by norm_num) a h
    have h := hind.indepFun_set _ _ hST hmeas
    have hφ : Measurable fun y : ({0} : Set ℕ) → ℝ × Fin 3 ↦ y ⟨0, rfl⟩ :=
      measurable_pi_apply _
    have hψ : Measurable fun y : (Set.range (graft 1) ∪ Set.range (graft 2) : Set ℕ) →
        ℝ × Fin 3 ↦ ((fun b ↦ y ⟨graft 1 b, Or.inl ⟨b, rfl⟩⟩ : ℕ → ℝ × Fin 3),
          (fun b ↦ y ⟨graft 2 b, Or.inr ⟨b, rfl⟩⟩ : ℕ → ℝ × Fin 3)) :=
      (measurable_pi_iff.2 fun b ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.2 fun b ↦ measurable_pi_apply _)
    exact h.comp hφ hψ
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hmeas 0).aemeasurable
      ((hgraft 1).prodMk (hgraft 2)).aemeasurable).1 hroot,
    (indepFun_iff_map_prod_eq_prod_map_map (hgraft 1).aemeasurable
      (hgraft 2).aemeasurable).1 hLR,
    hmapc 1 le_rfl (by norm_num), hmapc 2 (by norm_num) le_rfl]
  congr 1
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0

/-! ### Measurability -/

-- The truncated count is jointly measurable in the time and the tree.
lemma measurable_treeCount_uncurry (d a : ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ × Fin 3) ↦ treeCount d a p.1 p.2 := by
  induction d generalizing a with
  | zero => exact measurable_const
  | succ d ih =>
    simp_rw [treeCount_succ]
    have hτ : Measurable fun p : ℝ × (ℕ → ℝ × Fin 3) ↦ (p.2 a).1 :=
      measurable_fst.comp ((measurable_pi_apply a).comp measurable_snd)
    have hη : Measurable fun p : ℝ × (ℕ → ℝ × Fin 3) ↦ (p.2 a).2 :=
      measurable_snd.comp ((measurable_pi_apply a).comp measurable_snd)
    have hsh : Measurable fun p : ℝ × (ℕ → ℝ × Fin 3) ↦ (p.1 - (p.2 a).1, p.2) :=
      (measurable_fst.sub hτ).prodMk measurable_snd
    refine Measurable.ite (measurableSet_lt measurable_fst hτ) measurable_const
      (Measurable.ite (hη (measurableSet_singleton 0)) measurable_const
        (Measurable.ite (hη (measurableSet_singleton 1)) ((ih _).comp hsh)
          (((ih _).comp hsh).add ((ih _).comp hsh))))

lemma measurable_treeCount (d a : ℕ) (t : ℝ) :
    Measurable fun ω : ℕ → ℝ × Fin 3 ↦ treeCount d a t ω :=
  (measurable_treeCount_uncurry d a).comp (measurable_const.prodMk measurable_id)

-- The path of the truncated count, as a function of the tree, is measurable.
lemma measurable_treeCount_path (d : ℕ) :
    Measurable fun ω : ℕ → ℝ × Fin 3 ↦ fun t ↦ treeCount d 0 t ω :=
  measurable_pi_iff.2 fun t ↦ measurable_treeCount d 0 t

-- The integral against `divisionLaw`: the weights `rMinus`, `1 - rPlus - rMinus` and
-- `rPlus` at `0`, `1` and `2`.
lemma integral_divisionLaw {rPlus rMinus : ℝ} (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus)
    (hSum : rPlus + rMinus ≤ 1) (f : Fin 3 → ℝ) :
    ∫ η, f η ∂(divisionLaw rPlus rMinus) =
      rMinus * f 0 + (1 - rPlus - rMinus) * f 1 + rPlus * f 2 := by
  have hfin : ∀ (c : ℝ≥0∞) (a : Fin 3), c ≠ ∞ → Integrable f (c • Measure.dirac a) :=
    fun c a hc ↦ (integrable_dirac (by simp)).smul_measure hc
  rw [divisionLaw, integral_add_measure, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal hMinus, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hPlus]
  · simp only [smul_eq_mul]
  all_goals first
    | exact hfin _ _ ENNReal.ofReal_ne_top
    | exact (hfin _ _ ENNReal.ofReal_ne_top).add_measure (hfin _ _ ENNReal.ofReal_ne_top)

-- `divisionLaw rPlus rMinus` is a probability measure for `0 ≤ rPlus`, `0 ≤ rMinus` and
-- `rPlus + rMinus ≤ 1`.
lemma isProbabilityMeasure_divisionLaw {rPlus rMinus : ℝ} (hPlus : 0 ≤ rPlus)
    (hMinus : 0 ≤ rMinus) (hSum : rPlus + rMinus ≤ 1) :
    IsProbabilityMeasure (divisionLaw rPlus rMinus) := by
  constructor
  simp only [divisionLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hMinus (by linarith), ← ENNReal.ofReal_add (by linarith) hPlus]
  ring_nf
  simp

-- **Memorylessness of the exponential law.** For `r > 0` and `c ≥ 0`,
-- `∫ e, 𝟙{c < e} k (e - c) ∂Exp(r) = e^{-r c} ∫ e, k e ∂Exp(r)`.
lemma integral_expMeasure_shift {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (k : ℝ → ℝ) :
    ∫ e, (if c < e then k (e - c) else 0) ∂expMeasure r =
      Real.exp (-(r * c)) * ∫ e, k e ∂expMeasure r := by
  rw [integral_expMeasure_eq_setIntegral hr, integral_expMeasure_eq_setIntegral hr]
  have h1 : ∫ e in Set.Ioi 0, r * Real.exp (-(r * e)) * (if c < e then k (e - c) else 0) =
      ∫ e, (Set.Ioi c).indicator (fun e ↦ r * Real.exp (-(r * e)) * k (e - c)) e := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    ext e
    by_cases he : c < e
    · have he0 : 0 < e := lt_of_le_of_lt hc he
      simp [Set.indicator_of_mem (show e ∈ Set.Ioi 0 from he0), he]
    · simp only [Set.indicator, Set.mem_Ioi, he, ite_false, mul_zero]
      split_ifs <;> simp
  have h2 : ∫ e, (Set.Ioi c).indicator (fun e ↦ r * Real.exp (-(r * e)) * k (e - c)) e =
      ∫ x, (Set.Ioi 0).indicator (fun x ↦ r * Real.exp (-(r * (x + c))) * k x) x := by
    rw [← integral_add_right_eq_self _ c]
    congr 1
    ext x
    simp only [Set.indicator, Set.mem_Ioi, add_sub_cancel_right, lt_add_iff_pos_left]
  rw [h1, h2, integral_indicator measurableSet_Ioi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [mul_add, neg_add, Real.exp_add]
  ring

/-! ### Path events at the root -/

-- The counts of the daughters' subtrees after a division with `η` stem daughters: `0`, the
-- count of `L`, or the counts of `L` and `R` added.
noncomputable def daughterCount (d : ℕ) (η : Fin 3) (L R : ℕ → ℝ × Fin 3) (t : ℝ) : ℕ :=
  if η = 0 then 0 else if η = 1 then treeCount d 0 t L else treeCount d 0 t L + treeCount d 0 t R

lemma rootStep_shift {d : ℕ} {x : ℝ × Fin 3} {u : ℝ} (L R : ℕ → ℝ × Fin 3) (s : ℝ) :
    rootStep d x L R (u + s) = rootStep d (x.1 - u, x.2) L R s := by
  have e : (s < x.1 - u) ↔ (u + s < x.1) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have e2 : s - (x.1 - u) = u + s - x.1 := by ring
  simp only [rootStep, e, e2]

lemma rootStep_of_le {d : ℕ} {x : ℝ × Fin 3} {t : ℝ} (L R : ℕ → ℝ × Fin 3) (ht : x.1 ≤ t) :
    rootStep d x L R t = daughterCount d x.2 L R (t - x.1) := by
  simp only [rootStep, daughterCount, not_lt.2 ht, ite_false]

lemma pathEvent_rootStep_of_lt {d : ℕ} {σ u : ℝ} {η : Fin 3} (L R : ℕ → ℝ × Fin 3)
    (hu : u < σ) (hs : List ℝ) (k : ℕ) (ks : List ℕ) :
    PathEvent (rootStep d (σ, η) L R) 0 (u :: hs) (k :: ks) ↔
      k = 1 ∧ PathEvent (rootStep d (σ - u, η) L R) 0 hs ks := by
  rw [pathEvent_cons_cons, zero_add,
    show PathEvent (rootStep d (σ, η) L R) u hs ks ↔
      PathEvent (fun s ↦ rootStep d (σ, η) L R (u + s)) 0 hs ks by rw [pathEvent_shift, add_zero]]
  have h1 : rootStep d (σ, η) L R u = 1 := by simp [rootStep, hu]
  have h2 : (fun s ↦ rootStep d (σ, η) L R (u + s)) = rootStep d (σ - u, η) L R :=
    funext fun s ↦ rootStep_shift L R s
  rw [h1, h2, eq_comm]

lemma pathEvent_rootStep_of_le {d : ℕ} {σ u : ℝ} {η : Fin 3} (L R : ℕ → ℝ × Fin 3)
    (hu : σ ≤ u) {hs : List ℝ} (hhs : ∀ h ∈ hs, 0 ≤ h) (ks : List ℕ) :
    PathEvent (rootStep d (σ, η) L R) 0 (u :: hs) ks ↔
      PathEvent (daughterCount d η L R) 0 ((u - σ) :: hs) ks := by
  have e1 : ∀ X : ℝ → ℕ, PathEvent X 0 (u :: hs) ks ↔ PathEvent X u (0 :: hs) ks := fun X ↦ by
    rw [pathEvent_cons_eq X u 0, add_zero]
  rw [e1, pathEvent_congr (Y := fun t ↦ daughterCount d η L R (-σ + t))
    (fun t ht ↦ by rw [rootStep_of_le L R (show (σ, η).1 ≤ t from hu.trans ht)]; ring_nf)
    (by simpa using hhs), pathEvent_shift, pathEvent_cons_eq]
  ring_nf

/-! ### The law of the truncated counts -/

-- The probability that the `d`-generation truncated count of a tree with independent vertices
-- of law `μ` takes the values `ks` at the times given by the increments `hs` from `0`.
noncomputable def truncProb (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (hs : List ℝ) (ks : List ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ ↦ μ).real {ω | PathEvent (fun t ↦ treeCount d 0 t ω) 0 hs ks}

lemma truncProb_nonneg (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (hs : List ℝ) (ks : List ℕ) : 0 ≤ truncProb μ d hs ks := measureReal_nonneg

lemma measurable_rootStep_uncurry (d : ℕ) :
    Measurable fun q : ℝ × ((ℝ × Fin 3) × ((ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3))) ↦
      rootStep d q.2.1 q.2.2.1 q.2.2.2 q.1 := by
  have hτ : Measurable fun q : ℝ × ((ℝ × Fin 3) × ((ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3))) ↦
      q.2.1.1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hη : Measurable fun q : ℝ × ((ℝ × Fin 3) × ((ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3))) ↦
      q.2.1.2 := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hL : Measurable fun q : ℝ × ((ℝ × Fin 3) × ((ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3))) ↦
      treeCount d 0 (q.1 - q.2.1.1) q.2.2.1 :=
    (measurable_treeCount_uncurry d 0).comp ((measurable_fst.sub hτ).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hR : Measurable fun q : ℝ × ((ℝ × Fin 3) × ((ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3))) ↦
      treeCount d 0 (q.1 - q.2.1.1) q.2.2.2 :=
    (measurable_treeCount_uncurry d 0).comp ((measurable_fst.sub hτ).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact Measurable.ite (measurableSet_lt measurable_fst hτ) measurable_const
    (Measurable.ite (hη (measurableSet_singleton 0)) measurable_const
      (Measurable.ite (hη (measurableSet_singleton 1)) hL (hL.add hR)))

-- **First-division decomposition of the truncated counts.** The probability that the
-- `(d + 1)`-generation count passes through `ks` is the average over the root's lifetime and
-- number of stem daughters `x ∼ μ` of the probability, over the two independent subtrees, of the
-- same event for `rootStep d x`.
lemma truncProb_succ_eq_integral (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (hs : List ℝ) (ks : List ℕ) :
    truncProb μ (d + 1) hs ks =
      ∫ x, ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).real
        {LR | PathEvent (rootStep d x LR.1 LR.2) 0 hs ks} ∂μ := by
  set ν := Measure.infinitePi fun _ : ℕ ↦ μ
  set S : Set ((ℝ × Fin 3) × ((ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3))) :=
    {q | PathEvent (rootStep d q.1 q.2.1 q.2.2) 0 hs ks} with hS_def
  have hS : MeasurableSet S :=
    measurableSet_pathEvent
      (X := fun (q : (ℝ × Fin 3) × ((ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3))) t ↦
        rootStep d q.1 q.2.1 q.2.2 t)
      (fun t ↦ (measurable_rootStep_uncurry d).comp (measurable_const.prodMk measurable_id))
      0 hs ks
  have hR : Measurable fun ω : ℕ → ℝ × Fin 3 ↦ (ω 0, (ω ∘ graft 1, ω ∘ graft 2)) :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_iff.2 fun b ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun b ↦ measurable_pi_apply _))
  have hpre : {ω | PathEvent (fun t ↦ treeCount (d + 1) 0 t ω) 0 hs ks} =
      (fun ω : ℕ → ℝ × Fin 3 ↦ (ω 0, (ω ∘ graft 1, ω ∘ graft 2))) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS_def, treeCount_succ_zero]
  have hsec : Measurable fun x ↦ (ν.prod ν) (Prod.mk x ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  rw [truncProb, hpre, measureReal_def, ← Measure.map_apply hR hS, map_root_subtrees,
    Measure.prod_apply hS, ← integral_toReal hsec.aemeasurable
      (ae_of_all _ fun x ↦ measure_lt_top _ _)]
  rfl

section Subtrees

variable (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ) (hs : List ℝ) (ks : List ℕ)

-- With no stem daughter, the path event of the daughters' count is that of the zero path.
lemma measureReal_daughterCount_zero :
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).real
        {LR | PathEvent (daughterCount d 0 LR.1 LR.2) 0 hs ks} =
      if hs.length = ks.length ∧ ∀ k ∈ ks, k = 0 then 1 else 0 := by
  have h : ∀ L R : ℕ → ℝ × Fin 3, daughterCount d 0 L R = fun _ ↦ 0 := fun L R ↦ by
    funext t
    simp [daughterCount]
  simp only [h, pathEvent_zero_iff]
  split_ifs with hc
  · rw [show {LR : (ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3) |
        hs.length = ks.length ∧ ∀ k ∈ ks, k = 0} = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ hc]
    simp
  · simp [hc]

-- The marginal of the left subtree.
lemma measureReal_prod_left :
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).real
        {LR : (ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3) |
          PathEvent (fun t ↦ treeCount d 0 t LR.1) 0 hs ks} = truncProb μ d hs ks := by
  rw [show {LR : (ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3) |
      PathEvent (fun t ↦ treeCount d 0 t LR.1) 0 hs ks} =
      {ω | PathEvent (fun t ↦ treeCount d 0 t ω) 0 hs ks} ×ˢ Set.univ by ext; simp,
    measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  rfl

-- With one stem daughter, the path event of the daughters' count is that of the left
-- subtree.
lemma measureReal_daughterCount_one :
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).real
        {LR | PathEvent (daughterCount d 1 LR.1 LR.2) 0 hs ks} = truncProb μ d hs ks := by
  have h : ∀ L R : ℕ → ℝ × Fin 3, daughterCount d 1 L R = fun t ↦ treeCount d 0 t L :=
    fun L R ↦ by
      funext t
      simp [daughterCount]
  simp only [h]
  exact measureReal_prod_left μ d hs ks

-- With two stem daughters, the daughters' count is the sum of the counts of the two
-- independent subtrees.
lemma measureReal_daughterCount_two :
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).real
        {LR | PathEvent (daughterCount d 2 LR.1 LR.2) 0 hs ks} =
      ∑ p ∈ listSplits ks, truncProb μ d hs p.1 * truncProb μ d hs p.2 := by
  have h : ∀ L R : ℕ → ℝ × Fin 3, daughterCount d 2 L R =
      (fun t ↦ treeCount d 0 t L) + (fun t ↦ treeCount d 0 t R) := fun L R ↦ by
    funext t
    simp [daughterCount]
  simp only [h]
  have hind := indepFun_prod (μ := Measure.infinitePi fun _ : ℕ ↦ μ)
    (ν := Measure.infinitePi fun _ : ℕ ↦ μ) (measurable_treeCount_path d)
    (measurable_treeCount_path d)
  rw [measureReal_pathEvent_add (X := fun LR : (ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3) ↦
      fun t ↦ treeCount d 0 t LR.1) (Y := fun LR ↦ fun t ↦ treeCount d 0 t LR.2)
    (fun t ↦ (measurable_treeCount d 0 t).comp measurable_fst)
    (fun t ↦ (measurable_treeCount d 0 t).comp measurable_snd) hind]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [measureReal_prod_left]
  congr 1
  rw [show {LR : (ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3) |
      PathEvent (fun t ↦ treeCount d 0 t LR.2) 0 hs p.2} =
      Set.univ ×ˢ {ω | PathEvent (fun t ↦ treeCount d 0 t ω) 0 hs p.2} by ext; simp,
    measureReal_def, Measure.prod_prod, measure_univ, one_mul]
  rfl

end Subtrees

-- The probability, over the two independent subtrees, that `rootStep d x` passes through `ks`
-- at the times given by `hs`.
noncomputable def rootProb (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (x : ℝ × Fin 3) (hs : List ℝ) (ks : List ℕ) : ℝ :=
  ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).real
    {LR | PathEvent (rootStep d x LR.1 LR.2) 0 hs ks}

lemma measurable_rootProb (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (hs : List ℝ) (ks : List ℕ) : Measurable fun x ↦ rootProb μ d x hs ks := by
  have hS : MeasurableSet {q : (ℝ × Fin 3) × ((ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3)) |
      PathEvent (rootStep d q.1 q.2.1 q.2.2) 0 hs ks} :=
    measurableSet_pathEvent
      (X := fun (q : (ℝ × Fin 3) × ((ℕ → ℝ × Fin 3) × (ℕ → ℝ × Fin 3))) t ↦
        rootStep d q.1 q.2.1 q.2.2 t)
      (fun t ↦ (measurable_rootStep_uncurry d).comp (measurable_const.prodMk measurable_id))
      0 hs ks
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

lemma rootProb_nonneg (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (x : ℝ × Fin 3) (hs : List ℝ) (ks : List ℕ) : 0 ≤ rootProb μ d x hs ks :=
  measureReal_nonneg

lemma rootProb_le_one (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (x : ℝ × Fin 3) (hs : List ℝ) (ks : List ℕ) : rootProb μ d x hs ks ≤ 1 :=
  measureReal_le_one

lemma integrable_rootProb (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (hs : List ℝ) (ks : List ℕ) (ρ : Measure (ℝ × Fin 3)) [IsFiniteMeasure ρ] :
    Integrable (fun x ↦ rootProb μ d x hs ks) ρ :=
  Integrable.of_bound (measurable_rootProb μ d hs ks).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (rootProb_nonneg μ d x hs ks)]
      exact rootProb_le_one μ d x hs ks)

section Exponential

variable {lam rPlus rMinus : ℝ} [IsProbabilityMeasure (expMeasure lam)]
  [IsProbabilityMeasure (divisionLaw rPlus rMinus)]

-- The first-division decomposition, integrated over the division outcome.
lemma truncProb_succ_eq_integral_exp (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus)
    (hSum : rPlus + rMinus ≤ 1) (d : ℕ) (hs : List ℝ) (ks : List ℕ) :
    truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) (d + 1) hs ks =
      ∫ σ, (rMinus * rootProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) d (σ, 0) hs ks +
        (1 - rPlus - rMinus) *
          rootProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) d (σ, 1) hs ks +
        rPlus * rootProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) d (σ, 2) hs ks)
        ∂(expMeasure lam) := by
  rw [truncProb_succ_eq_integral]
  change ∫ x, rootProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) d x hs ks
    ∂((expMeasure lam).prod (divisionLaw rPlus rMinus)) = _
  rw [integral_prod _ (integrable_rootProb _ d hs ks _)]
  exact integral_congr_ae (ae_of_all _ fun σ ↦ integral_divisionLaw hPlus hMinus hSum _)

-- **The recursion of the truncated laws.** For a first observation time `u ≥ 0` and
-- nonnegative later increments `hs`, the probability that the `(d + 1)`-generation count passes
-- through `k :: ks` splits at the root's division time `σ ∼ Exp(λ)`: either the root is alive
-- at `u` (probability `e^{-λ u}`, value `1`, and the tree restarts at `u` by memorylessness), or
-- it has divided before `u` into `0`, `1` or `2` stem daughters whose subtrees, with one
-- generation fewer, are observed from `u - σ`.
theorem truncProb_succ_cons (hlam : 0 < lam) (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus)
    (hSum : rPlus + rMinus ≤ 1) (d : ℕ) {u : ℝ} (hu : 0 ≤ u) {hs : List ℝ}
    (hhs : ∀ h ∈ hs, 0 ≤ h) (k : ℕ) (ks : List ℕ) :
    truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) (d + 1) (u :: hs) (k :: ks) =
      (if k = 1 then Real.exp (-(lam * u)) *
        truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) (d + 1) hs ks else 0) +
      ∫ σ in Set.Iic u,
        (rMinus * (if (u :: hs).length = (k :: ks).length ∧ ∀ j ∈ k :: ks, j = 0 then 1 else 0) +
          (1 - rPlus - rMinus) *
            truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) d ((u - σ) :: hs)
              (k :: ks) +
          rPlus * ∑ p ∈ listSplits (k :: ks),
            truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) d ((u - σ) :: hs) p.1 *
              truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) d ((u - σ) :: hs) p.2)
        ∂(expMeasure lam) := by
  set μ := (expMeasure lam).prod (divisionLaw rPlus rMinus) with hμ
  set Ψ : List ℝ → List ℕ → ℝ → ℝ := fun hs ks σ ↦
    rMinus * rootProb μ d (σ, 0) hs ks + (1 - rPlus - rMinus) * rootProb μ d (σ, 1) hs ks +
      rPlus * rootProb μ d (σ, 2) hs ks with hΨ
  have hΨint : ∀ hs ks, Integrable (Ψ hs ks) (expMeasure lam) := fun hs ks ↦ by
    have hc : ∀ η : Fin 3, Integrable (fun σ ↦ rootProb μ d (σ, η) hs ks) (expMeasure lam) :=
      fun η ↦ Integrable.of_bound
        ((measurable_rootProb μ d hs ks).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1 (ae_of_all _ fun σ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (rootProb_nonneg μ d _ hs ks)]
            exact rootProb_le_one μ d _ hs ks)
    exact (((hc 0).const_mul _).add ((hc 1).const_mul _)).add ((hc 2).const_mul _)
  rw [truncProb_succ_eq_integral_exp hPlus hMinus hSum]
  change ∫ σ, Ψ (u :: hs) (k :: ks) σ ∂(expMeasure lam) = _
  have hsplit : ∀ σ, Ψ (u :: hs) (k :: ks) σ = (Set.Ioi u).indicator (Ψ (u :: hs) (k :: ks)) σ +
      (Set.Iic u).indicator (Ψ (u :: hs) (k :: ks)) σ := fun σ ↦ by
    by_cases h : u < σ
    · simp [Set.indicator, h, not_le.2 h]
    · simp [Set.indicator, h, not_lt.1 h]
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add
    ((hΨint _ _).indicator measurableSet_Ioi) ((hΨint _ _).indicator measurableSet_Iic),
    integral_indicator measurableSet_Iic]
  congr 1
  · -- the root is still alive at `u`
    have hpt : ∀ σ, (Set.Ioi u).indicator (Ψ (u :: hs) (k :: ks)) σ =
        if u < σ then (if k = 1 then Ψ hs ks (σ - u) else 0) else 0 := by
      intro σ
      by_cases huσ : u < σ
      · rw [Set.indicator_of_mem (show σ ∈ Set.Ioi u from huσ), ite_eq_left huσ]
        have hr : ∀ η : Fin 3, rootProb μ d (σ, η) (u :: hs) (k :: ks) =
            if k = 1 then rootProb μ d (σ - u, η) hs ks else 0 := by
          intro η
          simp only [rootProb]
          simp_rw [pathEvent_rootStep_of_lt _ _ huσ]
          split_ifs with hk
          · simp [hk]
          · simp [hk]
        simp only [hΨ, hr]
        split_ifs <;> ring
      · rw [Set.indicator_of_notMem (show σ ∉ Set.Ioi u from huσ), ite_eq_right huσ]
    simp_rw [hpt]
    by_cases hk : k = 1
    · simp only [hk, ite_true]
      rw [integral_expMeasure_shift hlam hu, truncProb_succ_eq_integral_exp hPlus hMinus hSum]
    · simp [hk]
  · -- the root has divided by time `u`
    refine setIntegral_congr_fun measurableSet_Iic fun σ hσ ↦ ?_
    have hσu : σ ≤ u := hσ
    have key : ∀ (η : Fin 3) (L R : ℕ → ℝ × Fin 3),
        PathEvent (rootStep d (σ, η) L R) 0 (u :: hs) (k :: ks) ↔
          PathEvent (daughterCount d η L R) 0 ((u - σ) :: hs) (k :: ks) :=
      fun η L R ↦ pathEvent_rootStep_of_le L R hσu hhs (k :: ks)
    simp only [hΨ, rootProb]
    simp_rw [key]
    rw [measureReal_daughterCount_zero, measureReal_daughterCount_one,
      measureReal_daughterCount_two]
    simp
    rfl

end Exponential

/-! ### The Markov products solve the same recursion -/

-- Integrals over `(-∞, u]` against the exponential law of rate `r > 0` are integrals of
-- `r e^{-r σ} f σ` over `[0, u]`.
lemma setIntegral_Iic_expMeasure {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (f : ℝ → ℝ) :
    ∫ σ in Set.Iic u, f σ ∂expMeasure r = ∫ σ in (0 : ℝ)..u, r * Real.exp (-(r * σ)) * f σ := by
  rw [← integral_indicator measurableSet_Iic, integral_expMeasure_eq_setIntegral hr,
    intervalIntegral.integral_of_le hu, ← Set.Ioi_inter_Iic, ← setIntegral_indicator
      measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
  simp only [Set.indicator]
  split_ifs <;> simp

-- **The Markov products solve the recursion of the truncated laws.** With `b = r₊ λ`,
-- `d = r₋ λ`, for `u ≥ 0`, the Markov product from one individual along `u :: hs` and `k :: ks`
-- is `e^{-λ u} δ_{1 k}` times the Markov product along `hs` and `ks`, plus the integral over the
-- first division time `σ ≤ u` of the Markov products from `0`, `1` and `2` individuals weighted by
-- `r₋`, `1 - r₊ - r₋` and `r₊`.
theorem pathProb_one_cons {lam rPlus rMinus : ℝ} (hlam : 0 < lam) (hPlus : 0 ≤ rPlus)
    (hMinus : 0 ≤ rMinus) {u : ℝ} (hu : 0 ≤ u) (hs : List ℝ) (k : ℕ) (ks : List ℕ) :
    pathProb (rPlus * lam) (rMinus * lam) 1 (u :: hs) (k :: ks) =
      (if k = 1 then Real.exp (-(lam * u)) * pathProb (rPlus * lam) (rMinus * lam) 1 hs ks
        else 0) +
      ∫ σ in Set.Iic u,
        (rMinus * pathProb (rPlus * lam) (rMinus * lam) 0 ((u - σ) :: hs) (k :: ks) +
          (1 - rPlus - rMinus) * pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) (k :: ks) +
          rPlus * pathProb (rPlus * lam) (rMinus * lam) 2 ((u - σ) :: hs) (k :: ks))
        ∂(expMeasure lam) := by
  simp only [pathProb_cons_cons]
  rw [setIntegral_Iic_expMeasure hlam hu]
  have hint : (∫ σ in (0 : ℝ)..u, lam * Real.exp (-(lam * σ)) *
      (rMinus * (transitionProb (rPlus * lam) (rMinus * lam) (u - σ) 0 k *
          pathProb (rPlus * lam) (rMinus * lam) k hs ks) +
        (1 - rPlus - rMinus) * (transitionProb (rPlus * lam) (rMinus * lam) (u - σ) 1 k *
          pathProb (rPlus * lam) (rMinus * lam) k hs ks) +
        rPlus * (transitionProb (rPlus * lam) (rMinus * lam) (u - σ) 2 k *
          pathProb (rPlus * lam) (rMinus * lam) k hs ks))) =
      (∫ σ in (0 : ℝ)..u, lam * Real.exp (-(lam * σ)) *
        ((if k = 0 then rMinus else 0) +
          (1 - rPlus - rMinus) * prob (rPlus * lam) (rMinus * lam) (u - σ) k +
          rPlus * transitionProb (rPlus * lam) (rMinus * lam) (u - σ) 2 k)) *
        pathProb (rPlus * lam) (rMinus * lam) k hs ks := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    simp only [transitionProb_one_left, show ∀ t, transitionProb (rPlus * lam) (rMinus * lam) t 0 k
      = if k = 0 then 1 else 0 from fun t ↦ rfl]
    split_ifs <;> ring
  rw [hint, transitionProb_one_left, prob_eq_first_division hPlus hMinus hlam hu]
  by_cases hk : k = 1
  · subst hk
    simp only [↓reduceIte]
    ring
  · simp only [hk, ite_false]
    ring

/-! ### Boxes of values -/

-- The lists of `m` values at most `K`.
def valueBox : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | m + 1, K => ((Finset.range (K + 1)) ×ˢ valueBox m K).image fun p ↦ p.1 :: p.2

lemma mem_valueBox {m K : ℕ} {ks : List ℕ} :
    ks ∈ valueBox m K ↔ ks.length = m ∧ ∀ k ∈ ks, k ≤ K := by
  induction m generalizing ks with
  | zero =>
    simp only [valueBox, Finset.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, -⟩
      exact List.length_eq_zero_iff.1 h
  | succ m ih =>
    simp only [valueBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨k, ks', ⟨hk, hks'⟩, rfl⟩
      obtain ⟨h1, h2⟩ := ih.1 hks'
      exact ⟨by simp [h1], by simpa [Nat.lt_succ_iff.1 hk] using h2⟩
    · rintro ⟨h1, h2⟩
      cases ks with
      | nil => simp at h1
      | cons k ks' =>
        refine ⟨k, ks', ⟨Nat.lt_succ_iff.2 (h2 k (by simp)), ih.2 ⟨by simpa using h1,
          fun j hj ↦ h2 j (by simp [hj])⟩⟩, rfl⟩

lemma sum_valueBox_succ {M : Type*} [AddCommMonoid M] (m K : ℕ) (f : List ℕ → M) :
    ∑ ks ∈ valueBox (m + 1) K, f ks =
      ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox m K, f (k :: ks) := by
  rw [valueBox, Finset.sum_image (fun p _ q _ h ↦ by
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2), Finset.sum_product]

-- The two lists of a split of a list of values at most `K` have values at most `K`.
lemma listSplits_mem_valueBox {K : ℕ} {ks : List ℕ} :
    ∀ {m : ℕ}, ks ∈ valueBox m K → ∀ {p : List ℕ × List ℕ}, p ∈ listSplits ks →
      p.1 ∈ valueBox m K ∧ p.2 ∈ valueBox m K := by
  induction ks with
  | nil =>
    intro m hm p hp
    obtain ⟨h1, -⟩ := mem_valueBox.1 hm
    simp only [listSplits, Finset.mem_singleton] at hp
    subst hp
    simp only [List.length_nil] at h1
    subst h1
    simp [valueBox]
  | cons k ks ih =>
    intro m hm p hp
    obtain ⟨h1, h2⟩ := mem_valueBox.1 hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨ks.length, by simp [← h1]⟩
    have hks : ks ∈ valueBox m' K :=
      mem_valueBox.2 ⟨by simpa using h1, fun j hj ↦ h2 j (by simp [hj])⟩
    have hk : k ≤ K := h2 k (by simp)
    simp only [listSplits, Finset.mem_image, Finset.mem_product, Finset.mem_antidiagonal,
      Prod.exists] at hp
    obtain ⟨i, j, a, c, ⟨hij, hac⟩, rfl⟩ := hp
    obtain ⟨ha, hc⟩ := ih hks hac
    obtain ⟨ha1, ha2⟩ := mem_valueBox.1 ha
    obtain ⟨hc1, hc2⟩ := mem_valueBox.1 hc
    refine ⟨mem_valueBox.2 ⟨by simp [ha1], ?_⟩, mem_valueBox.2 ⟨by simp [hc1], ?_⟩⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact ha2 x hx
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact hc2 x hx

/-! ### Convergence of the truncated laws -/

lemma sum_truncProb_le_one (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (hs : List ℝ) (B : Finset (List ℕ)) : ∑ ks ∈ B, truncProb μ d hs ks ≤ 1 := by
  have hd : (B : Set (List ℕ)).PairwiseDisjoint
      (fun ks ↦ {ω | PathEvent (fun t ↦ treeCount d 0 t ω) 0 hs ks}) := by
    intro a _ c _ hac
    exact Set.disjoint_left.2 fun ω h1 h2 ↦ hac (pathEvent_unique h1 h2)
  have hm : ∀ ks ∈ B, MeasurableSet {ω | PathEvent (fun t ↦ treeCount d 0 t ω) 0 hs ks} :=
    fun ks _ ↦ measurableSet_pathEvent (fun t ↦ measurable_treeCount d 0 t) 0 hs ks
  simp only [truncProb]
  rw [← measureReal_biUnion_finset hd hm]
  exact measureReal_le_one

lemma sum_pathProb_le_one {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (x : ℕ) {hs : List ℝ}
    (hhs : ∀ h ∈ hs, 0 ≤ h) (K : ℕ) :
    ∑ ks ∈ valueBox hs.length K, pathProb b d x hs ks ≤ 1 := by
  induction hs generalizing x with
  | nil => simp [valueBox]
  | cons h hs ih =>
    rw [List.length_cons, sum_valueBox_succ]
    have h0 : 0 ≤ h := hhs h (by simp)
    have hhs' : ∀ h' ∈ hs, 0 ≤ h' := fun h' hh' ↦ hhs h' (by simp [hh'])
    calc ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K, pathProb b d x (h :: hs) (k :: ks)
        = ∑ k ∈ Finset.range (K + 1), transitionProb b d h x k *
            ∑ ks ∈ valueBox hs.length K, pathProb b d k hs ks := by
          simp [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (K + 1), transitionProb b d h x k * 1 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ih k hhs')
            (transitionProb_nonneg hb hd h0 x k)
      _ ≤ 1 := by
          simpa using sum_le_hasSum (Finset.range (K + 1))
            (fun i _ ↦ transitionProb_nonneg hb hd h0 x i) (hasSum_transitionProb hb hd h0 x)

-- The `ℓ¹` distance of two self-convolutions on a box closed under splitting is at most twice
-- the `ℓ¹` distance of the two laws.
lemma sum_abs_sum_listSplits_le (B : Finset (List ℕ))
    (hB : ∀ ks ∈ B, ∀ p ∈ listSplits ks, p.1 ∈ B ∧ p.2 ∈ B) (T M : List ℕ → ℝ)
    (hT : ∀ ks, 0 ≤ T ks) (hM : ∀ ks, 0 ≤ M ks) (hT1 : ∑ ks ∈ B, T ks ≤ 1)
    (hM1 : ∑ ks ∈ B, M ks ≤ 1) :
    ∑ ks ∈ B, |∑ p ∈ listSplits ks, (T p.1 * T p.2 - M p.1 * M p.2)| ≤
      2 * ∑ ks ∈ B, |T ks - M ks| := by
  have hdisj : (B : Set (List ℕ)).PairwiseDisjoint listSplits := by
    intro a _ c _ hac
    refine Finset.disjoint_left.2 fun p hpa hpc ↦ hac ?_
    obtain ⟨-, -, ha⟩ := mem_listSplits.1 (show (p.1, p.2) ∈ listSplits a from hpa)
    obtain ⟨-, -, hc⟩ := mem_listSplits.1 (show (p.1, p.2) ∈ listSplits c from hpc)
    rw [← ha, ← hc]
  have hsub : B.biUnion listSplits ⊆ B ×ˢ B := by
    intro p hp
    obtain ⟨ks, hks, hp⟩ := Finset.mem_biUnion.1 hp
    exact Finset.mem_product.2 (hB ks hks p hp)
  have hE : 0 ≤ ∑ ks ∈ B, |T ks - M ks| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hT0 : 0 ≤ ∑ ks ∈ B, T ks := Finset.sum_nonneg fun _ _ ↦ hT _
  have hM0 : 0 ≤ ∑ ks ∈ B, M ks := Finset.sum_nonneg fun _ _ ↦ hM _
  calc ∑ ks ∈ B, |∑ p ∈ listSplits ks, (T p.1 * T p.2 - M p.1 * M p.2)|
      ≤ ∑ ks ∈ B, ∑ p ∈ listSplits ks, |T p.1 * T p.2 - M p.1 * M p.2| :=
        Finset.sum_le_sum fun ks _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ B.biUnion listSplits, |T p.1 * T p.2 - M p.1 * M p.2| :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ B ×ˢ B, |T p.1 * T p.2 - M p.1 * M p.2| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    _ ≤ ∑ p ∈ B ×ˢ B, (|T p.1 - M p.1| * T p.2 + M p.1 * |T p.2 - M p.2|) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [show T p.1 * T p.2 - M p.1 * M p.2 =
          (T p.1 - M p.1) * T p.2 + M p.1 * (T p.2 - M p.2) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hT _), abs_of_nonneg (hM _)]
    _ = (∑ a ∈ B, |T a - M a|) * ∑ c ∈ B, T c + (∑ a ∈ B, M a) * ∑ c ∈ B, |T c - M c| := by
        rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product, Finset.sum_mul_sum,
          Finset.sum_mul_sum]
    _ ≤ 2 * ∑ ks ∈ B, |T ks - M ks| := by nlinarith

lemma measurable_truncProb_cons (μ : Measure (ℝ × Fin 3)) [IsProbabilityMeasure μ] (d : ℕ)
    (u : ℝ) (hs : List ℝ) (ks : List ℕ) :
    Measurable fun σ ↦ truncProb μ d ((u - σ) :: hs) ks := by
  have hS : MeasurableSet {q : ℝ × (ℕ → ℝ × Fin 3) |
      PathEvent (fun t ↦ treeCount d 0 (u - q.1 + t) q.2) 0 (0 :: hs) ks} :=
    measurableSet_pathEvent (X := fun (q : ℝ × (ℕ → ℝ × Fin 3)) t ↦ treeCount d 0 (u - q.1 + t) q.2)
      (fun t ↦ (measurable_treeCount_uncurry d 0).comp
        (((measurable_const.sub measurable_fst).add measurable_const).prodMk measurable_snd))
      0 (0 :: hs) ks
  have h := (measurable_measure_prodMk_left (ν := Measure.infinitePi fun _ : ℕ ↦ μ)
    hS).ennreal_toReal
  have heq : (fun σ ↦ truncProb μ d ((u - σ) :: hs) ks) = fun σ ↦
      ((Measure.infinitePi fun _ : ℕ ↦ μ) (Prod.mk σ ⁻¹' {q : ℝ × (ℕ → ℝ × Fin 3) |
        PathEvent (fun t ↦ treeCount d 0 (u - q.1 + t) q.2) 0 (0 :: hs) ks})).toReal := by
    funext σ
    simp only [truncProb, measureReal_def]
    congr 2
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [pathEvent_cons_shift]
  rw [heq]
  exact h

lemma continuousOn_pathProb_cons {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (x : ℕ) (u : ℝ)
    (hs : List ℝ) (ks : List ℕ) :
    ContinuousOn (fun σ ↦ pathProb b d x ((u - σ) :: hs) ks) (Set.Iic u) := by
  cases ks with
  | nil => exact continuousOn_const
  | cons k ks =>
    simp only [pathProb_cons_cons]
    intro σ hσ
    have h := (differentiableAt_transitionProb hb hd (sub_nonneg.2 hσ) x k).continuousAt
    exact ((h.comp (continuous_const.sub continuous_id).continuousAt).mul
      continuousAt_const).continuousWithinAt

-- The integral of the Picard bound over the division time.
lemma setIntegral_Iic_expMeasure_pow_le {lam u c : ℝ} (hlam : 0 < lam) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (d : ℕ) :
    ∫ σ in Set.Iic u, 2 * (2 * (2 * lam * (u - σ + c)) ^ d / d.factorial) ∂(expMeasure lam) ≤
      2 * (2 * lam * (u + c)) ^ (d + 1) / (d + 1).factorial -
        2 * (2 * lam * c) ^ (d + 1) / (d + 1).factorial := by
  rw [setIntegral_Iic_expMeasure hlam hu]
  have hF : ∀ σ ∈ Set.uIcc (0 : ℝ) u, HasDerivAt
      (fun σ ↦ -(2 * (2 * lam * (u - σ + c)) ^ (d + 1) / (d + 1).factorial))
      (lam * (2 * (2 * (2 * lam * (u - σ + c)) ^ d / d.factorial))) σ := by
    intro σ _
    have h1 : HasDerivAt (fun σ ↦ 2 * lam * (u - σ + c)) (2 * lam * (-1)) σ := by
      simpa using (((hasDerivAt_id σ).const_sub u).add_const c).const_mul (2 * lam)
    convert ((h1.pow (d + 1)).const_mul 2).div_const ((d + 1).factorial : ℝ) |>.neg using 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hcont : ContinuousOn (fun σ : ℝ ↦ lam * (2 * (2 * (2 * lam * (u - σ + c)) ^ d /
      d.factorial))) (Set.uIcc 0 u) := by fun_prop
  calc ∫ σ in (0 : ℝ)..u, lam * Real.exp (-(lam * σ)) *
        (2 * (2 * (2 * lam * (u - σ + c)) ^ d / d.factorial))
      ≤ ∫ σ in (0 : ℝ)..u, lam * (2 * (2 * (2 * lam * (u - σ + c)) ^ d / d.factorial)) := by
        refine intervalIntegral.integral_mono_on hu ?_ hcont.intervalIntegrable fun σ hσ ↦ ?_
        · have hc' : ContinuousOn (fun σ : ℝ ↦ lam * Real.exp (-(lam * σ)) *
              (2 * (2 * (2 * lam * (u - σ + c)) ^ d / d.factorial))) (Set.uIcc 0 u) := by
            fun_prop
          exact hc'.intervalIntegrable
        · have he : Real.exp (-(lam * σ)) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [hσ.1])
          have hbase : 0 ≤ 2 * lam * (u - σ + c) := by nlinarith [hσ.2]
          have hpos : 0 ≤ 2 * (2 * (2 * lam * (u - σ + c)) ^ d / d.factorial) := by
            positivity
          nlinarith [mul_le_mul_of_nonneg_left he hlam.le]
    _ = _ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
        simp only [sub_self, zero_add, sub_zero]
        ring

-- The exponential law gives no mass to the negative half-line.
lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Set.Iio 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

-- A function bounded on `(-∞, u]` and a.e. strongly measurable there is integrable there
-- against a probability measure.
lemma integrableOn_Iic_of_bound {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {u : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (ρ.restrict (Set.Iic u))) (C : ℝ)
    (hC : ∀ σ ≤ u, |f σ| ≤ C) : IntegrableOn f (Set.Iic u) ρ :=
  Integrable.of_bound hf C ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun σ hσ ↦ by
    rw [Real.norm_eq_abs]
    exact hC σ hσ))

-- The law of one vertex: an exponential lifetime of rate `lam` and, independently, a number of
-- stem daughters of law `divisionLaw rPlus rMinus`.
noncomputable abbrev vertexLaw (lam rPlus rMinus : ℝ) : Measure (ℝ × Fin 3) :=
  (expMeasure lam).prod (divisionLaw rPlus rMinus)

section Picard

variable {lam rPlus rMinus : ℝ} [IsProbabilityMeasure (expMeasure lam)]
  [IsProbabilityMeasure (divisionLaw rPlus rMinus)]

-- **The Picard bound.** For nonnegative increments `hs` and every box of values, the `ℓ¹`
-- distance between the law of the `d`-generation truncated count and the Markov products of the
-- linear birth–death process with `b = r₊ λ`, `d = r₋ λ` from one individual is at most
-- `2 (2 λ T)^d / d!`, where `T` is the last observation time.
theorem sum_abs_truncProb_sub_pathProb_le (hlam : 0 < lam) (hPlus : 0 ≤ rPlus)
    (hMinus : 0 ≤ rMinus) (hSum : rPlus + rMinus ≤ 1) (K d : ℕ) {hs : List ℝ}
    (hhs : ∀ h ∈ hs, 0 ≤ h) :
    ∑ ks ∈ valueBox hs.length K,
      |truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) d hs ks -
        pathProb (rPlus * lam) (rMinus * lam) 1 hs ks| ≤
      2 * (2 * lam * hs.sum) ^ d / d.factorial := by
  have hb : 0 ≤ rPlus * lam := mul_nonneg hPlus hlam.le
  have hd : 0 ≤ rMinus * lam := mul_nonneg hMinus hlam.le
  induction d generalizing hs with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    calc ∑ ks ∈ valueBox hs.length K,
          |truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) 0 hs ks -
            pathProb (rPlus * lam) (rMinus * lam) 1 hs ks|
        ≤ ∑ ks ∈ valueBox hs.length K,
          (truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) 0 hs ks +
            pathProb (rPlus * lam) (rMinus * lam) 1 hs ks) := by
          refine Finset.sum_le_sum fun ks _ ↦ (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (truncProb_nonneg _ _ _ _),
            abs_of_nonneg (pathProb_mem_Icc hb hd 1 hhs ks).1]
      _ ≤ 1 + 1 := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (sum_truncProb_le_one _ _ _ _) (sum_pathProb_le_one hb hd 1 hhs K)
      _ = 2 := by norm_num
  | succ d ihd =>
    induction hs with
    | nil =>
      have h1 : truncProb ((expMeasure lam).prod (divisionLaw rPlus rMinus)) (d + 1) [] [] = 1 := by
        simp [truncProb, PathEvent]
      simp [valueBox, h1]
    | cons u hs ihl =>
      have hu : 0 ≤ u := hhs u (by simp)
      have hhs' : ∀ h ∈ hs, 0 ≤ h := fun h hh ↦ hhs h (by simp [hh])
      have hc0 : 0 ≤ hs.sum := List.sum_nonneg hhs'
      have hw0 : 0 ≤ 1 - rPlus - rMinus := by linarith
      -- the integrands of the two recursions
      set gT : ℝ → ℕ → List ℕ → ℝ := fun σ k ks ↦
        rMinus * (if (u :: hs).length = (k :: ks).length ∧ ∀ j ∈ k :: ks, j = 0 then 1 else 0) +
          (1 - rPlus - rMinus) *
              truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) (k :: ks) +
          rPlus * ∑ p ∈ listSplits (k :: ks),
            truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.1 *
                truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.2 with hgT
      set gM : ℝ → ℕ → List ℕ → ℝ := fun σ k ks ↦
        rMinus * pathProb (rPlus * lam) (rMinus * lam) 0 ((u - σ) :: hs) (k :: ks) +
          (1 - rPlus - rMinus) * pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) (k :: ks) +
          rPlus * pathProb (rPlus * lam) (rMinus * lam) 2 ((u - σ) :: hs) (k :: ks) with hgM
      have hv : ∀ σ ≤ u, ∀ h ∈ (u - σ) :: hs, 0 ≤ h := fun σ hσ h hh ↦ by
        rcases List.mem_cons.1 hh with rfl | hh
        · linarith
        · exact hhs' h hh
      have hgT_int : ∀ k ks, IntegrableOn (fun σ ↦ gT σ k ks) (Set.Iic u) (expMeasure lam) := by
        intro k ks
        refine integrableOn_Iic_of_bound ?_
          (rMinus + (1 - rPlus - rMinus) + rPlus * (listSplits (k :: ks)).card) fun σ _ ↦ ?_
        · simp only [hgT]
          refine Measurable.aestronglyMeasurable ?_
          exact ((measurable_const.add ((measurable_truncProb_cons _ d u hs _).const_mul _)).add
            ((Finset.measurable_sum _ fun p _ ↦ (measurable_truncProb_cons _ d u hs _).mul
              (measurable_truncProb_cons _ d u hs _)).const_mul _))
        · have h1 : ∀ p ∈ listSplits (k :: ks),
            truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.1 *
              truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.2 ∈ Set.Icc (0 : ℝ) 1 :=
            fun p _ ↦ by
            have a0 := truncProb_nonneg (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.1
            have b0 := truncProb_nonneg (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.2
            have a1 : truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.1 ≤
                1 := measureReal_le_one
            have b1 : truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.2 ≤
                1 := measureReal_le_one
            exact ⟨mul_nonneg a0 b0, by nlinarith⟩
          have hS0 := Finset.sum_nonneg fun p hp ↦ (h1 p hp).1
          have hS1 : ∑ p ∈ listSplits (k :: ks),
              truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.1 *
              truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.2 ≤
                  (listSplits (k :: ks)).card := by
            simpa using Finset.sum_le_sum fun p hp ↦ (h1 p hp).2
          have hT0 := truncProb_nonneg (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) (k :: ks)
          have hT1 : truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) (k :: ks) ≤
              1 := measureReal_le_one
          have hI : (if (u :: hs).length = (k :: ks).length ∧ ∀ j ∈ k :: ks, j = 0 then (1 : ℝ)
              else 0) ∈ Set.Icc (0 : ℝ) 1 := by split_ifs <;> simp
          simp only [hgT]
          rw [abs_le]
          constructor <;> nlinarith [hI.1, hI.2]
      have hgM_int : ∀ k ks, IntegrableOn (fun σ ↦ gM σ k ks) (Set.Iic u) (expMeasure lam) := by
        intro k ks
        refine integrableOn_Iic_of_bound ?_ (rMinus + (1 - rPlus - rMinus) + rPlus)
          fun σ hσ ↦ ?_
        · simp only [hgM]
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic
          exact ((continuousOn_const.mul (continuousOn_pathProb_cons hb hd 0 u hs _)).add
            (continuousOn_const.mul (continuousOn_pathProb_cons hb hd 1 u hs _))).add
            (continuousOn_const.mul (continuousOn_pathProb_cons hb hd 2 u hs _))
        · have h0 := pathProb_mem_Icc hb hd 0 (hv σ hσ) (k :: ks)
          have h1 := pathProb_mem_Icc hb hd 1 (hv σ hσ) (k :: ks)
          have h2 := pathProb_mem_Icc hb hd 2 (hv σ hσ) (k :: ks)
          simp only [hgM]
          rw [abs_le]
          constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
      -- the difference of the two recursions
      have hdec : ∀ k ks, truncProb (vertexLaw lam rPlus rMinus) (d + 1) (u :: hs) (k :: ks) -
          pathProb (rPlus * lam) (rMinus * lam) 1 (u :: hs) (k :: ks) =
          (if k = 1 then Real.exp (-(lam * u)) *
              (truncProb (vertexLaw lam rPlus rMinus) (d + 1) hs ks -
            pathProb (rPlus * lam) (rMinus * lam) 1 hs ks) else 0) +
          ∫ σ in Set.Iic u, (gT σ k ks - gM σ k ks) ∂(expMeasure lam) := by
        intro k ks
        rw [integral_sub (hgT_int k ks) (hgM_int k ks),
          truncProb_succ_cons hlam hPlus hMinus hSum d hu hhs' k ks,
          pathProb_one_cons hlam hPlus hMinus hu hs k ks]
        simp only [hgT, hgM]
        split_ifs <;> ring
      -- the pointwise bound on the integrand
      have hpt : ∀ σ ≤ u, ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K,
          |gT σ k ks - gM σ k ks| ≤ 2 * (2 * (2 * lam * (u - σ + hs.sum)) ^ d / d.factorial) := by
        intro σ hσ
        have hE := ihd (hv σ hσ)
        simp only [List.length_cons, List.sum_cons] at hE
        have hdiff : ∀ k ks, gT σ k ks - gM σ k ks =
            (1 - rPlus - rMinus) *
                (truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) (k :: ks) -
              pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) (k :: ks)) +
            rPlus * ∑ p ∈ listSplits (k :: ks),
              (truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.1 *
                  truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.2 -
                pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) p.1 *
                  pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) p.2) := by
          intro k ks
          simp only [hgT, hgM]
          rw [pathProb_zero_left, show (2 : ℕ) = 1 + 1 from rfl, pathProb_add,
            Finset.sum_sub_distrib]
          simp only [List.length_cons]
          ring
        set E := ∑ ks ∈ valueBox (hs.length + 1) K,
          |truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) ks -
            pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) ks| with hE_def
        have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hconv := sum_abs_sum_listSplits_le (valueBox (hs.length + 1) K)
          (fun ks hks p hp ↦ listSplits_mem_valueBox hks hp)
          (truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs))
          (pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs))
          (truncProb_nonneg _ _ _) (fun ks ↦ (pathProb_mem_Icc hb hd 1 (hv σ hσ) ks).1)
          (sum_truncProb_le_one _ _ _ _)
          (by simpa using sum_pathProb_le_one hb hd 1 (hv σ hσ) K)
        calc ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K, |gT σ k ks - gM σ k ks|
            ≤ ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K,
              ((1 - rPlus - rMinus) *
                  |truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) (k :: ks) -
                  pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) (k :: ks)| +
                rPlus * |∑ p ∈ listSplits (k :: ks),
                  (truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.1 *
                      truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.2 -
                    pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) p.1 *
                      pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) p.2)|) := by
              refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ks _ ↦ ?_
              rw [hdiff]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hPlus]
          _ = (1 - rPlus - rMinus) * E + rPlus * ∑ ks ∈ valueBox (hs.length + 1) K,
                |∑ p ∈ listSplits ks,
                  (truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.1 *
                      truncProb (vertexLaw lam rPlus rMinus) d ((u - σ) :: hs) p.2 -
                    pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) p.1 *
                      pathProb (rPlus * lam) (rMinus * lam) 1 ((u - σ) :: hs) p.2)| := by
              rw [hE_def, sum_valueBox_succ, sum_valueBox_succ, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          _ ≤ (1 - rPlus - rMinus) * E + rPlus * (2 * E) := by
              gcongr
          _ ≤ 2 * E := by nlinarith
          _ ≤ 2 * (2 * (2 * lam * (u - σ + hs.sum)) ^ d / d.factorial) := by
              rw [hE_def]
              linarith
      -- integrability of the summed integrand
      have hsum_int : IntegrableOn (fun σ ↦ ∑ k ∈ Finset.range (K + 1),
          ∑ ks ∈ valueBox hs.length K, |gT σ k ks - gM σ k ks|) (Set.Iic u) (expMeasure lam) :=
        integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun ks _ ↦
          ((hgT_int k ks).sub (hgM_int k ks)).abs
      -- the bound, capped below at time `0`
      set B : ℝ → ℝ := fun σ ↦
        2 * (2 * (2 * lam * (u - max σ 0 + hs.sum)) ^ d / d.factorial) with hB
      have hB_int : IntegrableOn B (Set.Iic u) (expMeasure lam) := by
        refine integrableOn_Iic_of_bound (Continuous.aestronglyMeasurable (by fun_prop))
          (2 * (2 * (2 * lam * (u + hs.sum)) ^ d / d.factorial)) fun σ hσ ↦ ?_
        have h1 : 0 ≤ 2 * lam * (u - max σ 0 + hs.sum) := by
          nlinarith [le_max_right σ 0, max_le hσ hu]
        have h2 : 2 * lam * (u - max σ 0 + hs.sum) ≤ 2 * lam * (u + hs.sum) := by
          nlinarith [le_max_right σ 0]
        simp only [hB]
        rw [abs_of_nonneg (by positivity)]
        gcongr
      have hnonneg : ∀ᵐ σ ∂(expMeasure lam), 0 ≤ σ := by
        rw [ae_iff]
        convert expMeasure_Iio_zero lam using 2
        ext σ
        simp [not_le]
      have hle : (fun σ ↦ ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K,
          |gT σ k ks - gM σ k ks|) ≤ᵐ[(expMeasure lam).restrict (Set.Iic u)] B := by
        filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hnonneg]
          with σ hσ hσ0
        simp only [hB, max_eq_left hσ0]
        exact hpt σ hσ
      have hint_bound : ∫ σ in Set.Iic u, ∑ k ∈ Finset.range (K + 1),
          ∑ ks ∈ valueBox hs.length K, |gT σ k ks - gM σ k ks| ∂(expMeasure lam) ≤
          2 * (2 * lam * (u + hs.sum)) ^ (d + 1) / (d + 1).factorial -
            2 * (2 * lam * hs.sum) ^ (d + 1) / (d + 1).factorial := by
        refine (setIntegral_mono_ae_restrict hsum_int hB_int hle).trans ?_
        have hBeq : ∫ σ in Set.Iic u, B σ ∂(expMeasure lam) =
            ∫ σ in Set.Iic u, 2 * (2 * (2 * lam * (u - σ + hs.sum)) ^ d / d.factorial)
              ∂(expMeasure lam) := by
          rw [setIntegral_Iic_expMeasure hlam hu, setIntegral_Iic_expMeasure hlam hu]
          refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
          rw [Set.uIcc_of_le hu] at hσ
          simp only [hB, max_eq_left hσ.1]
        rw [hBeq]
        exact setIntegral_Iic_expMeasure_pow_le hlam hu hc0 d
      -- the part where the root is alive at `u`
      have he1 : Real.exp (-(lam * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have he0 := Real.exp_pos (-(lam * u))
      have hA : ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K,
          |if k = 1 then Real.exp (-(lam * u)) *
              (truncProb (vertexLaw lam rPlus rMinus) (d + 1) hs ks -
            pathProb (rPlus * lam) (rMinus * lam) 1 hs ks) else 0| ≤
          2 * (2 * lam * hs.sum) ^ (d + 1) / (d + 1).factorial := by
        calc _ = ∑ k ∈ Finset.range (K + 1), if k = 1 then ∑ ks ∈ valueBox hs.length K,
              Real.exp (-(lam * u)) * |truncProb (vertexLaw lam rPlus rMinus) (d + 1) hs ks -
                pathProb (rPlus * lam) (rMinus * lam) 1 hs ks| else 0 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              split_ifs <;> simp [abs_mul, abs_of_pos he0]
          _ ≤ ∑ ks ∈ valueBox hs.length K, |truncProb (vertexLaw lam rPlus rMinus) (d + 1) hs ks -
                pathProb (rPlus * lam) (rMinus * lam) 1 hs ks| := by
              rw [Finset.sum_ite_eq']
              split_ifs
              · rw [← Finset.mul_sum]
                exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) he1
              · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          _ ≤ _ := ihl hhs'
      -- assemble
      rw [List.length_cons, sum_valueBox_succ, List.sum_cons]
      calc ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K,
            |truncProb (vertexLaw lam rPlus rMinus) (d + 1) (u :: hs) (k :: ks) -
                pathProb (rPlus * lam) (rMinus * lam) 1 (u :: hs) (k :: ks)|
          ≤ ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K,
            (|if k = 1 then Real.exp (-(lam * u)) *
                (truncProb (vertexLaw lam rPlus rMinus) (d + 1) hs ks -
              pathProb (rPlus * lam) (rMinus * lam) 1 hs ks) else 0| +
              ∫ σ in Set.Iic u, |gT σ k ks - gM σ k ks| ∂(expMeasure lam)) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ks _ ↦ ?_
            rw [hdec]
            exact (abs_add_le _ _).trans (add_le_add le_rfl abs_integral_le_integral_abs)
        _ = (∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K,
              |if k = 1 then Real.exp (-(lam * u)) *
                  (truncProb (vertexLaw lam rPlus rMinus) (d + 1) hs ks -
                pathProb (rPlus * lam) (rMinus * lam) 1 hs ks) else 0|) +
            ∫ σ in Set.Iic u, ∑ k ∈ Finset.range (K + 1), ∑ ks ∈ valueBox hs.length K,
              |gT σ k ks - gM σ k ks| ∂(expMeasure lam) := by
            have hab : ∀ k ks, IntegrableOn (fun σ ↦ |gT σ k ks - gM σ k ks|) (Set.Iic u)
                (expMeasure lam) := fun k ks ↦ ((hgT_int k ks).sub (hgM_int k ks)).abs
            rw [integral_finsetSum (f := fun k σ ↦ ∑ ks ∈ valueBox hs.length K,
                |gT σ k ks - gM σ k ks|) _ fun k _ ↦ integrable_finsetSum _ fun ks _ ↦ hab k ks,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_finsetSum (f := fun ks σ ↦ |gT σ k ks - gM σ k ks|) _
              fun ks _ ↦ hab k ks, ← Finset.sum_add_distrib]
        _ ≤ 2 * (2 * lam * hs.sum) ^ (d + 1) / (d + 1).factorial +
            (2 * (2 * lam * (u + hs.sum)) ^ (d + 1) / (d + 1).factorial -
              2 * (2 * lam * hs.sum) ^ (d + 1) / (d + 1).factorial) := add_le_add hA hint_bound
        _ = 2 * (2 * lam * (u + hs.sum)) ^ (d + 1) / (d + 1).factorial := by ring

end Picard

/-! ### The law of the lineage count -/

-- The truncated counts increase with the number of generations.
lemma treeCount_le_succ (d a : ℕ) (t : ℝ) (ω : ℕ → ℝ × Fin 3) :
    treeCount d a t ω ≤ treeCount (d + 1) a t ω := by
  induction d generalizing a t with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [treeCount_succ, treeCount_succ (d + 1)]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact ih _ _
    · exact Nat.add_le_add (ih _ _) (ih _ _)

lemma treeCount_mono (a : ℕ) (t : ℝ) (ω : ℕ → ℝ × Fin 3) :
    Monotone fun d ↦ treeCount d a t ω :=
  monotone_nat_of_le_succ fun d ↦ treeCount_le_succ d a t ω

-- If the truncated counts of founder `i` are eventually equal to `n`, the lineage count is
-- `n`.
lemma lineageCount_eq_of_eventually {Ω : Type*} {ξ : ℕ × ℕ → Ω → ℝ × Fin 3} {i : ℕ} {t : ℝ}
    {ω : Ω} {n : ℕ} (h : ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedCount ξ d i 0 t ω = n) :
    lineageCount ξ i t ω = n := by
  have hex : ∃ n, ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedCount ξ d i 0 t ω = n := ⟨n, h⟩
  rw [lineageCount, dite_eq_left hex]
  obtain ⟨d₁, hd₁⟩ := hex.choose_spec
  obtain ⟨d₀, hd₀⟩ := h
  rw [← hd₁ (max d₀ d₁) (le_max_right _ _), hd₀ (max d₀ d₁) (le_max_left _ _)]

-- The lineage count of the tree `ω` itself.
noncomputable abbrev treeLineage (t : ℝ) (ω : ℕ → ℝ × Fin 3) : ℕ :=
  lineageCount (fun p (ω : ℕ → ℝ × Fin 3) ↦ ω p.2) 0 t ω

-- The lineage count of founder `i` is the lineage count of its tree `b ↦ ξ (i, b) ω`.
lemma lineageCount_eq_treeLineage {Ω : Type*} (ξ : ℕ × ℕ → Ω → ℝ × Fin 3) (i : ℕ) (t : ℝ)
    (ω : Ω) : lineageCount ξ i t ω = treeLineage t (fun b ↦ ξ (i, b) ω) := by
  have hseq : ∀ d, truncatedCount ξ d i 0 t ω =
      truncatedCount (fun p (ω : ℕ → ℝ × Fin 3) ↦ ω p.2) d 0 0 t (fun b ↦ ξ (i, b) ω) :=
    fun d ↦ truncatedCount_eq_treeCount ξ d i 0 t ω
  by_cases hex : ∃ n, ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedCount ξ d i 0 t ω = n
  · obtain ⟨n, hn⟩ := hex
    rw [lineageCount_eq_of_eventually hn, treeLineage,
      lineageCount_eq_of_eventually (by simpa [hseq] using hn)]
  · have hex' : ¬ ∃ n, ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedCount (fun p (ω : ℕ → ℝ × Fin 3) ↦ ω p.2)
        d 0 0 t (fun b ↦ ξ (i, b) ω) = n := by simpa [hseq] using hex
    simp only [treeLineage, lineageCount]
    rw [dite_eq_right hex, dite_eq_right hex']

lemma measurable_treeLineage (t : ℝ) : Measurable (treeLineage t) := by
  refine measurable_to_countable' fun n ↦ ?_
  have hset : treeLineage t ⁻¹' {n} =
      {ω | ∃ d₀ : ℕ, ∀ d ≥ d₀, treeCount d 0 t ω = n} ∪
        ({ω | ¬ ∃ m, ∃ d₀ : ℕ, ∀ d ≥ d₀, treeCount d 0 t ω = m} ∩ {_ω | n = 0}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_inter_iff]
    by_cases hex : ∃ m, ∃ d₀ : ℕ, ∀ d ≥ d₀, treeCount d 0 t ω = m
    · obtain ⟨m, hm⟩ := hex
      have hL : treeLineage t ω = m := lineageCount_eq_of_eventually (by simpa [treeCount] using hm)
      rw [hL]
      constructor
      · rintro rfl
        exact Or.inl hm
      · rintro (⟨d₀, hd₀⟩ | ⟨h, -⟩)
        · obtain ⟨d₁, hd₁⟩ := hm
          rw [← hd₁ (max d₀ d₁) (le_max_right _ _), hd₀ (max d₀ d₁) (le_max_left _ _)]
        · exact absurd ⟨m, hm⟩ h
    · have hL : treeLineage t ω = 0 := by
        simp only [treeLineage, lineageCount]
        rw [dite_eq_right (by simpa [treeCount] using hex)]
      rw [hL]
      constructor
      · rintro rfl
        exact Or.inr ⟨hex, rfl⟩
      · rintro (h | ⟨-, h⟩)
        · exact absurd ⟨n, h⟩ hex
        · exact h.symm
  rw [hset]
  have hm : ∀ d m, MeasurableSet {ω : ℕ → ℝ × Fin 3 | treeCount d 0 t ω = m} :=
    fun d m ↦ measurable_treeCount d 0 t (measurableSet_singleton m)
  have h1 : ∀ m, MeasurableSet {ω : ℕ → ℝ × Fin 3 | ∃ d₀ : ℕ, ∀ d ≥ d₀, treeCount d 0 t ω = m} :=
    fun m ↦ by
      simp only [Set.ofPred_exists, Set.ofPred_forall]
      exact MeasurableSet.iUnion fun d₀ ↦ MeasurableSet.iInter fun d ↦
        MeasurableSet.iInter fun _ ↦ hm d m
  refine (h1 n).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  have : {ω : ℕ → ℝ × Fin 3 | ¬ ∃ m, ∃ d₀ : ℕ, ∀ d ≥ d₀, treeCount d 0 t ω = m} =
      (⋃ m, {ω | ∃ d₀ : ℕ, ∀ d ≥ d₀, treeCount d 0 t ω = m})ᶜ := by
    ext ω
    simp
  rw [this]
  exact (MeasurableSet.iUnion h1).compl

section Law

open Filter Topology

variable {lam rPlus rMinus : ℝ} [IsProbabilityMeasure (expMeasure lam)]
  [IsProbabilityMeasure (divisionLaw rPlus rMinus)]

-- **The truncated laws converge to the Markov products.**
theorem tendsto_truncProb (hlam : 0 < lam) (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus)
    (hSum : rPlus + rMinus ≤ 1) {hs : List ℝ} (hhs : ∀ h ∈ hs, 0 ≤ h) (ks : List ℕ) :
    Tendsto (fun d ↦ truncProb (vertexLaw lam rPlus rMinus) d hs ks) atTop
      (𝓝 (pathProb (rPlus * lam) (rMinus * lam) 1 hs ks)) := by
  by_cases hlen : hs.length = ks.length
  · have hks : ks ∈ valueBox hs.length ks.sum :=
      mem_valueBox.2 ⟨hlen.symm, fun k hk ↦ List.le_sum_of_mem hk⟩
    have hbound : ∀ d, |truncProb (vertexLaw lam rPlus rMinus) d hs ks -
        pathProb (rPlus * lam) (rMinus * lam) 1 hs ks| ≤
        2 * ((2 * lam * hs.sum) ^ d / d.factorial) := fun d ↦ by
      refine (Finset.single_le_sum (f := fun ks ↦ |truncProb (vertexLaw lam rPlus rMinus) d hs ks -
        pathProb (rPlus * lam) (rMinus * lam) 1 hs ks|) (fun ks _ ↦ abs_nonneg _) hks).trans ?_
      refine (sum_abs_truncProb_sub_pathProb_le hlam hPlus hMinus hSum ks.sum d hhs).trans ?_
      rw [mul_div_assoc]
    have h0 : Tendsto (fun d : ℕ ↦ 2 * ((2 * lam * hs.sum) ^ d / d.factorial)) atTop (𝓝 0) := by
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * lam * hs.sum)).const_mul 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun d ↦ norm_nonneg _) (fun d ↦ by
      rw [Real.norm_eq_abs]
      exact hbound d) h0
  · have hT : ∀ d, truncProb (vertexLaw lam rPlus rMinus) d hs ks = 0 := fun d ↦ by
      rw [truncProb, show {ω : ℕ → ℝ × Fin 3 | PathEvent (fun t ↦ treeCount d 0 t ω) 0 hs ks} = ∅
        from Set.eq_empty_of_forall_notMem fun ω h ↦ hlen h.length_eq]
      simp
    simp only [hT, pathProb_eq_zero_of_length_ne _ _ _ hlen]
    exact tendsto_const_nhds

/-- A monotone sequence of naturals that is bounded above is eventually constant. -/
private lemma exists_eventually_eq_of_monotone {f : ℕ → ℕ} (hf : Monotone f) {K : ℕ}
    (hK : ∀ d, f d ≤ K) : ∃ n, ∃ d₀ : ℕ, ∀ d ≥ d₀, f d = n := by
  have hbdd : BddAbove (Set.range f) := ⟨K, by rintro _ ⟨d, rfl⟩; exact hK d⟩
  obtain ⟨d₀, hd₀⟩ := Nat.sSup_mem (Set.range_nonempty f) hbdd
  exact ⟨_, d₀, fun d hd ↦ le_antisymm (le_csSup hbdd ⟨d, rfl⟩) (hd₀ ▸ hf hd)⟩

-- **Almost sure stabilization.** At every time `t ≥ 0`, almost surely the truncated counts of a
-- tree are eventually equal to its lineage count.
theorem ae_eventually_treeCount_eq (hlam : 0 < lam) (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus)
    (hSum : rPlus + rMinus ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ vertexLaw lam rPlus rMinus), ∃ d₀ : ℕ, ∀ d ≥ d₀,
        treeCount d 0 t ω = treeLineage t ω := by
  set ν := (Measure.infinitePi fun _ : ℕ ↦ vertexLaw lam rPlus rMinus)
  set A : ℕ → ℕ → Set (ℕ → ℝ × Fin 3) := fun K d ↦ {ω | treeCount d 0 t ω ≤ K} with hA
  have hAm : ∀ K d, MeasurableSet (A K d) := fun K d ↦
    measurable_treeCount d 0 t measurableSet_Iic
  have hAanti : ∀ K, Antitone (A K) := fun K d d' hdd' ω hω ↦
    (treeCount_mono 0 t ω hdd').trans hω
  have ht' : ∀ h ∈ [t], 0 ≤ h := by simpa using ht
  have hAreal : ∀ K d, ν.real (A K d) = ∑ k ∈ Finset.range (K + 1),
      truncProb (vertexLaw lam rPlus rMinus) d [t] [k] := by
    intro K d
    have hset : A K d = ⋃ k ∈ Finset.range (K + 1),
        {ω | PathEvent (fun t ↦ treeCount d 0 t ω) 0 [t] [k]} := by
      ext ω
      simp [hA]
    rw [hset, measureReal_biUnion_finset]
    · rfl
    · intro a _ c _ hac
      exact Set.disjoint_left.2 fun ω h1 h2 ↦ hac (by simpa using pathEvent_unique h1 h2)
    · exact fun k _ ↦ measurableSet_pathEvent (fun t ↦ measurable_treeCount d 0 t) 0 [t] [k]
  have hp : ∀ k, pathProb (rPlus * lam) (rMinus * lam) 1 [t] [k] =
      transitionProb (rPlus * lam) (rMinus * lam) t 1 k := fun k ↦ by simp
  have hBreal : ∀ K, ν.real (⋂ d, A K d) =
      ∑ k ∈ Finset.range (K + 1), transitionProb (rPlus * lam) (rMinus * lam) t 1 k := by
    intro K
    have h1 : Tendsto (fun d ↦ ν.real (A K d)) atTop
        (𝓝 (∑ k ∈ Finset.range (K + 1), transitionProb (rPlus * lam) (rMinus * lam) t 1 k)) := by
      simp_rw [hAreal, ← hp]
      exact tendsto_finsetSum _ fun k _ ↦ tendsto_truncProb hlam hPlus hMinus hSum ht' [k]
    have h2 : Tendsto (fun d ↦ ν.real (A K d)) atTop (𝓝 (ν.real (⋂ d, A K d))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_iInter_atTop (fun d ↦ (hAm K d).nullMeasurableSet) (hAanti K)
          ⟨0, measure_ne_top _ _⟩)
    exact tendsto_nhds_unique h2 h1
  have hBmono : Monotone fun K ↦ ⋂ d, A K d := fun K K' hKK' ω hω ↦
    Set.mem_iInter.2 fun d ↦ (Set.mem_iInter.1 hω d).trans hKK'
  have hU : ν.real (⋃ K, ⋂ d, A K d) = 1 := by
    have h1 : Tendsto (fun K ↦ ν.real (⋂ d, A K d)) atTop (𝓝 (ν.real (⋃ K, ⋂ d, A K d))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hBmono)
    have h2 : Tendsto (fun K ↦ ν.real (⋂ d, A K d)) atTop (𝓝 1) := by
      simp_rw [hBreal]
      have hb : 0 ≤ rPlus * lam := mul_nonneg hPlus hlam.le
      have hd : 0 ≤ rMinus * lam := mul_nonneg hMinus hlam.le
      exact ((hasSum_transitionProb hb hd ht 1).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  have hUm : MeasurableSet (⋃ K, ⋂ d, A K d) :=
    MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun d ↦ hAm K d
  have hfull : ∀ᵐ ω ∂ν, ω ∈ ⋃ K, ⋂ d, A K d := by
    rw [ae_iff, ← Set.compl_def, prob_compl_eq_zero_iff hUm, ← ofReal_measureReal, hU,
      ENNReal.ofReal_one]
  filter_upwards [hfull] with ω hω
  obtain ⟨K, hK⟩ := Set.mem_iUnion.1 hω
  obtain ⟨n, d₀, hd₀⟩ := exists_eventually_eq_of_monotone (treeCount_mono 0 t ω)
    (fun d ↦ Set.mem_iInter.1 hK d)
  have hL : treeLineage t ω = n := lineageCount_eq_of_eventually ⟨d₀, hd₀⟩
  exact ⟨d₀, fun d hd ↦ (hd₀ d hd).trans hL.symm⟩

-- Almost surely the path events of the truncated counts at finitely many times are eventually
-- those of the lineage count.
lemma ae_eventually_pathEvent_iff (hlam : 0 < lam) (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus)
    (hSum : rPlus + rMinus ≤ 1) (hs : List ℝ) :
    ∀ (t₀ : ℝ), 0 ≤ t₀ → (∀ h ∈ hs, 0 ≤ h) → ∀ ks : List ℕ, ∀ᵐ ω
        ∂(Measure.infinitePi fun _ : ℕ ↦ vertexLaw lam rPlus rMinus), ∀ᶠ d in atTop,
      (PathEvent (fun t ↦ treeCount d 0 t ω) t₀ hs ks ↔
        PathEvent (fun t ↦ treeLineage t ω) t₀ hs ks) := by
  induction hs with
  | nil =>
    intro t₀ _ _ ks
    exact ae_of_all _ fun ω ↦ Eventually.of_forall fun d ↦ by cases ks <;> exact Iff.rfl
  | cons h hs ih =>
    intro t₀ ht₀ hhs ks
    cases ks with
    | nil => exact ae_of_all _ fun ω ↦ Eventually.of_forall fun d ↦ Iff.rfl
    | cons k ks =>
      have h0 : 0 ≤ h := hhs h (by simp)
      have hstab := ae_eventually_treeCount_eq hlam hPlus hMinus hSum (t := t₀ + h) (by linarith)
      have htail := ih (t₀ + h) (by linarith) (fun h' hh' ↦ hhs h' (by simp [hh'])) ks
      filter_upwards [hstab, htail] with ω h1 h2
      obtain ⟨d₀, hd₀⟩ := h1
      filter_upwards [h2, eventually_ge_atTop d₀] with d hd hdd
      rw [pathEvent_cons_cons, pathEvent_cons_cons, hd₀ d hdd, hd]

-- **The law of the lineage count of one founder.** For nonnegative increments `hs`, the
-- probability that the lineage count of a tree with independent vertices of law
-- `vertexLaw lam rPlus rMinus` passes through `ks` is the Markov product of the linear birth–death
-- process with birth rate `rPlus * lam` and death rate `rMinus * lam` from one individual.
theorem measureReal_pathEvent_treeLineage (hlam : 0 < lam) (hPlus : 0 ≤ rPlus)
    (hMinus : 0 ≤ rMinus) (hSum : rPlus + rMinus ≤ 1) {hs : List ℝ} (hhs : ∀ h ∈ hs, 0 ≤ h)
    (ks : List ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ vertexLaw lam rPlus rMinus).real {ω | PathEvent (fun t ↦
        treeLineage t ω) 0 hs ks} =
      pathProb (rPlus * lam) (rMinus * lam) 1 hs ks := by
  set ν := (Measure.infinitePi fun _ : ℕ ↦ vertexLaw lam rPlus rMinus)
  have hE : ∀ d, MeasurableSet {ω : ℕ → ℝ × Fin 3 | PathEvent (fun t ↦
      treeCount d 0 t ω) 0 hs ks} :=
    fun d ↦ measurableSet_pathEvent (fun t ↦ measurable_treeCount d 0 t) 0 hs ks
  have hL : MeasurableSet {ω : ℕ → ℝ × Fin 3 | PathEvent (fun t ↦ treeLineage t ω) 0 hs ks} :=
    measurableSet_pathEvent (fun t ↦ measurable_treeLineage t) 0 hs ks
  have h1 : Tendsto (fun d ↦ ν.real {ω | PathEvent (fun t ↦ treeCount d 0 t ω) 0 hs ks}) atTop
      (𝓝 (ν.real {ω | PathEvent (fun t ↦ treeLineage t ω) 0 hs ks})) := by
    simp_rw [← integral_indicator_one (hE _), ← integral_indicator_one hL]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun d ↦ (measurable_const.indicator (hE d)).aestronglyMeasurable) (integrable_const 1)
      (fun d ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> simp
    · filter_upwards [ae_eventually_pathEvent_iff hlam hPlus hMinus hSum hs 0 le_rfl hhs ks]
        with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with d hd
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hd.2 h1) h2
      · exact absurd (hd.1 h2) h1
      · rfl
  exact tendsto_nhds_unique h1 (tendsto_truncProb hlam hPlus hMinus hSum hhs ks)

end Law

end WantedExt.Biology.StemCellDivisionWanted
