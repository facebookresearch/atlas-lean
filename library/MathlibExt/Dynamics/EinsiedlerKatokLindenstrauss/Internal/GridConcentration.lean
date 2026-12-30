/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.GridKernels

/-!
# Conditional measures on orbits do not concentrate

Let `φ` be a measurable flow on a standard Borel probability space, and let a measure-preserving map
`b` with a measurable left inverse double its time. Work under `μ.prod digitMeasure`; a dyadic
interval here means a digit cylinder. If almost no point has conditional mass one in all its own
scale-zero cylinders, then for any `lam, ε > 0` there is a depth `j` such that outside a set of
measure `< ε` every depth-`j` cylinder has scale-zero conditional mass `≤ lam`
(`exists_measurableSet_cylinder_le`). Almost surely the own-cylinder masses are successive products
of stationary factors and tend to zero unless all factors equal one.
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.GridKernels

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open DyadicDigits FiberKernel

variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] {φ : ℝ → α → α}
  {μ : Measure α} [IsProbabilityMeasure μ]

omit [StandardBorelSpace α] [Nonempty α] in
/-- Each digit is a measurable function. -/
private theorem measurable_digit (n : ℤ) : Measurable fun ω : α × (ℤ → Bool) ↦ ω.2 n :=
  (measurable_pi_apply n).comp measurable_snd

/-- The pairs `(x, d)` whose `j` digits below `k` are the first `j` letters of the word `w`. -/
def cylinder (k : ℤ) (j : ℕ) (w : ℕ → Bool) : Set (α × (ℤ → Bool)) :=
  {ω | ∀ i < j, ω.2 (k - 1 - i) = w i}

omit [StandardBorelSpace α] [Nonempty α] in
/-- The sets of points with a given word of digits are measurable. -/
theorem measurableSet_cylinder (k : ℤ) (j : ℕ) (w : ℕ → Bool) :
    MeasurableSet (cylinder (α := α) k j w) := by
  have : cylinder (α := α) k j w = ⋂ (i : ℕ) (_ : i < j), {ω | ω.2 (k - 1 - i) = w i} := by
    ext ω
    simp [cylinder]
  rw [this]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurable_digit (k - 1 - i) (measurableSet_singleton (w i))

/-- The word formed by the digits of a point below `k`. -/
def word (k : ℤ) (ω : α × (ℤ → Bool)) : ℕ → Bool := fun i ↦ ω.2 (k - 1 - i)

/-- The conditional mass, at the scale `k`, of the digit cylinder of depth `j` containing the point.
-/
noncomputable def own (μ : Measure α) [IsProbabilityMeasure μ] (φ : ℝ → α → α) (k : ℤ) (j : ℕ)
    (ω : α × (ℤ → Bool)) : ℝ≥0∞ :=
  gridKernel μ φ k (gridMap φ k ω) (cylinder k j (word k ω))

/-- The conditional masses are at most one. -/
private theorem own_le_one (k : ℤ) (j : ℕ) (ω : α × (ℤ → Bool)) : own μ φ k j ω ≤ 1 := prob_le_one

/-- For fixed `k` and `ω`, `own μ φ k j ω` is nonincreasing as `j` increases and the cylinder
shrinks. -/
private theorem own_antitone (k : ℤ) (ω : α × (ℤ → Bool)) : Antitone fun j ↦ own μ φ k j ω :=
  fun _ _ h ↦ measure_mono fun _ hω' i hi ↦ hω' i (hi.trans_le h)

/-- The conditional masses are measurable functions of the point and its digits. -/
private theorem measurable_own (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (k : ℤ) (j : ℕ) :
    Measurable (own μ φ k j) := by
  have hA : MeasurableSet {p : (α × (ℤ → Bool)) × (α × (ℤ → Bool)) |
      p.2 ∈ cylinder k j (word k p.1)} := by
    have : {p : (α × (ℤ → Bool)) × (α × (ℤ → Bool)) | p.2 ∈ cylinder k j (word k p.1)} =
        ⋂ (i : ℕ) (_ : i < j), {p | p.2.2 (k - 1 - i) = p.1.2 (k - 1 - i)} := by
      ext p
      simp [cylinder, word]
    rw [this]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_eq_fun ?_ ?_
    · exact (measurable_pi_apply (k - 1 - (i : ℤ))).comp measurable_snd.snd
    · exact (measurable_pi_apply (k - 1 - (i : ℤ))).comp measurable_fst.snd
  exact Kernel.measurable_kernel_prodMk_left (κ := (gridKernel μ φ k).comap (gridMap φ k)
    (measurable_gridMap hφ k)) hA

/-- For a measurable flow, almost everywhere under the product measure, `own μ φ k (j + 1)` is the
product of `own μ φ k 1` and `own μ φ (k - 1) j`. -/
private theorem ae_own_succ (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1)
    (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) (k : ℤ) (j : ℕ) :
    ∀ᵐ ω ∂μ.prod digitMeasure, own μ φ k (j + 1) ω = own μ φ k 1 ω * own μ φ (k - 1) j ω := by
  classical
  -- for a fixed word this is conditioning in two steps
  have key : ∀ w : Fin (j + 1) → Bool, ∀ᵐ ω ∂μ.prod digitMeasure,
      ω ∈ {ω : α × (ℤ → Bool) | ω.2 (k - 1) = w 0} →
      gridKernel μ φ k (gridMap φ k ω) (cylinder (k - 1) j (fun i ↦
        if h : i < j then w ⟨i + 1, by omega⟩ else false) ∩ {ω | ω.2 (k - 1) = w 0}) =
      gridKernel μ φ k (gridMap φ k ω) {ω | ω.2 (k - 1) = w 0} *
        gridKernel μ φ (k - 1) (gridMap φ (k - 1) ω) (cylinder (k - 1) j (fun i ↦
          if h : i < j then w ⟨i + 1, by omega⟩ else false)) := by
    intro w
    refine ae_fiberKernel_inter (measurable_gridMap hφ (k - 1)) (measurable_gridMap hφ k)
      (q := fun ω' ↦ (φ (-(dig (ω'.2 (k - 1)) * (2 : ℝ) ^ (k - 1))) ω'.1, trunc (k - 1 + 1) ω'.2))
      ?_ (fun ω ↦ ?_) (E' := {ω' | ω'.2 (k - 1) = w 0}) ?_ ?_
      (Q := fun ω' ↦ (φ (dig (w 0) * (2 : ℝ) ^ (k - 1)) ω'.1,
        Function.update ω'.2 (k - 1) (w 0))) ?_ (fun ω hω ↦ ?_) (measurableSet_cylinder _ _ _)
    · exact (hφ.comp (measurable_fst.prodMk (((measurable_dig.comp
        ((measurable_pi_apply (k - 1)).comp measurable_snd)).mul_const _).neg))).prodMk
        ((measurable_trunc _).comp measurable_snd)
    · have := gridMap_succ hadd (k - 1) ω
      rw [sub_add_cancel] at this ⊢
      exact this
    · exact measurable_digit (k - 1) (measurableSet_singleton (w 0))
    · ext ω
      simp [gridMap, trunc]
    · refine (hφ.comp (measurable_fst.prodMk measurable_const)).prodMk ?_
      refine measurable_pi_iff.2 fun n ↦ ?_
      by_cases hn : n = k - 1
      · subst hn
        simp
      · simpa [Function.update_of_ne hn] using measurable_digit (α := α) n
    · have hω' : ω.2 (k - 1) = w 0 := hω
      have hp : pos k ω.2 = dig (w 0) * (2 : ℝ) ^ (k - 1) + pos (k - 1) ω.2 := by
        have := pos_succ (k - 1) ω.2
        rw [sub_add_cancel, hω'] at this
        exact this
      refine Prod.ext ?_ ?_
      · simp only [gridMap]
        rw [hadd, hp]
        congr 1
        ring
      · funext n
        simp only [gridMap]
        by_cases hn : n = k - 1
        · subst hn
          simp [trunc, hω']
        · rw [Function.update_of_ne hn]
          simp only [trunc]
          by_cases h1 : k ≤ n
          · rw [ite_eq_left h1, ite_eq_left (by omega)]
          · rw [ite_eq_right h1, ite_eq_right (by omega)]
  filter_upwards [ae_all_iff.2 key] with ω hω
  have h := hω (fun i ↦ word k ω i) (by simp [word])
  -- identify the sets for the word of `ω`
  have e1 : cylinder (α := α) (k - 1) j (fun i ↦
      if h : i < j then word k ω ((⟨i + 1, by omega⟩ : Fin (j + 1)) : ℕ) else false) =
      cylinder (k - 1) j (word (k - 1) ω) := by
    ext ω'
    simp only [cylinder, mem_ofPred_eq]
    refine forall₂_congr fun i hi ↦ ?_
    simp only [hi, ↓reduceDIte, word]
    have : k - 1 - ((i + 1 : ℕ) : ℤ) = k - 1 - 1 - i := by push_cast; ring
    rw [this]
  have e2 : {ω' : α × (ℤ → Bool) | ω'.2 (k - 1) = word k ω ((0 : Fin (j + 1)) : ℕ)} =
      cylinder k 1 (word k ω) := by
    ext ω'
    simp only [cylinder, mem_ofPred_eq, Fin.val_zero, Nat.lt_one_iff, forall_eq,
      Nat.cast_zero, sub_zero]
  have e3 : cylinder (α := α) (k - 1) j (word (k - 1) ω) ∩ cylinder k 1 (word k ω) =
      cylinder k (j + 1) (word k ω) := by
    ext ω'
    simp only [cylinder, word, mem_inter_iff, mem_ofPred_eq, Nat.lt_one_iff, forall_eq,
      Nat.cast_zero, sub_zero]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases i with _ | i
      · simpa using h2
      · have := h1 i (by omega)
        have e : k - 1 - ((i + 1 : ℕ) : ℤ) = k - 1 - 1 - i := by push_cast; ring
        rw [e]
        exact this
    · intro h1
      refine ⟨fun i hi ↦ ?_, by simpa using h1 0 (by omega)⟩
      have := h1 (i + 1) (by omega)
      have e : k - 1 - ((i + 1 : ℕ) : ℤ) = k - 1 - 1 - i := by push_cast; ring
      rw [e] at this
      exact this
  rw [e1, e2, e3] at h
  exact h

omit [StandardBorelSpace α] [Nonempty α] in
/-- Let `κ` be a probability measure that gives mass at most `1 / 64` to every digit cylinder of
depth `j` at the scale `k`. A set whose complement has mass at most `1 / 4` contains three points
whose positions at the scale `k` are at distance at least `2 ^ (k - j)` from each other. -/
theorem exists_three_separated {κ : Measure (α × (ℤ → Bool))} [IsProbabilityMeasure κ] {k : ℤ}
    {j : ℕ} (hκ : ∀ w, κ (cylinder k j w) ≤ ENNReal.ofReal (1 / 64)) {S : Set (α × (ℤ → Bool))}
    (hS : κ Sᶜ ≤ ENNReal.ofReal (1 / 4)) : ∃ ω : Fin 3 → α × (ℤ → Bool), (∀ a, ω a ∈ S) ∧
      ∀ a b, a ≠ b → (2 : ℝ) ^ (k - j) ≤ |pos k (ω a).2 - pos k (ω b).2| := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (k - j) := by positivity
  have hval : ∀ n : ℤ, κ {ω | val k j ω.2 = n} ≤ ENNReal.ofReal (1 / 64) := by
    intro n
    by_cases h : ∃ ω₀ : α × (ℤ → Bool), val k j ω₀.2 = n
    · obtain ⟨ω₀, h₀⟩ := h
      refine (measure_mono fun ω hω ↦ ?_).trans (hκ (word k ω₀))
      exact eq_of_val_eq (hω.trans h₀.symm)
    · have : {ω : α × (ℤ → Bool) | val k j ω.2 = n} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ h ⟨ω, hω⟩
      rw [this, measure_empty]
      exact zero_le
  -- the points close to a given one
  set near : α × (ℤ → Bool) → Set (α × (ℤ → Bool)) := fun ω₀ ↦
    {ω | |pos k ω.2 - pos k ω₀.2| < (2 : ℝ) ^ (k - j)} with hnear
  have hnearκ : ∀ ω₀, κ (near ω₀) ≤ ENNReal.ofReal (3 / 64) := by
    intro ω₀
    have hsub : near ω₀ ⊆ {ω | val k j ω.2 = val k j ω₀.2 - 1} ∪
        ({ω | val k j ω.2 = val k j ω₀.2} ∪ {ω | val k j ω.2 = val k j ω₀.2 + 1}) := by
      intro ω hω
      have h3 : |pos k ω.2 - pos k ω₀.2| < (2 : ℝ) ^ (k - j) := hω
      rw [pos_eq_val k j ω.2, pos_eq_val k j ω₀.2, abs_lt] at h3
      have h4 := pos_nonneg (k - j) ω.2
      have h5 := pos_le (k - j) ω.2
      have h6 := pos_nonneg (k - j) ω₀.2
      have h7 := pos_le (k - j) ω₀.2
      have h8 : ((val k j ω.2 : ℝ) - val k j ω₀.2) < 2 := by
        by_contra! hc
        nlinarith [h3.2]
      have h9 : -2 < ((val k j ω.2 : ℝ) - val k j ω₀.2) := by
        by_contra! hc
        nlinarith [h3.1]
      have h8' : val k j ω.2 - val k j ω₀.2 < 2 := by exact_mod_cast h8
      have h9' : -2 < val k j ω.2 - val k j ω₀.2 := by exact_mod_cast h9
      have : val k j ω.2 = val k j ω₀.2 - 1 ∨ val k j ω.2 = val k j ω₀.2 ∨
          val k j ω.2 = val k j ω₀.2 + 1 := by omega
      exact this
    calc κ (near ω₀) ≤ ENNReal.ofReal (1 / 64) + (ENNReal.ofReal (1 / 64) +
          ENNReal.ofReal (1 / 64)) := (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add (hval _) ((measure_union_le _ _).trans (add_le_add (hval _) (hval _)))))
      _ = ENNReal.ofReal (3 / 64) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hpick : ∀ T : Set (α × (ℤ → Bool)), κ T ≤ ENNReal.ofReal (6 / 64) → ∃ ω ∈ S, ω ∉ T := by
    intro T hT
    by_contra! hno
    have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (6 / 64) := by
      rw [← measure_univ (μ := κ)]
      refine (measure_mono fun ω _ ↦ ?_).trans ((measure_union_le Sᶜ T).trans (add_le_add hS hT))
      by_cases h : ω ∈ S
      · exact Or.inr (hno ω h)
      · exact Or.inl h
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h3
    norm_num at h3
  obtain ⟨ω₁, h1S, -⟩ := hpick ∅ (by rw [measure_empty]; exact zero_le)
  obtain ⟨ω₂, h2S, h21⟩ := hpick (near ω₁) ((hnearκ _).trans
    (ENNReal.ofReal_le_ofReal (by norm_num)))
  obtain ⟨ω₃, h3S, h3n⟩ := hpick (near ω₁ ∪ near ω₂) ((measure_union_le _ _).trans
    ((add_le_add (hnearκ _) (hnearκ _)).trans (by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num))))
  have d21 : (2 : ℝ) ^ (k - j) ≤ |pos k ω₂.2 - pos k ω₁.2| := not_lt.1 h21
  have d31 : (2 : ℝ) ^ (k - j) ≤ |pos k ω₃.2 - pos k ω₁.2| := not_lt.1 fun h ↦ h3n (Or.inl h)
  have d32 : (2 : ℝ) ^ (k - j) ≤ |pos k ω₃.2 - pos k ω₂.2| := not_lt.1 fun h ↦ h3n (Or.inr h)
  refine ⟨![ω₁, ω₂, ω₃], fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · fin_cases a
    · exact h1S
    · exact h2S
    · exact h3S
  · fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · rw [abs_sub_comm]; exact d21
    · rw [abs_sub_comm]; exact d31
    · exact d21
    · exact absurd rfl hab
    · rw [abs_sub_comm]; exact d32
    · exact d31
    · exact d32
    · exact absurd rfl hab

/-- For a measurable flow and a measure-preserving time rescaling by `2 ^ p` with a measurable left
inverse, own-cylinder masses agree almost everywhere after shifting the scale by `p`. -/
private theorem ae_own_act (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) {a c : α → α} {p : ℤ}
    (ha : MeasurePreserving a μ μ) (hc : Measurable c) (hca : ∀ x, c (a x) = x)
    (haφ : ∀ r x, a (φ r x) = φ ((2 : ℝ) ^ p * r) (a x)) (k : ℤ) (j : ℕ) :
    ∀ᵐ ω ∂μ.prod digitMeasure, own μ φ (k + p) j (gridAct a p ω) = own μ φ k j ω := by
  filter_upwards [ae_gridKernel_act hφ ha hc hca haφ k] with ω hω
  rw [own, hω, Measure.map_apply (measurePreserving_gridAct ha p).measurable
    (measurableSet_cylinder _ _ _), own]
  congr 1
  ext ω'
  simp only [cylinder, word, mem_preimage, mem_ofPred_eq, gridAct, shiftBy_apply]
  refine forall₂_congr fun i _ ↦ ?_
  have : k + p - 1 - (i : ℤ) - p = k - 1 - i := by ring
  rw [this]

/-- Under the time-doubling hypotheses, for almost every point and digit sequence, at the scale
zero, the mass of the own cylinder of depth `j` is the product of the masses of the own cylinders of
depth one at the first `j` iterates. -/
private theorem ae_own_eq_prod (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1)
    (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) {b c : α → α} (hb : MeasurePreserving b μ μ)
    (hc : Measurable c) (hcb : ∀ x, c (b x) = x)
    (hbφ : ∀ r x, b (φ r x) = φ ((2 : ℝ) ^ (1 : ℤ) * r) (b x)) (j : ℕ) :
    ∀ᵐ ω ∂μ.prod digitMeasure, own μ φ 0 j ω =
      ∏ i ∈ Finset.range j, own μ φ 0 1 ((gridAct b 1)^[i] ω) := by
  induction j with
  | zero =>
    refine Eventually.of_forall fun ω ↦ ?_
    have : cylinder (α := α) 0 0 (word 0 ω) = univ := by
      ext ω'
      simp [cylinder]
    rw [own, this, measure_univ, Finset.range_zero, Finset.prod_empty]
  | succ j ih =>
    filter_upwards [ae_own_succ hφ hadd 0 j, ae_own_act hφ hb hc hcb hbφ (0 - 1) j,
      (measurePreserving_gridAct hb 1).quasiMeasurePreserving.ae ih] with ω h1 h2 h3
    rw [sub_add_cancel] at h2
    rw [h1, ← h2, h3, Finset.prod_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [mul_comm]

/-- A product of factors at most one, infinitely many of them below `q < 1`, tends to zero. -/
private theorem tendsto_prod_zero {g : ℕ → ℝ≥0∞} (hg : ∀ i, g i ≤ 1) {q : ℝ≥0∞} (hq : q < 1)
    (hf : ∃ᶠ i in atTop, g i < q) :
    Tendsto (fun j ↦ ∏ i ∈ Finset.range j, g i) atTop (𝓝 0) := by
  have hanti : Antitone fun j ↦ ∏ i ∈ Finset.range j, g i := antitone_nat_of_succ_le fun j ↦ by
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right' (hg j)
  have hN : ∀ N : ℕ, ∃ j, ∏ i ∈ Finset.range j, g i ≤ q ^ N := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨i, hij, hi⟩ := frequently_atTop.1 hf j
      refine ⟨i + 1, ?_⟩
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul' ((hanti hij).trans hj) hi.le
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨N, hN'⟩ := ((ENNReal.tendsto_nhds_zero.1
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)) ε hε).exists
  obtain ⟨j, hj⟩ := hN N
  filter_upwards [eventually_ge_atTop j] with j' hj'
  exact ((hanti hj').trans hj).trans hN'

/-- Under the time-doubling hypotheses, for almost every point and digit sequence, at the scale
zero, the masses of the own cylinders tend to zero as the depth increases, unless they are all one.
-/
private theorem ae_tendsto_own (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1)
    (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) {b c : α → α} (hb : MeasurePreserving b μ μ)
    (hc : Measurable c) (hcb : ∀ x, c (b x) = x)
    (hbφ : ∀ r x, b (φ r x) = φ ((2 : ℝ) ^ (1 : ℤ) * r) (b x)) :
    ∀ᵐ ω ∂μ.prod digitMeasure, (∀ j, own μ φ 0 j ω = 1) ∨
      Tendsto (fun j ↦ own μ φ 0 j ω) atTop (𝓝 0) := by
  set P := μ.prod digitMeasure with hP
  have hT : MeasurePreserving (gridAct b 1) P P := measurePreserving_gridAct hb 1
  obtain ⟨u, -, hu1, hulim⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ≥0∞) < 1 from one_pos)
  have hrec : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ i : ℕ,
      (gridAct b 1)^[i] ω ∈ {ω | own μ φ 0 1 ω < u n} →
      ∃ᶠ m in atTop, (gridAct b 1)^[m] ω ∈ {ω | own μ φ 0 1 ω < u n} :=
    ae_all_iff.2 fun n ↦ hT.conservative.ae_forall_image_mem_imp_frequently_image_mem
      (measurableSet_lt (measurable_own hφ 0 1) measurable_const).nullMeasurableSet
  filter_upwards [hrec, ae_all_iff.2 fun j ↦ ae_own_eq_prod hφ hadd hb hc hcb hbφ j]
    with ω h1 h2
  simp only [h2]
  by_cases h : ∀ i, own μ φ 0 1 ((gridAct b 1)^[i] ω) = 1
  · exact Or.inl fun j ↦ by simp [h]
  · right
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hlt : own μ φ 0 1 ((gridAct b 1)^[i] ω) < 1 := lt_of_le_of_ne (own_le_one _ _ _) hi
    obtain ⟨n, hn⟩ := (hulim.eventually (lt_mem_nhds hlt)).exists
    exact tendsto_prod_zero (fun i ↦ own_le_one _ _ _) (hu1 n).2 (h1 n i hn)

/-- **No concentration.** Let `φ` be a measurable flow on a standard Borel probability space, and
let `b` be a measure-preserving map with a measurable left inverse that multiplies the time of the
flow by two. Suppose that, for `μ.prod digitMeasure`, the points whose own digit cylinders of every
depth all have conditional mass one, at the scale `0`, form a null set. Then for all `lam > 0` and
`ε > 0` there is `j` such that, outside a set of measure less than `ε`, the conditional measures at
the scale `0` give mass at most `lam` to every digit cylinder of depth `j`. -/
theorem exists_measurableSet_cylinder_le (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1)
    (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) {b c : α → α}
    (hb : MeasurePreserving b μ μ) (hc : Measurable c) (hcb : ∀ x, c (b x) = x)
    (hbφ : ∀ r x, b (φ r x) = φ ((2 : ℝ) ^ (1 : ℤ) * r) (b x))
    (hA : (μ.prod digitMeasure) {ω | ∀ j, own μ φ 0 j ω = 1} = 0) {lam ε : ℝ≥0∞} (hlam : lam ≠ 0)
    (hε : ε ≠ 0) :
    ∃ (j : ℕ) (B : Set (α × (ℤ → Bool))), MeasurableSet B ∧ (μ.prod digitMeasure) B < ε ∧
      ∀ ω ∉ B, ∀ w : ℕ → Bool, gridKernel μ φ 0 (gridMap φ 0 ω) (cylinder 0 j w) ≤ lam := by
  set P := μ.prod digitMeasure with hP
  set S : ℕ → Set (α × (ℤ → Bool)) := fun j ↦ {ω | lam < own μ φ 0 j ω} with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j ↦
    measurableSet_lt measurable_const (measurable_own hφ 0 j)
  have hanti : Antitone S := fun j j' h ω hω ↦ lt_of_lt_of_le hω (own_antitone 0 ω h)
  have hinter : P (⋂ j, S j) = 0 := by
    have h1 : ∀ᵐ ω ∂P, ω ∉ {ω | ∀ j, own μ φ 0 j ω = 1} := measure_eq_zero_iff_ae_notMem.1 hA
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_tendsto_own hφ hadd hb hc hcb hbφ, h1] with ω h2 h3 h4
    rcases h2 with h2 | h2
    · exact h3 h2
    · obtain ⟨j, hj⟩ := (h2.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hlam))).exists
      exact absurd (mem_iInter.1 h4 j) (not_lt.2 hj.le)
  have hlim : Tendsto (fun j ↦ P (S j)) atTop (𝓝 0) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun j ↦ (hSm j).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have hpos : 0 < lam * ε := by
    rw [pos_iff_ne_zero]
    exact mul_ne_zero hlam hε
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  refine ⟨j, toMeasurable P {ω | ∃ w : ℕ → Bool,
    lam < gridKernel μ φ 0 (gridMap φ 0 ω) (cylinder 0 j w)}, measurableSet_toMeasurable _ _, ?_,
    fun ω hω w ↦ ?_⟩
  · rw [measure_toMeasurable]
    -- on the bad set the conditional measure of `S j` is at least `lam`
    have h1 : P {ω | ∃ w : ℕ → Bool, lam < gridKernel μ φ 0 (gridMap φ 0 ω) (cylinder 0 j w)} ≤
        P {ω | lam ≤ gridKernel μ φ 0 (gridMap φ 0 ω) (S j)} := by
      refine measure_mono_ae ?_
      filter_upwards [ae_fiberKernel_fiber (P := P) (measurable_gridMap hφ 0)] with ω hfib hω
      obtain ⟨w, hw⟩ := hω
      refine hw.le.trans ?_
      have hsub : cylinder 0 j w ⊆ S j ∪ {ω' | gridMap φ 0 ω' ≠ gridMap φ 0 ω} := by
        intro ω' hω'
        by_cases h : gridMap φ 0 ω' = gridMap φ 0 ω
        · refine Or.inl ?_
          have hcyl : cylinder (α := α) 0 j (word 0 ω') = cylinder 0 j w := by
            ext ω''
            simp only [cylinder, mem_ofPred_eq]
            exact forall₂_congr fun i hi ↦ by rw [word, hω' i hi]
          change lam < own μ φ 0 j ω'
          rw [own, h, hcyl]
          exact hw
        · exact Or.inr h
      calc gridKernel μ φ 0 (gridMap φ 0 ω) (cylinder 0 j w)
          ≤ gridKernel μ φ 0 (gridMap φ 0 ω) (S j) +
              gridKernel μ φ 0 (gridMap φ 0 ω) {ω' | gridMap φ 0 ω' ≠ gridMap φ 0 ω} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = gridKernel μ φ 0 (gridMap φ 0 ω) (S j) := by
            rw [show gridKernel μ φ 0 (gridMap φ 0 ω) {ω' | gridMap φ 0 ω' ≠ gridMap φ 0 ω} = 0
              from hfib, add_zero]
    have h2 : lam * P {ω | lam ≤ gridKernel μ φ 0 (gridMap φ 0 ω) (S j)} ≤ P (S j) := by
      have h3 := setLIntegral_fiberKernel (P := P) (measurable_gridMap hφ 0) (hSm j) (E := univ)
        MeasurableSet.univ
      rw [Measure.restrict_univ, inter_univ] at h3
      rw [← h3]
      exact mul_meas_ge_le_lintegral ((Kernel.measurable_coe _ (hSm j)).comp
        (measurable_gridMap hφ 0)) lam
    have h4 : lam * P {ω | ∃ w : ℕ → Bool,
        lam < gridKernel μ φ 0 (gridMap φ 0 ω) (cylinder 0 j w)} < lam * ε :=
      (mul_le_mul_right h1 lam).trans_lt (h2.trans_lt hj)
    exact lt_of_mul_lt_mul_left' h4
  · by_contra! h
    exact hω (subset_toMeasurable _ _ ⟨w, h⟩)

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.GridKernels
