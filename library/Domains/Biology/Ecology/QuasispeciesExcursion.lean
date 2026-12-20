/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Basic
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Excursion representation of the quasispecies eigenvector

* `quasispecies_excursion` gives the unique stationary vector in terms of expected
  weighted occupations during a return excursion.
-/

@[expose] public section

namespace WantedExt.Biology.QuasispeciesExcursionWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

/-- Mean fitness of a frequency vector `x` under the fitness function `f`:
`∑ v, x v * f v`. -/
def meanFitness (E : Type*) [Fintype E] (f x : E → ℝ) : ℝ :=
  ∑ v, x v * f v

/-- Stationary solutions of Eigen's quasispecies system: probability vectors `x`
with `x u * ∑ v, x v * f v = ∑ v, x v * f v * M v u` for every genotype `u`. -/
def IsQuasispeciesStationary (E : Type*) [Fintype E] (f : E → ℝ) (M : Matrix E E ℝ)
    (x : E → ℝ) : Prop :=
  (∀ u, 0 ≤ x u) ∧ ∑ u, x u = 1 ∧
    ∀ u, x u * ∑ v, x v * f v = ∑ v, x v * f v * M v u

/-- The law of the mutation chain with transition matrix `M` started at `w`.
`S i` is measurable for every `i`, and for every length `n` and path
`p : Fin (n + 1) → E` the finite-dimensional probability is the product of the
transition probabilities along `p` when `p` starts at `w`, and zero otherwise;
for `n = 0` this says `μ(S 0 = w) = 1` (so `S 0 = w` almost surely when `E` is
countable). -/
def IsChainWithTransition (E : Type*) [DecidableEq E] [MeasurableSpace E]
    (M : Matrix E E ℝ) (Ω : Type*) [MeasurableSpace Ω] (S : ℕ → Ω → E)
    (μ : Measure Ω) (w : E) : Prop :=
  (∀ i, Measurable (S i)) ∧
    ∀ (n : ℕ) (p : Fin (n + 1) → E),
      μ (⋂ i : Fin (n + 1), S ↑i ⁻¹' {p i}) =
        (if p 0 = w then (1 : ENNReal) else 0) *
          ∏ i : Fin n, ENNReal.ofReal (M (p i.castSucc) (p i.succ))

/-- First return time `τ_w = inf {n ≥ 1 : S n ω = w}` of the chain to `w`,
the least such `n`, or `0` when the chain never returns. -/
noncomputable def returnTime (E : Type*) (Ω : Type*) (S : ℕ → Ω → E) (w : E)
    (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ S n ω = w then Nat.find h else 0

/-- Fitness weight `λ⁻ⁿ ∏_{k<n} f (S k ω)` of the `n`-th generation of an
excursion: each generation multiplies the weight by the fitness of the current
genotype and divides by the mean fitness `λ`. -/
noncomputable def excursionWeight (E : Type*) (f : E → ℝ) (Ω : Type*)
    (S : ℕ → Ω → E) (lam : ℝ) (ω : Ω) (n : ℕ) : ℝ :=
  (lam ^ n)⁻¹ * ∏ k ∈ Finset.range n, f (S k ω)

/-- Numerator of the excursion formula at `u`: the sum over the excursion from
`w` of the occupation indicator of `u` times the fitness weight. -/
noncomputable def excursionNumerator (E : Type*) [DecidableEq E] (f : E → ℝ)
    (Ω : Type*) (S : ℕ → Ω → E) (w u : E) (lam : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (returnTime E Ω S w ω),
    (if S n ω = u then (1 : ℝ) else 0) * excursionWeight E f Ω S lam ω n

/-- Denominator of the excursion formula: the sum over the excursion from `w`
of the fitness weight. -/
noncomputable def excursionDenominator (E : Type*) (f : E → ℝ) (Ω : Type*)
    (S : ℕ → Ω → E) (w : E) (lam : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (returnTime E Ω S w ω), excursionWeight E f Ω S lam ω n

section Helpers

open Matrix

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {f : E → ℝ} {M : Matrix E E ℝ}

omit [DecidableEq E] in
private lemma stationary_pos {x : E → ℝ} (hx : IsQuasispeciesStationary E f M x)
    (hf : ∀ v, 0 < f v) (hM : ∀ v u, 0 < M v u) :
    (∀ u, 0 < x u) ∧ 0 < meanFitness E f x := by
  obtain ⟨v, -, hv⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hx.1 i)).mp
    (hx.2.1 ▸ zero_lt_one)
  have hlam : 0 < meanFitness E f x := Finset.sum_pos'
    (fun i _ => mul_nonneg (hx.1 i) (hf i).le)
    ⟨v, Finset.mem_univ v, mul_pos hv (hf v)⟩
  refine ⟨fun u => pos_of_mul_pos_left ?_ hlam.le, hlam⟩
  change 0 < x u * ∑ i, x i * f i
  rw [hx.2.2 u]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (mul_nonneg (hx.1 i) (hf i).le) (hM i u).le)
    ⟨v, Finset.mem_univ v, mul_pos (mul_pos hv (hf v)) (hM v u)⟩

omit [DecidableEq E] in
private lemma stationary_existsUnique [Nonempty E] (hf : ∀ u, 0 < f u)
    (hM : ∀ u v, 0 < M u v) (hrow : ∀ u, ∑ v, M u v = 1) :
    ∃! x, IsQuasispeciesStationary E f M x := by
  classical
  let A : Matrix E E ℝ := fun u v => f v * M v u
  have hA (u v) : 0 < A u v := mul_pos (hf v) (hM v u)
  have hirr : A.IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos fun i j => (hA i j).le).2
      fun i j => ⟨1, one_pos, by simpa using hA i j⟩
  obtain ⟨r, y, -, hy, hAy, -⟩ := hirr.perron_frobenius
  let c := ∑ v, y v
  have hc : 0 < c := Finset.sum_pos (fun v _ => hy v) Finset.univ_nonempty
  let x := c⁻¹ • y
  have hxs : ∑ v, x v = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hc.ne'
  have hAx : A *ᵥ x = r • x := by
    rw [show x = c⁻¹ • y from rfl, Matrix.mulVec_smul, hAy, smul_comm]
  have he (u) : ∑ v, x v * f v * M v u = r * x u := by
    calc
      _ = (A *ᵥ x) u := Finset.sum_congr rfl fun v _ => by
        change x v * f v * M v u = (f v * M v u) * x v
        ring
      _ = r * x u := congrFun hAx u
  have hr : meanFitness E f x = r := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => he u)
    rw [Finset.sum_comm, ← Finset.mul_sum, hxs, mul_one] at hs
    simpa only [← Finset.mul_sum, hrow, mul_one, meanFitness] using hs
  have hx : IsQuasispeciesStationary E f M x :=
    ⟨fun v => (mul_pos (inv_pos.2 hc) (hy v)).le, hxs, fun u => by
      rw [he u, ← hr]
      exact mul_comm _ _⟩
  refine ⟨x, hx, fun z hz => ?_⟩
  -- At a largest ratio of two stationary vectors, compare their eigen-equations.
  have compare {b e : E → ℝ} (hb : IsQuasispeciesStationary E f M b)
      (he' : IsQuasispeciesStationary E f M e) :
      meanFitness E f b ≤ meanFitness E f e ∧
        (meanFitness E f b = meanFitness E f e → b = e) := by
    have hbpos := (stationary_pos hb hf hM).1
    have hepos := (stationary_pos he' hf hM).1
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun u => b u / e u)
      Finset.univ_nonempty
    let q := b k / e k
    have hq (v : E) : b v ≤ q * e v := (div_le_iff₀ (hepos v)).1 (hk v (Finset.mem_univ v))
    have hqk : q * e k = b k := div_mul_cancel₀ _ (hepos k).ne'
    let B (v : E) := f v * M v k
    have hB (v : E) : 0 < B v := mul_pos (hf v) (hM v k)
    have hb' : ∑ v, b v * B v = b k * meanFitness E f b := by
      simpa only [B, ← mul_assoc, meanFitness] using (hb.2.2 k).symm
    have hqe : ∑ v, (q * e v) * B v = b k * meanFitness E f e := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [show (∑ v, e v * B v) = e k * meanFitness E f e by
        simpa only [B, ← mul_assoc, meanFitness] using (he'.2.2 k).symm,
        ← mul_assoc, hqk]
    have hle : meanFitness E f b ≤ meanFitness E f e := by
      apply le_of_mul_le_mul_left _ (hbpos k)
      rw [← hb', ← hqe]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hq v) (hB v).le
    refine ⟨hle, fun hmean => ?_⟩
    have heq (v : E) : b v = q * e v := by
      by_contra h
      have hlt := Finset.sum_lt_sum
        (fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_right (hq j) (hB j).le)
        ⟨v, Finset.mem_univ v, mul_lt_mul_of_pos_right (lt_of_le_of_ne (hq v) h) (hB v)⟩
      rw [hb', hqe, hmean] at hlt
      exact (lt_irrefl _) hlt
    have hsum := hb.2.1
    simp_rw [heq, ← Finset.mul_sum, he'.2.1, mul_one] at hsum
    exact funext fun v => by rw [heq v, hsum, one_mul]
  exact (compare hz hx).2 (le_antisymm (compare hz hx).1 (compare hx hz).1)

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {S : ℕ → Ω → E} {μ : Measure Ω}
variable [IsProbabilityMeasure μ] {w : E}

private def cylinder {n : ℕ} (S : ℕ → Ω → E) (p : Fin (n + 1) → E) : Set Ω :=
  ⋂ i : Fin (n + 1), S (i : ℕ) ⁻¹' {p i}

omit [Fintype E] [DecidableEq E] in
private lemma cylinder_measurable (hS : ∀ i, Measurable (S i)) {n : ℕ}
    (p : Fin (n + 1) → E) : MeasurableSet (cylinder S p) :=
  MeasurableSet.iInter fun i => (hS i) (measurableSet_singleton (p i))

omit [DecidableEq E] in
private lemma prefix_integral (hS : ∀ i, Measurable (S i)) {n : ℕ}
    (g : (Fin (n + 1) → E) → ℝ) :
    Integrable (fun ω => g (fun i => S i ω)) μ ∧
      (∫ ω, g (fun i => S i ω) ∂μ) = ∑ p, g p * μ.real (cylinder S p) := by
  classical
  have hdecomp : (fun ω => g (fun i => S i ω)) =
      fun ω => ∑ p, (cylinder S p).indicator (fun _ => g p) ω := by
    funext ω
    rw [Finset.sum_eq_single (fun i : Fin (n + 1) => S i ω)]
    · simp [cylinder, Set.indicator_of_mem]
    · intro p _ hp
      apply Set.indicator_of_notMem
      simpa [cylinder, funext_iff] using (Ne.symm hp)
    · simp
  have hi (p : Fin (n + 1) → E) :
      Integrable ((cylinder S p).indicator (fun _ => g p)) μ :=
    (integrable_const _).indicator (cylinder_measurable hS p)
  rw [hdecomp]
  refine ⟨integrable_finsetSum _ (fun p _ => hi p), ?_⟩
  rw [integral_finsetSum _ (fun p _ => hi p)]
  exact Finset.sum_congr rfl fun p _ => by
    rw [integral_indicator_const _ (cylinder_measurable hS p), smul_eq_mul, mul_comm]

omit [Fintype E] [DiscreteMeasurableSpace E] [IsProbabilityMeasure μ] in
private lemma cylinder_real (hchain : IsChainWithTransition E M Ω S μ w)
    (hM : ∀ v u, 0 ≤ M v u) {n : ℕ} (p : Fin (n + 1) → E) :
    μ.real (cylinder S p) =
      (if p 0 = w then 1 else 0) * ∏ i : Fin n, M (p i.castSucc) (p i.succ) := by
  rw [Measure.real, cylinder, hchain.2 n p, ENNReal.toReal_mul, ENNReal.toReal_prod]
  simp [ENNReal.toReal_ofReal, hM, apply_ite ENNReal.toReal]

omit [Fintype E] [DiscreteMeasurableSpace E] [IsProbabilityMeasure μ] in
private lemma cylinder_snoc (hchain : IsChainWithTransition E M Ω S μ w)
    (hM : ∀ v u, 0 ≤ M v u) {n : ℕ} (p : Fin (n + 1) → E) (z : E) :
    μ.real (cylinder S (Fin.snoc (α := fun _ => E) p z)) =
      μ.real (cylinder S p) * M (p (Fin.last n)) z := by
  rw [cylinder_real hchain hM, cylinder_real hchain hM, Fin.prod_univ_castSucc, mul_assoc]
  have hzero : Fin.snoc (α := fun _ => E) p z 0 = p 0 := by
    change Fin.snoc (α := fun _ => E) p z (Fin.castSucc (0 : Fin (n + 1))) = p 0
    rw [Fin.snoc_castSucc]
  rw [hzero]
  congr 1
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [Fin.snoc_castSucc, hlast, Fin.snoc_last]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    have hi : i.castSucc.succ = i.succ.castSucc := rfl
    rw [hi, Fin.snoc_castSucc, Fin.snoc_castSucc]

private noncomputable def prefixWeight (a : E → ℝ) (w : E) {n : ℕ}
    (p : Fin (n + 1) → E) : ℝ := by
  classical
  exact if ∀ i : Fin n, p i.succ ≠ w then ∏ i : Fin n, a (p i.castSucc) else 0

private noncomputable def term (a : E → ℝ) (S : ℕ → Ω → E) (w u : E) (n : ℕ) (ω : Ω) :
    ℝ :=
  if S n ω = u then prefixWeight a w (fun i : Fin (n + 1) => S i ω) else 0

omit [Fintype E] in
private lemma term_integrable [Finite E] (hS : ∀ i, Measurable (S i)) (a : E → ℝ) (u : E) (n : ℕ) :
    Integrable (term a S w u n) μ := by
  classical
  let _ := Fintype.ofFinite E
  exact (prefix_integral (μ := μ) hS (fun p : Fin (n + 1) → E =>
    if p (Fin.last n) = u then prefixWeight a w p else 0)).1

omit [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E] in
private lemma weight_snoc (a : E → ℝ) {n : ℕ} (p : Fin (n + 1) → E) (z : E) :
    prefixWeight a w (Fin.snoc (α := fun _ => E) p z) =
      if z = w then 0 else prefixWeight a w p * a (p (Fin.last n)) := by
  classical
  have he (i : Fin n) : i.castSucc.succ = i.succ.castSucc := rfl
  have hl : (Fin.last n).succ = Fin.last (n + 1) := rfl
  unfold prefixWeight
  simp only [Fin.forall_fin_succ', Fin.prod_univ_castSucc, he, hl,
    Fin.snoc_castSucc, Fin.snoc_last]
  by_cases h : z = w <;> by_cases hp : ∀ i : Fin n, p i.succ ≠ w <;> simp [h, hp]

private noncomputable def mass (a : E → ℝ) (S : ℕ → Ω → E) (μ : Measure Ω)
    (w : E) (n : ℕ) (u : E) : ℝ := ∫ ω, term a S w u n ω ∂μ

private lemma mass_prefix (hS : ∀ i, Measurable (S i)) (a : E → ℝ) (n : ℕ) (u : E) :
    mass a S μ w n u = ∑ p : Fin (n + 1) → E,
      (if p (Fin.last n) = u then prefixWeight a w p else 0) * μ.real (cylinder S p) :=
  (prefix_integral (μ := μ) hS (fun p : Fin (n + 1) → E =>
    if p (Fin.last n) = u then prefixWeight a w p else 0)).2

omit [Fintype E] [IsProbabilityMeasure μ] in
private lemma mass_zero (hchain : IsChainWithTransition E M Ω S μ w) (a : E → ℝ) (u : E) :
    mass a S μ w 0 u = if u = w then 1 else 0 := by
  have hμ (z : E) : μ.real (S 0 ⁻¹' {z}) = if z = w then 1 else 0 := by
    simpa [Measure.real, apply_ite ENNReal.toReal, Set.iInter_const] using
      congrArg ENNReal.toReal (hchain.2 0 (fun _ => z))
  have hterm : term a S w u 0 = (S 0 ⁻¹' {u}).indicator (fun _ => 1) := by
    funext ω
    by_cases hu : S 0 ω = u
    · rw [Set.indicator_of_mem (show ω ∈ S 0 ⁻¹' {u} from hu)]
      simp [term, prefixWeight, hu]
    · rw [Set.indicator_of_notMem (show ω ∉ S 0 ⁻¹' {u} from hu)]
      simp [term, hu]
  rw [mass, hterm, integral_indicator_const 1 (hchain.1 0 (measurableSet_singleton u)),
    smul_eq_mul, mul_one, hμ]

private lemma mass_succ (hchain : IsChainWithTransition E M Ω S μ w)
    (hM : ∀ v u, 0 ≤ M v u) (a : E → ℝ) (n : ℕ) (u : E) :
    mass a S μ w (n + 1) u =
      if u = w then 0 else ∑ v, mass a S μ w n v * (a v * M v u) := by
  classical
  rw [mass_prefix hchain.1]
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 2) => E)) _ _ (fun _ => rfl),
    Fintype.sum_prod_type_right]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, weight_snoc, cylinder_snoc hchain hM,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hu : u = w
  · simp [hu]
  · simp only [hu, ite_false, mass_prefix hchain.1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

omit [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E] [MeasurableSpace Ω] in
private lemma term_nonneg {a : E → ℝ} (ha : ∀ v, 0 ≤ a v) (n : ℕ) (u : E) (ω : Ω) :
    0 ≤ term a S w u n ω := by
  unfold term prefixWeight
  split_ifs <;> first | exact le_rfl | exact Finset.prod_nonneg (fun i _ => ha _)

omit [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E] [IsProbabilityMeasure μ] in
private lemma mass_nonneg {a : E → ℝ} (ha : ∀ v, 0 ≤ a v) (n : ℕ) (u : E) :
    0 ≤ mass a S μ w n u :=
  integral_nonneg (term_nonneg ha n u)

-- Bound the partial sums by the stationary solution of the killed recurrence.
private lemma occupation_series [Nonempty E] (hchain : IsChainWithTransition E M Ω S μ w)
    (hM : ∀ v u, 0 < M v u) {a y : E → ℝ} (ha : ∀ v, 0 < a v)
    (hy : ∀ v, 0 < y v) (hyw : y w = 1)
    (hstat : ∀ u, ∑ v, y v * (a v * M v u) = y u) :
    (∀ u, Summable (fun n => mass a S μ w n u)) ∧
      ∀ u, ∑' n, mass a S μ w n u = y u := by
  classical
  let m := mass a S μ w
  let A (v u : E) := a v * M v u
  have hA (v u : E) : 0 < A v u := mul_pos (ha v) (hM v u)
  have hm0 : ∀ u, m 0 u = if u = w then 1 else 0 := mass_zero hchain a
  have hstat' (u : E) : ∑ v, y v * A v u = y u := hstat u
  have hmS := mass_succ hchain (fun v u => (hM v u).le) a
  change ∀ n u, m (n + 1) u = if u = w then 0 else ∑ v, m n v * A v u at hmS
  have hm (n u) : 0 ≤ m n u := mass_nonneg (fun v => (ha v).le) n u
  have hb (N : ℕ) (u : E) : ∑ n ∈ Finset.range N, m n u ≤ y u := by
    induction N generalizing u with
    | zero => simpa using (hy u).le
    | succ N ih =>
      rw [Finset.sum_range_succ']
      by_cases hu : u = w
      · subst u
        simp [hm0, hmS, hyw]
      · simp only [hm0, hmS, hu, ite_false, add_zero]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
        calc
          _ ≤ ∑ v, y v * A v u := Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right (ih v) (hA v u).le
          _ = y u := hstat u
  have hs (u : E) : Summable (fun n => m n u) := summable_of_sum_range_le (hm · u) (hb · u)
  refine ⟨hs, ?_⟩
  let z (u : E) := ∑' n, m n u
  have hzy (u : E) : z u ≤ y u :=
    le_of_tendsto' (hs u).hasSum.tendsto_sum_nat (hb · u)
  have hzw : z w = 1 := by
    dsimp only [z]
    rw [(hs w).tsum_eq_zero_add]
    simp [hm0, hmS]
  have hz (u : E) (hu : u ≠ w) : z u = ∑ v, z v * A v u := by
    conv_lhs => dsimp only [z]; rw [(hs u).tsum_eq_zero_add]
    simp only [hm0, hmS, hu, ite_false, zero_add]
    rw [Summable.tsum_finsetSum (fun v _ => (hs v).mul_right _)]
    simp only [tsum_mul_right, z]
  -- A positive maximum of the normalized deficit would strictly shrink,
  -- since the deficit at the return state is zero.
  let d (u : E) := y u - z u
  have hd (u : E) : 0 ≤ d u := sub_nonneg.mpr (hzy u)
  have hdw : d w = 0 := by simp [d, hyw, hzw]
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun u => d u / y u)
    Finset.univ_nonempty
  let c := d k / y k
  have hc (u : E) : d u ≤ c * y u := (div_le_iff₀ (hy u)).1 (hk u (Finset.mem_univ u))
  have hc0 : c ≤ 0 := by
    by_contra! hp
    have hkw : k ≠ w := by
      rintro rfl
      simp [c, hdw] at hp
    have hdk : d k = ∑ v, d v * A v k := by
      simp only [d, sub_mul, Finset.sum_sub_distrib, hstat' k, ← hz k hkw]
    have hlt : ∑ v, d v * A v k < ∑ v, (c * y v) * A v k :=
      Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_right (hc v) (hA v k).le)
        ⟨w, Finset.mem_univ w, mul_lt_mul_of_pos_right
          (by rw [hdw]; exact mul_pos hp (hy w)) (hA w k)⟩
    have he : c * y k = d k := div_mul_cancel₀ _ (hy k).ne'
    have he' : (∑ v, (c * y v) * A v k) = c * y k := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hstat' k]
    exact (lt_irrefl (d k)) (by rwa [← hdk, he', he] at hlt)
  intro u
  change z u = y u
  have := (hc u).trans (mul_nonpos_of_nonpos_of_nonneg hc0 (hy u).le)
  exact le_antisymm (hzy u) (sub_nonpos.mp this)

private lemma ae_returns [Nonempty E] (hchain : IsChainWithTransition E M Ω S μ w)
    (hM : ∀ v u, 0 < M v u) (hrow : ∀ v, ∑ u, M v u = 1) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ, 1 ≤ n ∧ S n ω = w := by
  classical
  obtain ⟨x, hx, -⟩ := stationary_existsUnique (f := fun _ => 1) (fun _ => one_pos) hM hrow
  have hxpos := (stationary_pos hx (fun _ => one_pos) hM).1
  have hmean : meanFitness E (fun _ => 1) x = 1 := by simpa [meanFitness] using hx.2.1
  have hxstat (u) : ∑ v, x v * M v u = x u := by
    have h := (hx.2.2 u).symm
    change (∑ v, x v * 1 * M v u) = x u * meanFitness E (fun _ => 1) x at h
    simpa only [hmean, mul_one] using h
  have hypos (u) : 0 < x u / x w := div_pos (hxpos u) (hxpos w)
  have hstat (u) : ∑ v, (x v / x w) * (1 * M v u) = x u / x w := by
    simp_rw [one_mul, div_mul_eq_mul_div, ← Finset.sum_div, hxstat u]
  obtain ⟨hs, -⟩ := occupation_series hchain hM (fun _ => one_pos) hypos
    (div_self (hxpos w).ne') hstat
  let N : Set Ω := ⋂ i : ℕ, {ω | S (i + 1) ω ≠ w}
  have hN : MeasurableSet N := MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun (hchain.1 (i + 1)) measurable_const).compl
  have hle (n : ℕ) : μ.real N ≤ ∑ u, mass (fun _ => 1) S μ w n u := by
    unfold mass
    rw [← mul_one (μ.real N), ← smul_eq_mul, ← integral_indicator_const 1 hN, ←
      integral_finsetSum _ (fun u _ => term_integrable hchain.1 (fun _ => 1) u n)]
    refine integral_mono ((integrable_const _).indicator hN)
      (integrable_finsetSum _ (fun u _ => term_integrable hchain.1 (fun _ => 1) u n)) ?_
    intro ω
    by_cases hω : ω ∈ N
    · have hsurv (i : Fin n) : S (i.val + 1) ω ≠ w := Set.mem_iInter.1 hω i.val
      simp [Set.indicator_of_mem hω, term, prefixWeight, hsurv]
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg fun u _ => term_nonneg (fun _ => zero_le_one) n u ω
  have hlim := (summable_sum (fun u (_ : u ∈ (Finset.univ : Finset E)) => hs u)).tendsto_atTop_zero
  have hz : μ.real N = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) ENNReal.toReal_nonneg
  rw [ae_iff]
  have hNe : {ω | ¬ ∃ n : ℕ, 1 ≤ n ∧ S n ω = w} = N := by
    ext ω
    simp only [N, Set.mem_ofPred_eq, Set.mem_iInter, not_exists, not_and]
    exact ⟨fun h i => h (i + 1) (by omega), fun h i hi => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact h j⟩
  rw [hNe]
  exact (measureReal_eq_zero_iff (measure_ne_top μ N)).1 hz

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
  [MeasurableSpace Ω] in
private lemma before_return {ω : Ω} (hω : ∃ n : ℕ, 1 ≤ n ∧ S n ω = w) (n : ℕ) :
    (∀ i : Fin n, S (i.val + 1) ω ≠ w) ↔ n < returnTime E Ω S w ω := by
  classical
  rw [returnTime, dite_eq_left hω]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨ht, hstate⟩ := Nat.find_spec hω
    exact h ⟨Nat.find hω - 1, by omega⟩ (by
      have he : Nat.find hω - 1 + 1 = Nat.find hω := by omega
      rw [he]
      exact hstate)
  · intro h i hi
    have hj : Nat.find hω ≤ i.val + 1 :=
      Nat.find_min' hω (m := i.val + 1) ⟨by omega, hi⟩
    have hil := i.isLt
    omega

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
  [MeasurableSpace Ω] in
private lemma normalized_weight {lam : ℝ} (ω : Ω) (n : ℕ) :
    (∏ i : Fin n, (f (S i.val ω) / lam)) = excursionWeight E f Ω S lam ω n := by
  rw [Fin.prod_univ_eq_prod_range (fun k => f (S k ω) / lam)]
  rw [Finset.prod_div_distrib]
  simp [excursionWeight, div_eq_inv_mul]

omit [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E] [MeasurableSpace Ω] in
private lemma term_before_return {lam : ℝ} {ω : Ω}
    (hω : ∃ n : ℕ, 1 ≤ n ∧ S n ω = w) (u : E) (n : ℕ) :
    term (fun v => f v / lam) S w u n ω =
      if n < returnTime E Ω S w ω then
        (if S n ω = u then 1 else 0) * excursionWeight E f Ω S lam ω n else 0 := by
  unfold term prefixWeight
  simp only [Fin.val_succ, Fin.val_castSucc, before_return hω,
    normalized_weight (f := f) (S := S)]
  split_ifs <;> simp

private lemma integrate_excursion [Nonempty E] (hchain : IsChainWithTransition E M Ω S μ w)
    (hM : ∀ v u, 0 < M v u) (hrow : ∀ v, ∑ u, M v u = 1)
    (hf : ∀ v, 0 < f v) {x : E → ℝ} (hx : IsQuasispeciesStationary E f M x) :
    (∀ u, (∫ ω, excursionNumerator E f Ω S w u (meanFitness E f x) ω ∂μ) = x u / x w) ∧
      (∫ ω, excursionDenominator E f Ω S w (meanFitness E f x) ω ∂μ) = 1 / x w := by
  classical
  obtain ⟨hxpos, hlam⟩ := stationary_pos hx hf hM
  let lam := meanFitness E f x
  let a (v : E) := f v / lam
  have ha (v) : 0 < a v := div_pos (hf v) hlam
  have hy (v) : 0 < x v / x w := div_pos (hxpos v) (hxpos w)
  have hstat (u) : ∑ v, (x v / x w) * (a v * M v u) = x u / x w := by
    have he (v) : (x v / x w) * (a v * M v u) =
        (x v * f v * M v u) / (x w * lam) := by
      dsimp [a]
      ring
    simp_rw [he, ← Finset.sum_div, ← hx.2.2 u]
    change (x u * lam) / (x w * lam) = _
    have hlam0 : lam ≠ 0 := hlam.ne'
    field_simp [hlam0, (hxpos w).ne']
  obtain ⟨hs, hv⟩ := occupation_series hchain hM ha hy (div_self (hxpos w).ne') hstat
  have hR := ae_returns hchain hM hrow
  have hi (u : E) (n : ℕ) : Integrable (term a S w u n) μ := term_integrable hchain.1 a u n
  have hnorm (u : E) (n : ℕ) : (∫ ω, ‖term a S w u n ω‖ ∂μ) = mass a S μ w n u := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω =>
      Real.norm_of_nonneg (term_nonneg (fun v => (ha v).le) n u ω)
  refine ⟨fun u => ?_, ?_⟩
  · calc
      _ = ∫ ω, ∑' n, term a S w u n ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [hR] with ω hω
        simp_rw [a, term_before_return hω]
        rw [tsum_eq_sum (s := Finset.range (returnTime E Ω S w ω))]
        · exact Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.mp hn, lam]
        · intro n hn
          simp [Finset.mem_range.not.mp hn]
      _ = _ := by
        rw [← integral_tsum_of_summable_integral_norm (hi u)
          (by simpa only [hnorm] using hs u)]
        exact hv u
  · let g (n : ℕ) (ω : Ω) := ∑ u, term a S w u n ω
    have hgi (n) : Integrable (g n) μ := integrable_finsetSum _ (fun u _ => hi u n)
    have hg (n) : (∫ ω, ‖g n ω‖ ∂μ) = ∑ u, mass a S μ w n u := by
      simp only [Real.norm_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg fun u _ => term_nonneg (fun v => (ha v).le) n u _ : 0 ≤ g n _), g]
      exact integral_finsetSum _ (fun u _ => hi u n)
    have hgs : Summable (fun n => ∫ ω, ‖g n ω‖ ∂μ) := by
      simpa only [hg] using summable_sum (fun u (_ : u ∈ (Finset.univ : Finset E)) => hs u)
    calc
      _ = ∫ ω, ∑' n, g n ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [hR] with ω hω
        have he (n) : g n ω = if n < returnTime E Ω S w ω then
            excursionWeight E f Ω S lam ω n else 0 := by
          simp only [g, a, term_before_return hω]
          split_ifs with h
          · simp
          · simp
        simp_rw [he]
        rw [tsum_eq_sum (s := Finset.range (returnTime E Ω S w ω))]
        · exact Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.mp hn, lam]
        · intro n hn
          simp [Finset.mem_range.not.mp hn]
      _ = ∑' n, ∑ u, mass a S μ w n u := by
        rw [← integral_tsum_of_summable_integral_norm hgi hgs]
        exact tsum_congr fun n => integral_finsetSum _ (fun u _ => hi u n)
      _ = _ := by
        rw [Summable.tsum_finsetSum (fun u _ => hs u)]
        simp_rw [hv, ← Finset.sum_div, hx.2.1]

end Helpers

/-- **Excursion representation of the quasispecies eigenvector.** Let `E` be a
finite nonempty genotype space, `f : E → ℝ` a fitness function with `0 < f u`
for all `u`, and `M` a stochastic mutation matrix with all entries positive
(hypothesis (H)). Then there exists a unique stationary probability vector `x`
of the quasispecies system; and for the mutation chain `(Sₙ)` with transition
matrix `M`, started at any `w ∈ E` with first return time `τ_w`, that solution is the expected
fitness-weighted occupation of each genotype during one excursion from `w`:
`x u` is the ratio of the `E_w`-expectations of the weighted occupation sum
at `u` and of the total weight, with `λ` the mean fitness of `x`.
Taking `w = u`, the numerator is `1`, giving
`x w = 1 / E_w (∑_{n < τ_w} λ⁻ⁿ ∏_{k<n} f (S_k))`.
Nonemptiness of `E` (needed for the existence conclusion) and stochasticity of
`M` (the source's standing mutation-matrix condition, needed for `M` to be a
transition matrix) are assumed. By the Perron–Frobenius theorem (Cerf–Dalmau,
Section 3) this `x` is the normalized left Perron eigenvector of
`fM = (f u * M u v)` and its mean fitness is the Perron eigenvalue; this statement
does not include that.

Source: Raphaël Cerf and Joseba Dalmau, "The quasispecies distribution",
arXiv (2016), Sections 2–3 (quasispecies model, Perron–Frobenius) and
Section 12 (the Perron–Frobenius eigenvector: theorem and corollary),
https://doi.org/10.48550/arXiv.1609.05738. Published version: R. Cerf and
J. Dalmau, "The Quasispecies Equation and Classical Population Models",
Springer (2022), https://doi.org/10.1007/978-3-031-08663-2. -/
public theorem quasispecies_excursion
    (E : Type*) [Fintype E] [Nonempty E] [DecidableEq E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E]
    (f : E → ℝ) (M : Matrix E E ℝ)
    (hf : ∀ u, 0 < f u)
    (hM : ∀ u v, 0 < M u v)
    (hMstoch : ∀ u, ∑ v, M u v = 1)
    (Ω : Type*) [MeasurableSpace Ω]
    (S : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : E)
    (hchain : IsChainWithTransition E M Ω S μ w) :
    (∃! x, IsQuasispeciesStationary E f M x) ∧
      ∀ x, IsQuasispeciesStationary E f M x →
        (∀ u, x u = (∫ ω, excursionNumerator E f Ω S w u (meanFitness E f x) ω ∂μ) /
            (∫ ω, excursionDenominator E f Ω S w (meanFitness E f x) ω ∂μ)) ∧
          x w = 1 / (∫ ω, excursionDenominator E f Ω S w (meanFitness E f x) ω ∂μ)
    := by
  refine ⟨stationary_existsUnique hf hM hMstoch, fun x hx => ?_⟩
  obtain ⟨hn, hd⟩ := integrate_excursion hchain hM hMstoch hf hx
  have hw := ((stationary_pos hx hf hM).1 w).ne'
  refine ⟨fun u => ?_, ?_⟩
  · rw [hn u, hd]
    field_simp [hw]
  · rw [hd]
    simp

end WantedExt.Biology.QuasispeciesExcursionWanted
