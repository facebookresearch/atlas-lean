/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.TubeBootstrap
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm

/-!
# Heterogeneous mean-field SIS threshold with media coverage

`threshold` proves global forward existence, attraction to the infection/media box, and the
stability threshold at the disease-free state, including the dependence on baseline coverage.
-/

@[expose] public section

namespace WantedExt.Biology.HeterogeneousSISMediaWanted

open Filter Topology
open MathlibExt.Analysis.ODE (IsForwardSolution)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- Infection fractions indexed by degree, together with media coverage. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × ℝ

/-- Degree index `k` represents the positive degree `k.val + 1`. -/
def degree {n : ℕ} (k : Fin n) : ℝ := (k.val + 1 : ℕ)

/-- Parameters of the heterogeneous mean-field SIS model with media coverage: the degree
distribution `p` (`p k` for degree index `k`), the transmission rate `beta` (β), the recovery
rate `mu` (μ), the media saturation constant `a`, the media growth rate `omega` (ω), the media
decay rate `lambda` (λ), the baseline media coverage `m0` (m₀) and the node count `N`. -/
structure Params (n : ℕ) where
  p : Fin n → ℝ
  beta : ℝ
  mu : ℝ
  a : ℝ
  omega : ℝ
  lambda : ℝ
  m0 : ℝ
  N : ℕ

/-- Mean degree of the network. -/
def Params.meanDegree {n : ℕ} (P : Params n) : ℝ :=
  ∑ k, degree k * P.p k

/-- Second moment of the degree distribution. -/
def Params.secondMoment {n : ℕ} (P : Params n) : ℝ :=
  ∑ k, degree k ^ 2 * P.p k

/-- Probability that a random edge points to an infected node on an uncorrelated network. -/
noncomputable def Params.theta {n : ℕ} (P : Params n) (i : Fin n → ℝ) : ℝ :=
  (∑ k, degree k * P.p k * i k) / P.meanDegree

/-- Saturating media response `P(M, k) = kM / (a + kM)`. -/
noncomputable def Params.mediaResponse {n : ℕ} (P : Params n) (M : ℝ) (k : Fin n) : ℝ :=
  degree k * M / (P.a + degree k * M)

/-- The infection and media equations: for each degree class `k`,
`di_k/dt = β (1 - P(M, k)) k (1 - i_k) Θ - μ i_k`, and `dM/dt = m₀ + ω N ∑_k p(k) i_k - λ M`
(Wang et al. (2013), model (1)–(2), with `β, μ, a, ω, λ > 0` and `m₀ ≥ 0`). -/
noncomputable def Params.field {n : ℕ} (P : Params n) (x : State n) : State n :=
  (fun k => P.beta * (1 - P.mediaResponse x.2 k) * degree k * (1 - x.1 k) *
      P.theta x.1 - P.mu * x.1 k,
    P.m0 + P.omega * P.N * (∑ k, P.p k * x.1 k) - P.lambda * x.2)

/-- Physical states have infection fractions in `[0, 1]` and nonnegative media coverage. -/
def physicalDomain (n : ℕ) : Set (State n) :=
  {x | (∀ k, x.1 k ∈ Set.Icc (0 : ℝ) 1) ∧ 0 ≤ x.2}

/-- The states with `0 ≤ i_k ≤ 1` for every degree index `k` and
`m₀ / λ ≤ M ≤ (m₀ + ω N) / λ`. -/
def Params.box {n : ℕ} (P : Params n) : Set (State n) :=
  {x | (∀ k, x.1 k ∈ Set.Icc (0 : ℝ) 1) ∧
    x.2 ∈ Set.Icc (P.m0 / P.lambda) ((P.m0 + P.omega * P.N) / P.lambda)}

/-- The disease-free state `E₀ = (0, …, 0, m₀ / λ)`. -/
noncomputable def Params.diseaseFree {n : ℕ} (P : Params n) : State n :=
  (0, P.m0 / P.lambda)

/-- The matrix with entries `F_kj = a β λ d_k d_j p_j / ((a λ + d_k m₀) ⟨k⟩)`, where
`d_k = degree k` and `⟨k⟩` is `meanDegree`. -/
noncomputable def Params.infectionMatrix {n : ℕ} (P : Params n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k j => P.a * P.beta * P.lambda * degree k * degree j * P.p j /
    ((P.a * P.lambda + degree k * P.m0) * P.meanDegree)

/-- The prerequisite next-generation reproduction number specialized to `F` and `V = μI`. -/
noncomputable def Params.reproductionNumber {n : ℕ} (P : Params n) : ℝ :=
  R0 P.infectionMatrix (P.mu • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Lyapunov stability relative to initial states in a specified physical domain. -/
def IsLyapunovStableOn {n : ℕ} (f : State n → State n) (s : Set (State n))
    (xs : State n) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → State n, IsForwardSolution f x → x 0 ∈ s →
    ‖x 0 - xs‖ < δ → ∀ t, 0 ≤ t → ‖x t - xs‖ < ε

open Set
open MathlibExt.Analysis.ODE
open MathlibExt.Analysis.ODE.ComparisonBounds

variable {n : ℕ} {P : Params n}

private lemma degree_pos (k : Fin n) : 0 < degree k := by
  unfold degree
  positivity

private lemma degree_le (k : Fin n) : degree k ≤ n := by
  unfold degree
  exact_mod_cast Nat.succ_le_of_lt k.isLt

private lemma exists_p_pos (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1) :
    ∃ k, 0 < P.p k := by
  by_contra! h
  have hz (k : Fin n) : P.p k = 0 := le_antisymm (h k) (hp k)
  simp [hz] at hsum

private lemma meanDegree_pos (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1) :
    0 < P.meanDegree := by
  obtain ⟨k, hk⟩ := exists_p_pos hp hsum
  exact Finset.sum_pos' (fun j _ => mul_nonneg (degree_pos j).le (hp j))
    ⟨k, Finset.mem_univ _, mul_pos (degree_pos k) hk⟩

private noncomputable def weight (P : Params n) (k : Fin n) : ℝ :=
  degree k * P.p k / P.meanDegree

private lemma weight_nonneg (hp : ∀ k, 0 ≤ P.p k) (hm : 0 < P.meanDegree) (k : Fin n) :
    0 ≤ weight P k := div_nonneg (mul_nonneg (degree_pos k).le (hp k)) hm.le

private lemma sum_weight (hm : 0 < P.meanDegree) : ∑ k, weight P k = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self hm.ne'

private lemma theta_eq (i : Fin n → ℝ) : P.theta i = ∑ k, weight P k * i k := by
  simp only [Params.theta, weight, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma sum_mul_bounds {q i : Fin n → ℝ} (hq : ∀ k, 0 ≤ q k)
    (hs : ∑ k, q k = 1) {b : ℝ} (hi : ∀ k, i k ∈ Icc (0 : ℝ) b) :
    ∑ k, q k * i k ∈ Icc (0 : ℝ) b := by
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (hq k) (hi k).1), ?_⟩
  calc ∑ k, q k * i k ≤ ∑ k, q k * b :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hi k).2 (hq k))
    _ = b := by rw [← Finset.sum_mul, hs, one_mul]

private noncomputable def den (P : Params n) (M : ℝ) (k : Fin n) : ℝ :=
  P.a + degree k * M

private noncomputable def rate (P : Params n) (M : ℝ) (k : Fin n) : ℝ :=
  P.beta * P.a * degree k / den P M k

private lemma den_pos (ha : 0 < P.a) {M : ℝ} (hM : 0 ≤ M) (k : Fin n) :
    0 < den P M k :=
  add_pos_of_pos_of_nonneg ha (mul_nonneg (degree_pos k).le hM)

private lemma rate_nonneg {k : Fin n} (hbeta : 0 < P.beta) (ha : 0 < P.a) {M : ℝ}
    (hM : 0 < den P M k) : 0 ≤ rate P M k :=
  div_nonneg (mul_nonneg (mul_nonneg hbeta.le ha.le) (degree_pos k).le) hM.le

private lemma rate_anti {k : Fin n} (hbeta : 0 < P.beta) (ha : 0 < P.a) {M M' : ℝ}
    (hM : 0 < den P M k) (hle : M ≤ M') : rate P M' k ≤ rate P M k :=
  div_le_div_of_nonneg_left (by exact mul_nonneg (mul_nonneg hbeta.le ha.le) (degree_pos k).le)
    hM (add_le_add_right (mul_le_mul_of_nonneg_left hle (degree_pos k).le) _)

private lemma field_fst (x : State n) (k : Fin n) (hd : den P x.2 k ≠ 0) :
    (P.field x).1 k = rate P x.2 k * (1 - x.1 k) * P.theta x.1 - P.mu * x.1 k := by
  simp only [Params.field, Params.mediaResponse, rate, den] at hd ⊢
  field_simp
  ring

private noncomputable def gain (P : Params n) (x : State n) : ℝ :=
  ∑ k, weight P k * (rate P x.2 k * (1 - x.1 k))

private lemma gain_continuousAt {x : State n} (hd : ∀ k, den P x.2 k ≠ 0) :
    ContinuousAt (gain P) x := by
  have hterm (k : Fin n) :
      ContinuousAt (fun y : State n => weight P k * (rate P y.2 k * (1 - y.1 k))) x := by
    have hk := hd k
    unfold den at hk
    unfold rate den
    fun_prop (disch := assumption)
  unfold gain
  fun_prop

private theorem reproduction_eq_gain (hp : ∀ k, 0 ≤ P.p k) (hm : 0 < P.meanDegree)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a)
    (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0) :
    P.reproductionNumber = gain P P.diseaseFree / P.mu := by
  classical
  let u := rate P (P.m0 / P.lambda)
  let v := weight P
  have hF : P.infectionMatrix = Matrix.vecMulVec u v := by
    ext k j
    have hd := den_pos (P := P) ha (div_nonneg hm0 hlambda.le) k
    have hd' : 0 < P.a * P.lambda + degree k * P.m0 :=
      add_pos_of_pos_of_nonneg (mul_pos ha hlambda) (mul_nonneg (degree_pos k).le hm0)
    have hmul : den P (P.m0 / P.lambda) k * P.lambda =
        P.a * P.lambda + degree k * P.m0 := by
      unfold den
      field_simp
    simp only [Params.infectionMatrix, Matrix.vecMulVec_apply, u, v, rate, weight]
    field_simp
    rw [← hmul]
    ring
  have hInv : (P.mu • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = P.mu⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul, mul_one, inv_mul_cancel₀ hmu.ne', one_smul]
  let L : Matrix (Fin n) Unit ℂ := fun k _ => (u k : ℂ)
  let B : Matrix Unit (Fin n) ℂ := fun _ k => ((v k / P.mu : ℝ) : ℂ)
  have hLB : ((P.infectionMatrix * (P.mu • 1)⁻¹).map (algebraMap ℝ ℂ)) = L * B := by
    rw [hF, hInv, Matrix.mul_smul, mul_one]
    ext k j
    rw [Matrix.mul_apply]
    simp [L, B, Matrix.vecMulVec_apply, div_eq_mul_inv, mul_left_comm, mul_comm]
  have hBL : B * L = (((gain P P.diseaseFree / P.mu) • (1 : Matrix Unit Unit ℝ))).map
      (algebraMap ℝ ℂ) := by
    ext i j
    cases i
    cases j
    rw [Matrix.mul_apply]
    simp only [B, L, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, gain, Params.diseaseFree, Pi.zero_apply, sub_zero]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [u, v]
    ring
  have hgain : 0 ≤ gain P P.diseaseFree / P.mu :=
    div_nonneg (Finset.sum_nonneg fun k _ =>
      mul_nonneg (weight_nonneg hp hm k) (by
        simpa [Params.diseaseFree] using
          rate_nonneg hbeta ha (den_pos (P := P) ha (div_nonneg hm0 hlambda.le) k))) hmu.le
  rw [Params.reproductionNumber, R0, hLB, Matrix.spectralRadius_mul_comm, hBL]
  simpa [R0] using
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg (ι := Unit)
      hgain (γ := 1) one_pos

private theorem reproduction_formula (hp : ∀ k, 0 ≤ P.p k) (hm : 0 < P.meanDegree)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a)
    (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0) :
    P.reproductionNumber = P.a * P.beta * P.lambda / (P.mu * P.meanDegree) *
      (∑ k, degree k ^ 2 * P.p k / (P.a * P.lambda + degree k * P.m0)) := by
  rw [reproduction_eq_gain hp hm hbeta hmu ha hlambda hm0]
  simp only [gain, Params.diseaseFree, Pi.zero_apply, sub_zero, mul_one,
    Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hd := den_pos (P := P) ha (div_nonneg hm0 hlambda.le) k
  have he : P.a * P.lambda + degree k * P.m0 = den P (P.m0 / P.lambda) k * P.lambda := by
    unfold den
    field_simp
  rw [he]
  unfold weight rate
  field_simp


private theorem equilibrium (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0) :
    P.diseaseFree ∈ physicalDomain n ∧ P.field P.diseaseFree = 0 ∧
      (∀ z ∈ physicalDomain n, P.field z = 0 → z.1 = 0 → z = P.diseaseFree) := by
  refine ⟨⟨fun _ => ⟨le_rfl, zero_le_one⟩, div_nonneg hm0 hlambda.le⟩, ?_, ?_⟩
  · apply Prod.ext
    · funext k
      simp [Params.field, Params.diseaseFree, Params.theta]
    · simp [Params.field, Params.diseaseFree, mul_div_cancel₀ _ hlambda.ne']
  · intro z _ hz hi
    apply Prod.ext hi
    have h := congrArg Prod.snd hz
    simp only [Params.field, hi, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      Prod.snd_zero, sub_eq_zero] at h
    exact (eq_div_iff hlambda.ne').2 (by linarith)

private def pack (x : State n) : Option (Fin n) → ℝ :=
  fun j => j.elim x.2 x.1

private def unpack (y : Option (Fin n) → ℝ) : State n :=
  (fun k => y (some k), y none)

private lemma unpack_pack (x : State n) : unpack (pack x) = x := rfl

private lemma pack_unpacked_box {y : Option (Fin n) → ℝ} {B : ℝ} :
    y ∈ Icc 0 (pack ((fun _ => 1), B) : Option (Fin n) → ℝ) ↔
      unpack y ∈ physicalDomain n ∧ (unpack y).2 ≤ B := by
  constructor
  · intro hy
    exact ⟨⟨fun k => ⟨hy.1 (some k), hy.2 (some k)⟩, hy.1 none⟩, hy.2 none⟩
  · rintro ⟨hy, hB⟩
    exact ⟨fun j => j.casesOn hy.2 (fun k => (hy.1 k).1),
      fun j => j.casesOn hB (fun k => (hy.1 k).2)⟩

private lemma prevalence_bounds (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1)
    {x : State n} (hx : x ∈ physicalDomain n) :
    ∑ k, P.p k * x.1 k ∈ Icc (0 : ℝ) 1 :=
  sum_mul_bounds hp hsum hx.1

private lemma theta_bounds (hp : ∀ k, 0 ≤ P.p k) (hm : 0 < P.meanDegree)
    {x : State n} (hx : x ∈ physicalDomain n) : P.theta x.1 ∈ Icc (0 : ℝ) 1 := by
  rw [theta_eq]
  exact sum_mul_bounds (weight_nonneg hp hm) (sum_weight hm) hx.1

private lemma packed_field_contDiffOn (B : ℝ) (ha : 0 < P.a) :
    ContDiffOn ℝ 1 (fun y => pack (P.field (unpack y))) (Icc 0 (pack ((fun _ => 1), B))) := by
  apply contDiffOn_pi.mpr
  intro j
  cases j with
  | none =>
    change ContDiffOn ℝ 1 (fun y : Option (Fin n) → ℝ =>
      P.m0 + P.omega * P.N * (∑ k, P.p k * y (some k)) - P.lambda * y none) _
    fun_prop
  | some k =>
    change ContDiffOn ℝ 1 (fun y : Option (Fin n) → ℝ =>
      P.beta * (1 - degree k * y none / (P.a + degree k * y none)) * degree k *
        (1 - y (some k)) * ((∑ j, degree j * P.p j * y (some j)) / P.meanDegree) -
        P.mu * y (some k)) _
    fun_prop (disch := first | exact fun y hy => (den_pos ha (hy.1 none) k).ne' | positivity)

private theorem exists_trapped (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a) (homega : 0 < P.omega)
    (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0) {x₀ : State n} (hx₀ : x₀ ∈ physicalDomain n) :
    ∃ x : ℝ → State n, IsForwardSolution P.field x ∧ x 0 = x₀ ∧
      ∀ t, 0 ≤ t → x t ∈ physicalDomain n ∧
        (x t).2 ≤ max x₀.2 ((P.m0 + P.omega * P.N) / P.lambda) := by
  let B := max x₀.2 ((P.m0 + P.omega * P.N) / P.lambda)
  let hi : Option (Fin n) → ℝ := pack ((fun _ => 1), B)
  have hcap : (P.m0 + P.omega * P.N) / P.lambda ≤ B := le_max_right _ _
  have hB : 0 ≤ B := hx₀.2.trans (le_max_left _ _)
  have hhi : (0 : Option (Fin n) → ℝ) ≤ hi := by
    intro j
    cases j
    · exact hB
    · exact zero_le_one
  obtain ⟨K, hK⟩ := (packed_field_contDiffOn B ha).exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 hi) isCompact_Icc
  have hin : ∀ y ∈ Icc 0 hi, ∀ j,
      (y j = 0 → 0 ≤ pack (P.field (unpack y)) j) ∧
        (y j = hi j → pack (P.field (unpack y)) j ≤ 0) := by
    intro y hy j
    have hy' := (pack_unpacked_box.mp hy).1
    cases j with
    | none =>
      change (y none = 0 → 0 ≤ P.m0 + P.omega * P.N * (∑ k, P.p k * y (some k)) -
          P.lambda * y none) ∧
        (y none = B → P.m0 + P.omega * P.N * (∑ k, P.p k * y (some k)) -
          P.lambda * y none ≤ 0)
      have hs := prevalence_bounds hp hsum hy'
      have hωN : 0 ≤ P.omega * P.N := by positivity
      refine ⟨fun he => ?_, fun he => ?_⟩
      · rw [he, mul_zero, sub_zero]
        exact add_nonneg hm0 (mul_nonneg hωN hs.1)
      · have hu := (div_le_iff₀ hlambda).mp hcap
        have hv := mul_le_mul_of_nonneg_left hs.2 hωN
        change P.omega * P.N * (∑ k, P.p k * y (some k)) ≤ _ at hv
        rw [he]
        linarith
    | some k =>
      change (y (some k) = 0 → 0 ≤ (P.field (unpack y)).1 k) ∧
        (y (some k) = 1 → (P.field (unpack y)).1 k ≤ 0)
      have hd := den_pos (P := P) ha hy'.2 k
      rw [field_fst _ _ hd.ne']
      change (y (some k) = 0 → 0 ≤ rate P (y none) k * (1 - y (some k)) *
          P.theta (unpack y).1 - P.mu * y (some k)) ∧
        (y (some k) = 1 → rate P (y none) k * (1 - y (some k)) *
          P.theta (unpack y).1 - P.mu * y (some k) ≤ 0)
      have htheta := (theta_bounds hp (meanDegree_pos hp hsum) hy').1
      refine ⟨fun he => ?_, fun he => ?_⟩
      · simpa [he, unpack] using mul_nonneg (rate_nonneg hbeta ha hd) htheta
      · simpa [he] using hmu.le
  obtain ⟨y, hy₀, hybox, hyd⟩ := exists_forward_solution_in_Icc hhi hK hin 0
    (x₀ := pack x₀) (pack_unpacked_box.mpr (by simpa only [unpack_pack] using
      (And.intro hx₀ (le_max_left x₀.2 ((P.m0 + P.omega * P.N) / P.lambda)))))
  refine ⟨fun t => unpack (y t), fun t ht => ?_, ?_, fun t ht => pack_unpacked_box.mp (hybox t ht)⟩
  · have h := hasDerivAt_pi.mp (hyd t ht)
    exact (hasDerivAt_pi.mpr (fun k => h (some k))).prodMk (h none)
  · change unpack (y 0) = x₀
    rw [hy₀, unpack_pack]

private lemma contDiffOn_field {S : Set (State n)}
    (hd : ∀ x ∈ S, ∀ k, den P x.2 k ≠ 0) :
    ContDiffOn ℝ 1 P.field S := by
  apply ContDiffOn.prodMk
  · apply contDiffOn_pi.mpr
    intro k
    have hk : ∀ x ∈ S, P.a + degree k * x.2 ≠ 0 := fun x hx => hd x hx k
    unfold Params.mediaResponse Params.theta
    fun_prop (disch := assumption)
  · fun_prop

private theorem physical_invariant (hn : 0 < n) (hp : ∀ k, 0 ≤ P.p k)
    (hsum : ∑ k, P.p k = 1) (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a)
    (homega : 0 < P.omega) (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0)
    {x : ℝ → State n} (hx : IsForwardSolution P.field x) (hx₀ : x 0 ∈ physicalDomain n) :
    ∀ t, 0 ≤ t → x t ∈ physicalDomain n := by
  obtain ⟨z, hz, hz₀, hzbox⟩ := exists_trapped hp hsum hbeta hmu ha homega hlambda hm0 hx₀
  let B := max (x 0).2 ((P.m0 + P.omega * P.N) / P.lambda)
  let r := P.a / (2 * n)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < r := by positivity
  have hrn : (n : ℝ) * r = P.a / 2 := by dsimp [r]; field_simp
  let lo : State n := ((fun _ => -r), -r)
  let hi : State n := ((fun _ => 1 + r), B + r)
  have hd : ∀ y ∈ Icc lo hi, ∀ k, den P y.2 k ≠ 0 := by
    intro y hy k
    have h := mul_le_mul_of_nonneg_left hy.1.2 (degree_pos k).le
    change degree k * (-r) ≤ degree k * y.2 at h
    have h' := mul_le_mul_of_nonneg_right (degree_le k) hr.le
    unfold den
    exact ne_of_gt (by linarith)
  obtain ⟨K, hK⟩ := (contDiffOn_field hd).exists_lipschitzOnWith one_ne_zero
    (by rw [Set.Icc_prod_eq]; exact (convex_Icc _ _).prod (convex_Icc _ _)) isCompact_Icc
  have hball (t : ℝ) (ht : 0 ≤ t) : Metric.closedBall (z t) r ⊆ Icc lo hi := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at hy
    obtain ⟨hzp, hzB⟩ := hzbox t ht
    have hM := abs_le.mp (by simpa [Real.norm_eq_abs] using hy.2 :
      |y.2 - (z t).2| ≤ r)
    have hi' (k : Fin n) : |y.1 k - (z t).1 k| ≤ r := by
      simpa only [Prod.fst_sub, Pi.sub_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm (y.1 - (z t).1) k).trans hy.1
    refine ⟨⟨fun k => ?_, ?_⟩, ⟨fun k => ?_, ?_⟩⟩
    · change -r ≤ y.1 k
      linarith [(abs_le.mp (hi' k)).1, (hzp.1 k).1]
    · change -r ≤ y.2
      linarith [hM.1, hzp.2]
    · change y.1 k ≤ 1 + r
      linarith [(abs_le.mp (hi' k)).2, (hzp.1 k).2]
    · change y.2 ≤ B + r
      linarith [hM.2]
  intro t ht
  have hgr := TubeBootstrap.tube_bootstrap (f := z) (g := x)
    (v := fun _ => P.field) (g' := fun s => P.field (x s)) (K := K)
    (ε := 0) (δ := 0) (margin := r) (T := t) le_rfl hr
    (by simpa [gronwallBound_ε0] using hr)
    (fun s hs => hK.mono (hball s hs.1))
    (fun s hs => (hz s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hz s hs.1).hasDerivWithinAt)
    (fun s hs => (hx s hs.1).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨(hx s hs.1).hasDerivWithinAt, by simp⟩)
    (by rw [hz₀, dist_self]) t ⟨ht, le_rfl⟩
  have heq : z t = x t :=
    dist_le_zero.mp (by simpa [gronwallBound_ε0] using hgr.2)
  rw [← heq]
  exact (hzbox t ht).1

private noncomputable def mediaInput (P : Params n) (x : State n) : ℝ :=
  P.omega * P.N * (∑ k, P.p k * x.1 k)

private lemma mediaInput_bounds (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1)
    (homega : 0 < P.omega) {x : State n} (hx : x ∈ physicalDomain n) :
    mediaInput P x ∈ Icc 0 (P.omega * P.N) := by
  have hs := prevalence_bounds hp hsum hx
  have hωN : 0 ≤ P.omega * P.N := by positivity
  refine ⟨mul_nonneg hωN hs.1, ?_⟩
  simpa only [mediaInput, mul_one] using mul_le_mul_of_nonneg_left hs.2 hωN

private lemma media_deriv {x : ℝ → State n} (hx : IsForwardSolution P.field x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (x s).2) (P.m0 + mediaInput P (x t) - P.lambda * (x t).2) t :=
  (hx t ht).snd

private lemma media_lower (hlambda : 0 < P.lambda) {x : ℝ → State n}
    (hx : IsForwardSolution P.field x) (hinput : ∀ t, 0 ≤ t → 0 ≤ mediaInput P (x t))
    {t : ℝ} (ht : 0 ≤ t) :
    P.m0 / P.lambda - (x t).2 ≤
      Real.exp (-P.lambda * t) * (P.m0 / P.lambda - (x 0).2) := by
  apply le_exp_mul_of_hasDerivWithinAt_Ici
    (u' := fun s => -(P.m0 + mediaInput P (x s) - P.lambda * (x s).2))
    (fun s hs => ((media_deriv hx hs).const_sub _).hasDerivWithinAt) _ ht
  intro s hs
  have he := div_mul_cancel₀ P.m0 hlambda.ne'
  nlinarith [hinput s hs]

private lemma media_upper (hlambda : 0 < P.lambda) {x : ℝ → State n}
    (hx : IsForwardSolution P.field x)
    (hinput : ∀ t, 0 ≤ t → mediaInput P (x t) ≤ P.omega * P.N) {t : ℝ} (ht : 0 ≤ t) :
    (x t).2 - (P.m0 + P.omega * P.N) / P.lambda ≤ Real.exp (-P.lambda * t) *
      ((x 0).2 - (P.m0 + P.omega * P.N) / P.lambda) := by
  apply le_exp_mul_of_hasDerivWithinAt_Ici
    (fun s hs => ((media_deriv hx hs).sub_const _).hasDerivWithinAt) _ ht
  intro s hs
  have he := div_mul_cancel₀ (P.m0 + P.omega * P.N) hlambda.ne'
  nlinarith [hinput s hs]

private lemma exp_decay {a : ℝ} (ha : 0 < a) (T : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-a * (t - T))) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t - T) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
  exact Real.tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (neg_neg_of_pos ha))

private theorem tendsto_box (hN : 0 < P.N) (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1)
    (homega : 0 < P.omega) (hlambda : 0 < P.lambda) {x : ℝ → State n}
    (hx : IsForwardSolution P.field x) (hphys : ∀ t, 0 ≤ t → x t ∈ physicalDomain n) :
    Tendsto (fun t => Metric.infDist (x t) P.box) atTop (𝓝 0) := by
  let L := P.m0 / P.lambda
  let U := (P.m0 + P.omega * P.N) / P.lambda
  have hLU : L ≤ U := by
    apply div_le_div_of_nonneg_right _ hlambda.le
    have hN' : 0 < (P.N : ℝ) := by exact_mod_cast hN
    linarith [mul_pos homega hN']
  let C := max |L - (x 0).2| |(x 0).2 - U|
  have hinput t ht := mediaInput_bounds hp hsum homega (hphys t ht)
  have hbound {t : ℝ} (ht : 0 ≤ t) :
      Metric.infDist (x t) P.box ≤ Real.exp (-P.lambda * t) * C := by
    have hL : L - (x t).2 ≤ Real.exp (-P.lambda * t) * C :=
      (media_lower hlambda hx (fun s hs => (hinput s hs).1) ht).trans
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_left _ _))
          (Real.exp_pos _).le)
    have hU : (x t).2 - U ≤ Real.exp (-P.lambda * t) * C :=
      (media_upper hlambda hx (fun s hs => (hinput s hs).2) ht).trans
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_right _ _))
          (Real.exp_pos _).le)
    let z : State n := ((x t).1, max L (min U (x t).2))
    have hz : z ∈ P.box := ⟨(hphys t ht).1, le_max_left _ _,
      max_le hLU (min_le_left _ _)⟩
    refine (Metric.infDist_le_dist_of_mem hz).trans ?_
    have hC : 0 ≤ Real.exp (-P.lambda * t) * C :=
      mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans (le_max_left _ _))
    rw [Prod.dist_eq]
    simp only [z, dist_self, Real.dist_eq, max_le_iff]
    refine ⟨hC, ?_⟩
    by_cases hlt : (x t).2 ≤ L
    · rw [max_eq_left ((min_le_right _ _).trans hlt), abs_of_nonpos (sub_nonpos.mpr hlt)]
      linarith
    · have hLx : L ≤ (x t).2 := le_of_not_ge hlt
      rw [max_eq_right (le_min hLU hLx)]
      by_cases hle : (x t).2 ≤ U
      · rw [min_eq_right hle, sub_self, abs_zero]
        exact hC
      · have hUx := le_of_not_ge hle
        rw [min_eq_left hUx, abs_of_nonneg (sub_nonneg.mpr hUx)]
        exact hU
  exact squeeze_zero' (Eventually.of_forall fun _ => Metric.infDist_nonneg)
    ((eventually_ge_atTop 0).mono fun _ ht => hbound ht)
    (by simpa using (exp_decay hlambda 0).mul_const C)

private lemma theta_deriv (ha : 0 < P.a) {x : ℝ → State n}
    (hx : IsForwardSolution P.field x) {t : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ (x t).2) :
    HasDerivAt (fun s => P.theta (x s).1)
      ((gain P (x t) - P.mu) * P.theta (x t).1) t := by
  simp only [theta_eq (P := P)] at ⊢
  have hd (k : Fin n) := (hasDerivAt_pi.mp (hx t ht).fst k).const_mul (weight P k)
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hd k)
  apply h.congr_deriv
  simp only [field_fst _ _ (den_pos ha hM _).ne']
  have he :
      (∑ k, weight P k * (rate P (x t).2 k * (1 - (x t).1 k) *
        P.theta (x t).1 - P.mu * (x t).1 k)) =
        (gain P (x t) - P.mu) * P.theta (x t).1 := by
    calc
      _ = ∑ k, (weight P k * (rate P (x t).2 k * (1 - (x t).1 k)) *
          P.theta (x t).1 - P.mu * (weight P k * (x t).1 k)) := by
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          ← (theta_eq (P := P) (x t).1), ← sub_mul]
        rfl
  rw [he, theta_eq]

private lemma gain_upper (hp : ∀ k, 0 ≤ P.p k) (hm : 0 < P.meanDegree)
    (hbeta : 0 < P.beta) (ha : 0 < P.a) {x : State n} (hx : x ∈ physicalDomain n)
    {b : ℝ} (hb : ∀ k, 0 < den P b k) (hle : b ≤ x.2) :
    gain P x ≤ gain P (0, b) := by
  unfold gain
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp hm k)
  simp only [Pi.zero_apply, sub_zero, mul_one]
  calc rate P x.2 k * (1 - x.1 k) ≤ rate P x.2 k * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [(hx.1 k).1])
          (rate_nonneg hbeta ha (den_pos ha hx.2 k))
    _ ≤ rate P b k := by simpa using rate_anti hbeta ha (hb k) hle

private lemma subcritical_baseline (ha : 0 < P.a) (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0)
    (hsub : gain P P.diseaseFree < P.mu) :
    ∃ b < P.m0 / P.lambda, (∀ k, 0 < den P b k) ∧ gain P (0, b) < P.mu := by
  let L := P.m0 / P.lambda
  have hden (k : Fin n) : ∀ᶠ b in 𝓝 L, 0 < den P b k := by
    have hc : Continuous (fun b => den P b k) := by unfold den; fun_prop
    exact hc.continuousAt (Ioi_mem_nhds (den_pos ha (div_nonneg hm0 hlambda.le) k))
  have hg : ContinuousAt (fun b : ℝ => gain P (0, b)) L :=
    (gain_continuousAt (fun k => (den_pos ha (div_nonneg hm0 hlambda.le) k).ne')).comp
      (by fun_prop : ContinuousAt (fun b : ℝ => ((0 : Fin n → ℝ), b)) L)
  have h : ∀ᶠ b in 𝓝 L, (∀ k, 0 < den P b k) ∧ gain P (0, b) < P.mu :=
    (eventually_all.mpr hden).and (hg (Iio_mem_nhds hsub))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨L - r / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

private noncomputable def infectionInput (P : Params n) (x : State n) (k : Fin n) : ℝ :=
  rate P x.2 k * (1 - x.1 k) * P.theta x.1

private lemma infectionInput_bounds (hp : ∀ k, 0 ≤ P.p k) (hm : 0 < P.meanDegree)
    (hbeta : 0 < P.beta) (ha : 0 < P.a) {x : State n} (hx : x ∈ physicalDomain n) (k : Fin n) :
    infectionInput P x k ∈ Icc 0 (P.beta * n * P.theta x.1) := by
  have hθ := (theta_bounds hp hm hx).1
  have hr := rate_nonneg hbeta ha (den_pos ha hx.2 k)
  have hrb : rate P x.2 k ≤ P.beta * n := by
    calc rate P x.2 k ≤ rate P 0 k := rate_anti hbeta ha (den_pos ha le_rfl k) hx.2
      _ = P.beta * degree k := by
        simp only [rate, den, mul_zero, add_zero]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (degree_le k) hbeta.le
  refine ⟨mul_nonneg (mul_nonneg hr (sub_nonneg.mpr (hx.1 k).2)) hθ, ?_⟩
  apply mul_le_mul_of_nonneg_right _ hθ
  calc rate P x.2 k * (1 - x.1 k) ≤ rate P x.2 k * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [(hx.1 k).1]) hr
    _ ≤ _ := by simpa using hrb

private lemma infection_deriv (ha : 0 < P.a) {x : ℝ → State n}
    (hx : IsForwardSolution P.field x) {t : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ (x t).2) (k : Fin n) :
    HasDerivAt (fun s => (x s).1 k) (infectionInput P (x t) k - P.mu * (x t).1 k) t := by
  have h := hasDerivAt_pi.mp (hx t ht).fst k
  simpa only [infectionInput, field_fst _ _ (den_pos ha hM k).ne'] using h

private theorem subcritical_attracts (hp : ∀ k, 0 ≤ P.p k) (hm : 0 < P.meanDegree)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a) (hlambda : 0 < P.lambda)
    (homega : 0 < P.omega) (hsum : ∑ k, P.p k = 1)
    {b : ℝ} (hb : b < P.m0 / P.lambda) (hden : ∀ k, 0 < den P b k)
    (hsub : gain P (0, b) < P.mu) {x : ℝ → State n}
    (hx : IsForwardSolution P.field x) (hphys : ∀ t, 0 ≤ t → x t ∈ physicalDomain n) :
    Tendsto x atTop (𝓝 P.diseaseFree) := by
  have hinput t ht := (mediaInput_bounds hp hsum homega (hphys t ht)).1
  have hMb : ∀ᶠ t in atTop, b ≤ (x t).2 := by
    have he := (exp_decay hlambda 0).mul_const (P.m0 / P.lambda - (x 0).2)
    simp only [sub_zero, zero_mul] at he
    have h := he.eventually (gt_mem_nhds (sub_pos.mpr hb))
    filter_upwards [eventually_ge_atTop 0, h] with t ht hlt
    linarith [media_lower hlambda hx hinput ht]
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and hMb)
  let c := P.mu - gain P (0, b)
  have hc : 0 < c := sub_pos.mpr hsub
  have hθ : Tendsto (fun t => P.theta (x t).1) atTop (𝓝 0) := by
    have hbound (t : ℝ) (ht : T ≤ t) :
        P.theta (x t).1 ≤ Real.exp (-c * (t - T)) * P.theta (x T).1 := by
      have h := le_exp_mul_of_hasDerivWithinAt_Ici (a := c)
        (u := fun s => P.theta (x (T + s)).1)
        (u' := fun s => (gain P (x (T + s)) - P.mu) * P.theta (x (T + s)).1)
        (fun s hs => by
          have hts := (hT (T + s) (by linarith)).1
          exact ((theta_deriv ha hx hts (hphys _ hts).2).comp_const_add T s).hasDerivWithinAt)
        (fun s hs => by
          obtain ⟨hts, hMb⟩ := hT (T + s) (by linarith)
          have hg := gain_upper hp hm hbeta ha (hphys _ hts) hden hMb
          exact mul_le_mul_of_nonneg_right (by dsimp [c]; linarith)
            (theta_bounds hp hm (hphys _ hts)).1) (sub_nonneg.mpr ht)
      rwa [add_zero, show T + (t - T) = t by ring] at h
    exact squeeze_zero' ((eventually_ge_atTop 0).mono fun t ht =>
      (theta_bounds hp hm (hphys t ht)).1)
      ((eventually_ge_atTop T).mono fun t ht => hbound t ht)
      (by simpa using (exp_decay hc T).mul_const (P.theta (x T).1))
  have hi : Tendsto (fun t => (x t).1) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    have hgi : Tendsto (fun t => infectionInput P (x t) k) atTop (𝓝 0) :=
      squeeze_zero' ((eventually_ge_atTop 0).mono fun t ht =>
        (infectionInput_bounds hp hm hbeta ha (hphys t ht) k).1)
        ((eventually_ge_atTop 0).mono fun t ht =>
          (infectionInput_bounds hp hm hbeta ha (hphys t ht) k).2)
        (by simpa using hθ.const_mul (P.beta * n))
    apply tendsto_of_hasDerivAt_mul_sub (w := fun t => infectionInput P (x t) k / P.mu) hmu
    · intro t ht
      apply (infection_deriv ha hx ht (hphys t ht).2 k).congr_deriv
      field_simp
    · simpa using hgi.div_const P.mu
  have hpre : Continuous (fun i : Fin n → ℝ => P.omega * P.N * (∑ k, P.p k * i k)) := by
    fun_prop
  have hM : Tendsto (fun t => (x t).2) atTop (𝓝 (P.m0 / P.lambda)) := by
    apply tendsto_of_hasDerivAt_mul_sub
      (w := fun t => (P.m0 + mediaInput P (x t)) / P.lambda) hlambda
    · intro t ht
      apply (media_deriv hx ht).congr_deriv
      field_simp
    · have h := (hpre.tendsto 0).comp hi
      simpa [mediaInput, Function.comp_def] using (h.const_add P.m0).div_const P.lambda
  exact hi.prodMk_nhds hM

private theorem subcritical_stable (hp : ∀ k, 0 ≤ P.p k) (hm : 0 < P.meanDegree)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a) (hlambda : 0 < P.lambda)
    (homega : 0 < P.omega) (hsum : ∑ k, P.p k = 1)
    {b : ℝ} (hb : b < P.m0 / P.lambda) (hden : ∀ k, 0 < den P b k)
    (hsub : gain P (0, b) < P.mu)
    (hphys : ∀ x : ℝ → State n, IsForwardSolution P.field x → x 0 ∈ physicalDomain n →
      ∀ t, 0 ≤ t → x t ∈ physicalDomain n) :
    IsLyapunovStableOn P.field (physicalDomain n) P.diseaseFree := by
  let L := P.m0 / P.lambda
  let D := P.beta * n
  let W := P.omega * P.N
  let C := 1 + D / P.mu
  let E := 1 + W * C / P.lambda
  have hD : 0 ≤ D := by positivity
  have hW : 0 ≤ W := by positivity
  have hC : 0 < C := by positivity
  have hE : 0 < E := by positivity
  intro ε hε
  let δ := min (L - b) (ε / (C + E + 1))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hb) (by positivity)
  have hδb : δ ≤ L - b := min_le_left _ _
  have hδε := (le_div_iff₀ (by positivity : 0 < C + E + 1)).mp
    (min_le_right (L - b) (ε / (C + E + 1)))
  refine ⟨δ, hδ, fun x hx hx₀ hnear t ht => ?_⟩
  have hdom := hphys x hx hx₀
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Params.diseaseFree, sub_zero,
    Real.norm_eq_abs] at hnear
  have hi₀ : ‖(x 0).1‖ < δ := (max_lt_iff.mp hnear).1
  have hM₀ : |(x 0).2 - L| < δ := (max_lt_iff.mp hnear).2
  have hMb {s : ℝ} (hs : 0 ≤ s) : b ≤ (x s).2 := by
    have hlo := media_lower hlambda hx
      (fun r hr => (mediaInput_bounds hp hsum homega (hdom r hr)).1) hs
    have he : Real.exp (-P.lambda * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h : Real.exp (-P.lambda * s) * (L - (x 0).2) ≤ |(x 0).2 - L| := by
      calc Real.exp (-P.lambda * s) * (L - (x 0).2) ≤
            Real.exp (-P.lambda * s) * |L - (x 0).2| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
        _ ≤ 1 * |L - (x 0).2| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
        _ = _ := by rw [one_mul, abs_sub_comm]
    change L - (x s).2 ≤ _ at hlo
    linarith
  have hθ₀ : P.theta (x 0).1 ≤ δ := by
    rw [theta_eq]
    exact (sum_mul_bounds (weight_nonneg hp hm) (sum_weight hm) fun k =>
      ⟨(hx₀.1 k).1, by
        have h := (norm_le_pi_norm (x 0).1 k).trans hi₀.le
        rw [Real.norm_eq_abs] at h
        exact (le_abs_self _).trans h⟩).2
  have hθ (s : ℝ) (hs : 0 ≤ s) : P.theta (x s).1 ≤ δ := by
    have h := le_exp_mul_of_hasDerivWithinAt_Ici (a := 0)
      (u := fun r => P.theta (x r).1)
      (fun r hr => (theta_deriv ha hx hr (hdom r hr).2).hasDerivWithinAt)
      (fun r hr => by
        simp only [neg_zero, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr ((gain_upper hp hm hbeta ha (hdom r hr) hden (hMb hr)).trans hsub.le))
          (theta_bounds hp hm (hdom r hr)).1) hs
    exact (by simpa using h : P.theta (x s).1 ≤ P.theta (x 0).1).trans hθ₀
  have hi {s : ℝ} (hs : 0 ≤ s) (k : Fin n) : (x s).1 k ≤ C * δ := by
    have h := le_of_decay (w := fun r => (x r).1 k) (a := fun _ => P.mu)
      (g := fun r => infectionInput P (x r) k) (G := D * δ)
      hmu (mul_nonneg hD hδ.le)
      (fun r hr => (infection_deriv ha hx hr (hdom r hr).2 k).congr_deriv (by ring))
      (fun _ _ => le_rfl)
      (fun r hr => (infectionInput_bounds hp hm hbeta ha (hdom r hr) k).2.trans
        (mul_le_mul_of_nonneg_left (hθ r hr) hD)) hs
    have he : Real.exp (-P.mu * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hi := (norm_le_pi_norm (x 0).1 k).trans hi₀.le
    rw [Real.norm_eq_abs] at hi
    calc (x s).1 k ≤ |(x 0).1 k| * Real.exp (-P.mu * s) + D * δ / P.mu := h
      _ ≤ δ * 1 + D * δ / P.mu := add_le_add_left
            (mul_le_mul hi he (Real.exp_pos _).le hδ.le) _
      _ = C * δ := by unfold C; ring
  have hM : |(x t).2 - L| ≤ E * δ := by
    have h := abs_le_of_decay (w := fun r => (x r).2 - L) (a := fun _ => P.lambda)
      (g := fun r => mediaInput P (x r)) (G := W * (C * δ)) hlambda
      (fun r hr => ((media_deriv hx hr).sub_const L).congr_deriv (by
        have hL := div_mul_cancel₀ P.m0 hlambda.ne'
        dsimp [L]
        nlinarith))
      (fun _ _ => le_rfl) (fun r hr => by
        rw [abs_of_nonneg (mediaInput_bounds hp hsum homega (hdom r hr)).1]
        exact mul_le_mul_of_nonneg_left (sum_mul_bounds hp hsum
          (fun k => ⟨(hdom r hr).1 k |>.1, hi hr k⟩)).2 hW) ht
    have he : Real.exp (-P.lambda * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc |(x t).2 - L| ≤ |(x 0).2 - L| * Real.exp (-P.lambda * t) +
          W * (C * δ) / P.lambda := h
      _ ≤ δ * 1 + W * (C * δ) / P.lambda := add_le_add_left
            (mul_le_mul hM₀.le he (Real.exp_pos _).le hδ.le) _
      _ = E * δ := by unfold E; ring
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Params.diseaseFree, sub_zero,
    Real.norm_eq_abs, max_lt_iff]
  refine ⟨((pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hδ.le)).mpr fun k => ?_).trans_lt
    (by nlinarith [mul_nonneg hE.le hδ.le]), hM.trans_lt (by nlinarith [mul_nonneg hC.le hδ.le])⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hdom t ht |>.1 k).1]
  exact hi ht k

private theorem supercritical_unstable (hp : ∀ k, 0 ≤ P.p k) (hm : 0 < P.meanDegree)
    (ha : 0 < P.a) (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0)
    (hgt : P.mu < gain P P.diseaseFree)
    (hex : ∀ x₀ ∈ physicalDomain n, ∃ x : ℝ → State n,
      IsForwardSolution P.field x ∧ x 0 = x₀)
    (hphys : ∀ x : ℝ → State n, IsForwardSolution P.field x → x 0 ∈ physicalDomain n →
      ∀ t, 0 ≤ t → x t ∈ physicalDomain n) :
    ¬ IsLyapunovStableOn P.field (physicalDomain n) P.diseaseFree := by
  let c := (gain P P.diseaseFree - P.mu) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hcont := gain_continuousAt (x := P.diseaseFree) (fun k =>
    (den_pos ha (div_nonneg hm0 hlambda.le) k).ne')
  have hn : ∀ᶠ y in 𝓝 P.diseaseFree, P.mu + c < gain P y :=
    hcont (Ioi_mem_nhds (by dsimp [c]; linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hn
  intro hstable
  obtain ⟨δ, hδ, hstay⟩ := hstable ρ hρ
  let e := min (δ / 2) (1 / 2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have heδ : e < δ := (min_le_left _ _).trans_lt (by linarith)
  let y : State n := ((fun _ => e), P.m0 / P.lambda)
  have hy : y ∈ physicalDomain n :=
    ⟨fun _ => ⟨he.le, (min_le_right _ _).trans (by norm_num)⟩, div_nonneg hm0 hlambda.le⟩
  have hynorm : ‖y - P.diseaseFree‖ < δ := by
    change max ‖(fun _ : Fin n => e) - 0‖ ‖P.m0 / P.lambda - P.m0 / P.lambda‖ < δ
    rw [sub_zero, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    exact ((pi_norm_le_iff_of_nonneg he.le).mpr fun _ => by
      rw [Real.norm_eq_abs, abs_of_pos he]).trans_lt heδ
  obtain ⟨x, hx, hx₀⟩ := hex y hy
  have hxphys := hphys x hx (hx₀ ▸ hy)
  have hclose := hstay x hx (hx₀ ▸ hy) (hx₀ ▸ hynorm)
  have hθ₀ : P.theta (x 0).1 = e := by
    rw [hx₀, theta_eq]
    change ∑ k, weight P k * e = e
    rw [← Finset.sum_mul, sum_weight hm, one_mul]
  have hg (t : ℝ) (ht : 0 ≤ t) := mul_exp_le_of_hasDerivAt
    (u := fun s => P.theta (x s).1) (k := c)
    (fun s hs => theta_deriv ha hx hs (hxphys s hs).2) (hθ₀ ▸ he)
    (fun s hs hpos => by
      have hg := hball (show x s ∈ Metric.ball P.diseaseFree ρ by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hclose s hs)
      change P.mu + c < gain P (x s) at hg
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le) ht
  have hlim : Tendsto (fun t : ℝ => e * Real.exp (c * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop he
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop 0).and (hlim.eventually_gt_atTop 1)).exists
  have h := hg t ht
  rw [hθ₀] at h
  exact (not_lt_of_ge (theta_bounds hp hm (hxphys t ht)).2) (ht'.trans_le h)

private theorem positive_baseline_bound (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a)
    (hlambda : 0 < P.lambda) (hm0 : 0 < P.m0) :
    P.reproductionNumber < P.a * P.beta * P.lambda / (P.mu * P.m0) := by
  have hm := meanDegree_pos hp hsum
  rw [reproduction_formula hp hm hbeta hmu ha hlambda hm0.le]
  have hd (k : Fin n) : 0 < degree k * P.m0 := mul_pos (degree_pos k) hm0
  have hk (k : Fin n) : degree k ^ 2 * P.p k / (degree k * P.m0) =
      degree k * P.p k / P.m0 := by
    have hdk := degree_pos k
    field_simp
  obtain ⟨j, hj⟩ := exists_p_pos hp hsum
  have hs : (∑ k, degree k ^ 2 * P.p k / (P.a * P.lambda + degree k * P.m0)) <
      P.meanDegree / P.m0 := by
    rw [Params.meanDegree, Finset.sum_div]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · rw [← hk]
      exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hp k)) (hd k)
        (le_add_of_nonneg_left (mul_pos ha hlambda).le)
    · rw [← hk]
      exact div_lt_div_of_pos_left (mul_pos (pow_pos (degree_pos j) _) hj) (hd j)
        (lt_add_of_pos_left _ (mul_pos ha hlambda))
  calc _ < P.a * P.beta * P.lambda / (P.mu * P.meanDegree) * (P.meanDegree / P.m0) :=
        mul_lt_mul_of_pos_left hs (by positivity)
    _ = _ := by field_simp

private theorem baseline_strictAnti (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a) (hlambda : 0 < P.lambda) :
    StrictAntiOn (fun b : ℝ => ({P with m0 := b}).reproductionNumber) (Set.Ici 0) := by
  intro b hb c hc hbc
  have hm := meanDegree_pos hp hsum
  have he (m : ℝ) (h : 0 ≤ m) :
      ({P with m0 := m}).reproductionNumber = P.a * P.beta * P.lambda / (P.mu * P.meanDegree) *
        (∑ k, degree k ^ 2 * P.p k / (P.a * P.lambda + degree k * m)) :=
    reproduction_formula (P := {P with m0 := m}) hp hm hbeta hmu ha hlambda h
  change ({P with m0 := c}).reproductionNumber < ({P with m0 := b}).reproductionNumber
  rw [he b hb, he c hc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  obtain ⟨j, hj⟩ := exists_p_pos hp hsum
  have hd (k : Fin n) : 0 < P.a * P.lambda + degree k * b :=
    add_pos_of_pos_of_nonneg (mul_pos ha hlambda) (mul_nonneg (degree_pos k).le hb)
  have hlt (k : Fin n) : P.a * P.lambda + degree k * b < P.a * P.lambda + degree k * c :=
    add_lt_add_right (mul_lt_mul_of_pos_left hbc (degree_pos k)) _
  exact Finset.sum_lt_sum
    (fun k _ => div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hp k)) (hd k) (hlt k).le)
    ⟨j, Finset.mem_univ _, div_lt_div_of_pos_left (mul_pos (pow_pos (degree_pos j) _) hj)
      (hd j) (hlt j)⟩

/-- **Heterogeneous mean-field SIS threshold with media coverage.** Degrees are `1, …, n`,
with `n > 0`, nonnegative normalized degree probabilities, and a positive node count. The
parameters `β, μ, a, ω, λ` are positive and the baseline `m₀` is nonnegative.

Every physical initial state has a global forward solution, physical states remain physical,
and distance to the infection/media box tends to zero, including when initial media coverage
is below `m₀ / λ`. The disease-free equilibrium `E₀` is unique among physical equilibria with
all infected fractions zero. The next-generation reproduction number is
`R₀ = aβλ / (μ⟨k⟩) ∑ₖ k²p(k) / (aλ + km₀)`.

Relative to the physical domain, `R₀ < 1` gives Lyapunov stability and global attraction,
hence local and global asymptotic stability; `R₀ > 1` gives instability. No assertion is made
at `R₀ = 1`. If `m₀ = 0`, `R₀ = β⟨k²⟩ / (μ⟨k⟩)` and changing `ω > 0` leaves it unchanged.
For `m₀ > 0`, `R₀ < aβλ / (μm₀)`; in particular `β ≤ μm₀ / (aλ)` is subcritical. This bound
is uniform in `n` and the degree distribution, so it also applies along finite degree-cutoff
families whose second moments diverge. The reproduction number is strictly decreasing in
nonnegative baseline coverage.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392(23) (2013), 5824–5835, §2, model (1)–(2), and
§3.1, Remark 1 and Theorems 1–2, https://doi.org/10.1016/j.physa.2013.07.067.
The uniform positive-baseline bound and its threshold consequence are algebraic refinements
of the displayed reproduction-number formula. -/
public theorem threshold (n : ℕ) (hn : 0 < n) (P : Params n)
    (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1) (hN : 0 < P.N)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a)
    (homega : 0 < P.omega) (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0) :
    (∀ x₀ ∈ physicalDomain n, ∃ x : ℝ → State n,
      IsForwardSolution P.field x ∧ x 0 = x₀) ∧
    (∀ x : ℝ → State n, IsForwardSolution P.field x → x 0 ∈ physicalDomain n →
      (∀ t, 0 ≤ t → x t ∈ physicalDomain n) ∧
      Tendsto (fun t => Metric.infDist (x t) P.box) atTop (𝓝 0)) ∧
    P.diseaseFree ∈ physicalDomain n ∧ P.field P.diseaseFree = 0 ∧
    (∀ z ∈ physicalDomain n, P.field z = 0 → z.1 = 0 → z = P.diseaseFree) ∧
    P.reproductionNumber = P.a * P.beta * P.lambda / (P.mu * P.meanDegree) *
      (∑ k, degree k ^ 2 * P.p k / (P.a * P.lambda + degree k * P.m0)) ∧
    (P.reproductionNumber < 1 →
      IsLyapunovStableOn P.field (physicalDomain n) P.diseaseFree ∧
      ∀ x : ℝ → State n, IsForwardSolution P.field x → x 0 ∈ physicalDomain n →
        Tendsto x atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.reproductionNumber →
      ¬ IsLyapunovStableOn P.field (physicalDomain n) P.diseaseFree) ∧
    (P.m0 = 0 →
      P.reproductionNumber = P.beta * P.secondMoment / (P.mu * P.meanDegree) ∧
      ∀ w : ℝ, 0 < w → ({P with omega := w}).reproductionNumber = P.reproductionNumber) ∧
    (0 < P.m0 →
      P.reproductionNumber < P.a * P.beta * P.lambda / (P.mu * P.m0) ∧
      (P.beta ≤ P.mu * P.m0 / (P.a * P.lambda) → P.reproductionNumber < 1)) ∧
    StrictAntiOn (fun b : ℝ => ({P with m0 := b}).reproductionNumber) (Set.Ici 0)
    := by
  have hm := meanDegree_pos hp hsum
  have hphys (x : ℝ → State n) (hx : IsForwardSolution P.field x)
      (hx₀ : x 0 ∈ physicalDomain n) :=
    physical_invariant hn hp hsum hbeta hmu ha homega hlambda hm0 hx hx₀
  have hex (x₀ : State n) (hx₀ : x₀ ∈ physicalDomain n) :
      ∃ x : ℝ → State n, IsForwardSolution P.field x ∧ x 0 = x₀ := by
    obtain ⟨x, hx, hstart, -⟩ := exists_trapped hp hsum hbeta hmu ha homega hlambda hm0 hx₀
    exact ⟨x, hx, hstart⟩
  obtain ⟨hfree, heq, hunique⟩ := equilibrium (P := P) hlambda hm0
  have hR := reproduction_eq_gain hp hm hbeta hmu ha hlambda hm0
  have hformula := reproduction_formula hp hm hbeta hmu ha hlambda hm0
  refine ⟨hex, fun x hx hx₀ => ⟨hphys x hx hx₀, tendsto_box hN hp hsum homega hlambda hx
    (hphys x hx hx₀)⟩, hfree, heq, hunique, hformula, ?_, ?_, ?_, ?_,
    baseline_strictAnti hp hsum hbeta hmu ha hlambda⟩
  · intro hsub
    have hgain := (div_lt_iff₀ hmu).mp (hR ▸ hsub)
    obtain ⟨b, hb, hd, hsub'⟩ := subcritical_baseline ha hlambda hm0 (by simpa using hgain)
    exact ⟨subcritical_stable hp hm hbeta hmu ha hlambda homega hsum hb hd hsub'
      hphys, fun x hx hx₀ =>
      subcritical_attracts hp hm hbeta hmu ha hlambda homega hsum hb hd hsub' hx (hphys x hx hx₀)⟩
  · intro hsuper
    have hgain := (lt_div_iff₀ hmu).mp (hR ▸ hsuper)
    exact supercritical_unstable hp hm ha hlambda hm0 (by simpa using hgain)
      hex hphys
  · intro hzero
    refine ⟨?_, fun w _ => rfl⟩
    rw [hformula]
    simp only [hzero, mul_zero, add_zero, ← Finset.sum_div]
    change P.a * P.beta * P.lambda / (P.mu * P.meanDegree) *
      (P.secondMoment / (P.a * P.lambda)) = _
    field_simp
  · intro hm0'
    have hlt := positive_baseline_bound hp hsum hbeta hmu ha hlambda hm0'
    refine ⟨hlt, fun hle => hlt.trans_le ?_⟩
    apply (div_le_iff₀ (mul_pos hmu hm0')).mpr
    have h := (le_div_iff₀ (mul_pos ha hlambda)).mp hle
    linarith only [h]

end WantedExt.Biology.HeterogeneousSISMediaWanted
