/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Process.Predictable
import Mathlib.Tactic.Abel
import MathlibExt.Analysis.SpectralRadiusSummable

/-!
# Confounded multivariate Hawkes processes

A finite spike record represents one sample path on an observation window. The conditional
intensity uses the **full** history, not just the recorded channels. Splitting a separable kernel
into recorded and hidden inputs gives the two regression terms in Wang and Shojaie. Projecting
one term on the recorded histories changes the regression coefficient and leaves an orthogonal
residual. No derivative of an individual counting path is taken.

There are two different matrices in this problem. The regression bias uses **covariances**.
By contrast, eliminating a hidden block from **linear response equations** gives a Schur
complement, or a sum of paths through hidden nodes. This last identity is not a formula for the
conditional intensity in the filtration of the recorded process.

Sources: X. Wang and A. Shojaie, *Causal discovery in high-dimensional point process networks with
hidden nodes*, Entropy 23 (2021), 1622, §§2–4, https://doi.org/10.3390/e23121622.
B. A. W. Brinkman et al., *Predicting how and when hidden neurons skew measured synaptic
interactions*, PLoS Computational Biology 14 (2018), e1006490, Eq. (2) and Fig. 2,
https://doi.org/10.1371/journal.pcbi.1006490.
-/

@[expose] public section

namespace ConfoundedHawkes

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

/-- For a finite set of nonnegative spike times `S`, kernel `κ` and nonnegative query time `t`,
its integrated history is `∑_{s ∈ S, s < t} κ(t − s)`. A spike at `t` does not contribute.

Sources: Wang and Shojaie (2021), §2.1, Eqs. (3), (5). -/
noncomputable def history (κ : ℝ≥0 → ℝ) (S : Finset ℝ≥0) (t : ℝ≥0) : ℝ :=
  ∑ s ∈ S.filter (· < t), κ (t - s)

/-- For finitely many channels, baseline `μ`, signed lag kernels `Kᵢⱼ` and finite spike sets
`Sⱼ`, the full-history intensity formula at channel `i` and time `t ≥ 0` is
`μᵢ + ∑ⱼ ∑_{s ∈ Sⱼ, s < t} Kᵢⱼ(t − s)`. The formula alone need not be nonnegative.

Sources: Wang and Shojaie (2021), §2.1, Eqs. (2)–(3). -/
noncomputable def intensity {I : Type*} [Fintype I] (μ : I → ℝ) (K : I → I → ℝ≥0 → ℝ)
    (S : I → Finset ℝ≥0) (i : I) (t : ℝ≥0) : ℝ :=
  μ i + ∑ j, history (K i j) (S j) t

/-- Given a finite spike record for each channel and each outcome, the stopped count vector at
`t ≥ 0` has coordinates `Nᵢ(t) = #{u ∈ Sᵢ : u ≤ min(t,T)}` for the nonnegative horizon `T`.

Sources: Wang and Shojaie (2021), §2.1, definition of the multivariate counting process. -/
noncomputable def stoppedCounts {I Ω : Type*} (T : ℝ≥0) (S : Ω → I → Finset ℝ≥0)
    (t : ℝ≥0) (w : Ω) (i : I) : ℝ := ((S w i).filter (· ≤ min t T)).card

/-- **Confounded multivariate Hawkes process on a finite window.** For finite recorded and hidden
index types `O,H`, a finite simple spike record per channel on each outcome, horizon `T ≥ 0`,
baselines `μ` and signed transfer functions `K`, this predicate requires a probability law and
measurable stopped count vectors. Almost surely distinct channels have disjoint spike records
on the closed observation window. In the joint natural filtration, each intensity given by the
full-history formula up to `T` (zero afterwards) is predictable, almost surely nonnegative and
time-integrable on `[0,T]`, and the stopped count minus its integrated intensity is a martingale.
Counts include events at the query time; the intensity uses the strict past. The window is
unseeded: no channel has an atom at time zero almost surely. Events beyond `T` are ignored.
This is the integrable counting-process formulation; no stationarity is required.

Sources: Wang and Shojaie (2021), §§2.1–2.2, Eqs. (1)–(3), (8); Andersen, Borgan, Gill and
Keiding, *Statistical Models Based on Counting Processes* (1993), §II.4; S. Delattre, N. Fournier
and M. Hoffmann, *Hawkes processes on large networks* (2016), Definition 1(i),
https://doi.org/10.1214/14-AAP1089, for joint simplicity. -/
noncomputable def IsConfoundedHawkes {O H Ω : Type*} [Fintype O] [Fintype H] [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (S : Ω → O ⊕ H → Finset ℝ≥0) (μ : O ⊕ H → ℝ)
    (K : O ⊕ H → O ⊕ H → ℝ≥0 → ℝ) : Prop :=
  let N := stoppedCounts T S
  let rate (i : O ⊕ H) (t : ℝ≥0) (w : Ω) := if t ≤ T then intensity μ K (S w) i t else 0
  IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, ∀ i, 0 ∉ S w i) ∧
    (∀ᵐ w ∂P, Pairwise fun i j => Disjoint ((S w i).filter (· ≤ T)) ((S w j).filter (· ≤ T))) ∧
    ∃ hN : ∀ t, StronglyMeasurable (N t),
    let F := Filtration.natural N hN
    ∀ i, IsStronglyPredictable F (rate i) ∧
      (∀ᵐ w ∂P, (∀ t, 0 ≤ rate i t w) ∧
        IntegrableOn (fun s : ℝ => rate i s.toNNReal w) (Set.Ioc 0 (T : ℝ))) ∧
      Martingale (fun t w => N t w i - ∫ s in Set.Ioc 0 (t : ℝ), rate i s.toNNReal w) F P

/-- For finite recorded and hidden populations, nonnegative time `t`, finite spike records `S`
and separable kernels `Kᵢⱼ(u) = Wᵢⱼ κⱼ(u)` with recorded-target weight blocks `A,B`, the
full-history intensity at a recorded neuron is `μᵢ + (Ax)ᵢ + (Bz)ᵢ`. Here `x,z` are the
integrated recorded and hidden histories. The other two weight blocks need not vanish.

Sources: Wang and Shojaie (2021), §§2.1–2.2, Eqs. (2)–(8). -/
theorem intensity_recorded {O H : Type*} [Fintype O] [Fintype H]
    (A : Matrix O O ℝ) (B : Matrix O H ℝ) (C : Matrix H O ℝ) (D : Matrix H H ℝ)
    (μ : O ⊕ H → ℝ) (κ : O ⊕ H → ℝ≥0 → ℝ) (S : O ⊕ H → Finset ℝ≥0) (i : O) (t : ℝ≥0) :
    intensity μ (fun a j u => fromBlocks A B C D a j * κ j u) S (.inl i) t =
      μ (.inl i) + (A *ᵥ fun j => history (κ (.inl j)) (S (.inl j)) t) i +
        (B *ᵥ fun j => history (κ (.inr j)) (S (.inr j)) t) i := by
  simp only [intensity, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    history, ← Finset.mul_sum, mulVec, dotProduct, add_assoc]

/-- For any finite family of spike records, if the entire transfer function from `j` to `i` is
zero, changing only `j`'s record leaves the full-history intensity at `i` unchanged at every
time. This direct non-influence does not assert independence after hiding other channels.

Sources: Wang and Shojaie (2021), §2.1, Eqs. (2)–(4); derived here from the intensity formula. -/
theorem intensity_eq_of_zero_transfer {I : Type*} [Fintype I] (μ : I → ℝ)
    (K : I → I → ℝ≥0 → ℝ) (S S' : I → Finset ℝ≥0) (i j : I) (t : ℝ≥0)
    (hK : K i j = 0) (hS : ∀ k, k ≠ j → S k = S' k) :
    intensity μ K S i t = intensity μ K S' i t := by
  unfold intensity
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k = j
  · subst k
    simp [hK, history]
  · rw [hS k h]

/-- For finitely many observed histories `X`, hidden histories `Z`, and hidden weights `δ`, a
vector `b` satisfies the projection equations if `Cov(Xᵢ, ∑ₖ δₖZₖ − ∑ⱼ bⱼXⱼ) = 0` for every `i`
under `P`. The statistical interpretation uses square-integrable histories and a probability law.
The equations do not require selecting a unique coefficient when the observed design is singular.

Sources: Wang and Shojaie (2021), §3.1, Eq. (9). -/
def IsProjectionBias {O H Ω : Type*} [Fintype O] [Fintype H] [MeasurableSpace Ω]
    (P : Measure Ω) (X : O → Ω → ℝ) (Z : H → Ω → ℝ) (δ : H → ℝ)
    (b : O → ℝ) : Prop :=
  ∀ i, covariance (X i) ((∑ k, δ k • Z k) - ∑ j, b j • X j) P = 0

private theorem memLp_weighted {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {P : Measure Ω} {X : I → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (a : I → ℝ) : MemLp (∑ i, a i • X i) 2 P :=
  memLp_finsetSum' _ fun i _ => (hX i).const_mul (a i)

private theorem covariance_weighted {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {V : Ω → ℝ} {X : I → Ω → ℝ} (hV : MemLp V 2 P) (hX : ∀ i, MemLp (X i) 2 P) (a : I → ℝ) :
    covariance V (∑ i, a i • X i) P = ∑ i, covariance V (X i) P * a i := by
  have h (i : I) : MemLp (a i • X i) 2 P := (hX i).const_mul _
  rw [covariance_sum_right h hV]
  exact Finset.sum_congr rfl fun i _ => (covariance_smul_right (a i)).trans (mul_comm _ _)

/-- For finite recorded and hidden families of square-integrable real histories on a probability
space and any weights `δ,b`, the projection condition is exactly the system
`Cov(X,X)b = Cov(X,Z)δ`. In particular, zero solves it exactly when `Cov(X,Z)δ = 0`.

Sources: Wang and Shojaie (2021), §3.1, Eq. (9); the matrix identity is derived here. -/
theorem isProjectionBias_iff_normal {O H Ω : Type*} [Fintype O] [Fintype H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : O → Ω → ℝ} {Z : H → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hZ : ∀ k, MemLp (Z k) 2 P) (δ : H → ℝ) (b : O → ℝ) :
    IsProjectionBias P X Z δ b ↔
      (of fun i j => covariance (X i) (X j) P) *ᵥ b =
        (of fun i k => covariance (X i) (Z k) P) *ᵥ δ := by
  rw [IsProjectionBias, funext_iff]
  apply forall_congr'
  intro i
  rw [covariance_sub_right (hX i) (memLp_weighted hZ δ) (memLp_weighted hX b),
    covariance_weighted (hX i) hZ, covariance_weighted (hX i) hX, sub_eq_zero]
  exact eq_comm

/-- For square-integrable observed and hidden histories with finitely many channels on a
probability space, if `Cov(X,X)` is invertible, the projection coefficient for hidden weights `δ`
is uniquely `Cov(X,X)⁻¹ Cov(X,Z) δ`.

Sources: Wang and Shojaie (2021), §3.1, Eq. (9); derived here under nonsingularity. -/
theorem isProjectionBias_iff_eq_inv {O H Ω : Type*} [Fintype O] [Fintype H] [MeasurableSpace Ω]
    [DecidableEq O] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : O → Ω → ℝ} {Z : H → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hZ : ∀ k, MemLp (Z k) 2 P) (δ : H → ℝ) (b : O → ℝ)
    (hdet : IsUnit (of fun i j => covariance (X i) (X j) P).det) :
    IsProjectionBias P X Z δ b ↔ b = (of fun i j => covariance (X i) (X j) P)⁻¹ *ᵥ
      ((of fun i k => covariance (X i) (Z k) P) *ᵥ δ) := by
  rw [isProjectionBias_iff_normal hX hZ]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- For finite observed and hidden families of square-integrable histories on a probability space,
if the observed covariance is invertible and each column of `B` is the projection bias for the
corresponding column of hidden weights `Δ`, then `B = Cov(X,X)⁻¹ Cov(X,Z) Δ` and its rank is at
most the number of hidden channels. Columns index target equations here. Thus the perturbation of
any sparse direct coefficient matrix in the observed regression has bounded rank.

Sources: Wang and Shojaie (2021), §3.1, Eqs. (9)–(10); the rank factorization is derived here. -/
theorem projectionBias_factorization {O H Ω : Type*} [Fintype O] [Fintype H] [DecidableEq O]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : O → Ω → ℝ} {Z : H → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (hZ : ∀ k, MemLp (Z k) 2 P)
    (Δ : Matrix H O ℝ) (B : Matrix O O ℝ)
    (hdet : IsUnit (of fun i j => covariance (X i) (X j) P).det)
    (hb : ∀ j, IsProjectionBias P X Z (Δ.col j) (B.col j)) :
    B = (of fun i j => covariance (X i) (X j) P)⁻¹ *
      (of fun i k => covariance (X i) (Z k) P) * Δ ∧
      B.rank ≤ Fintype.card H := by
  have heq : B = (of fun i j => covariance (X i) (X j) P)⁻¹ *
      (of fun i k => covariance (X i) (Z k) P) * Δ := by
    ext i j
    have hc := (isProjectionBias_iff_eq_inv hX hZ _ _ hdet).mp (hb j)
    rw [mulVec_mulVec, ← col_mul_eq_mulVec_col] at hc
    exact congrFun hc i
  exact ⟨heq, heq ▸ (rank_mul_le_left _ _).trans (rank_le_card_width _)⟩

/-- **Confounded regression decomposition.** On a probability space, take finite families of
square-integrable observed and hidden histories `X,Z` and a square-integrable innovation `ε`
uncorrelated with each `Xᵢ`. If `Y = μ + βᵀX + δᵀZ + ε` and `b` satisfies the projection
equations, then `Y = μ + (β+b)ᵀX + ν` with `ν = δᵀZ − bᵀX + ε` uncorrelated with each `Xᵢ`.
This is a linear projection, not a conditional-expectation assertion.

Sources: Wang and Shojaie (2021), §§2.2, 3.1, Eqs. (8)–(10). -/
theorem confounding_decomposition {O H Ω : Type*} [Fintype O] [Fintype H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : O → Ω → ℝ} {Z : H → Ω → ℝ} {ε Y : Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hZ : ∀ k, MemLp (Z k) 2 P) (hε : MemLp ε 2 P) (horth : ∀ i, covariance (X i) ε P = 0)
    (μ : ℝ) (β b : O → ℝ) (δ : H → ℝ) (hb : IsProjectionBias P X Z δ b)
    (hY : Y = (fun _ => μ) + (∑ j, β j • X j) + (∑ k, δ k • Z k) + ε) :
    let ν := (∑ k, δ k • Z k) - (∑ j, b j • X j) + ε
    Y = (fun _ => μ) + (∑ j, (β j + b j) • X j) + ν ∧ ∀ i, covariance (X i) ν P = 0 := by
  dsimp only
  constructor
  · rw [hY]
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  · intro i
    rw [covariance_add_right (hX i) ((memLp_weighted hZ δ).sub (memLp_weighted hX b)) hε,
      hb i, horth i, add_zero]

private theorem centered_count_increment {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (N : ℝ≥0 → Ω → ℝ) (L : ℝ → Ω → ℝ)
    {s t T : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T)
    (hL : ∀ᵐ w ∂P, IntegrableOn (fun r => L r w) (Set.Ioc 0 (T : ℝ)))
    (hM : Martingale (fun u w => N u w - ∫ r in Set.Ioc 0 (u : ℝ), L r w) F P)
    {E : Set Ω} (hE : MeasurableSet[F s] E) :
    (∫ w in E, (N t w - N s w) - (∫ r in Set.Ioc (s : ℝ) (t : ℝ), L r w) ∂P) = 0 := by
  let M (u : ℝ≥0) (w : Ω) := N u w - ∫ r in Set.Ioc 0 (u : ℝ), L r w
  calc
    _ = ∫ w in E, M t w - M s w ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hL] with w hw
      have hsplit : (∫ r in Set.Ioc 0 (t : ℝ), L r w) =
          (∫ r in Set.Ioc 0 (s : ℝ), L r w) + ∫ r in Set.Ioc (s : ℝ) (t : ℝ), L r w := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc s.2 (show (s : ℝ) ≤ t from hst)]
        have hd : Disjoint (Set.Ioc 0 (s : ℝ)) (Set.Ioc (s : ℝ) (t : ℝ)) :=
          Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
        apply setIntegral_union hd measurableSet_Ioc
        · exact hw.mono_set fun _ hx => ⟨hx.1, hx.2.trans (hst.trans ht)⟩
        · exact hw.mono_set fun _ hx => ⟨s.2.trans_lt hx.1, hx.2.trans ht⟩
      dsimp only [M]
      rw [hsplit]
      abel
    _ = 0 := by
      rw [integral_sub (hM.integrable t).integrableOn (hM.integrable s).integrableOn,
        ← hM.setIntegral_eq hst hE, sub_self]

/-- **Observed counts with projection bias, tested against the past.** Consider a finite, jointly
simple Hawkes network with separable kernels, weight blocks `A,B,C,D` and baseline `μ`. Fix a
recorded target `i` and `0 ≤ s ≤ t ≤ T`. At each `u ∈ (s,t]`, let `X,Z` be its actual recorded
and hidden kernel histories. Suppose all these histories are square-integrable and `b(u)` solves
the covariance projection equations for the hidden weights `Bᵢ`. Then the hidden residual
`R = Bᵢ Z − bᵀX` has zero covariance with each recorded history at that time. On every event
known from the full count history by `s`, the integral of the count increment minus the time
integral of `μᵢ + (Aᵢ+b)ᵀX + R` is zero. It is the compensated increment, not the hidden residual,
that has zero integral on each past event. No pointwise derivative of a count is assumed.

Sources: Wang and Shojaie (2021), §§2.1–3.1, Eqs. (2)–(10); the finite-interval identity is
derived here using the compensated counting-process martingale. -/
theorem IsConfoundedHawkes.recorded_increment_decomposition {O H Ω : Type*} [Fintype O]
    [Fintype H] [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0} {S : Ω → O ⊕ H → Finset ℝ≥0}
    (μ : O ⊕ H → ℝ) (κ : O ⊕ H → ℝ≥0 → ℝ) (A : Matrix O O ℝ) (B : Matrix O H ℝ)
    (C : Matrix H O ℝ) (D : Matrix H H ℝ)
    (h : IsConfoundedHawkes P T S μ (fun a j u => fromBlocks A B C D a j * κ j u))
    (i : O) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (b : ℝ≥0 → O → ℝ) :
    let X (u : ℝ≥0) (j : O) (w : Ω) := history (κ (.inl j)) (S w (.inl j)) u
    let Z (u : ℝ≥0) (k : H) (w : Ω) := history (κ (.inr k)) (S w (.inr k)) u
    let R (u : ℝ≥0) := (∑ k, B i k • Z u k) - ∑ j, b u j • X u j
    let fit (u : ℝ≥0) := (fun _ : Ω => μ (.inl i)) + ∑ j, (A i j + b u j) • X u j
    (∀ u ∈ Set.Ioc s t, ∀ j, MemLp (X u j) 2 P) → (∀ u ∈ Set.Ioc s t, ∀ k, MemLp (Z u k) 2 P) →
    (∀ u ∈ Set.Ioc s t, IsProjectionBias P (X u) (Z u) (B i) (b u)) →
      (∀ u ∈ Set.Ioc s t, ∀ j, covariance (X u j) (R u) P = 0) ∧
      ∀ E : Set Ω,
        MeasurableSet[⨆ v ≤ s, MeasurableSpace.comap (stoppedCounts T S v) inferInstance] E →
        (∫ w in E, (stoppedCounts T S t w (.inl i) - stoppedCounts T S s w (.inl i)) -
          (∫ r in Set.Ioc (s : ℝ) (t : ℝ), fit r.toNNReal w + R r.toNNReal w) ∂P) = 0 := by
  intro X Z R fit hX hZ hb
  obtain ⟨hP, _, _, hN, hproc⟩ := h
  let _ : IsProbabilityMeasure P := hP
  let K := fun a j u => fromBlocks A B C D a j * κ j u
  let rate (u : ℝ≥0) (w : Ω) := if u ≤ T then intensity μ K (S w) (.inl i) u else 0
  have hproj (u : ℝ≥0) (hu : u ∈ Set.Ioc s t) :
      (fun w => intensity μ K (S w) (.inl i) u) = fit u + R u ∧
        ∀ j, covariance (X u j) (R u) P = 0 := by
    have hY : (fun w => intensity μ K (S w) (.inl i) u) =
        (fun _ => μ (.inl i)) + (∑ j, A i j • X u j) + (∑ k, B i k • Z u k) + 0 := by
      funext w
      simpa [K, X, Z, mulVec, dotProduct, Finset.sum_apply] using
        intensity_recorded A B C D μ κ (S w) i u
    simpa [fit, R] using confounding_decomposition (ε := 0) (hX u hu) (hZ u hu) (by simp)
      (fun _ => covariance_zero_right) (μ (.inl i)) (A i) (b u) (B i) (hb u hu) hY
  refine ⟨fun u hu => (hproj u hu).2, ?_⟩
  intro E hE
  have hrate (w : Ω) : (∫ r in Set.Ioc (s : ℝ) (t : ℝ), rate r.toNNReal w) =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), fit r.toNNReal w + R r.toNNReal w := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ (s.2.trans_lt hr.1).le
    have hus : (s : ℝ) < (r.toNNReal : ℝ) := by simpa only [hcoe] using hr.1
    have hut : (r.toNNReal : ℝ) ≤ t := by simpa only [hcoe] using hr.2
    have hu : r.toNNReal ∈ Set.Ioc s t := ⟨hus, hut⟩
    change (if r.toNNReal ≤ T then intensity μ K (S w) (.inl i) r.toNNReal else 0) = _
    rw [ite_eq_left (hu.2.trans ht)]
    exact congrFun (hproj _ hu).1 w
  simp_rw [← hrate]
  exact centered_count_increment (Filtration.natural (stoppedCounts T S) hN)
    (fun u w => stoppedCounts T S u w (.inl i)) (fun r => rate r.toNNReal) hst ht
    ((hproc (.inl i)).2.1.mono fun _ hw => hw.2) (hproc (.inl i)).2.2 hE

/-- For linear-response blocks `A,B,C,D` over a field with a finite hidden index type, rows are
targets and columns are sources. The reduced coupling is `A + B (1−D)⁻¹ C`.
It represents hidden-path transfer when `1−D` is invertible;
otherwise the matrix inverse convention sets the correction to zero. Hidden gains, if present,
are included in `C,D`. At zero frequency these are integrated response blocks.

Sources: Brinkman et al. (2018), Eq. (2) and Fig. 2, specialized to a linear response system. -/
noncomputable def effectiveResponse {O H 𝕜 : Type*} [Fintype H] [DecidableEq H] [Field 𝕜]
    (A : Matrix O O 𝕜) (B : Matrix O H 𝕜) (C : Matrix H O 𝕜)
    (D : Matrix H H 𝕜) : Matrix O O 𝕜 := A + B * (1 - D)⁻¹ * C

/-- For finite observed and hidden populations with response blocks `A,B,C,D` over a field,
if `1−D` is invertible, `x` extends to a solution of the two balance equations with inputs `u,v`
exactly when `x = u + B(1−D)⁻¹v + (A + B(1−D)⁻¹C)x`. This eliminates a hidden response, not a
random spike history.

Sources: Brinkman et al. (2018), Eq. (2); the affine Schur equivalence is derived here. -/
theorem exists_hidden_response_iff {O H 𝕜 : Type*} [Fintype O] [Fintype H] [DecidableEq H]
    [Field 𝕜] (A : Matrix O O 𝕜) (B : Matrix O H 𝕜)
    (C : Matrix H O 𝕜) (D : Matrix H H 𝕜) (hD : IsUnit (1 - D).det)
    (u x : O → 𝕜) (v : H → 𝕜) :
    (∃ y, x = u + A *ᵥ x + B *ᵥ y ∧ y = v + C *ᵥ x + D *ᵥ y) ↔
      x = u + B *ᵥ ((1 - D)⁻¹ *ᵥ v) + effectiveResponse A B C D *ᵥ x := by
  have hy (y : H → 𝕜) : y = v + C *ᵥ x + D *ᵥ y ↔ y = (1 - D)⁻¹ *ᵥ (v + C *ᵥ x) := by
    have hsub : y - D *ᵥ y = (1 - D) *ᵥ y := by rw [sub_mulVec, one_mulVec]
    rw [← sub_eq_iff_eq_add, hsub]
    constructor
    · intro h
      rw [← h, mulVec_mulVec, nonsing_inv_mul _ hD, one_mulVec]
    · intro h
      rw [h, mulVec_mulVec, mul_nonsing_inv _ hD, one_mulVec]
  suffices heq : u + A *ᵥ x + B *ᵥ ((1 - D)⁻¹ *ᵥ (v + C *ᵥ x)) =
      u + B *ᵥ ((1 - D)⁻¹ *ᵥ v) + effectiveResponse A B C D *ᵥ x by
    constructor
    · rintro ⟨y, hx, h⟩
      rw [(hy y).mp h] at hx
      exact hx.trans heq
    · intro hx
      exact ⟨_, hx.trans heq.symm, (hy _).mpr rfl⟩
  simp only [effectiveResponse, add_mulVec, mulVec_add, ← mulVec_mulVec]
  abel

/-- For finite recorded and hidden populations over a field, the difference between reduced and
direct response has rank at most the number of hidden nodes. No sparsity of `A` is imposed; if
`A` is sparse this gives a sparse term plus a rank-bounded term, not uniqueness of that split.

Sources: Brinkman et al. (2018), Eq. (2); the rank bound is derived here from its factorization. -/
theorem rank_effectiveResponse_sub_le {O H 𝕜 : Type*} [Fintype O] [Fintype H] [DecidableEq H]
    [Field 𝕜] (A : Matrix O O 𝕜) (B : Matrix O H 𝕜)
    (C : Matrix H O 𝕜) (D : Matrix H H 𝕜) :
    (effectiveResponse A B C D - A).rank ≤ Fintype.card H := by
  rw [effectiveResponse, add_sub_cancel_left]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

open scoped Matrix.Norms.Operator

/-- If a finite complex hidden response block `D` has every absolute row sum bounded by a
nonnegative `r < 1`, its complex spectral radius is strictly less than one. This is a sufficient
row-sum test, not a characterization of stochastic stationarity.

Sources: Wang and Shojaie (2021), §4, Assumption 4 (absolute kernel mass row sums);
the matrix implication is derived here. -/
theorem hidden_spectralRadius_lt_one {H : Type*} [Fintype H] (D : Matrix H H ℂ) (r : ℝ≥0)
    (hr : r < 1)
    (h : ∀ i, ∑ j, ‖D i j‖₊ ≤ r) : spectralRadius ℂ D < 1 := by
  classical
  have hnorm : ‖D‖₊ ≤ r := by
    rw [linfty_opNNNorm_def]
    exact Finset.sup_le fun i _ => h i
  refine (spectralRadius_le_nnNorm (𝕜 := ℂ) (a := D)).trans_lt ?_
  rw [eNorm_eq_nnNorm]
  exact_mod_cast hnorm.trans_lt hr

/-- For integrable signed lag kernels on positive real lags, form the hidden-to-hidden block of
signed kernel integrals and regard it as a complex matrix. If each hidden target's total absolute
kernel mass from all recorded and hidden sources is at most `r < 1`, this block has spectral
radius less than one. Both populations are finite; cancellations may reduce the signed mass.

Sources: Wang and Shojaie (2021), §4, Assumptions 1 and 4 (absolute kernel integrals and the
row-sum bound); the hidden-block implication is derived here from Assumption 4. -/
theorem hidden_integrated_spectralRadius_lt_one {O H : Type*} [Fintype O] [Fintype H]
    (K : H → O ⊕ H → ℝ →₁[volume.restrict (Set.Ioi (0 : ℝ))] ℝ) (r : ℝ≥0) (hr : r < 1)
    (hrow : ∀ i, ∑ j, (∫ s in Set.Ioi (0 : ℝ), |K i j s|) ≤ (r : ℝ)) :
    spectralRadius ℂ
      (of fun i j : H => ((∫ s in Set.Ioi (0 : ℝ), K i (.inr j) s : ℝ) : ℂ)) < 1 := by
  classical
  apply hidden_spectralRadius_lt_one _ r hr
  intro i
  have hall := hrow i
  rw [Fintype.sum_sum_type] at hall
  have hpos : 0 ≤ ∑ j : O, ∫ s in Set.Ioi (0 : ℝ), |K i (.inl j) s| :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  have hsum : (∑ j : H, |∫ s in Set.Ioi (0 : ℝ), K i (.inr j) s|) ≤ (r : ℝ) :=
    calc
      _ ≤ ∑ j : H, ∫ s in Set.Ioi (0 : ℝ), |K i (.inr j) s| :=
        Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs
      _ ≤ _ := (le_add_of_nonneg_left hpos).trans hall
  apply NNReal.coe_le_coe.mp
  simpa [Complex.norm_real, Real.norm_eq_abs] using hsum

/-- For a finite hidden population and complex linear-response blocks, if the complex
spectral radius of the hidden block `D` is less than one, the hidden-path series
`∑ₙ B Dⁿ C` converges to the reduced observed coupling minus the direct block `A`.
No bound on the norm of `D` itself and no diagonalizability are assumed.

Sources: Brinkman et al. (2018), Eq. (2) and Fig. 2; convergence under the spectral-radius
hypothesis is derived here by the Gelfand formula. -/
theorem hasSum_hidden_paths {O H : Type*} [Fintype H] [DecidableEq H]
    (A : Matrix O O ℂ) (B : Matrix O H ℂ)
    (C : Matrix H O ℂ) (D : Matrix H H ℂ) (hD : spectralRadius ℂ D < 1) :
    HasSum (fun n : ℕ => B * D ^ n * C) (effectiveResponse A B C D - A) := by
  have hs := summable_of_spectralRadius_lt_one D hD
  have hsum : HasSum (fun n : ℕ => D ^ n) (1 - D)⁻¹ := by
    rw [inv_eq_left_inv hs.tsum_pow_mul_one_sub]
    exact hs.hasSum
  rw [effectiveResponse, add_sub_cancel_left]
  exact hsum.map ((addMonoidHomMulRight C).comp (addMonoidHomMulLeft B))
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)

end ConfoundedHawkes
