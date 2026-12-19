/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum


/-!
# Slow die-out of the SIS epidemic on a finite graph

This module defines the SIS transition rates, the isoperimetric constant, and the explicit
error constant. For infection rate `β > 0`, recovery rate `1`, `2 ≤ m ≤ |V| / 2`,
`β * isoperimetric G m > 1`, and a nonempty initial infected set on a finite connected graph,
the slow die-out theorem gives a lower bound for survival beyond the stated time.

The proof uses the size function `1 - r ^ min |S| m`, where
`r = 1 / (β * isoperimetric G m)`. Its generator inequality and the transition semigroup
give the stronger bound `(1 - r) / exp 1`; non-explosion and the empty state's infinite
holding time transfer this bound to the extinction time. Nonnegativity of the explicit
error constant then gives the stated estimate.

Source: A. Ganesh, L. Massoulié and D. Towsley, "The effect of network topology on the spread of
epidemics", in *Proceedings of IEEE INFOCOM 2005*, vol. 2, pp. 1455–1466, Theorem 4.1,
doi:10.1109/INFCOM.2005.1498374.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted

open MeasureTheory ProbabilityTheory Finset Matrix Filter Topology
open scoped NNReal ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The total rate of a single transition `S → T` of the SIS process on `G` with infection rate
`β` and recovery rate `δ`: `δ` if `T = S \ {i}` for some `i ∈ S`, and
`β · #{j ∈ S | j ~ i}` if `T = S ∪ {i}` for some `i ∉ S`. -/
noncomputable def jumpRate (G : SimpleGraph V) (β δ : ℝ) (S T : Finset V) : ℝ :=
  ∑ i, ((if i ∈ S ∧ T = S.erase i then δ else 0) +
    (if i ∉ S ∧ T = insert i S then β * ((S.filter (G.Adj i)).card : ℝ) else 0))

/-- The rate matrix of the SIS process on `G`: off the diagonal the single-transition rates,
and on the diagonal minus the total rate out of the state. It is a rate matrix
(`IsRateMatrix`) whenever `β, δ ≥ 0`. -/
noncomputable def sisRateMatrix (G : SimpleGraph V) (β δ : ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  fun S T => if T = S then -∑ U ∈ univ.erase S, jumpRate G β δ S U else jumpRate G β δ S T

open Classical in
/-- The number `E(S, Sᶜ)` of edges of `G` between `S` and its complement. -/
noncomputable def cutSize (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ((univ ×ˢ univ).filter fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card

/-- The generalized isoperimetric constant `η(G, m)` of Ganesh, Massoulié and Towsley (2005,
Eq. (4)): defined via `sInf` of `E(S, Sᶜ) / |S|` over nonempty vertex sets `S` with `|S| ≤ m`.
When `V` is nonempty and `1 ≤ m`, this finite nonempty set attains its minimum; when no admissible
subset exists (for example `m = 0`), Lean's real infimum convention `sInf ∅ = 0` yields `0`. -/
noncomputable def isoperimetric (G : SimpleGraph V) (m : ℕ) : ℝ :=
  sInf ((fun S : Finset V => (cutSize G S : ℝ) / S.card) '' {S | 0 < S.card ∧ S.card ≤ m})

/-- The constant `K = sup_{x ≥ 1} x² c^(x-1)` with `c = e^(1/2) / 2`, which makes the error
term of Theorem 4.1 explicit. -/
noncomputable def dieOutConstant : ℝ :=
  sSup ((fun x : ℝ => x ^ 2 * (Real.exp (1 / 2) / 2) ^ (x - 1)) '' Set.Ici 1)

open scoped Classical in
private lemma generator_formula {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (β δ : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    (sisRateMatrix G β δ *ᵥ f) S =
      ∑ i, ((if i ∈ S then δ * (f (S.erase i) - f S) else 0) +
        (if i ∉ S then β * ((S.filter (G.Adj i)).card : ℝ) *
          (f (insert i S) - f S) else 0)) := by
  classical
  have hsum : (sisRateMatrix G β δ *ᵥ f) S =
      ∑ T, jumpRate G β δ S T * (f T - f S) := by
    calc
      _ = (∑ T ∈ univ.erase S, jumpRate G β δ S T * f T) +
          (-(∑ U ∈ univ.erase S, jumpRate G β δ S U)) * f S := by
        rw [Matrix.mulVec, dotProduct, ← sum_erase_add _ _ (mem_univ S)]
        congr 1
        · apply sum_congr rfl
          intro T hT
          simp [sisRateMatrix, (mem_erase.mp hT).1]
        · simp [sisRateMatrix]
      _ = ∑ T ∈ univ.erase S, jumpRate G β δ S T * (f T - f S) := by
        simp only [mul_sub, sum_sub_distrib]
        rw [← sum_mul]
        ring
      _ = ∑ T, jumpRate G β δ S T * (f T - f S) := by
        rw [← sum_erase_add _ _ (mem_univ S)]
        simp
  rw [hsum]
  simp only [jumpRate, sum_mul, add_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_add_distrib]
  by_cases h : i ∈ S
  · simp [h, sum_ite_eq']
  · simp [h, sum_ite_eq']

open scoped Classical in
private lemma cut_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (cutSize G S : ℝ) = ∑ i ∈ univ \ S, ((S.filter (G.Adj i)).card : ℝ) := by
  classical
  have hs : univ \ S = univ.filter (fun i => i ∉ S) := by
    ext i
    simp
  rw [hs]
  simp only [cutSize, card_eq_sum_ones, sum_filter, sum_product, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases h : i ∈ S
  · simp [h]
  · simp only [h, not_false_eq_true, ite_true]
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext j
    simp [SimpleGraph.adj_comm]
open scoped Classical in
private lemma generator_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (β : ℝ) (f : ℕ → ℝ) (S : Finset V) :
    (sisRateMatrix G β 1 *ᵥ (fun T => f T.card)) S =
      S.card * (f (S.card - 1) - f S.card) +
        β * cutSize G S * (f (S.card + 1) - f S.card) := by
  classical
  rw [generator_formula]
  simp only [sum_add_distrib]
  congr 1
  · have hh : (∑ i, if i ∈ S then 1 * (f (S.erase i).card - f S.card) else 0) =
        ∑ i, if i ∈ S then f (S.card - 1) - f S.card else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases h : i ∈ S
      · simp [h, card_erase_of_mem h]
      · simp [h]
    rw [hh]
    simp
    ring
  · have hh : (∑ i, if i ∉ S then β * ((S.filter (G.Adj i)).card : ℝ) *
        (f (insert i S).card - f S.card) else 0) =
        ∑ i ∈ univ \ S, β * ((S.filter (G.Adj i)).card : ℝ) *
          (f (S.card + 1) - f S.card) := by
      have hs : univ \ S = univ.filter (fun i => i ∉ S) := by
        ext i
        simp
      rw [hs, sum_filter]
      apply sum_congr rfl
      intro i hi
      by_cases h : i ∈ S
      · simp [h]
      · simp [h, card_insert_of_notMem h]
    rw [hh, ← sum_mul, ← mul_sum, ← cut_sum]
private lemma isoperimetric_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (S : Finset V) (hS : 0 < S.card) (hSm : S.card ≤ m) :
    isoperimetric G m ≤ (cutSize G S : ℝ) / S.card := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    positivity
  · exact ⟨S, ⟨hS, hSm⟩, rfl⟩
private noncomputable def potential {V : Type*} (m : ℕ) (r : ℝ) (S : Finset V) : ℝ :=
  1 - r ^ min S.card m
private lemma potential_nonneg {V : Type*} (m : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (S : Finset V) : 0 ≤ potential m r S := by
  unfold potential
  exact sub_nonneg.mpr (pow_le_one₀ hr hr1)
private lemma potential_le_one {V : Type*} (m : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (S : Finset V) : potential m r S ≤ 1 := by
  unfold potential
  exact sub_le_self _ (pow_nonneg hr _)
private lemma potential_ge {V : Type*} (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (S : Finset V) (hS : S.Nonempty) :
    1 - r ≤ potential m r S := by
  unfold potential
  apply sub_le_sub_left
  simpa using pow_le_pow_of_le_one hr hr1 (le_min hS.card_pos hm)
open scoped Classical in
private lemma potential_generator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m) (β r : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hc : ∀ S : Finset V, 0 < S.card → S.card ≤ m →
      (S.card : ℝ) ≤ β * cutSize G S * r) (S : Finset V) :
    0 ≤ (sisRateMatrix G β 1 *ᵥ potential m r) S +
      (2 * m * r ^ (m - 1)) * potential m r S := by
  classical
  change 0 ≤ (sisRateMatrix G β 1 *ᵥ (fun T : Finset V =>
    (fun k => 1 - r ^ min k m) T.card)) S +
    (2 * m * r ^ (m - 1)) * potential m r S
  rw [generator_card G β (fun k => 1 - r ^ min k m) S]
  by_cases hzero : S.card = 0
  · have hS : S = ∅ := card_eq_zero.mp hzero
    simp [hS, cutSize, potential]
  have hk : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr hzero
  by_cases hlt : S.card < m
  · have hmin : min S.card m = S.card := min_eq_left hlt.le
    have hmdec : min (S.card - 1) m = S.card - 1 := min_eq_left (by omega)
    have hminc : min (S.card + 1) m = S.card + 1 := min_eq_left hlt
    have hp : r ^ S.card = r ^ (S.card - 1) * r := by
      rw [← pow_succ]; congr 1; omega
    have hnon : 0 ≤ (S.card : ℝ) * ((1 - r ^ (S.card - 1)) - (1 - r ^ S.card)) +
        β * cutSize G S * ((1 - r ^ (S.card + 1)) - (1 - r ^ S.card)) := by
      rw [hp, pow_succ, hp]
      have h := hc S (by omega) hlt.le
      have hf := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (pow_nonneg hr (S.card - 1)))
        (sub_nonneg.mpr h)
      nlinarith
    simp only [hmin, hmdec, hminc]
    exact add_nonneg hnon (mul_nonneg (by positivity)
      (potential_nonneg m r hr hr1 S))
  by_cases heq : S.card = m
  · have hmin : min S.card m = m := by simp [heq]
    have hmdec : min (S.card - 1) m = m - 1 := by simp [heq]
    have hminc : min (S.card + 1) m = m := by simp [heq]
    rw [hmdec, hmin, hminc, heq]
    simp only [sub_self, mul_zero, add_zero]
    have hp : r ^ m = r ^ (m - 1) * r := by
      rw [← pow_succ]; congr 1; omega
    have hS : S.Nonempty := card_pos.mp (by omega)
    have hg := potential_ge m hm r hr hr1 S hS
    have hn := potential_nonneg m r hr hr1 S
    have hp0 := pow_nonneg hr (m - 1)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hh := mul_nonneg (mul_nonneg hm0 hp0) (by linarith :
      0 ≤ 2 * potential m r S - (1 - r))
    rw [hp]
    nlinarith
  · have hmdec : min (S.card - 1) m = m := min_eq_right (by omega)
    have hmin : min S.card m = m := min_eq_right (by omega)
    have hminc : min (S.card + 1) m = m := min_eq_right (by omega)
    simp only [hmdec, hmin, hminc, sub_self, mul_zero, zero_add]
    exact mul_nonneg (by positivity) (potential_nonneg m r hr hr1 S)

private lemma semigroup_subsolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : IsRateMatrix Q) (f : ι → ℝ) (c t : ℝ)
    (hc : ∀ i, 0 ≤ (Q *ᵥ f) i + c * f i) (ht : 0 ≤ t) :
    (fun i => Real.exp (-(c * t)) * f i) ≤ ctmcTransition Q t *ᵥ f := by
  intro i
  let F : ℝ → ℝ := fun s => Real.exp (c * s) * (ctmcTransition Q s *ᵥ f) i
  have hd (s : ℝ) : HasDerivAt F
      (Real.exp (c * s) *
        (ctmcTransition Q s *ᵥ (fun j => (Q *ᵥ f) j + c * f j)) i) s := by
    have hP := hasDerivAt_ctmcTransition_forward Q s
    have hv : HasDerivAt (fun s => (ctmcTransition Q s *ᵥ f) i)
        (((ctmcTransition Q s * Q) *ᵥ f) i) s := by
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum (u := univ) fun j _ =>
        ((hasDerivAt_pi.1 (hasDerivAt_pi.1 hP i) j).mul_const (f j))
    have he := (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)
    convert he.mul hv using 1
    · rfl
    · rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, mul_add, sum_add_distrib]
      simp only [Function.comp_apply, mul_one]
      have hs : (∑ j, ctmcTransition Q s i j * (c * f j)) =
          c * ∑ j, ctmcTransition Q s i j * f j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
      rw [hs]
      ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      apply sum_nonneg
      intro j hj
      exact mul_nonneg (hQ.ctmcTransition_nonneg (interior_subset hs) i j) (hc j)
  have h := hm (by simp) ht ht
  change F 0 ≤ F t at h
  simp only [F, mul_zero, Real.exp_zero, ctmcTransition_zero, Matrix.one_mulVec,
    one_mul] at h
  have he : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(c * t))).le
  simpa only [← mul_assoc, he, one_mul] using hh

private lemma path_ne_implies_hit_gt {ι : Type*} (Q : Matrix ι ι ℝ) (i z : ι)
    (hz : Q z z = 0) (ω : ℕ → (ι → ι) × ℝ) (t : ℝ≥0)
    (hex : ∃ n, (t : ℝ≥0∞) < ctmcJumpTime Q i ω (n + 1))
    (hx : ctmcPath Q i ω t ≠ z) :
    (t : ℝ≥0∞) < ctmcHittingTime Q i {z} ω := by
  classical
  let n := Nat.find hex
  have hnt : (t : ℝ≥0∞) < ctmcJumpTime Q i ω (n + 1) := Nat.find_spec hex
  have hxn : ctmcJumpChain i ω n ≠ z := by
    simpa only [ctmcPath, hex, dite_true] using hx
  have hne (k : ℕ) (hk : k ≤ n) : ctmcJumpChain i ω k ≠ z := by
    by_cases hkn : k = n
    · simpa [hkn] using hxn
    intro h
    have hT : ctmcJumpTime Q i ω (k + 1) = ∞ := by
      simp [ctmcJumpTime, sum_range_succ, ctmcHoldingTime, h, hz]
    have hmin := Nat.find_min hex (lt_of_le_of_ne hk hkn)
    exact hmin (by rw [hT]; exact ENNReal.coe_lt_top)
  apply lt_of_lt_of_le hnt
  unfold ctmcHittingTime
  apply le_iInf₂
  intro u hu
  apply le_of_not_gt
  intro huT
  have hexu : ∃ k, (u : ℝ≥0∞) < ctmcJumpTime Q i ω (k + 1) := ⟨n, huT⟩
  have hkun : Nat.find hexu ≤ n := Nat.find_min' hexu huT
  have heq : ctmcPath Q i ω u = ctmcJumpChain i ω (Nat.find hexu) := by
    simp only [ctmcPath, hexu, dite_true]
  exact hne _ hkun (by simpa only [Set.mem_singleton_iff, heq] using hu)
private lemma weighted_transition_le_survival {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (Q : Matrix ι ι ℝ) (hQ : IsRateMatrix Q) (i z : ι) (hz : Q z z = 0)
    (f : ι → ℝ) (hfz : f z = 0) (hf : ∀ j, f j ≤ 1) (t : ℝ≥0) :
    (ctmcTransition Q t *ᵥ f) i ≤
      (ctmcInputMeasure hQ).real {ω | (t : ℝ≥0∞) < ctmcHittingTime Q i {z} ω} := by
  classical
  let μ := ctmcInputMeasure hQ
  let E : ι → Set (ℕ → (ι → ι) × ℝ) := fun j => {ω | ctmcPath Q i ω t = j}
  have hsum : (ctmcTransition Q t *ᵥ f) i ≤ μ.real {ω | ctmcPath Q i ω t ≠ z} := by
    have hdis : (↑(univ.erase z) : Set ι).PairwiseDisjoint E := by
      intro a ha b hb hab
      exact Set.disjoint_left.2 fun ω hωa hωb => hab (hωa.symm.trans hωb)
    have hmeas (j : ι) : MeasurableSet (E j) :=
      (measurable_ctmcPath (Q := Q) i t) (measurableSet_singleton j)
    have hUnion : (⋃ j ∈ univ.erase z, E j) = {ω | ctmcPath Q i ω t ≠ z} := by
      ext ω
      simp [E, eq_comm]
    rw [← hUnion, measureReal_biUnion_finset hdis (fun j _ => hmeas j)]
    rw [Matrix.mulVec, dotProduct, ← sum_erase_add _ _ (mem_univ z)]
    simp only [hfz, mul_zero, add_zero]
    apply sum_le_sum
    intro j hj
    rw [hQ.ctmcInputMeasure_real_ctmcPath_eq i j t]
    exact mul_le_of_le_one_right (hQ.ctmcTransition_nonneg t.coe_nonneg i j) (hf j)
  apply hsum.trans
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [hQ.ae_tendsto_ctmcJumpTime i] with ω hω hx
  have hevent : ∀ᶠ n in atTop, (t : ℝ≥0∞) < ctmcJumpTime Q i ω n :=
    hω.eventually (eventually_gt_nhds (ENNReal.coe_lt_top (r := t)))
  obtain ⟨n, hn⟩ := hevent.exists
  have hex : ∃ n, (t : ℝ≥0∞) < ctmcJumpTime Q i ω (n + 1) :=
    ⟨n, hn.trans_le (ctmcJumpTime_mono (Q := Q) i ω (Nat.le_succ n))⟩
  exact path_ne_implies_hit_gt Q i z hz ω t hex hx

private lemma dieOutConstant_nonneg : 0 ≤ dieOutConstant := by
  unfold dieOutConstant
  by_cases hb : BddAbove ((fun x : ℝ => x ^ 2 *
      (Real.exp (1 / 2) / 2) ^ (x - 1)) '' Set.Ici 1)
  · have hmem : (1 : ℝ) ∈ ((fun x : ℝ => x ^ 2 *
        (Real.exp (1 / 2) / 2) ^ (x - 1)) '' Set.Ici 1) := ⟨1, le_rfl, by simp⟩
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_csSup hb hmem)
  · rw [csSup_of_not_bddAbove hb, Real.sSup_empty]
private lemma sis_empty_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (β : ℝ) : sisRateMatrix G β 1 ∅ ∅ = 0 := by
  classical
  simp [sisRateMatrix, jumpRate]

/-- **Slow die-out** (Ganesh, Massoulié and Towsley 2005, Theorem 4.1, Eq. (6), with the error
term made explicit). Let `G` be a finite connected graph on `n` vertices, let `2 ≤ m ≤ n / 2`,
let `β > 0` with `β η(G, m) > 1`, and put `r = 1 / (β η(G, m))`. Run the SIS process with
infection rate `β` and recovery rate `1` from any nonempty set `X₀` (`hQ` records that its rate
matrix is a rate matrix). Then the extinction time `τ` satisfies
`P(τ > ⌊(β η(G, m))^(m-1)⌋ / (2m)) ≥ ((1 - r) / e) (1 - K r^m)`, where
`K = sup_{x ≥ 1} x² (e^(1/2) / 2)^(x-1)` (`dieOutConstant`).

Source: A. Ganesh, L. Massoulié and D. Towsley, "The effect of network topology on the spread of
epidemics", in *Proceedings of IEEE INFOCOM 2005*, vol. 2, pp. 1455–1466, Theorem 4.1,
doi:10.1109/INFCOM.2005.1498374. -/
public theorem prob_extinctionTime_gt_ge (G : SimpleGraph V) (hG : G.Connected) (m : ℕ)
    (hm : 2 ≤ m) (hmn : m ≤ Fintype.card V / 2) (β : ℝ) (hβ : 0 < β)
    (hη : 1 < β * isoperimetric G m) (hQ : IsRateMatrix (sisRateMatrix G β 1))
    (X₀ : Finset V) (hX₀ : X₀.Nonempty) :
    (1 - 1 / (β * isoperimetric G m)) / Real.exp 1 *
        (1 - dieOutConstant * (1 / (β * isoperimetric G m)) ^ m) ≤
      (ctmcInputMeasure hQ).real {ω |
        ENNReal.ofReal (⌊(β * isoperimetric G m) ^ (m - 1)⌋₊ / (2 * m)) <
          ctmcHittingTime (sisRateMatrix G β 1) X₀ {∅} ω}
    := by
  have _ := hG
  have _ := hmn
  let a := β * isoperimetric G m
  let r := 1 / a
  let c := 2 * (m : ℝ) * r ^ (m - 1)
  let t : ℝ := ⌊a ^ (m - 1)⌋₊ / (2 * m)
  have ha : 1 < a := hη
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hr0 : 0 ≤ r := (one_div_pos.mpr ha0).le
  have hr1 : r ≤ 1 := (div_le_one ha0).mpr ha.le
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ht : 0 ≤ t := by positivity
  have hcmp (S : Finset V) (hS : 0 < S.card) (hSm : S.card ≤ m) :
      (S.card : ℝ) ≤ β * cutSize G S * r := by
    have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS
    have hcut := (le_div_iff₀ hcard).mp (isoperimetric_le G m S hS hSm)
    have hmul := mul_le_mul_of_nonneg_left hcut hβ.le
    change (S.card : ℝ) ≤ β * cutSize G S * (1 / a)
    rw [mul_one_div, le_div_iff₀ ha0]
    dsimp [a]
    nlinarith
  have hgen (S : Finset V) :
      0 ≤ (sisRateMatrix G β 1 *ᵥ potential m r) S + c * potential m r S :=
    potential_generator G m hm1 β r hr0 hr1 hcmp S
  have hct : c * t ≤ 1 := by
    have hcancel : r ^ (m - 1) * a ^ (m - 1) = 1 := by
      rw [← mul_pow]
      simp [r, ha0.ne']
    calc
      c * t = r ^ (m - 1) * (⌊a ^ (m - 1)⌋₊ : ℝ) := by
        dsimp [c, t]
        field_simp
      _ ≤ r ^ (m - 1) * a ^ (m - 1) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (pow_nonneg ha0.le _))
          (pow_nonneg hr0 _)
      _ = 1 := hcancel
  have hexp : 1 / Real.exp 1 ≤ Real.exp (-(c * t)) := by
    simpa only [Real.exp_neg, one_div] using Real.exp_le_exp.mpr (neg_le_neg hct)
  have hinit := potential_ge m hm1 r hr0 hr1 X₀ hX₀
  have hsem := semigroup_subsolution (sisRateMatrix G β 1) hQ (potential m r) c t
    hgen ht X₀
  have hsur := weighted_transition_le_survival (sisRateMatrix G β 1) hQ X₀ ∅
    (sis_empty_diag G β) (potential m r) (by simp [potential])
    (potential_le_one m r hr0) ⟨t, ht⟩
  have hstrong : (1 - r) / Real.exp 1 ≤
      (ctmcInputMeasure hQ).real {ω |
        ENNReal.ofReal t < ctmcHittingTime (sisRateMatrix G β 1) X₀ {∅} ω} := by
    have hmule := mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr hr1)
    have hmuli := mul_le_mul_of_nonneg_left hinit (Real.exp_pos (-(c * t))).le
    have hp := (hmule.trans hmuli).trans hsem
    have hh := hp.trans hsur
    rw [ENNReal.ofReal_eq_coe_nnreal ht]
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using! hh
  have hcoef : 1 - dieOutConstant * r ^ m ≤ 1 :=
    sub_le_self _ (mul_nonneg dieOutConstant_nonneg (pow_nonneg hr0 m))
  change (1 - r) / Real.exp 1 * (1 - dieOutConstant * r ^ m) ≤ _
  exact (mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr hr1)
    (Real.exp_pos 1).le) hcoef).trans hstrong

end WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted
