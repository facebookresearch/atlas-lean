/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordValues
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# When the expected sum of weighted word values is infinite

`Cslib.Automata.WordProbability.sum_expectation_eq_top_iff` formalizes Remark 1 of
Michaliszyn and Otop, *Non-deterministic weighted automata evaluated over Markov chains*
(arXiv:1908.04625v2). Positive first-hit mass on a rejected word is equivalent to infinite
expected sum.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {α Q S : Type*} [Fintype α] [Fintype Q] [Fintype S]

/-- Expected continuation payoff after one emission, with zero payoff on stopping. -/
private noncomputable def liveStep (M : StoppingSource α S) :
    Module.End ℝ≥0∞ (S → ℝ≥0∞) where
  toFun f s := ∑ e : α × S, M.row s (some e) * f e.2
  map_add' f g := by
    ext s
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext s
    simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem liveStep_mono (M : StoppingSource α S) : Monotone (liveStep M) :=
  fun _ _ h _ => Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e.2) zero_le

private theorem stop_add_liveStep_one (M : StoppingSource α S) :
    (fun s => M.row s none) + liveStep M 1 = 1 := by
  funext s
  simpa [liveStep, tsum_fintype, Fintype.sum_option] using (M.row s).tsum_coe

private theorem sum_pathMass_ofFn (M : StoppingSource α S) (n : ℕ) (s : S) :
    (∑ f : Fin n → α, pathMass (fun i a j => M.row i (some (a, j))) (fun i => M.row i none)
      (List.ofFn f) s) = (liveStep M ^ n) (fun i => M.row i none) s := by
  classical
  induction n generalizing s with
  | zero => simp [List.ofFn_zero, pathMass]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, pathMass]
    change (∑ a, ∑ f : Fin n → α, ∑ t,
      M.row s (some (a, t)) *
        pathMass (fun i b j => M.row i (some (b, j))) (fun i => M.row i none) (List.ofFn f) t) =
      ∑ e : α × S, M.row s (some e) * (liveStep M ^ n) (fun i => M.row i none) e.2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum, ih]

/-- Reachability gives a uniformly positive probability of stopping within a fixed number of
steps. The sum of survival probabilities up to that horizon, divided by this uniform lower
bound, bounds the finite-horizon expected lengths. -/
private theorem tsum_length_mass_lt_top (M : StoppingSource α S) (s : S) :
    (∑' n : ℕ, (n : ℝ≥0∞) * (liveStep M ^ n) (fun i => M.row i none) s) < ⊤ := by
  classical
  let K := liveStep M
  let stop : S → ℝ≥0∞ := fun i => M.row i none
  let m (n : ℕ) := (K ^ n) stop
  let q (n : ℕ) := (K ^ n) 1
  let U (n : ℕ) := ∑ i ∈ Finset.range n, m i
  let V (n : ℕ) := ∑ i ∈ Finset.range n, (i : ℝ≥0∞) • m i
  have hrow : stop + K 1 = 1 := stop_add_liveStep_one M
  have hm (n : ℕ) : m (n + 1) = K (m n) := by
    change (K ^ (n + 1)) stop = K ((K ^ n) stop)
    rw [pow_succ', mul_apply_eq_comp]
  have hq (n : ℕ) : q (n + 1) = K (q n) := by
    change (K ^ (n + 1)) 1 = K ((K ^ n) 1)
    rw [pow_succ', mul_apply_eq_comp]
  have hU (n : ℕ) : U (n + 1) = stop + K (U n) := by
    simp [U, Finset.sum_range_succ', hm, map_sum, m, add_comm]
  have hV (n : ℕ) : V (n + 1) = K (V n + U n) := by
    simp only [V, U, Finset.sum_range_succ', Nat.cast_zero, zero_smul, add_zero, Nat.cast_add,
      Nat.cast_one, hm, add_smul, one_smul, Finset.sum_add_distrib, map_add, map_sum, map_smul]
  have htotal (n : ℕ) : U n + q n = 1 := by
    induction n with
    | zero => simp [U, q]
    | succ n ih => rw [hU, hq, add_assoc, ← map_add, ih, hrow]
  have hUle (n : ℕ) : U n ≤ 1 := by
    intro i
    have h := congrFun (htotal n) i
    exact (le_self_add (b := q n i)).trans_eq h
  have hqle (n : ℕ) : q n ≤ 1 := by
    intro i
    have h := congrFun (htotal n) i
    exact (le_add_self (a := q n i) (b := U n i)).trans_eq h
  have hpos (i : S) : ∃ n, 0 < m n i := by
    obtain ⟨t, hreach, ht⟩ := M.reachesStop i
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, by simpa [m, stop] using ht⟩
    | @head i j h _ ih =>
      obtain ⟨a, ha⟩ := h
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [hm]
      have hprod : 0 < M.row i (some (a, j)) * m n j :=
        pos_iff_ne_zero.mpr (mul_ne_zero ha.ne' hn.ne')
      exact hprod.trans_le <|
        Finset.single_le_sum (f := fun e : α × S => M.row i (some e) * m n e.2)
          (fun _ _ => zero_le) (Finset.mem_univ (a, j))
  choose index hindex using hpos
  let N := Finset.univ.sup index
  have hUpos (i : S) : 0 < U (N + 1) i := by
    have hi : index i ≤ N := Finset.le_sup (Finset.mem_univ i)
    refine (hindex i).trans_le ?_
    simp only [U, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => m j i) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  let r := Finset.univ.sup (q (N + 1))
  have hr : r < 1 := by
    apply (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0∞) < 1)).mpr
    intro i _
    refine (hqle (N + 1) i).lt_of_ne ?_
    intro he
    have h := congrFun (htotal (N + 1)) i
    change U (N + 1) i + q (N + 1) i = 1 at h
    rw [he] at h
    exact (hUpos i).ne' ((add_left_inj_of_ne_top ENNReal.one_ne_top).mp (h.trans (zero_add _).symm))
  let d := 1 - r
  have hd : 0 < d := tsub_pos_of_lt hr
  have hdone : d + r = 1 := tsub_add_cancel_of_le hr.le
  have hdtop : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  let F : S → ℝ≥0∞ := ∑ i ∈ Finset.range (N + 1), q i
  let B : S → ℝ≥0∞ := d⁻¹ • F
  have hF (i : S) : K F i + d ≤ F i := by
    have hqr : q (N + 1) i ≤ r := Finset.le_sup (Finset.mem_univ i)
    have hqd : q (N + 1) i + d ≤ 1 :=
      (add_le_add_left hqr d).trans_eq ((add_comm _ _).trans hdone)
    have hqzero : q 0 i = 1 := by simp [q]
    simp only [F, map_sum, ← hq, Finset.sum_apply]
    rw [Finset.sum_range_succ (f := fun j => q (j + 1) i),
      Finset.sum_range_succ' (f := fun j => q j i), add_assoc, hqzero]
    exact add_le_add_right hqd _
  have hB (i : S) : K B i + 1 ≤ B i := by
    have hinv : d⁻¹ * d = 1 := ENNReal.inv_mul_cancel hd.ne' hdtop
    simp only [B, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hinv, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hF i) zero_le
  have hVle (n : ℕ) : V n ≤ B := by
    induction n with
    | zero => simp [V]
    | succ n ih =>
      intro i
      rw [hV]
      calc
        K (V n + U n) i ≤ K (B + 1) i :=
          liveStep_mono M (add_le_add ih (hUle n)) i
        _ ≤ K B i + 1 := by
          rw [map_add, Pi.add_apply]
          exact add_le_add_right (by simpa [hq, q] using hqle 1 i) _
        _ ≤ B i := hB i
  have hBtop : B s < ⊤ := by
    apply ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hd.ne').lt_top
    simp only [F, Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ => (hqle i s).trans_lt ENNReal.one_lt_top
  refine (ENNReal.tsum_le_of_sum_range_le fun n => ?_).trans_lt hBtop
  simpa only [V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hVle n s

section FiniteWords
variable [MeasurableSpace (List α)] [MeasurableSingletonClass (List α)]

private theorem lintegral_wordLaw (M : StoppingSource α S) (f : List α → ℝ≥0∞) :
    (∫⁻ w, f w ∂M.wordLaw) = ∑' w, M.wordMass w * f w := by
  simp only [StoppingSource.wordLaw, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]

private theorem lintegral_length_lt_top (M : StoppingSource α S) :
    (∫⁻ w, (w.length : ℝ≥0∞) ∂M.wordLaw) < ⊤ := by
  classical
  rw [lintegral_wordLaw]
  cases h : M.initial with
  | none =>
    have hzero (w : List α) : M.wordMass w * (w.length : ℝ≥0∞) = 0 := by
      cases w <;> simp [StoppingSource.wordMass, h]
    simp [hzero]
  | some s =>
    calc
      _ = ∑' y : (Σ n, Fin n → α),
          M.wordMass (List.ofFn y.2) * ((List.ofFn y.2).length : ℝ≥0∞) :=
        (List.equivSigmaTuple.symm.tsum_eq _).symm
      _ = ∑' n : ℕ, (n : ℝ≥0∞) * (liveStep M ^ n) (fun i => M.row i none) s := by
        rw [tsum_sigma']
        congr 1 with n
        simp only [StoppingSource.wordMass, h, List.length_ofFn, tsum_fintype]
        rw [← Finset.sum_mul, sum_pathMass_ofFn, mul_comm]
      _ < ⊤ := tsum_length_mass_lt_top M s

omit [MeasurableSpace (List α)] [MeasurableSingletonClass (List α)] in
private theorem abs_pathSum_le (A : WeightedNFA α Q) (C : ℝ)
    (hC : ∀ s a t (h : t ∈ A.step s a), |(A.weight s a t h : ℝ)| ≤ C)
    {s t : Q} {w : List α} (p : A.toNFA.Path s t w) :
    |(A.pathSum p : ℝ)| ≤ C * w.length := by
  induction p with
  | nil => simp
  | cons j s t a w h p ih =>
    simp only [WeightedNFA.pathSum_cons, Rat.cast_add, List.length_cons, Nat.cast_add,
      Nat.cast_one, mul_add, mul_one]
    exact (abs_add_le _ _).trans (by simpa only [add_comm] using add_le_add (hC s a j h) ih)

/-- Remark 1: the expected sum is $\top$ if and only if some word of positive first-hit mass is
rejected by the underlying NFA. -/
public theorem sum_expectation_eq_top_iff (A : WeightedNFA α Q) (M : StoppingSource α S) :
    signedMean M.wordLaw A.sumValue = ⊤ ↔
      ∃ w, 0 < M.wordMass w ∧ w ∉ A.toNFA.accepts := by
  obtain ⟨lo, hi, bounds⟩ := A.exists_weight_bounds
  let C : ℝ := max |(lo : ℝ)| |(hi : ℝ)|
  have hC : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  have hweight (s a t) (h : t ∈ A.step s a) : |(A.weight s a t h : ℝ)| ≤ C := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hlo : (lo : ℝ) ≤ (A.weight s a t h : ℝ) := by exact_mod_cast (bounds s a t h).1
      exact (neg_le.mp ((neg_le_abs _).trans (le_max_left _ _))).trans hlo
    · have hhi : (A.weight s a t h : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (bounds s a t h).2
      exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))
  let cost (w : List α) := ENNReal.ofReal (C * w.length)
  have hcost (w : List α) : cost w = ENNReal.ofReal C * (w.length : ℝ≥0∞) := by
    change ENNReal.ofReal (C * w.length) = _
    rw [ENNReal.ofReal_mul hC]
    simp
  have hfin : (∫⁻ w, cost w ∂M.wordLaw) < ⊤ := by
    simp_rw [hcost]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_length_lt_top M)
  have hlower (w : List α) : ((-(C * w.length) : ℝ) : EReal) ≤ A.sumValue w := by
    refine le_iInf fun r => EReal.coe_le_coe_iff.mpr ?_
    exact (abs_le.mp (abs_pathSum_le A C hweight r.path)).1
  have hneg : (∫⁻ w, (-(A.sumValue w)).toENNReal ∂M.wordLaw) ≠ ⊤ := by
    refine ((lintegral_mono fun w => ?_).trans_lt hfin).ne
    simpa only [← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal, cost] using
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hlower w))
  lift (∫⁻ w, (-(A.sumValue w)).toENNReal ∂M.wordLaw) to ℝ≥0 using hneg with b hb
  unfold signedMean
  rw [← hb]
  change ((∫⁻ w, (A.sumValue w).toENNReal ∂M.wordLaw : ℝ≥0∞) : EReal) -
    ((b : ℝ) : EReal) = ⊤ ↔ _
  rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.add_coe_eq_top_iff, EReal.coe_ennreal_eq_top_iff]
  constructor
  · contrapose!
    intro h
    apply ne_of_lt
    rw [lintegral_wordLaw] at hfin ⊢
    refine (tsum_le_tsum fun w => ?_).trans_lt hfin
    by_cases hw : M.wordMass w = 0
    · simp [hw]
    have ha := h w (pos_iff_ne_zero.mpr hw)
    obtain ⟨t, ht, hreach⟩ := ha
    obtain ⟨s, hs, hst⟩ := NFA.mem_evalFrom_iff_exists.mp hreach
    obtain ⟨p⟩ := NFA.mem_evalFrom_iff_nonempty_path.mp hst
    have hle : A.sumValue w ≤ ((C * w.length : ℝ) : EReal) :=
      (iInf_le _ ⟨s, t, hs, ht, p⟩).trans
        (EReal.coe_le_coe_iff.mpr (abs_le.mp (abs_pathSum_le A C hweight p)).2)
    have hleCost : (A.sumValue w).toENNReal ≤ cost w := by
      simpa only [cost, EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hle
    exact mul_le_mul_of_nonneg_left hleCost zero_le
  · rintro ⟨w, hmass, hreject⟩
    rw [lintegral_wordLaw]
    apply top_unique
    have h := le_tsum (fun u => M.wordMass u * (A.sumValue u).toENNReal) w
    rwa [(A.sumValue_eq_top_iff w).mpr hreject, EReal.toENNReal_top, ENNReal.mul_top hmass.ne'] at h

end FiniteWords

end Cslib.Automata.WordProbability
