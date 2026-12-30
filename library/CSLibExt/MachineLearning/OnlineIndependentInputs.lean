/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineClassification
public import CSLibExt.MachineLearning.PACLearning.Growth
import CSLibExt.MachineLearning.HedgeTuning
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Online classification with independent inputs

In online binary classification, the learner sees an input, predicts its label with some
probability, and then sees the label. If an adversary chooses the inputs, a finite VC dimension is
not enough: the thresholds on the line have VC dimension at most `1`, yet every learner can be
forced to a regret of `n/2` over `n` rounds. If the inputs are independent with a common law,
unknown to the learner, a finite VC dimension suffices, even when the labels are chosen by an
adversary who knows all the inputs, future ones included.

* `exists_learner_regret_le`: for a countable class of VC dimension at most `V`, there is a learner
  whose regret is at most `R(x)` on every input sequence `x` and every labeling, at every horizon up
  to `2^K`, where `R` depends neither on the labels nor on the law of the inputs, and over `2^K`
  independent inputs of any common law it is integrable with mean at most
  `1 + (1 + √2) √(2^K V K log 2 / 2) + V K (K + 3) + K`.
* `thresholds_regret_ge`: the thresholds on the line have VC dimension at most `1`, but every
  learner has regret at least `n/2` on some sequence of `n` inputs labeled by a threshold.

Proof ideas. The learner restarts exponential weights at the times `2^j`, with one expert for each
labeling of the `2^j` earlier inputs by the class; by the Sauer–Shelah lemma there are at most
`2^{(j+1)V}` experts. An expert agrees with the function it represents on the earlier inputs, so
they differ on the inputs of the block at most `D_j(x)` times, the largest number of disagreements
there between two functions of the class that agree on the earlier inputs; exchanging the earlier
and the current inputs at random, which does not change their law, gives `E D_j ≤ 2(j + 2)V + 1`.
For the thresholds, the inputs are chosen by bisection: each is the midpoint of the interval of
thresholds that agree with the earlier labels, and its label is the one to which the learner gives
probability at most `1/2`.

## References

* A. Lazaric and R. Munos, *Learning with stochastic inputs and adversarial outputs*, Journal
  of Computer and System Sciences 78 (2012) (not read; unverified).
* [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press, 2014][shalevshwartz2014understanding] (not read;
  unverified).
* S. Ben-David, D. Pál and S. Shalev-Shwartz, *Agnostic online learning*, COLT 2009 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineClassification

open Finset MeasureTheory
open Cslib.MachineLearning.PACLearning (vcDim HasFiniteVCDim traceFamily mem_traceFamily
  card_traceFamily_le_sum_vcDim)

variable {X : Type*}

/-! ### Traces on positions -/

-- `∑_{k ≤ V} C(n, k) ≤ (n + 1)^V`.
private lemma sum_choose_le_pow (n V : ℕ) : ∑ k ∈ Iic V, n.choose k ≤ (n + 1) ^ V := by
  rw [← Nat.range_succ_eq_Iic]
  induction V with
  | zero => simp
  | succ V ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : n.choose (V + 1) ≤ n * (n + 1) ^ V := by
      calc n.choose (V + 1) ≤ n ^ (V + 1) := Nat.choose_le_pow n (V + 1)
        _ = n * n ^ V := by ring
        _ ≤ n * (n + 1) ^ V := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) V)
    nlinarith

-- The traces of `H` on the positions `p`: the labelings `i ↦ h (p i)` for `h ∈ H`.
private noncomputable def posTraces (H : Set (X → Bool)) {ι : Type*} [Fintype ι] (p : ι → X) :
    Finset (ι → Bool) := by
  classical exact univ.filter fun τ => ∃ h ∈ H, ∀ i, h (p i) = τ i

private lemma mem_posTraces {H : Set (X → Bool)} {ι : Type*} [Fintype ι] {p : ι → X}
    {τ : ι → Bool} : τ ∈ posTraces H p ↔ ∃ h ∈ H, ∀ i, h (p i) = τ i := by
  classical
  simp [posTraces]

-- Sauer–Shelah on positions: at most `(card ι + 1)^V` traces.
private lemma card_posTraces_le {H : Set (X → Bool)} (hfin : HasFiniteVCDim H) {V : ℕ}
    (hV : vcDim H ≤ V) {ι : Type*} [Fintype ι] (p : ι → X) :
    (posTraces H p).card ≤ (Fintype.card ι + 1) ^ V := by
  classical
  set P : Finset X := univ.image p with hP
  have hpP : ∀ i, p i ∈ P := fun i => mem_image.2 ⟨i, mem_univ _, rfl⟩
  let f : Finset P → (ι → Bool) := fun t i => decide ((⟨p i, hpP i⟩ : P) ∈ t)
  have hsub : posTraces H p ⊆ (traceFamily H P).image f := by
    intro τ hτ
    obtain ⟨h, hh, hτ⟩ := mem_posTraces.1 hτ
    refine mem_image.2 ⟨univ.filter fun z : P => h z = true, ?_, ?_⟩
    · rw [mem_traceFamily]
      exact ⟨h, hh, fun z => by simp⟩
    · funext i
      simp only [f, mem_filter, mem_univ, true_and, ← hτ i]
      cases h (p i) <;> simp
  have hPc : P.card ≤ Fintype.card ι := card_image_le.trans (by simp)
  calc (posTraces H p).card ≤ ((traceFamily H P).image f).card := card_le_card hsub
    _ ≤ (traceFamily H P).card := card_image_le
    _ ≤ ∑ k ∈ Iic (vcDim H), P.card.choose k := card_traceFamily_le_sum_vcDim hfin P
    _ ≤ ∑ k ∈ Iic V, (Fintype.card ι).choose k := by
        refine (sum_le_sum_of_subset (Iic_subset_Iic.2 hV)).trans ?_
        exact sum_le_sum fun k _ => Nat.choose_le_choose k hPc
    _ ≤ (Fintype.card ι + 1) ^ V := sum_choose_le_pow _ _

/-! ### Swapping the two halves of a double sample -/

-- Flip the Boolean of a position `(i, b)` when `i ∈ S`.
private def swapQ {m : ℕ} (S : Finset (Fin m)) (q : Fin m × Bool) : Fin m × Bool :=
  (q.1, xor q.2 (decide (q.1 ∈ S)))

private lemma swapQ_swapQ {m : ℕ} (S : Finset (Fin m)) (q : Fin m × Bool) :
    swapQ S (swapQ S q) = q := by
  obtain ⟨i, b⟩ := q
  by_cases h : i ∈ S <;> cases b <;> simp [swapQ, h]

-- The number of positions of the second half where two traces differ, if they agree on the
-- first half, and `0` otherwise.
private def dval {m : ℕ} (τ τ' : Fin m × Bool → Bool) : ℕ :=
  if ∀ i, τ (i, false) = τ' (i, false) then
    (univ.filter fun i => τ (i, true) ≠ τ' (i, true)).card else 0

private lemma dval_le {m : ℕ} (τ τ' : Fin m × Bool → Bool) : dval τ τ' ≤ m := by
  unfold dval
  split_ifs
  · exact (card_le_univ _).trans (by simp)
  · exact Nat.zero_le _

-- For one pair of traces, at most `2^(m - r)` swap sets make it disagree on `r` positions of the
-- second half while agreeing on the first.
private lemma card_swap_mul_le {m r : ℕ} (hr : 1 ≤ r) (τ τ' : Fin m × Bool → Bool) :
    (univ.filter fun S : Finset (Fin m) =>
      r ≤ dval (τ ∘ swapQ S) (τ' ∘ swapQ S)).card * 2 ^ r ≤ 2 ^ m := by
  classical
  set F := univ.filter fun i : Fin m => τ (i, false) ≠ τ' (i, false) ∨
    τ (i, true) ≠ τ' (i, true) with hF
  set Aset := univ.filter fun i : Fin m => τ (i, false) ≠ τ' (i, false) with hA
  set W := univ.filter fun S : Finset (Fin m) => r ≤ dval (τ ∘ swapQ S) (τ' ∘ swapQ S) with hW
  -- a swap set in `W` keeps the first halves equal
  have hvalid : ∀ S ∈ W, ∀ i, τ (i, decide (i ∈ S)) = τ' (i, decide (i ∈ S)) := by
    intro S hS i
    rw [hW, mem_filter] at hS
    have h := hS.2
    unfold dval at h
    split_ifs at h with hc
    · have := hc i
      simpa [swapQ] using this
    · omega
  -- and its count is at most the size of `F`
  have hcount : ∀ S ∈ W, r ≤ F.card := by
    intro S hS
    have h := (mem_filter.1 hS).2
    unfold dval at h
    split_ifs at h with hc
    · refine h.trans (card_le_card fun i hi => ?_)
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      have hv := hvalid S hS i
      by_cases hiS : i ∈ S
      · left
        simpa [swapQ, hiS] using hi.2
      · right
        simpa [swapQ, hiS] using hi.2
    · omega
  -- on `F`, a swap set in `W` is determined
  have hdet : ∀ S ∈ W, S = (S \ F) ∪ Aset := by
    intro S hS
    ext i
    have hv := hvalid S hS i
    simp only [mem_union, mem_sdiff, hF, hA, mem_filter, mem_univ, true_and]
    by_cases hiS : i ∈ S
    · simp only [hiS, decide_true] at hv
      simp only [hiS, true_iff]
      tauto
    · simp only [hiS, decide_false] at hv
      simp only [hiS, false_iff]
      tauto
  rcases W.eq_empty_or_nonempty with hWe | ⟨S0, hS0⟩
  · rw [hWe, card_empty, zero_mul]
    exact Nat.zero_le _
  have hrF := hcount S0 hS0
  have hFm : F.card ≤ m := (card_le_univ _).trans (by simp)
  have hinj : Set.InjOn (fun S => S \ F) W := by
    intro S1 h1 S2 h2 h12
    rw [hdet S1 h1, hdet S2 h2]
    simp only at h12
    rw [h12]
  have hcard : W.card ≤ (univ \ F).powerset.card :=
    card_le_card_of_injOn (fun S => S \ F)
      (fun S _ => mem_powerset.2 (sdiff_subset_sdiff (subset_univ _) le_rfl)) hinj
  rw [card_powerset, card_univ_sdiff, Fintype.card_fin] at hcard
  calc W.card * 2 ^ r ≤ 2 ^ (m - F.card) * 2 ^ F.card :=
        Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by norm_num) hrF)
    _ = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hFm]

-- `∑_{1 ≤ r ≤ m} min(1, 2^L / 2^r) ≤ L + 1`.
private lemma sum_min_le (L : ℕ) : ∀ m : ℕ,
    ∑ r ∈ Icc 1 m, min 1 ((2 : ℝ) ^ L / 2 ^ r) ≤ if m ≤ L then (m : ℝ) else L + 1 - 2 ^ L / 2 ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := sum_min_le L m
    rw [sum_Icc_succ_top (by omega)]
    have h2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    by_cases hm : m + 1 ≤ L
    · rw [ite_eq_left (by omega)] at ih
      rw [ite_eq_left hm]
      push_cast
      linarith [min_le_left (1 : ℝ) (2 ^ L / 2 ^ (m + 1))]
    · rw [ite_eq_right hm]
      have hle : (2 : ℝ) ^ L / 2 ^ (m + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ h2, pow_succ]
        have : (2 : ℝ) ^ L ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      rw [min_eq_right (by linarith)]
      have e : (2 : ℝ) ^ L / 2 ^ m = 2 * (2 ^ L / 2 ^ (m + 1)) := by
        rw [pow_succ]
        field_simp
      by_cases hmL : m ≤ L
      · rw [ite_eq_left hmL] at ih
        have hmL' : m = L := by omega
        subst hmL'
        have : (2 : ℝ) ^ m / 2 ^ (m + 1) = 1 / 2 := by
          rw [pow_succ]
          field_simp
        rw [this]
        linarith
      · rw [ite_eq_right hmL] at ih
        linarith

private lemma sum_min_le' (L m : ℕ) : ∑ r ∈ Icc 1 m, min 1 ((2 : ℝ) ^ L / 2 ^ r) ≤ L + 1 := by
  refine (sum_min_le L m).trans ?_
  split_ifs with h
  · have : (m : ℝ) ≤ L := by exact_mod_cast h
    linarith
  · have : (0 : ℝ) ≤ 2 ^ L / 2 ^ m := by positivity
    linarith

-- The double-sample count: averaged over the swap sets, the largest disagreement between two
-- traces of `T` on the second half, among pairs that agree on the first half, is at most
-- `L + 1` when `|T|² ≤ 2^L`.
private lemma sum_sup_dval_le {m L : ℕ} (T : Finset (Fin m × Bool → Bool))
    (hT : T.card ^ 2 ≤ 2 ^ L) :
    (∑ S : Finset (Fin m), (((T ×ˢ T).sup fun pr =>
      dval (pr.1 ∘ swapQ S) (pr.2 ∘ swapQ S) : ℕ) : ℝ)) ≤ (L + 1) * 2 ^ m := by
  classical
  set G : Finset (Fin m) → ℕ := fun S => (T ×ˢ T).sup fun pr =>
    dval (pr.1 ∘ swapQ S) (pr.2 ∘ swapQ S) with hG
  have hGm : ∀ S, G S ≤ m := fun S => Finset.sup_le fun pr _ => dval_le _ _
  -- `G S` is the number of `r ∈ [1, m]` with `r ≤ G S`
  have hcount : ∀ S, (G S : ℝ) = ∑ r ∈ Icc 1 m, if r ≤ G S then (1 : ℝ) else 0 := by
    intro S
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    have : (Icc 1 m).filter (fun r => r ≤ G S) = Icc 1 (G S) := by
      ext r
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans (hGm S)⟩, h2⟩
    rw [this, Nat.card_Icc]
    simp
  -- for every `r ≥ 1`, few swap sets reach `r`
  have hr : ∀ r ∈ Icc 1 m,
      ((univ.filter fun S : Finset (Fin m) => r ≤ G S).card : ℝ) ≤
        2 ^ m * min 1 ((2 : ℝ) ^ L / 2 ^ r) := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
    have hsub : (univ.filter fun S : Finset (Fin m) => r ≤ G S) ⊆
        (T ×ˢ T).biUnion fun pr => univ.filter fun S : Finset (Fin m) =>
          r ≤ dval (pr.1 ∘ swapQ S) (pr.2 ∘ swapQ S) := by
      intro S hS
      rw [mem_filter] at hS
      obtain ⟨pr, hpr, hle⟩ := (Finset.le_sup_iff (by rw [Nat.bot_eq_zero]; omega)).1 hS.2
      exact mem_biUnion.2 ⟨pr, hpr, mem_filter.2 ⟨mem_univ _, hle⟩⟩
    have h1 : ((univ.filter fun S : Finset (Fin m) => r ≤ G S).card : ℝ) ≤ 2 ^ m := by
      have := card_le_univ (univ.filter fun S : Finset (Fin m) => r ≤ G S)
      rw [Fintype.card_finset, Fintype.card_fin] at this
      exact_mod_cast this
    have h2 : ((univ.filter fun S : Finset (Fin m) => r ≤ G S).card : ℝ) * 2 ^ r ≤
        2 ^ L * 2 ^ m := by
      have hb := card_le_card hsub
      have hbu := card_biUnion_le (s := T ×ˢ T) (t := fun pr =>
        univ.filter fun S : Finset (Fin m) => r ≤ dval (pr.1 ∘ swapQ S) (pr.2 ∘ swapQ S))
      have hmul : ((T ×ˢ T).sum fun pr => (univ.filter fun S : Finset (Fin m) =>
          r ≤ dval (pr.1 ∘ swapQ S) (pr.2 ∘ swapQ S)).card) * 2 ^ r ≤ T.card ^ 2 * 2 ^ m := by
        rw [sum_mul, sq, ← card_product]
        calc _ ≤ ∑ _pr ∈ T ×ˢ T, 2 ^ m := sum_le_sum fun pr _ => card_swap_mul_le hr1 _ _
          _ = (T ×ˢ T).card * 2 ^ m := by rw [sum_const, smul_eq_mul]
      have hnat : (univ.filter fun S : Finset (Fin m) => r ≤ G S).card * 2 ^ r ≤
          2 ^ L * 2 ^ m :=
        calc _ ≤ ((T ×ˢ T).sum fun pr => (univ.filter fun S : Finset (Fin m) =>
              r ≤ dval (pr.1 ∘ swapQ S) (pr.2 ∘ swapQ S)).card) * 2 ^ r :=
              Nat.mul_le_mul_right _ (hb.trans hbu)
          _ ≤ T.card ^ 2 * 2 ^ m := hmul
          _ ≤ 2 ^ L * 2 ^ m := Nat.mul_le_mul_right _ hT
      exact_mod_cast hnat
    have h2r : (0 : ℝ) < 2 ^ r := by positivity
    rcases le_total 1 ((2 : ℝ) ^ L / 2 ^ r) with h | h
    · rw [min_eq_left h, mul_one]
      exact h1
    · rw [min_eq_right h, mul_div_assoc', le_div_iff₀ h2r]
      linarith
  calc (∑ S : Finset (Fin m), (G S : ℝ))
      = ∑ r ∈ Icc 1 m, ((univ.filter fun S : Finset (Fin m) => r ≤ G S).card : ℝ) := by
        simp only [hcount]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_boole]
    _ ≤ ∑ r ∈ Icc 1 m, 2 ^ m * min 1 ((2 : ℝ) ^ L / 2 ^ r) := sum_le_sum hr
    _ = 2 ^ m * ∑ r ∈ Icc 1 m, min 1 ((2 : ℝ) ^ L / 2 ^ r) := by rw [mul_sum]
    _ ≤ 2 ^ m * (L + 1) := mul_le_mul_of_nonneg_left (sum_min_le' L m) (by positivity)
    _ = (L + 1) * 2 ^ m := by ring

/-! ### The learner -/

-- A function of `H` with the trace `τ` on the positions `p`, when there is one.
private noncomputable def rep (H : Set (X → Bool)) {ι : Type*} (p : ι → X) (τ : ι → Bool) :
    X → Bool :=
  Classical.epsilon fun h => h ∈ H ∧ ∀ i, h (p i) = τ i

private lemma rep_spec {H : Set (X → Bool)} {ι : Type*} [Fintype ι] {p : ι → X}
    {τ : ι → Bool} (hτ : τ ∈ posTraces H p) : rep H p τ ∈ H ∧ ∀ i, rep H p τ (p i) = τ i :=
  Classical.epsilon_spec (mem_posTraces.1 hτ)

-- The learning rate of block `j`: `η_j = √(8 V (j + 1) log 2 / 2^j)`.
private noncomputable def eta (V j : ℕ) : ℝ := √(8 * (V * (j + 1) * Real.log 2) / 2 ^ j)

-- Exponential weights in block `j` after `d` of its rounds, with one expert for each trace of `H`
-- on the `2^j` inputs before the block, the expert being a function of `H` with that trace.
private noncomputable def blockCore (H : Set (X → Bool)) (V j : ℕ) {d : ℕ}
    (past : Fin (2 ^ j) → X) (bx : Fin d → X) (bys : Fin d → Bool) (x : X) : ℝ :=
  Hedge.roundLoss (Hedge.weights (eta V j)
      (List.ofFn fun s : Fin d => fun e : Fin (posTraces H past).card =>
        |((rep H past ((posTraces H past).equivFin.symm e) (bx s)).toNat : ℝ) -
          (bys s).toNat|) fun _ => 1)
    fun e => ((rep H past ((posTraces H past).equivFin.symm e) x).toNat : ℝ)

-- The prediction at time `t` (counted from `0`): `1/2` at `t = 0`; for `t ∈ [2^j, 2^(j+1))`,
-- exponential weights restarted at `2^j`.
private noncomputable def pred (H : Set (X → Bool)) (V : ℕ) (xs : ℕ → X) (ys : ℕ → Bool)
    (t : ℕ) (x : X) : ℝ :=
  if t = 0 then 1 / 2 else
    blockCore H V (Nat.log 2 t) (d := t - 2 ^ Nat.log 2 t) (fun i => xs i)
      (fun s => xs (2 ^ Nat.log 2 t + s)) (fun s => ys (2 ^ Nat.log 2 t + s)) x

private lemma weights_pos (η : ℝ) {n : ℕ} (ls : List (Fin n → ℝ)) (e : Fin n) :
    0 < Hedge.weights η ls (fun _ => 1) e := by
  rw [Hedge.weights_apply, one_mul]
  exact Real.exp_pos _

-- A weighted average of numbers in `[0, 1]` lies in `[0, 1]`.
private lemma roundLoss_mem {n : ℕ} {w v : Fin n → ℝ} (hw : ∀ e, 0 < w e)
    (hv : ∀ e, 0 ≤ v e ∧ v e ≤ 1) : 0 ≤ Hedge.roundLoss w v ∧ Hedge.roundLoss w v ≤ 1 := by
  unfold Hedge.roundLoss Hedge.total
  have h0 : 0 ≤ ∑ e, w e := sum_nonneg fun e _ => (hw e).le
  refine ⟨div_nonneg (sum_nonneg fun e _ => mul_nonneg (hw e).le (hv e).1) h0,
    div_le_one_of_le₀ (sum_le_sum fun e _ => ?_) h0⟩
  calc w e * v e ≤ w e * 1 := mul_le_mul_of_nonneg_left (hv e).2 (hw e).le
    _ = w e := mul_one _

private lemma toNat_mem (b : Bool) : 0 ≤ (b.toNat : ℝ) ∧ (b.toNat : ℝ) ≤ 1 := by
  cases b <;> simp

private lemma pred_mem (H : Set (X → Bool)) (V : ℕ) (xs : ℕ → X) (ys : ℕ → Bool) (t : ℕ)
    (x : X) : 0 ≤ pred H V xs ys t x ∧ pred H V xs ys t x ≤ 1 := by
  unfold pred
  split_ifs
  · norm_num
  · exact roundLoss_mem (weights_pos _ _) fun e => toNat_mem _

-- The learner of the protocol: the prediction from the earlier examples and the input.
private noncomputable def learner (H : Set (X → Bool)) (V : ℕ) :
    List (X × Bool) → X → unitInterval := fun l x =>
  ⟨pred H V (fun s => (l[s]?.map Prod.fst).getD x) (fun s => (l[s]?.map Prod.snd).getD false)
    l.length x, pred_mem _ _ _ _ _ _⟩

-- The prediction at time `t` uses only the inputs and labels before `t`.
private lemma pred_congr (H : Set (X → Bool)) (V : ℕ) {xs xs' : ℕ → X} {ys ys' : ℕ → Bool}
    {t : ℕ} (hx : ∀ s < t, xs s = xs' s) (hy : ∀ s < t, ys s = ys' s) (x : X) :
    pred H V xs ys t x = pred H V xs' ys' t x := by
  unfold pred
  split_ifs with ht
  · rfl
  · have hle := Nat.pow_log_le_self 2 ht
    have h1 : (fun i : Fin (2 ^ Nat.log 2 t) => xs i) = fun i : Fin (2 ^ Nat.log 2 t) => xs' i :=
      funext fun i => hx _ (by omega)
    have h2 : (fun s : Fin (t - 2 ^ Nat.log 2 t) => xs (2 ^ Nat.log 2 t + s)) =
        fun s : Fin (t - 2 ^ Nat.log 2 t) => xs' (2 ^ Nat.log 2 t + s) :=
      funext fun s => hx _ (by omega)
    have h3 : (fun s : Fin (t - 2 ^ Nat.log 2 t) => ys (2 ^ Nat.log 2 t + s)) =
        fun s : Fin (t - 2 ^ Nat.log 2 t) => ys' (2 ^ Nat.log 2 t + s) :=
      funext fun s => hy _ (by omega)
    rw [h1, h2, h3]

private lemma blockCore_len_congr (H : Set (X → Bool)) (V j : ℕ) (past : Fin (2 ^ j) → X)
    (f : ℕ → X) (g : ℕ → Bool) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (x : X) :
    blockCore H V j (d := d₁) past (fun s => f s) (fun s => g s) x =
      blockCore H V j (d := d₂) past (fun s => f s) (fun s => g s) x := by
  subst hd
  rfl

-- In block `j`, the prediction is that of exponential weights restarted at `2^j`.
private lemma pred_block (H : Set (X → Bool)) (V : ℕ) (xs : ℕ → X) (ys : ℕ → Bool) {j d : ℕ}
    (hd : d < 2 ^ j) (x : X) :
    pred H V xs ys (2 ^ j + d) x = blockCore H V j (d := d) (fun i => xs i)
      (fun s => xs (2 ^ j + s)) (fun s => ys (2 ^ j + s)) x := by
  have hlog : Nat.log 2 (2 ^ j + d) = j :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  have hne : 2 ^ j + d ≠ 0 := by positivity
  have key : ∀ k, k = j → blockCore H V k (d := 2 ^ j + d - 2 ^ k) (fun i => xs i)
      (fun s => xs (2 ^ k + s)) (fun s => ys (2 ^ k + s)) x =
      blockCore H V j (d := d) (fun i => xs i) (fun s => xs (2 ^ j + s))
        (fun s => ys (2 ^ j + s)) x := by
    rintro k rfl
    exact blockCore_len_congr H V k _ (fun s => xs (2 ^ k + s)) (fun s => ys (2 ^ k + s))
      (by omega) x
  unfold pred
  rw [ite_eq_right hne]
  exact key _ hlog

-- For predictions in `{0, 1}`, the absolute loss of the weighted average is the weighted average
-- of the absolute losses.
private lemma abs_roundLoss {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ e, 0 < w e)
    (b : Fin n → Bool) (y : Bool) :
    |Hedge.roundLoss w (fun e => ((b e).toNat : ℝ)) - y.toNat| =
      Hedge.roundLoss w fun e => |((b e).toNat : ℝ) - y.toNat| := by
  have htot : 0 < Hedge.total w :=
    sum_pos (fun e _ => hw e) ⟨⟨0, hn⟩, mem_univ _⟩
  have hmem := roundLoss_mem hw fun e => toNat_mem (b e)
  unfold Hedge.roundLoss at hmem ⊢
  cases y
  · simp only [Bool.toNat_false, Nat.cast_zero, sub_zero]
    rw [abs_of_nonneg hmem.1]
    congr 1
    exact sum_congr rfl fun e _ => by rw [abs_of_nonneg (toNat_mem (b e)).1]
  · simp only [Bool.toNat_true, Nat.cast_one]
    rw [abs_of_nonpos (by linarith [hmem.2])]
    have e1 : ∀ e, |((b e).toNat : ℝ) - 1| = 1 - (b e).toNat := fun e => by
      rw [abs_of_nonpos (by linarith [(toNat_mem (b e)).2])]
      ring
    simp only [e1, mul_sub, mul_one, sum_sub_distrib]
    have hT : (∑ x, w x) = Hedge.total w := rfl
    rw [sub_div, hT, div_self htot.ne']
    ring

-- The regret of block `j` against the expert of a trace: at most `√(2^j V (j + 1) log 2 / 2)`.
private lemma block_regret_le {H : Set (X → Bool)} (hfin : HasFiniteVCDim H) {V : ℕ}
    (hV : vcDim H ≤ V) (hV1 : 1 ≤ V) (xs : ℕ → X) (ys : ℕ → Bool) (j d : ℕ) (hd : d ≤ 2 ^ j)
    {τ : Fin (2 ^ j) → Bool} (hτ : τ ∈ posTraces H fun i : Fin (2 ^ j) => xs i) :
    ∑ s ∈ range d, |pred H V xs ys (2 ^ j + s) (xs (2 ^ j + s)) - (ys (2 ^ j + s)).toNat| ≤
      ∑ s ∈ range d, |((rep H (fun i : Fin (2 ^ j) => xs i) τ (xs (2 ^ j + s))).toNat : ℝ) -
        (ys (2 ^ j + s)).toNat| + √(2 ^ j * (V * (j + 1) * Real.log 2) / 2) := by
  set past : Fin (2 ^ j) → X := fun i => xs i with hpast
  set T := posTraces H past with hT
  set n := T.card with hn
  have hn0 : 0 < n := card_pos.2 ⟨τ, hτ⟩
  set g : Fin n → X → Bool := fun e => rep H past (T.equivFin.symm e) with hg
  set ℓ : ℕ → Fin n → ℝ := fun u e => |((g e (xs u)).toNat : ℝ) - (ys u).toNat| with hℓ
  set lst : ℕ → List (Fin n → ℝ) := fun d => List.ofFn fun s : Fin d => ℓ (2 ^ j + s) with hlst
  set η := eta V j with hη
  -- the loss of each round is the Hedge loss of that round
  have hround : ∀ s < 2 ^ j, |pred H V xs ys (2 ^ j + s) (xs (2 ^ j + s)) -
      (ys (2 ^ j + s)).toNat| = Hedge.roundLoss (Hedge.weights η (lst s) fun _ => 1)
        (ℓ (2 ^ j + s)) := by
    intro s hs
    rw [pred_block H V xs ys hs]
    exact abs_roundLoss hn0 (weights_pos _ _) _ _
  -- so the loss of the block is the loss of Hedge
  have hsum : ∀ d' ≤ 2 ^ j, ∑ s ∈ range d', |pred H V xs ys (2 ^ j + s) (xs (2 ^ j + s)) -
      (ys (2 ^ j + s)).toNat| = Hedge.algLoss η (lst d') fun _ => 1 := by
    intro d' hd'
    induction d' with
    | zero => simp [hlst, Hedge.algLoss]
    | succ d' ih =>
      rw [sum_range_succ, ih (by omega), hround d' (by omega)]
      have hl : lst (d' + 1) = lst d' ++ [ℓ (2 ^ j + d')] := by
        simp only [hlst, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
      rw [hl, Hedge.algLoss_append]
      simp [Hedge.algLoss]
  -- the expert of `τ`
  set eτ : Fin n := T.equivFin ⟨τ, hτ⟩ with heτ
  have hgτ : g eτ = rep H past τ := by
    simp only [hg, heτ, Equiv.symm_apply_apply]
  have hexp : Hedge.expertLoss eτ (lst d) = ∑ s ∈ range d,
      |((rep H past τ (xs (2 ^ j + s))).toNat : ℝ) - (ys (2 ^ j + s)).toNat| := by
    simp only [Hedge.expertLoss, hlst, List.map_ofFn, List.sum_ofFn]
    rw [← Fin.sum_univ_eq_sum_range (fun s =>
      |((rep H past τ (xs (2 ^ j + s))).toNat : ℝ) - (ys (2 ^ j + s)).toNat|) d]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Function.comp_apply, hℓ, hgτ]
  have hb : Hedge.Bounded (lst d) := by
    intro l hl e
    simp only [hlst, List.mem_ofFn] at hl
    obtain ⟨s, rfl⟩ := hl
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_le]
    have := toNat_mem (g e (xs (2 ^ j + s)))
    have := toNat_mem (ys (2 ^ j + s))
    constructor <;> linarith
  -- the number of experts
  set L : ℝ := V * (j + 1) * Real.log 2 with hL
  have hL0 : 0 < L := by
    have : (1 : ℝ) ≤ V := by exact_mod_cast hV1
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hlogn : Real.log n ≤ L := by
    have hcard := card_posTraces_le hfin hV past
    rw [Fintype.card_fin] at hcard
    have h2 : n ≤ 2 ^ ((j + 1) * V) := by
      refine hcard.trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega) V
    have h3 : (n : ℝ) ≤ 2 ^ ((j + 1) * V) := by exact_mod_cast h2
    calc Real.log n ≤ Real.log (2 ^ ((j + 1) * V)) :=
          Real.log_le_log (by exact_mod_cast hn0) h3
      _ = L := by rw [Real.log_pow, hL]; push_cast; ring
  have hT2 : (0 : ℝ) < 2 ^ j := by positivity
  have hηpos : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hreg := Hedge.regret_le_hoeffding hηpos (lst d) hb eτ
  have hlen : ((lst d).length : ℝ) ≤ 2 ^ j := by
    simp only [hlst, List.length_ofFn]
    exact_mod_cast hd
  have htuned := Hedge.hoeffdingBound_tuned hT2 hL0
  unfold Hedge.hoeffdingBound at htuned
  have hb1 : Real.log n / η ≤ L / η := div_le_div_of_nonneg_right hlogn hηpos.le
  have hb2 : η * (lst d).length / 8 ≤ η * 2 ^ j / 8 := by gcongr
  rw [hsum d hd, ← hexp]
  have e : √(2 ^ j * (V * (j + 1) * Real.log 2) / 2) = L / η + η * 2 ^ j / 8 := by
    rw [← htuned, hη, eta]
  rw [e]
  linarith

/-! ### The pathwise regret bound -/

-- The inputs of a sequence of `2^K` inputs, as a sequence indexed by `ℕ` (constant after the end).
private def ext {α : Type*} {K : ℕ} (x : Fin (2 ^ K) → α) (s : ℕ) : α :=
  x ⟨min s (2 ^ K - 1), by have := Nat.one_le_two_pow (n := K); omega⟩

private lemma ext_of_lt {α : Type*} {K : ℕ} (x : Fin (2 ^ K) → α) {s : ℕ} (hs : s < 2 ^ K) :
    ext x s = x ⟨s, hs⟩ := by
  unfold ext
  congr 2
  omega

-- The position of `(i, b)` in block `j`: `i` before the block, `2^j + i` inside it.
private def posN (j : ℕ) (q : Fin (2 ^ j) × Bool) : ℕ := q.1 + if q.2 then 2 ^ j else 0

private lemma posN_lt (j : ℕ) (q : Fin (2 ^ j) × Bool) : posN j q < 2 ^ (j + 1) := by
  unfold posN
  have := q.1.isLt
  rw [pow_succ]
  split_ifs <;> omega

-- `D_j(x)`: the largest number of inputs of block `j` on which two functions of `H` that agree
-- on the `2^j` inputs before the block disagree.
private noncomputable def blockDis (H : Set (X → Bool)) {K : ℕ} (j : ℕ) (x : Fin (2 ^ K) → X) :
    ℕ :=
  ((posTraces H fun q => ext x (posN j q)) ×ˢ (posTraces H fun q => ext x (posN j q))).sup
    fun pr => dval pr.1 pr.2

-- `∑_{t < n} f t` split into the first round and the blocks.
private lemma sum_range_blocks (f : ℕ → ℝ) {n K : ℕ} (hn : n ≤ 2 ^ K) :
    ∑ t ∈ range n, f t = ∑ t ∈ range (min 1 n), f t +
      ∑ j ∈ range K, ∑ t ∈ Ico (min (2 ^ j) n) (min (2 ^ (j + 1)) n), f t := by
  have htel : ∀ K', ∑ j ∈ range K', ∑ t ∈ Ico (min (2 ^ j) n) (min (2 ^ (j + 1)) n), f t =
      ∑ t ∈ Ico (min 1 n) (min (2 ^ K') n), f t := by
    intro K'
    induction K' with
    | zero => simp
    | succ K' ih =>
      rw [sum_range_succ, ih, sum_Ico_consecutive]
      · have : 1 ≤ 2 ^ K' := Nat.one_le_two_pow
        omega
      · have : 2 ^ K' ≤ 2 ^ (K' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  rw [htel, min_eq_right hn, sum_range_add_sum_Ico _ (min_le_right _ _)]

-- The pathwise bound: for every function `h` of `H`, the loss of the learner over the first `n`
-- rounds is at most the number of mistakes of `h` plus `R(x)`.
private lemma path_bound {H : Set (X → Bool)} (hfin : HasFiniteVCDim H) {V : ℕ}
    (hV : vcDim H ≤ V) (hV1 : 1 ≤ V) {K : ℕ} (x : Fin (2 ^ K) → X) (y : Fin (2 ^ K) → Bool)
    {h : X → Bool} (hh : h ∈ H) {n : ℕ} (hn : n ≤ 2 ^ K) :
    ∑ t ∈ range n, |pred H V (ext x) (ext y) t (ext x t) - (ext y t).toNat| ≤
      ∑ t ∈ range n, (if h (ext x t) = ext y t then 0 else 1 : ℝ) + (1 + ∑ j ∈ range K,
        (√(2 ^ j * (V * (j + 1) * Real.log 2) / 2) + (blockDis H j x : ℝ))) := by
  set loss : ℕ → ℝ := fun t => |pred H V (ext x) (ext y) t (ext x t) - (ext y t).toNat|
    with hloss
  set mist : ℕ → ℝ := fun t => if h (ext x t) = ext y t then 0 else 1 with hmist
  have hmist0 : ∀ t, 0 ≤ mist t := fun t => by simp only [hmist]; split_ifs <;> norm_num
  have hloss1 : ∀ t, loss t ≤ 1 := fun t => by
    have h1 := pred_mem H V (ext x) (ext y) t (ext x t)
    have h2 := toNat_mem (ext y t)
    simp only [hloss]
    rw [abs_le]
    constructor <;> linarith
  rw [sum_range_blocks loss hn, sum_range_blocks mist hn]
  -- the first round
  have hfirst : ∑ t ∈ range (min 1 n), loss t ≤ ∑ t ∈ range (min 1 n), mist t + 1 := by
    have h1 : ∑ t ∈ range (min 1 n), loss t ≤ (range (min 1 n)).card :=
      (sum_le_sum fun t _ => hloss1 t).trans (by simp)
    have h2 : ((range (min 1 n)).card : ℝ) ≤ 1 := by
      rw [card_range]
      exact_mod_cast min_le_left _ _
    have h3 := sum_nonneg fun t (_ : t ∈ range (min 1 n)) => hmist0 t
    linarith
  -- each block
  have hblock : ∀ j ∈ range K, ∑ t ∈ Ico (min (2 ^ j) n) (min (2 ^ (j + 1)) n), loss t ≤
      ∑ t ∈ Ico (min (2 ^ j) n) (min (2 ^ (j + 1)) n), mist t +
        (√(2 ^ j * (V * (j + 1) * Real.log 2) / 2) + (blockDis H j x : ℝ)) := by
    intro j hj
    have hjK : j < K := mem_range.1 hj
    have h2j : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hjK
    have hc0 : 0 ≤ √(2 ^ j * (V * (j + 1) * Real.log 2) / 2) := Real.sqrt_nonneg _
    have hD0 : (0 : ℝ) ≤ blockDis H j x := Nat.cast_nonneg _
    rcases le_or_gt n (2 ^ j) with hnj | hnj
    · have e1 : min (2 ^ j) n = n := min_eq_right hnj
      have e2 : min (2 ^ (j + 1)) n = n :=
        min_eq_right (hnj.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [e1, e2, Ico_self, sum_empty, sum_empty]
      linarith
    set d := min (2 ^ (j + 1)) n - 2 ^ j with hd
    have hdj : d ≤ 2 ^ j := by
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega
    have e1 : min (2 ^ j) n = 2 ^ j := min_eq_left hnj.le
    rw [e1, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, ← hd]
    -- the expert of the trace of `h`
    set past : Fin (2 ^ j) → X := fun i => ext x i with hpast
    have hτ : (fun i : Fin (2 ^ j) => h (ext x i)) ∈ posTraces H past :=
      mem_posTraces.2 ⟨h, hh, fun i => rfl⟩
    have hreg := block_regret_le hfin hV hV1 (ext x) (ext y) j d hdj hτ
    set g := rep H past fun i : Fin (2 ^ j) => h (ext x i) with hg
    obtain ⟨hgH, hgpast⟩ := rep_spec hτ
    -- the mistakes of `g` are those of `h` plus the disagreements
    have hpt : ∀ s, |((g (ext x (2 ^ j + s))).toNat : ℝ) - (ext y (2 ^ j + s)).toNat| ≤
        mist (2 ^ j + s) + (if g (ext x (2 ^ j + s)) = h (ext x (2 ^ j + s)) then 0 else 1) := by
      intro s
      simp only [hmist]
      cases g (ext x (2 ^ j + s)) <;> cases h (ext x (2 ^ j + s)) <;>
        cases ext y (2 ^ j + s) <;> norm_num
    have hdis : ∑ s ∈ range d, (if g (ext x (2 ^ j + s)) = h (ext x (2 ^ j + s)) then 0 else 1 :
        ℝ) ≤ blockDis H j x := by
      have hsub : ∑ s ∈ range d, (if g (ext x (2 ^ j + s)) = h (ext x (2 ^ j + s)) then 0 else 1 :
          ℝ) ≤ ∑ s ∈ range (2 ^ j),
            (if g (ext x (2 ^ j + s)) = h (ext x (2 ^ j + s)) then 0 else 1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hdj)
          fun s _ _ => by split_ifs <;> norm_num
      refine hsub.trans ?_
      rw [← Fin.sum_univ_eq_sum_range (fun s =>
        (if g (ext x (2 ^ j + s)) = h (ext x (2 ^ j + s)) then 0 else 1 : ℝ))]
      have hmemg : (fun q => g (ext x (posN j q))) ∈ posTraces H fun q => ext x (posN j q) :=
        mem_posTraces.2 ⟨g, hgH, fun q => rfl⟩
      have hmemh : (fun q => h (ext x (posN j q))) ∈ posTraces H fun q => ext x (posN j q) :=
        mem_posTraces.2 ⟨h, hh, fun q => rfl⟩
      have hle : dval (fun q => g (ext x (posN j q))) (fun q => h (ext x (posN j q))) ≤
          blockDis H j x := by
        unfold blockDis
        exact Finset.le_sup (f := fun pr : (Fin (2 ^ j) × Bool → Bool) ×
          (Fin (2 ^ j) × Bool → Bool) => dval pr.1 pr.2)
          (b := ((fun q => g (ext x (posN j q))), (fun q => h (ext x (posN j q)))))
          (mem_product.2 ⟨hmemg, hmemh⟩)
      have hdv : dval (fun q => g (ext x (posN j q))) (fun q => h (ext x (posN j q))) =
          (univ.filter fun i : Fin (2 ^ j) =>
            g (ext x (2 ^ j + i)) ≠ h (ext x (2 ^ j + i))).card := by
        unfold dval
        rw [ite_eq_left (fun i => by simpa [posN] using hgpast i)]
        congr 1
        ext i
        simp [posN, add_comm]
      rw [hdv] at hle
      calc ∑ i : Fin (2 ^ j), (if g (ext x (2 ^ j + i)) = h (ext x (2 ^ j + i)) then 0 else 1 : ℝ)
          = ((univ.filter fun i : Fin (2 ^ j) =>
              g (ext x (2 ^ j + i)) ≠ h (ext x (2 ^ j + i))).card : ℝ) := by
            rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
            refine sum_congr rfl fun i _ => ?_
            split_ifs <;> simp_all
        _ ≤ blockDis H j x := by exact_mod_cast hle
    have hsum := sum_le_sum fun s (_ : s ∈ range d) => hpt s
    rw [sum_add_distrib] at hsum
    linarith
  have hb := sum_le_sum hblock
  rw [sum_add_distrib] at hb
  linarith

/-! ### The protocol -/

private lemma take_getD_fst {K : ℕ} (x : Fin (2 ^ K) → X) (y : Fin (2 ^ K) → Bool) {n : ℕ}
    (hn : n ≤ 2 ^ K) {t s : ℕ} (hst : s < t) (htn : t ≤ n) (z : X) :
    (((List.ofFn fun i : Fin n => (x (Fin.castLE hn i), y (Fin.castLE hn i))).take t)[s]?.map
      Prod.fst).getD z = ext x s := by
  rw [List.getElem?_take, ite_eq_left hst, List.getElem?_ofFn, dite_eq_left (by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [ext_of_lt x (by omega)]
  rfl

private lemma take_getD_snd {K : ℕ} (x : Fin (2 ^ K) → X) (y : Fin (2 ^ K) → Bool) {n : ℕ}
    (hn : n ≤ 2 ^ K) {t s : ℕ} (hst : s < t) (htn : t ≤ n) :
    (((List.ofFn fun i : Fin n => (x (Fin.castLE hn i), y (Fin.castLE hn i))).take t)[s]?.map
      Prod.snd).getD false = ext y s := by
  rw [List.getElem?_take, ite_eq_left hst, List.getElem?_ofFn, dite_eq_left (by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [ext_of_lt y (by omega)]
  rfl

private lemma expectedMistakes_learner {H : Set (X → Bool)} {V K : ℕ} (x : Fin (2 ^ K) → X)
    (y : Fin (2 ^ K) → Bool) {n : ℕ} (hn : n ≤ 2 ^ K) :
    expectedMistakes (learner H V)
        (List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t))) =
      ∑ t ∈ range n, |pred H V (ext x) (ext y) t (ext x t) - (ext y t).toNat| := by
  set S := List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t)) with hS
  have hlen : S.length = n := List.length_ofFn
  unfold expectedMistakes
  rw [Fintype.sum_equiv (finCongr hlen) _
    (fun t : Fin n => |pred H V (ext x) (ext y) t (ext x t) - (ext y t).toNat|),
    Fin.sum_univ_eq_sum_range (fun t => |pred H V (ext x) (ext y) t (ext x t) - (ext y t).toNat|)]
  intro t
  have ht : (t : ℕ) < n := by rw [← hlen]; exact t.isLt
  have hSt : S[(t : ℕ)] = (x ⟨t, by omega⟩, y ⟨t, by omega⟩) := by
    simp only [hS, List.getElem_ofFn]
    rfl
  simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin]
  rw [hSt]
  simp only [learner]
  have hlt : (S.take t).length = t := by rw [List.length_take]; omega
  rw [hlt, ← ext_of_lt x (by omega), ← ext_of_lt y (by omega)]
  congr 2
  exact pred_congr H V (fun s hs => take_getD_fst x y hn hs ht.le _)
    (fun s hs => take_getD_snd x y hn hs ht.le) _

private lemma mistakes_ofFn {K : ℕ} (x : Fin (2 ^ K) → X)
    (y : Fin (2 ^ K) → Bool) {n : ℕ} (hn : n ≤ 2 ^ K) (h : X → Bool) :
    (mistakes (fun _ => h)
        (List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t))) : ℝ) =
      ∑ t ∈ range n, (if h (ext x t) = ext y t then 0 else 1 : ℝ) := by
  set S := List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t)) with hS
  have hlen : S.length = n := List.length_ofFn
  unfold mistakes
  push_cast
  rw [Fintype.sum_equiv (finCongr hlen) _
    (fun t : Fin n => (if h (ext x t) = ext y t then 0 else 1 : ℝ)),
    Fin.sum_univ_eq_sum_range (fun t => (if h (ext x t) = ext y t then 0 else 1 : ℝ))]
  intro t
  have ht : (t : ℕ) < n := by rw [← hlen]; exact t.isLt
  have hSt : S[(t : ℕ)] = (x ⟨t, by omega⟩, y ⟨t, by omega⟩) := by
    simp only [hS, List.getElem_ofFn]
    rfl
  simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin]
  simp only [hSt, ext_of_lt x (show (t : ℕ) < 2 ^ K by omega),
    ext_of_lt y (show (t : ℕ) < 2 ^ K by omega)]

/-! ### The double sample -/

-- The exchange of the positions `i` and `2^j + i` for `i ∈ S`, on `ℕ`.
private def swN (j : ℕ) (S : Finset (Fin (2 ^ j))) (r : ℕ) : ℕ :=
  if r < 2 ^ (j + 1) then
    posN j (swapQ S (⟨r % 2 ^ j, Nat.mod_lt _ (by positivity)⟩, decide (2 ^ j ≤ r)))
  else r

private lemma posN_inv (j : ℕ) {r : ℕ} (hr : r < 2 ^ (j + 1)) :
    posN j (⟨r % 2 ^ j, Nat.mod_lt _ (by positivity)⟩, decide (2 ^ j ≤ r)) = r := by
  unfold posN
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  by_cases h : 2 ^ j ≤ r
  · have hm : r % 2 ^ j = r - 2 ^ j := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_true, ite_true, hm]
    omega
  · have hm : r % 2 ^ j = r := Nat.mod_eq_of_lt (by omega)
    simp [h, hm]

private lemma inv_posN (j : ℕ) (q : Fin (2 ^ j) × Bool) :
    ((⟨posN j q % 2 ^ j, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ j)),
      decide (2 ^ j ≤ posN j q)) = q := by
  obtain ⟨i, b⟩ := q
  have hi := i.isLt
  cases b
  · simp only [posN, Bool.false_eq_true, ite_false, add_zero, Prod.mk.injEq]
    refine ⟨Fin.ext (Nat.mod_eq_of_lt hi), ?_⟩
    simp only [decide_eq_false_iff_not, not_le]
    exact hi
  · simp only [posN, ite_true, Prod.mk.injEq]
    refine ⟨Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt hi]), ?_⟩
    simp

private lemma swN_posN (j : ℕ) (S : Finset (Fin (2 ^ j))) (q : Fin (2 ^ j) × Bool) :
    swN j S (posN j q) = posN j (swapQ S q) := by
  unfold swN
  rw [ite_eq_left (posN_lt j q), inv_posN]

private lemma swN_swN (j : ℕ) (S : Finset (Fin (2 ^ j))) (r : ℕ) :
    swN j S (swN j S r) = r := by
  by_cases hr : r < 2 ^ (j + 1)
  · have e : swN j S r =
        posN j (swapQ S (⟨r % 2 ^ j, Nat.mod_lt _ (by positivity)⟩, decide (2 ^ j ≤ r))) := by
      unfold swN
      rw [ite_eq_left hr]
    rw [e, swN_posN, swapQ_swapQ, posN_inv j hr]
  · have e : swN j S r = r := by
      unfold swN
      rw [ite_eq_right hr]
    rw [e, e]

private lemma swN_lt {K j : ℕ} (hj : j < K) (S : Finset (Fin (2 ^ j))) {r : ℕ}
    (hr : r < 2 ^ K) : swN j S r < 2 ^ K := by
  have h2 : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hj
  by_cases hr' : r < 2 ^ (j + 1)
  · unfold swN
    rw [ite_eq_left hr']
    exact (posN_lt j _).trans_le h2
  · unfold swN
    rw [ite_eq_right hr']
    exact hr

-- The exchange, as an involutive permutation of the `2^K` coordinates.
private def perm {K j : ℕ} (hj : j < K) (S : Finset (Fin (2 ^ j))) : Equiv.Perm (Fin (2 ^ K)) :=
  Function.Involutive.toPerm (fun r => ⟨swN j S r, swN_lt hj S r.isLt⟩)
    fun r => Fin.ext (swN_swN j S r)

private lemma perm_symm_apply {K j : ℕ} (hj : j < K) (S : Finset (Fin (2 ^ j)))
    (b : Fin (2 ^ K)) : (perm hj S).symm b = perm hj S b :=
  (Equiv.symm_apply_eq _).2 (Fin.ext (swN_swN j S b).symm)

private lemma ext_comp_perm {K j : ℕ} (hj : j < K) (S : Finset (Fin (2 ^ j)))
    (x : Fin (2 ^ K) → X) (q : Fin (2 ^ j) × Bool) :
    ext (x ∘ perm hj S) (posN j q) = ext x (posN j (swapQ S q)) := by
  have h2 : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hj
  have h1 := posN_lt j q
  have h3 := posN_lt j (swapQ S q)
  rw [ext_of_lt _ (by omega), ext_of_lt _ (by omega), Function.comp_apply]
  congr 1
  exact Fin.ext (swN_posN j S q)

-- After an exchange, the traces are those of `x`, exchanged.
private lemma blockDis_perm_le {H : Set (X → Bool)} {K j : ℕ} (hj : j < K)
    (S : Finset (Fin (2 ^ j))) (x : Fin (2 ^ K) → X) :
    blockDis H j (x ∘ perm hj S) ≤
      ((posTraces H fun q => ext x (posN j q)) ×ˢ (posTraces H fun q => ext x (posN j q))).sup
        fun pr => dval (pr.1 ∘ swapQ S) (pr.2 ∘ swapQ S) := by
  have hT : ∀ τ ∈ posTraces H (fun q => ext (x ∘ perm hj S) (posN j q)),
      ∃ τ₀ ∈ posTraces H (fun q => ext x (posN j q)), τ = τ₀ ∘ swapQ S := by
    intro τ hτ
    obtain ⟨h, hh, hτ⟩ := mem_posTraces.1 hτ
    refine ⟨fun q => h (ext x (posN j q)), mem_posTraces.2 ⟨h, hh, fun q => rfl⟩, ?_⟩
    funext q
    rw [← hτ q, ext_comp_perm hj S x q]
    rfl
  unfold blockDis
  refine Finset.sup_le fun pr hpr => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hpr
  obtain ⟨τ₁, hτ₁, e1⟩ := hT _ h1
  obtain ⟨τ₂, hτ₂, e2⟩ := hT _ h2
  rw [e1, e2]
  exact Finset.le_sup (f := fun pr : (Fin (2 ^ j) × Bool → Bool) ×
    (Fin (2 ^ j) × Bool → Bool) => dval (pr.1 ∘ swapQ S) (pr.2 ∘ swapQ S))
    (b := (τ₁, τ₂)) (mem_product.2 ⟨hτ₁, hτ₂⟩)

private lemma blockDis_le {H : Set (X → Bool)} {K : ℕ} (j : ℕ) (x : Fin (2 ^ K) → X) :
    blockDis H j x ≤ 2 ^ j := by
  unfold blockDis
  exact Finset.sup_le fun pr _ => dval_le _ _

variable [MeasurableSpace X]

private lemma measurableSet_mem_posTraces {H : Set (X → Bool)} (hH : H.Countable)
    (hmeas : ∀ h ∈ H, Measurable h) {K : ℕ} {ι : Type*} [Fintype ι] (c : ι → Fin (2 ^ K))
    (τ : ι → Bool) :
    MeasurableSet {x : Fin (2 ^ K) → X | τ ∈ posTraces H fun i => x (c i)} := by
  have e : {x : Fin (2 ^ K) → X | τ ∈ posTraces H fun i => x (c i)} =
      ⋃ h ∈ H, ⋂ i, (fun x : Fin (2 ^ K) → X => h (x (c i))) ⁻¹' {τ i} := by
    ext x
    simp [mem_posTraces]
  rw [e]
  exact MeasurableSet.biUnion hH fun h hh => MeasurableSet.iInter fun i =>
    ((hmeas h hh).comp (measurable_pi_apply (c i))) (measurableSet_singleton _)

private lemma measurable_blockDis {H : Set (X → Bool)} (hH : H.Countable)
    (hmeas : ∀ h ∈ H, Measurable h) {K : ℕ} (j : ℕ) :
    Measurable fun x : Fin (2 ^ K) → X => (blockDis H j x : ℝ) := by
  classical
  set c : Fin (2 ^ j) × Bool → Fin (2 ^ K) := fun q =>
    ⟨min (posN j q) (2 ^ K - 1), by have := Nat.one_le_two_pow (n := K); omega⟩ with hc
  set Z : (Fin (2 ^ K) → X) → (Fin (2 ^ j) × Bool → Bool) → Bool :=
    fun x τ => decide (τ ∈ posTraces H fun q => x (c q)) with hZ
  set G : ((Fin (2 ^ j) × Bool → Bool) → Bool) → ℕ := fun z =>
    ((univ.filter fun τ => z τ = true) ×ˢ (univ.filter fun τ => z τ = true)).sup
      fun pr => dval pr.1 pr.2 with hG
  have e : (fun x : Fin (2 ^ K) → X => blockDis H j x) = G ∘ Z := by
    funext x
    have hf : (univ.filter fun τ => Z x τ = true) = posTraces H fun q => x (c q) := by
      ext τ
      simp [hZ]
    simp only [Function.comp_apply, hG, hf]
    rfl
  have hZm : Measurable Z := Measurable.of_eval fun τ => measurable_to_bool (by
    have : (fun x => Z x τ) ⁻¹' {true} = {x | τ ∈ posTraces H fun q => x (c q)} := by
      ext x
      simp [hZ]
    rw [this]
    exact measurableSet_mem_posTraces hH hmeas c τ)
  have hGm : Measurable G := measurable_of_finite G
  have hm : Measurable fun x : Fin (2 ^ K) → X => blockDis H j x := by
    rw [e]
    exact hGm.comp hZm
  exact measurable_from_nat.comp hm

-- The double-sample bound: `E D_j ≤ 2 (j + 2) V + 1`.
private lemma integral_blockDis_le {H : Set (X → Bool)} (hH : H.Countable)
    (hmeas : ∀ h ∈ H, Measurable h) (hfin : HasFiniteVCDim H) {V : ℕ} (hV : vcDim H ≤ V)
    (D : Measure X) [IsProbabilityMeasure D] {K j : ℕ} (hj : j < K) :
    ∫ x, (blockDis H j x : ℝ) ∂(Measure.pi fun _ : Fin (2 ^ K) => D) ≤
      2 * (j + 2) * V + 1 := by
  set P := Measure.pi fun _ : Fin (2 ^ K) => D with hP
  set f : (Fin (2 ^ K) → X) → ℝ := fun x => (blockDis H j x : ℝ) with hf
  have hfm : Measurable f := measurable_blockDis hH hmeas j
  have hbound : ∀ x, ‖f x‖ ≤ 2 ^ j := fun x => by
    simp only [hf, Real.norm_natCast]
    exact_mod_cast blockDis_le j x
  have hσm : ∀ S : Finset (Fin (2 ^ j)),
      Measurable fun x : Fin (2 ^ K) → X => x ∘ perm hj S :=
    fun S => Measurable.of_eval fun b => measurable_pi_apply _
  have hint : ∀ S : Finset (Fin (2 ^ j)), Integrable (fun x => f (x ∘ perm hj S)) P :=
    fun S => Integrable.of_bound (hfm.comp (hσm S)).aestronglyMeasurable (2 ^ j)
      (Filter.Eventually.of_forall fun x => hbound _)
  -- the exchanges preserve the law of the inputs
  have hinv : ∀ S : Finset (Fin (2 ^ j)), ∫ x, f (x ∘ perm hj S) ∂P = ∫ x, f x ∂P := by
    intro S
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (2 ^ K) => D) (perm hj S)
    have hcoe : ∀ x : Fin (2 ^ K) → X,
        MeasurableEquiv.piCongrLeft (fun _ : Fin (2 ^ K) => X) (perm hj S) x = x ∘ perm hj S := by
      intro x
      funext b
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
        perm_symm_apply]
      rfl
    have := hmp.integral_comp' f
    simp only [hcoe] at this
    exact this
  -- the average over the exchanges
  set L := 2 * (j + 2) * V with hL
  have hpt : ∀ x, ∑ S : Finset (Fin (2 ^ j)), f (x ∘ perm hj S) ≤ (L + 1) * 2 ^ 2 ^ j := by
    intro x
    have hcard : (posTraces H fun q => ext x (posN j q)).card ^ 2 ≤ 2 ^ L := by
      have hc := card_posTraces_le hfin hV fun q => ext x (posN j q)
      have hc' : (posTraces H fun q => ext x (posN j q)).card ≤ 2 ^ ((j + 2) * V) := by
        refine hc.trans ?_
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_mul]
        refine Nat.pow_le_pow_left ?_ V
        have : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        omega
      calc _ ≤ (2 ^ ((j + 2) * V)) ^ 2 := Nat.pow_le_pow_left hc' 2
        _ = 2 ^ L := by rw [← pow_mul, hL]; ring_nf
    have h := sum_sup_dval_le _ hcard
    refine (sum_le_sum fun S _ => ?_).trans (h.trans_eq (by ring))
    simp only [hf]
    exact_mod_cast blockDis_perm_le hj S x
  have hsum : (2 : ℝ) ^ 2 ^ j * ∫ x, f x ∂P =
      ∫ x, ∑ S : Finset (Fin (2 ^ j)), f (x ∘ perm hj S) ∂P := by
    rw [integral_finsetSum _ fun S _ => hint S]
    simp only [hinv, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hle : ∫ x, ∑ S : Finset (Fin (2 ^ j)), f (x ∘ perm hj S) ∂P ≤
      ∫ _x, ((L : ℝ) + 1) * 2 ^ 2 ^ j ∂P :=
    integral_mono (integrable_finsetSum _ fun S _ => hint S) (integrable_const _)
      fun x => by exact_mod_cast hpt x
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
  have h2 : (0 : ℝ) < 2 ^ 2 ^ j := by positivity
  have : ∫ x, f x ∂P ≤ L + 1 := by
    rw [← mul_le_mul_iff_of_pos_left h2]
    nlinarith
  simpa [hL] using this

/-! ### The constants -/

private lemma sum_sqrt_two_pow_le (K : ℕ) :
    ∑ j ∈ range K, √2 ^ j ≤ (1 + √2) * √2 ^ K := by
  induction K with
  | zero => simp only [range_zero, sum_empty, pow_zero, mul_one]; positivity
  | succ K ih =>
    rw [sum_range_succ, pow_succ]
    have h2 : √2 * √2 * √2 ^ K = 2 * √2 ^ K := by rw [Real.mul_self_sqrt (by norm_num)]
    nlinarith [h2]

private lemma sqrt_two_pow (j : ℕ) : √(2 ^ j : ℝ) = √2 ^ j :=
  (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    (by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)])

-- The regret constants of the blocks add up to at most `(1 + √2) √(2^K V K log 2 / 2)`.
private lemma sum_block_const_le (V K : ℕ) :
    ∑ j ∈ range K, √(2 ^ j * (V * (j + 1) * Real.log 2) / 2) ≤
      (1 + √2) * √(2 ^ K * V * K * Real.log 2 / 2) := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set a := √(V * K * Real.log 2 / 2) with ha
  have hterm : ∀ j ∈ range K, √(2 ^ j * (V * (j + 1) * Real.log 2) / 2) ≤ √2 ^ j * a := by
    intro j hj
    have hjK : (j : ℝ) + 1 ≤ K := by exact_mod_cast mem_range.1 hj
    calc √(2 ^ j * (V * (j + 1) * Real.log 2) / 2) ≤ √(2 ^ j * (V * K * Real.log 2 / 2)) := by
          apply Real.sqrt_le_sqrt
          rw [mul_div_assoc]
          gcongr
      _ = √2 ^ j * a := by rw [Real.sqrt_mul (by positivity), sqrt_two_pow]
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  calc ∑ j ∈ range K, √(2 ^ j * (V * (j + 1) * Real.log 2) / 2) ≤ ∑ j ∈ range K, √2 ^ j * a :=
        sum_le_sum hterm
    _ = (∑ j ∈ range K, √2 ^ j) * a := by rw [sum_mul]
    _ ≤ (1 + √2) * √2 ^ K * a := mul_le_mul_of_nonneg_right (sum_sqrt_two_pow_le K) ha0
    _ = (1 + √2) * √(2 ^ K * V * K * Real.log 2 / 2) := by
        rw [mul_assoc, ← sqrt_two_pow, ha, ← Real.sqrt_mul (by positivity)]
        ring_nf

private lemma sum_dis_const (V K : ℕ) :
    ∑ j ∈ range K, (2 * ((j : ℝ) + 2) * V + 1) = V * K * (K + 3) + K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-! ### The theorem -/

omit [MeasurableSpace X] in
-- A class of VC dimension `0` has at most one function.
private lemma eq_of_vcDim_eq_zero {H : Set (X → Bool)} (hfin : HasFiniteVCDim H)
    (h0 : vcDim H = 0) {h h' : X → Bool} (hh : h ∈ H) (hh' : h' ∈ H) : h = h' := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  -- `h` and `h'` take both values at `x`, so `{x}` is shattered
  have hval : ∀ b : Bool, ∃ c ∈ H, c x = b := by
    intro b
    by_cases hb : h x = b
    · exact ⟨h, hh, hb⟩
    · refine ⟨h', hh', ?_⟩
      cases b <;> cases h1 : h x <;> cases h2 : h' x <;> simp_all
  have hs : PACLearning.SetShatters H (({x} : Finset X) : Set X) := by
    intro W hW
    obtain ⟨c, hc, hcx⟩ := hval (decide (x ∈ W))
    refine ⟨c, hc, ?_⟩
    ext z
    simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl⟩
      rw [hcx] at hz
      simpa using hz
    · intro hz
      obtain rfl : z = x := by simpa using hW hz
      exact ⟨by rw [hcx]; simpa using hz, rfl⟩
  have h1 : 1 ≤ vcDim H := le_csSup hfin ⟨{x}, Finset.card_singleton x, hs⟩
  omega

/-- **With independent inputs, a class of finite VC dimension can be learned online against any
labels.** Let $X$ be a measurable space and $H$ a nonempty countable set of measurable functions
$h : X \to \{0, 1\}$ whose VC dimension is at most $V$. In online binary classification, at each
time $t = 1, 2, \dots$ the learner sees an input $x_t \in X$, outputs a number $p_t \in [0, 1]$
computed from the earlier inputs and labels and from $x_t$, predicts $1$ with probability $p_t$, and
then sees the label $y_t \in \{0, 1\}$. Its expected number of mistakes over the first $n$ times is
$\sum_{t \le n} |p_t - y_t|$, and its regret is this number minus the smallest number of mistakes
$\sum_{t \le n} \mathbf{1}[h(x_t) \ne y_t]$ of a function $h \in H$. Then there is a learner, which
knows $H$ and $V$ but neither the law of the inputs nor the horizon, such that for every integer
$K \ge 0$ there is a measurable function $R \ge 0$ on $X^{2^K}$ with:

1. for all inputs $x \in X^{2^K}$, all labels $y \in \{0, 1\}^{2^K}$ and every $n \le 2^K$, the
   regret over the first $n$ times on the examples $(x_t, y_t)$ is at most $R(x)$;
2. for every probability law $D$ on $X$, if $x_1, \dots, x_{2^K}$ are independent with law $D$,
   then $R(x)$ is integrable and its mean is at most
   $1 + (1 + \sqrt 2) \sqrt{2^K V K \log 2 / 2} + V K (K + 3) + K$.

Since $R$ depends neither on the labels nor on the law, the labels may depend on all the inputs,
future ones included, and on the law. For $n = 2^K$ the mean bound reads
$1 + 1.71 \sqrt{n V \log n} + O(V \log^2 n)$.

Source: derived here. Background: A. Lazaric and R. Munos, *Learning with stochastic inputs and
adversarial outputs*, Journal of Computer and System Sciences 78 (2012) (not read; unverified). -/
theorem exists_learner_regret_le {H : Set (X → Bool)} (hH : H.Countable) (hne : H.Nonempty)
    (hmeas : ∀ h ∈ H, Measurable h) (hfin : HasFiniteVCDim H) {V : ℕ} (hV : vcDim H ≤ V) :
    ∃ A : List (X × Bool) → X → unitInterval, ∀ K : ℕ, ∃ R : (Fin (2 ^ K) → X) → ℝ,
      Measurable R ∧ (∀ x, 0 ≤ R x) ∧
      (∀ (x : Fin (2 ^ K) → X) (y : Fin (2 ^ K) → Bool) (n : ℕ) (hn : n ≤ 2 ^ K),
        regret A H (List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t))) ≤
          R x) ∧
      ∀ (D : Measure X) [IsProbabilityMeasure D],
        Integrable R (Measure.pi fun _ : Fin (2 ^ K) => D) ∧
        ∫ x, R x ∂(Measure.pi fun _ : Fin (2 ^ K) => D) ≤
          1 + (1 + √2) * √(2 ^ K * V * K * Real.log 2 / 2) + V * K * (K + 3) + K := by
  rcases Nat.eq_zero_or_pos V with rfl | hV1
  · -- a class of VC dimension `0` has one function, and predicting it gives regret `0`
    obtain ⟨h₀, hh₀⟩ := hne
    refine ⟨fun _ x => if h₀ x then 1 else 0, fun K => ⟨fun _ => 0, measurable_const,
      fun _ => le_rfl, fun x y n hn => ?_, fun D _ => ⟨integrable_const _, ?_⟩⟩⟩
    · obtain ⟨h, hh, he⟩ := exists_regret_eq (fun _ x => if h₀ x then 1 else 0)
        (List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t))) ⟨h₀, hh₀⟩
      rw [he, eq_of_vcDim_eq_zero hfin (Nat.le_zero.1 hV) hh hh₀,
        expectedMistakes_ofBool (fun _ => h₀), sub_self]
    · rw [integral_zero]
      positivity
  refine ⟨learner H V, fun K => ?_⟩
  set c : ℕ → ℝ := fun j => √(2 ^ j * (V * (j + 1) * Real.log 2) / 2) with hc
  have hDm : ∀ j, Measurable fun x : Fin (2 ^ K) → X => (blockDis H j x : ℝ) :=
    fun j => measurable_blockDis hH hmeas j
  refine ⟨fun x => 1 + ∑ j ∈ range K, (c j + (blockDis H j x : ℝ)), ?_,
    fun x => by positivity, fun x y n hn => ?_, fun D _ => ?_⟩
  · exact measurable_const.add (Finset.measurable_sum _ fun j _ =>
      measurable_const.add (hDm j))
  · obtain ⟨h, hh, he⟩ := exists_regret_eq (learner H V)
      (List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t))) hne
    rw [he, expectedMistakes_learner x y hn, mistakes_ofFn x y hn h]
    have := path_bound hfin hV hV1 x y hh hn
    linarith
  · have hDi : ∀ j, Integrable (fun x : Fin (2 ^ K) → X => (blockDis H j x : ℝ))
        (Measure.pi fun _ : Fin (2 ^ K) => D) := fun j =>
      Integrable.of_bound (hDm j).aestronglyMeasurable (2 ^ j)
        (Filter.Eventually.of_forall fun x => by
          simp only [Real.norm_natCast]
          exact_mod_cast blockDis_le j x)
    refine ⟨(integrable_const _).add (integrable_finsetSum _ fun j _ =>
      (integrable_const _).add (hDi j)), ?_⟩
    have hDi' : ∀ j, Integrable (fun x : Fin (2 ^ K) → X => c j + (blockDis H j x : ℝ))
        (Measure.pi fun _ : Fin (2 ^ K) => D) := fun j => (integrable_const _).add (hDi j)
    beta_reduce
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hDi' j),
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_finsetSum _ fun j _ => hDi' j]
    have hj : ∀ j ∈ range K, ∫ x : Fin (2 ^ K) → X, (c j + (blockDis H j x : ℝ))
        ∂(Measure.pi fun _ : Fin (2 ^ K) => D) ≤
        c j + (2 * ((j : ℝ) + 2) * V + 1) := by
      intro j hj
      rw [integral_add (integrable_const _) (hDi j), integral_const, smul_eq_mul, probReal_univ,
        one_mul]
      have := integral_blockDis_le hH hmeas hfin hV D (mem_range.1 hj)
      linarith
    have hsum := sum_le_sum hj
    rw [sum_add_distrib, sum_dis_const] at hsum
    have hcs := sum_block_const_le V K
    linarith

/-! ### Thresholds -/

-- The thresholds `x ↦ 1[c ≤ x]` on `ℝ`, with rational `c`.
@[nolint docBlame]
noncomputable def thresholds : Set (ℝ → Bool) :=
  Set.range fun c : ℚ => fun x : ℝ => decide ((c : ℝ) ≤ x)

-- No two points are shattered by the thresholds.
private lemma card_le_one_of_shatters {W : Finset ℝ}
    (hW : PACLearning.SetShatters thresholds (W : Set ℝ)) : W.card ≤ 1 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (lt_of_not_ge hc)
  have key : ∀ a b, a ∈ W → b ∈ W → a < b → False := by
    intro a b ha hb hlt
    obtain ⟨f, ⟨q, rfl⟩, hf⟩ := hW {a} (by simpa using ha)
    have hfa : decide ((q : ℝ) ≤ a) = true := by
      have : a ∈ (fun x : ℝ => decide ((q : ℝ) ≤ x)) ⁻¹' {true} ∩ ↑W := by
        rw [hf]
        rfl
      exact this.1
    have hfb : b ∈ (fun x : ℝ => decide ((q : ℝ) ≤ x)) ⁻¹' {true} ∩ ↑W := by
      refine ⟨?_, hb⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hfa ⊢
      linarith
    rw [hf] at hfb
    exact hlt.ne (Set.mem_singleton_iff.1 hfb).symm
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b ha hb h
  · exact key b a hb ha h

private lemma thresholds_vc : HasFiniteVCDim thresholds ∧ vcDim thresholds ≤ 1 := by
  refine ⟨PACLearning.hasFiniteVCDim_iff.2 ⟨1, fun W hW => card_le_one_of_shatters hW⟩, ?_⟩
  unfold PACLearning.vcDim
  refine csSup_le ⟨0, ∅, Finset.card_empty, fun W' hW' => ?_⟩ ?_
  · refine ⟨fun x : ℝ => decide (((0 : ℚ) : ℝ) ≤ x), ⟨0, rfl⟩, ?_⟩
    have : W' = ∅ := Set.subset_empty_iff.1 (by simpa using hW')
    simp [this]
  · rintro n ⟨W, rfl, hW⟩
    exact card_le_one_of_shatters hW

-- The expected number of mistakes, as a sum over `ℕ`.
private noncomputable def emTerm {Y : Type*} (A : List (Y × Bool) → Y → unitInterval)
    (S : List (Y × Bool)) (t : ℕ) : ℝ :=
  if h : t < S.length then |(A (S.take t) (S[t]'h).1 : ℝ) - (S[t]'h).2.toNat| else 0

private lemma expectedMistakes_eq_sum {Y : Type*} (A : List (Y × Bool) → Y → unitInterval)
    (S : List (Y × Bool)) : expectedMistakes A S = ∑ t ∈ range S.length, emTerm A S t := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold expectedMistakes
  refine sum_congr rfl fun t _ => ?_
  rw [emTerm, dite_eq_left t.isLt]
  rfl

private lemma expectedMistakes_append {Y : Type*} (A : List (Y × Bool) → Y → unitInterval)
    (S : List (Y × Bool)) (e : Y × Bool) :
    expectedMistakes A (S ++ [e]) = expectedMistakes A S + |(A S e.1 : ℝ) - e.2.toNat| := by
  rw [expectedMistakes_eq_sum, expectedMistakes_eq_sum, List.length_append,
    List.length_singleton, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ht' : t < S.length := mem_range.1 ht
    simp only [emTerm, List.length_append, List.length_singleton]
    rw [dite_eq_left (by omega), dite_eq_left ht', List.take_append_of_le_length ht'.le,
      List.getElem_append_left ht']
  · simp only [emTerm, List.length_append, List.length_singleton]
    rw [dite_eq_left (by omega)]
    simp

-- The bisection against a learner: after `k` rounds, the examples and an interval `(lo, hi]`
-- of thresholds that are consistent with them.
private noncomputable def bisect (A : List (ℝ × Bool) → ℝ → unitInterval) :
    ℕ → List (ℝ × Bool) × ℚ × ℚ
  | 0 => ([], 0, 1)
  | k + 1 =>
    let p := bisect A k
    let m : ℚ := (p.2.1 + p.2.2) / 2
    if (A p.1 (m : ℝ) : ℝ) ≤ 1 / 2 then (p.1 ++ [((m : ℝ), true)], p.2.1, m)
    else (p.1 ++ [((m : ℝ), false)], m, p.2.2)

private lemma bisect_spec (A : List (ℝ × Bool) → ℝ → unitInterval) (k : ℕ) :
    (bisect A k).1.length = k ∧ (bisect A k).2.1 < (bisect A k).2.2 ∧
      (∀ c : ℚ, (bisect A k).2.1 < c → c ≤ (bisect A k).2.2 →
        ∀ e ∈ (bisect A k).1, decide ((c : ℝ) ≤ e.1) = e.2) ∧
      (k : ℝ) / 2 ≤ expectedMistakes A (bisect A k).1 := by
  induction k with
  | zero => simp [bisect, expectedMistakes_nil]
  | succ k ih =>
    obtain ⟨hlen, hlt, hcons, hexp⟩ := ih
    set S := (bisect A k).1
    set lo := (bisect A k).2.1
    set hi := (bisect A k).2.2
    set m : ℚ := (lo + hi) / 2 with hm
    have hlom : lo < m := by rw [hm]; linarith
    have hmhi : m < hi := by rw [hm]; linarith
    have hA := (A S (m : ℝ)).2
    by_cases hp : (A S (m : ℝ) : ℝ) ≤ 1 / 2
    · have e : bisect A (k + 1) = (S ++ [((m : ℝ), true)], lo, m) := by
        simp only [bisect]
        rw [ite_eq_left (by exact_mod_cast hp)]
      rw [e]
      refine ⟨by simp [hlen], hlom, fun c hc1 hc2 e he => ?_, ?_⟩
      · rcases List.mem_append.1 he with he | he
        · exact hcons c hc1 (hc2.trans hmhi.le) e he
        · rw [List.mem_singleton.1 he]
          simp only [decide_eq_true_eq]
          exact_mod_cast hc2
      · rw [expectedMistakes_append]
        have : |(A S (m : ℝ) : ℝ) - (true.toNat : ℝ)| ≥ 1 / 2 := by
          simp only [Bool.toNat_true, Nat.cast_one]
          rw [abs_of_nonpos (by linarith [hA.2])]
          linarith
        push_cast
        linarith
    · have e : bisect A (k + 1) = (S ++ [((m : ℝ), false)], m, hi) := by
        simp only [bisect]
        rw [ite_eq_right (by exact_mod_cast hp)]
      rw [e]
      refine ⟨by simp [hlen], hmhi, fun c hc1 hc2 e he => ?_, ?_⟩
      · rcases List.mem_append.1 he with he | he
        · exact hcons c (hlom.trans hc1) hc2 e he
        · rw [List.mem_singleton.1 he]
          simp only [decide_eq_false_iff_not, not_le]
          exact_mod_cast hc1
      · rw [expectedMistakes_append]
        have : |(A S (m : ℝ) : ℝ) - (false.toNat : ℝ)| ≥ 1 / 2 := by
          simp only [Bool.toNat_false, Nat.cast_zero, sub_zero]
          rw [abs_of_nonneg hA.1]
          linarith
        push_cast
        linarith

/-- **With adversarial inputs, the thresholds on the line force a regret of n/2, although their VC
dimension is at most 1.** Consider the class of thresholds $x \mapsto \mathbf{1}[c \le x]$
on the real line, with rational $c$. No two points are shattered by it, so its VC dimension is at
most $1$. Yet for every online learner, which at time $t$ outputs $p_t \in [0, 1]$ computed from
the earlier inputs and labels and from the input $x_t$, and for every $n$, there is a sequence of
$n$ examples $(x_t, y_t)$, all labeled by one threshold, on which the regret against the
thresholds is at least $n / 2$; as that threshold makes no mistake, this regret is the expected
number of mistakes $\sum_{t \le n} |p_t - y_t|$.

Source: derived here. Background: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine
Learning: From Theory to Algorithms*, Cambridge University Press,
2014][shalevshwartz2014understanding] (not read; unverified); S. Ben-David, D. Pál and S.
Shalev-Shwartz, *Agnostic online learning*, COLT 2009 (not read; unverified). -/
theorem thresholds_regret_ge :
    HasFiniteVCDim thresholds ∧ vcDim thresholds ≤ 1 ∧
      ∀ (A : List (ℝ × Bool) → ℝ → unitInterval) (n : ℕ), ∃ S : List (ℝ × Bool),
        S.length = n ∧ (∃ h ∈ thresholds, ∀ e ∈ S, h e.1 = e.2) ∧
          (n : ℝ) / 2 ≤ regret A thresholds S := by
  refine ⟨thresholds_vc.1, thresholds_vc.2, fun A n => ?_⟩
  obtain ⟨hlen, hlt, hcons, hexp⟩ := bisect_spec A n
  set hi := (bisect A n).2.2
  have hreal : ∀ e ∈ (bisect A n).1, (fun x : ℝ => decide ((hi : ℝ) ≤ x)) e.1 = e.2 :=
    hcons hi hlt le_rfl
  refine ⟨(bisect A n).1, hlen, ⟨_, ⟨hi, rfl⟩, hreal⟩, ?_⟩
  have h0 := (mistakes_const_eq_zero_iff (fun x : ℝ => decide ((hi : ℝ) ≤ x))
    (bisect A n).1).2 hreal
  have := sub_mistakes_le_regret A (H := thresholds) (bisect A n).1
    (h := fun x : ℝ => decide ((hi : ℝ) ≤ x)) ⟨hi, rfl⟩
  rw [h0, Nat.cast_zero, sub_zero] at this
  linarith

end Cslib.MachineLearning.OnlineClassification
