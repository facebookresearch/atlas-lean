/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.ConnectivityTime
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # The last-isolate and connectivity times on four vertices -/

noncomputable section
open Finset
open MathlibExt.Combinatorics.ConnectivityTime MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.RandomMappingLeavesAndCore (probability)
namespace MathlibExtTest.ConnectivityTime

private instance : Nonempty (EdgeOrder 4) := ⟨(Fintype.equivFin (Pair 4)).symm⟩
private abbrev S := Finset (Pair 4)
private def g (s : S) := pairGraph (fun e ↦ decide (e ∈ s))
private instance (s : S) : DecidableRel (g s).Adj := fun i j ↦
  if h : i = j then isFalse (fun ⟨ne, _⟩ ↦ ne h) else
    if e : (⟨{i, j}, card_pair h⟩ : Pair 4) ∈ s then isTrue ⟨h, decide_eq_true e⟩
    else isFalse (fun ⟨_, on⟩ ↦ e (of_decide_eq_true on))
private def C (s : S) := ∀ i, ∃ j, (g s).Adj i j
private instance (s : S) : Decidable (C s) := inferInstanceAs (Decidable (∀ i, ∃ j, (g s).Adj i j))
private def setAt (o : EdgeOrder 4) (m : ℕ) := univ.filter fun e ↦ (o.symm e).val < m
private lemma cardAt (o : EdgeOrder 4) (i : ℕ) (hi : i ≤ 6) : (setAt o i).card = i := by
  have eq : setAt o i = (univ.filter fun z : Fin (Fintype.card (Pair 4)) ↦ z.val < i).map
      o.toEmbedding := by ext; simp [setAt]
  rw [eq, card_map, Fin.card_filter_val_lt, min_eq_right]; exact hi.trans_eq (by decide +kernel)
private lemma actual (o : EdgeOrder 4) (i : ℕ) : g (setAt o i) = exposed o i := by
  apply congrArg pairGraph; funext e; simp [setAt]
private lemma times (o : EdgeOrder 4) (i : ℕ) : (coverTime o ≤ i ↔ C (setAt o i)) ∧
    (connectTime o ≤ i ↔ (g (setAt o i)).Connected) := by
  have e := hitting_events (by decide : 2 ≤ 4) o i; rw [← actual] at e; exact e

-- Exhaustive slice checks. At size two only a perfect matching covers everyone.
-- At size three, having no isolated vertex is equivalent to connectivity.
private lemma sizeFacts : (∀ s : S, s.card = 1 → ¬ C s) ∧
    (∀ s : S, s.card = 2 → ¬ (g s).Connected) ∧
    (∀ s : S, s.card = 3 → (C s ↔ (g s).Connected)) ∧
    (∀ s : S, s.card = 4 → (g s).Connected ∧ C s) := by decide +kernel
private lemma nums : (((univ : Finset (Pair 4)).powersetCard 2).filter C).card = 3 ∧
    (((univ : Finset (Pair 4)).powersetCard 3).filter C).card = 16 := by decide +kernel
private lemma levels (o : EdgeOrder 4) : 2 ≤ coverTime o ∧ 3 ≤ connectTime o ∧
    (coverTime o ≤ 3 ↔ connectTime o ≤ 3) ∧ connectTime o ≤ 4 ∧ coverTime o ≤ 4 := by
  have a := mt (times o 1).1.mp (sizeFacts.1 _ (cardAt o 1 (by decide)))
  have b := mt (times o 2).2.mp (sizeFacts.2.1 _ (cardAt o 2 (by decide)))
  have c := (times o 3).1.trans ((sizeFacts.2.2.1 _ (cardAt o 3 (by decide))).trans
    (times o 3).2.symm)
  obtain ⟨d, e⟩ := sizeFacts.2.2.2 _ (cardAt o 4 (by decide))
  exact ⟨by omega, by omega, c, (times o 4).2.mpr d, (times o 4).1.mpr e⟩
private lemma masses : probability (fun o : EdgeOrder 4 ↦ coverTime o ≤ 2) = 1 / 5 ∧
    probability (fun o : EdgeOrder 4 ↦ coverTime o ≤ 3) = 4 / 5 := by
  classical
  have law (i : ℕ) (hi : i ≤ 6) : probability (fun o : EdgeOrder 4 ↦ coverTime o ≤ i) =
      ((((univ : Finset (Pair 4)).powersetCard i).filter C).card : ℝ) /
        ((4 : ℕ).choose 2).choose i := by
    rw [show (fun o : EdgeOrder 4 ↦ coverTime o ≤ i) = (fun o ↦ C (setAt o i)) from
      funext fun o ↦ propext (times o i).1]
    convert! prefix_uniform 4 i hi C using 2
    congr 1; congr 1; ext; simp
  rw [law 2 (by decide), law 3 (by decide), nums.1, nums.2]; norm_num [Nat.choose]

-- The only joint atoms, in low-time/connected-time order, have masses
-- 144/720, 432/720 and 144/720. Thus simultaneous hitting is not certain at n=4.
example : probability (fun o : EdgeOrder 4 ↦ coverTime o = 2 ∧ connectTime o = 3) = 1 / 5 ∧
    probability (fun o : EdgeOrder 4 ↦ coverTime o = 3 ∧ connectTime o = 3) = 3 / 5 ∧
    probability (fun o : EdgeOrder 4 ↦ coverTime o = 4 ∧ connectTime o = 4) = 1 / 5 ∧
    probability (fun o : EdgeOrder 4 ↦ coverTime o = connectTime o) = 4 / 5 := by
  classical
  let A (o : EdgeOrder 4) := coverTime o ≤ 2; let B (o : EdgeOrder 4) := coverTime o ≤ 3
  have diff (P Q : EdgeOrder 4 → Prop) (sub : ∀ o, Q o → P o) :
      probability (fun o ↦ P o ∧ ¬ Q o) = probability P - probability Q := by
    simp only [probability, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← sub_div]; congr 1
    have eq : (univ.filter fun o ↦ P o ∧ ¬ Q o) = (univ.filter P) \ (univ.filter Q) := by
      ext o; simp
    have inc : univ.filter Q ⊆ univ.filter P := fun o ho ↦
      mem_filter.mpr ⟨mem_univ _, sub o (mem_filter.mp ho).2⟩
    have val := congrArg (fun s : Finset (EdgeOrder 4) ↦ (s.card : ℝ)) eq
    simp only [card_sdiff_of_subset inc, Nat.cast_sub (card_le_card inc)] at val
    convert! val using 2
  have all : probability (fun _ : EdgeOrder 4 ↦ True) = 1 := by
    simp [probability, ← Nat.card_eq_fintype_card]
  have eq (P Q : EdgeOrder 4 → Prop) (h : ∀ o, P o ↔ Q o) : probability P = probability Q :=
    congrArg probability (funext fun o ↦ propext (h o))
  have ab : probability A = 1 / 5 ∧ probability B = 4 / 5 := masses
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eq _ A (fun o ↦ by dsimp [A]; have := levels o; omega)).trans ab.1
  · rw [eq _ (fun o ↦ B o ∧ ¬ A o) (fun o ↦ by dsimp [A, B]; have := levels o; omega),
      diff B A (fun o h ↦ by dsimp [A, B] at *; omega), ab.1, ab.2]; norm_num
  · rw [eq _ (fun o ↦ True ∧ ¬ B o) (fun o ↦ by
      simp only [B, true_and]; obtain ⟨_, _, c, d, e⟩ := levels o; omega),
      diff _ B (by simp), all, ab.2]; norm_num
  · rw [eq _ (fun o ↦ True ∧ ¬ A o) (fun o ↦ by
      simp only [A, true_and]; obtain ⟨a, b, c, d, e⟩ := levels o; omega),
      diff _ A (by simp), all, ab.1]; norm_num


-- Conditioning on the size changes the probability. For fair independent edges
-- the mixture over all seven prefixes gives 41/64, not the size-two value 1/5.
open scoped unitInterval in
example :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (MathlibExt.Probability.Combinatorics.RandomSubset.randomSubsetLaw (fun _ : Pair 4 ↦ p)).real
      {w | C (univ.filter fun e ↦ w e = true)} = 41 / 64 := by
  classical
  intro p; rw [binomial_mixture 4 p C]
  have level (m : ℕ) (hm : m ≤ 6) : probability (fun o : EdgeOrder 4 ↦ C (setAt o m)) =
      ((((univ : Finset (Pair 4)).powersetCard m).filter C).card : ℝ) /
        (Nat.choose 4 2).choose m := by
    convert! prefix_uniform 4 m hm C using 2
    congr 1; congr 1; ext; simp
  have e (m : ℕ) (hm : m ∈ range ((Nat.choose 4 2) + 1)) :=
    level m (Nat.le_of_lt_succ (mem_range.mp hm))
  have a (m : ℕ) (hm : m ∈ range ((Nat.choose 4 2) + 1)) : probability
      (fun o : EdgeOrder 4 ↦ C (univ.filter fun y ↦ (o.symm y).val < m)) = _ := e m hm
  rw [sum_congr rfl (fun m hm ↦ by rw [a m hm])]
  let f (k : ℕ) := (((univ : Finset (Pair 4)).powersetCard k).filter C).card
  change (∑ m ∈ range 7, ((6 : ℕ).choose m : ℝ) * (p : ℝ)^m * (1 - p)^(6 - m) *
    ((f m : ℝ) / (6 : ℕ).choose m)) = _
  have h0 : f 0 = 0 := by decide +kernel
  have h1 : f 1 = 0 := by decide +kernel
  have h2 : f 2 = 3 := by decide +kernel
  have h3 : f 3 = 16 := by decide +kernel
  have h4 : f 4 = 15 := by decide +kernel
  have h5 : f 5 = 6 := by decide +kernel
  have h6 : f 6 = 1 := by decide +kernel
  norm_num [p, sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5, h6]

end MathlibExtTest.ConnectivityTime
