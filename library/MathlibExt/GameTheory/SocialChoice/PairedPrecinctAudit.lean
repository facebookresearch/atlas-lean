/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Recounting precinct corridors with pairwise-zero disclosures -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedPrecinctAudit
open Finset

/-- **Weighted national margin of the hidden precinct profile.** There are finitely
many corridors. Corridor $i$ has $2h_i+1$ precincts and each adjacent pair has published
zero combined signed margin. Thus all its margins are alternately the first real margin
$x_i$ and its negative. Recounting any named precinct in a corridor discloses $x_i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns ballot
aggregation. The zero pair reports and the recount experiment are specified here. -/
def margin {I : Type*} [Fintype I] (h : I → ℕ) (x : I → ℝ) :=
  ∑ i,∑ j ∈ range (2 * h i + 1), if j % 2=0 then x i else -x i

/-- **Even adaptive recounts cannot beat inspecting the widest corridors.** Let the
roster of odd corridors be finite, possibly empty, with nonnegative real margin bounds
$w_i$ and any nonnegative integer budget $k$. Margins inside their bounds may vary
independently between corridors. A deterministic procedure may select reports in
response to earlier ones, but its estimate cannot change if all margins it queried in
the realized transcript remain unchanged. The smallest uniform absolute-error bound
is the sum of widths outside a maximum-weight affordable set. Every procedure meeting
this bound must select maximum weight on the zero transcript. One fixed choice attains
it without adapting; a zero budget or budget larger than the roster is permitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes a rule
on electorates. The optimal recount and the necessity on the zero transcript are proved here. -/
theorem audit {I : Type*} [Fintype I] [DecidableEq I] (h : I → ℕ) (w : I → ℝ)
    (bounds : ∀ i, 0 ≤ w i) (k : ℕ) :
    let legal := fun x : I → ℝ => ∀ i,|x i|≤w i
    let ok := fun (ask : (I → ℝ) → Finset I) (est : (I → ℝ) → ℝ) e =>
      (∀ x, (ask x).card≤k) ∧ (∀ x y, (∀ i ∈ ask x, x i=y i) → est x=est y) ∧
        ∀ x, legal x → |margin h x - est x|≤e
    ∃ K : Finset I, K.card≤k ∧ (∀ S : Finset I, S.card≤k → (∑ i ∈ S, w i)≤∑ i ∈ K, w i) ∧
      let E := ∑ i ∈ univ \ K, w i
      ok (fun _ => K) (fun x => ∑ i ∈ K, x i) E ∧ IsLeast {e | ∃ ask est, ok ask est e} E ∧
        ∀ ask est, ok ask est E → (∑ i ∈ ask (fun _ => 0), w i)=∑ i ∈ K, w i := by
  intro legal ok
  have collapse (x : I → ℝ) : margin h x=∑ i, x i := by
    apply sum_congr rfl; intro i _
    have seq n : (∑ j ∈ range (2 * n + 1), if j % 2=0 then x i else -x i)=x i := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) + 1=(2 * n + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih]
        rw [ite_eq_left (show (2 * n + 1 + 1) % 2=0 by omega),
          ite_eq_right (show (2 * n + 1) % 2≠0 by omega)]
        ring
    exact seq _
  let sets := (univ : Finset I).powerset.filter (fun S => S.card≤k)
  have non : sets.Nonempty := ⟨∅, by simp [sets]⟩
  obtain ⟨K, inside, top⟩ := sets.exists_max_image (fun S => ∑ i ∈ S, w i) non
  have kk : K.card≤k := (mem_filter.mp inside).2
  have big S (small : S.card≤k) : (∑ i ∈ S, w i)≤∑ i ∈ K, w i :=
    top S (by simp [sets, small])
  refine ⟨K, kk, big, ?_⟩; intro E
  have split (S : Finset I) (f : I → ℝ) := sum_sdiff (subset_univ S) (f := f)
  have fixed : ok (fun _ => K) (fun x => ∑ i ∈ K, x i) E := by
    refine ⟨fun _ => kk, fun x y agree => sum_congr rfl agree, ?_⟩; intro x hx
    have eq := split K x; rw [collapse,← eq, add_sub_cancel_right]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i _ => hx i))
  have lower ask est e (test : ok ask est e) :
      (∑ i ∈ univ \ ask (fun _ => 0), w i)≤e := by
    let S := ask (fun _ => 0); let x := fun i => if i ∈ S then 0 else w i
    have a : legal x := by intro i; dsimp [x]; split_ifs <;> simp [abs_of_nonneg (bounds i), bounds]
    have b : legal (-x) := by intro i; simpa only [Pi.neg_apply, abs_neg] using a i
    have silent i (hi : i ∈ S) : x i=0 := by simp [x, hi]
    have eq := test.2.1 (fun _ => 0) x (fun i hi => (silent i hi).symm)
    have neg := test.2.1 (fun _ => 0) (-x) (fun i hi => by simp [silent i hi])
    have val : (∑ i, x i)=∑ i ∈ univ \ S, w i := by simp [x, sum_ite, filter_notMem_eq_sdiff]
    have up := (abs_le.mp (test.2.2 x a)).2; have lo := (abs_le.mp (test.2.2 (-x) b)).1
    rw [collapse, val,← eq] at up; rw [collapse] at lo
    simp only [Pi.neg_apply, sum_neg_distrib, val,← neg] at lo; linarith only [lo, up]
  refine ⟨fixed,⟨⟨_, _, fixed⟩, ?_⟩, ?_⟩
  · rintro e ⟨ask, est, test⟩; let S := ask (fun _ => 0); dsimp [E]
    linarith only [split K w, split S w, lower ask est e test, big S (test.1 _)]
  · intro ask est test; let S := ask (fun _ => 0); have l := lower ask est E test
    dsimp [E] at l; linarith only [split K w, split S w, l, big S (test.1 _)]

end MathlibExt.GameTheory.PairedPrecinctAudit
