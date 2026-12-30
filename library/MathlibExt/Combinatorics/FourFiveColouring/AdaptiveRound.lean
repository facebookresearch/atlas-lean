/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TestCoverage
import MathlibExt.Combinatorics.FourFiveColouring.DisjointPairEnvelope
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Lift fixed-history estimates to the actual finite table. Only bits from earlier rounds
may determine a test or a good-history guard. A future-dependent envelope is not a guard. -/

@[expose] public section

namespace FourFiveColouring

namespace AdaptiveRound

open Finset OneRoundMarginal HistoryUnion HistoricalEnvelope unitInterval

/-- **Agreement on the past of a table.** Two full tables agree before time $t$ if their entries
agree at every label and every column with index strictly less than $t$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def Past {E : Type*} {T : ℕ} (t : ℕ) (a b : E → Fin T → Bool) :=
  ∀ u : Fin T, u.val < t → ∀ e, a e u = b e u

private theorem fiber {J A : Type*} [Fintype J] [Fintype A] [DecidableEq J] (w : J → A → ℝ)
    (nn : ∀ i x, 0 ≤ w i x) (norm : ∀ i, ∑ x, w i x = 1) (t : J) (P : (J → A) → Prop)
    (p : ℝ) (bound : ∀ y : {j : J // j ≠ t} → A,
      mass (w t) (fun x => P ((Equiv.piSplitAt t (fun _ => A)).symm (x, y))) ≤ p) :
    mass (fun ω : J → A => ∏ i, w i (ω i)) P ≤ p := by
  classical
  let L := Equiv.piSplitAt t (fun _ : J => A)
  let R := {j : J // j ≠ t} → A
  let make := fun x (y : R) => L.symm (x, y)
  let rem (y : R) := ∏ j : {i : J // i ≠ t}, w j (y j)
  have nonneg (y : R) : 0 ≤ rem y := prod_nonneg fun j _ => nn _ _
  have total : ∑ y, rem y = 1 := by
    dsimp [rem]; rw [← Fintype.prod_sum]; simp [norm]
  have fact (x : A) (y : R) : (∏ i, w i (make x y i)) = rem y * w t x := by
    rw [← prod_erase_mul _ _ (mem_univ t)]
    have eq : make x y t = x := by simp [make, L, Equiv.piSplitAt_symm_apply]
    rw [eq]; congr 1
    unfold rem
    rw [← prod_attach]
    let bij : {i // i ∈ univ.erase t} ≃ {i : J // i ≠ t} :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    refine Fintype.prod_equiv bij _ _ ?_
    intro i
    have h := (mem_erase.mp i.2).1
    simp [make, L, Equiv.piSplitAt_symm_apply, h, bij]
    rfl
  calc
    _ = ∑ y, rem y * mass (w t) (fun x => P (make x y)) := by
      unfold mass
      rw [← L.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      change (if P (make x y) then ∏ i, w i (make x y i) else 0) =
        rem y * (if P (make x y) then w t x else 0)
      rw [fact]; by_cases h : P (make x y) <;> simp [h]
    _ ≤ ∑ y, rem y * p := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (bound y) (nonneg y)
    _ = _ := by rw [← sum_mul, total, one_mul]

/- A uniform fresh-column bound at any past-measurable history lifts to the same bound on
the complete label-by-round product table used for the cumulative envelopes. -/
private theorem at_round {E H : Type*} [Fintype E] [DecidableEq E] {T : ℕ} (q : Fin T → I)
    (t : Fin T)
    (history : (E → Fin T → Bool) → H) (adapt : ∀ a b, Past t.val a b → history a = history b)
    (bad : H → (E → Bool) → Prop) (p : ℝ) (bound : ∀ a, mass (atom (q t)) (bad (history a)) ≤ p) :
    mass (weight (fun u => (q u : ℝ))) (fun a => bad (history a) (fun e => a e t)) ≤ p := by
  classical
  let flip : (Fin T → E → Bool) ≃ (E → Fin T → Bool) :=
    ⟨fun a e i => a i e, fun a i e => a e i, fun _ => rfl, fun _ => rfl⟩
  let w := fun (i : Fin T) (x : E → Bool) => atom (q i) x
  have norm (i : Fin T) : ∑ x, w i x = 1 := by
    simpa [w] using raw_law (q i) (∅ : Finset E)
  let event := fun a : Fin T → E → Bool => bad (history (flip a)) (a t)
  have factor (a : Fin T → E → Bool) : weight (fun u => (q u : ℝ)) (flip a) = ∏ i, w i (a i) := by
    unfold weight column
    rw [prod_comm]
    apply prod_congr rfl
    intro i _
    exact (MathlibExt.Probability.Combinatorics.RandomSubset.randomSubsetLaw_real_singleton
      (fun _ : E => q i) (a i)).symm
  have trans : mass (weight (fun u => (q u : ℝ))) (fun a => bad (history a) (fun e => a e t)) =
      mass (fun a => ∏ i, w i (a i)) event := by
    unfold mass
    rw [← flip.sum_comp]
    apply sum_congr rfl
    intro a _
    change (if event a then weight (fun u => (q u : ℝ)) (flip a) else 0) =
      (if event a then ∏ i, w i (a i) else 0)
    rw [factor]
  rw [trans]
  refine fiber w (fun _ _ => MeasureTheory.measureReal_nonneg) norm t event p ?_
  intro y
  let make := fun x : E → Bool => (Equiv.piSplitAt t (fun _ : Fin T => E → Bool)).symm (x, y)
  let zero : E → Bool := fun _ => false
  have same (x : E → Bool) : history (flip (make x)) = history (flip (make zero)) := by
    apply adapt; intro u hu e
    have ne : u ≠ t := fun eq => (Nat.lt_irrefl t.val) (eq ▸ hu)
    simp [flip, make, Equiv.piSplitAt_symm_apply, ne]
  have evt (x : E → Bool) : event (make x) ↔ bad (history (flip (make zero))) x := by
    dsimp only [event]; rw [same]
    simp [make, Equiv.piSplitAt_symm_apply]
  exact (congrArg (mass (w t)) (funext fun x => propext (evt x))).le.trans (bound _)

/-- **Lifting fresh-column estimates to an adaptive process.** Use independent finite columns with
deterministic rates $q_t\in[0,1]$. If each round's history depends only on earlier columns and its
bad event has fresh-column mass at most $p$ for every realizable history, the full-table mass of
any bad round is at most $Tp$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem all_rounds {E H : Type*} [Fintype E] [DecidableEq E] {T : ℕ} (q : Fin T → I)
    (history : Fin T → (E → Fin T → Bool) → H)
    (adapt : ∀ t a b, Past t.val a b → history t a = history t b)
    (bad : Fin T → H → (E → Bool) → Prop) (p : ℝ)
    (bound : ∀ t a, mass (atom (q t)) (bad t (history t a)) ≤ p) :
    mass (weight (fun u => (q u : ℝ))) (fun a => ∃ t, bad t (history t a) (fun e => a e t)) ≤
      T * p := by
  classical
  let ev := fun (t : Fin T) (a : E → Fin T → Bool) => bad t (history t a) (fun e => a e t)
  refine (DisjointPairEnvelope.union_mass univ _ ev _
    (weight_nonneg _ (fun t => (q t).2.1) (fun t => (q t).2.2)) p ?_ ?_).trans_eq ?_
  · intro a h; obtain ⟨t, ht⟩ := h; exact ⟨t, mem_univ _, ht⟩
  · intro t _; exact at_round q t (history t) (adapt t) (bad t) p (bound t)
  · simp

/-- **The state is determined by past columns.** With a fixed catalogue, supports, conflicts and
deterministic dummy schedule, two tables agreeing before $t$ give identical selections and
available families at time $t$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem state_past {E V : Type*} [DecidableEq E] {T : ℕ} (s : E → Finset V)
    (F : Finset (Finset E)) (B : Finset E) (Z : ℕ → Finset E) (a b : E → Fin T → Bool) (t : ℕ)
    (hp : Past t a b) : state s F B Z a t = state s F B Z b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have eq := ih (fun u h => hp u (by omega))
    have act (H : Finset E) : activate H a t = activate H b t := by
      unfold activate
      split
      · rename_i lt
        exact filter_congr fun e _ => by rw [hp ⟨t, lt⟩ (Nat.lt_succ_self t) e]
      · rfl
    simp only [state, eq, act]

end AdaptiveRound

end FourFiveColouring
