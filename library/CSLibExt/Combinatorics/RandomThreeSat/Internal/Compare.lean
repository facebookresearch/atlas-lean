/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite comparison principle for resolving pending occurrences

A comparison function depends on the counts only. The reduction carries no stopping time or
independence assumption about repeated queries. After each exposure, the remaining
bijection is uniform conditional on the exposed pair.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Occupancy
open scoped BigOperators

variable {n : ℕ}

namespace Census

/-- A candidate upper bound on loss indexed by the availability of the reserve. -/
abbrev Price (n : ℕ) := Bool → Census n → ℝ

/-- Expected bound when asking for the token of a unit clause. -/
def unitPrice (V : Price n) (g : Bool) (x : Census n) : ℝ :=
  (x.weighted (fun v b => V g (x.forced v b)) +
    x.waiting * (if g then V false x.restart else 1)) / x.supply

/-- Mean cost after one query of a pending false token, including its possible unit. -/
def negativePrice (V : Price n) (g : Bool) (x : Census n) : ℝ :=
  (2 * x.a * unitPrice V g x.trigger + 3 * x.b * V g x.shorten) / x.mass

/-- Mean cost after a true token hits a live or already retired clause. -/
def positivePrice (V : Price n) (x : Census n) : ℝ :=
  (x.trash * V false (x.pay 0) + 2 * x.a * V false (x.pay 2) + 3 * x.b * V false (x.pay 3)) /
    x.mass

/-- Mean cost of revealing the token at a discarded position. -/
def dustPrice (V : Price n) (x : Census n) : ℝ := x.weighted (fun v b => V false (x.sweep v b)) /
  x.supply

/-- Balanced counts with no dust whenever there is a pending false token. -/
def Regular (x : Census n) : Prop := x.Balanced ∧ (0 < x.q false → x.trash = 0)

/-- Bounds for all three query types, required at regular counts whose price is below one. -/
structure Comparison (V : Price n) : Prop where
  /-- Pending false tokens are processed first. -/
  neg : ∀ g x, Regular x → V g x < 1 → 0 < x.q false → negativePrice V g x ≤ V g x
  /-- Once false tokens are exhausted the reserve is no longer needed. -/
  pos : ∀ g x, Regular x → V g x < 1 → x.q false = 0 → 0 < x.q true → positivePrice V x ≤ V g x
  /-- The last stage clears unused slots of retired clauses. -/
  dust : ∀ g x, Regular x → V g x < 1 → x.waiting = 0 → 0 < x.trash → dustPrice V x ≤ V g x

end Census

namespace Board

open Census

variable {B : Board n} {V : Price n}

private theorem forget (B : Board n) (g : Bool) (u : B.C → Prop) : B.risk g u ≤ B.risk g := by
  classical
  unfold risk
  refine expect_le_expect fun π _ => ?_
  have h : B.Finish π g (fun _ => False) → B.Finish π g u := by
    rintro (h|⟨hg,h|⟨_,h,_⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hg,Or.inl h⟩
    · exact h.elim
  unfold cost
  split_ifs <;> simp_all

private theorem lose_guard (B : Board n) (g : Bool) : B.risk g ≤ B.risk false := by
  classical
  unfold risk
  refine expect_le_expect fun π _ => ?_
  have h : B.Finish π false (fun _ => False) → B.Finish π g (fun _ => False) := by
    rintro (h|⟨hg,_⟩)
    · exact Or.inl h
    · contradiction
  unfold cost
  split_ifs <;> simp_all

private theorem unit_compare {p : B.P} (hp : B.Single p) (hc : B.Clean) (g : Bool)
    (ih : ∀ (E : Board n) (g : Bool), E.size < B.size → E.Proper →
      (0 < E.pending false → E.Clean) → E.risk g ≤ V g E.snap) :
    B.risk g (· = B.clause p) ≤ unitPrice V g B.snap := by
  classical
  let f := fun v b => V g (B.snap.forced v b)
  let z := if g then V false B.snap.restart else 1
  let F := fun t => if B.mark t = none then f (B.label t).1 (B.label t).2 else z
  have hu (t : B.T) : B.forcedRisk g p t ≤ F t := by
    have hstep (m : B.T → Option Bool) (a : Bool) :
        (B.cut p t m (B.dropAt p)).risk a ≤ V a (B.cut p t m (B.dropAt p)).snap :=
      ih _ _ (by have he := cut_size p t m (B.dropAt p); omega) (hp.drop t m)
        (fun _ => hp.clean hc t m)
    unfold forcedRisk F
    split
    · rename_i ht
      unfold f
      rw [← forced_snap hp hc t ht]
      simp only [pure_iff]
      split
      · exact hstep B.mark g
      · exact hstep (B.force t) g
    · rename_i ht
      unfold z
      cases g
      · exact le_rfl
      · simp only [↓reduceIte]
        rw [← repair_snap hp hc t ht]
        exact hstep B.reset false
  refine (unit_bound B g p).trans ((expect_le_expect fun t _ => hu t).trans ?_)
  rw [expect_eq_sum_div_card, card_univ, ← B.balanced]
  unfold F
  rw [by_token, unitPrice, supply_eq]
  exact le_rfl

private theorem negative_compare (hp : B.Proper) (hc : B.Clean) (g : Bool)
    (hq : 0 < B.pending false)
    (ih : ∀ (E : Board n) (g : Bool), E.size < B.size → E.Proper →
      (0 < E.pending false → E.Clean) → E.risk g ≤ V g E.snap) :
    B.risk g ≤ negativePrice V g B.snap := by
  classical
  obtain ⟨t,ht⟩ := pending_pos hq
  let f := fun k : ℕ => if k = 2 then unitPrice V g B.snap.trigger else V g B.snap.shorten
  have hstep (p : B.P) : (B.shrink p t).risk g (· = B.clause p) ≤ f (B.kind p) := by
    have hlen : (B.shrink p t).size < B.size := by
      unfold shrink; have h := cut_size p t B.mark B.live; omega
    have he := shrink_snap p t hc ht (hp _ (hc p))
    rcases hp _ (hc p) with h₂|h₃
    · obtain ⟨q,hq',hs⟩ := hp.shrink_two hc p t h₂
      simp only [kind, hc p, ↓reduceIte, f, h₂] at he ⊢
      rw [← he, ← hq']
      exact unit_compare hs (hc.shrink p t) g (fun E a hE => ih E a (hE.trans hlen))
    · simp only [kind,hc p,↓reduceIte, f,h₃,show ¬(3:ℕ) = 2 by decide] at he ⊢
      rw [← he]
      exact (forget _ _ _).trans (ih _ g hlen (hp.shrink_three p t h₃) (fun _ => hc.shrink p t))
  refine (negative_bound B g t ht).trans ((expect_le_expect fun p _ => hstep p).trans ?_)
  rw [expect_eq_sum_div_card,card_univ,by_position hp f,clean_dust hc,Nat.cast_zero,
    zero_mul,zero_add,negativePrice,hp.mass_eq]
  simp only [size,f,snap,↓reduceIte,show ¬(3:ℕ) = 2 by decide, le_refl]

private theorem positive_compare (hp : B.Proper) (g : Bool) (hn : B.pending false = 0)
    (hq : 0 < B.pending true)
    (ih : ∀ (E : Board n) (g : Bool), E.size < B.size → E.Proper →
      (0 < E.pending false → E.Clean) → E.risk g ≤ V g E.snap) :
    B.risk g ≤ positivePrice V B.snap := by
  classical
  obtain ⟨t,ht⟩ := pending_pos hq
  let f := fun k : ℕ => V false (B.snap.pay k)
  have hstep (p : B.P) : (B.discard p t).risk false ≤ f (B.kind p) := by
    unfold f
    rw [← pay_snap p t ht]
    apply ih _ _ _ (hp.discard p t)
    · intro h
      simp [discard,pending_cut,ht,hn] at h
    · unfold discard; have he := cut_size p t B.mark (B.dropAt p); omega
  refine (positive_bound B g t ht).trans ((expect_le_expect fun p _ => hstep p).trans ?_)
  rw [expect_eq_sum_div_card, card_univ,by_position hp f,positivePrice,hp.mass_eq]
  exact le_rfl

private theorem dust_compare (hp : B.Proper) (hw : B.snap.waiting = 0) (hd : 0 < B.dust)
    (ih : ∀ (E : Board n) (g : Bool), E.size < B.size → E.Proper →
      (0 < E.pending false → E.Clean) → E.risk g ≤ V g E.snap) :
    B.risk false ≤ dustPrice V B.snap := by
  classical
  obtain ⟨p,hp'⟩ := dust_pos hd
  let f := fun v b => V false (B.snap.sweep v b)
  have hstep (t : B.T) : (B.discard p t).risk false ≤
      if B.mark t = none then f (B.label t).1 (B.label t).2 else 0 := by
    have ht := free_of_zero hw t
    simp only [ht,↓reduceIte,f]
    rw [← sweep_snap p hp' t ht]
    apply ih _ _ _ (hp.discard p t)
    · intro h
      have hh : B.pending false = 0 := Nat.eq_zero_of_add_eq_zero_right hw
      simp [discard,pending_cut,ht,hh] at h
    · unfold discard; have he := cut_size p t B.mark (B.dropAt p); omega
  refine (dust_bound B p hp').trans ((expect_le_expect fun t _ => hstep t).trans ?_)
  rw [expect_eq_sum_div_card,card_univ,← B.balanced,by_token,mul_zero,add_zero,dustPrice,supply_eq]
  exact le_rfl

-- If `V` satisfies the query bounds and dominates failure on clean proper boards with no pending
-- tokens, it dominates the risk of every proper board that is clean whenever false tokens
-- are pending.
theorem comparison (h : Comparison V)
    (hquiet : ∀ (E : Board n) (g : Bool) (hc : E.Clean), E.Proper → E.snap.waiting = 0 →
      (E.close hc).failure ≤ V g E.snap) (B : Board n) (g : Bool)
    (hp : B.Proper) (hc : 0 < B.pending false → B.Clean) : B.risk g ≤ V g B.snap := by
  induction hj : B.size using Nat.strong_induction_on generalizing B g with
  | ind j ih =>
    have step (E : Board n) (a : Bool) (he : E.size < B.size) (he' : E.Proper)
        (hd : 0 < E.pending false → E.Clean) : E.risk a ≤ V a E.snap :=
      ih E.size (he.trans_eq hj) E a he' hd rfl
    have hr : Regular B.snap := ⟨hp.balanced,fun hx => clean_dust (hc hx)⟩
    rcases le_or_gt 1 (V g B.snap) with done|active
    · exact (risk_le B g _).trans done
    rcases Nat.eq_zero_or_pos (B.pending false) with hn|hn
    · rcases Nat.eq_zero_or_pos (B.pending true) with hq|hq
      · have hw : B.snap.waiting = 0 := by simp [Census.waiting,snap,hn,hq]
        rcases Nat.eq_zero_or_pos B.dust with hd|hd
        · exact (risk_close g (clean_of_zero hd) hw).trans (hquiet B g _ hp hw)
        · exact (lose_guard B g).trans
            ((dust_compare hp hw hd step).trans (h.dust g _ hr active hw hd))
      · exact (positive_compare hp g hn hq step).trans (h.pos g _ hr active hn hq)
    · exact (negative_compare hp (hc hn) g hn step).trans (h.neg g _ hr active hn)

end Board

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
