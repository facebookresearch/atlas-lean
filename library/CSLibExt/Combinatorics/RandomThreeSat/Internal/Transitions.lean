/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Census
import Mathlib.Tactic.Linarith

/-!
# Exact count transitions for single matching queries
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Board

noncomputable section

open Finset Occupancy
open scoped BigOperators

variable {n : ℕ} {B : Board n}

private theorem eq_snap {E : Board n} {x : Census n} (ha : E.clauses 2 = x.a)
    (hb : E.clauses 3 = x.b) (hq : ∀ b, E.pending b = x.q b) (ht : E.dust = x.trash)
    (hd : ∀ v b, E.deg v b = x.d v b) : E.snap = x := by
  cases x
  simp only [snap] at *
  exact congrArg₂ (fun (q : Bool → ℕ) (d : Fin n → Bool → ℕ) =>
    Census.mk (E.clauses 2) (E.clauses 3) q E.dust d) (funext hq) (funext fun v => funext (hd v))
    |>.trans (by rw [ha,hb,ht])

open Classical in
private theorem clause_drop (p : B.P) (t : B.T) (m : B.T → Option Bool) (d : ℕ) :
    (B.cut p t m (B.dropAt p)).clauses d = B.clauses d -
      if B.live (B.clause p) ∧ B.arity (B.clause p) = d then 1 else 0 := by
  classical
  have h := clauses_change p t m (B.dropAt p) (fun c hc => by simp [dropAt,hc]) d
  simp only [dropAt, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, add_zero] at h
  omega

private theorem clause_single {p : B.P} (h : B.Single p) (t : B.T) (m : B.T → Option Bool)
    (d : ℕ) (hd : 2 ≤ d) : (B.cut p t m (B.dropAt p)).clauses d = B.clauses d := by
  rw [clause_drop, h.2.1]
  simp [show 1 ≠ d by omega]

private theorem free_dec (p : B.P) (t : B.T) (ht : B.mark t = none) (v : Fin n) (b : Bool) :
    (B.discard p t).deg v b = B.snap.dec (B.label t).1 (B.label t).2 v b := by
  rw [discard,deg_cut]
  simp only [ht,true_and,Census.dec,snap,Prod.ext_iff]

-- On a clean board, a false token triggers the binary or ternary update according to clause
-- arity.
theorem shrink_snap (p : B.P) (t : B.T) (hc : B.Clean) (ht : B.mark t = some false)
    (hp : B.arity (B.clause p) = 2 ∨ B.arity (B.clause p) = 3) :
    (B.shrink p t).snap = if B.arity (B.clause p) = 2 then B.snap.trigger else B.snap.shorten := by
  classical
  have hh (d : ℕ) := clauses_change p t B.mark B.live (fun _ _ => Iff.rfl) d
  have ha := hh 2
  have hb := hh 3
  have hq (b : Bool) := pending_cut p t B.live b
  have hd (v b) : (B.shrink p t).deg v b = B.deg v b := by simp [shrink,deg_cut,ht]
  have ht' : (B.shrink p t).dust = B.dust := (clean_dust (hc.shrink p t)).trans (clean_dust hc).symm
  rcases hp with he|he <;>
    simp only [he,hc p,true_and,↓reduceIte, show ¬(3:ℕ) = 2 by decide,
      show ¬(2:ℕ) = 3 by decide,show ¬(2:ℕ) = 3+1 by decide,
      show ¬(3:ℕ) = 3+1 by decide] at ha hb ⊢
  · refine eq_snap ?_ ?_ ?_ ht' hd
    · change (B.cut p t B.mark B.live).clauses 2 = B.clauses 2 - 1
      omega
    · exact Nat.add_right_cancel (show (B.cut p t B.mark B.live).clauses 3 + 0 =
        B.clauses 3 + 0 from hb)
    · intro b; cases b <;> simp [shrink,pending_cut,ht,Census.trigger,snap]
  · refine eq_snap ?_ ?_ ?_ ht' hd
    · simpa [shrink,snap,Census.shorten] using ha
    · change (B.cut p t B.mark B.live).clauses 3 = B.clauses 3 - 1
      omega
    · intro b; cases b <;> simp [shrink,pending_cut,ht,Census.shorten,snap]

-- Census update for a free partner of the distinguished unit on a clean board.
theorem forced_snap {p : B.P} (h : B.Single p) (hc : B.Clean) (t : B.T) (ht : B.mark t = none) :
    (if B.deg (B.label t).1 (!(B.label t).2) = 0 then (B.discard p t).snap
      else (B.child p t).snap) = B.snap.forced (B.label t).1 (B.label t).2 := by
  have ht' (m) : (B.cut p t m (B.dropAt p)).dust = B.dust :=
    (clean_dust (h.clean hc t m)).trans (clean_dust hc).symm
  by_cases hp : B.deg (B.label t).1 (!(B.label t).2) = 0
  · simp only [hp,Census.forced,snap,↓reduceIte]
    exact eq_snap (clause_single h t _ _ le_rfl) (clause_single h t _ _ (by decide : 2 ≤ 3))
      (fun b => by simp [discard,pending_cut,ht]) (ht' B.mark) (free_dec p t ht)
  · simp only [hp,Census.forced,snap,↓reduceIte]
    exact eq_snap (clause_single h t _ _ le_rfl) (clause_single h t _ _ (by decide : 2 ≤ 3))
      (child_pending p t ht) (ht' (B.force t)) (child_deg p t)

private theorem reset_pending (p : B.P) (t : B.T) (ht : B.mark t ≠ none) (b : Bool) :
    (B.repair p t).pending b = if b then 0 else B.pending false + B.pending true - 1 := by
  classical
  cases b with
  | true =>
    refine sum_eq_zero fun x _ => ?_
    change (if B.reset x.val = some true then (1:ℕ) else 0) = 0
    cases he : B.mark x.val <;> simp [reset,he]
  | false =>
    have he : B.pending false + B.pending true =
        ∑ x, if B.reset x = some false then (1:ℕ) else 0 := by
      rw [pending,pending,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      cases h : B.mark x with
      | none => simp [reset,h]
      | some b => cases b <;> simp [reset,h]
    have hh : B.reset t = some false := by cases h : B.mark t <;> simp_all [reset]
    rw [he,Fintype.sum_eq_add_sum_subtype_ne _ t,hh]
    change (∑ x : Rest t, if B.reset x.val = some false then (1:ℕ) else 0) = _
    simp

-- A marked partner of the distinguished unit on a clean board gives the restart counts.
theorem repair_snap {p : B.P} (h : B.Single p) (hc : B.Clean) (t : B.T) (ht : B.mark t ≠ none) :
    (B.repair p t).snap = B.snap.restart := by
  classical
  refine eq_snap (clause_single h t B.reset 2 le_rfl) (clause_single h t B.reset 3 (by decide))
    (reset_pending p t ht) ((clean_dust (h.clean hc t _)).trans (clean_dust hc).symm) ?_
  intro v b
  change (∑ x : Rest t, if B.reset x.val = none ∧ B.label x.val = (v,b) then 1 else 0) = B.deg v b
  rw [deg, Fintype.sum_eq_add_sum_subtype_ne _ t]
  simp [ht, reset]

open Classical in
/-- Size of the live clause hit at a position, with zero denoting an already retired clause. -/
def kind (B : Board n) (p : B.P) := if B.live (B.clause p) then B.arity (B.clause p) else 0

-- A positive exposure consumes its token and retires any clause it hits.
theorem pay_snap (p : B.P) (t : B.T) (ht : B.mark t = some true) :
    (B.discard p t).snap = B.snap.pay (B.kind p) := by
  classical
  refine eq_snap ?_ ?_ ?_ ?_ ?_
  · simp only [discard,clause_drop,Census.pay,snap,kind]
    split_ifs <;> simp_all
  · simp only [discard,clause_drop,Census.pay,snap,kind]
    split_ifs <;> simp_all
  · intro b; cases b <;> simp [discard,pending_cut,ht,Census.pay,snap]
  · have he := dust_drop p t B.mark
    have hpos := arity_pos B p
    simp only [discard,Census.pay,snap,kind]
    split_ifs at * <;> omega
  · intro v b; simp [discard,deg_cut,ht,Census.pay,snap]

-- A retired position matched to a free token costs one unit of dust and one free occurrence.
theorem sweep_snap (p : B.P) (hp : ¬B.live (B.clause p)) (t : B.T) (ht : B.mark t = none) :
    (B.discard p t).snap = B.snap.sweep (B.label t).1 (B.label t).2 := by
  classical
  refine eq_snap ?_ ?_ ?_ ?_ (free_dec p t ht)
  · simp [discard,clause_drop,hp,Census.sweep,snap]
  · simp [discard,clause_drop,hp,Census.sweep,snap]
  · intro b; simp [discard,pending_cut,ht,Census.sweep,snap]
  · have he := dust_drop p t B.mark
    simp only [hp,↓reduceIte, add_zero] at he
    change (B.cut p t B.mark (B.dropAt p)).dust = B.dust - 1
    omega

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Board
