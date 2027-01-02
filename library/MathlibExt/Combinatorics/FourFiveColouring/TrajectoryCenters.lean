/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ExposureSchedule
public import MathlibExt.Combinatorics.FourFiveColouring.CoordinateUpdate
import MathlibExt.Combinatorics.FourFiveColouring.BlockerDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual centers of the survival estimates can be compared with scalar trajectories
once stars, original grade-two counts, duplicate excess and disjoint overlaps are bounded. -/

@[expose] public section

namespace FourFiveColouring

namespace TrajectoryCenters

open Finset FiniteNibble MarkedTriangleIncidence TrackedRows AlternatingSquare CoordinateStar
open JointOverlap OutsideSandwich RootedPairs

/- At a live root, grade two is precisely the original, multiplicity-preserving family
which projects to the residual two-slot blockers. -/
private theorem two_eq {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (Label V C))
    {e : Label V C} (he : e ∈ H) (hem : e ∉ M) :
    stratum B M H e 2 = originals (system B) M H e := by
  classical
  ext U
  simp only [stratum, originals, mem_filter]
  refine and_congr_right fun hU => ?_
  have hc := uniform B hU
  have sl : slots e M U = (U \ M).erase e := by ext x; simp [slots, and_assoc]
  rw [sl]
  constructor
  · rintro ⟨hr, old, sub⟩
    have root := mem_sdiff.mpr ⟨hr, hem⟩
    have eq : (U.erase e) ∩ M = U ∩ M := by ext x; simp only [mem_inter, mem_erase]; grind only
    rw [eq] at old
    refine ⟨root, fun x hx => ?_, by rw [card_sdiff, hc, inter_comm M U, old]⟩
    by_cases h : x = e
    · exact h ▸ he
    · exact sub (mem_erase.mpr ⟨h,hx⟩)
  · rintro ⟨hr, sub, size⟩
    have eq : (U.erase e) ∩ M = U ∩ M := by ext x; simp only [mem_inter, mem_erase]; grind only
    have h := card_sdiff_add_card_inter U M
    exact ⟨(mem_sdiff.mp hr).1, eq ▸ (by omega), (erase_subset ..).trans sub⟩

/-- **Blocker centre from star and grade-two estimates.** For an available non-old root on $n$
vertices with at most $n$ colours, suppose its support stars are within $e_d$ of $d$, its two-old
count within $e_y$ of $y$, and direct blockers plus original pair witnesses exceed its
single-blocker count by at most $b$. The single-blocker count differs from $8d+y$ by at most
$8e_d+e_y+384n^2+b$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem blockers {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) {e : Label V C}
    (he : e ∈ H) (hem : e ∉ M) (d y ed ey excess : ℝ)
    (sx : ∀ x ∈ (chart V C).support e, |((star H x).card : ℝ) - d| ≤ ed)
    (sy : |((stratum B M H e 2).card : ℝ) - y| ≤ ey)
    (dup : ((direct H e).card : ℝ) + (originals (system B) M H e).card ≤
      (killers (chart V C).support (system B) M H e).card + excess) :
    |((killers (chart V C).support (system B) M H e).card : ℝ) - (8*d+y)| ≤
      8 * ed + ey + 384 * (Fintype.card V : ℝ)^2 + excess := by
  let S := (chart V C).support e
  have sz : S.card = 8 := by rw [show S = _ from support_eq e,
    MarkedTriangleDegrees.card_gadgetSupport e.three e.inside e.different]
  have clos : |(∑ x ∈ S, ((star H x).card : ℝ)) - 8*d| ≤ 8*ed := by
    have h := (abs_sum_le_sum_abs (fun x => ((star H x).card : ℝ) - d) S).trans (sum_le_sum sx)
    simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, sz, Nat.cast_ofNat] using h
  have h := direct_bounds H hk e
  have lo := (Nat.cast_le (α := ℝ)).mpr h.1
  have hi := (Nat.cast_le (α := ℝ)).mpr h.2
  push_cast at lo hi
  have rel := card_pairs_le (system B) M H e
  have up := (Nat.cast_le (α := ℝ)).mpr (show (killers (chart V C).support (system B) M H e).card ≤
    (direct H e).card + (originals (system B) M H e).card by rw [killers_card]; omega)
  rw [Nat.cast_add] at up
  have ep : 0 ≤ excess := by linarith only [dup,up]
  rw [two_eq B M H he hem] at sy
  dsimp only [S] at clos
  obtain ⟨a,b⟩ := abs_le.mp clos
  obtain ⟨p,q⟩ := abs_le.mp sy
  apply abs_le.mpr; constructor <;>
    linarith only [lo,hi,dup,up,a,b,p,q,ep,sq_nonneg (Fintype.card V : ℝ)]

private theorem inter_many {E : Type*} [DecidableEq E] (T : Finset E) (K : E → Finset E)
    (x : E) (τ : ℝ) (cap : ∀ b ∈ T, ((K x ∩ K b).card : ℝ) ≤ τ) :
    ((K x ∩ T.biUnion K).card : ℝ) ≤ T.card * τ := by
  classical
  have sub : K x ∩ T.biUnion K ⊆ T.biUnion (fun b => K x ∩ K b) := by
    intro z hz
    obtain ⟨a,ha,hz'⟩ := mem_biUnion.mp (mem_inter.mp hz).2
    exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨(mem_inter.mp hz).1,hz'⟩⟩
  have h := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans (card_biUnion_le ..))
  rw [Nat.cast_sum] at h
  exact h.trans ((sum_le_sum cap).trans_eq (by simp))

private theorem union_deficit {E : Type*} [DecidableEq E] (T : Finset E) (K : E → Finset E) (τ : ℝ)
    (pos : 0 ≤ τ) (cap : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ((K a ∩ K b).card : ℝ) ≤ τ)
    (ht : T.card ≤ 3) : (∑ a ∈ T, ((K a).card : ℝ)) ≤ (T.biUnion K).card + T.card * (2*τ) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have sc : S.card ≤ 2 := by rw [card_insert_of_notMem ha] at ht; omega
    have h := ih (fun x hx y hy => cap x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)) (by omega)
    have d := inter_many S K a τ (fun b hb => cap a (mem_insert_self ..) b (mem_insert_of_mem hb)
      (fun eq => ha (eq ▸ hb)))
    have eq := congrArg (fun m : ℕ => (m : ℝ)) (card_union_add_card_inter (K a) (S.biUnion K))
    have u := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sc : (S.card : ℝ) ≤ 2) pos
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]; push_cast at eq ⊢
    norm_num at u; linarith only [d,eq,h,u]

/-- **Centre of a slot row after subtracting root blockers.** Suppose every available blocker
count is within $E$ of $k$, and common counts for support-disjoint available labels are at most
$\tau\geq0$. For any grade-$j$ original row at an available root, its outside blocker count
differs from $(3-j)k$ by at most $(3-j)(E+3\tau)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem outside_row {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (Label V C))
    {e : Label V C} (he : e ∈ H) (k τ err : ℝ) (tp : 0 ≤ τ)
    (regular : ∀ a ∈ H, |((killers (chart V C).support (system B) M H a).card : ℝ) - k| ≤ err)
    (shared : ∀ a ∈ H, ∀ b ∈ H, Disjoint ((chart V C).support a) ((chart V C).support b) →
      ((killers (chart V C).support (system B) M H a ∩
        killers (chart V C).support (system B) M H b).card : ℝ) ≤ τ)
    {j : ℕ} {U : Finset (Label V C)} (row : U ∈ stratum B M H e j) :
    let K := killers (chart V C).support (system B) M H
    |((outside K e (slots e M U)).card : ℝ) - (3-j : ℕ)*k| ≤ (3-j : ℕ)*(err + 3*τ) := by
  classical
  intro K
  let T := slots e M U
  obtain ⟨hU, er, _, live⟩ := mem_filter.mp row
  obtain ⟨_,_,_,_,_,_,mat,_⟩ := (mem_filter.mp hU).2
  have inU {b} (h : b ∈ T) := (mem_erase.mp (mem_sdiff.mp h).1).2
  have num : T.card = 3-j := slot_card row
  have d := union_deficit T K τ tp (fun a ha b hb ne =>
    shared a (live ha) b (live hb) (mat a (inU ha) b (inU hb) ne)) (by omega)
  have v := inter_many T K e τ (fun b hb => shared e he b (live hb)
    (mat e er b (inU hb) (mem_erase.mp (mem_sdiff.mp hb).1).1.symm))
  have mass := (abs_sum_le_sum_abs (fun a => ((K a).card : ℝ) - k) T).trans
    (sum_le_sum (fun a ha => regular a (live ha)))
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at mass
  have eq := congrArg (fun d : ℕ => (d : ℝ)) (card_sdiff_add_card_inter (T.biUnion K) (K e))
  rw [inter_comm] at eq
  push_cast at eq
  have h := (Nat.cast_le (α := ℝ)).mpr ((card_le_card
    (t := T.biUnion K) (sdiff_subset (t := K e))).trans
    (card_biUnion_le ..))
  rw [Nat.cast_sum] at h
  change |(((T.biUnion K) \ K e).card : ℝ) - _| ≤ _
  rw [← num]; obtain ⟨a,b⟩ := abs_le.mp mass
  apply abs_le.mpr; constructor <;>
    nlinarith only [eq,d,v,h,a,b,mul_nonneg (Nat.cast_nonneg T.card) tp]

end TrajectoryCenters

end FourFiveColouring
