/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CopelandManipulationTwoManipulatorsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import MathlibExt.GameTheory.SocialChoice.MayIndependence
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Algorithms.Lean.Graph.Kosaraju
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Hardness of Copeland manipulation with two manipulators

Use the three-dimensional matching instances in the reduction from 3-colorability to exact
cover. Each first coordinate must activate a triple. Activating a triple forces it to pass a
point increment to both other coordinates, each of which can afford only one increment.
An active arc costs its tail `min α (1 - α)` and pays its head `max α (1 - α)`. The strict
inequality between these two amounts lets one incoming arc force two outgoing arcs. The
manipulators put the preferred candidate first and order the dummy candidates oppositely,
so each dummy gets only `α` against every other dummy.

The graph reader and polynomial-time construction of triples are adapted from
`ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets`, and the list operations follow
`SerializabilityOfDatabaseHistoriesMemNP`. The ranking argument uses sorting by tiers as in
`KemenyScoreHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CopelandManipulationTwoManipulators

open BordaManipulationTwoManipulators (BordaManipulationInstance IsVote WellFormed)
open CondorcetConstructiveControlByAddingVoters (profile voteOrder)
open CopelandConstructiveControlByAddingVoters (copelandScore)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers)
open MathlibExt.GameTheory.SocialChoice.May (majority_pairVotes_eq_one_iff pairVotes)
open Cslib.Algorithms.Lean.StronglyConnectedComponents.KosarajuInternal (idxOf_reverse_add)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open ThreeDimensionalMatching (ThreeDimensionalMatchingFeasible)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory

/-! ### Realizing margins by lists of rankings -/

private def sign (v : List ℕ) (a b : ℕ) : ℤ := if v.idxOf a < v.idxOf b then 1 else -1

private def margin (E : List (List ℕ)) (a b : ℕ) : ℤ := (E.map (sign · a b)).sum

private theorem flip_sign {m a b : ℕ} {v : List ℕ} (hv : IsVote m v)
    (ha : a < m) (hne : a ≠ b) : sign v b a = -sign v a b := by
  have h : v.idxOf a ≠ v.idxOf b := fun e =>
    hne ((List.idxOf_inj (hv.mem_iff.mpr (List.mem_range.mpr ha))).mp e)
  unfold sign
  split_ifs <;> omega

private theorem margin_eq_sum {m : ℕ} {E : List (List ℕ)} (hv : ∀ v ∈ E, IsVote m v)
    {a b : Fin m} (hne : a ≠ b) :
    margin E a b = ∑ i, (pairVotes (profile m E) a b i : ℤ) := by
  have e : margin E a b = ∑ i : Fin E.length, sign (E.get i) a b := by
    rw [← List.sum_ofFn]
    change _ = (List.ofFn ((fun z => sign z a b) ∘ E.get)).sum
    rw [← List.map_ofFn, List.ofFn_get]
    rfl
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  have ha : a.val ∈ E.get i := (hv _ (List.get_mem E i)).mem_iff.mpr (List.mem_range.mpr a.isLt)
  have hd : (E.get i).idxOf a.val ≠ (E.get i).idxOf b.val := fun e =>
    hne (Fin.ext ((List.idxOf_inj ha).mp e))
  unfold sign pairVotes profile voteOrder
  simp only [List.get_eq_getElem, Fin.getElem_fin] at hd ⊢
  split_ifs <;> first | rfl | omega

private def front (l : List ℕ) (x y : ℕ) := x :: y :: l.filter (fun z => z != x && z != y)

private theorem front_vote {m x y : ℕ} (hx : x < m) (hy : y < m) (hne : x ≠ y) :
    IsVote m (front (List.range m) x y) := by
  have nd : (front (List.range m) x y).Nodup := by
    simp [front, hne, List.nodup_range.filter]
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro z
  simp [front]
  omega

private def block (l : List ℕ) (x y w : ℕ) : List (List ℕ) :=
  if x = y then [] else (List.replicate w [front l x y, (front l y x).reverse]).flatten

private def emit (l : List ℕ) (w : ℕ → ℕ → ℕ) :=
  l.flatMap fun x => l.flatMap fun y => block l x y (w x y)

private theorem valid_emit (m : ℕ) (w : ℕ → ℕ → ℕ) :
    ∀ v ∈ emit (List.range m) w, IsVote m v := by
  intro v hv
  obtain ⟨x, hx, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨y, hy, hv⟩ := List.mem_flatMap.mp hv
  rw [block] at hv
  split at hv
  · simp at hv
  next h =>
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hv
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvl
    rcases hvl with rfl | rfl
    · exact front_vote (List.mem_range.mp hx) (List.mem_range.mp hy) h
    · exact (List.reverse_perm _).trans (front_vote (List.mem_range.mp hy) (List.mem_range.mp hx)
        (Ne.symm h))

private theorem block_margin {m a b x y : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b)
    (hx : x < m) (hy : y < m) (w : ℕ) :
    margin (block (List.range m) x y w) a b =
      (if x = a ∧ y = b then 2 * (w : ℤ) else 0) - (if x = b ∧ y = a then 2 * (w : ℤ) else 0) := by
  rw [block]
  split
  · simp only [margin, List.map_nil, List.sum_nil]; split_ifs <;> omega
  next h =>
    let l := List.range m
    have e : sign (front l y x).reverse a b = -sign (front l y x) a b := by
      have hv := front_vote hy hx (Ne.symm h)
      have nd := hv.nodup_iff.mpr List.nodup_range
      have ma := hv.mem_iff.mpr (List.mem_range.mpr ha)
      have mb := hv.mem_iff.mpr (List.mem_range.mpr hb)
      have inj : (front l y x).idxOf a ≠ (front l y x).idxOf b := fun e =>
        hne ((List.idxOf_inj ma).mp e)
      have h₁ := idxOf_reverse_add nd ma
      have h₂ := idxOf_reverse_add nd mb
      unfold l at *
      unfold sign
      split_ifs <;> omega
    have ef : front l y x = y :: x :: l.filter (fun z => z != x && z != y) := by
      simp only [front, Bool.and_comm]
    have p : sign (front l x y) a b + sign (front l y x).reverse a b =
        (if x = a ∧ y = b then 2 else 0) - (if x = b ∧ y = a then 2 else 0) := by
      rw [e, ef]
      simp only [sign, front, List.idxOf_cons, beq_iff_eq]
      split_ifs <;> omega
    change margin (List.replicate w [front l x y, (front l y x).reverse]).flatten a b = _
    simp only [margin, List.map_flatten, List.map_replicate, List.sum_flatten, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, p, List.sum_replicate, nsmul_eq_mul]
    split_ifs <;> ring

private theorem margin_each (n a b : ℕ) (f : ℕ → List (List ℕ)) :
    margin ((List.range n).flatMap f) a b = ∑ i ∈ Finset.range n, margin (f i) a b := by
  induction n with
  | zero => simp [margin]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ← ih]
    simp [margin]

private theorem margin_emit {m a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b)
    (w : ℕ → ℕ → ℕ) : margin (emit (List.range m) w) a b = 2 * ((w a b : ℤ) - w b a) := by
  simp only [emit, margin_each]
  have e (x : ℕ) (hx : x ∈ Finset.range m) :
      ∑ y ∈ Finset.range m, margin (block (List.range m) x y (w x y)) a b =
      (if x = a then 2 * (w x b : ℤ) else 0) - (if x = b then 2 * (w x a : ℤ) else 0) := by
    rw [Finset.sum_congr rfl (fun y hy => block_margin ha hb hne (Finset.mem_range.mp hx)
      (Finset.mem_range.mp hy) (w x y))]
    simp [Finset.sum_sub_distrib, ite_and, Finset.sum_ite_irrel, ha, hb]
  rw [Finset.sum_congr rfl e]
  simp [Finset.sum_sub_distrib, ha, hb, mul_sub]

private def result (α : ℚ) (d : ℤ) : ℚ := if 0 < d then 1 else if d < 0 then 0 else α

private def swing (u v : List ℕ) (a b : ℕ) := sign u a b + sign v a b

private def points (α : ℚ) (w : ℕ → ℕ → ℕ) (u v : List ℕ) (a b : ℕ) :=
  if a = b then (0 : ℚ) else result α (2 * ((w a b : ℤ) - w b a) + swing u v a b)

private theorem score (α : ℚ) (w : ℕ → ℕ → ℕ) {m : ℕ} {u v : List ℕ} (hu : IsVote m u)
    (hv : IsVote m v) (a : Fin m) :
    copelandScore α (profile m (emit (List.range m) w ++ [u, v])) a =
      ∑ b ∈ Finset.range m, points α w u v a b := by
  classical
  let E := emit (List.range m) w ++ [u, v]
  have hE : ∀ z ∈ E, IsVote m z := by
    simp only [E, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨valid_emit m w, hu, hv⟩
  have maj (x y : Fin m) (h : x ≠ y) : MajorityPrefers (profile m E) x y ↔
      0 < 2 * ((w x y : ℤ) - w y x) + swing u v x y := by
    rw [← majority_pairVotes_eq_one_iff]
    change Int.sign (∑ i, (pairVotes (profile m E) x y i : ℤ)) = 1 ↔ _
    rw [Int.sign_eq_one_iff_pos, ← margin_eq_sum hE h]
    have e := margin_emit x.isLt y.isLt (fun e => h (Fin.ext e)) w
    simp only [E, margin, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, swing] at e ⊢
    rw [e]
  rw [← Fin.sum_univ_eq_sum_range, copelandScore, ← Finset.sum_boole, ← Finset.sum_boole,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a = b
  · subst b; simp [points]
  have hn : a.val ≠ b.val := fun e => h (Fin.ext e)
  have f : swing u v b a = -swing u v a b := by
    rw [swing, swing, flip_sign hu a.isLt hn, flip_sign hv a.isLt hn]; omega
  unfold E at maj
  simp only [ne_eq, Ne.symm h, not_false_eq_true, true_and, maj a b h, maj b a (Ne.symm h), f,
    points, hn, ite_false, result]
  split_ifs <;> first | omega | ring

/-! ### A two-level network for three-dimensional matching -/

private abbrev Inst := ThreeDimensionalMatching.ThreeDimensionalMatchingInstance
private abbrev Good := ThreeDimensionalMatching.WellFormed
private def pref (i : Inst) := 3 * i.1 + i.2.length
private def count (i : Inst) := pref i + 1
private def entry (i : Inst) (a : ℕ) := i.2.getD (a - 3 * i.1) (0, 0, 0)
private def gate (i : Inst) (a : ℕ) := decide (3 * i.1 ≤ a ∧ a < pref i)
private def arc (i : Inst) (a b : ℕ) :=
  (decide (a < i.1) && gate i b && decide ((entry i b).1 = a)) ||
  (gate i a && decide (i.1 ≤ b ∧ b < 3 * i.1) &&
    (decide (i.1 + (entry i a).2.1 = b) || decide (2 * i.1 + (entry i a).2.2 = b)))

private theorem arc_iff (i : Inst) (a b : ℕ) : arc i a b = true ↔
    (a < i.1 ∧ (3 * i.1 ≤ b ∧ b < pref i) ∧ (entry i b).1 = a) ∨
    ((3 * i.1 ≤ a ∧ a < pref i) ∧ (i.1 ≤ b ∧ b < 3 * i.1) ∧
      (i.1 + (entry i a).2.1 = b ∨ 2 * i.1 + (entry i a).2.2 = b)) := by
  simp [arc, gate, and_assoc]

private theorem asymmetric {i : Inst} {a b : ℕ} (h : arc i a b) : arc i b a = false := by
  rw [Bool.eq_false_iff, ne_eq, arc_iff]
  rw [arc_iff] at h
  omega

private def gain (α : ℚ) := if 1 / 2 < α then α else 1 - α
private def loss (α : ℚ) := if 1 / 2 < α then 1 - α else α

private def active (α : ℚ) (i : Inst) (u v : List ℕ) (a b : ℕ) : Prop :=
  arc i a b ∧ (if 1 / 2 < α then swing u v a b = -2 else swing u v a b < 2)

-- One copy of a pair of ballots gives margin two. At high tie values, an arc starts
-- with the tail winning and can become tied. At low values it starts tied in the
-- baseline calculation and the head can win instead.
private def mainWeight (α : ℚ) (i : Inst) (a b : ℕ) : ℕ :=
  if arc i a b then (if 1 / 2 < α then 1 else 0)
  else if arc i b a then (if 1 / 2 < α then 0 else 1)
  else if a < b then 2 else 0

-- Code a loss, tie and win by 0, 1 and 2 respectively. The diagonal contributes zero.
private def base (α : ℚ) (i : Inst) (a b : ℕ) : ℕ :=
  if arc i a b then (if 1 / 2 < α then 2 else 1)
  else if arc i b a then (if 1 / 2 < α then 0 else 1)
  else if a < b then 2 else 0

private def value (α : ℚ) (c : ℕ) : ℚ := if c = 2 then 1 else if c = 1 then α else 0

private theorem swing_bounds (u v : List ℕ) (a b : ℕ) :
    -2 ≤ swing u v a b ∧ swing u v a b ≤ 2 := by
  unfold swing sign
  split_ifs <;> omega

private theorem swing_flip {u v : List ℕ} {m : ℕ} (hu : IsVote m u) (hv : IsVote m v)
    {a b : ℕ} (ha : a < m) (hne : a ≠ b) : swing u v b a = -swing u v a b := by
  rw [swing, swing, flip_sign hu ha hne, flip_sign hv ha hne]; omega

open Classical in
private theorem main_points (α : ℚ) (i : Inst) {u v : List ℕ} {m : ℕ}
    (hu : IsVote m u) (hv : IsVote m v) {a b : ℕ} (ha : a < m) :
    points α (mainWeight α i) u v a b = value α (base α i a b) +
      gain α * (if active α i u v b a then 1 else 0) -
      loss α * (if active α i u v a b then 1 else 0) := by
  by_cases e : a = b
  · subst b
    have h : arc i a a = false := by rw [Bool.eq_false_iff, ne_eq, arc_iff]; omega
    simp [h, points, active, value, base]
  have bounds := swing_bounds u v a b
  have flip := swing_flip hu hv ha e
  by_cases hab : arc i a b
  · have hba := asymmetric hab
    by_cases h : 1 / 2 < α <;>
      simp only [points, e, mainWeight, hab, hba, result, value, base, active, h, gain, loss,
        ite_true, ite_false, Bool.false_eq_true, false_and, true_and] <;>
      split_ifs <;> first | contradiction | omega | ring
  by_cases hba : arc i b a
  · have hfalse := asymmetric hba
    by_cases h : 1 / 2 < α <;>
      simp only [points, e, mainWeight, hfalse, hba, result, value, base, active, h, gain, loss,
        ite_true, ite_false, Bool.false_eq_true, false_and, true_and, flip] <;>
      split_ifs <;> first | contradiction | omega | ring
  simp only [points, e, mainWeight, Bool.eq_false_iff.mpr hab, Bool.eq_false_iff.mpr hba,
    result, value, base, active, Bool.false_eq_true, false_and, ite_false]
  split_ifs <;> first | contradiction | omega | ring

-- Eight calibration opponents implement the allowed slack in the score of each candidate.
private def quota (α : ℚ) (i : Inst) (a : ℕ) : ℕ × ℕ :=
  if a = pref i then (3, 3)
  else if a < i.1 then (if 1 / 2 < α then (4, 2) else (3, 4))
  else if a < 3 * i.1 then (if 1 / 2 < α then (3, 2) else (2, 4))
  else if 2 * loss α < gain α then (if 1 / 2 < α then (5, 0) else (2, 6))
  else (3, 3)

private def slack (α : ℚ) (i : Inst) (a : ℕ) : ℚ :=
  if a = pref i then 0 else if a < i.1 then -loss α else if a < 3 * i.1 then gain α
  else max 0 (gain α - 2 * loss α)

private theorem quota_spec (α : ℚ) (i : Inst) (a : ℕ) :
    (quota α i a).1 + (quota α i a).2 ≤ 8 ∧
    ((quota α i a).1 : ℚ) + α * (quota α i a).2 = 3 + 3 * α - slack α i a := by
  unfold quota slack
  rw [max_def]
  by_cases h : 1 / 2 < α <;> simp only [gain, loss, h, ite_true, ite_false] <;>
    split_ifs <;> norm_num <;> linarith

private def slots (c : ℕ × ℕ) (j : ℕ) : ℕ :=
  if j < c.1 then 2 else if j < c.1 + c.2 then 1 else 0

-- The first two blocks complement every baseline to 1 + α. Remaining opponents
-- outside the quota block are padding, defeated by every real candidate.
private def extra (α : ℚ) (i : Inst) (a j : ℕ) : ℕ :=
  if j < count i then (if base α i a j = 2 then 0 else 2)
  else if j < count i + count i then (if base α i a (j - count i) = 1 then 0 else 1)
  else if j < count i + count i + 8 then slots (quota α i a) (j - (count i + count i))
  else 2

private def weight (α : ℚ) (i : Inst) (a b : ℕ) : ℕ :=
  if a < count i then
    if b < count i then mainWeight α i a b
    else if extra α i a (b - count i) = 2 then 2
    else if extra α i a (b - count i) = 1 then (if a = pref i then 0 else 1) else 0
  else if b < count i then
    if extra α i b (a - count i) = 2 then 0
    else if extra α i b (a - count i) = 1 then (if b = pref i then 1 else 0) else 2
  else 0

private def pad (k : ℕ) (i : Inst) := k * (count i + 8)
private def dummies (k : ℕ) (i : Inst) := count i + count i + 8 + pad k i
private def size (k : ℕ) (i : Inst) := count i + dummies k i
private def election (α : ℚ) (k : ℕ) (i : Inst) : BordaManipulationInstance :=
  (size k i, emit (List.range (size k i)) (weight α i), pref i)

private def target (α : ℚ) (k : ℕ) (i : Inst) : ℚ :=
  count i * (1 + α) + (3 + 3 * α) + pad k i

private theorem slots_sum (α : ℚ) (c : ℕ × ℕ) (hc : c.1 + c.2 ≤ 8) :
    ∑ j ∈ Finset.range 8, value α (slots c j) = (c.1 : ℚ) + α * c.2 := by
  have h (j : ℕ) : value α (slots c j) =
      (if j < c.1 then (1 : ℚ) else 0) + α *
      ((if j < c.1 + c.2 then 1 else 0) - (if j < c.1 then 1 else 0)) := by
    unfold slots
    split_ifs <;> first | omega | simp [value]
  have e (r : ℕ) (hr : r ≤ 8) : ∑ j ∈ Finset.range 8, (if j < r then (1 : ℚ) else 0) = r := by
    rw [Finset.sum_boole, show (Finset.range 8).filter (· < r) = Finset.range r by
      ext j; simp; omega, Finset.card_range]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    e _ hc, e _ (show c.1 ≤ 8 by omega), Nat.cast_add]
  ring

private theorem baseline (α : ℚ) (k : ℕ) (i : Inst) (a : ℕ) :
    (∑ b ∈ Finset.range (count i), value α (base α i a b)) +
    (∑ j ∈ Finset.range (dummies k i), value α (extra α i a j)) =
      target α k i - slack α i a := by
  have e (b : ℕ) (hb : b ∈ Finset.range (count i)) :
      value α (base α i a b) + value α (extra α i a b) +
        value α (extra α i a (count i + b)) = 1 + α := by
    have h := Finset.mem_range.mp hb
    simp only [extra, h, ite_true, not_lt_of_ge (Nat.le_add_right (count i) b), ite_false,
      Nat.add_lt_add_iff_left, Nat.add_sub_cancel_left]
    unfold value
    split_ifs <;> first | contradiction | omega | ring
  have q (j : ℕ) (hj : j ∈ Finset.range 8) :
      value α (extra α i a (count i + count i + j)) = value α (slots (quota α i a) j) := by
    have h := Finset.mem_range.mp hj
    rw [extra, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  have t (j : ℕ) : value α (extra α i a (count i + count i + 8 + j)) = 1 := by
    rw [extra, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  have s := Finset.sum_congr rfl e
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
  rw [dummies, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_congr rfl q, slots_sum α _ (quota_spec α i a).1, (quota_spec α i a).2]
  simp only [t, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, target]
  linarith

private def Best (i : Inst) (u v : List ℕ) (a b : ℕ) :=
  swing u v a b = if a = pref i then 2 else -2

private theorem extra_points {α : ℚ} (h₀ : 0 < α) (h₁ : α < 1) (i : Inst) (u v : List ℕ)
    {a : ℕ} (ha : a < count i) (j : ℕ) :
    let x := points α (weight α i) u v a (count i + j)
    let y := value α (extra α i a j)
    (a = pref i → x ≤ y) ∧ (a ≠ pref i → y ≤ x) ∧ (Best i u v a (count i + j) → x = y) := by
  have h := swing_bounds u v a (count i + j)
  have hb : ¬count i + j < count i := by omega
  have hn : a ≠ count i + j := by omega
  simp only [points, hn, ite_false, weight, ha, hb, ite_true, Nat.add_sub_cancel_left,
    value, Best]
  generalize extra α i a j = c
  by_cases h₂ : c = 2
  · simp only [h₂, ite_true, result]
    split_ifs <;> first | omega | simp
  by_cases h₃ : c = 1
  · subst c
    have hs : swing u v a (count i + j) = -2 ∨ swing u v a (count i + j) = 0 ∨
        swing u v a (count i + j) = 2 := by unfold swing sign; split_ifs <;> omega
    rcases hs with hs | hs | hs <;> rw [hs] <;> by_cases hp : a = pref i <;>
      norm_num [hp, result] <;> linarith
  simp only [h₂, h₃, ite_false, result]
  split_ifs <;> first | omega | simp

open Classical in
private noncomputable def neighbors (i : Inst) (p : ℕ → Prop) := (Finset.range (count i)).filter p

private theorem neighbors_mem {i : Inst} {p : ℕ → Prop} {b : ℕ} :
    b ∈ neighbors i p ↔ b < count i ∧ p b := by simp [neighbors]

private noncomputable def net (α : ℚ) (i : Inst) (f : ℕ → ℕ → Prop) (a : ℕ) : ℚ :=
  gain α * (neighbors i (f · a)).card - loss α * (neighbors i (f a)).card

private def total (α : ℚ) (k : ℕ) (i : Inst) (u v : List ℕ) (a : ℕ) :=
  ∑ b ∈ Finset.range (size k i), points α (weight α i) u v a b

private theorem control {α : ℚ} (h₀ : 0 < α) (h₁ : α < 1) (k : ℕ) (i : Inst)
    {u v : List ℕ} (hu : IsVote (size k i) u) (hv : IsVote (size k i) v) {a : ℕ}
    (ha : a < count i) :
    let x := total α k i u v a
    let y := target α k i - slack α i a + net α i (active α i u v) a
    (a = pref i → x ≤ y) ∧ (a ≠ pref i → y ≤ x) ∧
      ((∀ j < dummies k i, Best i u v a (count i + j)) → x = y) := by
  classical
  have E (b : ℕ) (hb : b ∈ Finset.range (count i)) :
      points α (weight α i) u v a b = value α (base α i a b) +
        gain α * (if active α i u v b a then 1 else 0) -
        loss α * (if active α i u v a b then 1 else 0) := by
    have ham : a < size k i := by unfold size; omega
    rw [← main_points α i hu hv ham]
    simp [points, weight, ha, Finset.mem_range.mp hb]
  have e := Finset.sum_congr rfl E
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at e
  have eq : target α k i - slack α i a + net α i (active α i u v) a =
      (∑ b ∈ Finset.range (count i), points α (weight α i) u v a b) +
        ∑ j ∈ Finset.range (dummies k i), value α (extra α i a j) := by
    rw [e, ← baseline]
    unfold net neighbors
    ring
  dsimp only
  rw [eq, total, size, Finset.sum_range_add]
  exact ⟨fun h => add_le_add_right (Finset.sum_le_sum fun j _ =>
      (extra_points h₀ h₁ i u v ha j).1 h) _,
    fun h => add_le_add_right (Finset.sum_le_sum fun j _ =>
      (extra_points h₀ h₁ i u v ha j).2.1 h) _,
    fun h => congrArg (_ + ·) (Finset.sum_congr rfl fun j hj =>
      (extra_points h₀ h₁ i u v ha j).2.2 (h j (Finset.mem_range.mp hj)))⟩

private theorem pref_net (α : ℚ) (i : Inst) (u v : List ℕ) :
    net α i (active α i u v) (pref i) = 0 := by
  have h (a : ℕ) : ¬ active α i u v (pref i) a ∧ ¬ active α i u v a (pref i) := by
    simp only [active, arc_iff, pref]
    omega
  simp [net, neighbors, fun a => (h a).1, fun a => (h a).2]

private theorem dummy_bound {α : ℚ} (h₀ : 0 < α) (h₁ : α < 1) {k : ℕ}
    (hk : 2 ≤ (1 - α) * k) (i : Inst) {u v : List ℕ} {a : ℕ} (ha : count i ≤ a)
    (h : ∀ b, count i ≤ b → b < size k i → a ≠ b → swing u v a b = 0) :
    total α k i u v a ≤ target α k i := by
  rw [total, size, Finset.sum_range_add]
  calc
    _ ≤ (∑ _b ∈ Finset.range (count i), (1 : ℚ)) + ∑ _j ∈ Finset.range (dummies k i), α := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro b _
        unfold points result
        split_ifs <;> linarith
      · apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hb : count i ≤ count i + j := by omega
        by_cases he : a = count i + j
        · simp [points, he, h₀.le]
        have e := h _ hb (by unfold size; omega) he
        simp [points, weight, he, not_lt.mpr ha, not_lt.mpr hb, e, result]
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, target, dummies, pad]
      push_cast
      have h₂ := mul_le_mul_of_nonneg_right hk (show (0 : ℚ) ≤ count i + 8 by positivity)
      nlinarith [mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg (α := ℚ) (count i))]

/-! ### Extracting a matching -/

private theorem rates {α : ℚ} (h₀ : 0 < α) (h₁ : α < 1) (hα : α ≠ 1 / 2) :
    0 < loss α ∧ loss α < gain α := by
  unfold loss gain
  rcases lt_or_gt_of_ne hα with h | h <;> split <;> constructor <;> linarith

private def fits (α : ℚ) (i : Inst) (f : ℕ → ℕ → Prop) :=
  ∀ a < pref i, net α i f a ≤ slack α i a

private theorem from_winner {α : ℚ} (h₀ : 0 < α) (h₁ : α < 1) {k : ℕ} {i : Inst}
    {u v : List ℕ} (hu : IsVote (size k i) u) (hv : IsVote (size k i) v)
    (hw : IsCopelandWinner α (size k i) ((election α k i).2.1 ++ [u, v]) (pref i)) :
    fits α i (active α i u v) := by
  have hp : pref i < count i := Nat.lt_succ_self _
  have hpm : pref i < size k i := by unfold size; omega
  intro a ha
  change IsCopelandWinner α (size k i) (emit (List.range (size k i)) (weight α i) ++ [u, v])
    (pref i) at hw
  have h := hw ⟨pref i, hpm⟩ ⟨a, ha.trans hpm⟩ rfl
  rw [score α (weight α i) hu hv, score α (weight α i) hu hv] at h
  change total α k i u v a ≤ total α k i u v (pref i) at h
  have e := (control h₀ h₁ k i hu hv hp).1 rfl
  rw [pref_net, slack, ite_eq_left rfl] at e
  linarith [(control h₀ h₁ k i hu hv (ha.trans hp)).2.1 ha.ne]

private def node (i : Inst) (r : Fin i.2.length) := 3 * i.1 + r.val

private theorem entry_node (i : Inst) (r : Fin i.2.length) : entry i (node i r) = i.2.get r := by
  simp [entry, node]

private theorem node_bounds (i : Inst) (r : Fin i.2.length) :
    3 * i.1 ≤ node i r ∧ node i r < pref i := by unfold node pref; omega

private theorem as_node {i : Inst} {a : ℕ} (h : 3 * i.1 ≤ a ∧ a < pref i) :
    ∃ r, a = node i r := by
  unfold pref at h
  exact ⟨⟨a - 3 * i.1, by omega⟩, by unfold node; simp; omega⟩

private theorem source {α : ℚ} {i : Inst} {f : ℕ → ℕ → Prop}
    (hl : 0 < loss α) (hg : loss α < gain α) (hf : ∀ a b, f a b → arc i a b)
    (h : fits α i f) (x : Fin i.1) :
    ∃ r : Fin i.2.length, f x (node i r) ∧ (i.2.get r).1 = x.val := by
  have hx : x.val < pref i := by unfold pref; omega
  have e := h _ hx
  rw [net, slack, ite_eq_right hx.ne, ite_eq_left x.isLt] at e
  have hp : 0 < (neighbors i (f x)).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at e
    linarith [mul_nonneg (hl.trans hg).le
      (Nat.cast_nonneg (α := ℚ) (neighbors i (f · x)).card)]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hp
  have hxb := (neighbors_mem.mp hb).2
  rcases (arc_iff i x b).mp (hf _ _ hxb) with ⟨_, hgate, he⟩ | hbad
  · obtain ⟨r, rfl⟩ := as_node hgate
    exact ⟨r, hxb, (entry_node i r) ▸ he⟩
  · omega

private theorem branch {α : ℚ} {i : Inst} {f : ℕ → ℕ → Prop}
    (hl : 0 < loss α) (hg : loss α < gain α) (hf : ∀ a b, f a b → arc i a b)
    (h : fits α i f) {x : Fin i.1} {r : Fin i.2.length} (hr : f x (node i r)) :
    f (node i r) (i.1 + (i.2.get r).2.1) ∧ f (node i r) (2 * i.1 + (i.2.get r).2.2) := by
  obtain ⟨hlo, hhi⟩ := node_bounds i r
  have e := h _ hhi
  rw [net, slack, ite_eq_right hhi.ne, ite_eq_right (by omega), ite_eq_right (by omega)] at e
  have hp : 0 < (neighbors i (f · (node i r))).card :=
    Finset.card_pos.mpr ⟨x, neighbors_mem.mpr ⟨by unfold count pref; omega, hr⟩⟩
  have hn : 1 < (neighbors i (f (node i r))).card := by
    by_contra! hn
    have hin : (1 : ℚ) ≤ (neighbors i (f · (node i r))).card := by exact_mod_cast hp
    have hout : ((neighbors i (f (node i r))).card : ℚ) ≤ 1 := by exact_mod_cast hn
    rcases max_choice 0 (gain α - 2 * loss α) with he | he <;>
      linarith [mul_le_mul_of_nonneg_left hin (hl.trans hg).le,
        mul_le_mul_of_nonneg_left hout hl.le]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn
  have opts {c : ℕ} (hc : c ∈ neighbors i (f (node i r))) :
      c = i.1 + (i.2.get r).2.1 ∨ c = 2 * i.1 + (i.2.get r).2.2 := by
    have hc' := (arc_iff _ _ _).mp (hf _ _ (neighbors_mem.mp hc).2)
    rw [entry_node] at hc'
    omega
  have fa := (neighbors_mem.mp ha).2
  have fb := (neighbors_mem.mp hb).2
  rcases opts ha with rfl | rfl <;> rcases opts hb with rfl | rfl <;> tauto

private theorem capacity {α : ℚ} {i : Inst} {f : ℕ → ℕ → Prop}
    (hg : 0 < gain α) (hf : ∀ a b, f a b → arc i a b) (h : fits α i f)
    {a b y : ℕ} (hy : i.1 ≤ y ∧ y < 3 * i.1) (ha : f a y) (hb : f b y) : a = b := by
  have hyp : y < pref i := by unfold pref; omega
  have e := h _ hyp
  have hem : neighbors i (f y) = ∅ := by
    ext j
    simp only [neighbors_mem, Finset.notMem_empty, iff_false]
    intro hj
    have := (arc_iff _ _ _).mp (hf _ _ hj.2)
    omega
  rw [net, hem, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, slack, ite_eq_right hyp.ne,
    ite_eq_right (by omega), ite_eq_left hy.2] at e
  have le : (neighbors i (f · y)).card ≤ 1 := by
    have le' : ((neighbors i (f · y)).card : ℚ) ≤ 1 := by
      apply le_of_mul_le_mul_left _ hg
      simpa using e
    exact_mod_cast le'
  have mem {c : ℕ} (hc : f c y) : c ∈ neighbors i (f · y) := by
    have := (arc_iff _ _ _).mp (hf _ _ hc)
    exact neighbors_mem.mpr ⟨by unfold count; omega, hc⟩
  exact Finset.card_le_one.mp le a (mem ha) b (mem hb)

private theorem matching {α : ℚ} {i : Inst} (hi : Good i) {f : ℕ → ℕ → Prop}
    (hl : 0 < loss α) (hg : loss α < gain α) (hf : ∀ a b, f a b → arc i a b)
    (h : fits α i f) : ThreeDimensionalMatchingFeasible i := by
  choose r hr hx using source hl hg hf h
  have inj : Function.Injective r := fun a b e => Fin.ext (by rw [← hx a, e, hx b])
  let y (x : Fin i.1) : Fin i.1 := ⟨(i.2.get (r x)).2.1, (hi _ (List.get_mem _ _)).2.1⟩
  let z (x : Fin i.1) : Fin i.1 := ⟨(i.2.get (r x)).2.2, (hi _ (List.get_mem _ _)).2.2⟩
  have hy (x : Fin i.1) : f (node i (r x)) (i.1 + (y x).val) := (branch hl hg hf h (hr x)).1
  have hz (x : Fin i.1) : f (node i (r x)) (2 * i.1 + (z x).val) := (branch hl hg hf h (hr x)).2
  have hn {a b : Fin i.1} (e : node i (r a) = node i (r b)) : a = b :=
    inj (Fin.ext (Nat.add_left_cancel e))
  have iy : Function.Injective y := by
    intro a b e
    exact hn (capacity (hl.trans hg) hf h (by omega) (hy a) (by rw [e]; exact hy b))
  have iz : Function.Injective z := by
    intro a b e
    exact hn (capacity (hl.trans hg) hf h (by omega) (hz a) (by rw [e]; exact hz b))
  apply threeDMFeasible_of_finset i.1 i.2 hi (Finset.univ.image r)
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  · exact fun x => ⟨r x, Finset.mem_image_of_mem _ (Finset.mem_univ x), hx x⟩
  · intro b
    obtain ⟨x, rfl⟩ := Finite.surjective_of_injective iy b
    exact ⟨r x, Finset.mem_image_of_mem _ (Finset.mem_univ x), rfl⟩
  · intro b
    obtain ⟨x, rfl⟩ := Finite.surjective_of_injective iz b
    exact ⟨r x, Finset.mem_image_of_mem _ (Finset.mem_univ x), rfl⟩

/-! ### Building the two rankings from a matching -/

private theorem ranking (m : ℕ) (rank : ℕ → ℕ) :
    ∃ v, IsVote m v ∧ ∀ a < m, ∀ b < m, rank a ≠ rank b →
      sign v a b = if rank a < rank b then 1 else -1 := by
  let le (x y : ℕ) := decide (rank x ≤ rank y)
  let v := (List.range m).mergeSort le
  have hv : IsVote m v := List.mergeSort_perm _ _
  have hs : v.Pairwise (fun x y => rank x ≤ rank y) := by
    have h : v.Pairwise (fun x y => le x y = true) := List.pairwise_mergeSort (le := le)
      (fun _ _ _ h g => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true g)))
      (by intro x y; simpa [le] using le_total (rank x) (rank y)) _
    simpa [le] using h
  have ordered {a b : ℕ} (ha : a < m) (hb : b < m) (h : v.idxOf a < v.idxOf b) :
      rank a ≤ rank b := by
    have ma := hv.mem_iff.mpr (List.mem_range.mpr ha)
    have mb := hv.mem_iff.mpr (List.mem_range.mpr hb)
    have e := List.pairwise_iff_getElem.mp hs _ _ (List.idxOf_lt_length_of_mem ma)
      (List.idxOf_lt_length_of_mem mb) h
    rwa [List.getElem_idxOf, List.getElem_idxOf] at e
  refine ⟨v, hv, fun a ha b hb h => ?_⟩
  have hn : v.idxOf a ≠ v.idxOf b := fun e => h (congrArg rank
    ((List.idxOf_inj (hv.mem_iff.mpr (List.mem_range.mpr ha))).mp e))
  have h₁ := ordered ha hb
  have h₂ := ordered hb ha
  unfold sign
  split_ifs <;> omega

-- At high tie values the selected gates sit between the sinks and sources, while
-- the idle gates move from first to last. At low values exchange the roles.
open Classical in
private noncomputable def tier (α : ℚ) (i : Inst) (s : ℕ → Prop) (rev : Bool) (a : ℕ) : ℕ :=
  if 1 / 2 < α then
    if a < i.1 then 3 else if a < 3 * i.1 then 1 else if s a then 2 else if rev then 4 else 0
  else if a < i.1 then 1 else if a < 3 * i.1 then 3 else if s a then (if rev then 0 else 4) else 2

private noncomputable def orderKey (α : ℚ) (k : ℕ) (i : Inst) (s : ℕ → Prop) (rev : Bool)
    (a : ℕ) :=
  if a = pref i then 0 else if a < count i then size k i + 2 + tier α i s rev a
  else if rev then size k i - a + 1 else a + 1

private def used (i : Inst) (s : ℕ → Prop) (a b : ℕ) :=
  arc i a b ∧ (if a < i.1 then s b else s a)

private theorem ballots (α : ℚ) (k : ℕ) (i : Inst) (s : ℕ → Prop) :
    ∃ u v, IsVote (size k i) u ∧ IsVote (size k i) v ∧ active α i u v = used i s ∧
      (∀ a < count i, ∀ j < dummies k i, Best i u v a (count i + j)) ∧
      (∀ a, count i ≤ a → a < size k i → ∀ b, count i ≤ b → b < size k i → a ≠ b →
        swing u v a b = 0) := by
  classical
  obtain ⟨u, hu, h⟩ := ranking (size k i) (orderKey α k i s false)
  obtain ⟨v, hv, g⟩ := ranking (size k i) (orderKey α k i s true)
  have hm : pref i < size k i := by unfold size count; omega
  have onArc {a b : ℕ} (ha : a < pref i) (hb : b < pref i)
      (h₁ : tier α i s false a ≠ tier α i s false b)
      (h₂ : tier α i s true a ≠ tier α i s true b) :
      swing u v a b = (if tier α i s false a < tier α i s false b then 1 else -1) +
        (if tier α i s true a < tier α i s true b then 1 else -1) := by
    have e (rev : Bool) (x : ℕ) (hx : x < pref i) : orderKey α k i s rev x =
        size k i + 2 + tier α i s rev x := by
      simp [orderKey, hx.ne, count, hx.trans (Nat.lt_succ_self _)]
    rw [swing, h a (ha.trans hm) b (hb.trans hm) (by rw [e _ _ ha, e _ _ hb]; omega),
      g a (ha.trans hm) b (hb.trans hm) (by rw [e _ _ ha, e _ _ hb]; omega)]
    simp only [e _ _ ha, e _ _ hb, Nat.add_lt_add_iff_left]
  refine ⟨u, v, hu, hv, ?_, ?_, ?_⟩
  · funext a b
    apply propext
    unfold active used
    refine and_congr_right fun he => ?_
    have hp : 3 * i.1 ≤ pref i := by unfold pref; omega
    rcases (arc_iff _ _ _).mp he with ⟨hx, hgate, _⟩ | ⟨hgate, hy, _⟩
    · have ha : a < pref i := by omega
      have hb := hgate.2
      specialize onArc ha hb
      by_cases hh : 1 / 2 < α <;> by_cases hs : s b <;>
        simp only [tier, hh, hs, hx, show ¬b < i.1 by omega, show ¬b < 3 * i.1 by omega,
          ite_false, ite_true, Bool.false_eq_true] at onArc ⊢ <;>
        rw [onArc (by decide) (by decide)] <;> decide
    · have ha := hgate.2
      have hb : b < pref i := by omega
      specialize onArc ha hb
      by_cases hh : 1 / 2 < α <;> by_cases hs : s a <;>
        simp only [tier, hh, hs, show ¬a < i.1 by omega, show ¬a < 3 * i.1 by omega,
          show ¬b < i.1 by omega, hy.2, ite_false, ite_true, Bool.false_eq_true] at onArc ⊢ <;>
        rw [onArc (by decide) (by decide)] <;> decide
  · intro a ha j hj
    have hb : count i + j < size k i := by unfold size; omega
    have hpa : a < size k i := by omega
    have hp : pref i < count i := Nat.lt_succ_self _
    have e := h a hpa (count i + j) hb
    have f := g a hpa (count i + j) hb
    simp only [orderKey, ha, show count i + j ≠ pref i by omega,
      show ¬count i + j < count i by omega, ite_true, ite_false, Bool.false_eq_true] at e f
    unfold Best swing
    split_ifs at e f ⊢ <;> omega
  · intro a ha hma b hb hmb hn
    have hp : pref i < count i := Nat.lt_succ_self _
    have e := h a hma b hmb
    have f := g a hma b hmb
    simp only [orderKey, show a ≠ pref i by omega, show b ≠ pref i by omega, not_lt.mpr ha,
      not_lt.mpr hb, ite_false, ite_true, Bool.false_eq_true] at e f
    unfold swing
    split_ifs at e f <;> omega

private theorem coordinate {i : Inst} {M : Finset (Fin i.2.length)} (hm : M.card = i.1)
    (c : ℕ × ℕ × ℕ → ℕ) (hc : ∀ r, c (i.2.get r) < i.1)
    (cov : ∀ x : Fin i.1, ∃ r ∈ M, c (i.2.get r) = x.val) :
    Set.InjOn (fun r => c (i.2.get r)) M := by
  apply Finset.injOn_of_card_image_eq
  have e : M.image (fun r => c (i.2.get r)) = Finset.range i.1 := by
    ext x
    rw [Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨r, _, h⟩ => h ▸ hc r, fun hx => cov ⟨x, hx⟩⟩
  rw [e, Finset.card_range, hm]

private theorem selection {α : ℚ} (hl : 0 < loss α) (hg : 0 < gain α) {i : Inst}
    (hi : Good i) (h : ThreeDimensionalMatchingFeasible i) : ∃ s, fits α i (used i s) := by
  classical
  obtain ⟨l, sub, _, hx, hy, hz⟩ := h
  -- Choose one index per first coordinate. Repeated copies of a triple in the input
  -- must not activate more than one gate for the same chosen triple.
  have pick (x : Fin i.1) : ∃ r : Fin i.2.length, i.2.get r ∈ l ∧ (i.2.get r).1 = x.val := by
    obtain ⟨t, ⟨ht, he⟩, _⟩ := hx x x.isLt
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp (sub.subset ht)
    exact ⟨r, ht, he⟩
  choose pickRow rowMem rowX using pick
  let M := Finset.univ.image pickRow
  have hm : M.card = i.1 := by
    have inj : Function.Injective pickRow := fun a b e => Fin.ext (by rw [← rowX a, e, rowX b])
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  have cov (c : ℕ × ℕ × ℕ → ℕ) (hc : ∀ a < i.1, ∃! t ∈ l, c t = a) (x : Fin i.1) :
      ∃ r ∈ M, c (i.2.get r) = x.val := by
    obtain ⟨t, ⟨ht, he⟩, _⟩ := hc x x.isLt
    let a : Fin i.1 := ⟨t.1, (hi _ (sub.subset ht)).1⟩
    have eq : i.2.get (pickRow a) = t :=
      (hx a a.isLt).unique ⟨rowMem a, rowX a⟩ ⟨ht, rfl⟩
    exact ⟨pickRow a, Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [eq, he]⟩
  have iy := coordinate (i := i) hm (fun t => t.2.1) (fun r => (hi _ (List.get_mem _ r)).2.1)
    (cov _ hy)
  have iz := coordinate (i := i) hm (fun t => t.2.2) (fun r => (hi _ (List.get_mem _ r)).2.2)
    (cov _ hz)
  let s (b : ℕ) := ∃ r ∈ M, b = node i r
  have hp : 3 * i.1 ≤ pref i := by unfold pref; omega
  have bounds (r : Fin i.2.length) :
      (i.2.get r).2.1 < i.1 ∧ (i.2.get r).2.2 < i.1 := (hi _ (List.get_mem _ r)).2
  refine ⟨s, fun a ha => ?_⟩
  rw [slack, ite_eq_right ha.ne, net]
  by_cases hxa : a < i.1
  · rw [ite_eq_left hxa]
    have noIn : neighbors i (used i s · a) = ∅ := by
      ext j; simp only [neighbors_mem, used, arc_iff, Finset.notMem_empty, iff_false]; omega
    obtain ⟨r, hr, he⟩ := cov Prod.fst hx ⟨a, hxa⟩
    have hn := node_bounds i r
    have out : (1 : ℚ) ≤ (neighbors i (used i s a)).card := by
      have pos : 0 < (neighbors i (used i s a)).card := by
        refine Finset.card_pos.mpr ⟨node i r, neighbors_mem.mpr ⟨by unfold count; omega, ?_⟩⟩
        rw [used, ite_eq_left hxa, arc_iff, entry_node]
        exact ⟨.inl ⟨hxa, hn, he⟩, r, hr, rfl⟩
      exact_mod_cast pos
    rw [noIn, Finset.card_empty, Nat.cast_zero]
    linarith [mul_le_mul_of_nonneg_left out hl.le]
  rw [ite_eq_right hxa]
  by_cases hya : a < 3 * i.1
  · rw [ite_eq_left hya]
    have unique {b : ℕ} (hb : b ∈ neighbors i (used i s · a)) :
        ∃ r ∈ M, b = node i r ∧ (i.1 + (i.2.get r).2.1 = a ∨ 2 * i.1 + (i.2.get r).2.2 = a) := by
      obtain ⟨_, he, hs⟩ := neighbors_mem.mp hb
      rw [arc_iff] at he
      rw [ite_eq_right (show ¬b < i.1 by omega)] at hs
      obtain ⟨r, hr, rfl⟩ := hs
      rw [entry_node] at he
      exact ⟨r, hr, rfl, by omega⟩
    have hin : (neighbors i (used i s · a)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro b hb c hc
      obtain ⟨r, hr, rfl, er⟩ := unique hb
      obtain ⟨t, ht, rfl, et⟩ := unique hc
      have br := bounds r
      have bt := bounds t
      have e : r = t := by
        by_cases hlt : a < 2 * i.1
        · exact iy hr ht (by dsimp only; omega)
        · exact iz hr ht (by dsimp only; omega)
      rw [e]
    have le : ((neighbors i (used i s · a)).card : ℚ) ≤ 1 := by exact_mod_cast hin
    linarith [mul_le_mul_of_nonneg_left le hg.le,
      mul_nonneg hl.le (Nat.cast_nonneg (α := ℚ) (neighbors i (used i s a)).card)]
  rw [ite_eq_right hya]
  obtain ⟨r, rfl⟩ := as_node ⟨by omega, ha⟩
  have incoming {b : ℕ} (hb : b ∈ neighbors i (used i s · (node i r))) :
      s (node i r) ∧ (entry i (node i r)).1 = b := by
    obtain ⟨_, he, hs⟩ := neighbors_mem.mp hb
    rw [arc_iff] at he
    rw [ite_eq_left (show b < i.1 by omega)] at hs
    exact ⟨hs, by omega⟩
  by_cases hs : s (node i r)
  · have hin : (neighbors i (used i s · (node i r))).card ≤ 1 :=
      Finset.card_le_one.mpr fun _ hb _ hc => (incoming hb).2.symm.trans (incoming hc).2
    have br := bounds r
    have hout : 1 < (neighbors i (used i s (node i r))).card := by
      refine Finset.one_lt_card.mpr ⟨i.1 + (i.2.get r).2.1, ?_, 2 * i.1 + (i.2.get r).2.2,
        ?_, by omega⟩ <;> rw [neighbors_mem, used, arc_iff, entry_node, ite_eq_right hxa] <;>
        exact ⟨by unfold count; omega, by omega, hs⟩
    have le : ((neighbors i (used i s · (node i r))).card : ℚ) ≤ 1 := by exact_mod_cast hin
    have ge : (2 : ℚ) ≤ (neighbors i (used i s (node i r))).card := by exact_mod_cast hout
    apply le_max_of_le_right
    linarith [mul_le_mul_of_nonneg_left le hg.le, mul_le_mul_of_nonneg_left ge hl.le]
  · have hem : neighbors i (used i s · (node i r)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun _ hb => hs (incoming hb).1
    rw [hem, Finset.card_empty, Nat.cast_zero, mul_zero]
    apply le_max_of_le_left
    exact sub_le_self _ (by positivity)

private theorem feasible_iff {α : ℚ} (h₀ : 0 < α) (h₁ : α < 1) (hα : α ≠ 1 / 2)
    {k : ℕ} (hk : 2 ≤ (1 - α) * k) {i : Inst} (hi : Good i) :
    CopelandManipulationFeasible α (election α k i) ↔ ThreeDimensionalMatchingFeasible i := by
  obtain ⟨hl, hg⟩ := rates h₀ h₁ hα
  constructor
  · rintro ⟨u, v, hu, hv, hw⟩
    exact matching hi hl hg (fun _ _ he => he.1) (from_winner h₀ h₁ (k := k) (i := i) hu hv hw)
  intro hm
  obtain ⟨s, hs⟩ := selection hl (hl.trans hg) hi hm
  obtain ⟨u, v, hu, hv, he, top, ties⟩ := ballots α k i s
  refine ⟨u, v, hu, hv, ?_⟩
  change IsCopelandWinner α (size k i) (emit (List.range (size k i)) (weight α i) ++ [u, v])
    (pref i)
  intro a b ha
  rw [score α (weight α i) hu hv, score α (weight α i) hu hv]
  change total α k i u v b ≤ total α k i u v a
  have hp : pref i < count i := Nat.lt_succ_self _
  rw [ha, (control h₀ h₁ k i hu hv hp).2.2 (top _ hp), pref_net, slack, ite_eq_left rfl,
    sub_zero, add_zero]
  by_cases hb : b.val < count i
  · rw [(control h₀ h₁ k i hu hv hb).2.2 (top _ hb)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h | h
    · rw [he]
      linarith [hs _ h]
    · rw [h, pref_net, slack, ite_eq_left rfl, sub_zero, add_zero]
  exact dummy_bound h₀ h₁ hk i (le_of_not_gt hb) (ties _ (le_of_not_gt hb) b.isLt)

/-! ### Polynomial time on the bitstring encoding -/

open FrameLoop (firstFrame polyFirstFrame firstFrame_delimit)

-- Append a default before projecting the first frame, so even an out-of-bounds lookup
-- has a nonempty list to read from.
private theorem rawGetD {B : Type} [BitstringEncoding B] (d : B) :
    PolyRaw (fun p : List B × ℕ => p.1.getD p.2 d) := by
  obtain ⟨F, hF, e⟩ := PolyRaw.dropTakeOne.append (PolyRaw.const [d])
  refine ⟨firstFrame ∘ F, hF.comp polyFirstFrame, ?_⟩
  rintro ⟨l, j⟩
  rw [Function.comp_apply, e]
  change firstFrame (bitEncode ((l.drop j).take 1 ++ [d])) = bitEncode (l.getD j d)
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop j <;> simp only [List.take, List.nil_append, List.cons_append, List.head?_nil,
    List.head?_cons, Option.getD_none, Option.getD_some, PolyRaw.encode_cons, firstFrame_delimit]

private theorem rawReverse : PolyRaw (List.reverse : List ℕ → List ℕ) := by
  have lookup : PolyRaw (fun p : List ℕ × ℕ => p.1.getD (p.1.length - 1 - p.2) 0) :=
    (PolyRaw.fst.pair (((PolyRaw.fst.comp PolyRaw.length).natSub (PolyRaw.const 1)).natSub
      PolyRaw.snd)).comp (rawGetD 0)
  refine (PolyRaw.listMap (f := fun l j => l.getD (l.length - 1 - j) 0)
    PolyRaw.rangeLength lookup).congr fun l => ?_
  apply List.ext_getElem (by simp)
  intro j hj _
  have hj' : j < l.length := by simpa using hj
  rw [List.getElem_map, List.getElem_range, List.getElem_reverse, List.getD_eq_getElem _ _
    (by omega)]

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {x y : A → ℕ} {f g : A → B} {i : A → Inst}

private theorem ifLt (hx : PolyRaw x) (hy : PolyRaw y) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun z => if x z < y z then f z else g z) := by
  simpa only [decide_eq_true_eq] using ((hx.pair hy).comp PolyRaw.natLt).ite hf hg

private theorem ifEq (hx : PolyRaw x) (hy : PolyRaw y) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun z => if x z = y z then f z else g z) := by
  simpa only [decide_eq_true_eq] using ((hx.pair hy).comp PolyRaw.natEq).ite hf hg

private theorem rawFilter {l : A → List ℕ} {p : A × ℕ → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).filter fun b => p (a, b)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p (a, b) then [b] else []) hl
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p (a, b) <;> simp [h, ih]

private theorem between {l r : A → ℕ} (hl : PolyRaw l) (hx : PolyRaw x) (hr : PolyRaw r) :
    PolyRaw (fun z => decide (l z ≤ x z ∧ x z < r z)) := by
  refine (ifLt hx hl (PolyRaw.const false) ((hx.pair hr).comp PolyRaw.natLt)).congr fun a => ?_
  split <;> simp_all [not_lt, not_le_of_gt]

private theorem polyPref (hi : PolyRaw i) : PolyRaw (fun z => pref (i z)) :=
  ((PolyRaw.const 3).natMul (hi.comp PolyRaw.fst)).natAdd
    ((hi.comp PolyRaw.snd).comp PolyRaw.length)

private theorem polyCount (hi : PolyRaw i) : PolyRaw (fun z => count (i z)) :=
  (polyPref hi).natAdd (PolyRaw.const 1)

private theorem polyArc (hi : PolyRaw i) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun z => arc (i z) (x z) (y z)) := by
  have q := hi.comp PolyRaw.fst
  have n := (PolyRaw.const 3).natMul q
  have get {a : A → ℕ} (ha : PolyRaw a) : PolyRaw (fun z => entry (i z) (a z)) :=
    ((hi.comp PolyRaw.snd).pair (ha.natSub n)).comp (rawGetD (0, 0, 0))
  have left := PolyRaw.boolOp Bool.and ((hx.pair q).comp PolyRaw.natLt)
    (between n hy (polyPref hi))
  have right := PolyRaw.boolOp Bool.and (between n hx (polyPref hi)) (between q hy n)
  have yz := (get hx).comp PolyRaw.snd
  have b := q.natAdd (yz.comp PolyRaw.fst)
  have c := ((PolyRaw.const 2).natMul q).natAdd (yz.comp PolyRaw.snd)
  exact PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.and left ((((get hy).comp PolyRaw.fst).pair hx).comp PolyRaw.natEq))
    (PolyRaw.boolOp Bool.and right (PolyRaw.boolOp Bool.or ((b.pair hy).comp PolyRaw.natEq)
      ((c.pair hy).comp PolyRaw.natEq)))

private theorem polyBase (α : ℚ) (hi : PolyRaw i) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun z => base α (i z) (x z) (y z)) :=
  (polyArc hi hx hy).ite (PolyRaw.const (if 1 / 2 < α then 2 else 1))
    ((polyArc hi hy hx).ite (PolyRaw.const (if 1 / 2 < α then 0 else 1))
      (ifLt hx hy (PolyRaw.const 2) (PolyRaw.const 0)))

private theorem polyQuota (α : ℚ) (hi : PolyRaw i) (hx : PolyRaw x) :
    PolyRaw (fun z => quota α (i z) (x z)) := by
  have q := hi.comp PolyRaw.fst
  exact ifEq hx (polyPref hi) (PolyRaw.const (3, 3)) (ifLt hx q
    (PolyRaw.const (if 1 / 2 < α then (4, 2) else (3, 4)))
    (ifLt hx ((PolyRaw.const 3).natMul q) (PolyRaw.const (if 1 / 2 < α then (3, 2) else (2, 4)))
      (PolyRaw.const (if 2 * loss α < gain α then (if 1 / 2 < α then (5, 0) else (2, 6))
        else (3, 3)))))

private theorem polyExtra (α : ℚ) (hi : PolyRaw i) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun z => extra α (i z) (x z) (y z)) := by
  have n := polyCount hi
  have m := n.natAdd n
  have j := hy.natSub m
  have c := polyQuota α hi hx
  have w := c.comp PolyRaw.fst
  have zero := PolyRaw.const (α := A) (0 : ℕ)
  have one := PolyRaw.const (α := A) (1 : ℕ)
  have two := PolyRaw.const (α := A) (2 : ℕ)
  exact ifLt hy n (ifEq (polyBase α hi hx hy) two zero two) (ifLt hy m
    (ifEq (polyBase α hi hx (hy.natSub n)) one zero one)
    (ifLt hy (m.natAdd (PolyRaw.const 8))
      (ifLt j w two (ifLt j (w.natAdd (c.comp PolyRaw.snd)) one zero)) two))

private theorem polyWeight (α : ℚ) (hi : PolyRaw i) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun z => weight α (i z) (x z) (y z)) := by
  have n := polyCount hi
  have p := polyPref hi
  have zero := PolyRaw.const (α := A) (0 : ℕ)
  have one := PolyRaw.const (α := A) (1 : ℕ)
  have two := PolyRaw.const (α := A) (2 : ℕ)
  have xy := polyExtra α hi hx (hy.natSub n)
  have yx := polyExtra α hi hy (hx.natSub n)
  have main : PolyRaw (fun z => mainWeight α (i z) (x z) (y z)) :=
    (polyArc hi hx hy).ite (PolyRaw.const (if 1 / 2 < α then 1 else 0))
      ((polyArc hi hy hx).ite (PolyRaw.const (if 1 / 2 < α then 0 else 1)) (ifLt hx hy two zero))
  exact ifLt hx n (ifLt hy n main (ifEq xy two two (ifEq xy one (ifEq hx p zero one) zero)))
    (ifLt hy n (ifEq yx two zero (ifEq yx one (ifEq hy p one zero) two)) zero)

private theorem polyFront {l : A → List ℕ} (hl : PolyRaw l) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun z => front (l z) (x z) (y z)) := by
  have ne {a : A → ℕ} (ha : PolyRaw a) : PolyRaw (fun p : A × ℕ => p.2 != a p.1) := by
    refine (ifEq PolyRaw.snd (PolyRaw.fst.comp ha) (PolyRaw.const false) (PolyRaw.const true)).congr
      fun p => ?_
    rw [Bool.eq_iff_iff, bne_iff_ne]
    split <;> simp_all
  exact hx.cons (hy.cons (rawFilter hl (PolyRaw.boolOp Bool.and (ne hx) (ne hy))))

private theorem polyBlock {l : A → List ℕ} {w : A → ℕ} (hl : PolyRaw l) (hx : PolyRaw x)
    (hy : PolyRaw y) (hw : PolyRaw w) (h : ∀ z, w z ≤ 2) :
    PolyRaw (fun z => block (l z) (x z) (y z) (w z)) := by
  have pair := (polyFront hl hx hy).cons ((polyFront hl hy hx).comp rawReverse).singleton
  refine (ifEq hx hy PolyRaw.nil (ifEq hw (PolyRaw.const 0) PolyRaw.nil
    (ifEq hw (PolyRaw.const 1) pair (pair.append pair)))).congr fun z => ?_
  have le := h z
  have choices : w z = 0 ∨ w z = 1 ∨ w z = 2 := by omega
  rcases choices with e | e | e <;> simp [block, e, List.replicate_succ]

private theorem polyElection (α : ℚ) (k : ℕ) (hi : PolyRaw i)
    (hr : PolyRaw (fun a => List.range (size k (i a)))) :
    PolyRaw (fun a => election α k (i a)) := by
  have n := polyCount hi
  have m := (n.natAdd n).natAdd (PolyRaw.const 8)
  have hs := n.natAdd (m.natAdd ((PolyRaw.const k).natMul (n.natAdd (PolyRaw.const 8))))
  refine hs.pair (PolyRaw.pair ?_ (polyPref hi))
  unfold emit
  refine PolyRaw.listFlatMap hr (PolyRaw.listFlatMap (PolyRaw.fst.comp hr) ?_)
  refine polyBlock (PolyRaw.fst.comp (PolyRaw.fst.comp hr)) (PolyRaw.fst.comp PolyRaw.snd)
    PolyRaw.snd (polyWeight α (PolyRaw.fst.comp (PolyRaw.fst.comp hi))
      (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd) ?_
  intro z
  unfold weight mainWeight
  split_ifs <;> decide

end

/-! ### Reading the unary graph and enumerating its triples -/

private abbrev Edges := List (ℕ × ℕ)
private abbrev GraphData := List Bool × Edges
private abbrev Tallies := List Bool × List (List Bool × List Bool)
private abbrev Triple := ℕ × ℕ × ℕ

-- A unary digit needs one extra layer of framing in a first endpoint. The three states
-- distinguish the vertex count, the first endpoint and the second endpoint.
private def frameStep : Option Bool → Bool → Option Bool × List Bool
  | some true, true => (some true, List.replicate 11 true ++ [false])
  | s, true => (s, List.replicate 5 true ++ [false])
  | some true, false => (some false, [true, false])
  | _, false => (some true, [false])

private def frameGraph := StreamScan.scan frameStep (fun _ => [])
private def tally (n : ℕ) := List.replicate n true
private def tallyEdge (e : ℕ × ℕ) := (tally e.1, tally e.2)

private theorem frameGraph_eq (n : ℕ) (es : Edges) :
    frameGraph none (encodeE n es) = bitEncode (tally n, es.map tallyEdge) := by
  have single (k : ℕ) (r : List Bool) (s : Option Bool) (hs : s ≠ some true) :
      frameGraph s (tally k ++ false :: r) =
        delimit (bitEncode (tally k)) ++ frameGraph (some true) r := by
    induction k with
    | zero => cases s with
      | none => rfl
      | some b => cases b <;> first | rfl | exact (hs rfl).elim
    | succ k ih =>
      rw [show tally (k + 1) = true :: tally k from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      cases s with
      | none => exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
      | some b =>
        cases b
        · exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
        · exact (hs rfl).elim
  have edge (u v : ℕ) (r : List Bool) :
      frameGraph (some true) (tally u ++ false :: (tally v ++ false :: r)) =
        delimit (bitEncode (tally u, tally v)) ++ frameGraph (some true) r := by
    rw [PolyRaw.encode_pair]
    induction u with
    | zero =>
      exact congrArg (fun l => [true, false] ++ l) (single v r (some false) (by decide))
    | succ u ih =>
      rw [show tally (u + 1) = true :: tally u from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      exact congrArg (fun l => (List.replicate 11 true ++ [false]) ++ l) ih
  rw [encodeE_eq, PolyRaw.encode_pair, ← show tally n = List.replicate n true from rfl,
    single n (edgeBits es) none (by decide)]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, PolyRaw.encode_cons, ← ih]
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact edge e.1 e.2 _

private def readGraph (x : Tallies) : GraphData :=
  (x.1, x.2.map fun p => (p.1.length, p.2.length))

private theorem poly_readGraph : PolyRaw readGraph := by
  refine PolyRaw.pair PolyRaw.fst (PolyRaw.listMap
    (f := fun _ (p : List Bool × List Bool) => (p.1.length, p.2.length)) PolyRaw.snd ?_)
  exact (PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)

private def partSize (g : GraphData) := (4 * g.1.length + 1) * g.2.length

private theorem poly_partSize : PolyRaw partSize :=
  (((PolyRaw.const 4).natMul (PolyRaw.fst.comp PolyRaw.length)).natAdd
    (PolyRaw.const 1)).natMul (PolyRaw.snd.comp PolyRaw.length)

private theorem poly_triples : PolyRaw (fun g : GraphData => colorTriples g.1.length g.2) := by
  have colors {f : ℕ → GraphData → List Triple} (h : ∀ c, PolyRaw (f c)) :=
    ((h 0).append (h 1)).append (h 2)
  have n : PolyRaw (fun g : GraphData => g.1.length) := PolyRaw.fst.comp PolyRaw.length
  have m : PolyRaw (fun g : GraphData => g.2.length) := PolyRaw.snd.comp PolyRaw.length
  have base : PolyRaw (fun g : GraphData × ℕ =>
      3 * g.1.1.length * g.1.2.length + g.2 * (g.1.1.length + 1)) :=
    (PolyRaw.fst.comp (((PolyRaw.const 3).natMul n).natMul m)).natAdd
      (PolyRaw.snd.natMul ((PolyRaw.fst.comp n).natAdd (PolyRaw.const 1)))
  have free (c : ℕ) : PolyRaw (fun g : GraphData => freeTriples g.1.length g.2.length c) := by
    unfold freeTriples
    refine PolyRaw.listMap (PolyRaw.snd.comp PolyRaw.rangeLength) ?_
    exact (base.natAdd (PolyRaw.const 2)).pair
      ((base.natAdd (PolyRaw.const c)).pair (base.natAdd (PolyRaw.fst.comp n)))
  let Grid := (GraphData × ℕ) × ℕ
  have graph : PolyRaw (fun p : Grid => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have v : PolyRaw (fun p : Grid => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have e : PolyRaw (fun p : Grid => p.2) := PolyRaw.snd
  have start := (graph.pair e).comp base
  have idx (c : ℕ) {j : Grid → ℕ} (hj : PolyRaw j) :=
    ((PolyRaw.const 3).natMul ((hj.natMul (graph.comp n)).natAdd v)).natAdd (PolyRaw.const c)
  have grid {f : GraphData → ℕ → ℕ → Triple}
      (hf : PolyRaw (fun p : Grid => f p.1.1 p.1.2 p.2)) :
      PolyRaw (fun g : GraphData => (List.range g.1.length).flatMap fun w =>
        (List.range g.2.length).map (f g w)) :=
    PolyRaw.listFlatMap (PolyRaw.fst.comp PolyRaw.rangeLength)
      (PolyRaw.listMap (f := fun p => f p.1 p.2)
        (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.rangeLength)) hf)
  have pass (c : ℕ) : PolyRaw (fun g : GraphData => passTriples g.1.length g.2.length c) := by
    unfold passTriples
    apply grid
    exact (idx c e).pair ((idx c e).pair (start.natAdd v))
  have absorb (c : ℕ) : PolyRaw (fun g : GraphData => absorbTriples g.1.length g.2.length c) := by
    unfold absorbTriples
    apply grid
    have next : PolyRaw (fun p : Grid => (p.2 + 1) % p.1.1.2.length) :=
      ((e.natAdd (PolyRaw.const 1)).pair (graph.comp m)).comp BinaryNatArith.natMod_raw
    exact (idx c e).pair ((idx c next).pair (idx c e))
  have port (c : ℕ) : PolyRaw (fun g : GraphData => portTriples g.1.length g.2 c) := by
    unfold portTriples
    apply grid
    have uv := ((graph.comp PolyRaw.snd).pair e).comp (rawGetD (0, 0))
    have a := uv.comp PolyRaw.fst
    have b := uv.comp PolyRaw.snd
    have lt {x : Grid → ℕ} (hx : PolyRaw x) := ifLt hx v (PolyRaw.const 1) (PolyRaw.const 0)
    have d := (start.natAdd (PolyRaw.const 3)).natAdd ((v.natSub (lt a)).natSub (lt b))
    have yz := (start.natAdd (PolyRaw.const c)).pair (idx c e)
    exact ifEq v a (start.pair yz) (ifEq v b ((start.natAdd (PolyRaw.const 1)).pair yz)
      (d.pair (d.pair (idx c e))))
  exact (((colors free).append (colors pass)).append (colors absorb)).append (colors port)

private theorem length_colorTriples (n : ℕ) (es : Edges) :
    (colorTriples n es).length = (9 * n + 3) * es.length := by
  have grid (f : ℕ → ℕ → Triple) :
      ((List.range n).flatMap fun a => (List.range es.length).map (f a)).length =
        n * es.length := by
    simp [List.length_flatMap]
  simp only [colorTriples, List.length_append, freeTriples, passTriples, absorbTriples,
    portTriples, grid, List.length_map, List.length_range]
  ring

private theorem triples_wf (n : ℕ) (es : Edges) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Good ((4 * n + 1) * es.length, colorTriples n es) := by
  let q := (4 * n + 1) * es.length
  let valid (t : Triple) := t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q
  have block (j : ℕ) (hj : j < es.length) :
      3 * n * es.length + j * (n + 1) + n < q := by
    have := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hj)
    unfold q
    nlinarith
  have body (j v c : ℕ) (hj : j < es.length) (hv : v < n) (hc : c < 3) :
      3 * (j * n + v) + c < q := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hj)
    unfold q
    nlinarith
  have free (c : ℕ) (hc : c < 3) : ∀ t ∈ freeTriples n es.length c, valid t := by
    simp only [freeTriples, List.forall_mem_map, List.mem_range, valid]
    intro j hj
    have := block j hj
    omega
  have pass (c : ℕ) (hc : c < 3) : ∀ t ∈ passTriples n es.length c, valid t := by
    simp only [passTriples, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, valid]
    intro v hv j hj
    have := block j hj
    have := body j v c hj hv hc
    omega
  have absorb (c : ℕ) (hc : c < 3) : ∀ t ∈ absorbTriples n es.length c, valid t := by
    simp only [absorbTriples, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, valid]
    intro v hv j hj
    have h := body j v c hj hv hc
    exact ⟨h, body _ v c (Nat.mod_lt _ (by omega)) hv hc, h⟩
  have port (c : ℕ) (hc : c < 3) : ∀ t ∈ portTriples n es c, valid t := by
    simp only [portTriples, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range]
    intro v hv j hj
    have hb := block j hj
    have hz := body j v c hj hv hc
    have hu := he _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj]
    split_ifs <;> dsimp only [valid, dummyRank] <;> first | omega | (split_ifs <;> omega)
  have allColors {f : ℕ → List Triple} (h : ∀ c, c < 3 → ∀ t ∈ f c, valid t) :
      ∀ t ∈ f 0 ++ f 1 ++ f 2, valid t := by
    rw [List.forall_mem_append, List.forall_mem_append]
    exact ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩
  change ∀ t ∈ colorTriples n es, valid t
  rw [colorTriples, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
  exact ⟨⟨⟨allColors free, allColors pass⟩, allColors absorb⟩, allColors port⟩

private def triples (g : GraphData) : Inst := (partSize g, colorTriples g.1.length g.2)

open Polynomial in
private theorem polyRange (k : ℕ) :
    PolyRaw (fun g : GraphData => List.range (size k (triples g))) := by
  have h : PolyRaw triples := poly_partSize.pair poly_triples
  have n := polyCount h
  have m := (n.natAdd n).natAdd (PolyRaw.const 8)
  let p : ℕ[X] := 3 * ((4 * X + 1) * X) + (9 * X + 3) * X + 1
  refine PolyRaw.range (n.natAdd (m.natAdd ((PolyRaw.const k).natMul (n.natAdd (PolyRaw.const 8)))))
    (p + (p + p + 8 + C k * (p + 8))) ?_
  intro g
  have h₁ : g.1.length ≤ (bitEncode g).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list g.1
    omega
  have h₂ : g.2.length ≤ (bitEncode g).length := by
    rw [PolyRaw.encode_prod, List.length_append]
    have := PolyRaw.length_le_encode_list g.2
    omega
  have le : count (triples g) ≤ p.eval (bitEncode g).length := by
    simp only [count, pref, triples, partSize, length_colorTriples, p, eval_add, eval_mul,
      eval_ofNat, eval_one, eval_X]
    gcongr
  simp only [size, dummies, pad, eval_add, eval_mul, eval_ofNat, eval_C]
  gcongr

-- Compose the unary graph reader, triple construction and ballot emitter.
-- Only their behavior on outputs of `reduceCol` matters, including its fixed no-instance.
private theorem on_graph {α : ℚ} (h₀ : 0 < α) (h₁ : α < 1) (hα : α ≠ 1 / 2)
    {k : ℕ} (hk : 2 ≤ (1 - α) * k) :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ (n : ℕ) (es : List (ℕ × ℕ)), 3 ≤ n → 1 ≤ es.length →
        (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
        col3Dec (encodeE n es) = copelandManipulationDec α (F (encodeE n es)) := by
  have ht : PolyRaw triples := poly_partSize.pair poly_triples
  obtain ⟨f, hf, enc⟩ := poly_readGraph.comp (polyElection α k ht (polyRange k))
  refine ⟨f ∘ frameGraph none, (StreamScan.polyScan frameStep (fun _ => []) none).comp hf, ?_⟩
  intro n es hn hm he
  have read : readGraph (tally n, es.map tallyEdge) = (tally n, es) := by
    simp [readGraph, List.map_map, Function.comp_def, tallyEdge, tally]
  let i := ((4 * n + 1) * es.length, colorTriples n es)
  have eq : triples (tally n, es) = i := by simp [triples, partSize, tally, i]
  have wf : WellFormed (election α k i) :=
    ⟨valid_emit _ _, by change pref i < size k i; unfold size count; omega⟩
  rw [Function.comp_apply, frameGraph_eq, enc, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [read, eq, copelandManipulationDec, bitDecode_bitEncode, decide_eq_true_eq, wf,
    true_and, feasible_iff h₀ h₁ hα hk (show Good i from triples_wf n es hn he)]
  rw [colorable_iff_threeDM n es hn hm he]
  exact and_iff_right fun e h => ⟨(he e h).1, (he e h).2.1⟩

/-- **SAT reduces to COPELAND^α MANIPULATION with two manipulators for every rational `α` with `0
< α < 1` and `α ≠ 1/2`.** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Faliszewski, Hemaspaandra and Schnoor (2008), Theorem 3.1
(Lemmas 3.2 and 3.3). -/
public theorem satDec_polyManyOneRed_copelandManipulation (α : ℚ) (h₀ : 0 < α) (h₁ : α < 1)
    (hα : α ≠ 1 / 2) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (copelandManipulationDec α) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (1 - α))
  have bound : 2 ≤ (1 - α) * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr h₁)).mp hk).le
  obtain ⟨f, hf, correct⟩ := on_graph h₀ h₁ hα bound
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    have h := colGood_colSt φ
    apply correct _ _ h.three_le
    · rw [List.length_reverse]
      exact List.length_pos_of_mem h.palette.1
    · simpa only [List.mem_reverse] using h.em_lt
  · unfold noCol
    exact correct _ _ (by decide) (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.CopelandManipulationTwoManipulators
