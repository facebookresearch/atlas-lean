/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the orientation of ordered scaffolds

Concrete assemblies on the scaffolds `Fin 4`, `Fin 3` and `ℕ` exercise every definition of
`Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation` directly, by evaluation or by
unfolding, with positive and negative cases: realizations of oriented, semi-oriented and
unoriented points, conflicting, semi-conflicting and non-conflicting pairs and assemblies,
non-conflicting realizations and their number, degrees with multiplicity in the order
multigraph, scaffolds of varying orientation, the walk in the scaffold assembly graph and
consistent orientations, the OOS objective and its solutions, the contracted order graph with
its components and the concatenation of realizations, the linear and circular genomes of the
reductions, and the encoded decision problems.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.OrderedScaffoldOrientation

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open Finset

/-! ### Assembly points and realizations -/

/-- The unoriented assembly point `(s₀, s₁)`. -/
abbrev pU : AssemblyPoint (Fin 4) := ⟨0, 1, none, none, by decide⟩

/-- The semi-oriented assembly point `(→s₁, s₂)`. -/
abbrev pS : AssemblyPoint (Fin 4) := ⟨1, 2, some true, none, by decide⟩

/-- The oriented assembly point `(→s₂, ←s₃)`. -/
abbrev pO : AssemblyPoint (Fin 4) := ⟨2, 3, some true, some false, by decide⟩

/-- The semi-oriented assembly point `(s₁, ←s₂)`. -/
abbrev pR : AssemblyPoint (Fin 4) := ⟨1, 2, none, some false, by decide⟩

example : realizations pU = univ := by decide
example : realizations pS = {(true, false), (true, true)} := by decide
example : (false, true) ∉ realizations pS := by decide
example : realizations pO = {(true, false)} := by decide
example : (true, true) ∉ realizations pO := by decide
example : (realizations pS).card = 2 := by decide

example : leftEnd pU (false, true) = (0, false) := rfl
example : rightEnd pU (false, true) = (1, false) := rfl
example : rightEnd pU (true, false) = (1, true) := rfl
example : leftEnd pO (true, false) = (2, true) := rfl

/-- Extremities as heads and tails: `(→s₂, ←s₃)` joins the heads of `s₂` and `s₃`. -/
example : (leftEnd pO (true, false), rightEnd pO (true, false)) = ((2, true), (3, true)) := rfl

example : OrientedConflict pU (true, false) pS (true, true) := by decide
example : ¬ OrientedConflict pU (true, true) pS (true, true) := by decide
example : OrientedConflict pS (true, false) pO (true, false) := by decide
example : ¬ OrientedConflict pS (true, true) pO (true, false) := by decide

/-- Each of the four ways of sharing an extremity is a conflict: two first scaffolds, a first and
a second scaffold, and two second scaffolds. -/
example : OrientedConflict pU (true, true) ⟨0, 2, some true, none, by decide⟩ (true, true) := by
  decide
example : OrientedConflict pS (true, true) pU (false, false) := by decide
example : OrientedConflict pS (true, true) ⟨0, 2, none, none, by decide⟩ (true, true) := by decide

/-! ### Conflict classes of pairs and assemblies -/

example : IsSemiConflictingPair pU pS := by decide
example : ¬ IsConflictingPair pU pS := by decide
example : ¬ IsNonConflictingPair pU pS := by decide
example : IsConflictingPair pR pO := by decide
example : ¬ IsSemiConflictingPair pR pO := by decide
example : IsNonConflictingPair pU pO := by decide
example : ¬ IsConflictingPair pU pO := by decide
example : ¬ IsSemiConflictingPair pU pO := by decide

/-- The assembly `{(s₀, s₁), (→s₁, s₂)}`. -/
abbrev A2 : Fin 2 → AssemblyPoint (Fin 4) := ![pU, pS]

/-- The assembly `{(s₀, s₁), (→s₂, ←s₃)}`. -/
abbrev Adisj : Fin 2 → AssemblyPoint (Fin 4) := ![pU, pO]

/-- The conflicting assembly `{(s₁, ←s₂), (→s₂, ←s₃)}`. -/
abbrev Aconf : Fin 2 → AssemblyPoint (Fin 4) := ![pR, pO]

example : IsSemiConflicting A2 := by decide
example : ¬ IsNonConflicting A2 := by decide
example : IsNonConflicting Adisj := by decide
example : ¬ IsSemiConflicting Adisj := by decide
example : ¬ IsNonConflicting Aconf := by decide
example : ¬ IsSemiConflicting Aconf := by decide

/-! ### Realizations of assemblies -/

/-- A non-conflicting realization of `A2`: `(→s₀, →s₁)` and `(→s₁, ←s₂)`. -/
abbrev q2 : Fin 2 → Bool × Bool := ![(true, true), (true, false)]

/-- A realization of `A2` whose two points share the head of `s₁`. -/
abbrev q2bad : Fin 2 → Bool × Bool := ![(true, false), (true, false)]

/-- A non-conflicting realization of `A2`: `(→s₀, →s₁)` and `(→s₁, →s₂)`. -/
abbrev q2' : Fin 2 → Bool × Bool := ![(true, true), (true, true)]

example : IsRealization A2 q2bad := by decide
example : ¬ IsRealization A2 ![(true, true), (false, false)] := by decide
example : IsNonConflictingRealization A2 q2 := by decide
example : IsNonConflictingRealization A2 q2' := by decide
example : ¬ IsNonConflictingRealization A2 q2bad := by decide
example : ¬ IsNonConflictingRealization Aconf ![(true, false), (true, false)] := by decide

example : Involves 1 pS := by decide
example : ¬ Involves 0 pS := by decide

/-- Three points at `s₀`: a branching order graph. -/
abbrev Astar : Fin 3 → AssemblyPoint (Fin 4) :=
  ![pU, ⟨0, 2, none, none, by decide⟩, ⟨0, 3, none, none, by decide⟩]

/-- Two points on the pair `{s₀, s₁}` and one on `{s₁, s₂}`: degree `3` at `s₁` with
multiplicity, `2` without. -/
abbrev Apar : Fin 3 → AssemblyPoint (Fin 4) := ![pU, ⟨0, 1, some true, none, by decide⟩, pS]

example : ogDegree Astar 0 = 3 := by decide
example : ogDegree Astar 1 = 1 := by decide
example : ogDegree Apar 1 = 3 := by decide
example : ¬ IsNonBranching Astar := by decide
example : ¬ IsNonBranching Apar := by decide
example : IsNonBranching A2 := by decide
example : ¬ ∃ q, IsNonConflictingRealization Apar q := by decide

example : scaffolds A2 = {0, 1, 2} := by decide
example : scaffolds Adisj = {0, 1, 2, 3} := by decide

example : orientationIn pS (true, false) 1 = some true := rfl
example : orientationIn pS (true, false) 2 = some false := rfl
example : orientationIn pS (true, false) 0 = none := rfl

example : IsVaryingScaffold A2 0 :=
  ⟨q2, ![(false, true), (true, false)], by decide, by decide, 0, by decide⟩
example : IsVaryingScaffold A2 2 := ⟨q2, q2', by decide, by decide, 1, by decide⟩
example : ¬ IsVaryingScaffold A2 1 := by decide
example : ¬ IsVaryingScaffold A2 3 := by decide
example : varyingScaffolds A2 = {0, 2} := by decide

/-- `A2` has the `2 ^ |{s₀, s₂}| = 4` non-conflicting realizations. -/
example : (univ.filter (IsNonConflictingRealization A2)).card = 4 := by decide

/-! ### The scaffold assembly graph and consistent orientations -/

example : partner A2 q2 (1, false) = some (0, true) := by decide
example : partner A2 q2 (1, true) = some (2, true) := by decide
example : partner A2 q2 (0, false) = none := by decide

example : departure A2 q2 (0, true) 0 = some (0, true) := rfl
example : departure A2 q2 (0, true) 1 = some (1, true) := by decide
example : departure A2 q2 (0, true) 2 = some (2, false) := by decide
example : departure A2 q2 (0, true) 3 = none := by decide
example : arrival A2 q2 (0, true) 0 = some (1, false) := by decide
example : arrival A2 q2 (0, true) 1 = some (2, true) := by decide
example : arrival A2 q2 (0, true) 2 = none := by decide

private theorem departure_q2_none : ∀ t, departure A2 q2 (0, true) (t + 3) = none
  | 0 => by decide
  | t + 1 => by
    rw [departure, departure_q2_none t]
    rfl

private theorem arrival_q2_none (t : ℕ) : arrival A2 q2 (0, true) (t + 2) = none := by
  rcases t with _ | t
  · decide
  · simp only [arrival, departure_q2_none t, Option.bind_none]

/-- The point `(→s₀, ←s₂)`. -/
abbrev o02 : AssemblyPoint (Fin 4) := ⟨0, 2, some true, some false, by decide⟩

/-- The point `(→s₀, →s₂)`. -/
abbrev o02' : AssemblyPoint (Fin 4) := ⟨0, 2, some true, some true, by decide⟩

example : IsConsistentOriented A2 q2 o02 (true, false) := ⟨1, by decide⟩

private theorem arrival_q2_ne (t : ℕ) : arrival A2 q2 (0, true) t ≠ some (2, false) := by
  rcases t with _ | _ | t
  · decide
  · decide
  · rw [arrival_q2_none]
    simp

example : ¬ IsConsistentOriented A2 q2 o02' (true, true) := fun ⟨t, ht⟩ => arrival_q2_ne t ht

example : IsConsistent A2 q2 o02 := ⟨(true, false), by decide, 1, by decide⟩
example : IsConsistent A2 q2 ⟨0, 2, none, none, by decide⟩ :=
  ⟨(true, false), by decide, 1, by decide⟩

private theorem cons_o02 : IsConsistent A2 q2 o02 := ⟨(true, false), by decide, 1, by decide⟩

private theorem not_cons_o02' : ¬ IsConsistent A2 q2 o02' := by
  rintro ⟨⟨_ | _, _ | _⟩, hb, t, ht⟩ <;> simp [realizations] at hb
  exact arrival_q2_ne t ht

example : ¬ IsConsistent A2 q2 o02' := not_cons_o02'

private theorem departure_q2'_none : ∀ t, departure A2 q2' (0, true) (t + 3) = none
  | 0 => by decide
  | t + 1 => by
    rw [departure, departure_q2'_none t]
    rfl

private theorem arrival_q2'_ne (t : ℕ) : arrival A2 q2' (0, true) t ≠ some (2, true) := by
  rcases t with _ | _ | _ | t
  · decide
  · decide
  · decide
  · simp only [arrival, departure_q2'_none t, Option.bind_none]
    simp

private theorem not_cons_o02_q2' : ¬ IsConsistent A2 q2' o02 := by
  rintro ⟨⟨_ | _, _ | _⟩, hb, t, ht⟩ <;> simp [realizations] at hb
  exact arrival_q2'_ne t ht

/-- The objective counts only the consistent point: weight `2` of `(→s₀, ←s₂)`, not the weight
`5` of `(→s₀, →s₂)`. -/
example : oosValue A2 ![o02, o02'] ![2, 5] q2 = 2 := by
  unfold oosValue
  simp [Fin.sum_univ_two, cons_o02, not_cons_o02']

example : oosValue A2 ![o02] ![2] q2' = 0 := by
  unfold oosValue
  simp [not_cons_o02_q2']

example : IsOOSSolution A2 ![o02] ![2] q2 := by
  refine ⟨by decide, fun q' _ => ?_⟩
  have hc : IsConsistent A2 q2 (![o02] 0) := cons_o02
  unfold oosValue
  rw [Fin.sum_univ_one, Fin.sum_univ_one, ite_eq_left hc]
  split <;> norm_num

example : ¬ IsOOSSolution A2 ![o02] ![2] q2bad := fun h => absurd h.1 (by decide)

example : ¬ IsOOSSolution A2 ![o02] ![2] q2' := by
  intro h
  have h1 := h.2 q2 (by decide)
  have hc : IsConsistent A2 q2 (![o02] 0) := cons_o02
  have hc' : ¬ IsConsistent A2 q2' (![o02] 0) := not_cons_o02_q2'
  unfold oosValue at h1
  rw [Fin.sum_univ_one, Fin.sum_univ_one, ite_eq_left hc, ite_eq_right hc'] at h1
  norm_num at h1

/-! ### Connected components of the order graph -/

/-- Two components: `{s₀, s₁}` and `{s₂, s₃}`. -/
abbrev Atwo : Fin 2 → AssemblyPoint (Fin 4) := ![pU, ⟨2, 3, none, none, by decide⟩]

example : (contractedOrderGraph A2).Adj 0 1 := by
  simp [contractedOrderGraph, SimpleGraph.fromRel_adj, Fin.exists_fin_two]
example : (contractedOrderGraph A2).Adj 1 0 := by
  simp [contractedOrderGraph, SimpleGraph.fromRel_adj, Fin.exists_fin_two]
example : ¬ (contractedOrderGraph A2).Adj 0 2 := by
  simp [contractedOrderGraph, SimpleGraph.fromRel_adj, Fin.exists_fin_two]

private theorem atwo_adj_lt {u v : Fin 4} (h : (contractedOrderGraph Atwo).Adj u v) :
    (u.val < 2 ↔ v.val < 2) := by
  simp only [contractedOrderGraph, SimpleGraph.fromRel_adj, Fin.exists_fin_two] at h
  revert h
  revert u v
  decide

private theorem atwo_not_reachable : ¬ (contractedOrderGraph Atwo).Reachable 0 2 := by
  rintro ⟨w⟩
  have key : ∀ {u v : Fin 4}, (contractedOrderGraph Atwo).Walk u v → (u.val < 2 ↔ v.val < 2) := by
    intro u v w
    induction w with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (atwo_adj_lt h).trans ih
  exact absurd ((key w).1 (by decide)) (by decide)

private theorem atwo_ne :
    (contractedOrderGraph Atwo).connectedComponentMk 2 ≠
      (contractedOrderGraph Atwo).connectedComponentMk 0 := fun h =>
  atwo_not_reachable (SimpleGraph.ConnectedComponent.exact h).symm

/-- Realizations of `Atwo`, one per component. -/
noncomputable abbrev Qtwo (c : (contractedOrderGraph Atwo).ConnectedComponent) :
    Fin 2 → Bool × Bool := by
  classical
  exact if c = (contractedOrderGraph Atwo).connectedComponentMk 0 then fun _ => (true, true)
    else fun _ => (false, false)

example : glue Atwo Qtwo 0 = (true, true) := by
  simp [glue, Qtwo]
example : glue Atwo Qtwo 1 = (false, false) := by
  have h : (contractedOrderGraph Atwo).connectedComponentMk (Atwo 1).fst ≠
      (contractedOrderGraph Atwo).connectedComponentMk 0 := atwo_ne
  simp only [glue, Qtwo, h, ↓reduceIte]

private theorem atwo_cons (q : Fin 2 → Bool × Bool) (hq : IsNonConflictingRealization Atwo q)
    (i : Fin 2) : IsConsistent Atwo q (Atwo i) := by
  refine ⟨q i, hq.1 i, 0, ?_⟩
  revert hq
  revert q
  fin_cases i <;> decide

example : componentValue Atwo Atwo ![3, 7] ((contractedOrderGraph Atwo).connectedComponentMk 0)
    ![(true, true), (true, true)] = 3 := by
  classical
  have hc : IsConsistent Atwo ![(true, true), (true, true)] (Atwo 0) :=
    atwo_cons _ (by decide) 0
  unfold componentValue
  rw [Finset.sum_eq_single (0 : Fin 2)]
  · rw [ite_eq_left hc]
    rfl
  · intro l hl hne
    rw [mem_filter] at hl
    fin_cases l
    · exact absurd rfl hne
    · exact absurd hl.2 atwo_ne
  · intro h0
    exact (h0 (by simp)).elim

example : componentValue Atwo Atwo ![3, 7] ((contractedOrderGraph Atwo).connectedComponentMk 2)
    ![(true, true), (true, true)] = 7 := by
  classical
  have hc : IsConsistent Atwo ![(true, true), (true, true)] (Atwo 1) :=
    atwo_cons _ (by decide) 1
  unfold componentValue
  rw [Finset.sum_eq_single (1 : Fin 2)]
  · rw [ite_eq_left hc]
    rfl
  · intro l hl hne
    rw [mem_filter] at hl
    fin_cases l
    · exact absurd hl.2 (Ne.symm atwo_ne)
    · exact absurd rfl hne
  · intro h1
    exact (h1 (by simp)).elim

/-! ### Linear and circular genomes -/

example : linearGenome 3 1 = ⟨1, 2, none, none, by decide⟩ := rfl
example : linearRealization 3 (fun x => decide (x = 2)) 1 = (false, true) := rfl
example : IsNonConflictingRealization (linearGenome 2) (linearRealization 2 fun x => x = 1) := by
  decide
example : ¬ IsNonConflictingRealization (linearGenome 2) ![(true, false), (true, true)] := by
  decide

example : circularGenome 0 0 = ⟨0, 1, none, none, by decide⟩ := by decide
example : circularGenome 0 1 = ⟨1, 2, none, none, by decide⟩ := by decide
example : circularGenome 0 2 = ⟨0, 2, none, none, by decide⟩ := by decide
example : circularRealization 0 ![true, false, false] 0 = (true, false) := by decide
example : circularRealization 0 ![true, false, false] 2 = (false, true) := by decide
example : IsNonConflictingRealization (circularGenome 0)
    (circularRealization 0 ![true, false, false]) := by
  decide
example : ¬ IsNonConflictingRealization (circularGenome 0) fun _ => (true, true) := by decide

/-- The single cut edge `s₀ — s₂`. -/
abbrev E1 : Fin 1 → {e : Fin 3 × Fin 3 // e.1 < e.2} := ![⟨(0, 2), by decide⟩]

example : cutPoints E1 0 = ⟨0, 2, some true, some false, by decide⟩ := rfl

example : IsConsistentOriented (circularGenome 0) (circularRealization 0 ![true, false, false])
    (cutPoints E1 0) (true, false) := ⟨1, by decide⟩

/-! ### Encoded decision problems -/

example : pU.map Fin.val Fin.val_strictMono = ⟨0, 1, none, none, by decide⟩ := rfl
example : pS.map Fin.val Fin.val_strictMono = ⟨1, 2, some true, none, by decide⟩ := rfl
example : pS.map Fin.val Fin.val_strictMono ≠ ⟨1, 2, none, some true, by decide⟩ := by decide

example : decodeOrientation 0 = some none := rfl
example : decodeOrientation 1 = some (some true) := rfl
example : decodeOrientation 2 = some (some false) := rfl
example : decodeOrientation 3 = none := rfl

example : decodePoint (0, 1, 1, 0) = some ⟨0, 1, some true, none, by decide⟩ := by decide
example : decodePoint (1, 0, 0, 0) = none := by decide
example : decodePoint (0, 1, 3, 0) = none := by decide

private theorem decide_true_of {p : Prop} (inst : Decidable p) (h : p) : @decide p inst = true :=
  @decide_eq_true p inst h

private theorem decide_false_of {p : Prop} (inst : Decidable p) (h : ¬ p) :
    @decide p inst = false :=
  @decide_eq_false p inst h

/-- The encoded instance: assembly `{(s₀, s₁)}`, constraint `(→s₀, ←s₁)` of weight `4`. -/
abbrev x1 (K : ℕ) : OOSInstance := ([(0, 1, 0, 0)], [((0, 1, 1, 2), 4)], K)

/-- The decoded assembly of `x1`. -/
abbrev As1 : List (AssemblyPoint ℕ) := [⟨0, 1, none, none, by decide⟩]

/-- The decoded constraints of `x1`. -/
abbrev Os1 : List (AssemblyPoint ℕ × ℕ) := [(⟨0, 1, some true, some false, by decide⟩, 4)]

example (K : ℕ) : decodeInstance (x1 K) = some (As1, Os1, K) := by
  simp [decodeInstance, decodePoint, decodeOrientation]
example : decodeInstance ([(0, 1, 0, 0)], [((1, 0, 1, 2), 4)], 1) = none := by
  simp [decodeInstance, decodePoint]

private theorem cons1 : IsConsistent (fun i : Fin As1.length => As1.get i) ![(true, false)]
    (Os1.get 0).1 := ⟨(true, false), by decide, 0, by decide⟩

private theorem accepts1 : OOSAccepts As1 Os1 4 := by
  refine ⟨by decide, by decide, ![(true, false)], by decide, ?_⟩
  have hall : ∀ l : Fin Os1.length,
      IsConsistent (fun i : Fin As1.length => As1.get i) ![(true, false)] (Os1.get l).1 := by
    intro l
    fin_cases l
    exact cons1
  unfold oosValue
  simp only [hall, ↓reduceIte]
  change ((4 : ℕ) : ℝ) ≤ ∑ l : Fin 1, ((Os1.get l).2 : ℝ)
  rw [Fin.sum_univ_one]
  norm_num

private theorem not_accepts1 : ¬ OOSAccepts As1 Os1 5 := by
  classical
  rintro ⟨-, -, q, -, hK⟩
  unfold oosValue at hK
  have hle : (∑ l : Fin Os1.length,
      if IsConsistent (fun i : Fin As1.length => As1.get i) q (Os1.get l).1 then
        ((Os1.get l).2 : ℝ) else 0) ≤ ∑ l : Fin Os1.length, ((Os1.get l).2 : ℝ) :=
    Finset.sum_le_sum fun l _ => by split <;> simp
  have h4 : (∑ l : Fin Os1.length, ((Os1.get l).2 : ℝ)) = 4 := by
    change (∑ l : Fin 1, ((Os1.get l).2 : ℝ)) = 4
    rw [Fin.sum_univ_one]
    norm_num
  have := hK.trans (hle.trans h4.le)
  norm_num at this

example : ¬ OOSAccepts (As1 ++ As1) [] 0 := fun h => absurd h.1 (by decide)

example : ¬ OOSAccepts As1 [(⟨0, 2, some true, some false, by decide⟩, 4)] 0 := by
  rintro ⟨-, h, -⟩
  have := (h _ (List.mem_singleton_self _)).2.1
  revert this
  decide

example : ¬ OOSAccepts As1 [(⟨0, 1, some true, some false, by decide⟩, 0)] 0 := by
  rintro ⟨-, h, -⟩
  exact absurd (h _ (List.mem_singleton_self _)).2.2 (by decide)

private theorem decode_x1 (K : ℕ) :
    MetaMathlibExt.BitstringEncoding.bitDecode (α := OOSInstance)
      (MetaMathlibExt.BitstringEncoding.bitEncode (x1 K)) = some (x1 K) :=
  MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _

private theorem decodeInstance_x1 (K : ℕ) : decodeInstance (x1 K) = some (As1, Os1, K) := by
  simp [decodeInstance, decodePoint, decodeOrientation]

example : oosDec (MetaMathlibExt.BitstringEncoding.bitEncode (x1 4)) = true := by
  unfold oosDec oosDecWith
  rw [decode_x1]
  simp only [decodeInstance_x1]
  exact decide_true_of _ ⟨trivial, accepts1⟩

example : oosDec (MetaMathlibExt.BitstringEncoding.bitEncode (x1 5)) = false := by
  unfold oosDec oosDecWith
  rw [decode_x1]
  simp only [decodeInstance_x1]
  exact decide_false_of _ fun h => not_accepts1 h.2

example : oosLinearDec (MetaMathlibExt.BitstringEncoding.bitEncode (x1 4)) = true := by
  unfold oosLinearDec oosDecWith
  rw [decode_x1]
  simp only [decodeInstance_x1]
  exact decide_true_of _ ⟨⟨1, rfl⟩, accepts1⟩

example : oosCircularDec (MetaMathlibExt.BitstringEncoding.bitEncode (x1 4)) = false := by
  unfold oosCircularDec oosDecWith
  rw [decode_x1]
  simp only [decodeInstance_x1]
  refine decide_false_of _ fun h => ?_
  obtain ⟨n, hn⟩ := h.1
  have := congrArg List.length hn
  simp at this

private theorem nonBranching1 : IsNonBranchingCOG Os1 := by
  intro s
  have hsub : (contractedOrderGraph fun l : Fin Os1.length => (Os1.get l).1).neighborSet s ⊆
      ({0, 1} : Set ℕ) := by
    intro t ht
    simp only [SimpleGraph.mem_neighborSet, contractedOrderGraph, SimpleGraph.fromRel_adj] at ht
    obtain ⟨-, ⟨l, -, h⟩ | ⟨l, h, -⟩⟩ := ht
    · fin_cases l
      simp at h
      simp [← h]
    · fin_cases l
      simp at h
      simp [← h]
  calc _ ≤ ({0, 1} : Set ℕ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = 2 := Set.ncard_pair (by decide)

example : noosDec (MetaMathlibExt.BitstringEncoding.bitEncode (x1 4)) = true := by
  unfold noosDec oosDecWith
  rw [decode_x1]
  simp only [decodeInstance_x1]
  exact decide_true_of _ ⟨nonBranching1, accepts1⟩

/-- Three constraints at scaffold `0`: a branching contracted order graph. -/
abbrev OsStar : List (AssemblyPoint ℕ × ℕ) :=
  [(⟨0, 1, none, none, by decide⟩, 1), (⟨0, 2, none, none, by decide⟩, 1),
    (⟨0, 3, none, none, by decide⟩, 1)]

private theorem not_nonBranching_star : ¬ IsNonBranchingCOG OsStar := by
  intro h
  have heq : (contractedOrderGraph fun l : Fin OsStar.length => (OsStar.get l).1).neighborSet 0 =
      ↑({1, 2, 3} : Finset ℕ) := by
    ext t
    simp only [SimpleGraph.mem_neighborSet, contractedOrderGraph, SimpleGraph.fromRel_adj,
      coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩⟩
      · fin_cases i <;> simp_all
      · fin_cases i <;> simp [OsStar] at h2
    · rintro (rfl | rfl | rfl)
      · exact ⟨by decide, Or.inl ⟨⟨0, by decide⟩, rfl, rfl⟩⟩
      · exact ⟨by decide, Or.inl ⟨⟨1, by decide⟩, rfl, rfl⟩⟩
      · exact ⟨by decide, Or.inl ⟨⟨2, by decide⟩, rfl, rfl⟩⟩
  have := h 0
  rw [heq, Set.ncard_coe_finset] at this
  exact absurd this (by decide)


example : ¬ IsNonBranchingCOG OsStar := not_nonBranching_star

example : noosDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (([], [((0, 1, 0, 0), 1), ((0, 2, 0, 0), 1), ((0, 3, 0, 0), 1)], 0) : OOSInstance)) =
      false := by
  unfold noosDec oosDecWith
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  have h : decodeInstance (([], [((0, 1, 0, 0), 1), ((0, 2, 0, 0), 1), ((0, 3, 0, 0), 1)], 0) :
      OOSInstance) = some ([], OsStar, 0) := by
    simp [decodeInstance, decodePoint, decodeOrientation]
  simp only [h]
  exact decide_false_of _ fun h => not_nonBranching_star h.1

/-- An encoded instance whose point `(0, 1, 5, 0)` has an invalid orientation code. -/
example : oosDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (([(0, 1, 5, 0)], [], 0) : OOSInstance)) = false := by
  unfold oosDec oosDecWith
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  have h : decodeInstance (([(0, 1, 5, 0)], [], 0) : OOSInstance) = none := by
    simp [decodeInstance, decodePoint, decodeOrientation]
  simp only [h]

/-- The assembly `{(0, 2)}`, which is not a linear genome `(0, 1), …, (n - 1, n)`. -/
abbrev As4 : List (AssemblyPoint ℕ) := [⟨0, 2, none, none, by decide⟩]

private theorem decodeInstance_x4 : decodeInstance (([(0, 2, 0, 0)], [], 0) : OOSInstance) =
    some (As4, [], 0) := by
  simp [decodeInstance, decodePoint, decodeOrientation]

private theorem accepts4 : OOSAccepts As4 [] 0 := by
  refine ⟨by decide, by simp, ![(true, true)], by decide, ?_⟩
  unfold oosValue
  simp

example : oosDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (([(0, 2, 0, 0)], [], 0) : OOSInstance)) = true := by
  unfold oosDec oosDecWith
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp only [decodeInstance_x4]
  exact decide_true_of _ ⟨trivial, accepts4⟩

example : oosLinearDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (([(0, 2, 0, 0)], [], 0) : OOSInstance)) = false := by
  unfold oosLinearDec oosDecWith
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp only [decodeInstance_x4]
  refine decide_false_of _ fun h => ?_
  obtain ⟨n, hn⟩ := h.1
  have hl := congrArg List.length hn
  simp only [List.length_cons, List.length_nil, List.length_ofFn] at hl
  subst hl
  exact absurd hn (by decide)

/-- The circular genome `(0, 1), (1, 2), (0, 2)` on three scaffolds. -/
abbrev As3 : List (AssemblyPoint ℕ) :=
  [⟨0, 1, none, none, by decide⟩, ⟨1, 2, none, none, by decide⟩, ⟨0, 2, none, none, by decide⟩]

/-- The cut constraint `(→0, ←2)` with weight `1`. -/
abbrev Os3 : List (AssemblyPoint ℕ × ℕ) := [(⟨0, 2, some true, some false, by decide⟩, 1)]

private theorem decodeInstance_x3 :
    decodeInstance (([(0, 1, 0, 0), (1, 2, 0, 0), (0, 2, 0, 0)], [((0, 2, 1, 2), 1)], 1) :
      OOSInstance) = some (As3, Os3, 1) := by
  simp [decodeInstance, decodePoint, decodeOrientation]

private theorem accepts3 : OOSAccepts As3 Os3 1 := by
  refine ⟨by decide, by decide, ![(true, false), (false, false), (false, true)], by decide, ?_⟩
  have hall : ∀ l : Fin Os3.length, IsConsistent (fun i : Fin As3.length => As3.get i)
      ![(true, false), (false, false), (false, true)] (Os3.get l).1 := by
    intro l
    fin_cases l
    exact ⟨(true, false), by decide, 1, by decide⟩
  unfold oosValue
  simp only [hall, ↓reduceIte]
  change ((1 : ℕ) : ℝ) ≤ ∑ l : Fin 1, ((Os3.get l).2 : ℝ)
  rw [Fin.sum_univ_one]
  norm_num

example : oosCircularDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (([(0, 1, 0, 0), (1, 2, 0, 0), (0, 2, 0, 0)], [((0, 2, 1, 2), 1)], 1) : OOSInstance)) =
      true := by
  unfold oosCircularDec oosDecWith
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp only [decodeInstance_x3]
  exact decide_true_of _ ⟨⟨0, by decide⟩, accepts3⟩

/-! ### Review additions -/

/-- Every realization of `(→s₁, s₂)` conflicts with some realization of `(s₀, s₁)`, but not every
pair of realizations conflicts, so the pair is not conflicting. -/
example : ¬ IsConflictingPair pS pU := by decide

/-- A conflicting pair (`(s₁, ←s₂)` with `(→s₂, ←s₃)`) beside a semi-conflicting one makes the
assembly neither non-conflicting nor semi-conflicting. -/
example : ¬ IsSemiConflicting ![pU, pR, pO] := by decide

/-- A solution is a non-conflicting realization: with weight `0` every realization reaches the
largest objective, and the conflicting `q2bad` is still no solution. -/
example : ¬ IsOOSSolution A2 ![o02] ![0] q2bad := fun h => absurd h.1 (by decide)

/-- The assembly `{(1, 2)}` rejects the constraint `(→s₀, ←s₂)`, whose first scaffold is not one
of its scaffolds. -/
example : ¬ OOSAccepts [⟨1, 2, none, none, by decide⟩]
    [(⟨0, 2, some true, some false, by decide⟩, 1)] 0 := by
  rintro ⟨-, h, -⟩
  exact absurd (h _ (List.mem_singleton_self _)).1 (by decide)

/-- The branching assembly `{(0, 1), (0, 2), (0, 3)}` has realizations but no non-conflicting
one, so it is rejected even with no constraints and the bound `0`. -/
example : ¬ OOSAccepts [⟨0, 1, none, none, by decide⟩, ⟨0, 2, none, none, by decide⟩,
    ⟨0, 3, none, none, by decide⟩] [] 0 := by
  rintro ⟨-, -, q, hq, -⟩
  exact absurd (hq.isNonBranching 0) (by decide)

/-- The path `0 — 1 — 2` of constraints, which joins scaffold `1` to two scaffolds. -/
abbrev OsPath : List (AssemblyPoint ℕ × ℕ) :=
  [(⟨0, 1, none, none, by decide⟩, 1), (⟨1, 2, none, none, by decide⟩, 1)]

example : IsNonBranchingCOG OsPath := by
  intro s
  have hsub : (contractedOrderGraph fun l : Fin OsPath.length => (OsPath.get l).1).neighborSet s ⊆
      ({s - 1, s + 1} : Set ℕ) := by
    intro t ht
    simp only [SimpleGraph.mem_neighborSet, contractedOrderGraph, SimpleGraph.fromRel_adj] at ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    obtain ⟨-, ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩⟩ := ht <;> fin_cases l <;> simp at h1 h2 <;> omega
  calc _ ≤ ({s - 1, s + 1} : Set ℕ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({s + 1} : Set ℕ).ncard + 1 := Set.ncard_insert_le _ _
    _ = 2 := by rw [Set.ncard_singleton]

/-- The linear genome `(0, 1), (1, 2), (2, 3)` with unknown orientations. -/
abbrev AsLin3 : List (AssemblyPoint ℕ) :=
  [⟨0, 1, none, none, by decide⟩, ⟨1, 2, none, none, by decide⟩, ⟨2, 3, none, none, by decide⟩]

/-- The encoded instance `(AsLin3, OsStar, 0)`: an accepted OOS instance whose constraints
branch at scaffold `0`. -/
abbrev xStar : OOSInstance :=
  ([(0, 1, 0, 0), (1, 2, 0, 0), (2, 3, 0, 0)],
    [((0, 1, 0, 0), 1), ((0, 2, 0, 0), 1), ((0, 3, 0, 0), 1)], 0)

private theorem decodeInstance_xStar : decodeInstance xStar = some (AsLin3, OsStar, 0) := by
  simp [decodeInstance, decodePoint, decodeOrientation]

private theorem accepts_xStar : OOSAccepts AsLin3 OsStar 0 := by
  refine ⟨by decide, by decide, ![(true, true), (true, true), (true, true)], by decide, ?_⟩
  rw [Nat.cast_zero]
  exact Finset.sum_nonneg fun l _ => by split <;> positivity

example : oosDec (MetaMathlibExt.BitstringEncoding.bitEncode xStar) = true := by
  unfold oosDec oosDecWith
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp only [decodeInstance_xStar]
  exact decide_true_of _ ⟨trivial, accepts_xStar⟩

example : noosDec (MetaMathlibExt.BitstringEncoding.bitEncode xStar) = false := by
  unfold noosDec oosDecWith
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp only [decodeInstance_xStar]
  exact decide_false_of _ fun h => not_nonBranching_star h.1

/-- The semi-oriented point `(→s₁, s₂)` of `A2` gives the edge `s₁ — s₂` of the contracted
order graph. -/
example : (contractedOrderGraph A2).Adj 1 2 := by
  simp [contractedOrderGraph, SimpleGraph.fromRel_adj, Fin.exists_fin_two]

end DomainsTest.Biology.ComputationalBiology.OrderedScaffoldOrientation
