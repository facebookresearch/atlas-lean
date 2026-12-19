/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-! # Branching a finite collection of edge-paired triangles

A side occurrence is indexed by its triangle and its initial corner in cyclic order.
The paired occurrences may belong to the same triangle. The sign of a gluing says whether
it reverses the two cyclic side parameters, not whether it preserves a surface orientation.
-/

public noncomputable section

open Function

universe u v

namespace PairedTriangles

structure Pairing (T : Type u) where
  mate : T × Fin 3 → T × Fin 3
  back : Involutive mate
  other (d) : mate d ≠ d
  flip : T × Fin 3 → Bool
  sameFlip (d) : flip (mate d) = flip d

variable {T : Type u} {V : Type v}

-- In the unprocessed triangles each current path has at most two endpoints. A variable
-- records the path, and the bit at an endpoint records its orientation relative to the path.
private def TwoEnds (S : Finset T) (v : T × Fin 3 → V) : Prop :=
  ∀ d e f, d.1 ∈ S → e.1 ∈ S → f.1 ∈ S → v d = v e → v e = v f → d = e ∨ d = f ∨ e = f

private def Mixed (c : T × Fin 3 → Bool) (t : T) : Prop :=
  ∃ i j : Fin 3, c (t, i) ≠ c (t, j)

-- Join two different paths at the current triangle. Each has used up one endpoint, so
-- their joined path still has at most two endpoints among the remaining triangles.
private lemma splice {S : Finset T} {t : T} [DecidableEq T] [DecidableEq V] (ht : t ∉ S)
    (v : T × Fin 3 → V) (h : TwoEnds (insert t S) v) (i j : Fin 3)
    (a b : V) (ha : v (t, i) = a) (hb : v (t, j) = b) :
    TwoEnds S (fun d ↦ if v d = b then a else v d) := by
  have unique (k : Fin 3) (d e : T × Fin 3) (hd : d.1 ∈ S) (he : e.1 ∈ S)
      (u : v (t, k) = v d) (w : v d = v e) : d = e := by
    rcases h (t, k) d e (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hd)
        (Finset.mem_insert_of_mem he) u w with eq | eq | eq
    · subst d; exact (ht hd).elim
    · subst e; exact (ht he).elim
    · exact eq
  intro d e f hd he hf x y
  have old := h d e f (Finset.mem_insert_of_mem hd) (Finset.mem_insert_of_mem he)
    (Finset.mem_insert_of_mem hf)
  -- Among three endpoints of the joined label, two came from the same old label.
  have ad := unique i d e hd he
  have af := unique i d f hd hf
  have ae := unique i e f he hf
  have bd := unique j d e hd he
  have bf := unique j d f hd hf
  have be := unique j e f he hf
  dsimp only at x y
  split_ifs at x y <;> grind

private lemma choose_paths (S : Finset T) (v : T × Fin 3 → V) (s : T × Fin 3 → Bool)
    (h : TwoEnds S v) : ∃ x : V → Bool, ∀ t ∈ S, Mixed (fun d ↦ x (v d) ^^ s d) t := by
  classical
  induction S using Finset.induction_on generalizing v s with
  | empty => exact ⟨fun _ ↦ false, by simp⟩
  | @insert t S ht ih =>
    have sep : ∃ j : Fin 3, v (t, 0) ≠ v (t, j) := by
      by_contra! eq
      have bad := h (t, 0) (t, 1) (t, 2) (by simp) (by simp) (by simp) (eq 1)
        ((eq 1).symm.trans (eq 2))
      simp at bad
    obtain ⟨j, ne⟩ := sep
    -- Keep the common direction of the joined path free. Its two chosen occurrences
    -- must disagree; this determines the change of reference on the second path.
    let a := v (t, 0)
    let b := v (t, j)
    let toggle := !(s (t, 0) ^^ s (t, j))
    let join (u : V) := if u = b then a else u
    let sign (d : T × Fin 3) := if v d = b then toggle ^^ s d else s d
    obtain ⟨x, hx⟩ := ih (fun d ↦ join (v d)) sign (splice ht v h 0 j a b rfl rfl)
    let y (u : V) := if u = b then x a ^^ toggle else x u
    have pull (d : T × Fin 3) : (y (v d) ^^ s d) = (x (join (v d)) ^^ sign d) := by
      by_cases e : v d = b <;> simp [e, y, join, sign]
    refine ⟨y, ?_⟩; intro t' hm; rcases Finset.mem_insert.mp hm with rfl | old
    · refine ⟨0, j, ?_⟩
      change (y a ^^ s (t', 0)) ≠ (y b ^^ s (t', j))
      have ab : a ≠ b := ne
      simp only [y, ite_eq_right ab, ite_eq_left rfl, toggle]
      cases x a <;> cases s (t', 0) <;> cases s (t', j) <;> decide
    · obtain ⟨i, l, w⟩ := hx t' old
      exact ⟨i, l, by simpa only [pull] using w⟩

namespace Pairing

-- One path per paired side initially. Its smaller endpoint is only a temporary choice
-- of reference direction; no order on the triangle labels is required by the theorem.
/-- **Paired triangle edges can be directed without a directed cycle around any triangle.**

Pair the side occurrences of finitely many triangles, matching the endpoints in either
order. Directions can be chosen on all occurrences so the direction is unchanged under
each gluing and each triangle has at least one side directed each way relative to cyclic
traversal. Distinct sides of a single triangle are allowed to be partners.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(b), printed p. 131. -/
lemma directions [Finite T] (P : Pairing T) : ∃ c : T × Fin 3 → Bool,
    (∀ d, c (P.mate d) = (c d ^^ P.flip d)) ∧ ∀ t, ∃ i j : Fin 3, c (t, i) ≠ c (t, j) := by
  classical
  let _ := Fintype.ofFinite T
  let _ : LinearOrder (T × Fin 3) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let path (d : T × Fin 3) := min d (P.mate d)
  let sign (d : T × Fin 3) := if d < P.mate d then false else P.flip d
  have fiber (d e : T × Fin 3) (h : path d = path e) : d = e ∨ P.mate d = e := by
    have either (z : T × Fin 3) : path z = z ∨ path z = P.mate z := min_choice ..
    rcases either d with a | a <;> rcases either e with b | b <;> rw [a, b] at h
    · exact Or.inl h
    · exact Or.inr ((congrArg P.mate h).trans (P.back e))
    · exact Or.inr h
    · exact Or.inl (P.back.injective h)
  have ends : TwoEnds Finset.univ path := by
    intro d e f _ _ _ h g
    rcases fiber d e h with rfl | he
    · exact Or.inl rfl
    rcases fiber d f (h.trans g) with hf | hf
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr (he.symm.trans hf))
  obtain ⟨x, hx⟩ := choose_paths Finset.univ path sign ends
  refine ⟨fun d ↦ x (path d) ^^ sign d, ?_, fun t ↦ hx t (Finset.mem_univ _)⟩
  intro d; have ep : path (P.mate d) = path d := by simp [path, P.back d, min_comm]
  dsimp only; rw [ep]; rcases lt_or_gt_of_ne (P.other d) with h | h <;>
    simp [sign, P.back d, P.sameFlip d, h, h.not_gt]

@[expose]
def forward (p : Equiv.Perm (Fin 3)) (i : Fin 3) : Bool := decide (p i < p (i + 1))

@[expose]
def Compatible (P : Pairing T) (r : T → Equiv.Perm (Fin 3)) : Prop :=
  ∀ d, forward (r (P.mate d).1) (P.mate d).2 = (forward (r d.1) d.2 ^^ P.flip d)

private lemma order_triangle : ∀ c : Fin 3 → Bool, (∃ i j, c i ≠ c j) →
    ∃ p : Equiv.Perm (Fin 3), ∀ i, forward p i = c i := by decide

lemma branching [Finite T] (P : Pairing T) : ∃ r : T → Equiv.Perm (Fin 3), P.Compatible r := by
  obtain ⟨c, hc, hm⟩ := P.directions
  choose r hr using fun t ↦ order_triangle (fun i ↦ c (t, i)) (hm t)
  refine ⟨r, fun d ↦ ?_⟩
  rw [hr, hr]; exact hc d

end Pairing
end PairedTriangles
