/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Certificate
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.IteratedDerivatives
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.LegalLength

/-!
# Lists of symbols as edge paths in a tree

A list of symbols is a path when each oriented edge starts where the previous one ends. An edge
separates the ends of the path exactly when it occurs an odd number of times in the list.
-/

namespace MetaMathlibExt.FreeSplitting.Internal.Cert

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

open FreeGroup

variable {n : ℕ} {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {m : ℕ} (hm : 0 < m)

/-- The orbit of edges with a given index. -/
@[expose] public def idx (j : ℕ) : Fin m := ⟨j % m, Nat.mod_lt _ hm⟩

/-- The edge of a symbol. -/
@[expose] public def ed (s : Sy n) : FreeGroup (Fin n) × Fin m := (FreeGroup.mk s.1, idx hm s.2.1)

variable (r : Rep φ (Fin m))

/-- The vertex of a symbol. -/
@[expose] public def vt (s : Sy n) : r.V := FreeGroup.mk s.1 • r.org (idx hm s.2.1, s.2.2)

/-- The list of oriented edges is a path from `x` to `y`. -/
@[expose] public def IsP : r.V → List (Sy n) → r.V → Prop
  | x, [], y => x = y
  | x, s :: L, y => x = vt hm r s ∧ IsP (vt hm r (flp s)) L y

variable {hm r}

-- The edge of a symbol joins its vertex to the vertex of the reversed symbol.
public theorem joins (s : Sy n) : r.T.Joins (ed hm s) (vt hm r s) (vt hm r (flp s)) := by
  obtain ⟨w, j, b⟩ := s
  cases b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem flp_flp (s : Sy n) : flp (flp s) = s := by
  obtain ⟨w, j, b⟩ := s; simp [flp]

-- Two paths can be joined at a common end.
public theorem IsP.append {x y z : r.V} {L L' : List (Sy n)} (h : IsP hm r x L y)
    (h' : IsP hm r y L' z) : IsP hm r x (L ++ L') z := by
  induction L generalizing x with
  | nil => cases h; exact h'
  | cons s L ih => exact ⟨h.1, ih h.2⟩

-- A single symbol is a path.
public theorem IsP.single (s : Sy n) : IsP hm r (vt hm r s) [s] (vt hm r (flp s)) := ⟨rfl, rfl⟩

-- The reversed list is the reversed path.
public theorem IsP.rv {x y : r.V} {L : List (Sy n)} (h : IsP hm r x L y) :
    IsP hm r y (rv L) x := by
  induction L generalizing x with
  | nil => exact Eq.symm h
  | cons s L ih =>
    have h1 := ih h.2
    have h2 : Cert.rv (s :: L) = Cert.rv L ++ [flp s] := by simp [Cert.rv]
    rw [h2]
    refine h1.append ⟨rfl, ?_⟩
    rw [flp_flp]; exact h.1.symm

-- The vertex of a translated symbol is the translated vertex.
public theorem vt_shift (u w : Word n) (t : ℕ × Bool) :
    vt hm r (u ++ w, t) = FreeGroup.mk u • vt hm r (w, t) := by
  simp only [vt]
  rw [← mul_mk, mul_smul]

-- The translate of a path is a path.
public theorem IsP.shift {x y : r.V} {L : List (Sy n)} (h : IsP hm r x L y) (u : Word n) :
    IsP hm r (FreeGroup.mk u • x) (shift u L) (FreeGroup.mk u • y) := by
  induction L generalizing x with
  | nil => cases h; rfl
  | cons s L ih =>
    have h1 := ih h.2
    refine ⟨?_, ?_⟩
    · rw [h.1]; exact (vt_shift u s.1 s.2).symm
    · have h2 : vt hm r (flp (u ++ s.1, s.2)) = FreeGroup.mk u • vt hm r (flp s) :=
        vt_shift u s.1 (s.2.1, !s.2.2)
      change IsP hm r (vt hm r (flp (u ++ s.1, s.2))) _ _
      rw [h2]; exact h1

/-- How often an edge occurs in a list of symbols. -/
@[expose] public def cnt (hm : 0 < m) (L : List (Sy n)) (e : FreeGroup (Fin n) × Fin m) : ℕ :=
  L.countP fun s => ed hm s = e

-- An edge separates the ends of a path exactly when it occurs there an odd number of times.
public theorem IsP.odd_iff {x y : r.V} {L : List (Sy n)} (h : IsP hm r x L y)
    (e : FreeGroup (Fin n) × Fin m) : r.T.sd e x ≠ r.T.sd e y ↔ cnt hm L e % 2 = 1 := by
  induction L generalizing x with
  | nil => cases h; simp [cnt]
  | cons s L ih =>
    have h1 := ih h.2
    have h2 := (joins (hm := hm) (r := r) s).sd (a := e)
    rw [← h.1] at h2
    have h3 : cnt hm (s :: L) e = cnt hm L e + if ed hm s = e then 1 else 0 := by
      unfold cnt; rw [List.countP_cons]; simp
    rw [h3]
    by_cases h4 : ed hm s = e
    · rw [ite_eq_left h4]
      have h5 : r.T.sd e x ≠ r.T.sd e (vt hm r (flp s)) := fun h => h2.1 h h4.symm
      have h6 : cnt hm L e % 2 = 1 ∨ cnt hm L e % 2 = 0 := by omega
      rcases h6 with h6 | h6
      · have h7 := h1.2 h6
        rw [show (cnt hm L e + 1) % 2 = 1 ↔ False from ⟨fun h => by omega, False.elim⟩]
        revert h5 h7
        cases r.T.sd e x <;> cases r.T.sd e y <;> cases r.T.sd e (vt hm r (flp s)) <;> simp
      · have h7 : ¬ (r.T.sd e (vt hm r (flp s)) ≠ r.T.sd e y) := fun h7 => by
          have := h1.1 h7; omega
        rw [show (cnt hm L e + 1) % 2 = 1 ↔ True from ⟨fun _ => trivial, fun _ => by omega⟩]
        revert h5 h7
        cases r.T.sd e x <;> cases r.T.sd e y <;> cases r.T.sd e (vt hm r (flp s)) <;> simp
    · rw [ite_eq_right h4, add_zero, ← h1]
      have h5 := h2.2 (Ne.symm h4)
      rw [h5]

-- The first edge, the second vertex and the length of a path without backtracking.
public theorem IsP.geo {x y : r.V} {L : List (Sy n)} (h : IsP hm r x L y)
    (hL : L.IsChain fun s s' => ed hm s ≠ ed hm s') :
    (∀ s L', L = s :: L' → r.T.Dir x y (ed hm s) ∧ r.T.Btw x (vt hm r (flp s)) y) ∧
      ∀ l : Fin m → ℕ, Rep.wt l (r.T.sep x y) = (L.map fun s => l (ed hm s).2).sum := by
  induction L generalizing x with
  | nil => cases h; exact ⟨fun s L' h => by simp at h, fun l => by simp [r.T.sep_self, Rep.wt]⟩
  | cons s L ih =>
    obtain ⟨rfl, h2⟩ := h
    have hj := joins (hm := hm) (r := r) s
    have hb : r.T.Btw (vt hm r s) (vt hm r (flp s)) y := by
      cases L with
      | nil => cases h2; exact r.T.btw_right _ _
      | cons s' L' =>
        rw [List.isChain_cons_cons] at hL
        have h3 := ((ih h2 hL.2).1 s' L' rfl).1
        exact Tree.btw_of_first_ne hj.symm.at_left h3.1
          (by rw [r.T.sep_comm, hj.sep]; rfl) h3.2 hL.1
    have h4 : ed hm s ∈ r.T.sep (vt hm r s) y := hb (by rw [hj.sep]; rfl)
    refine ⟨?_, fun l => ?_⟩
    · rintro s₁ L₁ h5
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h5
      exact ⟨⟨hj.at_left, h4⟩, hb⟩
    · have h5 := (ih h2 hL.tail).2 l
      have h6 : Rep.wt l (r.T.sep (vt hm r s) y) =
          Rep.wt l (r.T.sep (vt hm r s) (vt hm r (flp s))) +
            Rep.wt l (r.T.sep (vt hm r (flp s)) y) := by
        unfold Rep.wt
        rw [hb.sep_eq]
        exact finsum_mem_union hb.disjoint (r.T.sep_finite _ _) (r.T.sep_finite _ _)
      rw [h6, h5, hj.sep, List.map_cons, List.sum_cons]
      congr 1
      unfold Rep.wt
      exact finsum_mem_singleton

-- Any two vertices are joined by a path without backtracking.
public theorem exists_isP (x y : r.V) : ∃ L : List (Sy n), IsP hm r x L y ∧
    (L.IsChain fun s s' => ed hm s ≠ ed hm s') ∧ ∀ s ∈ L, s.2.1 < m := by
  refine r.path_induction r.T y (fun x => ∃ L : List (Sy n), IsP hm r x L y ∧
    (L.IsChain fun s s' => ed hm s ≠ ed hm s') ∧ ∀ s ∈ L, s.2.1 < m)
    ⟨[], rfl, List.isChain_nil, by simp⟩ ?_ x
  rintro x x' ⟨g, j⟩ hj ha ⟨L, h1, h2, h3⟩
  obtain ⟨b, hb⟩ := Rep.exists_org hj.at_left
  have h0 : idx hm (j : ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  set s : Sy n := (g.toWord, j, b) with hs
  have he : ed hm s = (g, j) := by simp only [ed, hs, mk_toWord, h0]
  have hv : vt hm r s = x := by simp only [vt, hs, mk_toWord, h0]; exact hb.symm
  have hv' : vt hm r (flp s) = x' := by
    have h4 := joins (hm := hm) (r := r) s
    rw [he, hv] at h4
    exact h4.right_unique hj
  refine ⟨s :: L, ⟨hv.symm, by rw [hv']; exact h1⟩, ?_, ?_⟩
  · cases L with
    | nil => exact List.isChain_singleton _
    | cons s' L' =>
      rw [List.isChain_cons_cons]
      refine ⟨fun h4 => ?_, h2⟩
      have h5 := ((h1.geo h2).1 s' L' rfl).1.2
      rw [← h4, he, hj.sep_eq ha] at h5
      exact h5.2 rfl
  · intro s' hs'
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact j.2
    · exact h3 s' hs'

private theorem legalPath_joins {e : FreeGroup (Fin n) × Fin m} {x y : r.V} (h : r.T.Joins e x y) :
    r.LegalPath x y := by
  intro u a b hu ha hb hax hby
  exfalso
  have h1 : a ∈ r.T.sep x y := hu (by rw [r.T.sep_comm]; exact hax)
  have h2 : b ∈ r.T.sep x y := by rw [hu.sep_eq]; exact Or.inr hby
  rw [h.sep] at h1 h2
  rw [h1] at hax
  rw [h2] at hby
  exact Set.disjoint_left.1 hu.disjoint (by rw [r.T.sep_comm]; exact hax) hby

-- A path that takes legal turns is legal.
public theorem IsP.legalPath {x y : r.V} {L : List (Sy n)} (h : IsP hm r x L y)
    (hL : L.IsChain fun s s' => r.LegalTurn (vt hm r s') (ed hm s) (ed hm s')) :
    r.LegalPath x y := by
  induction L generalizing x with
  | nil => cases h; exact Rep.legalPath_self _
  | cons s L ih =>
    obtain ⟨rfl, h2⟩ := h
    have hj := joins (hm := hm) (r := r) s
    have h3 := ih h2 hL.tail
    refine (Rep.LegalPath.append (legalPath_joins hj) h3 ?_).2
    intro a b ha hb hax hby
    cases L with
    | nil =>
      cases h2
      rw [r.T.sep_self] at hby
      exact hby.elim
    | cons s' L' =>
      have h4 := ((h2.geo (hL.tail.imp fun _ _ h => h.ne)).1 s' L' rfl).1
      have h5 : b = ed hm s' := Tree.Dir.unique (T := r.T) ⟨hb, hby⟩ h4
      rw [r.T.sep_comm, hj.sep] at hax
      have h6 : a = ed hm s := hax
      rw [h5, h6]
      have h7 := (List.isChain_cons_cons.1 hL).1
      rwa [← h2.1] at h7

-- A legal path without backtracking takes legal turns.
public theorem IsP.chain_legal {x y : r.V} {L : List (Sy n)} (h : IsP hm r x L y)
    (hL : L.IsChain fun s s' => ed hm s ≠ ed hm s') (hl : r.LegalPath x y) :
    L.IsChain fun s s' => r.LegalTurn (vt hm r s') (ed hm s) (ed hm s') := by
  induction L generalizing x with
  | nil => exact List.isChain_nil
  | cons s L ih =>
    have h0 := ((h.geo hL).1 s L rfl).2
    obtain ⟨rfl, h2⟩ := h
    have hj := joins (hm := hm) (r := r) s
    cases L with
    | nil => exact List.isChain_singleton _
    | cons s' L' =>
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih h2 hL.tail (hl.sub_right h0)⟩
      have h4 := ((h2.geo hL.tail).1 s' L' rfl).1
      rw [← h2.1]
      exact hl _ _ _ h0 hj.symm.at_left h4.1 (by rw [r.T.sep_comm, hj.sep]; rfl) h4.2

end MetaMathlibExt.FreeSplitting.Internal.Cert
