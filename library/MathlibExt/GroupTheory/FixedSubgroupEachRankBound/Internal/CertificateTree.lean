/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.CertificateFits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.Chain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# The representative given by a checked certificate

The vertices are the positions of the symbols: functions modulo two on the edges, which count how
often a path from the base vertex crosses an edge.
-/

namespace MetaMathlibExt.FreeSplitting.Internal.Cert

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

open FreeGroup

variable {n : ℕ} {C : Code n}

-- Functions modulo two on the edges.
private abbrev Ps (C : Code n) : Type := FreeGroup (Fin n) × Fin (cm C) → ZMod 2

-- Translation of functions.
private def tr (g : FreeGroup (Fin n)) (ξ : Ps C) : Ps C := fun e => ξ (g⁻¹ * e.1, e.2)

private theorem tr_add (g : FreeGroup (Fin n)) (ξ η : Ps C) : tr g (ξ + η) = tr g ξ + tr g η := rfl
private theorem tr_one (ξ : Ps C) : tr 1 ξ = ξ := by funext e; simp [tr]
private theorem tr_mul (g h : FreeGroup (Fin n)) (ξ : Ps C) : tr (g * h) ξ = tr g (tr h ξ) := by
  funext e; simp [tr, mul_assoc]

variable (hm : 0 < cm C)

-- The crossing numbers of a list modulo two.
private def ct (L : List (Sy n)) : Ps C := fun e => (cnt hm L e : ZMod 2)

variable {hm}

private theorem ct_nil : ct hm ([] : List (Sy n)) = 0 := by funext e; simp [ct, cnt]

private theorem ct_append (L L' : List (Sy n)) : ct hm (L ++ L') = ct hm L + ct hm L' := by
  funext e; simp [ct, cnt_append]

private theorem ct_rv (L : List (Sy n)) : ct hm (rv L) = ct hm L := by
  funext e
  unfold ct cnt rv
  rw [List.countP_reverse, List.countP_map]
  rfl

private theorem ct_shift (u : Word n) (L : List (Sy n)) : ct hm (shift u L) = tr (FreeGroup.mk u)
    (ct hm L) := by
  funext e
  unfold ct cnt shift tr
  rw [List.countP_map]
  congr 1
  refine List.countP_congr fun s _ => ?_
  have h1 : ed hm (u ++ s.1, s.2) = e ↔ ed hm s = ((FreeGroup.mk u)⁻¹ * e.1, e.2) := by
    simp only [ed, ← mul_mk, Prod.ext_iff]
    rw [eq_inv_mul_iff_mul_eq]
  by_cases h2 : ed hm s = ((FreeGroup.mk u)⁻¹ * e.1, e.2)
  · exact iff_of_true (decide_eq_true (h1.2 h2)) (decide_eq_true h2)
  · exact iff_of_false (fun h => h2 (h1.1 (of_decide_eq_true h)))
      fun h => h2 (of_decide_eq_true h)

private theorem ct_single_congr {s s' : Sy n} (h : ed hm s = ed hm s') :
    ct hm [s] = ct hm [s'] := by
  have h1 : ∀ (s : Sy n) e, cnt hm [s] e = if ed hm s = e then 1 else 0 := by
    intro s e
    unfold cnt
    by_cases h : ed hm s = e <;> simp [h]
  funext e
  unfold ct
  rw [h1, h1, h]

private theorem ct_eq_zero_iff (L : List (Sy n)) : ct hm L = 0 ↔ evB C L = true := by
  rw [evB_iff hm, funext_iff]
  refine forall_congr' fun e => ?_
  simp only [ct, Pi.zero_apply]
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_iff_mod_eq_zero

private theorem add_self (ξ : Ps C) : ξ + ξ = 0 := by funext e; exact CharTwo.add_self_eq_zero _

private theorem add_eq_zero_iff {ξ η : Ps C} : ξ + η = 0 ↔ ξ = η := by
  constructor
  · intro h
    have : ξ + η + η = η := by rw [h, zero_add]
    rwa [add_assoc, add_self, add_zero] at this
  · rintro rfl; exact add_self _

variable (hm) in
-- The action of a generator on positions.
private noncomputable def gn (i : Fin n) : Equiv.Perm (Ps C) where
  toFun ξ := ct hm (cP C i) + tr (of i) ξ
  invFun ξ := tr (of i)⁻¹ (ct hm (cP C i) + ξ)
  left_inv ξ := by
    simp only
    rw [← add_assoc, add_self, zero_add, ← tr_mul, inv_mul_cancel, tr_one]
  right_inv ξ := by
    simp only
    rw [← tr_mul, mul_inv_cancel, tr_one, ← add_assoc, add_self, zero_add]

variable (hm) in
-- The action on positions.
private noncomputable def rho : FreeGroup (Fin n) →* Equiv.Perm (Ps C) := FreeGroup.lift (gn hm)

private theorem rho_mk (w : Word n) (ξ : Ps C) :
    rho hm (FreeGroup.mk w) ξ = ct hm (coc C w) + tr (FreeGroup.mk w) ξ := by
  induction w with
  | nil =>
    have h1 : coc C ([] : Word n) = [] := rfl
    rw [← one_eq_mk, _root_.map_one, h1, ct_nil, zero_add, tr_one]; rfl
  | cons x w ih =>
    have h1 : (FreeGroup.mk (x :: w) : FreeGroup (Fin n)) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [mul_mk]; rfl
    have h2 : coc C (x :: w) = cocStep C x (coc C w) := rfl
    rw [h1, h2, _root_.map_mul, Equiv.Perm.mul_apply, ih, tr_mul]
    obtain ⟨i, b⟩ := x
    cases b
    · have h3 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin n)) = (of i)⁻¹ := by
        simp [of, inv_mk, invRev]
      have h4 : rho hm (of i)⁻¹ = (gn hm i)⁻¹ := by
        rw [_root_.map_inv]; exact congrArg _ lift_apply_of
      have h5 : ∀ ξ, (gn hm i)⁻¹ ξ = tr (of i)⁻¹ (ct hm (cP C i) + ξ) := fun ξ => rfl
      have h6 : cocStep C (i, false) (coc C w) = shift [(i, false)] (rv (cP C i) ++ coc C w) := rfl
      rw [h3, h4, h5, h6, ct_shift, ct_append, ct_rv, h3, tr_add, tr_add, tr_add]
      abel
    · have h4 : rho hm (FreeGroup.mk [(i, true)]) = gn hm i := lift_apply_of
      have h5 : ∀ ξ, gn hm i ξ = ct hm (cP C i) + tr (of i) ξ := fun ξ => rfl
      have h6 : cocStep C (i, true) (coc C w) = cP C i ++ shift [(i, true)] (coc C w) := rfl
      rw [h4, h5, h6, ct_append, ct_shift, tr_add]
      have h7 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin n)) = of i := rfl
      rw [h7]
      abel

variable (hm) in
-- The position of a symbol.
private def pv (s : Sy n) : Ps C := ct hm (pos C s)

private theorem pv_eq (w : Word n) (j : ℕ) (b : Bool) : pv hm (w, j, b) =
    ct hm (coc C w) + tr (FreeGroup.mk w) (ct hm (cQ C (j % cm C)) +
      if b then ct hm [(([], j, false) : Sy n)] else 0) := by
  unfold pv pos
  rw [ct_append, ct_append, ct_shift, tr_add, ← add_assoc]
  congr 1
  cases b
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ct_nil]; rfl
  · have : [((w, j, false) : Sy n)] = shift w [(([], j, false) : Sy n)] := by simp [shift]
    simp only [ite_true]
    rw [this, ct_shift]

private theorem pv_smul (u w : Word n) (t : ℕ × Bool) :
    pv hm (u ++ w, t) = rho hm (FreeGroup.mk u) (pv hm (w, t)) := by
  obtain ⟨j, b⟩ := t
  have h1 : ∀ w, pv hm (w, j, b) = rho hm (FreeGroup.mk w) (ct hm (cQ C (j % cm C)) +
      if b then ct hm [(([], j, false) : Sy n)] else 0) := by
    intro w; rw [pv_eq, rho_mk]
  rw [h1, h1, ← mul_mk, _root_.map_mul, Equiv.Perm.mul_apply]

private theorem pv_mod (w : Word n) (j : ℕ) (b : Bool) :
    pv hm (w, j % cm C, b) = pv hm (w, j, b) := by
  rw [pv_eq, pv_eq, Nat.mod_mod]
  have : ct hm [(([], j % cm C, false) : Sy n)] = ct hm [(([], j, false) : Sy n)] :=
    ct_single_congr (by simp only [ed, idx_mod])
  rw [this]

private theorem pv_flp (s : Sy n) : pv hm (flp s) = pv hm s + ct hm [s] := by
  obtain ⟨w, j, b⟩ := s
  have h1 : ∀ b,
      ct hm [((w, j, b) : Sy n)] = tr (FreeGroup.mk w) (ct hm [(([], j, false) : Sy n)]) := by
    intro b
    rw [← ct_shift]
    exact ct_single_congr (by simp [ed])
  simp only [flp]
  rw [pv_eq, pv_eq, h1]
  cases b
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, add_zero, tr_add, add_assoc]
  · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, add_zero, tr_add, add_assoc,
      add_self]

private theorem eqvB_iff_pv (x y : Sy n) : eqvB C x y = true ↔ pv hm x = pv hm y := by
  unfold eqvB
  rw [← ct_eq_zero_iff (hm := hm), ct_append]
  exact add_eq_zero_iff

private theorem pv_congr {w w' : Word n}
    (h : (FreeGroup.mk w : FreeGroup (Fin n)) = FreeGroup.mk w') (t : ℕ × Bool) :
    pv hm (w, t) = pv hm (w', t) := by
  have h1 := pv_smul (hm := hm) w [] t
  have h2 := pv_smul (hm := hm) w' [] t
  rw [List.append_nil] at h1 h2
  rw [h1, h2, h]

/-! ### Invariant equivalence relations that contain the checked pairs -/

private theorem fs_append (A : List (Word n)) (u w : Word n) (t : ℕ × Bool) :
    fs A C (u ++ w, t) = (sbst A u ++ (fs A C (w, t)).1, (fs A C (w, t)).2) := by
  unfold fs sbst Equation.subst; simp

private theorem fs_mod (A : List (Word n)) (w : Word n) (j : ℕ) (b : Bool) :
    fs A C (w, j % cm C, b) = fs A C (w, j, b) := by
  unfold fs; simp only [Nat.mod_mod]

section Total

variable {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {A : List (Word n)}
  (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i []))
include hA

private theorem eqfB_congr (hm : 0 < cm C) {w w' : Word n}
    (h : (FreeGroup.mk w : FreeGroup (Fin n)) = FreeGroup.mk w')
    (t : ℕ × Bool) : eqfB A C (w, t) (w', t) = true := by
  unfold eqfB
  rw [Bool.and_eq_true, eqvB_iff_pv (hm := hm), eqvB_iff_pv (hm := hm)]
  refine ⟨pv_congr h t, ?_⟩
  have h1 := fs_append (C := C) A w [] t
  have h2 := fs_append (C := C) A w' [] t
  rw [List.append_nil] at h1 h2
  rw [h1, h2]
  refine pv_congr ?_ _
  rw [← mul_mk, ← mul_mk, mk_sbst hA, mk_sbst hA, h]

omit hA in
private theorem rel_of_pathF {R : Sy n → Sy n → Prop} (htrans : ∀ x y z, R x y → R y z → R x z)
    (hE : ∀ x y, eqfB A C x y = true → R x y) (hflp : ∀ x, R x (flp x)) {x y : Sy n}
    {L : List (Sy n)} (h : pathF A C x L y = true) : R x y := by
  unfold pathF at h
  induction L generalizing x with
  | nil =>
    rw [List.all_eq_true] at h
    exact hE _ _ (h 0 (by simp))
  | cons s L ih =>
    rw [List.all_eq_true] at h
    refine htrans _ _ _ (hE _ _ (h 0 (by simp))) (htrans _ _ _ (hflp s) (ih (x := flp s) ?_))
    rw [List.all_eq_true]
    intro k hk
    exact h (k + 1) (by simpa using hk)

-- Totality. Let the words in `A` represent the images of the generators under `φ`, and let a
-- certificate with at least one orbit of edges pass the first two tests. An equivalence relation on
-- symbols which is invariant under translations and contains the checked pairs and the two ends of
-- every edge is total.
private theorem total (hm : 0 < cm C) (h1 : chk1 A C = true) (h2 : chk2 A C = true)
    {R : Sy n → Sy n → Prop} (hsymm : ∀ x y, R x y → R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hE : ∀ x y, eqfB A C x y = true → R x y) (hflp : ∀ x, R x (flp x))
    (hsh : ∀ (u : Word n) x y, R x y → R (u ++ x.1, x.2) (u ++ y.1, y.2)) (x y : Sy n) : R x y := by
  unfold chk1 at h1
  unfold chk2 at h2
  rw [List.all_eq_true] at h1 h2
  have h3 : ∀ i : Fin n, R s₀ ([(i, true)], 0, false) := fun i =>
    rel_of_pathF htrans hE hflp (h1 i (List.mem_finRange i))
  have h4 : ∀ j < cm C, R s₀ ([], j, false) := fun j hj =>
    rel_of_pathF htrans hE hflp (h2 j (List.mem_range.2 hj))
  have h5 : ∀ w : Word n, R s₀ (w, 0, false) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact hE _ _ (eqfB_congr hA hm rfl _)
    | append_singleton w x ih =>
      obtain ⟨i, b⟩ := x
      refine htrans _ _ _ ih ?_
      cases b
      · have h9 := hsh (w ++ [(i, false)]) _ _ (h3 i)
        simp only [s₀, List.append_nil] at h9
        refine hsymm _ _ (htrans _ _ _ h9 ?_)
        refine hE _ _ (eqfB_congr hA hm ?_ _)
        have e1 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin n)) = (of i)⁻¹ := by
          simp [of, inv_mk, invRev]
        have e2 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin n)) = of i := rfl
        rw [← mul_mk, ← mul_mk, e1, e2]; group
      · have := hsh w _ _ (h3 i)
        simpa [s₀] using this
  have h6 : ∀ x : Sy n, R s₀ x := by
    rintro ⟨w, j, b⟩
    have h7 : R s₀ (w, j % cm C, false) := by
      have := hsh w _ _ (h4 (j % cm C) (Nat.mod_lt _ hm))
      simp only [s₀, List.append_nil] at this
      exact htrans _ _ _ (h5 w) this
    have h8 : R s₀ (w, j, false) := by
      refine htrans _ _ _ h7 (hE _ _ ?_)
      unfold eqfB
      rw [Bool.and_eq_true, eqvB_iff_pv (hm := hm), eqvB_iff_pv (hm := hm), pv_mod, fs_mod]
      exact ⟨rfl, rfl⟩
    cases b
    · exact h8
    · exact htrans _ _ _ h8 (hflp _)
  exact htrans _ _ _ (hsymm _ _ (h6 x)) (h6 y)

end Total

/-! ### The images of the positions -/

private theorem ct_of_pathV {x y : Sy n} {L : List (Sy n)} (h : pathV C x L y = true) :
    ct hm L = pv hm x + pv hm y := by
  unfold pathV at h
  induction L generalizing x with
  | nil =>
    rw [List.all_eq_true] at h
    have h1 := (eqvB_iff_pv (hm := hm) x y).1 (h 0 (by simp))
    rw [ct_nil, h1, add_self]
  | cons s L ih =>
    rw [List.all_eq_true] at h
    have h1 := (eqvB_iff_pv (hm := hm) x s).1 (h 0 (by simp))
    have h2 := ih (x := flp s) (by
      rw [List.all_eq_true]
      intro k hk
      exact h (k + 1) (by simpa using hk))
    have h3 : s :: L = [s] ++ L := rfl
    rw [h3, ct_append, h2, h1, pv_flp]
    have h4 := add_self (ct hm [s])
    calc ct hm [s] + (pv hm s + ct hm [s] + pv hm y)
        = (ct hm [s] + ct hm [s]) + (pv hm s + pv hm y) := by abel
      _ = _ := by rw [h4, zero_add]

-- The image of a list of edges.
private def Phi (A : List (Word n)) (C : Code n) (L : List (Sy n)) : List (Sy n) :=
  L.flatMap fun s => shift (sbst A s.1) (cI C (s.2.1 % cm C))

section Image

variable {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {A : List (Word n)}
  (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i []))
include hA

private theorem ct_Phi (L : List (Sy n)) : ct hm (Phi A C L) = ((L.map (ed hm)).map fun e =>
    tr (φ e.1) (ct hm (cI C e.2))).sum := by
  induction L with
  | nil => simp [Phi, ct_nil]
  | cons s L ih =>
    have h1 : Phi A C (s :: L) = shift (sbst A s.1) (cI C (s.2.1 % cm C)) ++ Phi A C L := rfl
    rw [h1, ct_append, ih, ct_shift, mk_sbst hA]
    rfl

private theorem ct_Phi_zero {L : List (Sy n)} (h : ct hm L = 0) : ct hm (Phi A C L) = 0 := by
  classical
  rw [ct_Phi hA, Finset.sum_list_map_count]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h1 := (evB_iff hm L).1 ((ct_eq_zero_iff L).1 h) e
  have h2 : (L.map (ed hm)).count e = cnt hm L e := by
    unfold cnt
    rw [List.count, List.countP_map]
    refine List.countP_congr fun s _ => ?_
    simp
  rw [h2]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
  rw [hk, mul_smul, two_smul, ← smul_add, add_self, smul_zero]

private theorem ct_Phi_shift (u : Word n) (L : List (Sy n)) :
    ct hm (Phi A C (shift u L)) = tr (φ (FreeGroup.mk u)) (ct hm (Phi A C L)) := by
  have h1 : Phi A C (shift u L) = shift (sbst A u) (Phi A C L) := by
    unfold Phi shift
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext s
    rw [List.map_map]
    congr 1
    funext s'
    simp [sbst, Equation.subst]
  rw [h1, ct_shift, mk_sbst hA]

-- If the first three tests pass, the image of a vertex is well defined.
private theorem pv_fs_congr (h1 : chk1 A C = true) (h2 : chk2 A C = true) (h3 : chk3 A C = true)
    {x y : Sy n} (hxy : pv hm x = pv hm y) : pv hm (fs A C x) = pv hm (fs A C y) := by
  have key : ∃ L : List (Sy n), ct hm L = pv hm x + pv hm y ∧
      ct hm (Phi A C L) = pv hm (fs A C x) + pv hm (fs A C y) := by
    refine total hA hm h1 h2 (R := fun x y => ∃ L : List (Sy n), ct hm L = pv hm x + pv hm y ∧
      ct hm (Phi A C L) = pv hm (fs A C x) + pv hm (fs A C y)) ?_ ?_ ?_ ?_ ?_ x y
    · rintro x y ⟨L, e1, e2⟩
      exact ⟨L, by rw [e1, add_comm], by rw [e2, add_comm]⟩
    · rintro x y z ⟨L, e1, e2⟩ ⟨L', e3, e4⟩
      have hh : ∀ a b c : Ps C, a + b + (b + c) = a + c := by
        intro a b c
        calc a + b + (b + c) = (b + b) + (a + c) := by abel
          _ = _ := by rw [add_self, zero_add]
      refine ⟨L ++ L', by rw [ct_append, e1, e3, hh], ?_⟩
      have h4 : Phi A C (L ++ L') = Phi A C L ++ Phi A C L' := by
        unfold Phi; exact List.flatMap_append
      rw [h4, ct_append, e2, e4, hh]
    · intro x y h
      unfold eqfB at h
      rw [Bool.and_eq_true, eqvB_iff_pv (hm := hm), eqvB_iff_pv (hm := hm)] at h
      exact ⟨[], by rw [ct_nil, h.1, add_self], by rw [h.2, add_self]; exact ct_nil⟩
    · rintro ⟨w, j, b⟩
      refine ⟨[(w, j, b)], ?_, ?_⟩
      · rw [pv_flp, ← add_assoc, add_self, zero_add]
      · have hj : j % cm C < cm C := Nat.mod_lt _ hm
        unfold chk3 at h3
        rw [List.all_eq_true] at h3
        have h4 := h3 (j % cm C) (List.mem_range.2 hj)
        rw [Bool.and_eq_true] at h4
        have h5 := ct_of_pathV (hm := hm) h4.2
        rw [fs_mod, fs_mod] at h5
        have h6 : Phi A C [((w, j, b) : Sy n)] = shift (sbst A w) (cI C (j % cm C)) := by
          unfold Phi; simp
        have h7 : ∀ b, pv hm (fs A C (w, j, b)) =
            ct hm (coc C (sbst A w)) +
              tr (FreeGroup.mk (sbst A w)) (pv hm (fs A C ([], j, b))) := by
          intro b
          have := fs_append (C := C) A w [] (j, b)
          rw [List.append_nil] at this
          rw [this, pv_smul, rho_mk]
        have h8 : ∀ b, tr (FreeGroup.mk (sbst A w)) (ct hm (cI C (j % cm C))) =
            pv hm (fs A C (w, j, b)) + pv hm (fs A C (w, j, !b)) := by
          have hh : ∀ a b c : Ps C, a + b + (a + c) = b + c := by
            intro a b c
            calc a + b + (a + c) = (a + a) + (b + c) := by abel
              _ = _ := by rw [add_self, zero_add]
          intro b
          rw [h7, h7, hh, h5, tr_add]
          cases b
          · rfl
          · exact add_comm _ _
        rw [h6, ct_shift]
        exact h8 b
    · rintro u ⟨w, t⟩ ⟨w', t'⟩ ⟨L, e1, e2⟩
      have hh : ∀ a b c : Ps C, a + b + (a + c) = b + c := by
        intro a b c
        calc a + b + (a + c) = (a + a) + (b + c) := by abel
          _ = _ := by rw [add_self, zero_add]
      refine ⟨shift u L, ?_, ?_⟩
      · rw [ct_shift, e1, tr_add]
        simp only
        rw [pv_smul, pv_smul, rho_mk, rho_mk, hh]
      · rw [ct_Phi_shift hA, e2, tr_add]
        simp only
        rw [fs_append, fs_append, pv_smul, pv_smul, rho_mk, rho_mk, hh, mk_sbst hA]
  obtain ⟨L, e1, e2⟩ := key
  rw [hxy, add_self] at e1
  rw [ct_Phi_zero hA e1] at e2
  exact add_eq_zero_iff.1 e2.symm

end Image

/-! ### The representative -/

-- The vertices: the positions of the symbols.
private def Vx (hm : 0 < cm C) : Type := {ξ : Ps C // ∃ s : Sy n, ξ = pv hm s}

-- The vertex of a symbol.
private def vx (hm : 0 < cm C) (s : Sy n) : Vx hm := ⟨pv hm s, s, rfl⟩

private theorem vx_eq_iff {x y : Sy n} : vx hm x = vx hm y ↔ pv hm x = pv hm y := Subtype.ext_iff

private noncomputable instance instMulActionVx : MulAction (FreeGroup (Fin n)) (Vx hm) where
  smul g v := ⟨rho hm g v.1, by
    obtain ⟨_, ⟨w, t⟩, rfl⟩ := v
    exact ⟨(g.toWord ++ w, t), by rw [pv_smul, mk_toWord]⟩⟩
  one_smul v := Subtype.ext (by change rho hm 1 v.1 = v.1; rw [_root_.map_one]; rfl)
  mul_smul g h v := Subtype.ext (by
    change rho hm (g * h) v.1 = rho hm g (rho hm h v.1); rw [_root_.map_mul]; rfl)

private theorem smul_vx (u w : Word n) (t : ℕ × Bool) :
    FreeGroup.mk u • vx hm (w, t) = vx hm (u ++ w, t) :=
  Subtype.ext (pv_smul u w t).symm

private theorem smul_vx' (g : FreeGroup (Fin n)) (w : Word n) (t : ℕ × Bool) :
    g • vx hm (w, t) = vx hm (g.toWord ++ w, t) := by
  rw [← smul_vx, mk_toWord]

private theorem vx_mod (w : Word n) (j : ℕ) (b : Bool) : vx hm (w, j % cm C, b) = vx hm (w, j, b) :=
  vx_eq_iff.2 (pv_mod w j b)

private theorem ct_single (s : Sy n) (e : FreeGroup (Fin n) × Fin (cm C)) :
    ct hm [s] e = if ed hm s = e then 1 else 0 := by
  unfold ct cnt
  by_cases h : ed hm s = e <;> simp [h]

private theorem ed_nil (j : Fin (cm C)) (b : Bool) : ed hm (([], (j : ℕ), b) : Sy n) = (1, j) := by
  simp only [ed, ← one_eq_mk]
  exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt j.2))

section Rep

variable {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {A : List (Word n)}
  (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i []))

include hA in
private theorem conn_vx (h1 : chk1 A C = true) (h2 : chk2 A C = true) (h : Vx hm → Prop)
    (hh : ∀ (g : FreeGroup (Fin n)) (j : Fin (cm C)), h (g • vx hm ([], (j : ℕ), false)) ↔
      h (g • vx hm ([], (j : ℕ), true))) (x y : Sy n) : h (vx hm x) → h (vx hm y) := by
  have key := total hA hm h1 h2 (R := fun x y => ∀ h : Vx hm → Prop,
    (∀ (g : FreeGroup (Fin n)) (j : Fin (cm C)), h (g • vx hm ([], (j : ℕ), false)) ↔
      h (g • vx hm ([], (j : ℕ), true))) → (h (vx hm x) ↔ h (vx hm y)))
    (fun x y H h hh => (H h hh).symm) (fun x y z H H' h hh => (H h hh).trans (H' h hh))
    (fun x y hxy h _ => by
      unfold eqfB at hxy
      rw [Bool.and_eq_true, eqvB_iff_pv (hm := hm)] at hxy
      rw [vx_eq_iff.2 hxy.1])
    (by
      rintro ⟨w, j, b⟩ h hh
      have h3 := hh (FreeGroup.mk w) (idx hm j)
      have h4 : ∀ b, FreeGroup.mk w • vx hm ([], ((idx hm j : Fin (cm C)) : ℕ), b) =
          vx hm (w, j, b) := by
        intro b
        rw [smul_vx, List.append_nil]; exact vx_mod w j b
      rw [h4, h4] at h3
      cases b
      · exact h3
      · exact h3.symm)
    (by
      rintro u ⟨w, t⟩ ⟨w', t'⟩ H h hh
      have h3 := H (fun v => h (FreeGroup.mk u • v)) (fun g j => by
        rw [← mul_smul, ← mul_smul]; exact hh _ j)
      simp only [smul_vx] at h3
      exact h3) x y h hh
  exact key.1

-- The tree of a certificate that passes the first two tests.
private noncomputable def tree (h1 : chk1 A C = true) (h2 : chk2 A C = true) :
    Tree (FreeGroup (Fin n)) (Vx hm) (Fin (cm C)) where
  o j := vx hm ([], (j : ℕ), false)
  t j := vx hm ([], (j : ℕ), true)
  side j v := decide (v.1 (1, j) ≠ pv hm ([], (j : ℕ), false) (1, j))
  side_o j := by
    rw [decide_eq_false_iff_not, not_not]; rfl
  side_t j := by
    rw [decide_eq_true_eq]
    have h3 : (vx hm (([], (j : ℕ), true) : Sy n)).1 =
        pv hm ([], (j : ℕ), false) + ct hm [(([], (j : ℕ), false) : Sy n)] :=
      pv_flp (hm := hm) ([], (j : ℕ), false)
    rw [h3, Pi.add_apply, ct_single, ed_nil, ite_eq_left rfl]
    intro h4
    have h5 : (1 : ZMod 2) = 0 := by
      simpa using congrArg (fun z => z - pv hm ([], (j : ℕ), false) (1, j)) h4
    exact absurd h5 (by decide)
  side_eq j i g hne := by
    rw [smul_vx', smul_vx', List.append_nil]
    have h3 : (vx hm ((g.toWord, (i : ℕ), true) : Sy n)).1 =
        pv hm (g.toWord, (i : ℕ), false) + ct hm [((g.toWord, (i : ℕ), false) : Sy n)] :=
      pv_flp (hm := hm) (g.toWord, (i : ℕ), false)
    have h4 : ed hm ((g.toWord, (i : ℕ), false) : Sy n) = (g, i) := by
      simp only [ed, mk_toWord]
      exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt i.2))
    rw [h3, Pi.add_apply, ct_single, h4, ite_eq_right hne, add_zero]
    rfl
  conn h hh x y := by
    obtain ⟨_, s, rfl⟩ := x
    obtain ⟨_, s', rfl⟩ := y
    exact conn_vx hA h1 h2 h hh s s'

private theorem sideB_eq (j : Fin (cm C)) (s : Sy n) :
    sideB C j s = decide (pv hm s (1, j) ≠ pv hm ([], (j : ℕ), false) (1, j)) := by
  have h3 : key C (([], (j : ℕ), false) : Sy n) = ([], (j : ℕ)) := by
    simp [key, Nat.mod_eq_of_lt j.2]
  unfold sideB
  rw [← h3, occ_eq hm, ed_nil]
  set L := pos C s ++ pos C ([], (j : ℕ), false) with hL
  have h4 : (cnt hm L (1, j) : ZMod 2) = pv hm s (1, j) + pv hm ([], (j : ℕ), false) (1, j) := by
    have : ct hm L = pv hm s + pv hm ([], (j : ℕ), false) := ct_append _ _
    exact congrFun this (1, j)
  have h5 : cnt hm L (1, j) % 2 = 1 ↔ pv hm s (1, j) ≠ pv hm ([], (j : ℕ), false) (1, j) := by
    have h6 : (cnt hm L (1, j) : ZMod 2) = 0 ↔ cnt hm L (1, j) % 2 = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_iff_mod_eq_zero
    have h7 : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    rw [h4, h7] at h6
    rw [ne_eq, h6]; omega
  exact decide_eq_decide.2 h5

-- The representative of a certificate that passes the first four tests.
private noncomputable def rep (h1 : chk1 A C = true) (h2 : chk2 A C = true) (h3 : chk3 A C = true)
    (h4 : chk4 C = true) : Rep φ (Fin (cm C)) where
  V := Vx hm
  T := tree hA h1 h2
  f v := vx hm (fs A C v.2.choose)
  f_smul g v := by
    obtain ⟨_, ⟨w, t⟩, rfl⟩ := v
    have key : ∀ (v : Vx hm) (s : Sy n), v = vx hm s →
        vx hm (fs A C v.2.choose) = vx hm (fs A C s) := by
      intro v s hv
      refine vx_eq_iff.2 (pv_fs_congr hA h1 h2 h3 ?_)
      rw [← v.2.choose_spec, hv]; rfl
    have e1 := key _ _ (smul_vx' (hm := hm) g w t)
    have e2 := key _ (w, t) rfl
    have e3 : vx hm (fs A C (g.toWord ++ w, t)) = φ g • vx hm (fs A C (w, t)) := by
      rw [fs_append, ← smul_vx, mk_sbst hA, mk_toWord]
    exact e1.trans (e3.trans (congrArg (φ g • ·) e2.symm))
  thick := by
    rintro v ⟨h, j⟩ c
    obtain ⟨_, ⟨w, j', b⟩, rfl⟩ := v
    unfold chk4 at h4
    rw [List.all_eq_true] at h4
    have h5 := h4 j (List.mem_range.2 j.2)
    rw [List.all_eq_true] at h5
    have h6 := h5 (j' % cm C) (List.mem_range.2 (Nat.mod_lt _ hm))
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at h6
    obtain ⟨⟨⟨h7, h8⟩, h9⟩, h10⟩ := h6
    have h11 : ∃ w₀ : Word n, sideB C j (w₀, j' % cm C, b) = c := by
      cases b <;> cases c
      · obtain ⟨w₀, -, h⟩ := h8; exact ⟨w₀, h⟩
      · obtain ⟨w₀, -, h⟩ := h7; exact ⟨w₀, h⟩
      · obtain ⟨w₀, -, h⟩ := h10; exact ⟨w₀, h⟩
      · obtain ⟨w₀, -, h⟩ := h9; exact ⟨w₀, h⟩
    obtain ⟨w₀, h12⟩ := h11
    refine ⟨h * FreeGroup.mk w₀ * (FreeGroup.mk w)⁻¹, ?_⟩
    have h13 : h⁻¹ • ((h * FreeGroup.mk w₀ * (FreeGroup.mk w)⁻¹) • vx hm (w, j', b)) =
        vx hm (w₀, j' % cm C, b) := by
      have e1 : vx hm (w, j', b) = FreeGroup.mk w • vx hm ([], j', b) := by
        rw [smul_vx, List.append_nil]
      rw [e1, ← mul_smul, ← mul_smul, vx_mod]
      have e2 : h⁻¹ * (h * FreeGroup.mk w₀ * (FreeGroup.mk w)⁻¹) * FreeGroup.mk w =
          FreeGroup.mk w₀ := by group
      rw [e2, smul_vx, List.append_nil]
    change (tree hA h1 h2).side j (h⁻¹ • ((h * FreeGroup.mk w₀ * (FreeGroup.mk w)⁻¹) •
      vx hm (w, j', b))) = c
    rw [h13, ← h12, sideB_eq (hm := hm)]
    rfl

private theorem isP_of_pathV {r : Rep φ (Fin (cm C))} (hv : ∀ x y : Sy n, pv hm x = pv hm y →
    vt hm r x = vt hm r y) {x y : Sy n} {L : List (Sy n)} (h : pathV C x L y = true) :
    IsP hm r (vt hm r x) L (vt hm r y) := by
  unfold pathV at h
  induction L generalizing x with
  | nil =>
    rw [List.all_eq_true] at h
    exact hv _ _ ((eqvB_iff_pv x y).1 (h 0 (by simp)))
  | cons s L ih =>
    rw [List.all_eq_true] at h
    refine ⟨hv _ _ ((eqvB_iff_pv x s).1 (h 0 (by simp))), ih (x := flp s) ?_⟩
    rw [List.all_eq_true]
    intro k hk
    exact h (k + 1) (by simpa using hk)

private theorem pathV_of_pathF {x y : Sy n} {L : List (Sy n)} (h : pathF A C x L y = true) :
    pathV C x L y = true := by
  unfold pathF at h
  unfold pathV
  rw [List.all_eq_true] at h ⊢
  intro k hk
  have := h k hk
  unfold eqfB at this
  rw [Bool.and_eq_true] at this
  exact this.1

include hA in
-- Let the words in `A` represent the images of the generators under `φ`. A certificate with at
-- least one orbit of edges that passes the first four tests fits a representative of `φ`.
public theorem exists_fits (hm : 0 < cm C) (h1 : chk1 A C = true) (h2 : chk2 A C = true)
    (h3 : chk3 A C = true) (h4 : chk4 C = true) : ∃ r : Rep φ (Fin (cm C)), Fits hm r := by
  let r : Rep φ (Fin (cm C)) := rep (hm := hm) hA h1 h2 h3 h4
  have hvt : ∀ s : Sy n, vt hm r s = (vx hm s : Vx hm) := by
    rintro ⟨w, j, b⟩
    have h5 : ∀ b,
        r.org (idx hm j, b) = (vx hm ([], ((idx hm j : Fin (cm C)) : ℕ), b) : Vx hm) := by
      intro b; cases b <;> rfl
    unfold vt
    simp only
    rw [h5]
    have h6 := smul_vx (hm := hm) w [] (((idx hm j : Fin (cm C)) : ℕ), b)
    rw [List.append_nil] at h6
    exact h6.trans (vx_mod w j b)
  have hv : ∀ x y : Sy n, pv hm x = pv hm y → vt hm r x = vt hm r y := by
    intro x y hxy
    rw [hvt, hvt]; exact vx_eq_iff.2 hxy
  have hf : ∀ s : Sy n, r.f (vt hm r s) = vt hm r (fs A C s) := by
    intro s
    rw [hvt, hvt]
    refine vx_eq_iff.2 (pv_fs_congr hA h1 h2 h3 ?_)
    exact ((vx hm s).2.choose_spec).symm
  refine ⟨r, fun i => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · unfold chk1 at h1
    rw [List.all_eq_true] at h1
    have h5 := isP_of_pathV hv (pathV_of_pathF (h1 i (List.mem_finRange i)))
    have h6 : vt hm r ([(i, true)], 0, false) = of i • vt hm r s₀ := vt_smul [(i, true)] (0, false)
    rwa [h6] at h5
  · unfold chk2 at h2
    rw [List.all_eq_true] at h2
    exact isP_of_pathV hv (pathV_of_pathF (h2 j (List.mem_range.2 hj)))
  · unfold chk3 at h3
    rw [List.all_eq_true] at h3
    have h5 := h3 j (List.mem_range.2 hj)
    rw [Bool.and_eq_true] at h5
    refine ⟨by simpa using h5.1, ?_⟩
    rw [hf, hf]
    exact isP_of_pathV hv h5.2

end Rep

end MetaMathlibExt.FreeSplitting.Internal.Cert
