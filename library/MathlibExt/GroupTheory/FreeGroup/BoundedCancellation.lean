/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-!
# Bounded cancellation for injective homomorphisms of free groups

An injective homomorphism `φ` from a free group of finite rank to a free group cancels a bounded
amount: if the product `u * v` is reduced as written, then in `φ u * φ v` the number of cancelled
letters is at most twice the total length of the images of the free generators.
-/

namespace FreeGroup

variable {V E β : Type*}

/-- The origin of a directed edge of a graph with initial and terminal vertex maps `s` and `t`. -/
private def orig (s t : E → V) (a : E × Bool) : V := if a.2 then s a.1 else t a.1

/-- The terminus of a directed edge. -/
private def term (s t : E → V) (a : E × Bool) : V := if a.2 then t a.1 else s a.1

/-- The opposite directed edge. -/
private def opp (a : E × Bool) : E × Bool := (a.1, !a.2)

/-- `Walk s t S u L v` means that the list `L` of directed edges, all in `S`, is an edge path
from `u` to `v`. -/
private def Walk (s t : E → V) (S : Finset E) : V → List (E × Bool) → V → Prop
  | u, [], v => u = v
  | u, a :: L, v => orig s t a = u ∧ a.1 ∈ S ∧ Walk s t S (term s t a) L v

private theorem orig_opp (s t : E → V) (a : E × Bool) : orig s t (opp a) = term s t a := by
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

private theorem term_opp (s t : E → V) (a : E × Bool) : term s t (opp a) = orig s t a := by
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

private theorem walk_append {s t : E → V} {S : Finset E} {u v : V} {L M : List (E × Bool)} :
    Walk s t S u (L ++ M) v ↔ ∃ m, Walk s t S u L m ∧ Walk s t S m M v := by
  induction L generalizing u with
  | nil => simp [Walk]
  | cons a L ih =>
    simp only [List.cons_append, Walk, ih]
    constructor
    · rintro ⟨h1, h2, m, h3, h4⟩
      exact ⟨m, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨m, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, m, h3, h4⟩

private theorem walk_unique {s t : E → V} {S : Finset E} {u v v' : V} {L : List (E × Bool)}
    (h : Walk s t S u L v) (h' : Walk s t S u L v') : v = v' := by
  induction L generalizing u with
  | nil => exact h.symm.trans h'
  | cons a L ih => exact ih h.2.2 h'.2.2

private theorem walk_invRev {s t : E → V} {S : Finset E} {u v : V} {L : List (E × Bool)}
    (h : Walk s t S u L v) : Walk s t S v (invRev L) u := by
  induction L generalizing u with
  | nil => exact h.symm
  | cons a L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    have : invRev (a :: L) = invRev L ++ [opp a] := by simp [invRev, opp]
    rw [this, walk_append]
    exact ⟨_, ih h3, orig_opp s t a, h2, (term_opp s t a).trans h1⟩

private theorem walk_step {s t : E → V} {S : Finset E} {u v : V} {L M : List (E × Bool)}
    (h : Red.Step L M) (hL : Walk s t S u L v) : Walk s t S u M v := by
  cases h with
  | @not L₁ L₂ x b =>
    rw [walk_append] at hL ⊢
    obtain ⟨m, h1, h2, -, h4, -, h6⟩ := hL
    refine ⟨m, h1, ?_⟩
    have e : term s t (x, !b) = m := by
      rw [← h2]
      exact term_opp s t (x, b)
    rwa [e] at h6

private theorem walk_reduce [DecidableEq E] {s t : E → V} {S : Finset E} {u v : V}
    {L : List (E × Bool)} (hL : Walk s t S u L v) : Walk s t S u (reduce L) v := by
  have h : Red L (reduce L) := reduce.red
  generalize reduce L = M at h ⊢
  induction h with
  | refl => exact hL
  | tail _ hs ih => exact walk_step hs ih

/-- Cancellation in a product of two reduced words. -/
private theorem exists_cancel {α : Type*} {P Q : List (α × Bool)}
    (hP : IsReduced P) (hQ : IsReduced Q) : ∃ P' C Q', P = P' ++ C ∧ Q = invRev C ++ Q' ∧
      IsReduced (P' ++ Q') := by
  induction Q generalizing P with
  | nil => exact ⟨P, [], [], by simp, by simp, by simpa using hP⟩
  | cons b Q ih =>
    rcases List.eq_nil_or_concat P with rfl | ⟨P₀, a, rfl⟩
    · exact ⟨[], [], b :: Q, by simp, by simp, by simpa using hQ⟩
    · by_cases hab : b = opp a
      · obtain ⟨P', C, Q', h1, h2, h3⟩ := ih (P := P₀)
          (hP.infix (by simpa using List.infix_append [] P₀ [a])) (List.IsChain.tail hQ)
        refine ⟨P', C ++ [a], Q', by simp [h1], ?_, h3⟩
        rw [h2, hab]
        simp [invRev, opp]
      · refine ⟨P₀ ++ [a], [], b :: Q, by simp, by simp, ?_⟩
        have : IsReduced (([a] : List (α × Bool)) ++ b :: Q) := by
          refine List.isChain_cons_cons.2 ⟨fun h => ?_, hQ⟩
          by_contra h'
          refine hab (Prod.ext h.symm ?_)
          cases ha : a.2 <;> cases hb : b.2 <;> simp_all [opp]
        simpa using IsReduced.append_overlap (by simpa using hP) this (by simp)

private theorem norm_mk_of_isReduced {α : Type*} [DecidableEq α] {L : List (α × Bool)}
    (h : IsReduced L) : norm (mk L) = L.length := by
  rw [norm, toWord_mk, h.reduce_eq]

section Fold

variable [DecidableEq E]

/-- The edge map of the fold of the edge `e₂` onto the edge `e₁`. -/
private def foldE (e₁ e₂ : E) (a : E × Bool) : E × Bool := (if a.1 = e₂ then e₁ else a.1, a.2)

/-- Two consecutive directed edges which cancel after the fold. -/
private def Pair (e₁ e₂ : E) (a b : E × Bool) : Prop :=
  a.1 ≠ b.1 ∧ (foldE e₁ e₂ a).1 = (foldE e₁ e₂ b).1 ∧ a.2 ≠ b.2

private instance (e₁ e₂ : E) (a b : E × Bool) : Decidable (Pair e₁ e₂ a b) := by
  unfold Pair; infer_instance

/-- The reduced image of a reduced path under the fold. -/
private def tight (e₁ e₂ : E) : List (E × Bool) → List (E × Bool)
  | [] => []
  | [a] => [foldE e₁ e₂ a]
  | a :: b :: l => if Pair e₁ e₂ a b then tight e₁ e₂ l
      else foldE e₁ e₂ a :: tight e₁ e₂ (b :: l)

/-- The number of cancelling pairs. -/
private def npairs (e₁ e₂ : E) : List (E × Bool) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if Pair e₁ e₂ a b then 1 else 0) + npairs e₁ e₂ (b :: l)

private theorem npairs_append_le (e₁ e₂ : E) (p q : List (E × Bool)) :
    npairs e₁ e₂ (p ++ q) ≤ npairs e₁ e₂ p + npairs e₁ e₂ q + 1 := by
  induction p with
  | nil => simp [npairs]
  | cons a p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => simp [npairs]
      | cons b q =>
        simp only [List.cons_append, List.nil_append, npairs]
        split_ifs <;> omega
    | cons b p =>
      simp only [List.cons_append, npairs] at ih ⊢
      omega

private theorem mk_tight (e₁ e₂ : E) (L : List (E × Bool)) :
    mk (tight e₁ e₂ L) = mk (L.map (foldE e₁ e₂)) := by
  fun_induction tight e₁ e₂ L with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b l h ih =>
    rw [ih]
    have : foldE e₁ e₂ b = ((foldE e₁ e₂ a).1, !(foldE e₁ e₂ a).2) := by
      refine Prod.ext h.2.1.symm ?_
      have h2 := h.2.2
      change b.2 = !a.2
      cases ha : a.2 <;> cases hb : b.2 <;> simp_all
    rw [List.map_cons, List.map_cons, this]
    symm
    exact Quot.sound (Red.Step.not (L₁ := []) (x := (foldE e₁ e₂ a).1) (b := (foldE e₁ e₂ a).2))
  | case4 a b l h ih =>
    rw [List.map_cons, ← List.singleton_append, ← mul_mk, ih, mul_mk]
    rfl

/-- In a path of a graph in which the fold identifies two different vertices, a cancelling pair
passes from one of these vertices to the other. -/
private theorem pair_cases {s t : E → V} {d d' a b : E × Bool} (hO : orig s t d = orig s t d')
    (hb : d.2 = d'.2) (hT : term s t d ≠ term s t d') (h : Pair d.1 d'.1 a b)
    (hab : term s t a = orig s t b) : (a = opp d ∧ b = d') ∨ (a = opp d' ∧ b = d) := by
  obtain ⟨e, c⟩ := d
  obtain ⟨e', c'⟩ := d'
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  obtain ⟨h1, h2, h3⟩ := h
  simp only [foldE] at h1 h2 h3 hb
  subst hb
  by_cases hx : x = e' <;> by_cases hy : y = e' <;> simp only [hx, hy, ite_true, ite_false] at h2
  · exact absurd (hx.trans hy.symm) h1
  · subst hx
    subst h2
    right
    cases c <;> cases i <;> cases j <;> simp_all [opp, orig, term]
  · subst hy
    subst h2
    left
    cases c <;> cases i <;> cases j <;> simp_all [opp, orig, term]
  · exact absurd h2 h1

variable {s t : E → V} {S : Finset E}

private theorem not_pair_after {d d' : E × Bool} (hO : orig s t d = orig s t d')
    (hb : d.2 = d'.2) (hT : term s t d ≠ term s t d') {a b z : E × Bool} {l : List (E × Bool)}
    {u v : V} (hw : Walk s t S u (a :: b :: z :: l) v) (h : Pair d.1 d'.1 a b) :
    ¬ Pair d.1 d'.1 b z := by
  intro h'
  obtain ⟨-, -, h1, -, h2, -⟩ := hw
  rcases pair_cases hO hb hT h h1.symm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
  rcases pair_cases hO hb hT h' h2.symm with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
  · have := congrArg Prod.snd h3
    simp [opp, hb] at this

private theorem rel_of_not_pair {e₁ e₂ : E} {a b : E × Bool} {l : List (E × Bool)}
    (hr : IsReduced (a :: b :: l)) (h : ¬ Pair e₁ e₂ a b) :
    (foldE e₁ e₂ a).1 = (foldE e₁ e₂ b).1 → (foldE e₁ e₂ a).2 = (foldE e₁ e₂ b).2 := by
  intro h1
  by_contra h2
  by_cases h3 : a.1 = b.1
  · exact h2 ((List.isChain_cons_cons.1 hr).1 h3)
  · exact h ⟨h3, h1, h2⟩

private theorem isReduced_tight {d d' : E × Bool} (hO : orig s t d = orig s t d')
    (hb : d.2 = d'.2) (hT : term s t d ≠ term s t d') (L : List (E × Bool)) :
    ∀ u v, Walk s t S u L v → IsReduced L → IsReduced (tight d.1 d'.1 L) := by
  fun_induction tight d.1 d'.1 L with
  | case1 => intro u v _ _; exact IsReduced.nil
  | case2 a => intro u v _ _; exact IsReduced.singleton
  | case3 a b l h ih =>
    intro u v hw hr
    exact ih _ v hw.2.2.2.2 (List.IsChain.tail (List.IsChain.tail hr))
  | case4 a b l h ih =>
    intro u v hw hr
    have hr' : IsReduced (b :: l) := List.IsChain.tail hr
    have h1 := ih _ v hw.2.2 hr'
    cases l with
    | nil => exact List.isChain_cons_cons.2 ⟨rel_of_not_pair hr h, h1⟩
    | cons c l =>
      by_cases hbc : Pair d.1 d'.1 b c
      · rw [tight, ite_eq_left hbc] at h1 ⊢
        cases l with
        | nil => exact IsReduced.singleton
        | cons z l =>
          -- the path turns at the fold: `a`, then the cancelling pair `b, c`, then `z`
          have hz : ∀ y l', l = y :: l' → ¬ Pair d.1 d'.1 z y := by
            rintro y l' rfl hzy
            have hw' := hw.2.2.2.2
            have e1 : term s t c = orig s t z := hw'.2.2.1.symm
            have e2 := hw'.2.2.2.2.1
            have hcz := (List.isChain_cons_cons.1 (List.IsChain.tail hr')).1
            rcases pair_cases hO hb hT hbc hw.2.2.2.2.1.symm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
            rcases pair_cases hO hb hT hzy e2.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · rw [orig_opp] at e1
              exact hT e1.symm
            · simp [opp] at hcz
            · simp [opp] at hcz
            · rw [orig_opp] at e1
              exact hT e1
          have hhead : tight d.1 d'.1 (z :: l) = foldE d.1 d'.1 z :: tight d.1 d'.1 l := by
            cases l with
            | nil => rfl
            | cons y l' => rw [tight, ite_eq_right (hz y l' rfl)]
          rw [hhead] at h1 ⊢
          refine List.isChain_cons_cons.2 ⟨fun e => ?_, h1⟩
          by_contra hne
          have w1 : term s t a = orig s t b := hw.2.2.1.symm
          have w2 : term s t c = orig s t z := hw.2.2.2.2.2.2.1.symm
          have r1 := (List.isChain_cons_cons.1 hr).1
          have r2 := (List.isChain_cons_cons.1 (List.IsChain.tail hr')).1
          obtain ⟨e₁, c₁⟩ := d
          obtain ⟨e₂, c₂⟩ := d'
          obtain ⟨x, i⟩ := a
          obtain ⟨y, j⟩ := z
          simp only at hb
          subst hb
          simp only [foldE] at e hne
          rcases pair_cases hO rfl hT hbc hw.2.2.2.2.1.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          by_cases hx : x = e₂ <;> by_cases hy : y = e₂ <;>
          simp only [hx, hy, ite_true, ite_false] at e <;>
          cases c₁ <;> cases i <;> cases j <;> simp_all [opp, orig, term]
      · have hhead : tight d.1 d'.1 (b :: c :: l) =
            foldE d.1 d'.1 b :: tight d.1 d'.1 (c :: l) := by
          rw [tight, ite_eq_right hbc]
        rw [hhead] at h1 ⊢
        exact List.isChain_cons_cons.2 ⟨rel_of_not_pair hr h, h1⟩

private theorem length_tight {d d' : E × Bool} (hO : orig s t d = orig s t d')
    (hb : d.2 = d'.2) (hT : term s t d ≠ term s t d') (L : List (E × Bool)) :
    ∀ u v, Walk s t S u L v → IsReduced L →
      (tight d.1 d'.1 L).length + 2 * npairs d.1 d'.1 L = L.length := by
  fun_induction tight d.1 d'.1 L with
  | case1 => intro u v _ _; rfl
  | case2 a => intro u v _ _; rfl
  | case3 a b l h ih =>
    intro u v hw hr
    have h1 := ih _ v hw.2.2.2.2 (List.IsChain.tail (List.IsChain.tail hr))
    cases l with
    | nil => simp_all [npairs]
    | cons z l =>
      have h2 := not_pair_after hO hb hT hw h
      simp only [npairs, h, h2, ite_true, ite_false, List.length_cons] at h1 ⊢
      omega
  | case4 a b l h ih =>
    intro u v hw hr
    have h1 := ih _ v hw.2.2 (List.IsChain.tail hr)
    simp only [npairs, h, ite_false, List.length_cons] at h1 ⊢
    omega

/-- A closed path whose label is trivial is trivial in the free group on the edges. -/
private def Faithful (s t : E → V) (S : Finset E) (lab : E → β) : Prop :=
  ∀ u L, Walk s t S u L u → map lab (mk L) = 1 → mk L = 1

/-- The vertex identification of the fold. -/
private noncomputable def foldV (x y v : V) : V := open Classical in if v = y then x else v

private theorem map_foldE (lab : E → β) {e₁ e₂ : E} (h : lab e₁ = lab e₂) (L : List (E × Bool)) :
    map lab (mk (L.map (foldE e₁ e₂))) = map lab (mk L) := by
  rw [map.mk, map.mk, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, foldE]
  split_ifs with h' <;> simp [*]

private theorem foldV_left (x y : V) : foldV x y x = x := by simp [foldV]

private theorem foldV_right (x y : V) : foldV x y y = x := by simp [foldV]

omit [DecidableEq E] in
private theorem orig_comp (f : V → V) (a : E × Bool) :
    orig (f ∘ s) (f ∘ t) a = f (orig s t a) := by
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

omit [DecidableEq E] in
private theorem term_comp (f : V → V) (a : E × Bool) :
    term (f ∘ s) (f ∘ t) a = f (term s t a) := by
  obtain ⟨e, b⟩ := a
  cases b <;> rfl

private theorem foldE_cases (d d' : E × Bool) (hb : d.2 = d'.2) (a : E × Bool) :
    foldE d.1 d'.1 a = a ∨ (foldE d.1 d'.1 a = d ∧ a = d') ∨
      (foldE d.1 d'.1 a = opp d ∧ a = opp d') := by
  obtain ⟨e, c⟩ := d
  obtain ⟨e', c'⟩ := d'
  obtain ⟨x, i⟩ := a
  simp only at hb
  subst hb
  by_cases hx : x = e' <;> cases c <;> cases i <;> simp [foldE, opp, hx]

private theorem foldV_orig {d d' : E × Bool} (hO : orig s t d = orig s t d') (hb : d.2 = d'.2)
    (a : E × Bool) : orig (foldV (term s t d) (term s t d') ∘ s)
      (foldV (term s t d) (term s t d') ∘ t) (foldE d.1 d'.1 a) =
      foldV (term s t d) (term s t d') (orig s t a) := by
  rw [orig_comp]
  rcases foldE_cases d d' hb a with h | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [h]
  · rw [h, hO]
  · rw [h, orig_opp, orig_opp, foldV_left, foldV_right]

private theorem foldV_term {d d' : E × Bool} (hO : orig s t d = orig s t d') (hb : d.2 = d'.2)
    (a : E × Bool) : term (foldV (term s t d) (term s t d') ∘ s)
      (foldV (term s t d) (term s t d') ∘ t) (foldE d.1 d'.1 a) =
      foldV (term s t d) (term s t d') (term s t a) := by
  rw [term_comp]
  rcases foldE_cases d d' hb a with h | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [h]
  · rw [h, foldV_left, foldV_right]
  · rw [h, term_opp, term_opp, hO]

private theorem mk_cancel {α : Type*} (e : α) (c : Bool) : mk [(e, !c), (e, c)] = 1 := by
  rw [← inv_mul_cancel (mk [(e, c)]), inv_mk, mul_mk]
  rfl

private theorem walk_fold {d d' : E × Bool} (hO : orig s t d = orig s t d') (hb : d.2 = d'.2)
    (hd : d.1 ∈ S) (hne : d.1 ≠ d'.1) {u v : V} {L : List (E × Bool)} (h : Walk s t S u L v) :
    Walk (foldV (term s t d) (term s t d') ∘ s) (foldV (term s t d) (term s t d') ∘ t)
      (S.erase d'.1) (foldV (term s t d) (term s t d') u) (L.map (foldE d.1 d'.1))
      (foldV (term s t d) (term s t d') v) := by
  induction L generalizing u with
  | nil => exact congrArg _ h
  | cons a L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [foldV_orig hO hb, h1]
    · simp only [foldE, Finset.mem_erase]
      split_ifs with h' <;> simp_all
    · rw [foldV_term hO hb]
      exact ih h3

private theorem connect {d d' : E × Bool} (hO : orig s t d = orig s t d') (hb : d.2 = d'.2)
    (hd : d.1 ∈ S) (hd' : d'.1 ∈ S) (hne : d.1 ≠ d'.1) {u w : V}
    (h : foldV (term s t d) (term s t d') u = foldV (term s t d) (term s t d') w) :
    ∃ K, Walk s t S u K w ∧ mk (K.map (foldE d.1 d'.1)) = 1 := by
  by_cases huw : u = w
  · exact ⟨[], huw, rfl⟩
  unfold foldV at h
  split_ifs at h with h1 h2 h2
  · exact absurd (h1.trans h2.symm) huw
  · refine ⟨[opp d', d], ⟨(orig_opp s t d').trans h1.symm, hd', ?_, hd, h⟩, ?_⟩
    · rw [term_opp, hO]
    · have : [opp d', d].map (foldE d.1 d'.1) = [(d.1, !d.2), (d.1, d.2)] := by
        simp [foldE, opp, hne, hb]
      rw [this, mk_cancel]
  · refine ⟨[opp d, d'], ⟨(orig_opp s t d).trans h.symm, hd, ?_, hd', h2.symm⟩, ?_⟩
    · rw [term_opp, hO]
    · have : [opp d, d'].map (foldE d.1 d'.1) = [(d.1, !d.2), (d.1, d.2)] := by
        simp [foldE, opp, hne, hb]
      rw [this, mk_cancel]
  · exact absurd h huw

private theorem lift_walk {d d' : E × Bool} (hO : orig s t d = orig s t d') (hb : d.2 = d'.2)
    (hd : d.1 ∈ S) (hd' : d'.1 ∈ S) (hne : d.1 ≠ d'.1) (L : List (E × Bool)) :
    ∀ u v', Walk (foldV (term s t d) (term s t d') ∘ s) (foldV (term s t d) (term s t d') ∘ t)
      (S.erase d'.1) (foldV (term s t d) (term s t d') u) L v' →
      ∃ v M, foldV (term s t d) (term s t d') v = v' ∧ Walk s t S u M v ∧
        mk (M.map (foldE d.1 d'.1)) = mk L := by
  induction L with
  | nil => exact fun u v' h => ⟨u, [], h, rfl, rfl⟩
  | cons a L ih =>
    rintro u v' ⟨h1, h2, h3⟩
    obtain ⟨h2a, h2b⟩ := Finset.mem_erase.1 h2
    have hfa : foldE d.1 d'.1 a = a := by simp [foldE, h2a]
    have e1 := foldV_orig hO hb a
    have e2 := foldV_term hO hb a
    rw [hfa] at e1 e2
    obtain ⟨K, hK, hK1⟩ := connect hO hb hd hd' hne (h1.symm.trans e1)
    rw [e2] at h3
    obtain ⟨v, M, h4, h5, h6⟩ := ih _ v' h3
    refine ⟨v, K ++ a :: M, h4, walk_append.2 ⟨_, hK, rfl, h2b, h5⟩, ?_⟩
    rw [List.map_append, ← mul_mk, hK1, one_mul, List.map_cons, hfa, ← List.singleton_append,
      ← mul_mk, h6, mul_mk, List.singleton_append]

private theorem faithful_fold {lab : E → β} (h : Faithful s t S lab) {d d' : E × Bool}
    (hO : orig s t d = orig s t d') (hb : d.2 = d'.2) (hd : d.1 ∈ S) (hd' : d'.1 ∈ S)
    (hne : d.1 ≠ d'.1) (hlab : lab d.1 = lab d'.1) :
    Faithful (foldV (term s t d) (term s t d') ∘ s) (foldV (term s t d) (term s t d') ∘ t)
      (S.erase d'.1) lab := by
  intro u' L hL hlabL
  cases L with
  | nil => rfl
  | cons a L =>
    have hu : ∃ u, foldV (term s t d) (term s t d') u = u' := by
      obtain ⟨h1, h2, -⟩ := hL
      have hfa : foldE d.1 d'.1 a = a := by simp [foldE, (Finset.mem_erase.1 h2).1]
      have e1 := foldV_orig hO hb a
      rw [hfa] at e1
      exact ⟨_, e1.symm.trans h1⟩
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, M, h1, h2, h3⟩ := lift_walk hO hb hd hd' hne _ u _ hL
    obtain ⟨K, hK, hK1⟩ := connect hO hb hd hd' hne h1
    have h4 : map lab (mk (M ++ K)) = 1 := by
      rw [← mul_mk, _root_.map_mul, ← map_foldE lab hlab M, ← map_foldE lab hlab K, h3, hK1,
        hlabL, _root_.map_one, mul_one]
    have h5 := h u _ (walk_append.2 ⟨v, h2, hK⟩) h4
    have h6 : mk ((M ++ K).map (foldE d.1 d'.1)) = 1 := by
      have : ∀ N : List (E × Bool), mk (N.map (foldE d.1 d'.1)) =
          map (fun e => if e = d'.1 then d.1 else e) (mk N) := fun N => by
        rw [map.mk]; rfl
      rw [this, h5, _root_.map_one]
    rw [List.map_append, ← mul_mk, hK1, h3, mul_one] at h6
    exact h6

omit [DecidableEq E] in
/-- Bounded cancellation for the label map of a faithful labelled graph: products of paths lose at
most two letters for each edge. -/
private theorem cancel_graph [DecidableEq β] {lab : E → β} (m : ℕ) :
    ∀ (S : Finset E) (s t : E → V), S.card = m → Faithful s t S lab →
      ∀ (p q : List (E × Bool)) (u v : V), Walk s t S u (p ++ q) v → IsReduced (p ++ q) →
        norm (map lab (mk p)) + norm (map lab (mk q)) ≤ norm (map lab (mk (p ++ q))) + 2 * m := by
  classical
  induction m with
  | zero =>
    intro S s t hS _ p q u v hw _
    have hnil : p ++ q = [] := by
      cases hpq : p ++ q with
      | nil => rfl
      | cons a L =>
        rw [hpq] at hw
        have := hw.2.1
        rw [Finset.card_eq_zero.1 hS] at this
        simp at this
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hnil
    simp [← one_eq_mk]
  | succ m ih =>
    intro S s t hS hF p q u v hw hr
    by_cases hfold : ∃ d d' : E × Bool, d.1 ∈ S ∧ d'.1 ∈ S ∧ d.1 ≠ d'.1 ∧ d.2 = d'.2 ∧
        orig s t d = orig s t d' ∧ lab d.1 = lab d'.1
    · obtain ⟨d, d', hd, hd', hne, hb, hO, hlab⟩ := hfold
      have hT : term s t d ≠ term s t d' := by
        intro hT
        have h1 : Walk s t S (term s t d) [opp d, d'] (term s t d) :=
          ⟨orig_opp s t d, hd, by rw [term_opp, hO], hd', hT.symm⟩
        have h2 : map lab (mk [opp d, d']) = 1 := by
          rw [map.mk, ← mk_cancel (lab d.1) d.2]
          simp [opp, ← hlab, ← hb]
        have h3 := congrArg norm (hF _ _ h1 h2)
        have h4 : IsReduced [opp d, d'] :=
          List.isChain_cons_cons.2 ⟨fun h => absurd h hne, List.isChain_singleton _⟩
        rw [norm_mk_of_isReduced h4, norm_one] at h3
        simp at h3
      obtain ⟨m₀, hp, hq⟩ := walk_append.1 hw
      have hrp : IsReduced p := hr.infix (List.infix_append [] p q)
      have hrq : IsReduced q := hr.infix ⟨p, [], by simp⟩
      have htight : ∀ {u v : V} {L : List (E × Bool)}, Walk s t S u L v → IsReduced L →
          Walk (foldV (term s t d) (term s t d') ∘ s) (foldV (term s t d) (term s t d') ∘ t)
            (S.erase d'.1) (foldV (term s t d) (term s t d') u) (tight d.1 d'.1 L)
            (foldV (term s t d) (term s t d') v) := by
        intro u v L hL hrL
        have h1 : tight d.1 d'.1 L = reduce (L.map (foldE d.1 d'.1)) := by
          rw [← toWord_mk, ← mk_tight, toWord_mk, (isReduced_tight hO hb hT L u v hL hrL).reduce_eq]
        rw [h1]
        exact walk_reduce (walk_fold hO hb hd hne hL)
      obtain ⟨P', C, Q', e1, e2, e3⟩ := exists_cancel (isReduced_tight hO hb hT p u m₀ hp hrp)
        (isReduced_tight hO hb hT q m₀ v hq hrq)
      have w1 := htight hp hrp
      have w2 := htight hq hrq
      rw [e1] at w1
      rw [e2] at w2
      obtain ⟨m₁, w3, w4⟩ := walk_append.1 w1
      obtain ⟨m₂, w5, w6⟩ := walk_append.1 w2
      obtain rfl := walk_unique (walk_invRev w4) w5
      have key := ih (S.erase d'.1) _ _ (by rw [Finset.card_erase_of_mem hd', hS]; rfl)
        (faithful_fold hF hO hb hd hd' hne hlab) P' Q' _ _ (walk_append.2 ⟨_, w3, w6⟩) e3
      -- at most one letter cancels in the fold
      have l1 := length_tight hO hb hT p u m₀ hp hrp
      have l2 := length_tight hO hb hT q m₀ v hq hrq
      have l3 := length_tight hO hb hT (p ++ q) u v hw hr
      have l4 := npairs_append_le d.1 d'.1 p q
      have hmk : mk (P' ++ Q') = mk ((p ++ q).map (foldE d.1 d'.1)) := by
        rw [List.map_append, ← mul_mk, ← mul_mk, ← mk_tight, ← mk_tight, e1, e2, ← mul_mk,
          ← mul_mk, ← inv_mk]
        group
      have l5 : (P' ++ Q').length = (tight d.1 d'.1 (p ++ q)).length := by
        rw [← norm_mk_of_isReduced e3, hmk, ← mk_tight,
          norm_mk_of_isReduced (isReduced_tight hO hb hT _ u v hw hr)]
      rw [e1] at l1
      rw [e2] at l2
      simp only [List.length_append, invRev_length] at l1 l2 l3 l5
      have hC : C.length ≤ 1 := by omega
      have hnC : norm (map lab (mk C)) ≤ C.length := by
        rw [map.mk]
        exact norm_mk_le.trans (by simp)
      have n1 : norm (map lab (mk p)) ≤ norm (map lab (mk P')) + C.length := by
        rw [← map_foldE lab hlab p, ← mk_tight, e1, ← mul_mk, _root_.map_mul]
        exact (norm_mul_le _ _).trans (by omega)
      have n2 : norm (map lab (mk q)) ≤ C.length + norm (map lab (mk Q')) := by
        rw [← map_foldE lab hlab q, ← mk_tight, e2, ← mul_mk, _root_.map_mul]
        refine (norm_mul_le _ _).trans ?_
        rw [← inv_mk, _root_.map_inv, norm_inv_eq]
        omega
      have n3 : map lab (mk (P' ++ Q')) = map lab (mk (p ++ q)) := by
        rw [hmk, map_foldE lab hlab]
      rw [n3] at key
      omega
    · push Not at hfold
      -- without folds the label of a reduced path is reduced
      have hred : ∀ (L : List (E × Bool)) (u v : V), Walk s t S u L v → IsReduced L →
          IsReduced (L.map fun x => (lab x.1, x.2)) := by
        intro L
        induction L with
        | nil => intro u v _ _; exact IsReduced.nil
        | cons a L ihL =>
          intro u v hw hr
          have h1 := ihL _ v hw.2.2 (List.IsChain.tail hr)
          cases L with
          | nil => exact IsReduced.singleton
          | cons b L =>
            refine List.isChain_cons_cons.2 ⟨fun h => ?_, h1⟩
            by_contra hne
            obtain ⟨-, haS, hba, hbS, -⟩ := hw
            by_cases hab : a.1 = b.1
            · exact hne ((List.isChain_cons_cons.1 hr).1 hab)
            · refine hfold (opp a) b haS hbS hab ?_ ((orig_opp s t a).trans hba.symm) h
              simp only at hne
              change (!a.2) = b.2
              cases ha : a.2 <;> cases hb : b.2 <;> simp_all
      obtain ⟨m₀, hp, hq⟩ := walk_append.1 hw
      have hrp : IsReduced p := hr.infix (List.infix_append [] p q)
      have hrq : IsReduced q := hr.infix ⟨p, [], by simp⟩
      rw [map.mk, map.mk, map.mk, norm_mk_of_isReduced (hred _ _ _ hp hrp),
        norm_mk_of_isReduced (hred _ _ _ hq hrq), norm_mk_of_isReduced (hred _ _ _ hw hr)]
      simp

end Fold

section Rose

variable {α : Type*} (w : α → List (β × Bool))

/-- The vertex at distance `k` along the petal labelled by `w i`. -/
private def pos (i : α) (k : ℕ) : Option (α × ℕ) :=
  if k = 0 ∨ k = (w i).length then none else some (i, k)

/-- The edges of the subdivided rose. -/
private abbrev Edge := Σ i : α, Fin (w i).length

private def sgn (e : Edge w) : Bool := ((w e.1)[e.2]).2

private def elbl (e : Edge w) : β := ((w e.1)[e.2]).1

private def esrc (e : Edge w) : Option (α × ℕ) :=
  if sgn w e then pos w e.1 e.2 else pos w e.1 (e.2 + 1)

private def etgt (e : Edge w) : Option (α × ℕ) :=
  if sgn w e then pos w e.1 (e.2 + 1) else pos w e.1 e.2

private theorem orig_edge (e : Edge w) :
    orig (esrc w) (etgt w) (e, sgn w e) = pos w e.1 e.2 := by
  cases h : sgn w e <;> simp [orig, esrc, etgt, h]

private theorem term_edge (e : Edge w) :
    term (esrc w) (etgt w) (e, sgn w e) = pos w e.1 (e.2 + 1) := by
  cases h : sgn w e <;> simp [term, esrc, etgt, h]

/-- The petal labelled by `w i`, as an edge path. -/
private def petal (i : α) : List (Edge w × Bool) :=
  List.ofFn fun k : Fin (w i).length => ((⟨i, k⟩ : Edge w), sgn w ⟨i, k⟩)

private theorem length_petal (i : α) : (petal w i).length = (w i).length := by simp [petal]

private theorem petal_label (i : α) :
    (petal w i).map (fun x => (elbl w x.1, x.2)) = w i := by
  refine List.ext_getElem (by simp [petal]) fun k h1 h2 => ?_
  simp [petal, elbl, sgn]

private theorem take_petal (e : Edge w) :
    (petal w e.1).take (e.2 + 1) = (petal w e.1).take e.2 ++ [(e, sgn w e)] := by
  have h : (e.2 : ℕ) < (petal w e.1).length := by
    rw [length_petal]
    exact e.2.2
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [petal]

/-- The potential of a vertex: the initial segment of its petal. -/
private def pot : Option (α × ℕ) → FreeGroup (Edge w)
  | none => 1
  | some (i, k) => mk ((petal w i).take k)

private theorem pot_pos {i : α} {k : ℕ} (hk : k < (w i).length) :
    pot w (pos w i k) = mk ((petal w i).take k) := by
  unfold pos
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [pot, one_eq_mk]
    · exact absurd hk (lt_irrefl _)
  · rfl

/-- The homomorphism collapsing all but the last edge of each petal. -/
private def collapse : FreeGroup (Edge w) →* FreeGroup α :=
  lift fun e => if (e.2 : ℕ) + 1 = (w e.1).length then
    (if sgn w e then of e.1 else (of e.1)⁻¹) else 1

/-- The homomorphism sending a generator to its petal. -/
private def expand : FreeGroup α →* FreeGroup (Edge w) := lift fun i => mk (petal w i)

private theorem pot_edge (e : Edge w) :
    pot w (pos w e.1 e.2) * mk [(e, sgn w e)] =
      expand w (collapse w (mk [(e, sgn w e)])) * pot w (pos w e.1 (e.2 + 1)) := by
  rw [pot_pos w e.2.2, mul_mk, ← take_petal]
  have h1 : collapse w (mk [(e, sgn w e)]) =
      if (e.2 : ℕ) + 1 = (w e.1).length then of e.1 else 1 := by
    cases h : sgn w e
    · have : (mk [(e, false)] : FreeGroup (Edge w)) = (of e)⁻¹ := rfl
      rw [this, _root_.map_inv, collapse, lift_apply_of]
      split_ifs <;> simp_all
    · have : (mk [(e, true)] : FreeGroup (Edge w)) = of e := rfl
      rw [this, collapse, lift_apply_of]
      split_ifs <;> simp_all
  rw [h1]
  split_ifs with h
  · have h2 : pos w e.1 (e.2 + 1) = none := by simp [pos, h]
    rw [h2, h, ← length_petal, List.take_length, expand, lift_apply_of]
    simp [pot]
  · rw [_root_.map_one, one_mul, pot_pos w (by have := e.2.2; omega)]

private theorem pot_step (a : Edge w × Bool) :
    pot w (orig (esrc w) (etgt w) a) * mk [a] =
      expand w (collapse w (mk [a])) * pot w (term (esrc w) (etgt w) a) := by
  obtain ⟨e, b⟩ := a
  by_cases hb : b = sgn w e
  · subst hb
    rw [orig_edge, term_edge]
    exact pot_edge w e
  · have h1 : (e, b) = opp (e, sgn w e) := by
      refine Prod.ext rfl ?_
      change b = !sgn w e
      cases b <;> cases h : sgn w e <;> simp_all
    have h2 : (mk [(e, b)] : FreeGroup (Edge w)) = (mk [(e, sgn w e)])⁻¹ := by
      rw [h1, inv_mk]
      rfl
    have h3 := pot_edge w e
    rw [h2, h1, orig_opp, term_opp, orig_edge, term_edge, _root_.map_inv, _root_.map_inv,
      eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h3, mul_inv_cancel_right]

private theorem pot_walk [Fintype α] {u v : Option (α × ℕ)} {L : List (Edge w × Bool)}
    (h : Walk (esrc w) (etgt w) Finset.univ u L v) :
    pot w u * mk L = expand w (collapse w (mk L)) * pot w v := by
  induction L generalizing u with
  | nil =>
    obtain rfl := h
    simp [← one_eq_mk]
  | cons a L ih =>
    obtain ⟨rfl, -, h3⟩ := h
    rw [← List.singleton_append, ← mul_mk, ← mul_assoc, pot_step, mul_assoc, ih h3,
      _root_.map_mul, _root_.map_mul, mul_assoc]

variable {w}

private theorem label_expand {φ : FreeGroup α →* FreeGroup β} (hw : ∀ i, mk (w i) = φ (of i))
    (g : FreeGroup α) : map (elbl w) (expand w g) = φ g := by
  have : (map (elbl w)).comp (expand w) = φ := by
    ext i
    simp only [MonoidHom.comp_apply, expand, lift_apply_of]
    rw [map.mk, petal_label, hw]
  exact DFunLike.congr_fun this g

private theorem faithful_rose [Fintype α] {φ : FreeGroup α →* FreeGroup β}
    (hφ : Function.Injective φ) (hw : ∀ i, mk (w i) = φ (of i)) :
    Faithful (esrc w) (etgt w) Finset.univ (elbl w) := by
  intro u L hL h1
  have h2 := pot_walk w hL
  have h3 := congrArg (map (elbl w)) h2
  rw [_root_.map_mul, _root_.map_mul, h1, mul_one, label_expand hw] at h3
  have h4 : collapse w (mk L) = 1 := by
    apply hφ
    rw [_root_.map_one]
    exact (mul_eq_right.1 h3.symm)
  rw [h4, _root_.map_one, one_mul] at h2
  exact mul_eq_left.1 h2

variable (w)

/-- The petal of a letter and of its inverse. -/
private def dpetal (x : α × Bool) : List (Edge w × Bool) :=
  if x.2 then petal w x.1 else invRev (petal w x.1)

private theorem walk_petal [Fintype α] (i : α) :
    Walk (esrc w) (etgt w) Finset.univ none (petal w i) none := by
  have key : ∀ k ≤ (w i).length,
      Walk (esrc w) (etgt w) Finset.univ (pos w i 0) ((petal w i).take k) (pos w i k) := by
    intro k
    induction k with
    | zero => intro _; simp [Walk]
    | succ k ih =>
      intro hk
      have h1 := take_petal w (⟨i, ⟨k, hk⟩⟩ : Edge w)
      simp only at h1
      rw [h1, walk_append]
      refine ⟨_, ih (by omega), ?_, Finset.mem_univ _, ?_⟩
      · exact orig_edge w (⟨i, ⟨k, hk⟩⟩ : Edge w)
      · exact term_edge w (⟨i, ⟨k, hk⟩⟩ : Edge w)
  have h2 := key _ le_rfl
  rw [← length_petal, List.take_length, length_petal] at h2
  simpa [pos] using h2

private theorem walk_dpetals [Fintype α] (P : List (α × Bool)) :
    Walk (esrc w) (etgt w) Finset.univ none (P.flatMap (dpetal w)) none := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [List.flatMap_cons, walk_append]
    refine ⟨none, ?_, ih⟩
    unfold dpetal
    split_ifs
    · exact walk_petal w _
    · exact walk_invRev (walk_petal w _)

private theorem label_dpetals {φ : FreeGroup α →* FreeGroup β} (hw : ∀ i, mk (w i) = φ (of i))
    (P : List (α × Bool)) :
    map (elbl w) (mk (P.flatMap (dpetal w))) = φ (mk P) := by
  have : mk (P.flatMap (dpetal w)) = expand w (mk P) := by
    induction P with
    | nil => simp [← one_eq_mk]
    | cons x P ih =>
      rw [List.flatMap_cons, ← mul_mk, ih, ← List.singleton_append, ← mul_mk, _root_.map_mul]
      congr 1
      obtain ⟨i, b⟩ := x
      cases b
      · have : (mk [(i, false)] : FreeGroup α) = (of i)⁻¹ := rfl
        rw [this, _root_.map_inv, expand, lift_apply_of]
        simp [dpetal, inv_mk]
      · have : (mk [(i, true)] : FreeGroup α) = of i := rfl
        rw [this, expand, lift_apply_of]
        simp [dpetal]
  rw [this, label_expand hw]

private theorem isReduced_petal (i : α) : IsReduced (petal w i) := by
  rw [IsReduced, List.isChain_iff_getElem]
  intro k hk h
  simp only [petal, List.getElem_ofFn] at h
  exfalso
  simp at h

private theorem getElem_petal (i : α) (k : ℕ) (hk : k < (petal w i).length) :
    (petal w i)[k] = ((⟨i, ⟨k, by simpa [petal] using hk⟩⟩ : Edge w),
      sgn w ⟨i, ⟨k, by simpa [petal] using hk⟩⟩) := by
  simp [petal]

private theorem head_petal {i : α} {a : Edge w × Bool} (h : a ∈ (petal w i).head?) :
    a.1.1 = i ∧ (a.1.2 : ℕ) = 0 ∧ a.2 = sgn w a.1 := by
  rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_some_iff] at h
  obtain ⟨h1, rfl⟩ := h
  rw [getElem_petal]
  exact ⟨rfl, rfl, rfl⟩

private theorem last_petal {i : α} {a : Edge w × Bool} (h : a ∈ (petal w i).getLast?) :
    a.1.1 = i ∧ (a.1.2 : ℕ) + 1 = (w a.1.1).length ∧ a.2 = sgn w a.1 := by
  rw [Option.mem_def, List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at h
  obtain ⟨h1, rfl⟩ := h
  rw [getElem_petal]
  refine ⟨rfl, ?_, rfl⟩
  rw [length_petal] at h1
  simp only [length_petal]
  omega

private theorem isReduced_invRev {γ : Type*} {L : List (γ × Bool)} (h : IsReduced L) :
    IsReduced (invRev L) := by
  classical
  exact .of_reduce_eq (by rw [reduce_invRev, h.reduce_eq])

private theorem isReduced_dpetal (x : α × Bool) : IsReduced (dpetal w x) := by
  unfold dpetal
  split_ifs
  · exact isReduced_petal w _
  · exact isReduced_invRev (isReduced_petal w _)

private theorem dpetal_ne_nil (h0 : ∀ i, w i ≠ []) (x : α × Bool) : dpetal w x ≠ [] := by
  have h1 : petal w x.1 ≠ [] := by
    rw [ne_eq, ← List.length_eq_zero_iff, length_petal, List.length_eq_zero_iff]
    exact h0 _
  unfold dpetal
  split_ifs
  · exact h1
  · intro h2
    apply h1
    have := congrArg List.length h2
    rw [invRev_length] at this
    exact List.length_eq_zero_iff.1 (by simpa using this)

private theorem head_dpetal {x : α × Bool} {a : Edge w × Bool} (h : a ∈ (dpetal w x).head?) :
    a.1.1 = x.1 ∧ ((x.2 = true ∧ (a.1.2 : ℕ) = 0 ∧ a.2 = sgn w a.1) ∨
      (x.2 = false ∧ (a.1.2 : ℕ) + 1 = (w a.1.1).length ∧ a.2 = !sgn w a.1)) := by
  unfold dpetal at h
  split_ifs at h with hx
  · obtain ⟨h1, h2, h3⟩ := head_petal w h
    exact ⟨h1, Or.inl ⟨hx, h2, h3⟩⟩
  · rw [invRev, List.head?_reverse, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := last_petal w hb
    exact ⟨h1, Or.inr ⟨by simpa using hx, h2, by simp [h3]⟩⟩

private theorem last_dpetal {x : α × Bool} {a : Edge w × Bool} (h : a ∈ (dpetal w x).getLast?) :
    a.1.1 = x.1 ∧ ((x.2 = true ∧ (a.1.2 : ℕ) + 1 = (w a.1.1).length ∧ a.2 = sgn w a.1) ∨
      (x.2 = false ∧ (a.1.2 : ℕ) = 0 ∧ a.2 = !sgn w a.1)) := by
  unfold dpetal at h
  split_ifs at h with hx
  · obtain ⟨h1, h2, h3⟩ := last_petal w h
    exact ⟨h1, Or.inl ⟨hx, h2, h3⟩⟩
  · rw [invRev, List.getLast?_reverse, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := head_petal w hb
    exact ⟨h1, Or.inr ⟨by simpa using hx, h2, by simp [h3]⟩⟩

private theorem isReduced_dpetals (h0 : ∀ i, w i ≠ []) {P : List (α × Bool)} (hP : IsReduced P) :
    IsReduced (P.flatMap (dpetal w)) := by
  induction P with
  | nil => exact IsReduced.nil
  | cons x P ih =>
    rw [List.flatMap_cons]
    refine List.isChain_append.2 ⟨isReduced_dpetal w x, ih (List.IsChain.tail hP), ?_⟩
    intro a ha b hb
    cases P with
    | nil => simp at hb
    | cons y P =>
      have hb' : b ∈ (dpetal w y).head? := by
        rw [List.flatMap_cons, List.head?_append] at hb
        cases h : (dpetal w y).head? with
        | none => exact absurd (List.head?_eq_none_iff.1 h) (dpetal_ne_nil w h0 y)
        | some c => rw [h] at hb; simpa using hb
      obtain ⟨a1, a2⟩ := last_dpetal w ha
      obtain ⟨b1, b2⟩ := head_dpetal w hb'
      have hxy := (List.isChain_cons_cons.1 hP).1
      intro hab
      have h1 : x.1 = y.1 := by rw [← a1, ← b1, hab]
      have h2 := hxy h1
      rw [← hab] at b2
      rcases a2 with ⟨a2, a3, a4⟩ | ⟨a2, a3, a4⟩ <;>
        rcases b2 with ⟨b2, b3, b4⟩ | ⟨b2, b3, b4⟩ <;> simp_all

end Rose

/-- **Bounded cancellation.** Let $\varphi$ be an injective homomorphism from the free group on a
finite set $X$ to a free group, and let $|\cdot|$ be the length of reduced words. If
$|uv| = |u| + |v|$, that is, if the product $uv$ is reduced as written, then
$|\varphi(u)| + |\varphi(v)| \le |\varphi(uv)| + 2\sum_{x \in X} |\varphi(x)|$.

Source: D. Cooper, *Automorphisms of free groups have finitely generated fixed point sets*, J.
Algebra 111 (1987), 453–456 (not read; unverified), for bounded cancellation under automorphisms.
The extension to injective homomorphisms and the constant are derived here. -/
public theorem norm_add_norm_le_of_injective {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (φ : FreeGroup α →* FreeGroup β) (hφ : Function.Injective φ)
    {u v : FreeGroup α} (h : norm (u * v) = norm u + norm v) :
    norm (φ u) + norm (φ v) ≤ norm (φ (u * v)) + 2 * ∑ i, norm (φ (of i)) := by
  let w : α → List (β × Bool) := fun i => (φ (of i)).toWord
  have hw : ∀ i, mk (w i) = φ (of i) := fun i => mk_toWord
  have h0 : ∀ i, w i ≠ [] := by
    intro i hi
    have h1 : φ (of i) = φ 1 := by rw [← hw i, hi, _root_.map_one, one_eq_mk]
    exact of_ne_one i (hφ h1)
  have hred : IsReduced (u.toWord ++ v.toWord) := by
    have h1 : (u * v).toWord = u.toWord ++ v.toWord :=
      (toWord_mul_sublist u v).eq_of_length (by simpa [norm] using h)
    rw [← h1]
    exact isReduced_toWord
  have h1 := cancel_graph (lab := elbl w) _ Finset.univ (esrc w) (etgt w) rfl
    (faithful_rose hφ hw) (u.toWord.flatMap (dpetal w)) (v.toWord.flatMap (dpetal w)) none none
    (by rw [← List.flatMap_append]; exact walk_dpetals w _)
    (by rw [← List.flatMap_append]; exact isReduced_dpetals w h0 hred)
  rw [← List.flatMap_append, label_dpetals w hw, label_dpetals w hw, label_dpetals w hw, ← mul_mk,
    mk_toWord, mk_toWord] at h1
  have h2 : (Finset.univ : Finset (Edge w)).card = ∑ i, norm (φ (of i)) := by
    simp [Finset.card_univ, w, norm]
  rwa [h2] at h1

end FreeGroup
