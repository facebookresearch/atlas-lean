/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Score
import Mathlib.Tactic

/-!
# Paths occupying specified subsets of the plane
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

abbrev Point := ℤ × ℤ
abbrev Area := ℤ → ℤ → Prop

def Step (p q : Point) : Prop := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

def Cell (m : ℤ) (x y : ℤ) : Prop := 0 ≤ x ∧ x ≤ m ∧ 0 ≤ y ∧ y ≤ m

structure PathSpec (bits : List Bool) (a b : Point) (R : Area) (C : Area)
    (f : ℕ → Point) : Prop where
  pos : 0 < bits.length
  src : f 0 = a
  dst : f (bits.length - 1) = b
  one : ∀ i, i + 1 < bits.length → Step (f i) (f (i + 1))
  simple : ∀ i j, i < bits.length → j < bits.length → f i = f j → i = j
  region : ∀ i, i < bits.length → R (f i).1 (f i).2
  colour : ∀ i, i < bits.length → (bits.getD i false = true ↔ C (f i).1 (f i).2)

def Draw (C : Area) (bits : List Bool) (a b : Point) (R : Area) : Prop :=
  ∃ f, PathSpec bits a b R C f

def Merge (R S : Area) : Area := fun x y => R x y ∨ S x y

def Dry (n : ℕ) := List.replicate n false

def Wet (n : ℕ) := List.replicate n true

variable {a b c d : Point} {s u : List Bool} {R S C : Area}

theorem Draw.widen (h : Draw C s a b R) (hs : ∀ x y, R x y → S x y) : Draw C s a b S := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f, { hf with region := fun i hi => hs _ _ (hf.region i hi) }⟩

theorem Draw.join (h : Draw C s a b R) (h' : Draw C u c d S) (step : Step b c)
    (sep : ∀ x y, R x y → S x y → False) : Draw C (s ++ u) a d (Merge R S) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  let z (i : ℕ) := if i < s.length then f i else g (i - s.length)
  have n := hf.pos
  have k := hg.pos
  have first (i) (hi : i < s.length) : z i = f i := ite_eq_left hi
  have next (i) (hi : s.length ≤ i) : z i = g (i - s.length) := ite_eq_right (not_lt_of_ge hi)
  refine ⟨z, ?_⟩
  constructor <;> try simp only [List.length_append]
  · omega
  · exact (first 0 n).trans hf.src
  · rw [next _ (by omega), show s.length + u.length - 1 - s.length = u.length - 1 by omega, hg.dst]
  · intro i hi
    rcases lt_trichotomy (i+1) s.length with l | e | r
    · rw [first i (by omega), first _ l]; exact hf.one i l
    · rw [first i (by omega), next _ e.ge, show i + 1 - s.length = 0 by omega, hg.src,
        show i = s.length - 1 by omega, hf.dst]
      exact step
    · rw [next i (by omega), next (i+1) (by omega),
        show i + 1 - s.length = i - s.length + 1 by omega]
      exact hg.one _ (by omega)
  · intro i j hi hj eq
    rcases lt_or_ge i s.length with l | r <;> rcases lt_or_ge j s.length with l' | r'
    · rw [first _ l, first _ l'] at eq
      exact hf.simple i j l l' eq
    · rw [first _ l, next _ r'] at eq
      have h := hf.region i l
      rw [eq] at h
      exact (sep _ _ h (hg.region _ (by omega))).elim
    · rw [next _ r, first _ l'] at eq
      have h := hf.region j l'
      rw [← eq] at h
      exact (sep _ _ h (hg.region _ (by omega))).elim
    · rw [next _ r, next _ r'] at eq
      have := hg.simple _ _ (by omega) (by omega) eq
      omega
  · intro i hi
    rcases lt_or_ge i s.length with l | r
    · rw [first _ l]; exact .inl (hf.region i l)
    · rw [next _ r]; exact .inr (hg.region _ (by omega))
  · intro i hi
    rcases lt_or_ge i s.length with l | r
    · rw [first _ l]; simpa only [List.getD, List.getElem?_append_left l] using hf.colour i l
    · rw [next _ r]
      simpa only [List.getD, List.getElem?_append_right r] using hg.colour (i - s.length) (by omega)

theorem Draw.flip (h : Draw C s a b R) : Draw C s.reverse b a R := by
  obtain ⟨f,hf⟩ := h
  have n := hf.pos
  let z (i : ℕ) := f (s.length - 1 - i)
  refine ⟨z, ?_⟩
  constructor <;> simp only [List.length_reverse, z]
  · exact n
  · exact hf.dst
  · rw [Nat.sub_self]; exact hf.src
  · intro i hi
    have hs := hf.one (s.length - 1 - (i+1)) (by omega)
    rw [show s.length - 1 - (i+1) + 1 = s.length - 1 - i by omega] at hs
    unfold Step at hs ⊢
    omega
  · intro i j hi hj he
    have := hf.simple _ _ (by omega) (by omega) he; omega
  · exact fun i _ => hf.region _ (by omega)
  · intro i hi
    have hj : i < s.reverse.length := by simpa
    rw [List.getD_eq_getElem _ _ hj, List.getElem_reverse]
    have he := hf.colour (s.length - 1 - i) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)] at he
    exact he

theorem Draw.line (f : ℕ → Point) (n : ℕ) (hn : 0 < n) (p : Bool)
    (start : f 0 = a) (stop : f (n - 1) = b)
    (step : ∀ i, i + 1 < n → Step (f i) (f (i + 1)))
    (inj : Function.Injective f) (zone : ∀ i, i < n → R (f i).1 (f i).2)
    (colour : ∀ i, i < n → (p = true ↔ C (f i).1 (f i).2)) :
    Draw C (List.replicate n p) a b R := by
  refine ⟨f, ?_⟩
  constructor <;> try simp only [List.length_replicate]
  · exact hn
  · exact start
  · exact stop
  · exact step
  · exact fun _ _ _ _ e => inj e
  · exact zone
  · intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_replicate]
    exact colour i hi

theorem Draw.move {D : Area} (h : Draw C s a b R) (g : Point → Point)
    (inj : Function.Injective g) (step : ∀ p q, Step p q → Step (g p) (g q))
    (zone : ∀ p, R p.1 p.2 → S (g p).1 (g p).2)
    (colour : ∀ p, R p.1 p.2 → (C p.1 p.2 ↔ D (g p).1 (g p).2)) :
    Draw D s (g a) (g b) S := by
  obtain ⟨f,hf⟩ := h
  exact ⟨g ∘ f, hf.pos, congrArg g hf.src, congrArg g hf.dst,
    fun i hi => step _ _ (hf.one i hi), fun i j hi hj e => hf.simple i j hi hj (inj e),
    fun i hi => zone _ (hf.region i hi), fun i hi => (hf.colour i hi).trans
      (colour _ (hf.region i hi))⟩

theorem feasible_of_draw (q : Data) (h : Draw (Cell (q.width - 1)) q.chain a b R) :
    HPFoldingFeasible 2 q.problem := by
  obtain ⟨f,hf⟩ := h
  let g (i : Fin q.chain.length) : StatMech.Lattice.Site 2 := ![(f i.val).1,(f i.val).2]
  have hg : IsFolding 2 q.chain g := by
    constructor
    · exact fun i j e => Fin.ext (hf.simple i j i.isLt j.isLt
        (Prod.ext (congrFun e 0) (congrFun e 1)))
    · intro i j e
      simp only [g, StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e]
      exact hf.one _ (by omega)
  refine ⟨g, hg, (criterion q hg).mpr ⟨0,0, fun i => ?_⟩⟩
  have e := hf.colour i i.isLt
  rw [List.getD_eq_getElem _ _ i.isLt] at e
  rw [List.get_eq_getElem, e]
  simp only [g, Cell, InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
