/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Certificate
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Projecting a kernel with signed labels

Suppose a symmetric kernel nonnegative on integer combinations depends on
each pair of signed labels only through whether they agree, are opposite,
or have different indices. Retain the odd part, the centered even part,
or just the value at different indices. All three operations preserve
symmetry and positivity. The last assertion uses arbitrarily many distinct
indices. A negative off-diagonal value on any test combination would give
a negative norm square for the sum of enough copies.
-/

@[expose] public section

namespace MathlibExt.NielsenLengths

variable {X : Type}

/-- Symmetry and nonnegativity on all finite integer combinations. -/
structure Form (f : X × X → ℝ) : Prop where
  /-- Symmetry of the matrix entries. -/
  symm : ∀ x y, f (x, y) = f (y, x)
  /-- Nonnegativity for every list of integer coefficients. -/
  pos : Positive f

/-- A natural number and its orientation. -/
abbrev Label := ℕ × Bool

/-- Two labels are unrelated at different indices. At a common index
`some true` means equal and `some false` opposite. -/
def overlap (a b : Label) : Option Bool :=
  if a.1 = b.1 then some (decide (a.2 = b.2)) else none

/-- Adjoin a signed label to each argument of the family `f`, selecting
the kernel indexed by their overlap. -/
def labeled (f : Option Bool → X × X → ℝ) (p : (Label × X) × (Label × X)) : ℝ :=
  f (overlap p.1.1 p.2.1) (p.1.2, p.2.2)

/-- Three ways to remove a signed label from a kernel. -/
inductive Part where
  /-- The difference of equal and opposite overlaps. -/
  | odd
  /-- The sum of equal and opposite overlaps minus twice the unrelated entry. -/
  | even
  /-- The unrelated entry. -/
  | fresh

/-- Integer coefficients for the chosen part. -/
def Part.terms : Part → List (ℤ × Option Bool)
  | .odd => [(1,some true), (-1,some false)]
  | .even => [(1,some true), (1,some false), (-2,none)]
  | .fresh => [(1,none)]

/-- Combine the three entries with the coefficients of the selected part. -/
noncomputable def project (p : Part) (f : Option Bool → X × X → ℝ) (z : X × X) : ℝ :=
  value (fun o => f o z) p.terms

noncomputable section

private def test (f : X × X → ℝ) (s t : List (ℤ × X)) : ℝ :=
  (s.map fun a => (t.map fun b => (a.1 : ℝ) * b.1 * f (a.2,b.2)).sum).sum

private theorem left (f : X × X → ℝ) (s t u : List (ℤ × X)) :
    test f (s ++ t) u = test f s u + test f t u := by simp [test]

private theorem right (f : X × X → ℝ) (s t u : List (ℤ × X)) :
    test f s (t ++ u) = test f s t + test f s u := by simp [test, List.sum_map_add]

private def tagged (a : Label) (c : ℤ) (s : List (ℤ × X)) :=
  s.map fun z => (c*z.1, a, z.2)

private theorem tags (f : Option Bool → X × X → ℝ) (a b : Label) (c e : ℤ)
    (s t : List (ℤ × X)) :
    test (labeled f) (tagged a c s) (tagged b e t) =
      (c : ℝ) * e * test (f (overlap a b)) s t := by
  simp only [test, tagged, List.map_map, Function.comp_def, labeled, Int.cast_mul,
    ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x _
  congr 1
  apply List.map_congr_left
  intro y _
  ring

private def pool (t : List (ℤ × X)) : ℕ → List (ℤ × Label × X)
  | 0 => []
  | n+1 => tagged (n,true) 1 t ++ pool t n

variable (f : Option Bool → X × X → ℝ)

private theorem pool_left (t : List (ℤ × X)) (i n : ℕ) (hi : n ≤ i) :
    test (labeled f) (tagged (i,true) 1 t) (pool t n) = n * test (f none) t t := by
  induction n with
  | zero => simp [pool, test]
  | succ n ih =>
    rw [pool, right, tags, ih (by omega)]
    simp [overlap, show i ≠ n by omega, add_mul, add_comm]

private theorem pool_right (t : List (ℤ × X)) (i n : ℕ) (hi : n ≤ i) :
    test (labeled f) (pool t n) (tagged (i,true) 1 t) = n * test (f none) t t := by
  induction n with
  | zero => simp [pool, test]
  | succ n ih =>
    rw [pool, left, tags, ih (by omega)]
    simp [overlap, show n ≠ i by omega, add_mul, add_comm]

private theorem pool_sq (t : List (ℤ × X)) (n : ℕ) :
    test (labeled f) (pool t n) (pool t n) =
      n * (test (f (some true)) t t + (n - 1 : ℝ) * test (f none) t t) := by
  induction n with
  | zero => simp [pool, test]
  | succ n ih =>
    rw [pool, left, right, right, tags, pool_left _ t n n le_rfl, pool_right _ t n n le_rfl, ih]
    simp only [overlap, ite_true, decide_true, Nat.cast_succ, Int.cast_one]
    ring

private theorem fresh (h : Form (labeled f)) (t : List (ℤ × X)) :
    0 ≤ test (f none) t t := by
  by_contra! neg
  obtain ⟨n,hn⟩ := exists_nat_gt (test (f (some true)) t t / -test (f none) t t)
  have low : 0 ≤ test (labeled f) (pool t (n+1)) (pool t (n+1)) := h.pos _
  rw [pool_sq, Nat.cast_succ, add_sub_cancel_right] at low
  have := nonneg_of_mul_nonneg_right low (by positivity)
  linarith [(div_lt_iff₀ (neg_pos.mpr neg)).mp hn]

private theorem odd (h : Form (labeled f)) (t : List (ℤ × X)) :
    0 ≤ test (f (some true)) t t - test (f (some false)) t t := by
  let v := tagged (0,true) 1 t ++ tagged (0,false) (-1) t
  have a : 0 ≤ test (labeled f) v v := h.pos _
  norm_num [v, left, right, tags, overlap] at a
  linarith

private theorem even (h : Form (labeled f)) (t : List (ℤ × X)) :
    0 ≤ test (f (some true)) t t + test (f (some false)) t t - 2 * test (f none) t t := by
  let v := tagged (0,true) 1 t ++ tagged (0,false) 1 t ++
    tagged (1,true) (-1) t ++ tagged (1,false) (-1) t
  have a : 0 ≤ test (labeled f) v v := h.pos _
  norm_num [v, left, right, tags, overlap] at a
  linarith

private theorem test_value (s : List (ℤ × Option Bool)) (t : List (ℤ × X)) :
    test (fun z => value (fun o => f o z) s) t t =
      value (fun o => test (f o) t t) s := by
  induction s with
  | nil => simp [value, test]
  | cons a s ih =>
    simp only [test, value, List.map_cons, List.sum_cons, mul_add, List.sum_map_add] at ih ⊢
    rw [ih]
    congr 1
    simp only [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro x _
    congr 1
    apply List.map_congr_left
    intro y _
    ring

/-- If adjoining the signed label gives a symmetric kernel nonnegative on
all finite integer combinations, each of the three projected kernels has
the same properties. -/
theorem Form.project {f : Option Bool → X × X → ℝ} (h : Form (labeled f))
    (p : Part) : Form (project p f) := by
  constructor
  · intro x y
    have eq : (fun o => f o (x,y)) = (fun o => f o (y,x)) := by
      funext o
      cases o with
      | none => exact h.symm ((0,true),x) ((1,true),y)
      | some b =>
        cases b
        · exact h.symm ((0,true),x) ((0,false),y)
        · exact h.symm ((0,true),x) ((0,true),y)
    unfold NielsenLengths.project
    rw [eq]
  · intro t
    change 0 ≤ test _ t t
    unfold NielsenLengths.project
    rw [test_value]
    cases p
    · simpa [Part.terms, value, sub_eq_add_neg] using odd f h t
    · simpa [Part.terms, value, sub_eq_add_neg, add_assoc] using even f h t
    · simpa [Part.terms, value] using fresh f h t

/-- A kernel family depending on the overlaps of three signed labels. -/
abbrev Family (X : Type) := Option Bool → Option Bool → Option Bool → X × X → ℝ

/-- The kernel on triples of signed labels attached to arguments of `f`. -/
def triples (f : Family X) :=
  labeled fun i => labeled fun j => labeled fun k => f i j k

/-- Select a part in each of the three label positions, in order. -/
def block (f : Family X) (a b c : Part) :=
  project c fun k => project b fun j => project a fun i => f i j k

/-- Symmetry and positivity on integer combinations of labeled triples
imply both properties after the three projections, for all choices of parts. -/
theorem Form.block {f : Family X} (h : Form (triples f)) (a b c : Part) :
    Form (block f a b c) := by
  have u : Form (labeled fun j => labeled fun k => NielsenLengths.project a fun i => f i j k) :=
    h.project a
  have v : Form (labeled fun k => NielsenLengths.project b fun j =>
      NielsenLengths.project a fun i => f i j k) :=
    u.project b
  exact v.project c

end

end MathlibExt.NielsenLengths
