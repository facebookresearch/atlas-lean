/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import MathlibExt.GroupTheory.WordProblemSolvableShared
public import MathlibExt.GroupTheory.SignedWordSystemBound

/-!
# Decidability of equations in free groups

An input is a finite list. Its letters can name any of the `k` generators or any natural-numbered
unknown, in either orientation. A solution assigns group elements to the unknowns so that the
list evaluates to the identity. The number of unknowns is not fixed in advance.

## Main results

- `Equation.computablePred_solvable_of_bound`: if a computable function of the equation bounds
  the reduced lengths of the values of some solution of every solvable equation, then
  solvability is a computable predicate.
- `freeGroupEquationSolvabilityDecidable_holds`: for every finite rank `k`, solvability of
  equations with constants over `F_k` is a computable predicate.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.18 (not read; unverified) (A.
Tarski; Yu. L. Ershov). UnsolvedMath record UM-00700014 (`KOU-1.18`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

The result concerns existence alone, not enumeration of solutions.
-/

/-- An equation over the free group `F_k = FreeGroup (Fin k)` in the unknowns `x₀, x₁, …`: a word
in the letters `(Sum.inl a, b)` (the generator `a` of `F_k`, inverted when `b = false`) and
`(Sum.inr i, b)` (the unknown `xᵢ`, inverted when `b = false`), read through `FreeGroup.mk`. -/
abbrev Equation (k : ℕ) := List ((Fin k ⊕ ℕ) × Bool)

/-- The equation `w = 1` has a solution in `F_k`: some assignment of elements of `F_k` to the
unknowns makes the left side trivial. -/
def Equation.Solvable {k : ℕ} (w : Equation k) : Prop :=
  ∃ s : ℕ → FreeGroup (Fin k), FreeGroup.lift (Sum.elim FreeGroup.of s) (FreeGroup.mk w) = 1

/-- For each natural number $k$, consider the words in the generators of the free group $F_k$
and any number of unknowns, allowing inverses. The proposition is that for each $k$ the set of
such words that can be made equal to the identity by substituting elements of $F_k$ for the
unknowns is computable.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.18 (A. Tarski; Yu. L. Ershov)
(not read; unverified). -/
def freeGroupEquationSolvabilityDecidable : Prop :=
  ∀ k : ℕ, ComputablePred (Equation.Solvable (k := k))

open SignedWordSystem

namespace Equation

variable {k : ℕ}

/-- The word that replaces one letter of an equation under the finite assignment `s`: a constant
letter stays, and the unknown `xᵢ` (or its inverse) becomes the `i`-th word of `s` (or its formal
inverse), the empty word when `i` is at least the length of `s`. -/
def substLetter (s : List (List (Fin k × Bool))) (x : (Fin k ⊕ ℕ) × Bool) :
    List (Fin k × Bool) :=
  Sum.elim (fun a => [(a, x.2)])
    (fun i => bif x.2 then s.getD i [] else FreeGroup.invRev (s.getD i [])) x.1

/-- The word over `Fin k` obtained from the equation `w` under the finite assignment `s`. -/
def subst (w : Equation k) (s : List (List (Fin k × Bool))) : List (Fin k × Bool) :=
  w.flatMap (substLetter s)

/-- The sum of `i + 1` over the occurrences of unknown letters `(Sum.inr i, b)` in `w`; every
unknown of `w` has index below it. -/
def unknownBound (w : Equation k) : ℕ :=
  w.foldr (fun x n => Sum.elim (fun _ => 0) (· + 1) x.1 + n) 0

theorem mk_substLetter (s : List (List (Fin k × Bool))) (x : (Fin k ⊕ ℕ) × Bool) :
    FreeGroup.mk (substLetter s x) =
      FreeGroup.lift (Sum.elim FreeGroup.of fun i => FreeGroup.mk (s.getD i []))
        (FreeGroup.mk [x]) := by
  obtain ⟨a | i, _ | _⟩ := x <;>
    simp [substLetter, FreeGroup.lift_mk, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.of]

theorem lift_eq_mk_subst (w : Equation k) (s : List (List (Fin k × Bool))) :
    FreeGroup.lift (Sum.elim FreeGroup.of fun i => FreeGroup.mk (s.getD i [])) (FreeGroup.mk w) =
      FreeGroup.mk (w.subst s) := by
  induction w with
  | nil => simp [subst, FreeGroup.one_eq_mk]
  | cons x w ih =>
    rw [subst, List.flatMap_cons, ← FreeGroup.mul_mk, ← subst, ← ih, mk_substLetter, ← map_mul,
      FreeGroup.mul_mk, List.singleton_append]

theorem solvable_of_reduce_subst_eq_nil {w : Equation k} {s : List (List (Fin k × Bool))}
    (h : FreeGroup.reduce (w.subst s) = []) : w.Solvable :=
  ⟨fun i => FreeGroup.mk (s.getD i []), by
    rw [lift_eq_mk_subst, ← FreeGroup.toWord_eq_nil_iff, FreeGroup.toWord_mk, h]⟩

theorem lt_unknownBound {w : Equation k} {i : ℕ} {b : Bool} (h : (Sum.inr i, b) ∈ w) :
    i < w.unknownBound := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    simp only [unknownBound, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right _ _)
    · have := ih h
      omega

theorem lift_congr {w : Equation k} {t t' : ℕ → FreeGroup (Fin k)}
    (h : ∀ i b, (Sum.inr i, b) ∈ w → t i = t' i) :
    FreeGroup.lift (Sum.elim FreeGroup.of t) (FreeGroup.mk w) =
      FreeGroup.lift (Sum.elim FreeGroup.of t') (FreeGroup.mk w) := by
  simp only [FreeGroup.lift_mk]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨a | i, b⟩ := x
  · rfl
  · simp only [Sum.elim_inr, h i b hx]

theorem reduce_subst_eq_nil_of_lift_eq_one {w : Equation k} {t : ℕ → FreeGroup (Fin k)}
    (h : FreeGroup.lift (Sum.elim FreeGroup.of t) (FreeGroup.mk w) = 1) :
    FreeGroup.reduce (w.subst ((List.range w.unknownBound).map fun i => (t i).toWord)) = [] := by
  rw [← FreeGroup.toWord_mk, FreeGroup.toWord_eq_nil_iff, ← lift_eq_mk_subst, ← h]
  refine lift_congr fun i b hi => ?_
  simp [List.getD_eq_getElem?_getD, lt_unknownBound hi, FreeGroup.mk_toWord]

/-- The letters `(a, b)` of words over `Fin k`. -/
def letters (k : ℕ) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun a => [(a, true), (a, false)]

theorem mem_letters (x : Fin k × Bool) : x ∈ letters k := by
  obtain ⟨a, _ | _⟩ := x <;> simp [letters]

/-- Bounded search for a solution of `w`: some finite assignment of at most `w.unknownBound`
words over `Fin k`, each of length at most `n`, makes `w` trivial. -/
def boundedSolvable (w : Equation k) (n : ℕ) : Bool :=
  (listsUpTo (listsUpTo (letters k) n) w.unknownBound).any fun s =>
    decide (FreeGroup.reduce (w.subst s) = [])

theorem solvable_of_boundedSolvable {w : Equation k} {n : ℕ} (h : w.boundedSolvable n = true) :
    w.Solvable := by
  obtain ⟨s, -, hs⟩ := List.any_eq_true.1 h
  exact solvable_of_reduce_subst_eq_nil (of_decide_eq_true hs)

theorem boundedSolvable_of_lift_eq_one {w : Equation k} {n : ℕ} {t : ℕ → FreeGroup (Fin k)}
    (hn : ∀ i, (t i).toWord.length ≤ n)
    (h : FreeGroup.lift (Sum.elim FreeGroup.of t) (FreeGroup.mk w) = 1) :
    w.boundedSolvable n = true := by
  refine List.any_eq_true.2 ⟨_, ?_, decide_eq_true (reduce_subst_eq_nil_of_lift_eq_one h)⟩
  refine mem_listsUpTo.2 ⟨by simp, fun u hu => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
  exact mem_listsUpTo.2 ⟨hn i, fun x _ => mem_letters x⟩

theorem primrec_invRev {α : Type*} [Primcodable α] : Primrec (@FreeGroup.invRev α) :=
  (Primrec.list_reverse.comp (Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)).of_eq fun _ => rfl

theorem primrec_substLetter : Primrec₂ (substLetter (k := k)) := by
  have hget : Primrec fun q : (List (List (Fin k × Bool)) × ((Fin k ⊕ ℕ) × Bool)) × ℕ =>
      q.1.1.getD q.2 [] :=
    (Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  refine (Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd)
    (Primrec.list_cons.comp
      (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const [])).to₂
    (Primrec.cond (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hget
      (primrec_invRev.comp hget)).to₂).of_eq fun _ => rfl

theorem primrec_subst : Primrec₂ (subst (k := k)) :=
  Primrec.list_flatMap Primrec.fst
    (primrec_substLetter.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

theorem primrec_unknownBound : Primrec (unknownBound (k := k)) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.sumCasesOn (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const 0).to₂ (Primrec.succ.comp Primrec.snd).to₂)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

theorem primrec_boundedSolvable : Primrec₂ (boundedSolvable (k := k)) :=
  Primrec.list_any
    (primrec_listsUpTo.comp (primrec_listsUpTo.comp (Primrec.const (letters k)) Primrec.snd)
      (primrec_unknownBound.comp Primrec.fst))
    (Primrec.eq.decide.comp
      (MetaMathlibExt.primrec_free_group_reduce.comp
        (primrec_subst.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (Primrec.const [])).to₂

/-- **Solvability from a computable bound on solutions.** Let `B` be a computable function on
equations over `F_k` such that every solvable equation `w` has a solution whose values all have
reduced length at most `B w`. Then solvability of equations over `F_k` is a computable
predicate. -/
theorem computablePred_solvable_of_bound {B : Equation k → ℕ} (hB : Computable B)
    (hsol : ∀ w : Equation k, w.Solvable → ∃ t : ℕ → FreeGroup (Fin k),
      (∀ i, (t i).toWord.length ≤ B w) ∧
        FreeGroup.lift (Sum.elim FreeGroup.of t) (FreeGroup.mk w) = 1) :
    ComputablePred (Equation.Solvable (k := k)) :=
  ComputablePred.computable_iff.2 ⟨fun w => w.boundedSolvable (B w),
    primrec_boundedSolvable.to_comp.comp Computable.id hB,
    funext fun w => propext ⟨fun h => by
      obtain ⟨t, ht, h1⟩ := hsol w h
      exact boundedSolvable_of_lift_eq_one ht h1, solvable_of_boundedSolvable⟩⟩

open FreeGroup hiding map_mul map_one

private abbrev Slot (k : ℕ) := ℕ ⊕ (Equation k × Fin 4)

private def slot (w : Equation k) (j : Fin 4) (b := true) : (Fin k ⊕ Slot k) × Bool :=
  (.inr (.inr (w, j)), b)

private def embed (x : (Fin k ⊕ ℕ) × Bool) : (Fin k ⊕ Slot k) × Bool :=
  (x.1.map id Sum.inl, x.2)

private def rows : Equation k → System (Fin k) (Slot k)
  | [] => [([slot [] 0], [])]
  | x :: w =>
    ([embed x], [slot (x :: w) 1, slot (x :: w) 2]) ::
    ([slot w 0], [slot (x :: w) 2 false, slot (x :: w) 3]) ::
    ([slot (x :: w) 0], [slot (x :: w) 1, slot (x :: w) 3]) :: rows w

private def triangulate (w : Equation k) : System (Fin k) (Slot k) :=
  ([slot w 0], []) :: rows w

private theorem size_triangulate (w : Equation k) : size (triangulate w) = 12 * w.length + 4 := by
  have aux : size (rows w) = 12 * w.length + 2 := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      simp only [size, rows, List.map_cons, List.sum_cons, List.length_cons, List.length_nil]
        at ih ⊢
      omega
  simp only [size, triangulate, List.map_cons, List.sum_cons, List.length_cons, List.length_nil]
    at aux ⊢
  omega

private theorem fork {A : Type} (x y : List A) :
    ∃ q u v, x = q ++ u ∧ y = q ++ v ∧ ∀ a ∈ u.head?, ∀ b ∈ v.head?, a ≠ b := by
  induction x generalizing y with
  | nil => exact ⟨[], [], y, rfl, rfl, by simp⟩
  | cons a x ih =>
    cases y with
    | nil => exact ⟨[], a :: x, [], rfl, rfl, by simp⟩
    | cons b y =>
      by_cases h : a = b
      · subst b
        obtain ⟨q, u, v, hu, hv, h⟩ := ih y
        exact ⟨a :: q, u, v, by rw [hu]; rfl, by rw [hv]; rfl, h⟩
      · exact ⟨[], _, _, rfl, rfl, by simpa⟩

private theorem splitProduct (g h : FreeGroup (Fin k)) :
    ∃ p q r : Word (Fin k), g.toWord = p ++ q ∧ h.toWord = invRev q ++ r ∧
      (g * h).toWord = p ++ r := by
  obtain ⟨q, u, v, hu, hv, hne⟩ := fork (invRev g.toWord) h.toWord
  have hg : g.toWord = invRev u ++ invRev q := by
    simpa only [invRev_invRev, invRev_append] using congrArg invRev hu
  have hp : IsReduced (invRev u) :=
    (show IsReduced (invRev u ++ invRev q) by rw [← hg]; exact isReduced_toWord).left_of_append
  have hr : IsReduced v :=
    (show IsReduced (q ++ v) by rw [← hv]; exact isReduced_toWord).right_of_append
  have hred : IsReduced (invRev u ++ v) := by
    apply List.IsChain.append hp hr
    cases u with
    | nil => simp [invRev]
    | cons a u =>
      obtain ⟨a,b⟩ := a
      simp only [invRev, List.getLast?_reverse, List.head?_map, List.head?_cons,
        Option.map_some, Option.mem_some_iff]
      rintro _ rfl ⟨c,d⟩ hc
      specialize hne (a,b) rfl (c,d) hc
      change a = c → (!b) = d
      rintro rfl
      cases b <;> cases d <;> first | rfl | exact (hne rfl).elim
  refine ⟨invRev u, invRev q, v, hg, by rwa [invRev_invRev], ?_⟩
  have he : g * h = mk (invRev u ++ v) := by
    calc
      g * h = mk g.toWord * mk h.toWord := by rw [mk_toWord, mk_toWord]
      _ = mk (invRev u ++ v) := by
        rw [hg, hv, ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk (L := q), mul_assoc,
          inv_mul_cancel_left]
  rw [he, toWord_mk, hred.reduce_eq]

private theorem good_triangulate {w : Equation k} (hw : w.Solvable) :
    ∃ σ, Good σ (triangulate w) := by
  obtain ⟨t, ht⟩ := hw
  let φ := FreeGroup.lift (Sum.elim FreeGroup.of t)
  have pieces (x : (Fin k ⊕ ℕ) × Bool) (u : Equation k) :=
    splitProduct (φ (mk [x])) (φ (mk u))
  choose p q r hp hq hr using pieces
  let aux : Equation k → Fin 4 → Word (Fin k)
    | [], _ => []
    | x :: u, j => if j = 0 then (φ (mk (x :: u))).toWord else
        if j = 1 then p x u else if j = 2 then q x u else r x u
  let σ : Slot k → Word (Fin k) := Sum.elim (fun i => (t i).toWord) (Function.uncurry aux)
  have base (u : Equation k) : read σ (slot u 0) = (φ (mk u)).toWord := by
    cases u with
    | nil => change [] = (φ (mk [])).toWord; rw [← one_eq_mk, map_one, toWord_one]
    | cons => rfl
  have letter (x : (Fin k ⊕ ℕ) × Bool) : read σ (embed x) = (φ (mk [x])).toWord := by
    obtain ⟨a | i, _ | _⟩ := x <;>
      simp [SignedWordSystem.read, σ, embed, orient, φ, lift_mk, of, invRev, toWord_inv]
  have allRows (u : Equation k) : Good σ (rows u) := by
    induction u with
    | nil =>
      intro e he
      simp only [rows, List.mem_singleton] at he
      subst e
      exact ⟨rfl, .nil⟩
    | cons x u ih =>
      intro e he
      simp only [rows, List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · simp only [eval, List.flatMap_cons, List.flatMap_nil, List.append_nil, letter]
        exact ⟨hp x u, isReduced_toWord⟩
      · simp only [eval, List.flatMap_cons, List.flatMap_nil, List.append_nil, base]
        exact ⟨hq x u, isReduced_toWord⟩
      · simp only [eval, List.flatMap_cons, List.flatMap_nil, List.append_nil, base]
        rw [show mk (x :: u) = mk [x] * mk u from rfl, map_mul]
        exact ⟨hr x u, isReduced_toWord⟩
      · exact ih e he
  refine ⟨σ, fun e he => ?_⟩
  rcases List.mem_cons.1 he with rfl | he
  · simp only [eval, List.flatMap_cons, List.flatMap_nil, List.append_nil, base]
    exact ⟨toWord_eq_nil_iff.2 ht, isReduced_toWord⟩
  · exact allRows w e he

private theorem lift_of_solves {w : Equation k} {σ : Slot k → Word (Fin k)}
    (h : Solves σ (triangulate w)) :
    FreeGroup.lift (Sum.elim FreeGroup.of fun i => FreeGroup.mk (σ (.inl i)))
      (FreeGroup.mk w) = 1 := by
  let φ := FreeGroup.lift (Sum.elim FreeGroup.of fun i => mk (σ (.inl i)))
  have letter (x : (Fin k ⊕ ℕ) × Bool) : φ (mk [x]) = mk (read σ (embed x)) := by
    obtain ⟨a | i, _ | _⟩ := x <;>
      simp [SignedWordSystem.read, embed, orient, φ, lift_mk, of, inv_mk, invRev]
  have aux (u : Equation k) (hu : Solves σ (rows u)) : φ (mk u) = mk (read σ (slot u 0)) := by
    induction u with
    | nil =>
      have h0 := hu _ (by rw [rows]; exact List.mem_cons_self)
      simp only [eval, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h0
      rw [h0, ← one_eq_mk, map_one, one_eq_mk]
    | cons x u ih =>
      rw [rows] at hu
      simp only [Solves, List.forall_mem_cons, eval, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hu
      obtain ⟨h1, h2, h3, ht⟩ := hu
      have hinv : read σ (slot (x :: u) 2 false) = invRev (read σ (slot (x :: u) 2)) := rfl
      rw [show mk (x :: u) = mk [x] * mk u from rfl, map_mul, letter, ih ht, h1, h2, h3, hinv,
        ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, mul_assoc, mul_inv_cancel_left]
  have hs := h _ List.mem_cons_self
  simp only [eval, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hs
  exact (aux w (fun e he => h e (List.mem_cons_of_mem _ he))).trans (congrArg mk hs)

/-- A computable upper bound on the lengths of some solution, when a solution exists. -/
theorem exists_computable_solution_bound (k : ℕ) :
    ∃ B : Equation k → ℕ, Computable B ∧ ∀ w : Equation k, w.Solvable →
      ∃ t : ℕ → FreeGroup (Fin k), (∀ i, (t i).toWord.length ≤ B w) ∧
        FreeGroup.lift (Sum.elim FreeGroup.of t) (FreeGroup.mk w) = 1 := by
  obtain ⟨B, hB, hsmall⟩ := small_solutions
  refine ⟨fun w => B (12 * w.length + 4), hB.comp ?_, fun w hw => ?_⟩
  · exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 12) Primrec.list_length)
      (Primrec.const 4)).to_comp
  · obtain ⟨σ, hs, hσ⟩ := hsmall _ _ (size_triangulate w).le (good_triangulate hw)
    refine ⟨fun i => mk (σ (.inl i)), fun i => ?_, lift_of_solves hs⟩
    exact (Red.length_le reduce.red).trans (hσ (.inl i))

end Equation

/-- For each natural number $k$ there is an algorithm with the following specification. Its
input is a word in the generators of the free group $F_k$ and any number of unknowns, allowing
inverses. It accepts exactly when some assignment of elements of $F_k$ to the unknowns makes
the word equal to the identity, and halts on every input.

Source: E. I. Khukhro
and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue
(2026), Archive of Solved Problems, Problem 1.18 (A. Tarski; Yu. L. Ershov) (not read; unverified);
resolution: G. S. Makanin, Equations in a free group, Math. USSR-Izv. 21 (1983), 483-546; G. S.
Makanin, Decidability of the universal and positive theories of a free group, Math. USSR-Izv. 25
(1985), 75-88. -/
public theorem freeGroupEquationSolvabilityDecidable_holds :
    freeGroupEquationSolvabilityDecidable := by
  intro k
  obtain ⟨B, hB, hsol⟩ := Equation.exists_computable_solution_bound k
  exact Equation.computablePred_solvable_of_bound hB hsol

end MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
