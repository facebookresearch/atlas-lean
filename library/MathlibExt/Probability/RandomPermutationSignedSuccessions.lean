/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KingFlatPOPSymmetry
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Signed successions in a uniform permutation

Write a uniform permutation of $N=n+1$ labels as a linear word. A signed succession
joins values $i,i+1$ that occur in consecutive positions, in either increasing or
decreasing order. There is no edge between the last and first positions or labels.
For prescribed marks on $j$ value edges, adjacent marks must agree in sign. A
compatible prescription has $(N-j)!$ completions: inserting the smallest label
leaves the previously prescribed edges intact precisely at unused gaps. Without
prescribed signs the multiplier is $2^r$, where $r$ is the number of marked runs.

A sign word with $d$ changes needs at least one unmarked edge at each change.
It has $\binom{n-d}{j}$ placements. Summing over sign words gives the joint
generating function and, by binomial inversion, independent Poisson(1) limits for
the two counts. At the origin the generating function is the king probability.
The first-order contribution cancels there. The second-order coefficient is
$-2e^{-2}$, so $\Pr(\mathrm{king})=e^{-2}(1-2/N^2)+o(N^{-2})$.
The proof bounds the centered sieve summands uniformly before interchanging
the limit and the sum; a fixed number of terms would not suffice.

Source: [A. Frieze and M. Karoński, *Introduction to Random Graphs*
(§21.1)][frieze2026randomgraphs] (not read; unverified) for the
uniform permutation model only. The completion counts and asymptotics are derived
here. The zero event uses the existing `MetaMathlibExt.IsKingPerm` predicate.
-/

noncomputable section
open Finset Function Equiv Filter Topology
namespace MathlibExt.Probability.RandomPermutationSignedSuccessions

private abbrev Word (n : ℕ) := Perm (Fin (n + 1))

private abbrev Marks (n : ℕ) := Fin n → Option Bool

private def link (b : Bool) (u v : ℕ) : Prop := if b then u + 1 = v else v + 1 = u

private def hits {n} (p : Word n) (i : Fin n) (b : Bool) := link b (p i.castSucc) (p i.succ)

private def legal {n} (w : Marks n) (p : Word n) := ∀ i b, w i = some b → hits p i b

private def marked {n} (w : Marks n) := univ.filter (fun i ↦ (w i).isSome)

private def good {n} (w : Marks n) := ∀ i j :
    Fin n, i.val + 1 = j.val → ∀ a b, w i = some a → w j = some b → a = b

private def number {X : Type*} (P : X → Prop) := Nat.card {x // P x}

private lemma num_filter {X} [Fintype X] (P : X → Prop) [DecidablePred P] :
    number P = (univ.filter P).card := by
  rw [number, Nat.card_eq_fintype_card, Fintype.card_subtype]

private def upper {n} (p : Word n) (i : Fin n) : Fin (n + 2) :=
    (max (p i.castSucc) (p i.succ)).castSucc

private def cuts {n} (p : Word n) (w : Marks n) := (marked w).image (upper p)

private def slot {n} (p : Word n) (b : Bool) := if b then (p 0).castSucc else (p 0).succ

private def ok {n} (p : Word n) (g : Fin (n + 2)) (a : Option Bool) :=
    ∀ b, a = some b → g = slot p b

private lemma mv {n} (g : Fin (n + 1)) (x : Fin n) :
    (g.succAbove x).val = if x.val < g.val then x.val else x.val + 1 := by
  by_cases h : x.castSucc < g
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left (show x.val < g.val from h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), ite_eq_right (show ¬ x.val < g.val from
        h)]
    rfl

private lemma lift_link {n} (g : Fin (n + 1)) (x y : Fin n) (b : Bool) :
    link b (g.succAbove x) (g.succAbove y) ↔ link b x y ∧ g.val ≠ max x.val y.val := by
  simp only [mv]
  cases b <;> simp only [link, Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;> omega

private lemma new_link {n} (g : Fin (n + 2)) (p : Word n) (b : Bool) :
    link b g (g.succAbove (p 0)) ↔ g = slot p b := by
  rw [mv, ← Fin.val_inj]
  cases b <;> simp only [link, slot, Bool.false_eq_true, ite_true, ite_false, Fin.val_castSucc,
      Fin.val_succ] <;> split_ifs <;> omega
-- Inserting the new smallest value does not break an old bond unless its gap was used.

private lemma lift_ok {n} (a : Option Bool) (w : Marks n) (p : Word n) (g : Fin (n + 2)) :
    legal (Fin.cons a w) (Perm.decomposeFin'Symm g p) ↔ legal w p ∧ g ∉ cuts p w ∧ ok p g a := by
  classical
  have old (i : Fin n) (b : Bool) : hits (Perm.decomposeFin'Symm g p) i.succ b ↔ hits p i b ∧
      g ≠ upper p i := by
    change link b (g.succAbove (p i.castSucc)) (g.succAbove (p i.succ)) ↔ _
    rw [lift_link]
    apply and_congr_right
    intro _
    apply not_congr
    simpa only [upper, Fin.val_castSucc, Fin.val_max] using (Fin.val_inj (a := g) (b := upper p i))
  have new (b : Bool) : hits (Perm.decomposeFin'Symm g p) 0 b ↔ g = slot p b := new_link g p b
  constructor
  · intro h
    refine ⟨fun i b e ↦ ((old i b).mp (h _ b (by simpa using e))).1, ?_, fun b e ↦
        (new b).mp (h _ b (by simpa using e))⟩
    rintro hg
    obtain ⟨i, hi, eq⟩ := mem_image.mp hg
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
    exact ((old i b).mp (h _ b (by simpa using hb))).2 eq.symm
  · rintro ⟨h, c, s⟩ i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact fun b e ↦ (new b).mpr (s b (by simpa using e))
    · intro b e
      have ex : w j = some b := by
        simpa using e
      apply (old j b).mpr
      exact ⟨h j b ex, fun eq ↦ c (eq ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,
          Option.isSome_iff_exists.mpr ⟨b, ex⟩⟩))⟩

private lemma ends {a b c d : ℕ} {u v : Bool} (h : link u a b) (g : link v c d) (eq : max a b =
    max c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases u <;> cases v <;> simp [link] at h g <;> omega

private lemma cuts_card {n} {w : Marks n} {p : Word n} (h : legal w p) :
    (cuts p w).card = (marked w).card := by
  apply card_image_of_injOn
  intro i hi j hj e
  obtain ⟨b, bh⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
  obtain ⟨c, ch⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hj).2
  obtain e | e := ends (h i b bh) (h j c ch) (congrArg Fin.val e)
  all_goals apply Fin.ext
  · exact congrArg (Fin.val (n := n + 1)) (p.injective (Fin.ext e.1))
  · have a := congrArg Fin.val (p.injective (Fin.ext e.1))
    have b := congrArg Fin.val (p.injective (Fin.ext e.2))
    simp only [Fin.val_castSucc, Fin.val_succ] at a b
    omega
-- A marked first edge forces one slot; that slot can conflict only with the next edge.

private lemma slot_free {n} {w : Marks n} {p : Word n} (h : legal w p) (b : Bool) :
    slot p b ∉ cuts p w ↔ ∀ j : Fin n, j.val = 0 → ∀ c, w j = some c → b = c := by
  classical
  constructor
  · intro no j zero c wc
    by_contra ne
    have zed : j.castSucc = 0 := Fin.ext zero
    have l := h j c wc
    unfold hits at l
    rw [zed] at l
    apply no
    apply mem_image.mpr
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, Option.isSome_iff_exists.mpr ⟨c, wc⟩⟩, ?_⟩
    apply Fin.ext
    unfold upper slot
    rw [zed]
    cases b <;> cases c <;> simp_all [link, Fin.val_max] <;> omega
  · intro co bad
    obtain ⟨j, m, e⟩ := mem_image.mp bad
    obtain ⟨c, wc⟩ := Option.isSome_iff_exists.mp (mem_filter.mp m).2
    have l := h j c wc
    unfold hits at l
    have eq := congrArg Fin.val e
    unfold upper slot at eq
    have neq : (p j.succ).val ≠ (p 0).val := fun v ↦ Fin.succ_ne_zero j (p.injective (Fin.ext v))
    have root (r : (p j.castSucc).val = (p 0).val) : j.val = 0 :=
        congrArg Fin.val (p.injective (Fin.ext r))
    cases b <;> cases c <;> simp only [link, Bool.false_eq_true, ite_true, ite_false,
        Fin.val_castSucc, Fin.val_max, Fin.val_succ] at eq l <;> have rr :=
        co j (root (by omega)) _ wc <;> simp_all <;> omega

private lemma good_cons {n} (a : Option Bool) (w : Marks n) :
    good (Fin.cons a w) ↔ good w ∧ ∀ b, a = some b → ∀ j :
    Fin n, j.val = 0 → ∀ c, w j = some c → b = c := by
  constructor
  · intro h
    refine ⟨fun i j e u v f g ↦ h i.succ j.succ (by simpa using e) _ _ (by simpa using
        f) (by simpa using g), ?_⟩
    intro b e j hj c f
    exact h 0 j.succ (by simp [hj]) _ _ (by simpa using e) (by simpa using f)
  · rintro ⟨h, z⟩ i j eq u v f g
    revert eq f g
    refine Fin.cases ?_ (fun s ↦ ?_) i
    · refine Fin.cases ?_ (fun t ↦ ?_) j
      · simp
      · intro eq f g
        exact z u (by simpa using f) t (by simp at eq; omega) v (by simpa using g)
    · refine Fin.cases ?_ (fun t ↦ ?_) j
      · simp
      · intro eq f g
        exact h s t (by simp at eq; omega) u v (by simpa using f) (by simpa using g)

private def cnt {n} (w : Marks n) := number (legal w)

private lemma cons_card {n} (w : Marks n) (a : Option Bool) :
    (marked (Fin.cons a w)).card = (marked w).card + (if a.isSome then 1 else 0) := by
  classical
  simp only [marked, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ac_rfl
open scoped Classical in
private lemma cnt_cons {n} (a : Option Bool) (w : Marks n) : cnt (Fin.cons a w) = ∑ p :
    Word n, if legal w p then ((univ.filter (fun g : Fin (n + 2) ↦ g ∉ cuts p w ∧
    ok p g a)).card) else 0 := by
  classical
  rw [cnt, num_filter, card_filter, ← Perm.decomposeFin'.symm.sum_comp]
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro p _
  rw [card_filter]
  split_ifs with h
  · apply sum_congr rfl
    intro g _
    change (if legal (Fin.cons a w) (Perm.decomposeFin'Symm g p) then 1 else 0) = _
    simp [lift_ok, h]
  · apply sum_eq_zero
    intro g _
    change (if legal (Fin.cons a w) (Perm.decomposeFin'Symm g p) then 1 else 0) = _
    simp [lift_ok, h]
open scoped Classical in
private lemma count {n} (w : Marks n) :
    cnt w = if good w then (n + 1 - (marked w).card).factorial else 0 := by
  classical
  induction n with
  | zero =>
    have eq : ∀ p : Word 0, legal w p := fun _ i ↦ Fin.elim0 i
    have g : good w := fun i ↦ Fin.elim0 i
    simp [cnt, num_filter, eq, g, marked, Word]
  | succ n ih =>
    let a := w 0
    let t := Fin.tail w
    have id : w = Fin.cons a t := (Fin.cons_self_tail w).symm
    rw [id, cnt_cons, cons_card, good_cons]
    let s := (marked t).card
    have le : s ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    let C := ∀ b, a = some b → ∀ j : Fin n, j.val = 0 → ∀ c, t j = some c → b = c
    let k := if a.isSome then (if C then 1 else 0) else n + 2 - s
    have eq (p) (h : legal t p) : (univ.filter (fun g : Fin (n + 2) ↦ g ∉ cuts p t ∧
        ok p g a)).card = k := by
      cases e : a with
      | none =>
        simp only [e, ok, reduceCtorEq, false_implies, implies_true, and_true, k,
          Option.isSome_none, Bool.false_eq_true, ite_false]
        rw [show univ.filter (fun x ↦ x ∉ cuts p t) = (cuts p t)ᶜ by ext; simp]
        rw [card_compl, cuts_card h, Fintype.card_fin]
      | some b =>
        have cp : C ↔ slot p b ∉ cuts p t := by
          simp only [C, e, Option.some.injEq, forall_eq']
          exact (slot_free h b).symm
        simp only [e, ok, k, Option.some.injEq, forall_eq', Option.isSome_some, ite_true]
        by_cases okC : C
        · rw [ite_eq_left okC]
          have y := cp.mp okC
          rw [show univ.filter (fun g ↦ g ∉ cuts p t ∧ g = slot p b) =
            {slot p b} by ext x; simp only [mem_filter, mem_univ, true_and,
            mem_singleton]; exact ⟨And.right, fun r ↦ ⟨r ▸ y, r⟩⟩, card_singleton]
        · rw [ite_eq_right okC]
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro g hg
          obtain ⟨z, rfl⟩ := (mem_filter.mp hg).2
          exact okC (cp.mpr z)
    have sum : (∑ p : Word n, if legal t p then (univ.filter (fun g : Fin (n + 2) ↦ g ∉ cuts p t ∧
        ok p g a)).card else 0) = cnt t * k := by
      have r (p : Word n) : (if legal t p then (univ.filter (fun g : Fin (n + 2) ↦ g ∉ cuts p t ∧
          ok p g a)).card else 0) = (if legal t p then k else 0) := by
        split_ifs with h
        · exact eq p h
        · rfl
      simp_rw [r, ← sum_filter, sum_const, nsmul_eq_mul, cnt, num_filter]
      rfl
    rw [sum, ih]
    change _ = @ite ℕ (good t ∧ C) (Classical.propDecidable _) (n + 2 - (s +
        if a.isSome then 1 else 0)).factorial 0
    cases ea : a with
    | none =>
      have y : C := by
        simp [C, ea]
      simp only [k, ea, Option.isSome_none, Bool.false_eq_true, ite_false, and_iff_left y,
        Nat.add_zero]
      change (if good t then (n + 1 - s).factorial else 0) * (n + 2 - s) = _
      rw [show n + 2 - s = n + 1 - s + 1 by omega, Nat.factorial_succ]
      split_ifs <;> simp [mul_comm]
    | some b =>
      simp only [k, ea, Option.isSome_some, ite_true]
      split_ifs <;> simp_all [s]

private def history {n} (w : Marks n) := (List.ofFn w).filterMap id

private def agrees (p a : Option Bool) := ∀ b c, p = some b → a = some c → b = c

private def chain (p : Option Bool) : List (Option Bool) → Prop
  | [] =>
    True
  | a :: l =>
    agrees p a ∧ chain a l

private lemma chain_cons {n} (p : Option Bool) (w : Marks n) :
    chain p (List.ofFn w) ↔ good w ∧ ∀ i : Fin n, i.val = 0 → agrees p (w i) := by
  induction n generalizing p with
  | zero =>
    simp [chain, good]
  | succ n ih =>
    let a := w 0
    let t := Fin.tail w
    rw [show w = Fin.cons a t from (Fin.cons_self_tail w).symm, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, chain, ih, good_cons]
    have first : (∀ i : Fin (n + 1), i.val = 0 → agrees p ((Fin.cons (α := fun _ ↦
        Option Bool) a t i))) ↔ agrees p a := ⟨fun h ↦ by simpa using h 0 rfl, fun h i e ↦
        by obtain rfl : i = 0 := Fin.ext e; simpa using h⟩
    rw [first]
    unfold agrees
    constructor
    · rintro ⟨prev, old, last⟩
      exact ⟨⟨old, fun b e i z c f ↦ last i z b c e f⟩, prev⟩
    · rintro ⟨⟨old, last⟩, prev⟩
      exact ⟨prev, old, fun i z b c e f ↦ last b e i z c f⟩

private lemma chain_good {n} (w : Marks n) : chain none (List.ofFn w) ↔ good w := by
  rw [chain_cons]
  simp [agrees]

private def shifts (p : Option Bool) : List Bool → ℕ
  | [] =>
    0
  | b :: bs =>
    (if p = some (!b) then 1 else 0) + shifts (some b) bs

private def placements (n : ℕ) (p : Option Bool) (s : List Bool) :=
    number (fun w : Marks n ↦ history w = s ∧ chain p (List.ofFn w))

private lemma sum_marks {n} (F : Marks (n + 1) → ℕ) : (∑ w, F w) = ∑ a : Option Bool, ∑ w :
    Marks n, F (Fin.cons a w) := by
  let e : Marks (n + 1) ≃ Option Bool × Marks n :=
      ⟨fun w ↦ (w 0, Fin.tail w), fun z ↦ Fin.cons z.1 z.2, fun w ↦ Fin.cons_self_tail w, fun z ↦
      by cases z; simp⟩
  rw [← e.symm.sum_comp F, Fintype.sum_prod_type]
  rfl

private lemma vect {n} (a : Option Bool) (w : Marks n) :
    List.ofFn (Fin.cons (α := fun _ ↦ Option Bool) a w) = a :: List.ofFn w := by
  rw [List.ofFn_succ]
  rfl

private lemma hist_cons {n} (a : Option Bool) (w : Marks n) :
    history (Fin.cons a w) = match a with | none => history w | some b => b :: history w := by
  cases a <;> simp [history]

private lemma place_step {n} (p : Option Bool) (s : List Bool) :
    placements (n + 1) p s = placements n none s + (match s with
      | [] => 0
      | b :: t => if p = some (!b) then 0 else placements n (some b) t) := by
  classical
  rw [placements, num_filter, card_filter, sum_marks, Fintype.sum_option]
  have hnone : (∑ w : Marks n, if history (Fin.cons none w) = s ∧
      chain p (List.ofFn (Fin.cons none w)) then 1 else 0) = placements n none s := by
    simp only [placements, num_filter, card_filter, hist_cons, vect, chain]
    simp only [show agrees p none by simp [agrees], true_and]
  rw [hnone]
  congr 1
  rw [Fintype.sum_bool]
  cases s with
  | nil =>
    simp [hist_cons]
  | cons b s =>
    cases p with
    | none =>
      cases b <;> simp only [placements, num_filter, card_filter, hist_cons, vect, chain] <;>
          simp [agrees]
    | some c =>
      cases c <;> cases b <;> simp only [placements, num_filter, card_filter, hist_cons, vect,
          chain] <;> simp [agrees]

private lemma shifts_le (p : Option Bool) (s : List Bool) : shifts p s ≤ s.length := by
  induction s generalizing p with
  | nil =>
    simp [shifts]
  | cons b s ih =>
    have h := ih (some b)
    simp only [shifts, List.length_cons]
    split_ifs <;> omega
-- Each change of sign in the selected word forces a vacant edge between its two marks.

private lemma place_formula (n : ℕ) (p : Option Bool) (s : List Bool) :
    placements n p s = (n - shifts p s).choose s.length := by
  induction n generalizing p s with
  | zero =>
    cases s with
    | nil =>
      simp [placements, num_filter, history, chain, shifts]
    | cons b s =>
      simp [placements, num_filter, history, chain, Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    rw [place_step]
    cases s with
    | nil =>
      simp [ih, shifts]
    | cons b s =>
      simp only [ih, shifts, List.length_cons, reduceCtorEq, ite_false, zero_add]
      by_cases e : p = some (!b)
      · simp only [e, ite_true, add_zero]
        congr 1
        omega
      · simp only [e, ite_false, zero_add]
        let d := shifts (some b) s
        change (n - d).choose (s.length + 1) + (n - d).choose s.length = (n +
            1 - d).choose (s.length + 1)
        have le := shifts_le (some b) s
        by_cases l : d ≤ n
        · rw [show n + 1 - d = (n - d) + 1 by omega, Nat.choose_succ_succ]
          exact Nat.add_comm ..
        · rw [show n - d = 0 by omega, show n + 1 - d = 0 by omega]
          have u : 0 < s.length := by
            dsimp [d] at l
            omega
          simp [Nat.choose_eq_zero_of_lt u]

private lemma marked_len {n} (w : Marks n) : (history w).length = (marked w).card := by
  induction n with
  | zero =>
    simp [history, marked]
  | succ n ih =>
    let a := w 0
    let t := Fin.tail w
    rw [show w = Fin.cons a t from (Fin.cons_self_tail w).symm, cons_card]
    have e := ih t
    cases h : a <;> simpa [history, List.ofFn_succ, h] using e

private lemma placements_good {n} (s : List Bool) :
    number (fun w : Marks n ↦ history w = s ∧ good w) = (n - shifts none s).choose s.length := by
  rw [← place_formula n none s]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun w ↦ and_congr_right (fun _ ↦ (chain_good w).symm))
open scoped Classical in
private def posMarks {n} (p : Word n) (b : Bool) := univ.filter (fun i : Fin n ↦ hits p i b)

private def ofSets {n} (A B : Finset (Fin n)) (i : Fin n) :=
    if i ∈ A then some true else if i ∈ B then some false else none

private def group {n} (w : Marks n) (b : Bool) := univ.filter (fun i ↦ w i = some b)

private lemma in_group {n w b} {i : Fin n} : i ∈ group w b ↔ w i = some b := by
  simp [group]

private lemma in_pos {n p b} {i : Fin n} : i ∈ posMarks p b ↔ hits p i b := by
  classical
  simp only [posMarks, mem_filter, mem_univ, true_and]

private lemma pos_disj {n} (p : Word n) : Disjoint (posMarks p true) (posMarks p false) := by
  apply disjoint_left.mpr
  intro i a b
  have x := in_pos.mp a
  have y := in_pos.mp b
  simp only [hits, link, ite_true, Bool.false_eq_true, ite_false] at x y
  omega

private def setsEquiv {n} (p : Word n) :
    {w : Marks n // legal w p} ≃ ↥((posMarks p true).powerset) × ↥((posMarks p false).powerset)
    where
  toFun w := (⟨group w.val true, mem_powerset.mpr (fun _ h ↦ in_pos.mpr (w.2 _ _ (in_group.mp h)))⟩,
      ⟨group w.val false, mem_powerset.mpr (fun _ h ↦ in_pos.mpr (w.2 _ _ (in_group.mp h)))⟩)
  invFun z := ⟨ofSets z.1.val z.2.val, fun i b h ↦ by
    unfold ofSets at h
    split_ifs at h with a c
    · have bb := Option.some.inj h
      subst b
      exact in_pos.mp ((mem_powerset.mp z.1.2) a)
    · have bb := Option.some.inj h
      subst b
      exact in_pos.mp ((mem_powerset.mp z.2.2) c)
    ⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    change ofSets (group w.val true) (group w.val false) i = w.val i
    cases e : w.val i with
    | none =>
      simp [ofSets, in_group, e]
    | some b =>
      cases b <;> simp [ofSets, in_group, e]
  right_inv z := by
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;> rw [in_group]
    · change ofSets _ _ i = some true ↔ _
      simp [ofSets]
    · change ofSets _ _ i = some false ↔ _
      have d := Finset.disjoint_left.mp (pos_disj p)
      by_cases a : i ∈ z.1.val
      · have miss : i ∉ z.2.val := fun b ↦ d ((mem_powerset.mp z.1.2) a) ((mem_powerset.mp z.2.2) b)
        simp [ofSets, a, miss]
      · by_cases b : i ∈ z.2.val <;> simp [ofSets, a, b]

private lemma hist_count {n} (w : Marks n) (b : Bool) : (history w).count b = (group w b).card := by
  induction n with
  | zero =>
    simp [history, group]
  | succ n ih =>
    let a := w 0
    let t := Fin.tail w
    rw [show w = Fin.cons a t from (Fin.cons_self_tail w).symm, hist_cons, group, card_filter,
      Fin.sum_univ_succ]
    have e := ih t
    rw [group, card_filter] at e
    cases a with
    | none =>
      simpa using e
    | some c =>
      by_cases h : c = b <;> simp [h, Ne.symm, e, eq_comm, Nat.add_comm]
open scoped Classical in
private lemma group_sizes {n} (p : Word n) (F : ℕ → ℕ → ℝ) :
    (∑ w : Marks n, if legal w p then F ((history w).count true) ((history w).count false) else 0) =
    ∑ i ∈ range ((posMarks p true).card + 1), ∑ j ∈ range ((posMarks p false).card + 1),
    (((posMarks p true).card.choose i : ℝ) * ((posMarks p false).card.choose j : ℝ)) * F i j := by
  classical
  let A := posMarks p true
  let B := posMarks p false
  have collect (S : Finset (Fin n)) (f : ℕ → ℝ) :
      (∑ x : ↥S.powerset, f x.val.card) = ∑ i ∈ range (S.card + 1), (S.card.choose i : ℝ) *
      f i := by
    rw [Finset.sum_coe_sort S.powerset (fun x ↦ f x.card), sum_powerset]
    simp_rw [sum_powersetCard, nsmul_eq_mul]
  rw [← sum_filter]
  have e := sum_subtype (univ.filter (fun w : Marks n ↦ legal w p)) (p := fun w ↦ legal w p) (F :=
      inferInstance) (by simp) (fun w ↦ F ((history w).count true) ((history w).count false))
  rw [e]
  simp_rw [hist_count]
  erw [(setsEquiv p).sum_comp (fun z ↦ F z.1.val.card z.2.val.card), Fintype.sum_prod_type]
  change (∑ a : ↥A.powerset, ∑ b : ↥B.powerset, F a.val.card b.val.card) = _
  simp_rw [collect B]
  rw [collect A (fun i ↦ ∑ j ∈ range (B.card + 1), (B.card.choose j : ℝ) * F i j)]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

private abbrev Code (n : ℕ) := (j : Fin (n + 1)) × (Fin j.val → Bool)

private def code {n} (w : Marks n) : Code n :=
    ⟨⟨(history w).length, Nat.lt_succ_of_le (marked_len w ▸ (card_le_univ _).trans_eq
    (Fintype.card_fin n))⟩, (history w).get⟩

private def word {n} (z : Code n) := List.ofFn z.2

private lemma recover {n} (w : Marks n) : word (code w) = history w := by
  simp [word, code, List.ofFn_get]

private lemma word_inj {n} : Injective (word (n := n)) := by
  rintro ⟨i, f⟩ ⟨j, g⟩ e
  have len : i = j := Fin.ext (by simpa only [word, List.length_ofFn] using congrArg List.length e)
  subst j
  have eq : f = g := List.ofFn_inj.mp e
  subst g
  rfl

private def denom (n : ℕ) := ((n + 1).factorial : ℝ)

private def mean {n} (F : Word n → ℝ) := (∑ p, F p) / denom n

private def ratio (N j r : ℕ) : ℝ := ((N - r).choose j : ℝ) / (N.choose j : ℝ)

private lemma factorial_ratio {n j : ℕ} (le : j ≤ n + 1) (d : ℕ) :
    ((n - d).choose j : ℝ) * (n + 1 - j).factorial / denom n = ratio (n + 1) j (d + 1) /
    j.factorial := by
  unfold denom ratio
  rw [Nat.add_sub_add_right]
  have pos := Nat.choose_pos le
  have id := Nat.choose_mul_factorial_mul_factorial le
  have e : ((n + 1).choose j : ℝ) * j.factorial * (n + 1 - j).factorial = (n + 1).factorial := by
    exact_mod_cast id
  field_simp
  linear_combination ((n - d).choose j : ℝ) * e

private lemma weighted {n} (F : ℕ → ℕ → ℝ) :
    mean (fun p : Word n ↦ ∑ i ∈ range ((posMarks p true).card + 1),
    ∑ j ∈ range ((posMarks p false).card + 1), (((posMarks p true).card.choose i : ℝ) *
    ((posMarks p false).card.choose j : ℝ)) * F i j) = ∑ j ∈ range (n + 1), ∑ s : Fin j → Bool,
    ratio (n + 1) j (shifts none (List.ofFn s) + 1) / j.factorial * F ((List.ofFn s).count true)
    ((List.ofFn s).count false) := by
  classical
  let H (s : List Bool) := F (s.count true) (s.count false)
  unfold mean
  simp_rw [← group_sizes]
  rw [sum_comm]
  have row (w : Marks n) : (∑ p : Word n, if legal w p then H (history w) else 0) =
      (if good w then (n + 1 - (history w).length).factorial else 0 : ℕ) * H (history w) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← num_filter, marked_len, ← count]
    rfl
  change (∑ w : Marks n, ∑ p : Word n, if legal w p then H (history w) else 0) / _ = _
  simp_rw [row]
  rw [← sum_fiberwise univ code, Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∑ s : Fin j → Bool, ratio (n +
    1) j (shifts none (List.ofFn s) + 1) / j.factorial * H (List.ofFn s)), sum_div]
  apply sum_congr rfl
  intro j _
  rw [sum_div]
  apply sum_congr rfl
  intro s _
  let z : Code n := ⟨j, s⟩
  let t := word z
  have eq (w : Marks n) : code w = z ↔ history w = t :=
      ⟨fun e ↦ (recover w).symm.trans (congrArg word e), fun e ↦ word_inj ((recover w).trans e)⟩
  have len : t.length = j.val := List.length_ofFn
  have val (w : Marks n) (hw : code w = z) :
      ((if good w then (n + 1 - (history w).length).factorial else 0 : ℕ) : ℝ) * H (history w) =
      (if good w then (n + 1 - j.val).factorial * H t else 0 : ℝ) := by
    rw [(eq _).mp hw, len]
    split_ifs <;> simp
  rw [sum_congr rfl (fun w hw ↦ val w (mem_filter.mp hw).2), ← sum_filter, filter_filter, sum_const,
    nsmul_eq_mul]
  have sets : univ.filter (fun w : Marks n ↦ code w = z ∧ good w) = univ.filter (fun w ↦ history w =
      t ∧ good w) := by
    ext
    simp only [mem_filter, mem_univ, true_and, eq]
  rw [sets, ← num_filter, placements_good, len]
  change _ = ratio _ _ (_ + 1) / _ * H t
  rw [← factorial_ratio (Nat.le_of_lt j.isLt)]
  change ((n - shifts none t).choose j.val : ℝ) * (_ * H t) / _ =
      ((n - shifts none t).choose j.val : ℝ) * _ / _ * H t
  ring

private def red (N j : ℕ) := (j : ℝ) / N

private def red2 (N j : ℕ) := red N j * red (N - 1) (j - 1)

private def red3 (N j : ℕ) := red N j * red2 (N - 1) (j - 1)

private lemma rat_le (N j r : ℕ) : 0 ≤ ratio N j r ∧ ratio N j r ≤ 1 := by
  unfold ratio
  constructor
  · positivity
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_choose j (Nat.sub_le ..)))
        (Nat.cast_nonneg _)
-- Removing one more available location gives the discrete derivative of the inclusion ratio.

private lemma delta {N j r : ℕ} (jr : j ≤ N) (lt : r < N) :
    ratio N j (r + 1) = ratio N j r - red N j * ratio (N - 1) (j - 1) r := by
  cases N with
  | zero =>
    omega
  | succ N =>
    cases j with
    | zero =>
      simp [red, ratio]
    | succ j =>
      have le : j ≤ N := by
        omega
      have np := Nat.choose_pos le
      have jp := Nat.choose_pos jr
      have h := Nat.add_one_mul_choose_eq N j
      have e : (N + 1 : ℝ) * N.choose j = (N + 1).choose (j + 1) * (j + 1 : ℝ) := by
        exact_mod_cast h
      simp only [ratio, red, Nat.add_sub_add_right, Nat.add_sub_cancel_right, Nat.cast_succ]
      rw [show N + 1 - r = N - r + 1 by omega, show (N - r + 1).choose (j + 1) = (N - r).choose j +
        (N - r).choose (j + 1) from Nat.choose_succ_succ .., Nat.cast_add]
      field_simp
      linear_combination - ((N - r).choose j : ℝ) * e

private lemma rat_zero {N j} (fit : j ≤ N) : ratio N j 0 = 1 := by
  simp [ratio, (Nat.choose_pos fit).ne']

private def oneTerm (N j r : ℕ) := 1 - r * red N j

private def twoTerm (N j r : ℕ) := oneTerm N j r + (r.choose 2 : ℝ) * red2 N j

private def threeTerm (N j r : ℕ) := twoTerm N j r - (r.choose 3 : ℝ) * red3 N j

private lemma bound1 {N j r : ℕ} (fit : j ≤ N) (ok : r ≤ N) : oneTerm N j r ≤ ratio N j r := by
  induction r with
  | zero =>
    simp [oneTerm, rat_zero fit]
  | succ r ih =>
    rw [delta fit (by omega)]
    have a := ih (by omega)
    have z := mul_le_mul_of_nonneg_left (rat_le (N - 1) (j - 1) r).2 (show 0 ≤
        red N j by unfold red; positivity)
    unfold oneTerm at a ⊢
    push_cast
    linarith

private lemma bound2 {N j r : ℕ} (fit : j ≤ N) (ok : r ≤ N) : ratio N j r ≤ twoTerm N j r := by
  induction r with
  | zero =>
    simp [twoTerm, oneTerm, rat_zero fit]
  | succ r ih =>
    rw [delta fit (by omega)]
    have a := ih (by omega)
    have z := mul_le_mul_of_nonneg_left (bound1 (N := N - 1) (j := j - 1) (r :=
        r) (by omega) (by omega)) (show 0 ≤ red N j by unfold red; positivity)
    unfold twoTerm oneTerm red2 at a ⊢
    unfold oneTerm at z
    rw [show (r + 1).choose 2 = r.choose 1 + r.choose 2 from Nat.choose_succ_succ ..,
      Nat.choose_one_right]
    push_cast
    linarith only [a, z]

private lemma bound3 {N j r : ℕ} (fit : j ≤ N) (ok : r ≤ N) : threeTerm N j r ≤ ratio N j r := by
  induction r with
  | zero =>
    simp [threeTerm, twoTerm, oneTerm, rat_zero fit]
  | succ r ih =>
    rw [delta fit (by omega)]
    have a := ih (by omega)
    have z := mul_le_mul_of_nonneg_left (bound2 (N := N - 1) (j := j - 1) (r :=
        r) (by omega) (by omega)) (show 0 ≤ red N j by unfold red; positivity)
    unfold threeTerm twoTerm oneTerm red2 red3 at a ⊢
    unfold twoTerm oneTerm at z
    rw [show (r + 1).choose 2 = r.choose 1 + r.choose 2 from Nat.choose_succ_succ ..,
      Nat.choose_one_right, show (r + 1).choose 3 = r.choose 2 + r.choose 3 from
      Nat.choose_succ_succ ..]
    push_cast
    linarith only [a, z]

private lemma rat_lim (j r : ℕ) : Tendsto (fun n : ℕ ↦ ratio (n + 1) j r) atTop (𝓝 1) := by
  have inf : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have z := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds.div_atTop (a :=
      (j : ℝ)) inf).const_mul (r : ℝ))
  norm_num only [mul_zero, sub_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z tendsto_const_nhds _ (Eventually.of_forall
      (fun n ↦ (rat_le ..).2))
  filter_upwards [eventually_ge_atTop (max j r)] with n h
  simpa only [oneTerm, red, Nat.cast_succ] using (bound1 (N := n + 1) (j := j) (r :=
      r) (by omega) (by omega))
-- Center the inclusion ratio before summing over the order of the sieve. A first-order
-- bound alone does not control the residual after its leading term cancels.
private def residual (N j r : ℕ) : ℝ :=
    (N : ℝ) ^ 2 * ((if j < N then ratio N j r else 0) - 1 + (r : ℝ) * j / N)

private lemma residual_lim (j r : ℕ) :
    Tendsto (fun n : ℕ ↦ residual (n + 1) j r) atTop (𝓝 ((r.choose 2 : ℝ) * j * (j - 1 : ℕ))) := by
  have ni : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ip := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have unit := (tendsto_const_nhds (x := (1 : ℝ))).add ip
  rw [add_zero] at unit
  have quad := unit.const_mul ((r.choose 2 : ℝ) * j * (j - 1 : ℕ))
  rw [mul_one] at quad
  have tn : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
      ni.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have err := (unit.mul (tendsto_const_nhds.div_atTop (a := ((r.choose 3 : ℝ) * j * (j - 1 : ℕ) *
      (j - 1 - 1 : ℕ))) tn))
  rw [mul_zero] at err
  have low := quad.sub err
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low quad _ _ <;>
      filter_upwards [eventually_ge_atTop (max 2 (max j r))] with n h <;> have pos :
      (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  · unfold residual
    rw [ite_eq_left (by omega : j < n + 1)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left (sub_le_sub_right (bound3 (N := n +
        1) (j := j) (r := r) (by omega) (by omega)) 1) ((r : ℝ) * j / (n + 1 : ℕ))) (sq_nonneg _))
    apply le_of_eq
    unfold threeTerm twoTerm oneTerm red3 red2 red
    simp only [Nat.add_sub_cancel_right, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_succ]
    change _ * (1 + 1 / (n : ℝ)) - (1 + 1 / (n : ℝ)) * (_ / ((n : ℝ) - 1)) = _
    field_simp [sub_ne_zero.mpr pos.ne']
    ring
  · unfold residual
    rw [ite_eq_left (by omega : j < n + 1)]
    apply (mul_le_mul_of_nonneg_left (add_le_add_left (sub_le_sub_right (bound2 (N := n + 1) (j :=
        j) (r := r) (by omega) (by omega)) 1) ((r : ℝ) * j / (n + 1 : ℕ))) (sq_nonneg _)).trans_eq
    unfold twoTerm oneTerm red2 red
    simp only [Nat.add_sub_cancel_right, Nat.cast_succ]
    change _ = _ * (1 + 1 / (n : ℝ))
    field_simp
    ring

private lemma residual_bd {N j r : ℕ} (pos : 1 ≤ N) (small : r ≤ j + 1) :
    |residual N j r| ≤ 4 * (j + 1 : ℝ) ^ 4 := by
  have jp : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have rr : (r : ℝ) ≤ j + 1 := by
    exact_mod_cast small
  by_cases fit : j < N
  · have ok : r ≤ N := by
      omega
    have a := bound1 (j := j) fit.le ok
    have b := bound2 (j := j) fit.le ok
    unfold residual
    rw [ite_eq_left fit]
    unfold twoTerm oneTerm at a b
    have np : (0 : ℝ) < N := Nat.cast_pos.mpr pos
    have nonneg : 0 ≤ ratio N j r - 1 + (r : ℝ) * j / N := by
      unfold red at a
      rw [mul_div_assoc]
      linarith
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) nonneg)]
    have v := mul_le_mul_of_nonneg_left b (sq_nonneg (N : ℝ))
    unfold red2 red at v
    by_cases n1 : N = 1
    · subst N
      have j0 : j = 0 := by
        omega
      subst j
      simp [ratio]
    · have nz : (1 : ℝ) < N := by
        exact_mod_cast (show 1 < N by omega)
      have cq : (r.choose 2 : ℝ) ≤ (j + 1 : ℝ) ^ 2 := by
        rw [Nat.cast_choose_two]
        nlinarith [sq_nonneg (r : ℝ), sq_nonneg (j + 1 : ℝ), mul_nonneg (sub_nonneg.mpr rr)
            (show 0 ≤ (j + 1 : ℝ) + r by positivity)]
      have bound : (N : ℝ) / ((N : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        have h : (2 : ℝ) ≤ N := by
          exact_mod_cast (show 2 ≤ N by omega)
        linarith
      apply le_trans _ (show (r.choose 2 : ℝ) * j * (j - 1 : ℕ) * ((N : ℝ) / (N - 1)) ≤ _ from ?_)
      · rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at v
        field_simp at v ⊢
        linarith only [v]
      · have l : ((j - 1 : ℕ) : ℝ) ≤ j + 1 := by
          exact_mod_cast (show j - 1 ≤ j + 1 by omega)
        have w := mul_le_mul (mul_le_mul (mul_le_mul cq (show (j : ℝ) ≤ j +
            1 by linarith) jp (sq_nonneg _)) l (Nat.cast_nonneg _) (by positivity)) bound
            (by positivity) (by positivity)
        nlinarith only [w, pow_nonneg (show 0 ≤ (j + 1 : ℝ) by positivity) 4]
  · unfold residual
    rw [ite_eq_right fit]
    have np : (N : ℝ) ≤ j := Nat.cast_le.mpr (by omega)
    have ln : 0 < (N : ℝ) := Nat.cast_pos.mpr pos
    have eq : (N : ℝ) ^ 2 * (0 - 1 + r * j / N) = -(N : ℝ) ^ 2 + N * r * j := by
      field_simp
      ring
    rw [eq, abs_le]
    have a := mul_le_mul_of_nonneg_right np ln.le
    have b := mul_le_mul_of_nonneg_right rr (Nat.cast_nonneg (α := ℝ) j)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left b ln.le, mul_le_mul_of_nonneg_right np
        (show 0 ≤ (j + 1 : ℝ) * j by positivity), sq_nonneg ((j : ℝ) ^ 2), sq_nonneg (j : ℝ),
        mul_nonneg jp (sq_nonneg (j : ℝ))]

private def plus {j : ℕ} (s : Fin j → Bool) := (List.ofFn s).count true

private def minus {j : ℕ} (s : Fin j → Bool) := (List.ofFn s).count false

private def parts {j : ℕ} (s : Fin j → Bool) := shifts none (List.ofFn s) + 1

private lemma color_sum (j : ℕ) (F : (Fin (j + 1) → Bool) → ℝ) :
    (∑ s, F s) = (∑ s : Fin j → Bool, F (Fin.cons false s)) + ∑ s :
    Fin j → Bool, F (Fin.cons true s) := by
  let e : (Fin (j + 1) → Bool) ≃ Bool × (Fin j → Bool) :=
      ⟨fun s ↦ (s 0, Fin.tail s), fun z ↦ Fin.cons z.1 z.2, Fin.cons_self_tail, fun z ↦
      by cases z; simp⟩
  rw [← e.symm.sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm ..

private lemma list_cons {j : ℕ} (a : Bool) (s : Fin j → Bool) :
    List.ofFn (Fin.cons (α := fun _ ↦ Bool) a s) = a :: List.ofFn s := by
  rw [List.ofFn_succ]
  rfl

private lemma counts_add {j : ℕ} (s : Fin j → Bool) : plus s + minus s = j := by
  induction j with
  | zero =>
    simp [plus, minus]
  | succ j ih =>
    let t := Fin.tail s
    have e := ih t
    rw [show s = Fin.cons (s 0) t from (Fin.cons_self_tail s).symm]
    cases s 0 <;> simp only [plus, minus, list_cons, List.count_cons, beq_self_eq_true, ite_true,
        show (false == true) = false from rfl, show (true == false) = false from rfl,
        Bool.false_eq_true, ite_false, Nat.add_zero] at * <;> omega

private lemma color_moment (j : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ s : Fin j → Bool, F (plus s) (minus s)) = ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
    F i (j - i) := by
  induction j generalizing F with
  | zero =>
    simp [plus, minus]
  | succ j ih =>
    rw [color_sum, sum_choose_succ_mul]
    have left := ih (fun a b ↦ F a (b + 1))
    have right := ih (fun a b ↦ F (a + 1) b)
    simp only [plus, minus, list_cons, List.count_cons, beq_self_eq_true, ite_true,
      show (false == true) = false from rfl, show (true == false) = false from rfl,
      Bool.false_eq_true, ite_false, Nat.add_zero] at *
    rw [left, right]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [show j - i + 1 = j + 1 - i by have l := mem_range.mp hi; omega]

private lemma flip_sum (j : ℕ) (p : Bool) (F : ℕ → ℝ) :
    (∑ s : Fin j → Bool, F (shifts (some p) (List.ofFn s))) = ∑ s : Fin j → Bool, F (plus s) := by
  induction j generalizing p F with
  | zero =>
    simp [plus, shifts]
  | succ j ih =>
    rw [color_sum, color_sum (F := fun s ↦ F (plus s))]
    simp only [list_cons, shifts, plus, List.count_cons, beq_self_eq_true, show (false == true) =
      false from rfl, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
    cases p <;> simp only [Bool.not_false, Bool.not_true, Option.some.injEq, Bool.false_eq_true,
        Bool.true_eq_false, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.one_add] <;>
        first | rw [ih false F, ih true (fun i ↦ F (i + 1))] | rw [ih true F, ih false (fun i ↦
        F (i + 1)), add_comm]
    all_goals rfl

private lemma run_sum (j : ℕ) (F : ℕ → ℝ) : (∑ s : Fin (j + 1) → Bool, F (parts s)) = 2 * ∑ s :
    Fin j → Bool, F (plus s + 1) := by
  rw [color_sum]
  simp only [parts, list_cons, shifts, reduceCtorEq, ite_false, Nat.zero_add]
  rw [flip_sum j false (fun i ↦ F (i + 1)), flip_sum j true (fun i ↦ F (i + 1))]
  ring

private lemma sum_one (j : ℕ) : (∑ s : Fin j → Bool, (plus s : ℝ)) = 2 ^ j * j / 2 := by
  induction j with
  | zero =>
    simp [plus]
  | succ j ih =>
    rw [color_sum]
    simp only [plus, list_cons, List.count_cons, beq_self_eq_true, show (false == true) = false from
      rfl, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, Nat.cast_add, Nat.cast_one] at *
    rw [sum_add_distrib]
    simp_rw [ih]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    ring

private lemma sum_two (j : ℕ) : (∑ s : Fin j → Bool, ((plus s).choose 2 : ℝ)) = 2 ^ j * j *
    (j - 1 : ℝ) / 8 := by
  induction j with
  | zero =>
    simp [plus]
  | succ j ih =>
    rw [color_sum]
    simp only [plus, list_cons, List.count_cons, beq_self_eq_true, show (false == true) = false from
      rfl, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at *
    have cs (i : ℕ) : (i + 1).choose 2 = i + i.choose 2 := by simpa using Nat.choose_succ_succ i 1
    simp_rw [cs, Nat.cast_add]
    rw [sum_add_distrib]
    simp_rw [ih]
    rw [show (∑ s : Fin j → Bool, ((List.ofFn s).count true : ℝ)) = _ from sum_one j]
    push_cast
    rw [pow_succ]
    ring
-- After choosing the first sign, every subsequent sign change is a free binary choice.

private lemma run_linear (j : ℕ) : (∑ s : Fin j → Bool, (parts s : ℝ) * j) = 2 ^ j * ((j : ℝ) * (j +
    1) / 2) := by
  cases j with
  | zero =>
    simp
  | succ j =>
    rw [run_sum j (fun r ↦ (r : ℝ) * (j + 1 : ℕ))]
    push_cast
    simp_rw [add_mul, one_mul]
    rw [sum_add_distrib, ← sum_mul, sum_one, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    ring

private lemma run_quadratic (j : ℕ) :
    (∑ s : Fin j → Bool, ((parts s).choose 2 : ℝ) * j * (j - 1 : ℕ)) = 2 ^ j * ((j : ℝ) *
    (j - 1 : ℝ) ^ 2 * (j + 2) / 8) := by
  cases j with
  | zero =>
    simp
  | succ j =>
    rw [run_sum j (fun r ↦ (r.choose 2 : ℝ) * (j + 1 : ℕ) * (j + 1 - 1 : ℕ))]
    simp only [Nat.add_sub_cancel_right, Nat.cast_succ]
    have cs (i : ℕ) : (i + 1).choose 2 = i + i.choose 2 := by simpa using Nat.choose_succ_succ i 1
    simp_rw [cs, Nat.cast_add]
    rw [← sum_mul, ← sum_mul, sum_add_distrib, sum_one, sum_two]
    rw [pow_succ]
    ring

private lemma bin_transform (a : ℕ) (f : ℕ → ℝ) (v : ℕ) :
    (∑ i ∈ range (v + 1), (v.choose i : ℝ) * ((i.choose a : ℝ) * f (i - a))) = (v.choose a : ℝ) *
    ∑ i ∈ range (v - a + 1), ((v - a).choose i : ℝ) * f i := by
  by_cases le : a ≤ v
  · rw [show v + 1 = a + (v - a + 1) by omega, sum_range_add]
    have lo : (∑ i ∈ range a, (v.choose i : ℝ) * ((i.choose a : ℝ) * f (i - a))) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
      simp
    rw [lo, zero_add, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_sub_cancel_left]
    have e := Nat.choose_mul (n := v) (k := a + i) (s := a) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    exact_mod_cast (show (v.choose (a + i) : ℝ) * ((a + i).choose a * f i) = (v.choose a : ℝ) *
        ((v - a).choose i * f i) by rw [← mul_assoc, ← Nat.cast_mul, e, Nat.cast_mul, mul_assoc])
  · rw [Nat.choose_eq_zero_of_lt (by omega : v < a), Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (by have l := mem_range.mp hi; omega : i < a)]
    simp

private def invC (a i : ℕ) : ℝ := (i.choose a : ℝ) * (-1 : ℝ) ^ (i - a)

private lemma inversion (a v : ℕ) : (∑ i ∈ range (v + 1), (v.choose i : ℝ) * invC a i) = if v =
    a then 1 else 0 := by
  rw [show (∑ i ∈ range (v + 1), (v.choose i : ℝ) * invC a i) = _ from bin_transform a (fun i ↦
    (-1 : ℝ) ^ i) v]
  have sum (k : ℕ) : (∑ i ∈ range (k + 1), (k.choose i : ℝ) * (-1 : ℝ) ^ i) = (1 +
      (-1 : ℝ)) ^ k := by
    rw [add_comm (1 : ℝ), add_pow]
    apply sum_congr rfl
    intro i _
    simp
    ring
  rw [sum]
  by_cases eq : v = a
  · subst v
    simp
  · rw [ite_eq_right eq]
    rcases lt_or_gt_of_ne eq with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (show v - a ≠ 0 by omega)]

private lemma atom_sum {n} (a b : ℕ) :
    mean (fun p : Word n ↦ if (posMarks p true).card = a ∧ (posMarks p false).card =
    b then 1 else 0) = ∑ j ∈ range (n + 1), ∑ s : Fin j → Bool, ratio (n + 1) j (parts s) /
    j.factorial * (invC a (plus s) * invC b (minus s)) := by
  unfold parts plus minus
  rw [← weighted (n := n) (fun i j ↦ invC a i * invC b j)]
  congr 1
  funext p
  have e (i j : ℕ) : (((posMarks p true).card.choose i : ℝ) *
      ((posMarks p false).card.choose j : ℝ)) * (invC a i * invC b j) =
      (((posMarks p true).card.choose i : ℝ) * invC a i) * (((posMarks p false).card.choose j : ℝ) *
      invC b j) := by
    ring
  simp_rw [e, ← mul_sum, inversion, ← sum_mul, inversion]
  split_ifs <;> simp_all

private def series (x : ℝ) (j : ℕ) := x ^ j / j.factorial

private lemma has_exp (x : ℝ) : HasSum (series x) (Real.exp x) := by
  change HasSum (fun j : ℕ ↦ x ^ j / j.factorial) _
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma cutoff {F : ℕ → ℝ} (n : ℕ) :
    HasSum (fun j ↦ if j < n then F j else 0) (∑ j ∈ range n, F j) := by
  classical
  let f (j : ℕ) := if j < n then F j else 0
  have h : HasSum f (∑ j ∈ range n, f j) :=
      hasSum_sum_of_ne_finset_zero (fun j h ↦ ite_eq_right (fun l ↦ h (mem_range.mpr l)))
  convert h using 1
  apply sum_congr rfl
  intro i hi
  simp [f, mem_range.mp hi]

private lemma norm_inv (a j : ℕ) : |invC a j| ≤ 2 ^ j := by
  rw [invC, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.choose_le_two_pow j a

private def atomTerm (n a b j : ℕ) := ∑ s :
    Fin j → Bool, (if j < n + 1 then ratio (n + 1) j (parts s) else 0) / j.factorial *
    (invC a (plus s) * invC b (minus s))

private def limitTerm (a b j : ℕ) := ∑ s :
    Fin j → Bool, (1 : ℝ) / j.factorial * (invC a (plus s) * invC b (minus s))

private lemma atom_series (n a b : ℕ) :
    HasSum (atomTerm n a b) (mean (fun p : Word n ↦ if (posMarks p true).card = a ∧
    (posMarks p false).card = b then 1 else 0)) := by
  rw [atom_sum]
  apply (cutoff (n + 1)).congr_fun
  intro j
  by_cases h : j < n + 1 <;> simp [atomTerm, h]

private lemma atom_bound (n a b j : ℕ) : ‖atomTerm n a b j‖ ≤ series 4 j := by
  unfold atomTerm
  rw [Real.norm_eq_abs]
  apply (abs_sum_le_sum_abs ..).trans
  have bound (s : Fin j → Bool) (_ : s ∈ univ) :
      |(if j < n + 1 then ratio (n + 1) j (parts s) else 0) / (j.factorial : ℝ) * (invC a (plus s) *
      invC b (minus s))| ≤ 2 ^ j / j.factorial := by
    by_cases h : j < n + 1
    · rw [ite_eq_left h, abs_mul, abs_div, abs_mul, abs_of_nonneg (rat_le ..).1,
          abs_of_nonneg (Nat.cast_nonneg _)]
      have eq : (2 : ℝ) ^ plus s * 2 ^ minus s = 2 ^ j := by
        rw [← pow_add, counts_add]
      have z := mul_le_mul (norm_inv a (plus s)) (norm_inv b (minus s)) (abs_nonneg _)
          (by positivity)
      rw [eq] at z
      have a := mul_le_mul (div_le_div_of_nonneg_right (rat_le (n +
          1) j (parts s)).2 (Nat.cast_nonneg (α :=
          ℝ) j.factorial)) z (by positivity) (by positivity)
      apply a.trans_eq
      ring
    · simp only [h, ite_false, zero_div, zero_mul, abs_zero]
      positivity
  apply (sum_le_sum bound).trans_eq
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  unfold series
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  ring

private lemma inverse_exp (a : ℕ) : HasSum (fun j ↦ invC a j / j.factorial) (Real.exp (-1) /
    a.factorial) := by
  let f (j : ℕ) := invC a j / j.factorial
  have zero : (∑ i ∈ range a, f i) = 0 :=
      sum_eq_zero (fun i hi ↦ by simp [f, invC, Nat.choose_eq_zero_of_lt (mem_range.mp hi)])
  have base := (has_exp (-1)).mul_left (1 / (a.factorial : ℝ))
  have tail : HasSum (fun j ↦ f (j + a)) (Real.exp (-1) / a.factorial) := by
    convert base using 1
    · funext j
      have h := Nat.choose_mul_factorial_mul_factorial (n := j + a) (k := a) (by omega)
      rw [Nat.add_sub_cancel_right] at h
      unfold f invC series
      rw [Nat.add_sub_cancel_right]
      field_simp
      exact_mod_cast h
    · ring
  have z := (hasSum_nat_add_iff a).mp tail
  rw [zero, add_zero] at z
  exact z

private lemma joint_lim (a b : ℕ) : Tendsto (fun n ↦ mean (fun p : Word n ↦
    if (posMarks p true).card = a ∧ (posMarks p false).card = b then 1 else 0)) atTop (𝓝 (Real.exp
    (-2) / (a.factorial * b.factorial))) := by
  have point (j : ℕ) : Tendsto (fun n ↦ atomTerm n a b j) atTop (𝓝 (limitTerm a b j)) := by
    unfold atomTerm limitTerm
    apply tendsto_finsetSum
    intro s _
    apply (((rat_lim j (parts s)).div_const _).mul_const _).congr'
    filter_upwards [eventually_ge_atTop j] with n le
    rw [ite_eq_left (by omega : j < n + 1)]
  have h := tendsto_tsum_of_dominated_convergence (has_exp 4).summable point (Eventually.of_forall
      (fun n j ↦ atom_bound n a b j))
  have norm (u : ℕ) : Summable (fun j ↦ ‖invC u j / (j.factorial : ℝ)‖) := by
    apply (has_exp 2).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro j
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial)]
    exact div_le_div_of_nonneg_right (norm_inv u j) (Nat.cast_nonneg _)
  have mult := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (norm a) (norm b)
  rw [(inverse_exp a).tsum_eq, (inverse_exp b).tsum_eq] at mult
  have row (j) : limitTerm a b j = ∑ k ∈ range (j + 1), (invC a k / k.factorial) * (invC b (j - k) /
      (j - k).factorial) := by
    unfold limitTerm
    rw [color_moment j (fun i k ↦ 1 / (j.factorial : ℝ) * (invC a i * invC b k))]
    apply sum_congr rfl
    intro k hk
    have e := Nat.choose_mul_factorial_mul_factorial (n := j) (k := k)
      (Nat.le_of_lt_succ (mem_range.mp hk))
    have fact : (j.choose k : ℝ) * k.factorial * (j - k).factorial = j.factorial := by
      exact_mod_cast e
    field_simp
    linear_combination invC a k * invC b (j - k) * fact
  have val : (∑' j, limitTerm a b j) = Real.exp (-2) / (a.factorial * b.factorial) := by
    simp_rw [row]
    rw [← mult, div_mul_div_comm, ← Real.exp_add]
    norm_num
  rw [val] at h
  apply h.congr
  intro n
  exact (atom_series n a b).tsum_eq

private def fall (j t : ℕ) : ℝ := j.descFactorial t

private lemma exp_fall (t : ℕ) (x : ℝ) :
    HasSum (fun j ↦ series x j * fall j t) (x ^ t * Real.exp x) := by
  let f (j : ℕ) := series x j * fall j t
  have z : (∑ i ∈ range t, f i) = 0 :=
      sum_eq_zero (fun i hi ↦ by simp [f, fall, Nat.descFactorial_eq_zero_iff_lt.mpr
      (mem_range.mp hi)])
  have h := (has_exp x).mul_left (x ^ t)
  have tail : HasSum (fun j ↦ f (j + t)) (x ^ t * Real.exp x) := by
    apply h.congr_fun
    intro j
    unfold f series fall
    have e := Nat.factorial_mul_descFactorial (n := j + t) (k := t) (by omega)
    rw [Nat.add_sub_cancel_right] at e
    have fact : (j.factorial : ℝ) * (j + t).descFactorial t = (j + t).factorial := by
      exact_mod_cast e
    rw [pow_add]
    field_simp
    linear_combination (x ^ j * x ^ t) * fact
  have v := (hasSum_nat_add_iff t).mp tail
  simpa only [z, add_zero] using v

private lemma first_poly (j : ℕ) : (j : ℝ) * (j + 1) / 2 = (fall j 2 + 2 * fall j 1) / 2 := by
  cases j with
  | zero =>
    norm_num [fall]
  | succ j =>
    simp [fall, Nat.descFactorial_succ]
    ring

private lemma second_poly (j : ℕ) : (j : ℝ) * (j - 1 : ℝ) ^ 2 * (j + 2) / 8 = (fall j 4 + 6 *
    fall j 3 + 4 * fall j 2) / 8 := by
  rcases j with _ | j
  · norm_num [fall]
  · rcases j with _ | j
    · norm_num [fall]
    · rcases j with _ | j
      · norm_num [fall]
      · simp [fall, Nat.descFactorial_succ]
        ring

private lemma first_cancel : HasSum (fun j ↦ series (-2) j * ((j : ℝ) * (j + 1) / 2)) 0 := by
  have h := ((exp_fall 2 (-2)).add ((exp_fall 1 (-2)).mul_left 2)).mul_left (1 / 2)
  convert h using 1
  · funext j
    rw [first_poly]
    ring
  · ring

private lemma second_value : HasSum (fun j ↦ series (-2) j * ((j : ℝ) * (j - 1 : ℝ) ^ 2 * (j + 2) /
    8)) (-2 * Real.exp (-2)) := by
  have h := (((exp_fall 4 (-2)).add ((exp_fall 3 (-2)).mul_left 6)).add ((exp_fall 2
      (-2)).mul_left 4)).mul_left (1 / 8)
  convert h using 1
  · funext j
    rw [second_poly]
    ring
  · ring

private def K (n : ℕ) := mean (fun p : Word n ↦ if (posMarks p true).card = 0 ∧
    (posMarks p false).card = 0 then 1 else 0)

private def corr (n j : ℕ) := (-1 : ℝ) ^ j / j.factorial * ∑ s :
    Fin j → Bool, residual (n + 1) j (parts s)

private lemma signweight {j : ℕ} (s : Fin j → Bool) :
    invC 0 (plus s) * invC 0 (minus s) = (-1 : ℝ) ^ j := by
  simp [invC, ← pow_add, counts_add]

private lemma center_row (n j : ℕ) :
    corr n j = (n + 1 : ℝ) ^ 2 * (atomTerm n 0 0 j - series (-2) j + series (-2) j * ((j : ℝ) * (j +
    1) / 2) / (n + 1)) := by
  have id : (-1 : ℝ) ^ j * 2 ^ j = (-2 : ℝ) ^ j := by
    rw [← mul_pow]
    norm_num
  unfold corr residual atomTerm series
  simp_rw [signweight]
  rw [← sum_mul, ← sum_div, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_div, run_linear,
    sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← id]
  ring

private lemma king_limit : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 * (K n - Real.exp (-2))) atTop
    (𝓝 (-2 * Real.exp (-2))) := by
  have sum (n) : HasSum (corr n) ((n + 1 : ℝ) ^ 2 * (K n - Real.exp (-2))) := by
    have h := (((atom_series n 0 0).sub (has_exp (-2))).add (first_cancel.mul_left (1 / (n +
        1 : ℝ)))).mul_left ((n + 1 : ℝ) ^ 2)
    simp only [mul_zero, add_zero] at h
    apply h.congr_fun
    intro j
    rw [center_row]
    ring
  have point (j : ℕ) : Tendsto (fun n ↦ corr n j) atTop (𝓝 (series (-2) j * ((j : ℝ) *
      (j - 1 : ℝ) ^ 2 * (j + 2) / 8))) := by
    have h := (tendsto_finsetSum (s := univ) (fun s (_ : s ∈ (univ : Finset (Fin j → Bool))) ↦
        residual_lim j (parts s))).const_mul ((-1 : ℝ) ^ j / j.factorial)
    rw [run_quadratic] at h
    have val : series (-2) j * ((j : ℝ) * (j - 1) ^ 2 * (j + 2) / 8) =
        (-1 : ℝ) ^ j / j.factorial * (2 ^ j * ((j : ℝ) * (j - 1) ^ 2 * (j + 2) / 8)) := by
      unfold series
      rw [show (-2 : ℝ) = (-1) * 2 by norm_num, mul_pow]
      ring
    rw [val]
    exact h
  have bd (n j : ℕ) : ‖corr n j‖ ≤ 4 * series 32 j := by
    unfold corr
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have cap (s : Fin j → Bool) : parts s ≤ j + 1 :=
      Nat.add_le_add_right (by simpa using shifts_le none (List.ofFn s)) 1
    have e := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s := univ) (fun s _ ↦
      residual_bd (N := n + 1) (j := j) (r := parts s) (by omega) (cap s)))
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul] at e
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1 / (j.factorial : ℝ))).trans
    have base : ∀ j : ℕ, j + 1 ≤ 2 ^ j := by
      intro t
      induction t with
      | zero =>
        decide
      | succ t ih =>
        rw [pow_succ]
        omega
    have up : (j + 1 : ℝ) ^ 4 ≤ (2 ^ j : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast base j) _
    unfold series
    push_cast
    have eq : (32 : ℝ) ^ j = 2 ^ j * ((2 : ℝ) ^ j) ^ 4 := by
      rw [pow_right_comm, ← mul_pow]
      norm_num
    rw [eq]
    have w := mul_le_mul_of_nonneg_left up (show 0 ≤ (1 / (j.factorial : ℝ)) * (2 : ℝ) ^ j *
        4 by positivity)
    convert w using 1 <;> ring
  have h := tendsto_tsum_of_dominated_convergence ((has_exp 32).summable.mul_left 4) point
      (Eventually.of_forall bd)
  rw [second_value.tsum_eq] at h
  apply h.congr
  intro n
  exact (sum n).tsum_eq

private def mask {n} (w : Marks n) := List.ofFn (fun i ↦ (w i).isSome)

private def runsAux : Bool → List Bool → ℕ
  | _, [] =>
    0
  | p, a :: s =>
    (if a && !p then 1 else 0) + runsAux a s

private def orient (n : ℕ) (p : Option Bool) (s : List Bool) :=
    number (fun w : Marks n ↦ mask w = s ∧ chain p (List.ofFn w))

private lemma mask_cons {n} (a : Option Bool) (w : Marks n) :
    mask (Fin.cons a w) = a.isSome :: mask w := by
  unfold mask
  rw [List.ofFn_succ]
  rfl

private lemma orients {n} (m : Fin n → Bool) (p : Option Bool) :
    orient n p (List.ofFn m) = 2 ^ runsAux p.isSome (List.ofFn m) := by
  classical
  induction n generalizing p with
  | zero =>
    simp [orient, num_filter, mask, chain, List.ofFn_zero, runsAux]
  | succ n ih =>
    let b := m 0
    let t := Fin.tail m
    have lm : List.ofFn m = b :: List.ofFn t := by
      rw [List.ofFn_succ]
      rfl
    rw [lm, orient, num_filter, card_filter, sum_marks, Fintype.sum_option, Fintype.sum_bool]
    simp only [mask_cons, vect, List.cons.injEq, chain, runsAux]
    have norm (a : Option Bool) : (∑ w : Marks n, if mask w = List.ofFn t ∧
        chain a (List.ofFn w) then 1 else 0) = 2 ^ runsAux a.isSome (List.ofFn t) := by
      rw [← ih t a, orient, num_filter, card_filter]
    cases b <;> cases p with
    | none =>
      simp [agrees, norm, pow_add, two_mul]
    | some d =>
      cases d <;> simp [agrees, norm]

private lemma mask_eq {n} (w : Marks n) (S : Finset (Fin n)) :
    mask w = List.ofFn (fun i ↦ decide (i ∈ S)) ↔ marked w = S := by
  rw [mask, List.ofFn_inj]
  constructor
  · intro h
    ext i
    have z := congrFun h i
    simp [marked, z]
  · intro h
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ← h, marked, mem_filter, mem_univ, true_and]

private def hitMask {n} (p : Word n) := posMarks p true ∪ posMarks p false

private lemma fixed_mask {n} (p : Word n) (S : Finset (Fin n)) :
    number (fun w : Marks n ↦ legal w p ∧ marked w = S) = if S ⊆ hitMask p then 1 else 0 := by
  classical
  by_cases h : S ⊆ hitMask p
  · rw [ite_eq_left h, num_filter]
    let A := S ∩ posMarks p true
    let B := S \ A
    let w : Marks n := ofSets A B
    have m : marked w = S := by
      ext i
      simp only [marked, mem_filter, mem_univ, true_and, w, ofSets]
      by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp_all [A, B]
    have law : legal w p := by
      intro i b e
      unfold w ofSets at e
      split_ifs at e with a d
      · obtain rfl := Option.some.inj e
        exact in_pos.mp (mem_inter.mp a).2
      · obtain rfl := Option.some.inj e
        have z := h (mem_sdiff.mp d).1
        exact in_pos.mp ((mem_union.mp z).resolve_left (fun u ↦ (mem_sdiff.mp d).2 (mem_inter.mpr
            ⟨(mem_sdiff.mp d).1, u⟩)))
    have uniq {v : Marks n} (lv : legal v p) (mv : marked v = S) : v = w := by
      funext i
      have zz : (v i).isSome = (w i).isSome := by
        apply Bool.eq_iff_iff.mpr
        simpa only [marked, mem_filter, mem_univ, true_and] using (show i ∈ marked v ↔
            i ∈ marked w by rw [mv, m])
      cases e : v i <;> cases f : w i <;> simp_all only [Option.isSome_none, Option.isSome_some,
          reduceCtorEq]
      rename_i a b
      have hh := lv i _ e
      have gg := law i _ f
      unfold hits link at hh gg
      cases a <;> cases b <;> simp_all <;> omega
    rw [show univ.filter (fun v : Marks n ↦ legal v p ∧ marked v = S) =
      {w} by ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact ⟨fun z ↦
      uniq z.1 z.2, fun eq ↦ eq ▸ ⟨law, m⟩⟩, card_singleton]
  · rw [ite_eq_right h, num_filter]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨law, m⟩ := (mem_filter.mp hw).2
    apply h
    rw [← m]
    intro i hi
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
    cases b with
    | true =>
      exact mem_union_left _ (in_pos.mpr (law _ _ e))
    | false =>
      exact mem_union_right _ (in_pos.mpr (law _ _ e))

private lemma unsigned_count {n} (S : Finset (Fin n)) :
    number (fun p : Word n ↦ S ⊆ hitMask p) = 2 ^ runsAux false (List.ofFn (fun i ↦
    decide (i ∈ S))) * (n + 1 - S.card).factorial := by
  classical
  rw [num_filter, card_filter]
  simp_rw [← fixed_mask _ S, num_filter, card_filter]
  rw [sum_comm]
  have row (w : Marks n) : (∑ p : Word n, if legal w p ∧ marked w = S then 1 else 0) = if mask w =
      List.ofFn (fun i ↦ decide (i ∈ S)) ∧ chain none (List.ofFn w) then (n +
      1 - S.card).factorial else 0 := by
    simp only [mask_eq, chain_good]
    by_cases eq : marked w = S
    · simp only [eq, true_and, and_true, ← card_filter, ← num_filter]
      change cnt w = _
      rw [count, eq]
    · simp [eq]
  simp_rw [row, ← sum_filter, sum_const, nsmul_eq_mul, ← num_filter]
  exact congrArg (·*(n + 1 - S.card).factorial) (orients (fun i ↦ decide (i ∈ S)) none)

/-- **Signed successions in one-line order.** Edge $i$ joins values $i$ and $i+1$.
It is counted when their positions are neighbors, with smaller value first for
`true` and larger value first for `false`. No wraparound is allowed.

Source: defined here for the uniform permutation of [A. Frieze and M. Karoński, *Introduction to
Random Graphs* (§21.1)][frieze2026randomgraphs] (not read; unverified). -/
@[expose] public def bonds {n : ℕ} (π : Perm (Fin (n + 1))) (up : Bool) :=
  univ.filter (fun i : Fin n ↦ if up then (π.symm i.castSucc).val + 1 = (π.symm i.succ).val
    else (π.symm i.succ).val + 1 = (π.symm i.castSucc).val)

private lemma bond_eq {n} (π : Perm (Fin (n + 1))) (b : Bool) : bonds π b = posMarks π.symm b := by
  classical
  ext i
  rw [in_pos]
  cases b <;> simp [bonds, hits, link]

open scoped BigOperators in
/-- **Uniform permutation average.** The sample space consists of all $(n+1)!$ orders
of the labels $0,\ldots,n$, and the average is Mathlib's `𝔼` over them.

Source: [A. Frieze and M. Karoński, *Introduction to Random Graphs*
(§21.1)][frieze2026randomgraphs] (not read; unverified). -/
public def average (n : ℕ) (F : Perm (Fin (n + 1)) → ℝ) : ℝ := 𝔼 π, F π

/-- **The uniform average as a normalized sum.** `average n F` is the sum of `F` over all
permutations divided by $(n+1)!$.

Source: derived here from the definition of `𝔼`. -/
public theorem average_eq_sum_div (n : ℕ) (F : Perm (Fin (n + 1)) → ℝ) :
    average n F = (∑ π, F π) / (n + 1).factorial := by
  rw [average, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

private lemma inverse_avg {n} (F : Word n → ℝ) : average n (fun π ↦ F π.symm) = mean F := by
  rw [average_eq_sum_div]; unfold mean denom
  rw [show (∑ π : Word n, F π.symm) = _ from Equiv.sum_comp (show Word n ≃ Word n from ⟨fun p ↦
    p.symm, fun p ↦ p.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩) F]

/-- **Compatibility of signed marks.** Adjacent selected value edges must point in
the same direction; an absent edge imposes no constraint on its neighbors.

Source: the block-contraction condition, derived here. The uniform model is [A. Frieze and M.
Karoński, *Introduction to Random Graphs* (§21.1)][frieze2026randomgraphs] (not read; unverified).
-/
@[expose] public def consistent {n : ℕ} (w : Fin n → Option Bool) :=
  ∀ i j : Fin n, i.val + 1 = j.val → ∀ a b, w i = some a → w j = some b → a = b

open scoped Classical in
/-- **Number of orders containing prescribed signed successions.** A consistent
pattern with $j$ marked value edges has $(n+1-j)!$ completions: the orientations inside
the blocks are fixed, but the blocks may appear in any order. An inconsistent pattern
has zero completions. Unmarked edges may also be successions.

Source: derived here for the model in [A. Frieze and M. Karoński, *Introduction to Random Graphs*
(§21.1)][frieze2026randomgraphs] (not read; unverified). -/
public theorem signed_completions {n : ℕ} (w : Fin n → Option Bool) :
    Nat.card {π : Perm (Fin (n + 1)) // ∀ i b, w i = some b → i ∈ bonds π b} =
      if consistent w then (n + 1 - (univ.filter (fun i ↦ (w i).isSome)).card).factorial
      else 0 := by
  classical
  have eq : Nat.card {π : Perm (Fin (n + 1)) // ∀ i b, w i = some b → i ∈ bonds π b} = cnt w := by
    apply Nat.card_congr
    exact ⟨fun p ↦ ⟨p.val.symm, fun i b e ↦ in_pos.mp ((bond_eq p.val b) ▸ p.2 i b e)⟩,
      fun p ↦ ⟨p.val.symm, fun i b e ↦ by rw [bond_eq]; exact in_pos.mpr (p.2 i b e)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [eq, count]
  rfl

private lemma count_runs (last : Bool) (xs : List Bool) :
    runsAux last xs = ((xs.zip (last :: xs)).countP (fun (cur, prev) ↦ cur && !prev)) := by
  induction xs generalizing last with
  | nil => rfl
  | cons x xs ih =>
    simp only [runsAux, List.zip_cons_cons, List.countP_cons]
    rw [ih, Nat.add_comm]

/-- **Number of runs of selected value edges.** A run begins when a selected edge
follows an unselected edge, with the first edge preceded by an unselected sentinel.

Source: block decomposition used here. The uniform model is [A. Frieze and M. Karoński,
*Introduction to Random Graphs* (§21.1)][frieze2026randomgraphs] (not read; unverified). -/
@[expose] public def runs {n : ℕ} (S : Finset (Fin n)) :=
  let xs := List.ofFn (fun i ↦ decide (i ∈ S))
  (xs.zip (false :: xs)).countP (fun (cur, prev) ↦ cur && !prev)

/-- **Number of orders containing prescribed unsigned successions.** Each whole run,
not each individual bond, may be reversed. For $N=n+1$ labels and $j$ marked value
edges in $r$ nonempty runs, exactly $2^r(N-j)!$ orders contain all the marked bonds.
Unmarked bonds are allowed; the empty prescription gives all $N!$ orders.

Source: derived here by summing the signed completion formula. The uniform model is [A. Frieze and
M. Karoński, *Introduction to Random Graphs* (§21.1)][frieze2026randomgraphs] (not read;
unverified). -/
public theorem unsigned_completions {n : ℕ} (S : Finset (Fin n)) :
    Nat.card {π : Perm (Fin (n + 1)) // S ⊆ bonds π true ∪ bonds π false} =
      2 ^ runs S * (n + 1 - S.card).factorial := by
  unfold runs
  rw [← count_runs, ← unsigned_count S]
  apply Nat.card_congr
  exact ⟨fun p ↦ ⟨p.val.symm, by
    have h := p.2
    simpa only [bond_eq, hitMask] using h⟩, fun p ↦ ⟨p.val.symm, by
    simpa only [bond_eq, Equiv.symm_symm, hitMask] using p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma count_changes (p : Bool) (xs : List Bool) : shifts (some p) xs =
    (xs.zip (p :: xs)).countP (fun (cur, prev) ↦ cur != prev) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [shifts, List.zip_cons_cons, List.countP_cons, ih]
    cases x <;> cases p <;> simp [Nat.add_comm]

/-- **Sign changes in a selected-edge word.** Each change requires a vacant value edge
between the two prescribed bonds; signs on singleton selections require no gap.

Source: defined here for the uniform model of [A. Frieze and M. Karoński, *Introduction to Random
Graphs* (§21.1)][frieze2026randomgraphs] (not read; unverified). -/
@[expose] public def changes (s : List Bool) :=
  (s.tail.zip s).countP (fun (cur, prev) ↦ cur != prev)

private lemma changes_eq (s : List Bool) : changes s = shifts none s := by
  cases s with
  | nil => rfl
  | cons b xs => simp [changes, shifts, count_changes]

/-- **Bivariate probability generating function.** Let $A,B$ be the increasing and decreasing
succession counts for a uniform word on $N=n+1$ labels. Then $\mathbb E[x^A y^B]$ is
the sum over $0 \le j \le n$ and all length-$j$ sign words of
$\binom{n-d}{j}(N-j)! (x-1)^u(y-1)^v/N!$,
where $d$ counts sign changes and $u,v$ count plus and minus signs in the sign word.

Source: derived here for the model in [A. Frieze and M. Karoński, *Introduction to Random Graphs*
(§21.1)][frieze2026randomgraphs] (not read; unverified). -/
public theorem joint_pgf (n : ℕ) (x y : ℝ) :
    average n (fun π ↦ x ^ (bonds π true).card * y ^ (bonds π false).card) =
      ∑ j ∈ range (n + 1), ∑ s : Fin j → Bool, (((n - changes (List.ofFn s)).choose j : ℝ) *
        (n + 1 - j).factorial / (n + 1).factorial) *
        ((x - 1) ^ (List.ofFn s).count true * (y - 1) ^ (List.ofFn s).count false) := by
  simp_rw [bond_eq]
  rw [inverse_avg (fun p : Word n ↦ x ^ (posMarks p true).card * y ^ (posMarks p false).card)]
  have bin (a : ℝ) (t : ℕ) : (∑ i ∈ range (t + 1), (t.choose i : ℝ) * (a - 1) ^ i) = a ^ t := by
    have h := add_pow (a - 1) 1 t
    simp only [sub_add_cancel, one_pow, mul_one] at h
    rw [h]
    apply sum_congr rfl
    intro i _
    ring
  have h := weighted (n := n) (fun i j ↦ (x - 1) ^ i * (y - 1) ^ j)
  have row (p : Word n) : (∑ i ∈ range ((posMarks p true).card + 1),
      ∑ j ∈ range ((posMarks p false).card + 1), (((posMarks p true).card.choose i : ℝ) *
      ((posMarks p false).card.choose j : ℝ)) * ((x - 1) ^ i * (y - 1) ^ j)) =
      x ^ (posMarks p true).card * y ^ (posMarks p false).card := by
    rw [← bin x, ← bin y, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [row] at h
  apply h.trans
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro s _
  rw [← factorial_ratio (Nat.le_of_lt (mem_range.mp hj)), changes_eq]
  rfl

/-- **Independent Poisson limits for the two directions.** For fixed counts the joint
atom converges to $e^{-2}/(a!b!)$. This is asymptotic independence, not independence
of ascent and descent bonds in a finite permutation.

Source: derived here for the uniform model in
[A. Frieze and M. Karoński, *Introduction to Random Graphs*
(§21.1)][frieze2026randomgraphs] (not read; unverified). -/
public theorem joint_atom_limit (a b : ℕ) : Tendsto (fun n ↦ average n (fun π ↦
    if (bonds π true).card = a ∧ (bonds π false).card = b then 1 else 0)) atTop
    (𝓝 (Real.exp (-2) / (a.factorial * b.factorial))) := by
  apply (joint_lim a b).congr
  intro n
  simp only [bond_eq]
  symm
  exact inverse_avg (fun p : Word n ↦ if (posMarks p true).card = a ∧ (posMarks p false).card =
      b then 1 else 0)

/-- **King permutations have no successions of either sign.** This is the existing
one-line king predicate, not a condition on consecutive labels in permutation cycles.

Source: the definition in `MetaMathlibExt.IsKingPerm`; the equivalence follows here. -/
public theorem king_iff {n} (π : Perm (Fin (n + 1))) : MetaMathlibExt.IsKingPerm π ↔
    (bonds π true).card = 0 ∧ (bonds π false).card = 0 := by
  classical
  have step (b : Bool) (k : Fin n) : k ∈ bonds π b ↔
      link b (π.symm k.castSucc) (π.symm k.succ) := by
    rw [bond_eq, in_pos]
    rfl
  simp only [Finset.card_eq_zero, eq_empty_iff_forall_notMem]
  constructor
  · intro h
    constructor
    · intro k hk
      have l := (step true k).mp hk
      have e := h _ _ (show (π.symm k.succ).val = (π.symm k.castSucc).val + 1 from l.symm)
      simpa using e.1
    · intro k hk
      have l := (step false k).mp hk
      have e := h _ _ (show (π.symm k.castSucc).val = (π.symm k.succ).val + 1 from l.symm)
      simpa using e.2
  · rintro ⟨a, b⟩ i j pos
    constructor
    · intro e
      let k : Fin n := ⟨(π i).val, by have l := (π j).isLt; omega⟩
      have lo : k.castSucc = π i := Fin.ext rfl
      have hi : k.succ = π j := Fin.ext e
      apply a k
      apply (step true k).mpr
      simp [lo, hi, link, pos]
    · intro e
      let k : Fin n := ⟨(π j).val, by have l := (π i).isLt; omega⟩
      have lo : k.castSucc = π j := Fin.ext rfl
      have hi : k.succ = π i := Fin.ext e
      apply b k
      apply (step false k).mpr
      simp [lo, hi, link, pos]

open scoped Classical in
/-- **King probability among all orders of $n+1$ labels.** The exclusion concerns
adjacent positions in the word; there is no last-to-first adjacency.

Source: a uniform average of `MetaMathlibExt.IsKingPerm`. -/
public def kingProbability (n : ℕ) :=
    average n (fun π ↦ if MetaMathlibExt.IsKingPerm π then 1 else 0)

private lemma king_eq (n : ℕ) : kingProbability n = K n := by
  classical
  unfold kingProbability K
  simp only [king_iff, bond_eq]
  exact inverse_avg (fun p : Word n ↦ if (posMarks p true).card = 0 ∧ (posMarks p false).card =
      0 then 1 else 0)

/-- **Second-order king-permutation asymptotic.** For $N=n+1$ labels the leading
probability is $e^{-2}$. Its $1/N$ correction vanishes, and the $1/N^2$ coefficient
is $-2e^{-2}$.

Source: derived here from the signed completion law; [A. Frieze and M. Karoński, *Introduction to
Random Graphs* (§21.1)][frieze2026randomgraphs] (not read; unverified) supplies the model only. -/
public theorem king_second_order : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 *
    (kingProbability n - Real.exp (-2)))
    atTop (𝓝 (-2 * Real.exp (-2))) := by
  simpa only [king_eq] using king_limit

end MathlibExt.Probability.RandomPermutationSignedSuccessions
