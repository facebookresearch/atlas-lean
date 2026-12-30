/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Bound
public import Mathlib.Order.Lattice.Nat

/-!
# Searching for a solution with distinct binary columns

For each positive rank up to the input length, enumerate bounded tuples, test the
substituted equation by reduction, and compare the parities on all occurring variables.
Only lists, pairs, natural numbers and Booleans occur in the search.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {A : Type}

/-- Enumerate lists over `l` of length exactly `n` if `strict` is true, or at most `n`
otherwise. Duplicates are allowed. -/
def lists (strict : Bool) (l : List A) (n : ℕ) : List (List A) :=
  (fun t => (if strict then [] else [[]]) ++
    l.flatMap fun a => t.map (List.cons a))^[n] [[]]

/-- Membership in the list enumeration is exactly the length and alphabet test. -/
theorem mem_lists (strict : Bool) (l : List A) (n : ℕ) (w : List A) :
    w ∈ lists strict l n ↔ (if strict then w.length = n else w.length ≤ n) ∧
      ∀ a ∈ w, a ∈ l := by
  induction n generalizing w with
  | zero => cases strict <;> cases w <;> simp [lists]
  | succ n ih =>
    rw [lists, Function.iterate_succ_apply']
    change w ∈ (if strict then [] else [[]]) ++
      l.flatMap (fun a => (lists strict l n).map (List.cons a)) ↔ _
    cases strict <;> cases w <;>
      simp [List.mem_flatMap, ih, and_left_comm, and_assoc, and_comm]

/-- All signed bit vectors of the indicated width. -/
def alphabet (width : ℕ) : Word (List Bool) :=
  (lists true [false, true] width).flatMap fun a => [(a, false), (a, true)]

private lemma mem_alphabet (width : ℕ) (a : List Bool × Bool) :
    a ∈ alphabet width ↔ a.1.length = width := by
  obtain ⟨u, b⟩ := a
  have ht : ∀ a : Bool, a = false ∨ a = true := by decide
  cases b <;> simp [alphabet, List.mem_flatMap, mem_lists, ht]

/-- A tuple length large enough for lookup by every index occurring in `w`. -/
def arity (w : Word ℕ) := (w.map Prod.fst).sum + 1

private lemma in_arity (w : Word ℕ) {i d} (hi : (i, d) ∈ w) : i < arity w := by
  unfold arity
  exact Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) i
    (List.mem_map_of_mem (f := Prod.fst) hi))

/-- Lookup in a list of images, defaulting to the empty word. -/
def lookup (t : List (Word (List Bool))) (i : ℕ) := t.getD i []

/-- Substitute the tuple into the input list, taking inverse reversals for negative signs. -/
def substitute (w : Word ℕ) (t : List (Word (List Bool))) :=
  w.flatMap fun a =>
    bif a.2 then lookup t a.1 else FreeGroup.invRev (lookup t a.1)

private lemma substitute_eq (w : Word ℕ) (t : List (Word (List Bool))) :
    FreeGroup.mk (substitute w t) =
      FreeGroup.lift (fun i => FreeGroup.mk (lookup t i)) (FreeGroup.mk w) := by
  rw [FreeGroup.lift_mk]
  unfold substitute
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, List.map_cons, List.prod_cons]
    cases a.2 <;> rfl

/-- Test all ordered pairs of columns below `2 ^ r` for equal indices or a distinguishing
occurrence. -/
def checkColumns (w : Word ℕ) (t : List (Word (List Bool))) (r : ℕ) :=
  (List.range (2 ^ r)).all fun a => (List.range (2 ^ r)).all fun b =>
    decide (a = b) || w.any fun i => !(decide (parity a (lookup t i.1) = parity b (lookup t i.1)))

private lemma checkColumns_iff (w : Word ℕ) (t : List (Word (List Bool))) (r : ℕ) :
    checkColumns w t r = true ↔ DistinctColumns w (lookup t) r := by
  simp only [checkColumns, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h a b he
    rcases h _ a.isLt _ b.isLt with eq | ⟨⟨i, d⟩, hm, hn⟩
    · exact Fin.ext eq
    · exact (hn (he i d hm)).elim
  · intro h a ha b hb
    by_cases e : a = b
    · exact Or.inl e
    right
    by_contra! hn
    exact e (congrArg Fin.val (h ⟨a, ha⟩ ⟨b, hb⟩ (fun i d hm => hn (i, d) hm)))

/-- A candidate passes if substitution reduces to the empty word and the columns are
distinguished. No length bound is checked here. -/
def accepts (w : Word ℕ) (r : ℕ) (t : List (Word (List Bool))) :=
  decide (FreeGroup.reduce (substitute w t) = []) && checkColumns w t r

private lemma accepts_iff (w : Word ℕ) (r : ℕ) (t : List (Word (List Bool))) :
    accepts w r t = true ↔
      FreeGroup.lift (fun i => FreeGroup.mk (lookup t i)) (FreeGroup.mk w) = 1 ∧
        DistinctColumns w (lookup t) r := by
  rw [accepts, Bool.and_eq_true, decide_eq_true_eq, checkColumns_iff,
    ← FreeGroup.toWord_mk, FreeGroup.toWord_eq_nil_iff, substitute_eq]

/-- Enumerate the bounded tuples at rank `r` and test for a passing one. -/
def passes (w : Word ℕ) (r : ℕ) :=
  (lists true (lists false (alphabet (2 ^ r)) (cutoff w.length r)) (arity w)).any (accepts w r)

private lemma pass_sound {w : Word ℕ} {r : ℕ} (h : passes w r = true) :
    ∃ s ∈ ranks w, r ≤ s := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  exact columns_sound ((accepts_iff _ _ _).mp ht).1 ((accepts_iff _ _ _).mp ht).2

private lemma pass_complete {w : Word ℕ} {r : ℕ} (hr : r ∈ ranks w) : passes w r = true := by
  obtain ⟨y, hy, hd, hl, hw⟩ := columns_complete hr
  let t := List.ofFn (fun i : Fin (arity w) => y i.val)
  have hlookup (i d) (hi : (i, d) ∈ w) : lookup t i = y i := by
    simp [lookup, t, List.getD_eq_getElem?_getD, in_arity w hi]
  refine List.any_eq_true.mpr ⟨t, ?_, (accepts_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  · rw [mem_lists]
    refine ⟨List.length_ofFn, ?_⟩
    intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    rw [mem_lists]
    exact ⟨hl _, fun a ha => (mem_alphabet _ _).mpr (hw _ a ha)⟩
  · exact (value_congr w (fun i d hm => congrArg FreeGroup.mk (hlookup i d hm))).trans hy
  · intro a b h
    apply hd
    intro i d hm
    rw [← hlookup i d hm]
    exact h i d hm

/-- Largest positive rank at most `n` whose bounded test passes, or zero if there is none. -/
def highest (w : Word ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i prev => bif passes w (i + 1) then i + 1 else prev) n

/-- The search up to the input length computes the supremum over the ranks attained on
the indices of this list. -/
theorem highest_eq (w : Word ℕ) : highest w w.length = sSup (ranks w) := by
  have cap : BddAbove (ranks w) := ⟨w.length, fun _ h => (rank_separates h).1⟩
  have step (n) : highest w n ≤ sSup (ranks w) ∧
      ∀ r ∈ ranks w, r ≤ n → r ≤ highest w n := by
    induction n with
    | zero => exact ⟨Nat.zero_le _, fun _ _ h => h⟩
    | succ n ih =>
      change (bif passes w (n + 1) then n + 1 else highest w n) ≤ _ ∧
        ∀ r ∈ ranks w, r ≤ n + 1 → r ≤ (bif passes w (n + 1) then n + 1 else highest w n)
      cases hp : passes w (n + 1) with
      | true =>
        obtain ⟨s, hs, he⟩ := pass_sound hp
        exact ⟨he.trans (le_csSup cap hs), fun _ _ h => h⟩
      | false =>
        refine ⟨ih.1, fun r hr h => ih.2 r hr ?_⟩
        have hne : r ≠ n + 1 := by
          rintro rfl
          exact Bool.false_ne_true (hp.symm.trans (pass_complete hr))
        omega
  exact le_antisymm (step _).1 (csSup_le' fun r hr => (step _).2 r hr (rank_separates hr).1)

section Recursion

private lemma prim_runBound : Primrec runBound := by
  have hp := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.comp (Primrec.const 2) (Primrec.nat_add.comp
    (hp.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) Primrec.id)
    (Primrec.const 1))

private lemma prim_factor : Primrec State.factor := by
  have h := Primrec.nat_mul.comp (Primrec.const 40) Primrec.id
  have b := prim_runBound.comp h
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp h b) (Primrec.const 1))
      (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) b) (Primrec.const 1))

private lemma prim_count {X : Type} [Primcodable X] {n v w : X → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hw : Primrec w) :
    Primrec fun x => State.count (n x) (v x) (w x) := by
  have c := Primrec.nat_mul.comp (Primrec.const 32) hn
  have letters := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp c (Primrec.const 1)) hw) (Primrec.const 2)
  have hp := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have words := hp.comp (Primrec.nat_add.comp letters (Primrec.const 1)) c
  have rows := hp.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp words (Primrec.nat_mul.comp hv (Primrec.const 2)))
      (Primrec.const 1)) (Primrec.nat_mul.comp (Primrec.const 3) hn)
  exact Primrec.nat_mul.comp (hp.comp hw hv)
    (hp.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp rows rows) (Primrec.const 1)) hn)

private lemma prim_cutoff : Primrec₂ cutoff := by
  have f : Primrec (Prod.fst : ℕ × ℕ → ℕ) := Primrec.fst
  have g : Primrec (Prod.snd : ℕ × ℕ → ℕ) := Primrec.snd
  have n := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 9) f) (Primrec.const 2)
  have v := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) f) (Primrec.const 2)
  have hp := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have w := hp.comp (Primrec.const 2) (hp.comp (Primrec.const 2) g)
  exact (hp.comp (Primrec.nat_add.comp (prim_factor.comp n) (Primrec.const 1))
    (prim_count n v w)).to₂

private lemma prim_parity : Primrec₂ parity := by
  have hx : Primrec₂ Bool.xor := (Primrec.dom_finite (Function.uncurry Bool.xor)).to₂
  unfold parity
  exact (Primrec.list_foldr (h := fun (a : ℕ × Word (List Bool)) (p : (List Bool × Bool) × Bool) =>
      p.1.1.getD a.1 false ^^ p.2)
    Primrec.snd (Primrec.const false)
    (hx.comp ((Primrec.list_getD false).comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

variable [Primcodable A]

private lemma prim_lists (strict : Bool) : Primrec₂ (lists (A := A) strict) := by
  let step (a : List A × ℕ) (t : List (List A)) :=
    (if strict then [] else [[]]) ++ a.1.flatMap fun x => t.map (List.cons x)
  have hs : Primrec₂ step := by
    unfold step
    refine (Primrec.list_append.comp (Primrec.const _) (Primrec.list_flatMap
      (g := fun (p : (List A × ℕ) × List (List A)) x => p.2.map (List.cons x))
      (Primrec.fst.comp Primrec.fst) ?_)).to₂
    exact (Primrec.list_map (g := fun (p : ((List A × ℕ) × List (List A)) × A) y => p.2 :: y)
      (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact (Primrec.nat_iterate Primrec.snd (Primrec.const [[]]) hs).to₂

private lemma prim_alphabet : Primrec alphabet := by
  unfold alphabet
  refine Primrec.list_flatMap ((prim_lists true).comp (Primrec.const _) Primrec.id) ?_
  exact (Primrec.list_cons.comp (Primrec.snd.pair (Primrec.const false))
    (Primrec.list_cons.comp (Primrec.snd.pair (Primrec.const true)) (Primrec.const []))).to₂

private def pushLetter [DecidableEq A] (x : A × Bool) (w : Word A) : Word A :=
  List.casesOn w [x] fun a t => if x.1 = a.1 ∧ x.2 = !a.2 then t else x :: a :: t

private lemma prim_push [DecidableEq A] : Primrec₂ (pushLetter (A := A)) := by
  let X := (A × Bool) × Word A
  let h (p : X) (q : X) :=
    if p.1.1 = q.1.1 ∧ p.1.2 = !q.1.2 then q.2 else p.1 :: q.1 :: q.2
  have hh : Primrec₂ h := by
    have x : Primrec (fun a : X × X => a.1.1) := Primrec.fst.comp Primrec.fst
    have y : Primrec (fun a : X × X => a.2.1) := Primrec.fst.comp Primrec.snd
    have t : Primrec (fun a : X × X => a.2.2) := Primrec.snd.comp Primrec.snd
    exact (Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp x) (Primrec.fst.comp y)).and
      (Primrec.eq.comp (Primrec.snd.comp x) (Primrec.not.comp (Primrec.snd.comp y))))
      t (Primrec.list_cons.comp x (Primrec.list_cons.comp y t))).to₂
  exact (Primrec.list_casesOn Primrec.snd
    (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) hh).to₂

/-- Free reduction on a primitive codable alphabet with decidable equality is primitive
recursive, by a right fold with the current reduced suffix as stack. -/
theorem prim_reduce [DecidableEq A] : Primrec (FreeGroup.reduce (α := A)) := by
  have h : Primrec (fun w : Word A => w.foldr pushLetter []) :=
    Primrec.list_foldr (h := fun (_ : Word A) (p : (A × Bool) × Word A) => pushLetter p.1 p.2)
      Primrec.id (Primrec.const []) (prim_push.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  apply h.of_eq
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldr_cons, ih]
    rfl

end Recursion

private lemma prim_subst : Primrec₂ substitute := by
  have hinv : Primrec (FreeGroup.invRev (α := List Bool)) := by
    unfold FreeGroup.invRev
    exact Primrec.list_reverse.comp (Primrec.list_map Primrec.id
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)
  have h : Primrec (fun p : (Word ℕ × List (Word (List Bool))) × (ℕ × Bool) =>
      lookup p.1.2 p.2.1) :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_flatMap Primrec.fst
    (Primrec.cond (Primrec.snd.comp Primrec.snd) h (hinv.comp h)).to₂).to₂

private lemma prim_distinguish {X : Type} [Primcodable X] {w : X → Word ℕ}
    {t : X → List (Word (List Bool))} {a b : X → ℕ} (hw : Primrec w) (ht : Primrec t)
    (ha : Primrec a) (hb : Primrec b) : Primrec fun x =>
      decide (a x = b x) || (w x).any fun i =>
        !(decide (parity (a x) (lookup (t x) i.1) = parity (b x) (lookup (t x) i.1))) := by
  have hv : Primrec fun p : X × (ℕ × Bool) => lookup (t p.1) p.2.1 :=
    (Primrec.list_getD []).comp (ht.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  exact Primrec.or.comp (Primrec.eq.comp ha hb).decide (Primrec.list_any hw
    (Primrec.not.comp (Primrec.eq.comp (prim_parity.comp (ha.comp Primrec.fst) hv)
      (prim_parity.comp (hb.comp Primrec.fst) hv)).decide).to₂)

private lemma prim_columns {X : Type} [Primcodable X] {w : X → Word ℕ}
    {t : X → List (Word (List Bool))} {r : X → ℕ} (hw : Primrec w) (ht : Primrec t)
    (hr : Primrec r) : Primrec fun x => checkColumns (w x) (t x) (r x) := by
  have hp := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have l := Primrec.list_range.comp (hp.comp (Primrec.const 2) hr)
  exact Primrec.list_all l (Primrec.list_all (l.comp Primrec.fst)
    (prim_distinguish (hw.comp (Primrec.fst.comp Primrec.fst))
      (ht.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

private lemma prim_accepts :
    Primrec₂ fun p : Word ℕ × ℕ => accepts p.1 p.2 :=
  (Primrec.and.comp (Primrec.eq.comp
    (prim_reduce.comp (prim_subst.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (Primrec.const [])).decide
    (prim_columns (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂

private lemma prim_passes : Primrec₂ passes := by
  have hw : Primrec (Prod.fst : Word ℕ × ℕ → Word ℕ) := Primrec.fst
  have hr : Primrec (Prod.snd : Word ℕ × ℕ → ℕ) := Primrec.snd
  have hp := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have ht := prim_alphabet.comp (hp.comp (Primrec.const 2) hr)
  have he := (prim_lists false).comp ht (prim_cutoff.comp (Primrec.list_length.comp hw) hr)
  have ha : Primrec fun p : Word ℕ × ℕ => arity p.1 :=
    Primrec.nat_add.comp (Primrec.list_sum
      (Primrec.list_map hw (Primrec.fst.comp Primrec.snd).to₂)) (Primrec.const 1)
  exact (Primrec.list_any ((prim_lists true).comp he ha) prim_accepts).to₂

/-- The maximum of the bounded tests through a supplied rank limit is primitive recursive
in both the input word and that limit. -/
theorem prim_highest : Primrec₂ highest := by
  have h : Primrec (fun p : Word ℕ × ℕ × ℕ => p.2.1 + 1) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
  exact Primrec.nat_rec (Primrec.const 0) (Primrec.cond (prim_passes.comp Primrec.fst h)
    h (Primrec.snd.comp Primrec.snd)).to₂

end MathlibExt.GroupTheory.WordCompression
