/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.States

/-!
# Literal systems for a solved free-group equation

At each multiplication, split off the canceled suffix and prefix. Three literal
equalities then suffice to recover the multiplication even for unreduced replacement
words. We may give equal group elements the same variable, including the identity at
the two ends of a solved equation.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {A V : Type}

/-- Two reduced words split into three factors at the cancellation in their product.
The surviving prefix and suffix concatenate to a reduced word. -/
theorem split_product {u v : Word A} (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    ∃ a b c : Word A, u = a ++ b ∧ v = FreeGroup.invRev b ++ c ∧ FreeGroup.IsReduced (a ++ c) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact ⟨[], [], v, rfl, rfl, hv⟩
  | append_singleton u x ih =>
    cases v with
    | nil => exact ⟨_, [], [], List.append_nil _ |>.symm, rfl, by simpa using hu⟩
    | cons y v =>
      by_cases h : x.1 = y.1 → x.2 = y.2
      · refine ⟨u ++ [x], [], y :: v, (List.append_nil _).symm, rfl,
          List.isChain_append.mpr ⟨hu, hv, ?_⟩⟩
        simpa using h
      · push Not at h
        have hy : y = (x.1, !x.2) := by
          refine Prod.ext h.1.symm ?_
          change y.2 = !x.2
          have hn := h.2
          cases hx : x.2 <;> cases he : y.2 <;> simp [hx, he] at hn ⊢
        obtain ⟨a, b, c, he, hf, hr⟩ :=
          ih (hu.infix List.infix_append_left) (List.IsChain.tail hv)
        refine ⟨a, b ++ [x], c, by rw [he, List.append_assoc], ?_, hr⟩
        rw [FreeGroup.invRev_append, List.append_assoc, ← hf, hy]
        rfl

section

variable [DecidableEq A]

private lemma triangle (x y : FreeGroup A) :
    ∃ a b c : FreeGroup A, x.toWord = a.toWord ++ b.toWord ∧
      y.toWord = FreeGroup.invRev b.toWord ++ c.toWord ∧
      (x * y).toWord = a.toWord ++ c.toWord := by
  obtain ⟨a, b, c, h₁, h₂, hr⟩ := split_product (FreeGroup.isReduced_toWord (x := x))
    (FreeGroup.isReduced_toWord (x := y))
  have ha := hr.infix List.infix_append_left
  have hc := hr.infix List.infix_append_right
  have hb : FreeGroup.IsReduced b := by
    have hu := FreeGroup.isReduced_toWord (x := x)
    rw [h₁] at hu
    exact hu.infix List.infix_append_right
  have h : x * y = FreeGroup.mk (a ++ c) := by
    rw [← FreeGroup.mk_toWord (x := x), ← FreeGroup.mk_toWord (x := y), h₁, h₂,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, ← FreeGroup.mul_mk,
      mul_assoc, mul_inv_cancel_left]
  refine ⟨FreeGroup.mk a, FreeGroup.mk b, FreeGroup.mk c, ?_⟩
  rw [h, FreeGroup.toWord_mk, FreeGroup.toWord_mk, FreeGroup.toWord_mk, FreeGroup.toWord_mk,
    ha.reduce_eq, hb.reduce_eq, hc.reduce_eq, hr.reduce_eq]
  exact ⟨h₁, h₂, rfl⟩

end

private def side (a : V) (b : Bool) : Side (A × Bool) V := [.inr (a, b)]

private def double (a : V) (b : Bool) (c : V) : Side (A × Bool) V :=
  [.inr (a, b), .inr (c, true)]

private def prepend (q : Equations A V) (x y z a b c : V) (d : Bool) : Equations A V :=
  (side x d, double a true b) :: (side y true, double b false c) ::
    (side z true, double a true c) :: q

private lemma prepend_solves {q : Equations A V} {x y z a b c : V} {d : Bool} {u : V → Word A} :
    (prepend q x y z a b c d).Solves u ↔
      (if d then u x else FreeGroup.invRev (u x)) = u a ++ u b ∧
        u y = FreeGroup.invRev (u b) ++ u c ∧ u z = u a ++ u c ∧ q.Solves u := by
  simp [prepend, Equations.Solves, side, double, interpret]

private lemma prepend_strict {q : Equations A V} {x y z a b c : V} {d : Bool} {u : V → Word A}
    {k : ℕ} (h : q.Strict u k) (hs : (prepend q x y z a b c d).Solves u) :
    (prepend q x y z a b c d).Strict u k := by
  classical
  obtain ⟨h₁, h₂, h₃, _⟩ := prepend_solves.mp hs
  have hr : FreeGroup.IsReduced (if d then u x else FreeGroup.invRev (u x)) := by
    split
    · exact h.reduced _
    · rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev, (h.reduced _).reduce_eq]
  refine ⟨hs, h.size, h.reduced, ?_⟩
  intro s hm
  simp only [prepend, Equations.sides, List.flatMap_cons, List.cons_append, List.nil_append,
    List.mem_cons] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | hm
  all_goals first | exact h.sides_red _ hm |
    simp [side, double, interpret, ← h₁, ← h₂, ← h₃, hr, h.reduced]

private lemma prepend_fits {q : Equations A V} {n : ℕ} (h : q.Fits n) (x y z a b c : V)
    (d : Bool) : (prepend q x y z a b c d).Fits (n + 9) := by
  obtain ⟨hs, hv, ht, hl⟩ := h
  constructor <;>
    simp [prepend, Equations.sides, Equations.occurrences, Equations.explicit, side, double,
      slots, stretches, List.filterMap_cons, Sum.getLeft?, Sum.getRight?] at * <;> omega

/-- The first factor in `FreeGroup.lift_mk` is the signed image of the first letter. -/
private lemma lift_cons {G : Type} [Group G] (x : ℕ → G) (i : ℕ) (d : Bool) (u : Word ℕ) :
    FreeGroup.lift x (FreeGroup.mk ((i, d) :: u)) =
      (if d then x i else (x i)⁻¹) * FreeGroup.lift x (FreeGroup.mk u) := by
  cases d <;> simp [FreeGroup.lift_mk]

private lemma prepend_mul {q : Equations A V} {x y z a b c : V} {d : Bool} {u : V → Word A}
    (h : (prepend q x y z a b c d).Solves u) :
    (if d then FreeGroup.mk (u x) else (FreeGroup.mk (u x))⁻¹) * FreeGroup.mk (u y) =
      FreeGroup.mk (u z) := by
  obtain ⟨hx, hy, hz, _⟩ := prepend_solves.mp h
  have he : (if d then FreeGroup.mk (u x) else (FreeGroup.mk (u x))⁻¹) =
      FreeGroup.mk (u a) * FreeGroup.mk (u b) := by
    rw [FreeGroup.mul_mk, ← hx]
    split <;> rfl
  rw [he, hy, hz, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, ← FreeGroup.mul_mk,
    mul_assoc, mul_inv_cancel_left]

private lemma system_of_word [DecidableEq A] (x : ℕ → FreeGroup A) (w : Word ℕ) :
    ∃ l : List (FreeGroup A), l.length = 6 * w.length + 1 ∧
      (∀ i b, (i, b) ∈ w → x i ∈ l) ∧
      ∀ {U : Type} (tag : FreeGroup A → U) (z : U → Word A) (k : ℕ),
        (∀ a ∈ l, z (tag a) = a.toWord) → (∀ i, (z i).length ≤ k) →
        (∀ i, FreeGroup.IsReduced (z i)) →
        ∃ q : Equations A U, q.Fits (9 * w.length + 2) ∧ q.Strict z k ∧
          ∀ y, q.Solves y → y (tag 1) = [] ∧
            FreeGroup.lift (fun i => FreeGroup.mk (y (tag (x i)))) (FreeGroup.mk w) =
              FreeGroup.mk (y (tag (FreeGroup.lift x (FreeGroup.mk w)))) := by
  induction w with
  | nil =>
    refine ⟨[1], rfl, by simp, ?_⟩
    intro U tag z k h hl hr
    have h₀ : z (tag 1) = [] := (h 1 (.head _)).trans FreeGroup.toWord_one
    refine ⟨[(side (tag 1) true, [])], ?_, ⟨?_, hl, hr, ?_⟩, ?_⟩
    · constructor <;> simp [Equations.sides, Equations.occurrences, Equations.explicit, side,
        slots, stretches, List.filterMap_cons, Sum.getLeft?, Sum.getRight?]
    · simp [Equations.Solves, side, interpret, h₀]
    · simp [Equations.sides, side, interpret, h₀, FreeGroup.IsReduced]
    · intro y hy
      have hy' : y (tag 1) = [] := by simpa [Equations.Solves, side, interpret] using hy
      exact ⟨hy', by simp [hy', ← FreeGroup.one_eq_mk]⟩
  | cons p w ih =>
    obtain ⟨i, d⟩ := p
    obtain ⟨l, len, mem, build⟩ := ih
    let s := if d then x i else (x i)⁻¹
    let t := FreeGroup.lift x (FreeGroup.mk w)
    obtain ⟨a, b, c, ha, hb, hc⟩ := triangle s t
    let l' := x i :: t :: s * t :: a :: b :: c :: l
    refine ⟨l', by simp [l', len]; omega, ?_, ?_⟩
    · intro j e hj
      rcases List.mem_cons.mp hj with he | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact .head _
      · exact List.mem_append_right [x i, t, s * t, a, b, c] (mem j e hm)
    intro U tag z k hz hl hr
    obtain ⟨q, fit, strict, back⟩ := build tag z k
      (fun u hu => hz u (List.mem_append_right [x i, t, s * t, a, b, c] hu)) hl hr
    refine ⟨_, prepend_fits fit (tag (x i)) (tag t) (tag (s * t)) (tag a) (tag b) (tag c) d,
      prepend_strict strict (prepend_solves.mpr ⟨?_, ?_, ?_, strict.solves⟩), ?_⟩
    · rw [hz _ (by simp [l']), hz _ (by simp [l']), hz _ (by simp [l']), ← ha]
      unfold s
      split
      · rfl
      · exact (FreeGroup.toWord_inv _).symm
    · rw [hz _ (by simp [l']), hz _ (by simp [l']), hz _ (by simp [l']), hb]
    · rw [hz _ (by simp [l']), hz _ (by simp [l']), hz _ (by simp [l']), hc]
    · intro y hy
      obtain ⟨hy₀, hy'⟩ := back y (prepend_solves.mp hy).2.2.2
      refine ⟨hy₀, ?_⟩
      rw [lift_cons, lift_cons, hy']
      exact prepend_mul hy

/-- Length bound obtained from a system with three literal equalities per input letter
and one for the identity. Here `n` is the input length and `m` the alphabet cardinality. -/
def equationLimit (n m : ℕ) := State.limit (9 * n + 2) (6 * n + 2) m

/-- For a finite alphabet with decidable equality and a commutative additive monoid
structure killed by two, replace a group solution by words solving the same equation,
each of length at most `equationLimit` at the input length and alphabet size. At each
index occurring in the list, the new word has the sum of the letters of the old reduced
image. -/
theorem shorten_equation [Fintype A] [DecidableEq A] [AddCommMonoid A]
    (two : ∀ a : A, 2 • a = 0) (w : Word ℕ) (x : ℕ → FreeGroup A)
    (sol : FreeGroup.lift x (FreeGroup.mk w) = 1) :
    ∃ y : ℕ → Word A, FreeGroup.lift (fun i => FreeGroup.mk (y i)) (FreeGroup.mk w) = 1 ∧
      (∀ i, (y i).length ≤ equationLimit w.length (Fintype.card A)) ∧
      ∀ i b, (i, b) ∈ w → weight id (y i) = weight id (x i).toWord := by
  obtain ⟨l, len, mem, build⟩ := system_of_word x w
  let U := Fin (6 * w.length + 2)
  let tag (a : FreeGroup A) : U := ⟨l.idxOf a, by
    have := List.idxOf_le_length (l := l) (a := a)
    omega⟩
  let z (u : U) := (l.getD u.val 1).toWord
  have match_tag (a) (ha : a ∈ l) : z (tag a) = a.toWord := by
    simp [z, tag, List.getD_eq_getElem?_getD, List.getElem?_idxOf ha]
  let k := Finset.univ.sup fun u => (z u).length
  have hk (i) : (z i).length ≤ k := Finset.le_sup (f := fun u => (z u).length) (Finset.mem_univ i)
  obtain ⟨q, fit, strict, back⟩ := build tag z k match_tag hk
    (fun _ => FreeGroup.isReduced_toWord)
  obtain ⟨j, hj, y, hy, hl, hw⟩ := State.short (wt := id) Function.surjective_id two fit strict
  refine ⟨fun i => y (tag (x i)), ?_, fun i => (hl _).trans ?_, ?_⟩
  · obtain ⟨h₀, h⟩ := back y hy
    rw [sol, h₀] at h
    exact h
  · simpa only [U, Fintype.card_fin, equationLimit] using hj
  · intro i b h
    exact (hw _).trans (by rw [Function.comp_apply, match_tag _ (mem _ _ h)])

end MathlibExt.GroupTheory.WordCompression
