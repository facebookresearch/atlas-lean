/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Preperiodic
public import MathlibExt.Probability.RandomMappingLeavesAndCore
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two forward orbits in one uniform random mapping

Choose an endofunction uniformly and iterate it from two distinct labels. Let $K$ be
the number of labels in the union of their forward orbits. Meeting means reaching the
same label, possibly at **different times**. This is equivalent to belonging to the
same weak component of the functional graph. The span is not the size of that component.

Reserve the two seeds before exposing any images. Starting at the first, follow new
labels until hitting an exposed or reserved one. Then do the same from the second seed.
With $a$ fresh labels on the first trail and $b$ on the second, $k=a+b+2$. Order the
fresh labels. The first terminal target has $a+2$ choices (its own trail or the second
seed); the second has $k$ choices. Exactly $(a+1)(b+1)$ choices keep the trails disjoint.
The map on the remaining labels is free. The first stopping time and the iterates recover
the code. Summing the total counts over disjoint span classes telescopes to $n^n$.

The conditional meeting probability $2/3+1/[3(k+2)]$ varies across supported spans for $n≥3$.
The scaled span has limiting survival $(1+s^2/2)\exp(-s^2/2)$ for $s\ge0$. Its joint
survival with meeting tends to $2/3$ times this, while that with disjoint orbits tends
to $1/3$ times this. Only the mapping model is taken from Frieze–Karoński; Section 21.2's
whole-mapping connectivity probability is a different statistic.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[§21.2, printed p. 482](https://www.math.cmu.edu/~af1p/Book.pdf#page=492), for the model.
The two-seed enumeration, conditional law and joint limit are derived here.
-/

noncomputable section
open Finset Function Filter Topology SimpleGraph
namespace MathlibExt.Probability.RandomMappingTwoOrbits

private abbrev V (n : ℕ) := Fin n

/-- **Forward orbit as a finite set.** Collect the first $n$ iterates, starting at time zero.
On $n$ labels these include every later value; the set forgets visit order and repetitions.

Source: forward exploration derived here for Frieze–Karoński,
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
@[expose] public def orbit {n} (f : Fin n → Fin n) (x : Fin n) := (range n).image (fun j ↦ f^[j] x)

/-- **Every iterate is visible in the finite orbit.** After a repetition the same
map is followed, so the exposed trajectory acquires no new labels.

Source: derived here for the [§21.2 mapping model](https://www.math.cmu.edu/~af1p/Book.pdf#page=492)
of Frieze–Karoński. -/
public theorem mem_orbit {n} (f : Fin n → Fin n) (x v : Fin n) :
    v ∈ orbit f x ↔ ∃ j : ℕ, f^[j] x = v := by
  constructor
  · rintro h
    obtain ⟨j, _, e⟩ := mem_image.mp h
    exact ⟨j, e⟩
  · rintro ⟨j, rfl⟩
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h : j < n
      · exact mem_image.mpr ⟨j, mem_range.mpr h, rfl⟩
      obtain ⟨i, k, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n + 1) ↦
          f^[t.val] x) (by simp)
      have cut (i k : Fin (n + 1)) (lt : i < k) (e : f^[i.val] x = f^[k.val] x) :
          f^[j] x ∈ orbit f x := by
        have le := k.isLt
        have m : j = (j - k.val) + k.val := by
          omega
        have z : f^[j] x = f^[j - k.val + i.val] x := by
          conv_lhs => rw [m, iterate_add_apply]
          rw [iterate_add_apply, e]
        rw [z]
        apply ih
        omega
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact cut _ _ lt eq
      · exact cut _ _ lt eq.symm

/-- **Joint exposed span.** Count distinct labels seen in either forward orbit,
including the two starting labels, rather than all vertices in their basins.

Source: derived here for Frieze–Karoński
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
@[expose] public def span {n} (f : Fin n → Fin n) (x y : Fin n) := (orbit f x ∪ orbit f y).card

/-- **Asynchronous meeting.** The two trajectories may arrive at their common label
at different iteration times.

Source: derived here for Frieze–Karoński
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
public abbrev meet {n} (f : Fin n → Fin n) (x y : Fin n) := Function.GrandOrbitRel f x y

private lemma hits {n} (f : V n → V n) (x y : V n) :
    meet f x y ↔ ∃ i j : ℕ, f^[i] x = f^[j] y := Iff.rfl

/-- **Weak-component bridge.** Forgetting directions and loops in the functional
graph, the two labels are connected exactly when their forward orbits intersect.

Source: weak graph model from Frieze–Karoński
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492);
the meeting bridge is derived here. -/
public theorem meet_iff_reachable {n} (f : Fin n → Fin n) (x y : Fin n) :
    meet f x y ↔ (SimpleGraph.fromRel (fun u v ↦ f u = v)).Reachable x y := by
  rw [hits]
  let G := SimpleGraph.fromRel (fun u v ↦ f u = v)
  have step (u) : G.Reachable u (f u) := by
    by_cases e : u = f u
    · exact e ▸ .refl _
    · exact (show G.Adj u (f u) from ⟨e, Or.inl rfl⟩).reachable
  have path (i : ℕ) (u) : G.Reachable u (f^[i] u) := by
    induction i with
    | zero =>
      exact .refl _
    | succ i ih =>
      rw [iterate_succ_apply']
      exact ih.trans (step _)
  constructor
  · rintro ⟨i, j, e⟩
    exact (path i x).trans (e.symm ▸ (path j y).symm)
  · rintro ⟨p⟩
    induction p with
    | nil =>
      exact ⟨0, 0, rfl⟩
    | @cons u v w e p ih =>
      obtain ⟨i, j, h⟩ := ih
      rcases e.2 with a | a
      · exact ⟨i + 1, j, by rw [iterate_succ_apply, a, h]⟩
      · exact ⟨i, j + 1, by rw [← a, ← iterate_succ_apply, iterate_succ_apply',
            iterate_succ_apply' f j w, h]⟩

private abbrev Slots (a b : ℕ) := Fin (a + 1) ⊕ Fin (b + 1)

private abbrev Free {n} (x y : V n) := {z : V n // z ≠ x ∧ z ≠ y}

private abbrev Labels {n} (x y : V n) (a b : ℕ) := (Fin a ⊕ Fin b) ↪ Free x y

-- Slot zero on each side is its reserved seed. All other slots use a single injection
-- into the complement of both seeds.
private def label {n a b} {x y : V n} (ne : x ≠ y) (e : Labels x y a b) : Slots a b ↪ V n := by
  let l : Fin (a + 1) → V n := Fin.cases x (fun i : Fin a ↦ (e (.inl i)).val)
  let r : Fin (b + 1) → V n := Fin.cases y (fun i : Fin b ↦ (e (.inr i)).val)
  refine ⟨Sum.elim l r, ?_⟩
  rintro (i | i) (j | j) h
  all_goals induction i using Fin.cases
  all_goals induction j using Fin.cases
  all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.succ_ne_zero,
      Fin.succ_inj] at h ⊢
  all_goals first | exact (ne h).elim | exact (ne h.symm).elim | exact
      ((e _).2.1 h).elim | exact ((e _).2.2 h).elim | exact ((e _).2.1 h.symm).elim | exact
      ((e _).2.2 h.symm).elim | have z := e.injective (Subtype.ext h)
  all_goals simp_all

private def firstEnd {a b} : Option (Fin (a + 1)) → Slots a b := Option.elim' (.inr 0) Sum.inl

-- Each trail advances one position at a time and has one terminal target.
private def next {a b} (c : Option (Fin (a + 1))) (d : Slots a b) : Slots a b → Slots a b :=
  Sum.elim (Fin.lastCases (firstEnd c) (fun i : Fin a ↦ .inl i.succ)) (Fin.lastCases d
      (fun i : Fin b ↦ .inr i.succ))

private def img {U W} [Fintype U] (e : U ↪ W) := univ.map e

private lemma inside {U W} [Fintype U] (e : U ↪ W) (u) : e u ∈ img e :=
    mem_map_of_mem _ (mem_univ _)

private def idx {U W} [Fintype U] (e : U ↪ W) (v) (h : v ∈ img e) := (mem_map.mp h).choose

private lemma back {U W} [Fintype U] (e : U ↪ W) {v} (h : v ∈ img e) : e (idx e v h) = v :=
    (mem_map.mp h).choose_spec.2

private abbrev Rest {a b n} {x y : V n} (ne : x ≠ y) (e : Labels x y a b) :=
    {v : V n // v ∉ img (label ne e)} → V n

private abbrev Code {n} {x y : V n} (ne : x ≠ y) (a b : ℕ) :=
    (e : Labels x y a b) × (Option (Fin (a + 1)) × Slots a b × Rest ne e)

private def draw {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (v : V n) :=
  let E := label ne z.1
  if h : v ∈ img E then E (next z.2.1 z.2.2.1 (idx E v h)) else z.2.2.2 ⟨v, h⟩

private lemma draw_in {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (i : Slots a b) :
    draw z (label ne z.1 i) = label ne z.1 (next z.2.1 z.2.2.1 i) := by
  unfold draw
  rw [dite_eq_left (inside _ _)]
  have h : idx (label ne z.1) _ (inside _ i) = i := (label ne z.1).injective (back ..)
  rw [h]

private lemma read_left {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (i : Fin (a + 1)) :
    (draw z)^[i.val] x = label ne z.1 (.inl i) := by
  induction i using Fin.induction with
  | zero =>
    rfl
  | succ i ih =>
    rw [Fin.val_succ, iterate_succ_apply']
    rw [show (draw z)^[i.val] x = label ne z.1 (.inl i.castSucc) from ih, draw_in]
    simp [next]

private lemma read_right {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (i : Fin (b + 1)) :
    (draw z)^[i.val] y = label ne z.1 (.inr i) := by
  induction i using Fin.induction with
  | zero =>
    rfl
  | succ i ih =>
    rw [Fin.val_succ, iterate_succ_apply']
    rw [show (draw z)^[i.val] y = label ne z.1 (.inr i.castSucc) from ih, draw_in]
    simp [next]

private lemma trace {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) (j : ℕ) (i : Slots a b) :
    (draw z)^[j] (label ne z.1 i) = label ne z.1 ((next z.2.1 z.2.2.1)^[j] i) := by
  induction j with
  | zero =>
    rfl
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, draw_in]

private lemma union_code {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    orbit (draw z) x ∪ orbit (draw z) y = img (label ne z.1) := by
  let E := label ne z.1
  have tx : E (.inl 0) = x := rfl
  have ty : E (.inr 0) = y := rfl
  ext v
  rw [mem_union]
  constructor
  · rintro (p | p)
    · obtain ⟨j, rfl⟩ := (mem_orbit ..).mp p
      change (draw z)^[j] (label ne z.1 (.inl 0)) ∈ _
      rw [trace]
      exact inside _ _
    · obtain ⟨j, rfl⟩ := (mem_orbit ..).mp p
      change (draw z)^[j] (label ne z.1 (.inr 0)) ∈ _
      rw [trace]
      exact inside _ _
  · intro p
    obtain ⟨i, _, rfl⟩ := mem_map.mp p
    cases i with
    | inl s =>
      exact Or.inl ((mem_orbit ..).mpr ⟨s.val, read_left z s⟩)
    | inr s =>
      exact Or.inr ((mem_orbit ..).mpr ⟨s.val, read_right z s⟩)

private lemma span_code {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    span (draw z) x y = a + b + 2 := by
  rw [span, union_code, img, card_map, card_univ, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  omega

private lemma left_end {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    (draw z)^[a + 1] x = label ne z.1 (firstEnd z.2.1) := by
  rw [iterate_succ_apply', show (draw z)^[a] x = _ from read_left z (Fin.last a), draw_in]
  simp [next]

private lemma right_end {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    (draw z)^[b + 1] y = label ne z.1 z.2.2.1 := by
  rw [iterate_succ_apply', show (draw z)^[b] y = _ from read_right z (Fin.last b), draw_in]
  simp [next]

private def separated {a b} (c : Option (Fin (a + 1))) (d : Slots a b) :=
    c.isSome = true ∧ d.isRight = true

private lemma meet_code {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    ¬ meet (draw z) x y ↔ separated z.2.1 z.2.2.1 := by
  obtain ⟨e, c, d, p⟩ := z
  let E := label ne e
  let z := (⟨e, c, d, p⟩ : Code ne a b)
  have left := left_end z
  have right := right_end z
  change (draw z)^[a + 1] x = E (firstEnd c) at left
  change (draw z)^[b + 1] y = E d at right
  change ¬ meet (draw z) x y ↔ _
  rw [hits]
  cases c with
  | none =>
    have ex : ∃ i j : ℕ, (draw z)^[i] x = (draw z)^[j] y := ⟨a + 1, 0, left⟩
    simp [ex, separated]
  | some h =>
    cases d with
    | inl d =>
      have ex : ∃ i j : ℕ, (draw z)^[i] x = (draw z)^[j] y :=
          ⟨d.val, b + 1, (read_left z d).trans right.symm⟩
      simp [ex, separated]
    | inr d =>
      simp only [separated, Option.isSome_some, Sum.isRight_inr, eq_self, true_and, iff_true]
      rintro ⟨i, j, hij⟩
      have staysL (k : ℕ) : ∀ v : Fin (a + 1), ∃ w :
          Fin (a + 1), (draw z)^[k] (E (.inl v)) = E (.inl w) := by
        induction k with
        | zero =>
          exact fun v ↦ ⟨v, rfl⟩
        | succ k ih =>
          intro v
          obtain ⟨w, eq⟩ := ih v
          rw [iterate_succ_apply', eq, draw_in]
          induction w using Fin.lastCases <;> simp [next, firstEnd, z, E]
      have staysR (k : ℕ) : ∀ v : Fin (b + 1), ∃ w :
          Fin (b + 1), (draw z)^[k] (E (.inr v)) = E (.inr w) := by
        induction k with
        | zero =>
          exact fun v ↦ ⟨v, rfl⟩
        | succ k ih =>
          intro v
          obtain ⟨w, eq⟩ := ih v
          rw [iterate_succ_apply', eq, draw_in]
          induction w using Fin.lastCases <;> simp [next, z, E]
      obtain ⟨u, hu⟩ := staysL i 0
      obtain ⟨v, hv⟩ := staysR j 0
      change (draw z)^[i] x = E (.inl u) at hu
      change (draw z)^[j] y = E (.inr v) at hv
      cases E.injective ((hu.symm.trans hij).trans hv)

-- The first nonfresh step recovers the split between the two ordered trails.
private def fresh {n} (f : V n → V n) (x y : V n) (j : ℕ) :=
    f^[j + 1] x ≠ y ∧ ∀ i ≤ j, f^[j + 1] x ≠ f^[i] x

private lemma fresh_lt {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) {j : ℕ} (lt : j < a) :
    fresh (draw z) x y j := by
  let E := label ne z.1
  let v : Fin (a + 1) := ⟨j + 1, by omega⟩
  have h := read_left z v
  change (draw z)^[j + 1] x = E (.inl v) at h
  constructor
  · intro eq
    have bad : E (.inl v) = E (.inr 0) := h.symm.trans eq
    cases E.injective bad
  · intro i hi eq
    have old := read_left z (⟨i, by omega⟩ : Fin (a + 1))
    have e := E.injective ((h.symm.trans eq).trans old)
    have t := congrArg Fin.val (Sum.inl.inj e)
    change j + 1 = i at t
    omega

private lemma stop_at {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :
    ¬ fresh (draw z) x y a := by
  rintro ⟨no, distinct⟩
  have e := left_end z
  cases c : z.2.1 with
  | none =>
    rw [c] at e
    exact no e
  | some i =>
    rw [c] at e
    exact distinct i.val (by have := i.isLt; omega) (e.trans (read_left z i).symm)

private lemma draw_inj {n a b} {x y : V n} {ne : x ≠ y} :
    Injective (draw (n := n) (a := a) (b := b) (ne := ne)) := by
  rintro ⟨e, c, d, p⟩ ⟨e', c', d', p'⟩ eq
  let z := (⟨e, c, d, p⟩ : Code ne a b)
  let t := (⟨e', c', d', p'⟩ : Code ne a b)
  change draw z = draw t at eq
  have lab (s : Slots a b) : label ne e s = label ne e' s := by
    cases s with
    | inl i =>
      exact (read_left z i).symm.trans ((congrArg (fun f : V n → V n ↦
          f^[i.val] x) eq).trans (read_left t i))
    | inr i =>
      exact (read_right z i).symm.trans ((congrArg (fun f : V n → V n ↦
          f^[i.val] y) eq).trans (read_right t i))
  have ee : e = e' := by
    apply Embedding.ext
    rintro (i | i)
    · exact Subtype.ext (lab (.inl i.succ))
    · exact Subtype.ext (lab (.inr i.succ))
  subst e'
  have e₁ := (label ne e).injective ((left_end z).symm.trans ((congrArg (fun f : V n → V n ↦ f^[a +
      1] x) eq).trans (left_end t)))
  change firstEnd (b := b) c = firstEnd c' at e₁
  have cc : c = c' := by
    cases c <;> cases c' <;> simp_all [firstEnd]
  have dd := (label ne e).injective ((right_end z).symm.trans ((congrArg (fun f : V n → V n ↦ f^[b +
      1] y) eq).trans (right_end t)))
  change d = d' at dd
  subst d'
  subst c'
  suffices p = p' by
    subst p'
    rfl
  funext v
  have h := congrFun eq v.val
  change draw _ _ = draw _ _ at h
  simpa only [draw, v.2, dite_false, z, t] using h

private lemma free_card {n} {x y : V n} (ne : x ≠ y) : Fintype.card (Free x y) = n - 2 := by
  let s : Finset (V n) := {x, y}
  let e : Free x y ≃ (sᶜ : Finset (V n)) := Equiv.subtypeEquivRight (fun j ↦ by simp [s])
  rw [Fintype.card_congr e, Fintype.card_coe, card_compl, Fintype.card_fin, card_pair ne]

private lemma labels_card {n a b} {x y : V n} (ne : x ≠ y) :
    Fintype.card (Labels x y a b) = (n - 2).descFactorial (a + b) := by
  rw [Fintype.card_embedding_eq, free_card ne, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private lemma rest_card {n a b} {x y : V n} (ne : x ≠ y) (e : Labels x y a b) :
    Fintype.card (Rest ne e) = n ^ (n - (a + b + 2)) := by
  let s := img (label ne e)
  let t : {j : V n // j ∉ s} ≃ (sᶜ : Finset (V n)) :=
      Equiv.subtypeEquivRight (fun _ ↦ mem_compl.symm)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr t, Fintype.card_coe, card_compl,
    Fintype.card_fin]
  simp [s, img, Fintype.card_sum]
  congr 2
  omega

private def separateCode {n a b} {x y : V n} {ne : x ≠ y} (z : Code ne a b) :=
    separated z.2.1 z.2.2.1

private lemma type_counts {n a b} {x y : V n} (ne : x ≠ y) :
    Fintype.card (Code ne a b) = (n - 2).descFactorial (a + b) * ((a + 2) * (a + b + 2) *
        n ^ (n - (a + b + 2))) ∧ Nat.card {z :
        Code ne a b // separateCode z} = (n - 2).descFactorial (a + b) * ((a + 1) * (b + 1) *
        n ^ (n - (a + b + 2))) := by
  classical
  constructor
  · rw [Fintype.card_sigma]
    simp_rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_sum,
      Fintype.card_fin, rest_card]
    simp only [sum_const, card_univ, nsmul_eq_mul, labels_card ne]
    congr 1
    ring
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    have row (e : Labels x y a b) : (∑ c : Option (Fin (a + 1)), ∑ d : Slots a b, ∑ p : Rest ne e,
        if separateCode (⟨e, c, d, p⟩ : Code ne a b) then 1 else 0) = (a + 1) * (b + 1) *
        n ^ (n - (a + b + 2)) := by
      have rc := rest_card ne e
      rw [Fintype.sum_option]
      simp only [separateCode, separated, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, eq_self, false_and, true_and, ite_false, sum_const_zero, zero_add,
        Fintype.sum_sum_type, Sum.isRight_inl, Sum.isRight_inr, ite_true, sum_const, card_univ, rc,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id]
      ring
    rw [sum_congr rfl (fun e _ ↦ row e), sum_const, card_univ, labels_card ne, nsmul_eq_mul]
    rfl

private abbrev Layer {n} {x y : V n} (ne : x ≠ y) (t : ℕ) :=
    (i : Fin (t + 1)) × Code ne i.val (t - i.val)

private def layerDraw {n t} {x y : V n} {ne : x ≠ y} (w : Layer ne t) := draw w.2

private lemma layer_span {n t} {x y : V n} {ne : x ≠ y} (w : Layer ne t) :
    span (layerDraw w) x y = t + 2 := by
  obtain ⟨i, z⟩ := w
  rw [layerDraw, span_code]
  have := i.isLt
  omega

private lemma layer_inj {n t} {x y : V n} (ne : x ≠ y) :
    Injective (layerDraw (t := t) (ne := ne)) := by
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  change draw z = draw w at h
  have eq : i = j := by
    rcases lt_trichotomy i j with lt | eq | lt
    · have a := fresh_lt w lt
      rw [← h] at a
      exact (stop_at z a).elim
    · exact eq
    · have a := fresh_lt z lt
      rw [h] at a
      exact (stop_at w a).elim
  subst j
  rw [draw_inj h]

private abbrev Book {n} {x y : V n} (ne : x ≠ y) := (t : Fin (n - 1)) × Layer ne t.val

private def render {n} {x y : V n} {ne : x ≠ y} (w : Book ne) := layerDraw w.2

private lemma render_inj {n} {x y : V n} (ne : x ≠ y) : Injective (render (ne := ne)) := by
  rintro ⟨t, v⟩ ⟨s, w⟩ e
  have eq := congrArg (fun f ↦ span f x y) e
  change span (layerDraw v) x y = span (layerDraw w) x y at eq
  rw [layer_span, layer_span] at eq
  have h : t = s := Fin.ext (by omega)
  subst s
  change layerDraw v = layerDraw w at e
  rw [layer_inj ne e]

private lemma sum_left (t : ℕ) : ∑ j ∈ range (t + 1), (j + 2 : ℝ) = (t + 1 : ℝ) * (t + 4) / 2 := by
  induction t with
  | zero =>
    norm_num
  | succ t ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_sep (t : ℕ) : ∑ j ∈ range (t + 1), (j + 1 : ℝ) * ((t : ℝ) - j + 1) = (t + 1 : ℝ) *
    (t + 2) * (t + 3) / 6 := by
  induction t with
  | zero =>
    norm_num
  | succ t ih =>
    rw [sum_range_succ]
    push_cast
    have row (j : ℕ) : (j + 1 : ℝ) * (t + 1 - j + 1) = (j + 1) * ((t : ℝ) - j + 1) + (j +
        2) - 1 := by
      ring
    simp_rw [row]
    rw [sum_sub_distrib, sum_add_distrib, ih, sum_left]
    simp
    ring

private def term (n t : ℕ) : ℝ := ((n - 2).descFactorial t : ℝ) / (n : ℝ) ^ (t + 2)

private def mass (n t : ℕ) := term n t * (t + 2 : ℝ) * (t + 1) * (t + 4) / 2

private def dis (n t : ℕ) := term n t * (t + 1 : ℝ) * (t + 2) * (t + 3) / 6

private def q (n t : ℕ) : ℝ := ((n - 2).descFactorial t : ℝ) / (n : ℝ) ^ t

private def tail (n t : ℕ) := q n t * (1 + t * (t + 3 : ℝ) / (2 * n))

private lemma term_q (n t : ℕ) : term n t = q n t / (n : ℝ) ^ 2 := by
  unfold term q
  rw [pow_add, div_div]

private lemma tail_diff {n t : ℕ} (ht : t + 2 ≤ n) : tail n t - tail n (t + 1) = mass n t := by
  have nz : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have step : q n (t + 1) = q n t * (1 - (t + 2 : ℝ) / n) := by
    unfold q
    rw [pow_succ, Nat.descFactorial_succ, show n - 2 - t = n - (t + 2) by omega]
    push_cast [Nat.cast_sub ht]
    field_simp
  unfold tail mass
  rw [step, term_q]
  push_cast
  field_simp
  ring

private lemma tail_end {n} (hn : 2 ≤ n) : tail n (n - 1) = 0 := by
  have z : (n - 2).descFactorial (n - 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  simp [tail, q, z]

private lemma sum_mass {n t} (hn : 2 ≤ n) (ht : t ≤ n - 1) :
    ∑ j ∈ range (n - 1 - t), mass n (t + j) = tail n t := by
  generalize e : n - 1 - t = k
  induction k generalizing t with
  | zero =>
    have h : t = n - 1 := by
      omega
    rw [h]
    simp [tail_end hn]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [add_zero]
    rw [sum_congr rfl (fun j _ ↦ congrArg (mass n) (show t + (j + 1) = t + 1 + j by omega)),
      ih (t := t + 1) (by omega) (by omega)]
    linarith only [tail_diff (n := n) (t := t) (by omega)]

private lemma layer_card {n t} {x y : V n} (ne : x ≠ y) (fit : t + 2 ≤ n) :
    (Fintype.card (Layer ne t) : ℝ) = mass n t * (n : ℝ) ^ n ∧ (Nat.card {w : Layer ne t //
    separateCode w.2} : ℝ) = dis n t * (n : ℝ) ^ n := by
  classical
  let N := ((n - 2).descFactorial t : ℝ) * (n : ℝ) ^ (n - (t + 2))
  have Npow : N = term n t * (n : ℝ) ^ n := by
    unfold term N
    conv_rhs => rw [show (n : ℝ) ^ n = (n : ℝ) ^ (t + 2) * (n : ℝ) ^ (n - (t +
        2)) by rw [← pow_add]; congr 1; omega]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]
  have eq (j : Fin (t + 1)) : j.val + (t - j.val) = t := by
    have := j.isLt
    omega
  constructor
  · rw [Fintype.card_sigma, Nat.cast_sum]
    have row (j : Fin (t + 1)) : (Fintype.card (Code ne j.val (t - j.val)) : ℝ) = (j.val + 2 : ℝ) *
        (t + 2) * N := by
      rw [(type_counts ne).1, eq]
      unfold N
      push_cast
      ring
    simp_rw [row]
    rw [← sum_mul, ← sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j + 2 : ℝ)), sum_left, Npow]
    unfold mass
    ring
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_sigma,
        Nat.cast_sum]
    have row (j : Fin (t + 1)) : ((∑ v : Code ne j.val (t - j.val),
        if separateCode v then 1 else 0) : ℕ) = (n - 2).descFactorial t * ((j.val + 1) *
        ((t - j.val) + 1) * n ^ (n - (t + 2))) := by
      have h := (type_counts (a := j.val) (b := t - j.val) ne).2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, eq] at h
      exact h
    have castrow (j : Fin (t + 1)) : (((∑ v : Code ne j.val (t - j.val),
        if separateCode v then 1 else 0) : ℕ) : ℝ) = ((j : ℕ) + 1 : ℝ) * ((t : ℝ) - j.val + 1) *
        N := by
      rw [row]
      unfold N
      push_cast [Nat.cast_sub (by have := j.isLt; omega : j.val ≤ t)]
      ring
    rw [sum_congr rfl (fun j _ ↦ castrow j), ← sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j +
      1 : ℝ) * ((t : ℝ) - j + 1)), sum_sep, Npow]
    unfold dis
    ring

-- The span masses telescope from one to zero. Thus the injective enumeration
-- covers every mapping, including histories whose last fresh label exhausts the set.
private lemma onto {n} {x y : V n} (ne : x ≠ y) (hn : 2 ≤ n) : Surjective (render (ne := ne)) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨render_inj ne, ?_⟩).2
  apply Nat.cast_injective (R := ℝ)
  rw [Fintype.card_sigma, Nat.cast_sum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have row (t : Fin (n - 1)) := (layer_card ne (t := t.val) (by have := t.isLt; omega)).1
  simp_rw [row]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (mass n)]
  have tot := sum_mass hn (t := 0) (by omega)
  have one : tail n 0 = 1 := by
    simp [tail, q]
  rw [Nat.sub_zero, one] at tot
  simp only [zero_add] at tot
  rw [tot, one_mul]

/-- **Uniform mapping probability.** Every one of the $n^n$ functions on the labeled
set has the same weight; both explorations use that one function throughout.

Source: Frieze–Karoński [§21.2, p. 482](https://www.math.cmu.edu/~af1p/Book.pdf#page=492)
for the uniform mapping model. -/
public abbrev probability {n : ℕ} (P : (Fin n → Fin n) → Prop) :=
  MathlibExt.Probability.RandomMappingLeavesAndCore.probability P

private lemma probability_eq {n : ℕ} (P : (Fin n → Fin n) → Prop) :
    probability P = (Nat.card {f : Fin n → Fin n // P f} : ℝ) / (n : ℝ) ^ n := by
  simp only [probability, MathlibExt.Probability.RandomMappingLeavesAndCore.probability,
    ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, Nat.cast_pow]

private lemma expect {n} (P : (V n → V n) → Prop) [DecidablePred P] :
    probability P = (∑ f, if P f then (1 : ℝ) else 0) / (n : ℝ) ^ n := by
  rw [probability_eq]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private lemma congrP {n} {P Q : (V n → V n) → Prop} (eq : ∀ f, P f ↔ Q f) :
    probability P = probability Q := congrArg probability (funext fun f ↦ propext (eq f))

private lemma addP {n} (P Q : (V n → V n) → Prop) :
    probability P = probability (fun f ↦ P f ∧ Q f) + probability (fun f ↦ P f ∧ ¬ Q f) := by
  classical
  simp_rw [expect, ← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro f _
  by_cases p : P f <;> by_cases q : Q f <;> simp [p, q]

private lemma spectrum {n} {x y : V n} (ne : x ≠ y) (hn : 2 ≤ n) (P : ℕ → Prop) [DecidablePred P]
    (onlyDis : Bool) :
    probability (fun f ↦ P (span f x y) ∧ (onlyDis = true → ¬ meet f x y)) = ∑ t ∈ range (n - 1),
        if P (t + 2) then (if onlyDis then dis n t else mass n t) else 0 := by
  classical
  let e := Equiv.ofBijective (render (ne := ne)) ⟨render_inj ne, onto ne hn⟩
  let N := (n : ℝ) ^ n
  have nz : N ≠ 0 := by
    unfold N
    positivity
  have row (t : Fin (n - 1)) : (∑ w : Layer ne t.val, if P (span (layerDraw w) x y) ∧ (onlyDis =
      true → ¬ meet (layerDraw w) x y) then (1 :
      ℝ) else 0) = (if P (t.val + 2) then (if onlyDis then dis n t.val else mass n t.val) else 0) *
      N := by
    have c := layer_card ne (t := t.val) (by have := t.isLt; omega)
    simp_rw [layer_span]
    by_cases p : P (t.val + 2)
    · cases onlyDis with
      | false =>
        simpa [p, N] using c.1
      | true =>
        have eq (w : Layer ne t.val) : ¬ meet (layerDraw w) x y ↔ separateCode w.2 := meet_code w.2
        simp only [p, ite_true, true_and, eq_self, true_implies, eq_self]
        simp_rw [eq]
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at c
        simpa [N] using c.2
    · simp [p]
  rw [expect]
  apply (div_eq_iff nz).mpr
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  change (∑ t : Fin (n - 1), ∑ w : Layer ne t.val, if P (span (layerDraw w) x y) ∧ (onlyDis = true →
      ¬ meet (layerDraw w) x y) then (1 : ℝ) else 0) = _
  simp_rw [row]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun t ↦ if P (t +
    2) then (if onlyDis then dis n t else mass n t) else 0)]

private lemma atoms {n k} {x y : V n} (ne : x ≠ y) (hk : 2 ≤ k) (kn : k ≤ n) :
    probability (fun f ↦ span f x y = k) = mass n (k - 2) ∧ probability (fun f ↦ span f x y = k ∧
    ¬ meet f x y) = dis n (k - 2) := by
  have eq (b : Bool) := spectrum ne (by omega) (fun j ↦ j = k) b
  have one (b : Bool) : (∑ t ∈ range (n - 1), if t + 2 =
      k then (if b then dis n t else mass n t) else 0) =
      (if b then dis n (k - 2) else mass n (k - 2)) := by
    rw [sum_eq_single (k - 2)]
    · simp [Nat.sub_add_cancel hk]
    · intro j _ ne
      rw [ite_eq_right (by omega)]
    · intro notmem
      exact (notmem (mem_range.mpr (by omega))).elim
  have first := eq false
  have second := eq true
  rw [one] at first second
  exact ⟨by simpa using first, by simpa using second⟩

private def delta (n t : ℕ) := term n t * (t + 2 : ℝ) * (t + 1) / 6

private lemma diff (n t : ℕ) : mass n t - dis n t = 2 / 3 * mass n t + delta n t := by
  unfold mass dis delta
  ring

private lemma dstep {n t} (fit : t + 2 ≤ n) :
    delta n t = (t + 1 : ℝ) * (q n t - q n (t + 1)) / (6 * n) := by
  have nz : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have st : q n (t + 1) = q n t * (1 - (t + 2 : ℝ) / n) := by
    unfold q
    rw [pow_succ, Nat.descFactorial_succ, show n - 2 - t = n - (t + 2) by omega]
    push_cast [Nat.cast_sub fit]
    field_simp
  unfold delta
  rw [term_q, st]
  field_simp
  ring

-- The positive correction at each span is a weighted first difference of q.
private lemma delta_sum {n} (hn : 2 ≤ n) :
    ∑ t ∈ range (n - 1), delta n t = (∑ t ∈ range (n - 1), q n t) / (6 * n : ℝ) := by
  have psum (k : ℕ) (h : k ≤ n - 1) : ∑ t ∈ range k, delta n t = ((∑ t ∈ range k, q n t) - k *
      q n k) / (6 * n : ℝ) := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, ih (by omega), dstep (by omega : k + 2 ≤ n), ← add_div]
      push_cast
      ring
  have zero : q n (n - 1) = 0 := by
    simp [q, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n - 2 < n - 1)]
  simpa [zero] using psum (n - 1) le_rfl

private lemma allmass {n} (hn : 2 ≤ n) : ∑ t ∈ range (n - 1), mass n t = 1 := by
  simpa [q, tail] using sum_mass hn (t := 0) (by omega)

private lemma joint {n} {x y : V n} (ne : x ≠ y) (hn : 2 ≤ n) (P : ℕ → Prop) [DecidablePred P] :
    probability (fun f ↦ P (span f x y) ∧ meet f x y) = 2 / 3 * probability (fun f ↦
        P (span f x y)) + ∑ t ∈ range (n - 1), if P (t + 2) then delta n t else 0 := by
  have all := spectrum ne hn P false
  have sep := spectrum ne hn P true
  simp only [Bool.false_eq_true, false_implies, and_true, Bool.false_eq_true, ite_false] at all
  simp only [eq_self, true_implies, ite_true] at sep
  have partition := addP (fun f ↦ P (span f x y)) (fun f ↦ meet f x y)
  rw [all, sep] at partition
  rw [all, mul_sum, ← sum_add_distrib]
  rw [eq_sub_of_add_eq (Eq.symm partition), ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : P (j + 2) <;> simp [h, diff]

/-- **Exact span atom for distinct seeds.** For $2\le k\le n$, the union of the two orbits
under one uniform map has $k$ labels with probability $(n-2)_{k-2}k(k-1)(k+2)/(2n^k)$.

Source: derived here for Frieze–Karoński
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
public theorem span_atom {n k : ℕ} {x y : Fin n} (ne : x ≠ y) (hk : 2 ≤ k) (kn : k ≤ n) :
    probability (fun f ↦ span f x y = k) =
      ((n - 2).descFactorial (k - 2) : ℝ) * k * (k - 1 : ℝ) * (k + 2 : ℝ) /
        (2 * (n : ℝ) ^ k) := by
  rw [(atoms ne hk kn).1, mass, term, Nat.sub_add_cancel hk]
  push_cast [Nat.cast_sub hk]
  ring

/-- **Conditional intersection law for distinct seeds.** Condition on span $k$ for
$2\le k\le n$, where the conditioning event has positive probability. The orbits meet
with probability $2/3+1/(3(k+2))$, including at $k=n$. Equal seeds instead always meet.

Source: derived here for Frieze–Karoński
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
public theorem conditional_meet {n k : ℕ} {x y : Fin n} (ne : x ≠ y) (hk : 2 ≤ k) (kn : k ≤ n) :
    probability (fun f ↦ span f x y = k ∧ meet f x y) / probability (fun f ↦ span f x y = k) =
      2 / 3 + 1 / (3 * (k + 2 : ℝ)) := by
  have e := addP (fun f ↦ span f x y = k) (fun f ↦ meet f x y)
  have ⟨p, q⟩ := atoms ne hk kn
  rw [p, q] at e
  rw [p, eq_sub_of_add_eq e.symm]
  let t := k - 2
  have h : 0 < term n t := by
    unfold term
    have z := (Nat.descFactorial_pos (n := n - 2) (k := t)).mpr (by dsimp [t]; omega)
    have N : 0 < n := by
      omega
    positivity
  change (mass n t - dis n t) / mass n t = _
  have K : (k : ℝ) = (t : ℝ) + 2 := by
    exact_mod_cast (show k = t + 2 by dsimp [t]; omega)
  rw [K]
  unfold mass dis
  field_simp
  ring

/-- **Exact joint span survival.** The initial two labels contribute deterministically.
For $2\le k\le n+1$ the result includes both the full mass at two and zero above $n$.

Source: derived here for Frieze–Karoński
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
public theorem span_tail {n k : ℕ} {x y : Fin n} (ne : x ≠ y) (hn : 2 ≤ n)
    (hk : 2 ≤ k) (kn : k ≤ n + 1) :
    probability (fun f ↦ k ≤ span f x y) =
      ((n - 2).descFactorial (k - 2) : ℝ) / (n : ℝ) ^ (k - 2) *
        (1 + (k - 2 : ℝ) * (k + 1 : ℝ) / (2 * n)) := by
  have all := spectrum ne hn (fun s ↦ k ≤ s) false
  simp only [Bool.false_eq_true, false_implies, and_true, ite_false] at all
  rw [all, show n - 1 = (k - 2) + (n - 1 - (k - 2)) by omega, sum_range_add]
  have small : (∑ j ∈ range (k - 2), if k ≤ j + 2 then mass n j else 0) = 0 :=
      sum_eq_zero (fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega))
  rw [small, zero_add]
  have h := sum_mass hn (t := k - 2) (by omega)
  convert h using 1
  · apply sum_congr rfl
    intro j _
    rw [ite_eq_left (by omega)]
  · unfold tail q
    push_cast [Nat.cast_sub hk]
    ring

/-- **Sharing a weak component at finite size.** For two distinct labels in one uniform map,
the probability exceeds $2/3$ by a finite sum of birthday survival terms.

Source: derived here for Frieze–Karoński [§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492);
this concerns the two marked labels, not connectivity of the whole mapping. -/
public theorem meeting_probability {n : ℕ} {x y : Fin n} (ne : x ≠ y) (hn : 2 ≤ n) :
    probability (fun f ↦ meet f x y) = 2 / 3 +
      (∑ j ∈ range (n - 1), ((n - 2).descFactorial j : ℝ) / (n : ℝ) ^ j) / (6 * n : ℝ) := by
  have h := joint ne hn (fun _ ↦ True)
  simp only [true_and, ite_true] at h
  rw [delta_sum hn] at h
  have a := spectrum ne hn (fun _ ↦ True) false
  simp only [Bool.false_eq_true, false_implies, and_true, ite_true, ite_false] at a
  rw [allmass hn] at a
  simpa [a, q] using h

private lemma q_step {n t} (fit : t + 2 ≤ n) : q n (t + 1) = q n t * (1 - (t + 2 : ℝ) / n) := by
  have nz : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  unfold q
  rw [pow_succ, Nat.descFactorial_succ, show n - 2 - t = n - (t + 2) by omega]
  push_cast [Nat.cast_sub fit]
  field_simp

private lemma q_bound {n} (t : ℕ) (hn : 2 ≤ n) : 0 ≤ q n t ∧ q n t ≤ 1 := by
  constructor
  · unfold q
    positivity
  induction t with
  | zero =>
    simp [q]
  | succ t ih =>
    by_cases h : t + 2 ≤ n
    · rw [q_step h]
      apply (mul_le_of_le_one_right (by unfold q; positivity) _).trans ih
      have : 0 ≤ (t + 2 : ℝ) / n := by
        positivity
      linarith
    · have z : (n - 2).descFactorial (t + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      unfold q
      rw [z]
      simp

private def corr (n : ℕ) := (∑ t ∈ range (n - 1), q n t) / (6 * n : ℝ)

-- Squaring a partial sum of q costs at most its rank-weighted first moment.
-- The latter telescopes, bounding the total correction by a constant over sqrt(n).
private lemma corr_limit : Tendsto corr atTop (𝓝 0) := by
  have partialSq (n m : ℕ) (hn : 2 ≤ n) :
      (∑ j ∈ range m, q n j) ^ 2 ≤ 2 * ∑ j ∈ range m, (j + 2 : ℝ) * q n j := by
    induction m with
    | zero =>
      simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ]
      have s : (∑ j ∈ range k, q n j) ≤ (k : ℝ) := by
        simpa using (sum_le_sum (s := range k) (g := fun _ ↦ (1 : ℝ)) (fun j _ ↦ (q_bound j hn).2))
      have ⟨lo, hi⟩ := q_bound k hn
      nlinarith only [ih, mul_le_mul_of_nonneg_right s lo, mul_le_mul_of_nonneg_right hi lo, lo]
  have tel (n m : ℕ) (hm : m ≤ n - 1) :
      (∑ j ∈ range m, (j + 2 : ℝ) * q n j) = (n : ℝ) * (1 - q n m) := by
    induction m with
    | zero =>
      simp [q]
    | succ m ih =>
      rw [sum_range_succ, ih (by omega), q_step (by omega : m + 2 ≤ n)]
      have nz : (n : ℝ) ≠ 0 := by
        exact_mod_cast (show n ≠ 0 by omega)
      field_simp
      ring
  have upper := Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_one_div_atTop_nhds_zero_nat
      (𝕜 := ℝ)).const_mul 2)
  norm_num at upper
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ by unfold corr q; positivity)) _ upper
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h := partialSq n (n - 1) hn
  rw [tel n (n - 1) le_rfl] at h
  have low := (q_bound (n - 1) hn).1
  have N : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  change corr n ≤ Real.sqrt (2 * (n : ℝ)⁻¹)
  apply Real.le_sqrt_of_sq_le
  unfold corr
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  have id : 2 * (n : ℝ)⁻¹ * (6 * n) ^ 2 = 72 * n := by
    field_simp
    ring
  rw [id]
  nlinarith only [h, mul_nonneg N.le low, N.le]

private lemma sandwich {n} {x y : V n} (ne : x ≠ y) (hn : 2 ≤ n) (P : ℕ → Prop) :
    0 ≤ probability (fun f ↦ P (span f x y) ∧ meet f x y) - 2 / 3 * probability (fun f ↦
        P (span f x y)) ∧ probability (fun f ↦ P (span f x y) ∧ meet f x y) - 2 / 3 *
        probability (fun f ↦ P (span f x y)) ≤ corr n := by
  classical
  rw [joint ne hn, add_sub_cancel_left]
  constructor
  · apply sum_nonneg
    intro j _
    split_ifs <;> first | exact le_rfl | unfold delta term
    positivity
  · rw [corr, ← delta_sum hn]
    apply sum_le_sum
    intro j _
    split_ifs
    · exact le_rfl
    · unfold delta term
      positivity

private def hazard (n t : ℕ) := (t : ℝ) * (t + 3) / (2 * n)

private def stepRate (n j : ℕ) : ℝ := (j + 2 : ℝ) / n

private lemma hazard_sum (n t : ℕ) : (∑ j ∈ range t, stepRate n j) = hazard n t := by
  have s (t : ℕ) : 2 * (∑ j ∈ range t, (j + 2 : ℝ)) = t * (t + 3) := by
    induction t with
    | zero =>
      simp
    | succ j ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  unfold stepRate hazard
  rw [← sum_div, show (∑ j ∈ range t, (j + 2 : ℝ)) = (t : ℝ) * (t + 3) / 2 by linarith only [s t]]
  ring

private lemma q_prod {n t} (fit : t ≤ n - 1) : q n t = ∏ j ∈ range t, (1 - stepRate n j) := by
  induction t with
  | zero =>
    simp [q]
  | succ t ih =>
    rw [q_step (by omega : t + 2 ≤ n), ih (by omega), prod_range_succ]
    rfl

-- The cumulative hazard is the sum of the individual birthday hazards. When their
-- maximum is small, the Taylor remainder is bounded by twice that maximum times the sum.
private lemma log_error {n t : ℕ} (hn : 2 ≤ n) (fit : t ≤ n - 1) (small : (t + 2 : ℝ) / n ≤ 1 / 2) :
    |Real.log (q n t) + hazard n t| ≤ 2 * ((t + 2 : ℝ) / n) * hazard n t := by
  let v := (t + 2 : ℝ) / n
  have frac (j : ℕ) (h : j ∈ range t) : 0 ≤ stepRate n j ∧ stepRate n j ≤ v := by
    refine ⟨by unfold stepRate; positivity, ?_⟩
    unfold stepRate v
    gcongr
    exact_mod_cast (mem_range.mp h).le
  have pos (j : ℕ) (h : j ∈ range t) : 0 < 1 - stepRate n j := by
    have b := (frac j h).2
    change v ≤ 1 / 2 at small
    linarith
  rw [q_prod fit, Real.log_prod (fun j hj ↦ (pos j hj).ne'), ← hazard_sum, ← sum_add_distrib,
    mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j hj
  let u := stepRate n j
  obtain ⟨lo, up⟩ := frac j hj
  change u ≤ v at up
  change 0 ≤ u at lo
  change v ≤ 1 / 2 at small
  have h := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_nonneg lo]; linarith) 1
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, abs_of_nonneg lo] at h
  change |Real.log (1 - u) + u| ≤ 2 * v * u
  rw [add_comm]
  apply h.trans
  apply (div_le_iff₀ (pos j hj)).mpr
  change u ^ 2 ≤ 2 * v * u * (1 - u)
  nlinarith only [mul_nonneg (sub_nonneg.mpr up) lo, mul_nonneg lo (mul_nonneg (lo.trans up)
      (show 0 ≤ 1 - 2 * u by linarith))]

private lemma window {N T : ℕ → ℕ} (large : Tendsto N atTop atTop) {x : ℝ} (scale : Tendsto (fun n ↦
    (T n : ℝ) / Real.sqrt (N n)) atTop (𝓝 x)) : Tendsto (fun n ↦ tail (N n) (T n)) atTop (𝓝 ((1 +
    x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)))) ∧ ∀ᶠ n in atTop, T n ≤ N n - 1 := by
  have nt : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp large
  have rt := Real.tendsto_sqrt_atTop.comp nt
  have inv : Tendsto (fun n ↦ (Real.sqrt (N n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp rt
  have shift (a : ℝ) : Tendsto (fun n ↦ ((T n : ℝ) + a) / Real.sqrt (N n)) atTop (𝓝 x) := by
    have h := scale.add (inv.const_mul a)
    norm_num at h
    apply h.congr'
    filter_upwards with n
    ring
  have h0 : Tendsto (fun n ↦ (T n + 2 : ℝ) / N n) atTop (𝓝 0) := by
    have h := (shift 2).mul inv
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards with n
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg _),
      div_eq_mul_inv]
  have haz : Tendsto (fun n ↦ hazard (N n) (T n)) atTop (𝓝 (x ^ 2 / 2)) := by
    have h := (scale.mul (shift 3)).div_const 2
    rw [← sq] at h
    apply h.congr'
    filter_upwards with n
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    unfold hazard
    ring
  have ev : ∀ᶠ n in atTop, 2 ≤ N n ∧ T n ≤ N n - 2 ∧ (T n + 2 : ℝ) / N n ≤ 1 / 2 := by
    filter_upwards [large.eventually_ge_atTop 2, h0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 /
        2)] with n hn h
    have Np : 0 < (N n : ℝ) := by
      exact_mod_cast (show 0 < N n by omega)
    refine ⟨hn, ?_, h.le⟩
    have e := (div_lt_iff₀ Np).mp h
    have a : (T n : ℝ) + 2 ≤ N n := by
      linarith
    have b : T n + 2 ≤ N n := by
      exact_mod_cast a
    omega
  refine ⟨?_, ev.mono (fun n h ↦ by omega)⟩
  have err : Tendsto (fun n ↦ Real.log (q (N n) (T n)) + hazard (N n) (T n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have up := (h0.const_mul 2).mul haz
    rw [mul_zero, zero_mul] at up
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ up
    filter_upwards [ev] with n hn
    exact log_error hn.1 (by omega) hn.2.2
  have h := err.sub haz
  rw [zero_sub] at h
  have qlim := (Real.continuous_exp.tendsto _).comp h
  have both := ((tendsto_const_nhds (x := (1 : ℝ))).add haz).mul qlim
  apply both.congr'
  filter_upwards [ev] with n hn
  have qp : 0 < q (N n) (T n) := by
    unfold q
    have p := (Nat.descFactorial_pos (n := N n - 2) (k := T n)).mpr hn.2.1
    have Np : 0 < N n := by
      omega
    positivity
  change (1 + hazard _ _) * Real.exp ((Real.log _ + _) - _) = _
  rw [add_sub_cancel_right, Real.exp_log qp]
  unfold tail hazard
  ring

private lemma span_ge {n} (f : V n → V n) {x y : V n} (ne : x ≠ y) : 2 ≤ span f x y := by
  have s : ({x, y} : Finset (V n)) ⊆ orbit f x ∪ orbit f y := by
    apply insert_subset
    · exact mem_union_left _ ((mem_orbit ..).mpr ⟨0, rfl⟩)
    · exact singleton_subset_iff.mpr (mem_union_right _ ((mem_orbit ..).mpr ⟨0, rfl⟩))
  simpa [span, card_pair ne] using card_le_card s

/-- **Meeting probability as a birthday correction.** With $(n)_k$ the falling
factorial, the excess over $2/3$ is $\sum_{k=2}^n (n)_k/n^k$ divided by $6(n-1)$.

Source: derived here for the [§21.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=492)
of Frieze–Karoński. -/
public theorem birthday_correction {n} {x y : Fin n} (ne : x ≠ y) (hn : 2 ≤ n) :
    probability (fun f ↦ meet f x y) = 2 / 3 +
      (∑ j ∈ range (n - 1), (n.descFactorial (j + 2) : ℝ) / (n : ℝ) ^ (j + 2)) /
        (6 * (n - 1 : ℝ)) := by
  rw [meeting_probability ne hn]
  congr 1
  rw [sum_div, sum_div]
  apply sum_congr rfl
  intro j _
  have falling : n.descFactorial (j + 2) = n * (n - 1) * (n - 2).descFactorial j := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    simp
    ring
  rw [falling, pow_add]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  have nz : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have N : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]

/-- **The two marked labels share a weak component with limiting probability two thirds.**
The statement holds for any choice of distinct labels at each sample size.

Source: derived here for the uniform model of Frieze–Karoński,
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
public theorem meeting_limit (x y : (n : ℕ) → Fin (n + 2)) (ne : ∀ n, x n ≠ y n) :
    Tendsto (fun n ↦ probability (fun f ↦ meet f (x n) (y n))) atTop (𝓝 (2 / 3 : ℝ)) := by
  have top : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop := tendsto_add_atTop_nat 2
  have z := (tendsto_const_nhds (x := (2 / 3 : ℝ))).add (corr_limit.comp top)
  rw [add_zero] at z
  apply z.congr'
  filter_upwards with n
  exact (meeting_probability (ne n) (by omega)).symm

/-- **Joint limit of span and intersection.** For every $s\ge0$ the scaled span
has chi-four survival $(1+s²/2)\exp(-s²/2)$. Its joint survival with meeting has
limiting factor $2/3$; with disjoint orbits the factor is $1/3$. Independence
is asymptotic, whereas the exact conditional law still depends on the span.

Source: the joint limit is derived here for the mapping model in Frieze–Karoński,
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
public theorem joint_window (x y : (n : ℕ) → Fin (n + 2)) (ne : ∀ n, x n ≠ y n)
    (s : ℝ) (hs : 0 ≤ s) :
    let large := fun (n : ℕ) (f : Fin (n + 2) → Fin (n + 2)) ↦
      s * Real.sqrt (n + 2 : ℝ) ≤ span f (x n) (y n)
    let S := (1 + s ^ 2 / 2) * Real.exp (-(s ^ 2 / 2))
    Tendsto (fun n ↦ probability (large n)) atTop (𝓝 S) ∧
      Tendsto (fun n ↦ probability (fun f ↦ large n f ∧ meet f (x n) (y n)))
        atTop (𝓝 (2 / 3 * S)) ∧
      Tendsto (fun n ↦ probability (fun f ↦ large n f ∧ ¬ meet f (x n) (y n)))
        atTop (𝓝 (1 / 3 * S)) := by
  classical
  intro large S
  let N (n : ℕ) := n + 2
  let T (n : ℕ) := ⌈s * Real.sqrt (N n : ℝ)⌉₊ - 2
  have nt : Tendsto N atTop atTop := tendsto_add_atTop_nat 2
  have rt := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp nt)
  have inv : Tendsto (fun n ↦ (Real.sqrt (N n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp rt
  have lo := (tendsto_const_nhds (x := s)).sub (inv.const_mul 2)
  have up := (tendsto_const_nhds (x := s)).add inv
  norm_num at lo up
  have scale : Tendsto (fun n ↦ (T n : ℝ) / Real.sqrt (N n)) atTop (𝓝 s) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up _ _ <;> filter_upwards with n
    · have pos : 0 < Real.sqrt (N n : ℝ) := by
        dsimp [N]
        positivity
      apply (le_div_iff₀ pos).mpr
      have a := Nat.le_ceil (s * Real.sqrt (N n : ℝ))
      have b : ⌈s * Real.sqrt (N n : ℝ)⌉₊ ≤ T n + 2 := by
        dsimp [T]
        omega
      have c := (Nat.cast_le (α := ℝ)).mpr b
      push_cast at c
      field_simp
      linarith
    · have pos : 0 < Real.sqrt (N n : ℝ) := by
        dsimp [N]
        positivity
      apply (div_le_iff₀ pos).mpr
      have a := Nat.ceil_lt_add_one (mul_nonneg hs pos.le)
      have b : T n≤⌈s * Real.sqrt (N n : ℝ)⌉₊ := Nat.sub_le ..
      have c := (Nat.cast_le (α := ℝ)).mpr b
      field_simp
      linarith
  obtain ⟨limit, fit⟩ := window nt scale
  have ev (n : ℕ) (f : V (n + 2) → V (n + 2)) : large n f ↔ T n + 2 ≤ span f (x n) (y n) := by
    have h := span_ge f (ne n)
    change s * Real.sqrt (n + 2 : ℝ) ≤ _ ↔ _
    rw [← Nat.ceil_le]
    dsimp [T, N]
    push_cast
    omega
  have hS : Tendsto (fun n ↦ probability (large n)) atTop (𝓝 S) := by
    apply limit.congr'
    filter_upwards [fit] with n hn
    rw [congrP (ev n), span_tail (ne n) (by omega) (by omega) (by dsimp [N] at hn; omega)]
    unfold tail q N
    push_cast
    simp
    ring_nf
    simp
  let J (n) := probability (fun f ↦ large n f ∧ meet f (x n) (y n))
  let D (n) := J n - 2 / 3 * probability (large n)
  have bounds (n) : 0 ≤ D n ∧ D n ≤ corr (N n) :=
      sandwich (ne n) (by omega) (fun k ↦ s * Real.sqrt (n + 2 : ℝ) ≤ (k : ℝ))
  have dz := squeeze_zero (fun n ↦ (bounds n).1) (fun n ↦ (bounds n).2) (corr_limit.comp nt)
  have jlim := dz.add (hS.const_mul (2 / 3 : ℝ))
  rw [zero_add] at jlim
  have jm : Tendsto J atTop (𝓝 (2 / 3 * S)) := by
    apply jlim.congr'
    filter_upwards with n
    exact sub_add_cancel ..
  refine ⟨hS, jm, ?_⟩
  have dlim := hS.sub jm
  rw [show S - 2 / 3 * S = 1 / 3 * S by ring] at dlim
  apply dlim.congr'
  filter_upwards with n
  have part := addP (large n) (fun f ↦ meet f (x n) (y n))
  unfold J
  linarith only [part]

/-- **Counts of actual endofunctions.** Multiplying a uniform probability by $n^n$
recovers the cardinality of its event on the finite map space.

Source: the uniform mapping model of Frieze–Karoński,
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
public theorem event_count {n : ℕ} (hn : 0 < n) (P : (Fin n → Fin n) → Prop) :
    (Nat.card {f : Fin n → Fin n // P f} : ℝ) = probability P * (n : ℝ) ^ n := by
  rw [probability_eq]
  field_simp

/-- **Support of the span.** At least the two distinct seeds are present, and the union
cannot contain more than the $n$ labels on which the map acts.

Source: derived here for Frieze–Karoński
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
public theorem span_support {n} (f : Fin n → Fin n) {x y : Fin n} (ne : x ≠ y) :
    2 ≤ span f x y ∧ span f x y ≤ n := by
  exact ⟨span_ge f ne, by simpa [span] using card_le_univ (orbit f x ∪ orbit f y)⟩

/-- **The two joint atoms at a fixed span.** The two coefficients distinguish the
intersecting and disjoint terminal choices for the same ordered labels. The formula
also includes the case in which there are no unused labels.

Source: derived here for Frieze–Karoński
[§21.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=492). -/
public theorem joint_atoms {n k : ℕ} {x y : Fin n} (ne : x ≠ y) (hk : 2 ≤ k) (kn : k ≤ n) :
    let w := ((n - 2).descFactorial (k - 2) : ℝ) * k * (k - 1 : ℝ) / (6 * (n : ℝ) ^ k)
    probability (fun f ↦ span f x y = k ∧ meet f x y) = w * (2 * k + 5) ∧
      probability (fun f ↦ span f x y = k ∧ ¬ meet f x y) = w * (k + 1) := by
  intro w
  have ⟨a, b⟩ := atoms ne hk kn
  have p := addP (fun f ↦ span f x y = k) (fun f ↦ meet f x y)
  rw [a, b] at p
  rw [eq_sub_of_add_eq p.symm, b]
  unfold mass dis term w
  rw [Nat.sub_add_cancel hk]
  push_cast [Nat.cast_sub hk]
  constructor <;> ring

end MathlibExt.Probability.RandomMappingTwoOrbits
