/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The theorem statement and its documentation are adapted from
`LeanEval.GroupTheory.NovikovUnsolvable` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e).
Copyright 2026 Lean FRO, LLC.
Author (benchmark submitter): Kim Morrison.
This version uses the shared word problem definition and supplies a proof.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Computability.PartrecCode
public import MathlibExt.GroupTheory.WordProblemSolvableShared
import MathlibExt.Computability.TuringMachine.Recursive.Halts
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# The Novikov–Boone theorem

`novikov_unsolvable` proves that some finite group presentation has an undecidable word
problem. We reduce halting for a fixed machine with finitely many stacks to the identity
test for a computable family of commutator words.

## Proof

Encode each stack as a natural number with the top symbol in the units place. Pushing a
symbol acts on one coordinate by `x ↦ b * x + d`. Using rational coordinates makes this
map invertible. A permutation group on points carrying a position, a predicate and a bit
lets us express the truth of a predicate at a position as commutation of two permutations.

Each finite part of the multiplication table of this group gives a finite presentation.
Projection to the permutation group rules out false positives. For the converse, we show
that all sufficiently large tables preserve the commutation test under each instruction,
uniformly in the stack contents. Finiteness of the control and alphabets gives a single
table for the whole machine. Induction backwards along a halting run proves that the
corresponding input word represents the identity in this presentation.
-/

open MathlibExt.GroupTheory.WordProblemSolvableShared
open MetaMathlibExt.TM2Recursive Turing Filter Equiv

namespace MathlibExt.GroupTheory.NovikovUnsolvableWanted
namespace GroupTheory
namespace NovikovUnsolvableProblem

noncomputable section

/- A finite part of the multiplication table gives a finite presentation.
The map back to the original group certifies all negative answers. -/
section Tables

variable {P : Type} [Group P]

private abbrev Index (P : Type) := Finset (P × P)

open scoped Classical in
private def alphabet (s : Index P) : Finset P :=
  insert 1 (s.image Prod.fst ∪ s.image Prod.snd ∪ s.image fun p => p.1 * p.2)

private abbrev rank (s : Index P) := Fintype.card (alphabet s)

private def letter (s : Index P) (x : P) : Fin (rank s) := by
  classical
  exact Fintype.equivFin (alphabet s)
    (if h : x ∈ alphabet s then ⟨x, h⟩ else ⟨1, by simp [alphabet]⟩)

private def relations (s : Index P) : Set (FreeGroup (Fin (rank s))) :=
  (fun p : P × P => FreeGroup.of (letter s p.1) * FreeGroup.of (letter s p.2) *
    (FreeGroup.of (letter s (p.1 * p.2)))⁻¹) '' (s : Set (P × P))

private abbrev G (s : Index P) := PresentedGroup (relations s)

private def gen (s : Index P) (x : P) : G s := PresentedGroup.of (letter s x)

private def project (s : Index P) : G s →* P := by
  classical
  let f : Fin (rank s) → P := fun i => ((Fintype.equivFin (alphabet s)).symm i).val
  have hf (x : P) (hx : x ∈ alphabet s) : f (letter s x) = x := by
    simp [f, letter, hx]
  refine PresentedGroup.toGroup (f := f) ?_
  rintro _ ⟨⟨x, y⟩, h, rfl⟩
  have hx : x ∈ alphabet s := by
    unfold alphabet
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩)))
  have hy : y ∈ alphabet s := by
    unfold alphabet
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩)))
  have hz : x * y ∈ alphabet s := by
    unfold alphabet
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(x, y), h, rfl⟩))
  simp [hf _ hx, hf _ hy, hf _ hz]

private theorem ev_project (x : P) : ∀ᶠ s in atTop, project s (gen s x) = x := by
  classical
  filter_upwards [eventually_ge_atTop ({(x, x)} : Index P)] with s hs
  have hx : x ∈ alphabet s := by
    unfold alphabet
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(x, x), hs (by simp), rfl⟩)))
  unfold gen project
  rw [PresentedGroup.toGroup.of]
  simp [letter, hx]

private theorem ev_mul (x y : P) :
    ∀ᶠ s in atTop, gen s (x * y) = gen s x * gen s y := by
  classical
  filter_upwards [eventually_ge_atTop ({(x, y)} : Index P)] with s hs
  have h := PresentedGroup.one_of_mem (rels := relations s)
    (Set.mem_image_of_mem _ (show (x, y) ∈ (s : Set (P × P)) from hs (by simp)))
  simp only [map_mul, map_inv, mul_inv_eq_one] at h
  exact h.symm

private theorem ev_comm {x y : P} (h : Commute x y) :
    ∀ᶠ s in atTop, Commute (gen s x) (gen s y) := by
  filter_upwards [ev_mul x y, ev_mul y x] with s ha hb
  exact ha.symm.trans ((congrArg (gen s) h.eq).trans hb)

end Tables

/- A point records a position, a predicate on positions and a bit. The observer
flips the bit exactly where the predicate fails. A transposition with a fixed
extra point commutes with the observer precisely when its point is fixed. -/
section Model

variable {K : Type}

private abbrev Pos (K : Type) := K → ℚ
private abbrev Color (K : Type) := Pos K → Prop
private abbrev Point (K : Type) := Pos K × Color K × Bool
private abbrev Model (K : Type) := Perm (Option (Point K))

open scoped Classical in
private def observer : Model K :=
  optionCongr (show Perm (Point K) from
    ⟨fun (x, F, b) => (x, F, if F x then b else !b),
     fun (x, F, b) => (x, F, if F x then b else !b),
     by rintro ⟨x, F, b⟩; dsimp; split <;> simp,
     by rintro ⟨x, F, b⟩; dsimp; split <;> simp⟩)

open scoped Classical in
private def mark (F : Color K) (x : Pos K) : Model K :=
  swap none (some (x, F, false))

private theorem observe (F : Color K) (x : Pos K) :
    Commute observer (mark F x) ↔ F x := by
  classical
  constructor
  · intro h
    have he := DFunLike.congr_fun h.eq none
    rw [Perm.mul_apply, Perm.mul_apply, mark, swap_apply_left] at he
    change some (x, F, if F x then false else !false) = swap _ _ none at he
    rw [swap_apply_left] at he
    by_contra hn
    simp [hn] at he
  · intro h
    have hf : observer (some (x, F, false)) = some (x, F, false) := by
      change some (x, F, if F x then false else !false) = _
      rw [ite_eq_left h]
    unfold Commute SemiconjBy mark
    rw [mul_swap_eq_swap_mul, hf]
    rfl

private theorem move_mark {F H : Color K} {x y : Pos K} (u : Model K)
    (h₀ : u none = none) (h : u (some (x, F, false)) = some (y, H, false)) :
    u * mark F x = mark H y * u := by
  classical
  unfold mark
  rw [mul_swap_eq_swap_mul, h₀, h]

private def axis [DecidableEq K] (i : K) (q : ℚ) : Pos K := fun j => if j = i then q else 0

private def translate (v : Pos K) : Model K :=
  optionCongr ((Equiv.addLeft v).prodCongr (Equiv.refl _))

private theorem tr_add (v w : Pos K) :
    translate (v + w) = translate v * translate w := by
  ext p : 1
  rcases p with _ | ⟨x, F, b⟩
  · rfl
  · change some (v + w + x, F, b) = some (v + (w + x), F, b)
    rw [add_assoc]

variable [DecidableEq K]

private def unitStep (i : K) := translate (axis i 1)

private theorem tr_pow (i : K) (n : ℕ) :
    translate (axis i n) = unitStep i ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext p : 1
    rcases p with _ | ⟨x, F, b⟩
    · rfl
    · change some (axis i (↑(0 : ℕ)) + x, F, b) = some (x, F, b)
      rw [Nat.cast_zero, show axis i 0 = 0 by ext; simp [axis], zero_add]
  | succ n ih =>
    have h : axis i (↑(n + 1 : ℕ)) = axis i n + axis i 1 := by
      ext j
      simp [axis]; split <;> simp
    rw [h, tr_add, ih, pow_succ]
    rfl

/- Swap two predicates on a region where they have the same truth values. -/
open scoped Classical in
private def exchange (D F H : Color K) : Model K :=
  let e : Point K → Point K := fun (x, A, b) =>
    (x, if D x then swap F H A else A, b)
  have h : Function.Involutive e := by
    rintro ⟨x, A, b⟩
    simp only [e]
    split <;> simp
  optionCongr (Function.Involutive.toPerm e h)

omit [DecidableEq K] in
private theorem exchange_comm {D F H : Color K} (h : ∀ x, D x → (F x ↔ H x)) :
    Commute (exchange D F H) observer := by
  classical
  unfold Commute SemiconjBy
  ext p : 1
  rcases p with _ | ⟨x, A, b⟩
  · rfl
  · let B := if D x then swap F H A else A
    have hb : B x = A x := by
      dsimp [B]
      rw [swap_apply_def]
      split
      · rename_i hd
        split
        · subst A; exact propext (h x hd).symm
        · split
          · subst A; exact propext (h x hd)
          · rfl
      · rfl
    change some (x, B, if A x then b else !b) = some (x, B, if B x then b else !b)
    simp only [hb]

private theorem exchange_step {D : Color K} (F H : Color K) (i : K)
    (h : ∀ x, D (axis i 1 + x) ↔ D x) :
    Commute (exchange D F H) (unitStep i) := by
  classical
  unfold Commute SemiconjBy
  ext p : 1
  rcases p with _ | ⟨x, A, b⟩
  · rfl
  · change some (axis i 1 + x, if D (axis i 1 + x) then swap F H A else A, b) =
      some (axis i 1 + x, if D x then swap F H A else A, b)
    simp only [h]

omit [DecidableEq K] in
private theorem exchange_mark {D : Color K} (F H : Color K) (hd : D 0) :
    exchange D F H * mark F 0 = mark H 0 * exchange D F H := by
  classical
  apply move_mark _ rfl
  change some ((0 : Pos K), if D 0 then swap F H F else F, false) = _
  rw [ite_eq_left hd, swap_apply_left]

end Model

section Affine

variable {K : Type} [DecidableEq K]

private def stretch (k : K) (b d : ℕ) (hb : b ≠ 0) : Perm (Pos K) where
  toFun x i := if i = k then b * x i + d else x i
  invFun x i := if i = k then (x i - d) / b else x i
  left_inv x := by
    ext i
    have h : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    by_cases hi : i = k <;> simp [hi]
    field_simp
  right_inv x := by
    ext i
    have h : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    by_cases hi : i = k <;> simp [hi]
    field_simp
    ring

private def reindex {I : Type} (e : Perm (Pos I)) : Model I :=
  optionCongr (show Perm (Point I) from
    ⟨fun (x, A, b) => (e x, A ∘ e.symm, b),
     fun (x, A, b) => (e.symm x, A ∘ e, b),
     by rintro ⟨x, A, b⟩; simp [Function.comp_def],
     by rintro ⟨x, A, b⟩; simp [Function.comp_def]⟩)

omit [DecidableEq K] in
private theorem reindex_comm (e : Perm (Pos K)) : Commute (reindex e) observer := by
  classical
  unfold Commute SemiconjBy
  ext p : 1
  rcases p with _ | ⟨x, A, b⟩
  · rfl
  · change some (e x, A ∘ e.symm, if A x then b else !b) =
      some (e x, A ∘ e.symm, if A (e.symm (e x)) then b else !b)
    simp

private theorem reindex_step (k : K) (b d : ℕ) (hb : b ≠ 0) (i : K) :
    SemiconjBy (reindex (stretch k b d hb)) (unitStep i)
      (unitStep i ^ (if i = k then b else 1 : ℕ)) := by
  let e := stretch k b d hb
  rw [← tr_pow]
  unfold SemiconjBy
  ext p : 1
  rcases p with _ | ⟨x, A, c⟩
  · rfl
  · change some (e (axis i 1 + x), A ∘ e.symm, c) =
      some (axis i (↑(if i = k then b else 1 : ℕ)) + e x, A ∘ e.symm, c)
    congr 3
    ext j
    by_cases h : j = i
    · subst j
      by_cases h : i = k <;> simp [e, stretch, axis, h]
      ring
    · simp [e, stretch, axis, h]

private theorem tr_mark (k : K) (d : ℕ) (H : Color K) :
    mark H (axis k d) = MulAut.conj (unitStep k ^ d) (mark H 0) := by
  rw [← tr_pow, MulAut.conj_apply, eq_mul_inv_iff_mul_eq]
  symm
  apply move_mark _ rfl
  change some (axis k d + 0, H, false) = _
  rw [add_zero]

end Affine

section Tests

variable {P : Type} [Group P]

private theorem ev_pow (x : P) (n : ℕ) :
    ∀ᶠ s in atTop, gen s (x ^ n) = gen s x ^ n := by
  induction n with
  | zero =>
    filter_upwards [ev_mul (1 : P) 1] with s h
    rw [one_mul] at h
    rw [pow_zero, pow_zero]
    exact (mul_left_cancel (h.symm.trans (mul_one _).symm))
  | succ n ih =>
    filter_upwards [ih, ev_mul (x ^ n) x] with s h hm
    rw [pow_succ, hm, h, pow_succ]

private theorem ev_semi {u x y : P} (h : SemiconjBy u x y) :
    ∀ᶠ s in atTop, SemiconjBy (gen s u) (gen s x) (gen s y) := by
  filter_upwards [ev_mul u x, ev_mul y u] with s ha hb
  exact ha.symm.trans ((congrArg (gen s) h.eq).trans hb)

private theorem ev_conj (x y : P) :
    ∀ᶠ s in atTop, gen s (MulAut.conj x y) = MulAut.conj (gen s x) (gen s y) := by
  have h : SemiconjBy x y (MulAut.conj x y) := by
    rw [SemiconjBy, MulAut.conj_apply, inv_mul_cancel_right]
  filter_upwards [ev_semi h] with s hs
  exact eq_mul_inv_iff_mul_eq.mpr hs.eq.symm

variable {K : Type}

private def walk (a : K → P) (x : K → ℕ) (l : List K) :=
  (l.map fun i => a i ^ x i).prod

private theorem walk_semi {u : P} {a : K → P} (x m : K → ℕ) (l : List K)
    (h : ∀ i, x i ≠ 0 → SemiconjBy u (a i) (a i ^ m i)) :
    SemiconjBy u (walk a x l) (walk a (fun i => m i * x i) l) := by
  induction l with
  | nil => simp [walk, SemiconjBy]
  | cons i l ih =>
    simp only [walk, List.map_cons, List.prod_cons]
    refine SemiconjBy.mul_right ?_ ih
    by_cases hi : x i = 0
    · simp [hi, SemiconjBy]
    rw [pow_mul]
    exact (h i hi).pow_right _

private theorem walk_add [DecidableEq K] {a : K → P} (x : K → ℕ) (l : List K)
    (k : K) (d : ℕ) (hn : l.Nodup) (hk : k ∈ l) (hc : ∀ i, Commute (a k) (a i)) :
    walk a (fun i => x i + if i = k then d else 0) l = walk a x l * a k ^ d := by
  induction l with
  | nil => simp at hk
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    simp only [walk, List.map_cons, List.prod_cons, mul_assoc]
    by_cases he : i = k
    · subst i
      have heq : l.map (fun i => a i ^ (x i + if i = k then d else 0)) =
          l.map (fun i => a i ^ x i) := by
        refine List.map_congr_left fun j hj => ?_
        have hjk : j ≠ k := by rintro rfl; contradiction
        simp [hjk]
      rw [heq, ite_eq_left rfl, pow_add, mul_assoc]
      congr 1
      exact (Commute.list_prod_right _ _ (by
        intro y hy
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        exact ((hc j).pow_left d).pow_right _)).eq
    · simp only [ite_eq_right he, add_zero]
      exact congrArg (_ * ·) (ih hl ((List.mem_cons.mp hk).resolve_left (Ne.symm he)))

private theorem comm_transfer {u v a b : P} (hc : Commute u v) (h : SemiconjBy u a b) :
    Commute v a ↔ Commute v b := by
  have hu : MulAut.conj u v = v := mul_inv_eq_iff_eq_mul.mpr hc.eq
  have ha : MulAut.conj u a = b := mul_inv_eq_iff_eq_mul.mpr h.eq
  rw [← hu, ← ha]
  constructor
  · intro H
    have := H.map (MulAut.conj u)
    rwa [hu] at this
  · intro H
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul] at H
    rw [hu]
    exact (MulAut.conj u).injective H

variable [DecidableEq K] [Fintype K]

private abbrev Table (K : Type) := Index (Model K)

private def steps (s : Table K) (i : K) := gen s (unitStep i)

private def test (s : Table K) (F : Color K) (x : K → ℕ) : Prop :=
  Commute (gen s observer)
    (MulAut.conj (walk (steps s) x Finset.univ.toList) (gen s (mark F 0)))

private theorem test_zero (s : Table K) (F : Color K) :
    test s F 0 ↔ Commute (gen s observer) (gen s (mark F 0)) := by
  simp [test, walk]

/- Only the translation steps used to reach the position must preserve the region D.
This permits exchanging predicates on a coordinate hyperplane when a stack is empty. -/
private theorem ev_exchange {D F H : Color K} (hd : D 0)
    (h : ∀ x, D x → (F x ↔ H x)) :
    ∀ᶠ s : Table K in atTop, ∀ x : K → ℕ,
      (∀ i, x i ≠ 0 → ∀ y, D (axis i 1 + y) ↔ D y) → (test s F x ↔ test s H x) := by
  let u := exchange D F H
  have he : ∀ᶠ s : Table K in atTop, ∀ i,
      (∀ y, D (axis i 1 + y) ↔ D y) → Commute (gen s u) (steps s i) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : ∀ y, D (axis i 1 + y) ↔ D y
    · exact (ev_comm (exchange_step F H i hi)).mono fun _ hc _ => hc
    exact Eventually.of_forall fun _ hf => (hi hf).elim
  filter_upwards [he, ev_comm (exchange_comm h), ev_semi (exchange_mark F H hd)]
    with s hs hc hm
  intro x hx
  have hw := walk_semi (a := steps s) (u := gen s u) x (fun _ => 1) Finset.univ.toList
    (fun i hi => by rw [pow_one]; exact hs i (hx i hi))
  simp only [one_mul] at hw
  apply comm_transfer hc
  rw [MulAut.conj_apply, MulAut.conj_apply]
  exact (hw.mul_right hm).mul_right hw.inv_right

private theorem ev_stretch (k : K) (b d : ℕ) (hb : b ≠ 0) (H : Color K) :
    ∀ᶠ s : Table K in atTop, ∀ x : K → ℕ,
      test s (H ∘ stretch k b d hb) x ↔ test s H (Function.update x k (b * x k + d)) := by
  let e := stretch k b d hb
  let u := reindex e
  let m (i : K) := if i = k then b else 1
  have hs : ∀ᶠ s : Table K in atTop, ∀ i,
      SemiconjBy (gen s u) (steps s i) (steps s i ^ m i) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [ev_semi (reindex_step k b d hb i), ev_pow (unitStep i) (m i)]
      with s h hp
    unfold steps
    rwa [← hp]
  have ht : ∀ᶠ s : Table K in atTop, ∀ i, Commute (steps s k) (steps s i) := by
    apply eventually_all.mpr
    intro i
    apply ev_comm
    unfold Commute SemiconjBy unitStep
    rw [← tr_add, ← tr_add, add_comm]
  have hm : SemiconjBy u (mark (H ∘ e) 0) (mark H (axis k d)) := by
    apply move_mark _ rfl
    change some (e 0, (H ∘ e) ∘ e.symm, false) = _
    have hz : e 0 = axis k d := by ext i; simp [e, stretch, axis]
    simp [hz, Function.comp_def]
  filter_upwards [hs, ht, ev_comm (reindex_comm e), ev_semi hm,
    ev_conj (unitStep k ^ d) (mark H 0), ev_pow (unitStep k) d] with s h ht hc hy hp hd
  rw [tr_mark, hp, hd] at hy
  intro x
  have hw := walk_semi x m Finset.univ.toList (fun i _ => h i)
  have he : Function.update x k (b * x k + d) =
      fun i => m i * x i + if i = k then d else 0 := by
    ext i
    by_cases hi : i = k <;> simp [hi, m]
  unfold test
  rw [he, walk_add _ _ k d Finset.univ.nodup_toList (by simp) ht, map_mul, MulAut.mul_apply]
  apply comm_transfer hc
  simp only [MulAut.conj_apply] at hy ⊢
  exact (hw.mul_right hy).mul_right hw.inv_right

private theorem ev_line (F : Color K) (k : K) :
    ∀ᶠ s : Table K in atTop, ∀ n : ℕ,
      test s F (Function.update 0 k n) ↔
        Commute (gen s observer) (MulAut.conj (steps s k ^ n) (gen s (mark F 0))) := by
  have ht : ∀ᶠ s : Table K in atTop, ∀ i, Commute (steps s k) (steps s i) := by
    apply eventually_all.mpr
    intro i
    apply ev_comm
    unfold Commute SemiconjBy unitStep
    rw [← tr_add, ← tr_add, add_comm]
  filter_upwards [ht] with s h n
  have he : Function.update (0 : K → ℕ) k n =
      fun i => (0 : K → ℕ) i + if i = k then n else 0 := by
    ext i
    by_cases hi : i = k <;> simp [hi]
  unfold test
  rw [he, walk_add _ _ k n Finset.univ.nodup_toList (by simp) h]
  simp [walk]

private theorem ev_sound (F : Color K) (k : K) :
    ∀ᶠ s : Table K in atTop, ∀ n : ℕ, test s F (Function.update 0 k n) → F (axis k n) := by
  filter_upwards [ev_line F k, ev_project observer, ev_project (unitStep k),
    ev_project (mark F 0)] with s h ho hk hf n ht
  have hh := ((h n).mp ht).map (project s)
  rw [steps, MulAut.conj_apply, map_mul, map_mul, map_inv, map_pow, hk, ho, hf] at hh
  rw [← observe F (axis k n), tr_mark]
  exact hh

end Tests

section Digits

variable {A : Type} [Finite A]

private def base (A : Type) [Finite A] := @Fintype.card A (Fintype.ofFinite A) + 1
private def digit (a : A) : ℕ := (@Fintype.equivFin A (Fintype.ofFinite A) a).val + 1

private def number (l : List A) : ℕ :=
  l.foldr (fun a n => base A * n + digit a) 0

private theorem digit_bounds (a : A) : 0 < digit a ∧ digit a < base A := by
  exact ⟨Nat.succ_pos _, Nat.succ_lt_succ (@Fintype.equivFin A (Fintype.ofFinite A) a).isLt⟩

private theorem number_cons (a : A) (l : List A) :
    number (a :: l) = base A * number l + digit a := rfl

private theorem number_zero (l : List A) : number l = 0 ↔ l = [] := by
  cases l with
  | nil => simp [number]
  | cons a l =>
    have := (digit_bounds a).1
    rw [number_cons]
    simp only [List.cons_ne_nil, iff_false]
    omega

private theorem digit_mod (a : A) (z : ℤ) :
    ((base A : ℤ) * z + digit a) % base A = digit a := by
  rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega)]
  exact_mod_cast (digit_bounds a).2

private theorem number_preimage (a : A) (l : List A) (z : ℤ)
    (h : (number l : ℚ) = base A * (z : ℚ) + digit a) :
    ∃ t, l = a :: t ∧ (number t : ℚ) = z := by
  have he : (number l : ℤ) = base A * z + digit a := by exact_mod_cast h
  have hd := digit_mod a z
  rw [← he] at hd
  cases l with
  | nil =>
    change (↑(0 : ℕ) : ℤ) % base A = digit a at hd
    simp at hd
    have := (digit_bounds a).1
    omega
  | cons c t =>
    rw [number_cons, Nat.cast_add, Nat.cast_mul, digit_mod] at hd
    have hac : c = a := (@Fintype.equivFin A (Fintype.ofFinite A)).injective (Fin.ext (Nat.succ.inj
      (show digit c = digit a by exact_mod_cast hd)))
    subst c
    refine ⟨t, rfl, ?_⟩
    rw [number_cons, Nat.cast_add, Nat.cast_mul] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) : (base A : ℚ) ≠ 0)
      (add_right_cancel h)

private theorem number_inj : Function.Injective (number (A := A)) := by
  intro l r h
  induction l generalizing r with
  | nil => exact ((number_zero r).mp h.symm).symm
  | cons a t ih =>
    obtain ⟨u, rfl, hu⟩ := number_preimage a r (number t) (by rw [← h, number_cons]; push_cast; rfl)
    rw [ih (show number t = number u by exact_mod_cast hu.symm)]

end Digits

section Stacks

variable {K : Type} {Γ : K → Type} [∀ k, Finite (Γ k)]

private abbrev Stacks {I : Type} (B : I → Type) := ∀ i, List (B i)

private def nums (S : Stacks Γ) : K → ℕ := fun i => number (S i)
private def pos (S : Stacks Γ) : Pos K := fun i => nums S i

private def paint (p : Stacks Γ → Prop) : Color K :=
  fun x => ∃ S, pos S = x ∧ p S

private theorem paint_pos (p : Stacks Γ → Prop) (S : Stacks Γ) :
    paint p (pos S) ↔ p S := by
  refine ⟨?_, fun hp => ⟨S, rfl, hp⟩⟩
  rintro ⟨T, he, hp⟩
  have ht : T = S := by
    funext i
    apply number_inj
    exact_mod_cast (show (number (T i) : ℚ) = number (S i) from congrFun he i)
  rwa [ht] at hp

variable [DecidableEq K]

private def push (k : K) (a : Γ k) (S : Stacks Γ) : Stacks Γ :=
  Function.update S k (a :: S k)

private theorem nums_push (k : K) (a : Γ k) (S : Stacks Γ) :
    nums (push k a S) = Function.update (nums S) k (base (Γ k) * nums S k + digit a) := by
  ext i
  by_cases hi : i = k
  · subst i; simp [nums, push, number_cons]
  · simp [hi, nums, push]

private theorem base_ne (A : Type) [Finite A] : base A ≠ 0 := Nat.succ_ne_zero _

private def affine (k : K) (a : Γ k) :=
  stretch k (base (Γ k)) (digit a) (base_ne _)

private theorem pos_push (k : K) (a : Γ k) (S : Stacks Γ) :
    pos (push k a S) = affine k a (pos S) := by
  ext i
  by_cases hi : i = k <;> simp [hi, pos, nums_push, affine, stretch]

/- Pulling back an encoded predicate along the affine map works on the integer lattice.
Integrality ensures that the last digit really is the pushed symbol. -/
private theorem paint_push (k : K) (a : Γ k) (p : Stacks Γ → Prop)
    (x : Pos K) (hx : ∃ z : ℤ, x k = z) :
    paint (fun S => p (push k a S)) x ↔ paint p (affine k a x) := by
  constructor
  · rintro ⟨S, rfl, hp⟩
    exact ⟨_, pos_push k a S, hp⟩
  · rintro ⟨T, he, hp⟩
    obtain ⟨z, hz⟩ := hx
    have ht := congrFun he k
    simp only [affine, stretch, Equiv.coe_fn_mk, hz] at ht
    obtain ⟨t, ht, -⟩ := number_preimage a (T k) z ht
    let S := Function.update T k t
    have hs : push k a S = T := by
      simp [push, S, ← ht]
    refine ⟨S, (affine k a).injective ?_, by change p (push k a S); rwa [hs]⟩
    rw [← pos_push, hs, he]

variable [Fintype K]

private def accepts (s : Table K) (p : Stacks Γ → Prop) (S : Stacks Γ) : Prop :=
  test s (paint p) (nums S)

private theorem ev_push (k : K) (a : Γ k) (p : Stacks Γ → Prop) :
    ∀ᶠ s : Table K in atTop, ∀ S, accepts s (fun T => p (push k a T)) S ↔
      accepts s p (push k a S) := by
  let D : Color K := fun x => ∃ z : ℤ, x k = z
  have hd : D 0 := ⟨0, by simp⟩
  have he := ev_exchange (F := paint (fun T => p (push k a T)))
    (H := paint p ∘ affine k a) hd (paint_push k a p)
  filter_upwards [he, ev_stretch k (base (Γ k)) (digit a) (base_ne _) (paint p)]
    with s h ht S
  unfold accepts
  rw [nums_push, ← ht]
  apply h
  intro i _ y
  by_cases hi : k = i
  · simp only [D, Pi.add_apply, axis, ite_eq_left hi]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z - 1, by push_cast; rw [← hz]; ring⟩
    · rintro ⟨z, hz⟩
      exact ⟨1 + z, by simp [hz]⟩
  · simp [D, axis, hi]

private theorem ev_empty (k : K) (p q : Stacks Γ → Prop)
    (h : ∀ S, S k = [] → (p S ↔ q S)) :
    ∀ᶠ s : Table K in atTop, ∀ S, S k = [] → (accepts s p S ↔ accepts s q S) := by
  let D : Color K := fun x => x k = 0
  have he : ∀ x, D x → (paint p x ↔ paint q x) := by
    intro x hx
    unfold paint
    apply exists_congr
    intro S
    apply and_congr_right
    rintro rfl
    apply h
    apply (number_zero _).mp
    exact_mod_cast (show (number (S k) : ℚ) = 0 from hx)
  filter_upwards [ev_exchange (show D 0 from rfl) he] with s hs S hS
  apply hs
  intro i hi y
  have hk : k ≠ i := by
    rintro rfl
    exact hi ((number_zero _).mpr hS)
  simp [D, axis, hk]

private theorem ev_branch (k : K) (p q : Stacks Γ → Prop) (r : Γ k → Stacks Γ → Prop)
    (h₀ : ∀ S, S k = [] → (p S ↔ q S))
    (h : ∀ a S, p (push k a S) ↔ r a S) :
    ∀ᶠ s : Table K in atTop,
      (∀ S, S k = [] → (accepts s p S ↔ accepts s q S)) ∧
      (∀ a S, accepts s p (push k a S) ↔ accepts s (r a) S) := by
  apply (ev_empty k p q h₀).and
  apply eventually_all.mpr
  intro a
  have he : r a = fun S => p (push k a S) := funext fun S => propext (h a S).symm
  rw [he]
  exact (ev_push k a p).mono fun _ hs S => (hs S).symm

private theorem ev_true :
    ∀ᶠ s : Table K in atTop, ∀ S : Stacks Γ, accepts s (fun _ => True) S := by
  let p : Stacks Γ → Prop := fun _ => True
  have he : Commute observer (mark (paint p) 0) := (observe _ _).mpr
    ⟨fun _ => [], by ext; simp [pos, nums, number], trivial⟩
  have ht : ∀ᶠ s : Table K in atTop, ∀ k (a : Γ k) S,
      accepts s p S ↔ accepts s p (push k a S) :=
    eventually_all.mpr fun k => eventually_all.mpr fun a => ev_push k a p
  filter_upwards [ev_comm he, ht] with s hc hs
  suffices ∀ l : List K, ∀ S : Stacks Γ, (∀ k ∉ l, S k = []) → accepts s p S from
    fun S => this Finset.univ.toList S (by simp)
  intro l
  induction l with
  | nil =>
    intro S hS
    have hz : nums S = 0 := funext fun i => (number_zero _).mpr (hS i (by simp))
    unfold accepts
    rw [hz, test_zero]
    exact hc
  | cons k l ih =>
    intro S hS
    suffices ∀ t, accepts s p (Function.update S k t) from by simpa using this (S k)
    intro t
    induction t with
    | nil =>
      apply ih
      intro i hi
      by_cases h : i = k
      · subst i; simp
      · rw [Function.update_of_ne h]
        exact hS i (by simp [hi, h])
    | cons a t ht => simpa [push] using (hs k a _).mp ht

end Stacks

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/- A stack transformation can be followed inside a single finite presentation if
the test of the pulled-back predicate agrees with the test after the transformation.
All the bounds on the table are uniform in the contents of the stacks. -/
section Simulation

variable (tm : FinTM2) [∀ k, Finite (tm.Γ k)]

private def stops (c : tm.Cfg) : Prop := (StateTransition.eval tm.step c).Dom

private def cert (s : Table tm.K) (c : tm.Cfg) : Prop :=
  accepts s (fun T => stops tm ⟨c.l, c.var, T⟩) c.stk

private def tracks (F : Stacks tm.Γ → tm.Cfg) : Prop :=
  ∀ᶠ s : Table tm.K in atTop, ∀ S, accepts s (fun T => stops tm (F T)) S ↔ cert tm s (F S)

private theorem tracks_push {F : Stacks tm.Γ → tm.Cfg} (hf : tracks tm F)
    (k : tm.K) (a : tm.Γ k) : tracks tm (fun S => F (push k a S)) := by
  filter_upwards [hf, ev_push k a (fun T => stops tm (F T))] with s h hp S
  exact (hp S).trans (h _)

private theorem tracks_cases (k : tm.K) (F E : Stacks tm.Γ → tm.Cfg)
    (R : tm.Γ k → Stacks tm.Γ → tm.Cfg)
    (he : ∀ S, S k = [] → F S = E S) (hr : ∀ a S, F (push k a S) = R a S)
    (he' : tracks tm E) (hr' : ∀ a, tracks tm (R a)) : tracks tm F := by
  have hb := ev_branch k (fun S => stops tm (F S)) (fun S => stops tm (E S))
    (fun a S => stops tm (R a S)) (fun S h => by rw [he S h]) (fun a S => by rw [hr])
  filter_upwards [hb, he', eventually_all.mpr hr'] with s h hE hR S
  cases hk : S k with
  | nil => rw [he S hk]; exact (h.1 S hk).trans (hE S)
  | cons a l =>
    let T := Function.update S k l
    have ht : push k a T = S := by simp [push, T, ← hk]
    rw [← ht, hr]
    exact (h.2 a T).trans (hR a T)

private theorem tracks_stmt (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) :
    tracks tm (TM2.stepAux q v) := by
  induction q generalizing v with
  | push k f q ih => exact tracks_push tm (ih v) k (f v)
  | peek k f q ih =>
    refine tracks_cases tm k _ (TM2.stepAux q (f v none))
      (fun a S => TM2.stepAux q (f v (some a)) (push k a S)) ?_ ?_ (ih _) ?_
    · intro S h
      simp [TM2.stepAux, h]
      rfl
    · intro a S
      simp [TM2.stepAux, push]
      rfl
    · exact fun a => tracks_push tm (ih _) k a
  | pop k f q ih =>
    refine tracks_cases tm k _ (TM2.stepAux q (f v none))
      (fun a => TM2.stepAux q (f v (some a))) ?_ ?_ (ih _) (fun _ => ih _)
    · intro S h
      rw [TM2.stepAux, h, List.head?_nil, List.tail_nil, ← h, Function.update_eq_self]
    · intro a S
      simp [TM2.stepAux, push]
      rfl
  | load f q ih => exact ih (f v)
  | branch f q r hq hr =>
    cases h : f v
    · simpa only [TM2.stepAux, h, Bool.cond_false] using hr v
    · simpa only [TM2.stepAux, h, Bool.cond_true] using hq v
  | goto f => exact Eventually.of_forall fun _ _ => Iff.rfl
  | halt => exact Eventually.of_forall fun _ _ => Iff.rfl

omit [∀ k, Finite (tm.Γ k)] in
private theorem stops_step {c d : tm.Cfg} (h : tm.step c = some d) :
    stops tm c ↔ stops tm d := by
  simp only [stops, dom_eval_iff_exists_iterate]
  have it (n : ℕ) : (flip Bind.bind tm.step)^[n + 1] (some c) =
      (flip Bind.bind tm.step)^[n] (some d) := by
    rw [Function.iterate_succ_apply]
    exact congrArg _ h
  constructor
  · rintro ⟨_ | n, b, hb, hn⟩
    · obtain rfl := Option.some.inj hb
      rw [h] at hn
      contradiction
    · exact ⟨n, b, (it n).symm.trans hb, hn⟩
  · rintro ⟨n, b, hb, hn⟩
    exact ⟨n + 1, b, (it n).trans hb, hn⟩

/- First choose the finite relations for all labels and internal states. The induction
on a run therefore takes place in a fixed group, even for arbitrarily long runs. -/
private theorem ev_cert :
    ∀ᶠ s : Table tm.K in atTop, ∀ c, stops tm c → cert tm s c := by
  have hq : ∀ᶠ s : Table tm.K in atTop, ∀ (l : tm.Λ) (v : tm.σ) (S : Stacks tm.Γ),
      cert tm s ⟨some l, v, S⟩ ↔ cert tm s (TM2.stepAux (tm.m l) v S) := by
    apply eventually_all.mpr
    intro l
    apply eventually_all.mpr
    intro v
    have he : (fun T => stops tm ⟨some l, v, T⟩) =
        (fun T => stops tm (TM2.stepAux (tm.m l) v T)) :=
      funext fun _ => propext (stops_step tm rfl)
    filter_upwards [tracks_stmt tm (tm.m l) v] with s hs S
    change accepts s (fun T => stops tm ⟨some l, v, T⟩) S ↔ _
    rw [he]
    exact hs S
  filter_upwards [hq, ev_true (Γ := tm.Γ)] with s hs ht c hc
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hc
  obtain ⟨hr, hn⟩ := StateTransition.mem_eval.mp hb
  have endCert : cert tm s b := by
    obtain ⟨l, v, S⟩ := b
    obtain rfl : l = none := (step_eq_none_iff _).mp hn
    have he : (fun T => stops tm ⟨none, v, T⟩) = (fun _ => True) := by
      funext T
      apply propext
      refine iff_true_intro ?_
      exact dom_eval_iff_exists_iterate.mpr ⟨0, _, rfl, rfl⟩
    change accepts s (fun T => stops tm ⟨none, v, T⟩) S
    rw [he]
    exact ht S
  clear hn hb hc
  induction hr with
  | refl => exact endCert
  | @tail x y _ h ih =>
    apply ih
    obtain ⟨_ | l, v, S⟩ := x
    · cases h
    · obtain rfl : TM2.stepAux (tm.m l) v S = y := Option.some.inj h
      exact (hs l v S).mpr endCert

private def start (S : Stacks tm.Γ) : Prop :=
  stops tm ⟨some tm.main, tm.initialState, S⟩

/- At the initial configuration only one stack can be nonempty, so the conjugating
word reduces to a power of one generator. -/
private theorem ev_input :
    ∀ᶠ s : Table tm.K in atTop, ∀ w : List (tm.Γ tm.k₀),
      TM2HaltsOn tm w ↔ Commute (gen s observer)
        (MulAut.conj (steps s tm.k₀ ^ number w) (gen s (mark (paint (start tm)) 0))) := by
  let F := paint (start tm)
  filter_upwards [ev_cert tm, ev_sound F tm.k₀, ev_line F tm.k₀] with s hc hs hl w
  let S := (initList tm w).stk
  have hn : nums S = Function.update (0 : tm.K → ℕ) tm.k₀ (number w) := by
    funext i
    by_cases hi : i = tm.k₀
    · subst i; simp [nums, S, initList]
    · simp [nums, S, initList, hi, number]
  have hp : pos S = axis tm.k₀ (number w) := by
    funext i
    by_cases hi : i = tm.k₀ <;> simp [pos, hn, axis, hi]
  rw [← hl]
  constructor
  · intro h
    rw [← hn]
    exact hc (initList tm w) h
  · intro h
    have ht := hs (number w) h
    rw [← hp] at ht
    exact (paint_pos (start tm) S).mp ht

private theorem primrec_input (e : tm.Γ tm.k₀ ≃ Bool) :
    Primrec (fun n => number ((Computability.encodeNat n).map e.symm)) := by
  let digitOf (b : Bool) := digit (e.symm b)
  have hd : Primrec digitOf := Primrec.dom_finite _
  have h : Primrec (fun n => (Computability.encodeNat n).foldr
      (fun b m => base (tm.Γ tm.k₀) * m + digitOf b) 0) :=
    Primrec.list_foldr primrec_encodeNat (.const 0)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) (Primrec.snd.comp .snd))
        (hd.comp (Primrec.fst.comp .snd))).to₂
  apply h.of_eq
  intro n
  simp [number, List.foldr_map, digitOf]

end Simulation

section Words

variable {n : ℕ}

private def copies (a : Fin n) (m : ℕ) : Word n :=
  Nat.rec [] (fun _ w => (a, true) :: w) m

private theorem primrec_copies (a : Fin n) : Primrec (copies a) :=
  (Primrec.nat_rec (α := ℕ) (g := fun _ p => (a, true) :: p.2)
    (.const ([] : Word n)) (Primrec.list_cons.comp (.const _) (Primrec.snd.comp .snd)).to₂).comp
    Primrec.id Primrec.id

private theorem mk_copies (a : Fin n) (m : ℕ) :
    FreeGroup.mk (copies a m) = FreeGroup.of a ^ m := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    change FreeGroup.mk ([(a, true)] ++ copies a m) = _
    rw [← FreeGroup.mul_mk, FreeGroup.mk_eq_of, ih, pow_succ']

private theorem computable_commute {R : Set (FreeGroup (Fin n))}
    (hs : WordProblemSolvable (PresentedGroup.mk R)) (a b c : Fin n) :
    ComputablePred fun m : ℕ => Commute (PresentedGroup.of (rels := R) a)
      (MulAut.conj (PresentedGroup.of b ^ m) (PresentedGroup.of c)) := by
  let φ := PresentedGroup.mk R
  let A : Word n := [(a, true)]
  let C : Word n := [(c, true)]
  let B (m : ℕ) := copies b m ++ C ++ FreeGroup.invRev (copies b m)
  have inv {f : ℕ → Word n} (hf : Primrec f) :
      Primrec (fun m => FreeGroup.invRev (f m)) :=
    Primrec.list_reverse.comp (Primrec.list_map hf
      ((Primrec.dom_finite (fun p : Fin n × Bool => (p.1, !p.2))).comp Primrec.snd).to₂)
  have hB : Primrec B := Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_copies b) (.const C)) (inv (primrec_copies b))
  let word (m : ℕ) := (A ++ B m) ++ FreeGroup.invRev (B m ++ A)
  have hw : Primrec word := Primrec.list_append.comp (Primrec.list_append.comp (.const A) hB)
    (inv (Primrec.list_append.comp hB (.const A)))
  refine ComputablePred.computable_of_manyOneReducible ?_ hs
  refine ⟨word, hw.to_comp, fun m => ?_⟩
  change _ ↔ φ (FreeGroup.mk (word m)) = 1
  simp only [word, B, A, C, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_eq_of,
    mk_copies, map_mul, map_inv, map_pow φ, mul_inv_eq_one]
  rfl

end Words

private theorem reduction {p : ℕ → Prop} (hp : REPred p)
    (h : ∀ (n : ℕ) (R : Set (FreeGroup (Fin n))), R.Finite →
      WordProblemSolvable (PresentedGroup.mk R)) : ComputablePred p := by
  obtain ⟨tm, hΓ, e, he⟩ := exists_finite_tm2HaltsOn_iff_of_rePred hp
  obtain ⟨s, hs⟩ := (ev_input tm).exists
  have hw := h (rank s) (relations s) (s.finite_toSet.image _)
  have hc := computable_commute hw (letter s observer) (letter s (unitStep tm.k₀))
    (letter s (mark (paint (start tm)) 0))
  refine ComputablePred.computable_of_manyOneReducible ?_ hc
  exact ⟨_, (primrec_input tm e).to_comp, fun m => (he m).trans (hs _)⟩

end

-- The statement retains the original nested GroupTheory namespace.
set_option linter.dupNamespace false in
/-- **Novikov–Boone theorem (unsolvability of the word problem).** There exist a natural number
$n$ and a finite set $R$ of elements of the free group $F_n$ on generators $g_1, \dots, g_n$ such
that the word problem of the canonical surjection from $F_n$ onto the presented group
$\langle g_1, \dots, g_n \mid R \rangle$ is not solvable: no algorithm decides, for a word $w$ in
the $g_i$ and their inverses, whether $w$ represents the identity of
$\langle g_1, \dots, g_n \mid R \rangle$.

Source: P.S. Novikov, 'On the algorithmic unsolvability of the word problem in group theory', Trudy
Mat. Inst. Steklov. 44 (1955) 1–143 (Russian); W.W. Boone, 'The word problem', Ann. of Math. (2) 70
(1959) 207–265 (announced 1958). §122 in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `novikov_unsolvable`. -/
public theorem novikov_unsolvable :
    ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))),
      rels.Finite ∧ ¬ WordProblemSolvable (PresentedGroup.mk rels)
    := by
  by_contra! h
  have hp := (ComputablePred.halting_problem_re 0).comp
    (Primrec.ofNat Nat.Partrec.Code).to_comp
  have hc := reduction hp h
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_of_manyOneReducible ?_ hc
  exact ⟨Encodable.encode, Primrec.encode.to_comp, fun c => by simp⟩

end NovikovUnsolvableProblem
end GroupTheory
end MathlibExt.GroupTheory.NovikovUnsolvableWanted
