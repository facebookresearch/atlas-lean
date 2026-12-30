/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.WordRecursion
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.End

/-!
# The binary action

The group consists of permutations represented by words. We follow paths
by applying inverse permutations on the right. Thus a product is read from
left to right, and a section is indexed by its output in the left action.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

/-- The letter permutations defined simultaneously by their sections. -/
def Letter.run (x : Letter) : List Bool → List Bool
  | [] => []
  | i :: w => x.pass i :: (x.part i).run w

/-- Two successive runs of a letter restore the vertex. -/
theorem run_twice (x : Letter) (v : List Bool) : x.run (x.run v) = v := by
  induction v generalizing x with
  | nil => rfl
  | cons i w ih => rw [run, run, part_pass, pass_pass, ih]

/-- Interpret one step as a permutation. -/
def Letter.perm (x : Letter) : Equiv.Perm (List Bool) :=
  Function.Involutive.toPerm _ (run_twice x)

/-- Product of the permutations spelling a word. -/
def spell (w : List Letter) := (w.map Letter.perm).prod

/-- The permutation for a reversed word is inverse to the original one. -/
theorem spell_reverse (w : List Letter) : spell w.reverse = (spell w)⁻¹ := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx : x.perm⁻¹ = x.perm := rfl
    simp only [spell, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, mul_inv_rev] at ih ⊢
    rw [ih, hx]

/-- The subgroup of binary tree permutations represented by words in the
four generators of the first Grigorchuk group. -/
def Γ : Subgroup (Equiv.Perm (List Bool)) where
  carrier := Set.range spell
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v ++ w, by simp [spell]⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, spell_reverse v⟩

/-- The group element represented by a word in multiplication order. -/
def eval (w : List Letter) : Γ := ⟨spell w, w, rfl⟩

/-- The group element represented by a single letter. -/
def gen (x : Letter) : Γ := eval [x]

/-- Every element has a spelling. -/
theorem spelling (g : Γ) : ∃ w, eval w = g := by
  obtain ⟨w, hw⟩ := g.property
  exact ⟨w, Subtype.ext hw⟩

/-- The empty word acts trivially. -/
@[simp] theorem eval_nil : eval [] = 1 := rfl

/-- Prefixing a letter multiplies on the left. -/
@[simp] theorem eval_cons (x : Letter) (w : List Letter) :
    eval (x :: w) = gen x * eval w := by
  apply Subtype.ext
  change spell (x :: w) = spell [x] * spell w
  simp [spell]

/-- Concatenation represents multiplication. -/
@[simp] theorem eval_append (v w : List Letter) : eval (v ++ w) = eval v * eval w :=
  Subtype.ext (show spell (v ++ w) = spell v * spell w by simp [spell])

/-- Reversal represents inversion. -/
@[simp] theorem eval_reverse (w : List Letter) : eval w.reverse = (eval w)⁻¹ :=
  Subtype.ext (spell_reverse w)

/-- Each generator is self-inverse. -/
@[simp] theorem inv_gen (x : Letter) : (gen x)⁻¹ = gen x :=
  (eval_reverse [x]).symm

/-- Two copies of a letter cancel. -/
@[simp] theorem gen_sq (x : Letter) : gen x * gen x = 1 := by
  exact (congrArg (· * gen x) (inv_gen x).symm).trans (inv_mul_cancel _)

/-- Right action on binary vertices by inverse permutations. -/
def act (g : Γ) (v : List Bool) : List Bool := g.val.symm v

/-- The right action is faithful. -/
theorem act_ext {g h : Γ} (he : ∀ v, act g v = act h v) : g = h :=
  Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext he))

/-- The identity fixes every vertex. -/
@[simp] theorem act_one (v : List Bool) : act 1 v = v := rfl

/-- A product acts in left-to-right order. -/
@[simp] theorem act_mul (g h : Γ) (v : List Bool) : act (g * h) v = act h (act g v) := rfl

/-- Follow a generator on one vertex. -/
theorem act_gen (x : Letter) (v : List Bool) : act (gen x) v = x.run v := by
  change (spell [x]).symm v = _
  simp only [spell, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- The empty step gives the identity. -/
@[simp] theorem gen_idle : gen idle = 1 := by
  apply act_ext
  intro v
  rw [act_gen, act_one]
  induction v with
  | nil => rfl
  | cons i w ih => exact congrArg (i :: ·) ih

/-- The right action fixes the empty vertex. -/
@[simp] theorem act_nil (g : Γ) : act g [] = [] := by
  obtain ⟨w, rfl⟩ := spelling g
  induction w with
  | nil => rfl
  | cons x w ih => rw [eval_cons, act_mul, act_gen, run, ih]

/-- Compute one root step and the remaining action directly from the spelling. -/
theorem act_eval (w : List Letter) (i : Bool) (v : List Bool) :
    act (eval w) (i :: v) = finish w i :: act (eval (parts w i)) v := by
  induction w generalizing i v with
  | nil => rfl
  | cons x w ih =>
    rw [eval_cons, act_mul, act_gen, run, ih, parts, eval_cons, act_mul, act_gen, finish]

noncomputable section

/-- The permutation of the two first letters in the right action. -/
def root (g : Γ) (i : Bool) := finish (spelling g).choose i

/-- The section indexed by the starting bit of the right action. -/
def sec (g : Γ) (i : Bool) := eval (parts (spelling g).choose i)

/-- Split the action into a first bit and a section. -/
theorem act_cons (g : Γ) (i : Bool) (v : List Bool) :
    act g (i :: v) = root g i :: act (sec g i) v := by
  exact (congrArg (fun h => act h (i :: v)) (spelling g).choose_spec.symm).trans
    (act_eval _ _ _)

/-- The root value and section are characterized by their effect on all tails. -/
theorem split_unique {g h : Γ} {i j : Bool}
    (he : ∀ v, act g (i :: v) = j :: act h v) :
    root g i = j ∧ sec g i = h := by
  simp only [act_cons, List.cons.injEq] at he
  exact ⟨(he []).1, act_ext fun v => (he v).2⟩

/-- Root action of a spelled element. -/
theorem root_eval (w : List Letter) (i : Bool) : root (eval w) i = finish w i :=
  (split_unique (act_eval w i)).1

/-- Section of a spelled element. -/
theorem sec_eval (w : List Letter) (i : Bool) : sec (eval w) i = eval (parts w i) :=
  (split_unique (act_eval w i)).2

/-- Root action of a letter. -/
@[simp] theorem root_gen (x : Letter) (i : Bool) : root (gen x) i = x.pass i :=
  root_eval [x] i

/-- Section of a letter. -/
@[simp] theorem sec_gen (x : Letter) (i : Bool) : sec (gen x) i = gen (x.part i) :=
  sec_eval [x] i

/-- The identity fixes each bit. -/
@[simp] theorem root_one (i : Bool) : root 1 i = i := root_eval [] i

/-- Every section of the identity is trivial. -/
@[simp] theorem sec_one (i : Bool) : sec 1 i = 1 := sec_eval [] i

private theorem split_mul (g h : Γ) (i : Bool) :
    root (g * h) i = root h (root g i) ∧
      sec (g * h) i = sec g i * sec h (root g i) :=
  split_unique fun v => by rw [act_mul, act_cons, act_cons, act_mul]

/-- The two root permutations compose in traversal order. -/
@[simp] theorem root_mul (g h : Γ) (i : Bool) :
    root (g * h) i = root h (root g i) := (split_mul g h i).1

/-- Section product with the second section taken at the intermediate bit. -/
@[simp] theorem sec_mul (g h : Γ) (i : Bool) :
    sec (g * h) i = sec g i * sec h (root g i) := (split_mul g h i).2

/-- The root permutation commutes with complementation. -/
@[simp] theorem root_not (g : Γ) (i : Bool) : root g (!i) = !root g i := by
  obtain ⟨w, rfl⟩ := spelling g
  induction w generalizing i with
  | nil => simp
  | cons x w ih =>
    have hx : x.pass (!i) = !x.pass i := by cases x <;> rfl
    rw [eval_cons, root_mul, root_mul, root_gen, root_gen, hx, ih]

/-- The image of a bit is its sum modulo two with the image of zero. -/
theorem root_bit (g : Γ) (i : Bool) : root g i = (root g false ^^ i) := by
  cases i
  · simp
  · simpa using root_not g false

/-- Following an edge backwards undoes its first step. -/
theorem root_cancel (g : Γ) (i : Bool) : root g⁻¹ (root g i) = i := by
  rw [← root_mul, mul_inv_cancel, root_one]

/-- Following an edge backwards uses the inverse section. -/
@[simp] theorem sec_cancel (g : Γ) (i : Bool) : sec g⁻¹ (root g i) = (sec g i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← sec_mul, mul_inv_cancel, sec_one]

/-- A root permutation and its two sections determine a group element. -/
theorem split_ext {g h : Γ} (hr : root g false = root h false)
    (hs : ∀ i, sec g i = sec h i) : g = h := by
  apply act_ext
  rintro (_ | ⟨i, v⟩)
  · simp
  · rw [act_cons, act_cons, hs, root_bit g, root_bit h, hr]

/-- Root-fixing elements fix both bits. -/
theorem root_fix {g : Γ} (h : root g false = false) (i : Bool) : root g i = i := by
  rw [root_bit, h, Bool.false_xor]

/-- A flip exchanges the bits. -/
theorem root_flip {g : Γ} (h : root g false = true) (i : Bool) : root g i = !i := by
  rw [root_bit, h, Bool.true_xor]

/-- An inverse induces the same permutation on two letters. -/
@[simp] theorem root_inv (g : Γ) (i : Bool) : root g⁻¹ i = root g i := by
  have ht : root g (root g i) = i := by
    cases he : root g false
    · rw [root_fix he, root_fix he]
    · rw [root_flip he, root_flip he, Bool.not_not]
  exact (congrArg (root g⁻¹) ht.symm).trans (root_cancel _ _)

/-- Sections of an inverse use the root permutation to change index. -/
theorem sec_inv (g : Γ) (i : Bool) : sec g⁻¹ i = (sec g (root g i))⁻¹ := by
  have h := sec_cancel g⁻¹ i
  rw [inv_inv, root_inv] at h
  exact inv_eq_iff_eq_inv.mp h.symm

end

private theorem run_products (v : List Bool) :
    c.run (b.run v) = d.run v ∧ d.run (c.run v) = b.run v ∧ b.run (d.run v) = c.run v := by
  induction v with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i w ih =>
    have hid (z : List Bool) : idle.run z = z := by rw [← act_gen, gen_idle, act_one]
    cases i
    · simp only [run, pass, part, run_twice, hid, and_self]
    · simp only [run, pass, part, ih, and_self]


private theorem klein : gen b * gen c = gen d ∧ gen c * gen d = gen b ∧ gen d * gen b = gen c := by
  refine ⟨act_ext fun v => ?_, act_ext fun v => ?_, act_ext fun v => ?_⟩ <;>
    simp only [act_mul, act_gen, run_products]

/-- The six products of distinct letters among `b`, `c`, and `d`. -/
theorem klein_table : gen b * gen c = gen d ∧ gen c * gen d = gen b ∧ gen d * gen b = gen c ∧
    gen c * gen b = gen d ∧ gen d * gen c = gen b ∧ gen b * gen d = gen c := by
  have rev {x y z : Letter} (h : gen x * gen y = gen z) : gen y * gen x = gen z := by
    simpa using congrArg Inv.inv h
  obtain ⟨h, k, l⟩ := klein
  exact ⟨h, k, l, rev h, rev k, rev l⟩

/-- For either first bit, every element occurs as the section of some root fixer. -/
theorem sec_surjective (i : Bool) (g : Γ) :
    ∃ h : Γ, root h false = false ∧ sec h i = g := by
  have single (x : Letter) : ∃ h : Γ, root h false = false ∧ sec h i = gen x := by
    cases i
    · cases x with
      | idle => exact ⟨1, by simp⟩
      | a => exact ⟨gen b, by simp [pass, part]⟩
      | b => exact ⟨gen a * gen d * gen a, by simp [pass, part]⟩
      | c => exact ⟨gen a * gen b * gen a, by simp [pass, part]⟩
      | d => exact ⟨gen a * gen c * gen a, by simp [pass, part]⟩
    · cases x with
      | idle => exact ⟨1, by simp⟩
      | a => exact ⟨gen a * gen b * gen a, by simp [pass, part]⟩
      | b => exact ⟨gen d, by simp [pass, part]⟩
      | c => exact ⟨gen b, by simp [pass, part]⟩
      | d => exact ⟨gen c, by simp [pass, part]⟩
  obtain ⟨w, rfl⟩ := spelling g
  induction w with
  | nil => exact ⟨1, by simp⟩
  | cons x w ih =>
    obtain ⟨h, hh, he⟩ := single x
    obtain ⟨k, hk, ke⟩ := ih
    exact ⟨h * k, by rw [root_mul, hh, hk], by rw [sec_mul, root_fix hh, he, ke, eval_cons]⟩

end MathlibExt.GroupTheory.BinaryBranchShift
