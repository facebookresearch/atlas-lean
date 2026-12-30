/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.Fintype.EquivFin

/-!
# Checking Nielsen products on a free basis

We evaluate products of elementary Nielsen moves as automorphisms, with the
rightmost factor acting first. A signed relabeling on the left witnesses a
double coset identity if the remaining factor on the right takes each basis
element to a word of length one. The check uses `FreeGroup.toWord` for
reduction. Extending the automorphisms by the identity transports these
identities along any embedding of alphabets.
-/

@[expose] public section

namespace MathlibExt.NielsenLengths

variable {α β : Type*}

/-- A free generator with the indicated orientation, positive for `true`. -/
def letter (x : α × Bool) : FreeGroup α :=
  if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹

/-- An automorphism taking every basis element to a generator or its inverse. -/
def Signed (g : MulAut (FreeGroup α)) : Prop :=
  ∀ i, ∃ x, g (FreeGroup.of i) = letter x

/-- The two automorphisms agree up to signed changes of basis on the left and right. -/
def Double (g h : MulAut (FreeGroup α)) : Prop :=
  ∃ p q : MulAut (FreeGroup α), Signed p ∧ Signed q ∧ p * g = h * q

private theorem basis_ext {g h : MulAut (FreeGroup α)}
    (eq : ∀ i, g (FreeGroup.of i) = h (FreeGroup.of i)) : g = h :=
  MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ eq)

section Moves

variable [DecidableEq α]

/-- For distinct indices multiply the signed letter `x` on the right by `y`, fixing
all other generators. For equal indices use the identity endomorphism. -/
def change (x y : α × Bool) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun i =>
    if i = x.1 ∧ x.1 ≠ y.1 then
      if x.2 then FreeGroup.of i * letter y else (letter y)⁻¹ * FreeGroup.of i
    else FreeGroup.of i

private theorem undo (x y : α × Bool) :
    (change x (y.1, !y.2)).comp (change x y) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  rcases x with ⟨a,s⟩
  rcases y with ⟨b,t⟩
  by_cases hab : a = b
  · simp [change, hab]
  by_cases hi : i = a
  · subst i
    cases s <;> cases t <;> simp [change, letter, hab, Ne.symm hab]
  · simp [change, hi]

/-- For distinct indices send the signed letter `x` to `x y` and fix the
other generators. Equal indices give the identity. -/
def move (x y : α × Bool) : MulAut (FreeGroup α) :=
  (change x y).toMulEquiv (change x (y.1, !y.2)) (by exact undo x y)
    (by simpa using undo x (y.1, !y.2))

/-- Inverting a Nielsen move reverses the sign of the multiplier. -/
theorem move_inv (x y : α × Bool) : (move x y)⁻¹ = move x (y.1, !y.2) :=
  MulEquiv.ext fun _ => rfl

/-- For distinct indices the move sends the signed letter `x` to the product `x y`. -/
theorem move_self (x y : α × Bool) (h : x.1 ≠ y.1) :
    move x y (letter x) = letter x * letter y := by
  change change x y (letter x) = _
  rcases x with ⟨a,s⟩
  cases s <;> simp [letter, change, h]

/-- A generator at any other index is fixed. -/
theorem move_other (x y : α × Bool) (i : α) (h : i ≠ x.1) :
    move x y (FreeGroup.of i) = FreeGroup.of i := by
  change change x y (FreeGroup.of i) = _
  simp [change, h]

/-- Multiply Nielsen moves in list order, acting first by the last move. -/
def evaluate (w : List ((α × Bool) × (α × Bool))) : MulAut (FreeGroup α) :=
  (w.map fun a => move a.1 a.2).prod

end Moves

/-- Substitute the signed letter `p i` for each basis generator `i`. -/
def renamed (p : α → α × Bool) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun i => letter (p i)

private theorem undoRename (p q : α → α × Bool)
    (h : ∀ i, q (p i).1 = (i, (p i).2)) :
    (renamed q).comp (renamed p) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply, renamed, FreeGroup.lift_apply_of, MonoidHom.id_apply]
  have hl : (FreeGroup.lift fun j => letter (q j)) (FreeGroup.of (p i).1) =
      letter (i, (p i).2) := by rw [FreeGroup.lift_apply_of, h]
  unfold letter at *
  split <;> simp_all

/-- An injective index map on a finite alphabet lifts to a signed automorphism
whose underlying homomorphism substitutes the prescribed signed letters. -/
theorem signedRename [Finite α] (p : α → α × Bool)
    (hp : Function.Injective fun i => (p i).1) :
    ∃ g : MulAut (FreeGroup α), g.toMonoidHom = renamed p ∧ Signed g := by
  let e := Equiv.ofBijective _ ⟨hp, Finite.surjective_of_injective hp⟩
  let q := fun j => (e.symm j, (p (e.symm j)).2)
  have left : ∀ i, q (p i).1 = (i, (p i).2) := by
    intro i
    change q (e i) = _
    simp [q]
  have right : ∀ i, p (q i).1 = (i, (q i).2) :=
    fun i => Prod.ext (e.apply_symm_apply i) rfl
  refine ⟨(renamed p).toMulEquiv (renamed q) (undoRename p q left) (undoRename q p right),
    rfl, fun i => ⟨p i, ?_⟩⟩
  exact FreeGroup.lift_apply_of

/-- Test a substitution `p` by reducing the images of all generators
under `h⁻¹ p g`. Each must have length one. -/
def matchesBasis [DecidableEq α] (p : α → α × Bool) (g h : MulAut (FreeGroup α)) : Prop :=
  ∀ i, (h⁻¹ (renamed p (g (FreeGroup.of i)))).toWord.length = 1

/-- An injective index map on a finite alphabet and a successful reduced
basis check give a signed double coset identity. -/
theorem double_of_matches [Finite α] [DecidableEq α] (p : α → α × Bool)
    (g h : MulAut (FreeGroup α)) (hp : Function.Injective fun i => (p i).1)
    (ok : matchesBasis p g h) : Double g h := by
  obtain ⟨a, ha, hs⟩ := signedRename p hp
  refine ⟨a, h⁻¹ * (a * g), hs, ?_, (mul_inv_cancel_left _ _).symm⟩
  intro i
  have eq : (h⁻¹ (a (g (FreeGroup.of i)))).toWord.length = 1 := by
    change (h⁻¹ (a.toMonoidHom _)).toWord.length = 1
    rw [ha]
    exact ok i
  obtain ⟨⟨j,s⟩, e⟩ := List.length_eq_one_iff.mp eq
  refine ⟨(j,s), ?_⟩
  rw [MulAut.mul_apply, MulAut.mul_apply, ← FreeGroup.mk_toWord
    (x := h⁻¹ (a (g (FreeGroup.of i)))), e]
  cases s <;> rfl

section Extension

variable (e : α ↪ β)

/-- Extend the substitution given by `g` along an embedding of alphabets,
leaving generators outside its range unchanged. -/
noncomputable def extendHom (g : MulAut (FreeGroup α)) : FreeGroup β →* FreeGroup β :=
  FreeGroup.lift (Function.extend e (fun i => FreeGroup.map e (g (FreeGroup.of i))) FreeGroup.of)

private theorem extend_map (g : MulAut (FreeGroup α)) (x : FreeGroup α) :
    extendHom e g (FreeGroup.map e x) = FreeGroup.map e (g x) := by
  have h : (extendHom e g).comp (FreeGroup.map e) =
      (FreeGroup.map e).comp g.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.map.of, extendHom, FreeGroup.lift_apply_of,
      e.injective.extend_apply]
    rfl
  exact DFunLike.congr_fun h x

private theorem extend_outside (g : MulAut (FreeGroup α)) {i : β} (hi : i ∉ Set.range e) :
    extendHom e g (FreeGroup.of i) = FreeGroup.of i := by
  rw [extendHom, FreeGroup.lift_apply_of, Function.extend_apply' _ _ _ hi]

private theorem undoExtend (g h : MulAut (FreeGroup α)) (hg : h * g = 1) :
    (extendHom e h).comp (extendHom e g) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply, MonoidHom.id_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [← FreeGroup.map.of, extend_map, extend_map, ← MulAut.mul_apply, hg]
    rfl
  · rw [extend_outside _ _ hi, extend_outside _ _ hi]

/-- Extend an automorphism of a free group by the identity on the remaining
basis generators. -/
noncomputable def extend (g : MulAut (FreeGroup α)) : MulAut (FreeGroup β) :=
  (extendHom e g).toMulEquiv (extendHom e g⁻¹)
    (by exact undoExtend _ _ _ (inv_mul_cancel _)) (by exact undoExtend _ _ _ (mul_inv_cancel _))

/-- On the embedded free group the extension acts by the original automorphism. -/
theorem extend_in (g : MulAut (FreeGroup α)) (x : FreeGroup α) :
    extend e g (FreeGroup.map e x) = FreeGroup.map e (g x) :=
  extend_map e g x

/-- A generator outside the embedded alphabet is fixed by the extension. -/
theorem extend_out (g : MulAut (FreeGroup α)) {i : β} (hi : i ∉ Set.range e) :
    extend e g (FreeGroup.of i) = FreeGroup.of i :=
  extend_outside e g hi

private theorem extend_mul (g h : MulAut (FreeGroup α)) :
    extend e (g * h) = extend e g * extend e h := by
  apply basis_ext
  intro i
  rw [MulAut.mul_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [← FreeGroup.map.of, extend_in, extend_in, extend_in, MulAut.mul_apply]
  · rw [extend_out _ _ hi, extend_out _ _ hi, extend_out _ _ hi]

private theorem extend_signed {g : MulAut (FreeGroup α)} (h : Signed g) :
    Signed (extend e g) := by
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    obtain ⟨⟨k,s⟩,hk⟩ := h j
    refine ⟨(e k,s), ?_⟩
    rw [← FreeGroup.map.of, extend_in, hk]
    cases s <;> simp [letter]
  · exact ⟨(i,true), extend_out _ _ hi⟩

/-- A signed double coset identity persists after extending both maps by
the identity along any embedding of alphabets. -/
theorem Double.extend_along {g h : MulAut (FreeGroup α)} (d : Double g h) :
    Double (extend e g) (extend e h) := by
  obtain ⟨p,q,hp,hq,eq⟩ := d
  exact ⟨extend e p, extend e q, extend_signed e hp, extend_signed e hq,
    by rw [← extend_mul, ← extend_mul, eq]⟩

variable [DecidableEq α] [DecidableEq β]

private theorem extend_move (x y : α × Bool) :
    extend e (move x y) = move (e x.1, x.2) (e y.1, y.2) := by
  apply basis_ext
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [← FreeGroup.map.of, extend_in, FreeGroup.map.of]
    change FreeGroup.map e (change x y (FreeGroup.of j)) =
      change (e x.1, x.2) (e y.1, y.2) (FreeGroup.of (e j))
    rcases x with ⟨a,s⟩
    rcases y with ⟨b,t⟩
    by_cases hj : j = a ∧ a ≠ b
    · cases s <;> cases t <;> simp [change, letter, hj.1, hj.2]
    · simp [change, hj]
  · rw [extend_out _ _ hi, move_other _ _ _ (fun eq => hi ⟨x.1,eq.symm⟩)]

/-- Extending a Nielsen product by the identity is equivalent to embedding
each index of every move, preserving signs and order. -/
theorem extend_evaluate (w : List ((α × Bool) × (α × Bool))) :
    extend e (evaluate w) = evaluate (w.map fun (x,y) => ((e x.1, x.2), (e y.1, y.2))) := by
  induction w with
  | nil =>
    apply basis_ext
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [← FreeGroup.map.of, extend_in]
      rfl
    · exact extend_out _ _ hi
  | cons a w ih =>
    simp only [evaluate, List.map_cons, List.prod_cons] at ih ⊢
    rw [extend_mul, extend_move, ih]

end Extension

end MathlibExt.NielsenLengths
