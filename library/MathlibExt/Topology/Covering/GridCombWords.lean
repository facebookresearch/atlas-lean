/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic

/-! # A comb transversal for the rank-two commutator subgroup -/
public noncomputable section
open Function Set
namespace GridComb
local notation "Word" => FreeGroup Bool

/-- The generator $a$ of the free group on two letters, `FreeGroup.of false`. -/
abbrev A : Word :=
  FreeGroup.of false

/-- The generator $b$ of the free group on two letters, `FreeGroup.of true`. -/
abbrev B : Word :=
  FreeGroup.of true

local notation "Vertex" => (ℤ × ℤ)

/-- The index set of the basis: the integer pairs $(p,q)$ with $p\ne0$. -/
abbrev Letters :=
  { p : Vertex // p.1 ≠ 0 }

local notation "Z" => Multiplicative ℤ
local notation "Loops" => FreeGroup Letters
/-- The exponent sums of $a$ and of $b$, as a homomorphism from the free group on $a,b$ to
$\mathbb Z\times\mathbb Z$ written multiplicatively: it sends $a$ to $(1,0)$ and $b$ to $(0,1)$. -/
def periods : Word →* Z × Z :=
  FreeGroup.lift
    (fun i : Bool ↦
      if i then (1, Multiplicative.ofAdd 1) else (Multiplicative.ofAdd 1, 1))

lemma pa : periods A = (Multiplicative.ofAdd 1, 1) :=
  FreeGroup.lift_apply_of

lemma pb : periods B = (1, Multiplicative.ofAdd 1) :=
  FreeGroup.lift_apply_of

private def un (p : Z × Z) : Vertex :=
  (p.1.toAdd, p.2.toAdd)

/-- The exponent-sum vector `periods w` of $w$, written additively as a point of $\mathbb Z^2$. -/
def shift (w : Word) : Vertex :=
  un (periods w)

lemma shift_one : shift 1 = (0, 0) := by unfold shift; rw [map_one]; rfl

lemma shift_mul (w v : Word) : shift (w * v) = shift w + shift v := by
  unfold shift
  rw [map_mul]; rfl

lemma shift_zpow (w : Word) (k : ℤ) : shift (w ^ k) = k • shift w := by
  unfold shift
  rw [map_zpow]; rfl

lemma shift_a : shift A = (1, 0) :=
  congrArg un pa

lemma shift_b : shift B = (0, 1) :=
  congrArg un pb

/-- **The kernel of the two exponent sums is the rank-two free group’s commutator subgroup.**

The homomorphism from the free group on $a,b$ to the integer lattice sends $a$ to $(1,0)$ and
$b$ to $(0,1)$. Its kernel is exactly the commutator subgroup.

Source: Derived here for the free basis posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated 26 October 2022), §1.A, Exercise 6, printed p. 86. -/
lemma periods_kernel : periods.ker = commutator Word := by
  let f := Group.Abelianization.of (G := Word)
  let g : Z × Z →* Group.Abelianization Word :=
    (zpowersHom _ (f A)).coprod (zpowersHom _ (f B))
  have eq : g.comp periods = f :=
    by
    apply FreeGroup.ext_hom; intro i; cases i
    · change g (periods A) = _; rw [pa]; change (f A) ^ (1 : ℤ) * (f B) ^ (0 : ℤ) = _
      simp
    · change g (periods B) = _; rw [pb]; change (f A) ^ (0 : ℤ) * (f B) ^ (1 : ℤ) = _
      simp
  apply le_antisymm _ (Group.Abelianization.commutator_le_ker periods); intro w hw
  rw [← Group.Abelianization.ker_of]; change f w = 1
  rw [← eq, MonoidHom.comp_apply, show periods w = 1 from hw, map_one]

lemma shift_zero (w : Word) : shift w = 0 ↔ w ∈ commutator Word := by
  rw [← periods_kernel]; exact Iff.rfl

/-- The word $b^qa^p$ for the lattice point $(p,q)$. -/
@[expose]
def spine (p : Vertex) : Word :=
  B ^ p.2 * A ^ p.1

lemma shift_spine (p : Vertex) : shift (spine p) = p := by
  rw [spine, shift_mul, shift_zpow, shift_zpow, shift_a, shift_b]; ext <;> simp

private def east (p : Vertex) (k : ℤ) : Vertex :=
  (p.1 + k, p.2)

/-- The lattice point $(p,q+k)$ for $(p,q)$. -/
@[expose]
def north (p : Vertex) (k : ℤ) : Vertex :=
  (p.1, p.2 + k)

/-- The basis word $b^qa^p\,b\,(b^{q+1}a^p)^{-1}$ of the letter $(p,q)$. -/
@[expose]
def chord (p : Letters) : Word :=
  spine p.val * B * (spine (north p.val 1))⁻¹

private lemma zero_chord (p : Letters) : chord p ∈ commutator Word := by
  rw [← shift_zero]; unfold chord
  rw [shift_mul, shift_mul, ← zpow_neg_one, shift_zpow, shift_spine, shift_spine,
    shift_b]
  ext <;> simp [north]

private def includeChord (p : Letters) : commutator Word :=
  ⟨chord p, zero_chord p⟩

private def realize : Loops →* commutator Word :=
  FreeGroup.lift includeChord

private def tag (p : Vertex) : Loops :=
  if h : p.1 = 0 then 1 else FreeGroup.of ⟨p, h⟩

private lemma tag0 (q : ℤ) : tag (0, q) = 1 :=
  dite_eq_left rfl

private lemma read_tag (p : Vertex) :
    (realize (tag p)).val * spine (north p 1) = spine p * B := by
  obtain ⟨i, j⟩ := p; by_cases eq : i = 0
  · subst i; rw [tag0, map_one, Subgroup.coe_one, one_mul]
    simp [spine, north, zpow_add_one]
  · rw [tag, dite_eq_right eq, realize, FreeGroup.lift_apply_of]
    change (spine _ * B * (spine _)⁻¹) * _ = _; exact inv_mul_cancel_right ..

local notation "State" => Loops × Vertex
private def horizontal (j : Multiplicative ℤ) : Equiv.Perm State where
  toFun p := (p.1, east p.2 j.toAdd)
  invFun p := (p.1, east p.2 (-j.toAdd))
  left_inv p := by rcases p with ⟨s, i, k⟩; simp [east]
  right_inv p := by rcases p with ⟨s, i, k⟩; simp [east]

private def hMove : Z →* Equiv.Perm State where
  toFun := horizontal
  map_one' := by
    apply Equiv.ext; rintro ⟨s, i, k⟩
    change (s, i + (0 : ℤ), k) = (s, i, k); rw [add_zero]
  map_mul' j
    k := by
    apply Equiv.ext; rintro ⟨s, i, q⟩
    change (s, (i + (j.toAdd + k.toAdd), q)) = (s, (i + k.toAdd + j.toAdd, q))
    rw [add_comm j.toAdd k.toAdd, add_assoc]

-- A forward vertical step appends its chord letter, except on the retained zero column.
-- The inverse uses the edge below the current vertex and removes that same letter.
private def vMove : Equiv.Perm State where
  toFun p := (p.1 * tag p.2, north p.2 1)
  invFun p := (p.1 * (tag (north p.2 (-1)))⁻¹, north p.2 (-1))
  left_inv p := by rcases p with ⟨s, i, j⟩; simp [north]
  right_inv p := by rcases p with ⟨s, i, j⟩; simp [north]

private def walk : Word →* (Equiv.Perm State)ᵐᵒᵖ :=
  FreeGroup.lift
    (fun i : Bool ↦ MulOpposite.op (if i then vMove else hMove (Multiplicative.ofAdd 1)))

private def go (w : Word) :=
  (walk w).unop

private lemma go1 (p : State) : go 1 p = p := by unfold go; rw [map_one]; rfl

private lemma go_mul (w v : Word) (p : State) : go (w * v) p = go v (go w p) := by
  unfold go; rw [map_mul]; rfl

private lemma go_inv (w : Word) : go w⁻¹ = (go w).symm := by unfold go; rw [map_inv]; rfl

private lemma go_a (k : ℤ) (s : Loops) (p : Vertex) :
    go (A ^ k) (s, p) = (s, east p k) := by
  unfold go
  rw [map_zpow, walk, FreeGroup.lift_apply_of]
  change (hMove (Multiplicative.ofAdd 1) ^ k) _ = _; rw [← map_zpow]
  change (s, east p (k • (1 : ℤ))) = _; simp

private lemma go_b (s : Loops) (p : Vertex) : go B (s, p) = (s * tag p, north p 1) := by
  unfold go walk; rw [FreeGroup.lift_apply_of]; rfl

private lemma go_axis (k j : ℤ) (s : Loops) : go (B ^ k) (s, (0, j)) = (s, (0, j + k)) := by
  induction k using Int.induction_on generalizing j with
  | zero => rw [zpow_zero, go1, add_zero]
  | succ k ih =>
    rw [zpow_add_one, go_mul, ih, go_b, tag0, mul_one]
    change (_, 0, j + k + 1) = _; rw [add_assoc]
  | pred k ih =>
    rw [zpow_sub_one, go_mul, ih, go_inv]; apply (go B).symm_apply_eq.mpr
    rw [go_b, tag0, mul_one]; simp [north]; ring

private lemma go_spine (p : Vertex) (s : Loops) : go (spine p) (s, (0, 0)) = (s, p) := by
  rw [spine, go_mul, go_axis, zero_add, go_a]; rcases p with ⟨i, j⟩
  change (_, 0 + i, j) = _; rw [zero_add]

private lemma go_chord (d : Letters) (s : Loops) :
    go (chord d) (s, (0, 0)) = (s * FreeGroup.of d, (0, 0)) := by
  rw [chord, go_mul, go_mul, go_spine, go_b, go_inv]
  apply (go (spine (north d.val 1))).symm_apply_eq.mpr
  rw [go_spine, tag, dite_eq_right d.property]

private lemma realizes (u s : Loops) :
    go (realize u).val (s, (0, 0)) = (s * u, (0, 0)) := by
  induction u using FreeGroup.induction_on generalizing s with
  | one => rw [map_one, Subgroup.coe_one, go1, mul_one]
  | of j => rw [realize, FreeGroup.lift_apply_of]; exact go_chord ..
  | inv_of j ih =>
    rw [map_inv, Subgroup.coe_inv, go_inv]
    apply (go (realize (FreeGroup.of j)).val).symm_apply_eq.mpr
    rw [ih, inv_mul_cancel_right]
  | mul u v hu hv => rw [map_mul, Subgroup.coe_mul, go_mul, hu, hv, mul_assoc]

private def decode (p : State) : Word :=
  (realize p.1).val * spine p.2

-- The decoded word multiplies on the right as the path advances.
private lemma decode_go (w : Word) (p : State) : decode (go w p) = decode p * w := by
  induction w using FreeGroup.induction_on generalizing p with
  | one => rw [go1, mul_one]
  | of j =>
    rcases p with ⟨s, i, k⟩; cases j
    · change decode (go A (s, i, k)) = _; rw [← zpow_one A, go_a]
      change _ * spine (i + 1, k) = _; simp [decode, spine, zpow_add_one, mul_assoc]
    · change decode (go B _) = _; rw [go_b]
      change (realize (s * tag (i, k))).val * spine _ = _
      rw [map_mul, Subgroup.coe_mul, mul_assoc, read_tag]; exact (mul_assoc ..).symm
  | inv_of j ih =>
    have h := ih (go (FreeGroup.of j)⁻¹ p)
    rw [go_inv, Equiv.apply_symm_apply] at h; rw [go_inv]
    exact eq_mul_inv_iff_mul_eq.mpr h.symm
  | mul u v hu hv => rw [go_mul, hv, hu, mul_assoc]

/-- The isomorphism from the free group on `Letters` onto the commutator subgroup of the free group
on $a,b$ that sends each letter $(p,q)$ to `chord (p, q)`. -/
def basis : FreeGroup Letters ≃* commutator Word := by
  apply MulEquiv.ofBijective realize; constructor
  · intro u v eq; have h := congrArg (fun k : commutator Word ↦ go k.val (1, (0, 0))) eq
    rw [realizes, realizes, one_mul, one_mul] at h; exact congrArg Prod.fst h
  · rintro ⟨w, hw⟩; let s := go w (1, (0, 0))
    have e : decode s = w := (decode_go w _).trans (by simp [decode, spine])
    have hz : shift w = 0 := (shift_zero w).mpr hw
    have h := congrArg shift e
    change shift ((realize s.1).val * spine s.2) = shift w at h
    rw [shift_mul, shift_spine, (shift_zero _).mpr (realize s.1).property, zero_add,
      hz] at h
    refine ⟨s.1, Subtype.ext ?_⟩; simpa [decode, h, spine] using e

lemma letter (d : Letters) :
    (basis (FreeGroup.of d)).val =
      B ^ d.val.2 * A ^ d.val.1 * B * A ^ (-d.val.1) * B ^ (-d.val.2 - 1) :=
  by
  change (FreeGroup.lift includeChord (FreeGroup.of d)).val = _
  rw [FreeGroup.lift_apply_of]; change (spine _ * B * (spine _)⁻¹) = _
  simp only [spine, north, mul_inv_rev, ← zpow_neg]
  rw [show -(d.val.2 + 1) = -d.val.2 - 1 by ring]; group

lemma include_letter (d : Letters) : (basis (FreeGroup.of d)).val = chord d :=
  FreeGroup.lift_apply_of (f := includeChord) (x := d) |> congrArg Subtype.val

/-- **An explicit free basis of the commutator subgroup of the free group on two letters.**

Let $F$ be free on $a,b$. The free group on pairs $(p,q)$ of integers with $p\ne0$ is
isomorphic to the actual subgroup $[F,F]$. The free generator at $(p,q)$ maps to $b^q a^p b
a^{-p} b^{-q-1}$. Both indices are signed, and no conjugates beyond the displayed family are
needed.

Source: The basis computation is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated 26 October 2022), §1.A, Exercise 6, printed p. 86. -/
lemma square_basis :
    ∃ e : FreeGroup Letters ≃* commutator Word,
      ∀ d : Letters,
        (e (FreeGroup.of d)).val =
          B ^ d.val.2 * A ^ d.val.1 * B * A ^ (-d.val.1) * B ^ (-d.val.2 - 1) :=
  ⟨basis, letter⟩

lemma distinct_words : Injective (fun d : Letters ↦ (basis (FreeGroup.of d)).val) :=
  Subtype.val_injective.comp (basis.injective.comp FreeGroup.of_injective)

lemma countable_infinite : Countable Letters ∧ Infinite Letters := by
  refine
    ⟨inferInstance,
      Infinite.of_injective (fun j : ℤ ↦ (⟨(1, j), one_ne_zero⟩ : Letters)) ?_⟩
  intro u v eq; exact congrArg (fun i : Letters ↦ i.val.2) eq

end GridComb
