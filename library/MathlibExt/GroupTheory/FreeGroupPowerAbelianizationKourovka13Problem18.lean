/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Abelianized Cartesian powers of free groups (Kourovka Notebook Problem 13.18)

Kourovka Notebook, Archive of Solved Problems, Problem 13.18 (A. M. Gaglione, D. Spellman): let `F`
be a finitely generated non-abelian free group and `G` the Cartesian (unrestricted) product of
countably many copies of `F`. Must `G/G'` be torsion-free?

The answer is no: see `cartesianPowerAbelianizationTorsionFree_refuted`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupPowerAbelianizationKourovka13Problem18Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 13.18 (A. M.
Gaglione, D. Spellman). UnsolvedMath record UM-00700936 (`KOU-13.18`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

The Cartesian product of countably many copies of `F` is `ℕ → F` with pointwise multiplication;
torsion-free means that no nontrivial element has finite order. The question is posed for every
finitely generated non-abelian free group, i.e. every rank `n ≥ 2`.
-/

/-- **Torsion-freeness of abelianized Cartesian powers of free groups (Kourovka 13.18).** The
statement, posed by A. M. Gaglione and D. Spellman, that for every integer $n \ge 2$ the
abelianization of the unrestricted (Cartesian) product $F_n^{\mathbb{N}}$ of countably many copies
of the free group $F_n$ of rank $n$ is torsion-free: none of its nontrivial elements has finite
order. -/
def cartesianPowerAbelianizationTorsionFree : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ g : Group.Abelianization (ℕ → FreeGroup (Fin n)), g ≠ 1 → ¬ IsOfFinOrder g

open Group
open scoped commutatorElement

/-! ### The substitution and the sequence of elements -/

/-- The free group of rank four. -/
private abbrev F₄ := FreeGroup (Fin 4)

/-- The first generator. -/
private abbrev genA : F₄ := FreeGroup.of 0
/-- The second generator. -/
private abbrev genB : F₄ := FreeGroup.of 1
/-- The third generator. -/
private abbrev genC : F₄ := FreeGroup.of 2
/-- The fourth generator. -/
private abbrev genD : F₄ := FreeGroup.of 3

/-- The endomorphism of $F_4$ with $a \mapsto db$, $b \mapsto c$, $c \mapsto a^{-1}c$ and $d \mapsto
da^{-1}$. -/
private def subst : F₄ →* F₄ := FreeGroup.lift fun i =>
  if i = 0 then genD * genB else if i = 1 then genC else if i = 2 then genA⁻¹ * genC
    else genD * genA⁻¹

@[simp] private lemma subst_genA : subst genA = genD * genB := by
    simp [subst, genA, genB, genC, genD]
@[simp] private lemma subst_genB : subst genB = genC := by simp [subst, genA, genB, genC, genD]
@[simp] private lemma subst_genC : subst genC = genA⁻¹ * genC := by
    simp [subst, genA, genB, genC, genD]
@[simp] private lemma subst_genD : subst genD = genD * genA⁻¹ := by
    simp [subst, genA, genB, genC, genD]

/-- The product $abca^{-1}cb^{-1}d^{-2}$ of elements of a group. -/
private def relator {G : Type} [Group G] (a b c d : G) := a * b * c * a⁻¹ * c * b⁻¹ * d⁻¹ * d⁻¹

/-- The substitution sends the relator of the four generators to a conjugate of itself. -/
private lemma subst_relator : subst (relator genA genB genC genD) = (genD * genA⁻¹) *
    relator genA genB genC genD * (genD * genA⁻¹)⁻¹ := by
  simp only [relator, map_mul, map_inv, subst_genA, subst_genB, subst_genC, subst_genD]
  group

/-- The $n$-th iterate of the substitution. -/
private def iter (x : F₄) (n : ℕ) : F₄ := subst^[n] x

/-- The sequence $n \mapsto \sigma^n(c)\,\sigma^n(d)^{-1}\,d\,c^{-1}$, where $\sigma$ is the
substitution. -/
private def witness : ℕ → F₄ := iter genC * (iter genD)⁻¹ * (fun _ => genD * genC⁻¹)

/-- The relator of the $n$-th iterates of the generators is conjugate to that of the generators. -/
private lemma iter_relator_conj (n : ℕ) : ∃ z : F₄,
    relator (iter genA n) (iter genB n) (iter genC n) (iter genD n) = z *
      relator genA genB genC genD * z⁻¹ := by
  induction n with
  | zero => exact ⟨1, by simp [iter]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨subst z * (genD * genA⁻¹), ?_⟩
    apply_fun subst at hz
    simp only [map_mul, map_inv, subst_relator] at hz
    simp only [iter, Function.iterate_succ_apply']
    unfold relator at hz ⊢
    simp only [map_mul, map_inv, iter] at hz
    rw [hz]
    group

/-- The image of the witness in the abelianization has square one. -/
private lemma abelianization_witness_sq : Group.Abelianization.of witness ^ 2 = 1 := by
  choose z hz using iter_relator_conj
  have h : relator (iter genA) (iter genB) (iter genC) (iter genD) = z *
      (fun _ => relator genA genB genC genD) * z⁻¹ := funext hz
  let p := Group.Abelianization.of (G := ℕ → F₄)
  have hp (a b c d : ℕ → F₄) : p (relator a b c d) = (p c * (p d)⁻¹) ^ 2 := by
    simp only [relator, map_mul, map_inv, pow_two]
    rw [show p a * p b * p c * (p a)⁻¹ * p c * (p b)⁻¹ * (p d)⁻¹ * (p d)⁻¹ =
      (p a * (p a)⁻¹) * (p b * (p b)⁻¹) * (p c * (p d)⁻¹ * (p c * (p d)⁻¹)) by ac_rfl]
    simp
  have hc : p (relator (iter genA) (iter genB) (iter genC) (iter genD)) =
      p (relator (fun _ => genA) (fun _ => genB) (fun _ => genC) (fun _ => genD)) := by
    rw [h, map_mul, map_mul, map_inv, mul_comm (p z), mul_assoc, mul_inv_cancel, mul_one]
    rfl
  rw [hp, hp] at hc
  change p (iter genC * (iter genD)⁻¹ * ((fun _ => genC) * (fun _ => genD : ℕ → F₄)⁻¹)⁻¹) ^ 2 = 1
  simp only [map_mul, map_inv, mul_pow, inv_pow] at hc ⊢
  rw [hc, mul_inv_cancel]

/-! ### Exponent sums and the substitution -/

/-- The maps $x \mapsto \pm x + z$ of the integers, as pairs of a sign and a translation (the
infinite dihedral group). -/
@[ext] private structure SignedInt where
  neg : Bool
  z : ℤ
  deriving DecidableEq

private instance instOneSignedInt : One SignedInt := ⟨⟨false, 0⟩⟩
private instance instMulSignedInt : Mul SignedInt :=
    ⟨fun u v => ⟨u.neg ^^ v.neg, u.z + if u.neg then -v.z else v.z⟩⟩
private instance instInvSignedInt : Inv SignedInt := ⟨fun u => ⟨u.neg, if u.neg then u.z else -u.z⟩⟩

@[simp] private lemma SignedInt.z_one : (1 : SignedInt).z = 0 := rfl
@[simp] private lemma SignedInt.neg_one : (1 : SignedInt).neg = false := rfl
@[simp] private lemma SignedInt.neg_mul (u v : SignedInt) : (u * v).neg = (u.neg ^^ v.neg) := rfl
@[simp] private lemma SignedInt.neg_inv (u : SignedInt) : (u⁻¹).neg = u.neg := rfl
@[simp] private lemma SignedInt.z_mul (u v : SignedInt) : (u * v).z = u.z +
    if u.neg then -v.z else v.z := rfl
@[simp] private lemma SignedInt.z_inv (u : SignedInt) : (u⁻¹).z = if u.neg then u.z else -u.z := rfl

private instance instGroupSignedInt : Group SignedInt where
  mul_assoc u v w := by
    rcases u with ⟨_ | _, x⟩ <;> rcases v with ⟨_ | _, y⟩ <;>
      apply SignedInt.ext <;> simp <;> omega
  one_mul u := by apply SignedInt.ext <;> simp
  mul_one u := by apply SignedInt.ext <;> simp
  inv_mul_cancel u := by
    apply SignedInt.ext
    · simp
    · simp only [SignedInt.z_mul, SignedInt.z_inv, SignedInt.neg_inv, SignedInt.z_one]
      split <;> omega

/-- The homomorphism that sends the $j$-th generator to the translation by one if $j = i$ and by
zero otherwise; with `t` true, the last three generators also change the sign. -/
private def signedSum (t : Bool) (i : Fin 4) : F₄ →* SignedInt := FreeGroup.lift fun j =>
  ⟨t && decide (j ≠ 0), if j = i then 1 else 0⟩

/-- The exponent sum of the $i$-th generator. -/
private def expSum (i : Fin 4) (x : F₄) : ℤ := (signedSum false i x).z
/-- The $i$-th exponent sum with signs: a letter $x_i$ counts as the sign of the word before it, a
letter $x_i^{-1}$ as minus the sign of the word up to and including it; the sign is $-1$ when that
word has odd orientation. -/
private def twistedSum (i : Fin 4) (x : F₄) : ℤ := (signedSum true i x).z
/-- Whether the number of letters of the last three generators is odd. -/
private def orientation (x : F₄) := (signedSum true 0 x).neg

/-- The sign of `signedSum t i x` is the orientation of `x` when `t` is true, and trivial otherwise.
-/
private lemma neg_signedSum (t : Bool) (i : Fin 4) (x : F₄) : (signedSum t i x).neg =
    (t && orientation x) := by
  induction x using FreeGroup.induction_on with
  | one => cases t <;> rfl
  | of j => simp [orientation, signedSum]
  | inv_of _ h => simpa [orientation] using h
  | mul x y hx hy =>
    rw [map_mul, SignedInt.neg_mul, hx, hy]
    unfold orientation
    cases t <;> simp

@[simp] private lemma expSum_mul (i : Fin 4) (x y : F₄) : expSum i (x * y) = expSum i x +
    expSum i y := by
  simp [expSum, neg_signedSum]
@[simp] private lemma expSum_inv (i : Fin 4) (x : F₄) : expSum i x⁻¹ = -expSum i x := by
    simp [expSum, neg_signedSum]
@[simp] private lemma twistedSum_mul (i : Fin 4) (x y : F₄) : twistedSum i (x * y) =
    twistedSum i x + if orientation x then -twistedSum i y else twistedSum i y := by
  simp [twistedSum, neg_signedSum]
@[simp] private lemma twistedSum_inv (i : Fin 4) (x : F₄) : twistedSum i x⁻¹ =
    if orientation x then twistedSum i x else -twistedSum i x := by
  simp [twistedSum, neg_signedSum]
@[simp] private lemma orientation_mul (x y : F₄) : orientation (x * y) =
    (orientation x ^^ orientation y) := by simp [orientation]
@[simp] private lemma orientation_inv (x : F₄) : orientation x⁻¹ = orientation x := by
    simp [orientation]

/-- The ordinary and the twisted exponent sums have the same parity. -/
private lemma expSum_emod_two (i : Fin 4) (x : F₄) : expSum i x % 2 = twistedSum i x % 2 := by
  induction x using FreeGroup.induction_on with
  | one => rfl
  | of j => simp [twistedSum, expSum, signedSum]
  | inv_of _ h => rw [expSum_inv, twistedSum_inv]; split <;> omega
  | mul x y hx hy => rw [expSum_mul, twistedSum_mul]; split <;> omega

/-- The twisted sums of the last three generators add up to one if the orientation is odd, and to
zero otherwise. -/
private lemma twistedSum_add (x : F₄) : twistedSum 1 x + twistedSum 2 x + twistedSum 3 x =
    if orientation x then 1 else 0 := by
  induction x using FreeGroup.induction_on with
  | one => change (0 : ℤ) + 0 + 0 = 0; decide
  | of j => fin_cases j <;> simp [twistedSum, orientation, signedSum]
  | inv_of x h =>
    simp only [orientation_inv, twistedSum_inv]
    cases hh : orientation (FreeGroup.of x) <;> simp [hh] at * <;> omega
  | mul x y hx hy =>
    simp only [orientation_mul, twistedSum_mul]
    cases h : orientation x <;> cases k : orientation y <;>
      simp [h, k] at * <;> omega

/-- The orientation, the exponent sums and the first three twisted sums of the image of an element
under the substitution, in terms of those of the element. -/
private lemma sums_subst (x : F₄) :
    orientation (subst x) = orientation x ∧
    expSum 0 (subst x) = -expSum 2 x - expSum 3 x ∧ expSum 1 (subst x) = expSum 0 x ∧
    expSum 2 (subst x) = expSum 1 x + expSum 2 x ∧ expSum 3 (subst x) = expSum 0 x + expSum 3 x ∧
    twistedSum 0 (subst x) = -twistedSum 2 x + twistedSum 3 x ∧ twistedSum 1 (subst x) =
      -twistedSum 0 x ∧
    twistedSum 2 (subst x) = twistedSum 1 x + twistedSum 2 x := by
  induction x using FreeGroup.induction_on with
  | one => rw [map_one]; decide +revert
  | of j =>
    fin_cases j <;> simp [subst, expSum, twistedSum, orientation, signedSum, genA, genB, genC, genD]
  | inv_of x h =>
    obtain ⟨u, a, b, c, d, i, j, k⟩ := h
    simp only [map_inv, orientation_inv, expSum_inv, twistedSum_inv, u, a, b, c, d, i, j, k]
    split <;> simp <;> omega
  | mul x y hx hy =>
    obtain ⟨u, a, b, c, d, i, j, k⟩ := hx
    obtain ⟨v, p, q, r, s, l, m, n⟩ := hy
    simp only [map_mul, orientation_mul, expSum_mul, twistedSum_mul, u, a, b, c, d, i, j, k, v, p,
      q, r, s, l, m, n]
    split <;> simp <;> omega

/-- A quadratic form in the ordinary exponent sums. -/
private def ordForm (x y z : ℤ) : ℤ := -3 * x ^ 2 - 4 * y ^ 2 - z ^ 2 + 10 * x * y - 6 * x * z + 8 *
    y * z
/-- A quadratic form in the twisted exponent sums. -/
private def twistedForm (x y z : ℤ) : ℤ := -4 * x ^ 2 - 3 * y ^ 2 - 5 * z ^ 2 - 6 * x * y - 10 * x *
    z - 2 * y * z

/-- The ordinary quadratic form at the exponent sums of an element. -/
private def ordEnergy (g : F₄) := ordForm (expSum 0 g) (expSum 1 g) (expSum 2 g + expSum 3 g)
/-- The twisted quadratic form at the twisted sums of an element. -/
private def twistedEnergy (g : F₄) := twistedForm (twistedSum 0 g) (twistedSum 1 g) (twistedSum 2 g)

/-- The form in the exponent sums does not decrease under the substitution, and is unchanged only
when the first exponent sum, the second, and the total of the last two vanish. -/
private lemma ordEnergy_le_subst (g : F₄) : ordEnergy g ≤ ordEnergy (subst g) ∧
    (ordEnergy g = ordEnergy (subst g) → expSum 0 g = 0 ∧ expSum 1 g = 0 ∧ expSum 2 g + expSum 3 g =
      0) := by
  obtain ⟨_, a, b, c, d, _⟩ := sums_subst g
  unfold ordEnergy
  rw [a, b, c, d]
  have h (x y z : ℤ) : ordForm x y z ≤ ordForm (-z) x (x + y + z) ∧
      (ordForm x y z = ordForm (-z) x (x + y + z) → x = 0 ∧ y = 0 ∧ z = 0) := by
    have iden : 6 * (ordForm (-z) x (x + y + z) - ordForm x y z) =
        (6 * x - 2 * y + 4 * z) ^ 2 + 2 * (z - 2 * y) ^ 2 + 6 * y ^ 2 := by unfold ordForm; ring
    have u := sq_nonneg (6 * x - 2 * y + 4 * z)
    have v := sq_nonneg (z - 2 * y)
    have w := sq_nonneg y
    constructor
    · omega
    intro he
    have h1 := sq_eq_zero_iff.mp (show y ^ 2 = 0 by omega)
    have h2 := sq_eq_zero_iff.mp (show (z - 2 * y) ^ 2 = 0 by omega)
    have h3 := sq_eq_zero_iff.mp (show (6 * x - 2 * y + 4 * z) ^ 2 = 0 by omega)
    omega
  rw [show -expSum 2 g - expSum 3 g = -(expSum 2 g + expSum 3 g) by omega,
    show expSum 1 g + expSum 2 g + (expSum 0 g + expSum 3 g) = expSum 0 g + expSum 1 g +
      (expSum 2 g + expSum 3 g) by omega]
  exact h _ _ _

/-- On elements of even orientation the form in the twisted sums does not decrease under the
substitution, and is unchanged only when the twisted sum of the third generator vanishes. -/
private lemma twistedEnergy_le_subst (g : F₄) (hg : orientation g = false) : twistedEnergy g ≤
    twistedEnergy (subst g) ∧
    (twistedEnergy g = twistedEnergy (subst g) → twistedSum 2 g = 0) := by
  obtain ⟨_, _, _, _, _, a, b, c⟩ := sums_subst g
  have h := twistedSum_add g
  rw [hg, ite_eq_right (by decide : false ≠ true)] at h
  unfold twistedEnergy
  rw [a, b, c, show -twistedSum 2 g + twistedSum 3 g = -twistedSum 1 g - 2 * twistedSum 2 g by
    omega]
  suffices ∀ x y z : ℤ, twistedForm x y z ≤ twistedForm (-y - 2 * z) (-x) (y + z) ∧
      (twistedForm x y z = twistedForm (-y - 2 * z) (-x) (y + z) → z = 0) from this _ _ _
  intro x y z
  have hq : twistedForm (-y - 2 * z) (-x) (y + z) - twistedForm x y z =
      (x + y) ^ 2 + 3 * (y + z) ^ 2 + z ^ 2 := by unfold twistedForm; ring
  have u := sq_nonneg (x + y)
  have v := sq_nonneg (y + z)
  have w := sq_nonneg z
  exact ⟨by omega, fun he => sq_eq_zero_iff.mp (by omega)⟩

/-- A function that does not decrease along the iterates of an element is at the first iterate at
most its value at any later one. -/
private lemma le_iter (P : F₄ → ℤ) (g : F₄) (hs : ∀ i, P (iter g i) ≤ P (subst (iter g i)))
    (n : ℕ) : P (subst g) ≤ P (iter g (n + 1)) :=
  monotone_nat_of_le_succ (f := fun i => P (iter g i))
    (fun i => by simpa only [iter, Function.iterate_succ_apply'] using hs i) (Nat.le_add_left 1 n)

/-- An element that is conjugate to one of its iterates of positive index has an even exponent sum
in the third generator. -/
private lemma even_expSum_of_conj_iter (g z : F₄) (n : ℕ) (h : iter g (n + 1) = z * g * z⁻¹) :
    expSum 2 g % 2 = 0 := by
  have hu := le_iter ordEnergy g (fun _ => (ordEnergy_le_subst _).1) n
  rw [h, show ordEnergy (z * g * z⁻¹) = ordEnergy g by unfold ordEnergy; simp] at hu
  obtain ⟨_, he, hs⟩ := (ordEnergy_le_subst g).2 ((ordEnergy_le_subst g).1.antisymm hu)
  have hn : orientation g = false := by
    have u := expSum_emod_two 1 g
    have v := expSum_emod_two 2 g
    have w := expSum_emod_two 3 g
    have r := twistedSum_add g
    cases h' : orientation g
    · rfl
    · simp only [h', ite_true] at r
      omega
  have hi (i : ℕ) : orientation (iter g i) = false := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [show iter g (i + 1) = subst (iter g i) from Function.iterate_succ_apply' _ _ _,
        (sums_subst _).1, ih]
  have hv := le_iter twistedEnergy g (fun i => (twistedEnergy_le_subst _ (hi i)).1) n
  have ht : twistedEnergy (z * g * z⁻¹) = twistedEnergy g := by
    unfold twistedEnergy
    simp only [twistedSum_mul, twistedSum_inv, orientation_mul, hn, Bool.xor_false]
    cases orientation z <;> simp [twistedForm]
  rw [h, ht] at hv
  rw [expSum_emod_two, (twistedEnergy_le_subst g hn).2
    ((twistedEnergy_le_subst g hn).1.antisymm hv)]
  decide

/-! ### Words and rows -/

open FreeGroup hiding map_one map_mul map_inv
/-- A letter: a generator with a sign. -/
private abbrev Letter := Fin 4 × Bool
/-- Words in the four generators and their inverses. -/
private abbrev Word := List Letter

/-- The image of a letter under the substitution, as a word. -/
private def imgLetter : Letter → Word
  | (0, true) => [(3, true), (1, true)]
  | (1, true) => [(2, true)]
  | (2, true) => [(0, false), (2, true)]
  | (_, true) => [(3, true), (0, false)]
  | (0, false) => [(1, false), (3, false)]
  | (1, false) => [(2, false)]
  | (2, false) => [(2, false), (0, true)]
  | (_, false) => [(0, true), (3, false)]

/-- The substitution on words. -/
private def substWord (w : Word) := w.flatMap imgLetter
@[simp] private lemma substWord_nil : substWord [] = [] := rfl
@[simp] private lemma substWord_cons (x : Letter) (w : Word) : substWord (x :: w) =
    imgLetter x ++ substWord w := rfl
@[simp] private lemma substWord_append (w v : Word) : substWord (w ++ v) =
    substWord w ++ substWord v := List.flatMap_append

private lemma substWord_invRev_singleton (x : Letter) : substWord (invRev [x]) = invRev
    (imgLetter x) := by
  revert x; decide

/-- The substitution on words commutes with formal inversion. -/
@[simp] private lemma substWord_invRev (w : Word) : substWord (invRev w) = invRev
    (substWord w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [invRev_cons, substWord_append, ih, substWord_invRev_singleton, substWord_cons,
      invRev_append]

/-- The substitution on words represents the substitution of the free group. -/
private lemma mk_substWord (w : Word) : mk (substWord w) = subst (mk w) := by
  have h (x : Letter) : mk (imgLetter x) = subst (mk [x]) := by
    rcases x with ⟨i, b⟩
    cases b <;> fin_cases i <;> rfl
  induction w with
  | nil => exact (map_one subst).symm
  | cons x xs ih =>
    rw [substWord_cons, ← mul_mk, h, ih, ← map_mul, mul_mk]; rfl

/-- The substitution never shortens a word and at most doubles it; a second one multiplies the
length by at least three halves. -/
private lemma length_substWord (w : Word) : w.length ≤ (substWord w).length ∧ (substWord w).length ≤
    2 * w.length ∧
    3 * (substWord w).length ≤ 2 * (substWord (substWord w)).length := by
  have h : ∀ x : Letter, 1 ≤ (imgLetter x).length ∧ (imgLetter x).length ≤ 2 ∧
      3 * (imgLetter x).length ≤ 2 * (substWord (imgLetter x)).length := by decide
  induction w with
  | nil => decide
  | cons x xs ih =>
    specialize h x
    simp only [substWord_cons, substWord_append, List.length_append, List.length_cons]; omega

/-- The word $cd^{-1}$. -/
private def baseWord : Word := [(2, true), (3, false)]
/-- The $n$-th row: the $n$-th iterate of the word substitution at $cd^{-1}$. -/
private def rowWord (n : ℕ) : Word := substWord^[n] baseWord
private lemma rowWord_succ (n : ℕ) : rowWord (n + 1) = substWord (rowWord n) :=
    Function.iterate_succ_apply' _ _ _

/-- The $n$-th row represents $\sigma^n(c)\,\sigma^n(d)^{-1}$. -/
private lemma mk_rowWord (n : ℕ) : mk (rowWord n) = iter genC n * (iter genD n)⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowWord_succ, mk_substWord, ih, map_mul, map_inv]
    simp only [iter, Function.iterate_succ_apply']

/-- Every row has exponent sums $0$, $0$, $1$ in the first three generators. -/
private lemma expSum_rowWord (n : ℕ) : expSum 0 (mk (rowWord n)) = 0 ∧ expSum 1 (mk (rowWord n)) =
    0 ∧ expSum 2 (mk (rowWord n)) = 1 := by
  suffices expSum 0 (mk (rowWord n)) = 0 ∧ expSum 1 (mk (rowWord n)) = 0 ∧ expSum 2
    (mk (rowWord n)) = 1 ∧
      expSum 3 (mk (rowWord n)) = -1 from ⟨this.1, this.2.1, this.2.2.1⟩
  induction n with
  | zero => decide
  | succ n ih =>
    rw [rowWord_succ, mk_substWord]
    obtain ⟨_, a, b, c, d, _⟩ := sums_subst (mk (rowWord n))
    omega

/-- A list of pairs of letters; any two adjacent letters of a row form one of them. -/
private def allowedPairs : List (Letter × Letter) :=
  [((3, false), (0, false)), ((3, false), (1, false)), ((0, true), (3, false)),
   ((1, true), (3, true)), ((1, true), (0, true)), ((2, false), (0, true)),
   ((2, true), (3, true)), ((0, false), (1, false)), ((3, false), (2, false)),
   ((3, true), (1, true)), ((0, true), (3, true)), ((0, false), (2, true)),
   ((3, true), (0, false)), ((1, false), (3, false)), ((2, true), (3, false)),
   ((2, true), (0, true))]

/-- The pair of letters is in `allowedPairs`. -/
private def Allowed (x y : Letter) := (x, y) ∈ allowedPairs
private instance instDecidableAllowed (x y : Letter) : Decidable (Allowed x y) := by
    unfold Allowed; infer_instance

/-- Any two adjacent letters of a row form an allowed pair. -/
private lemma rowWord_isChain (n : ℕ) : (rowWord n).IsChain Allowed := by
  have one : ∀ x : Letter, (imgLetter x).IsChain Allowed := by decide
  have two : ∀ x y : Letter, Allowed x y → (imgLetter x ++ imgLetter y).IsChain Allowed := by decide
  have ne : ∀ x : Letter, imgLetter x ≠ [] := by decide
  have aux (w : Word) (h : w.IsChain Allowed) : (substWord w).IsChain Allowed := by
    induction w with
    | nil => exact .nil
    | cons x xs ih =>
      cases xs with
      | nil => simpa using one x
      | cons y ys =>
        obtain ⟨a, b⟩ := List.isChain_cons_cons.mp h
        rw [substWord_cons, substWord_cons, ← List.append_assoc]
        exact List.IsChain.append_overlap (two x y a)
          (show (imgLetter y ++ substWord ys).IsChain Allowed from ih b) (ne y)
  induction n with
  | zero => decide
  | succ n ih => rw [rowWord_succ]; exact aux _ ih

/-- The rows are reduced words. -/
private lemma rowWord_isReduced (n : ℕ) : IsReduced (rowWord n) := by
  have h : ∀ x y : Letter, Allowed x y → x.1 = y.1 → x.2 = y.2 := by decide
  exact (rowWord_isChain n).imp (fun {a b} => h a b)

/-! ### Balanced lists of parts -/

/-- A list of words, read as a partition of their concatenation. -/
private abbrev Parts := List Word
/-- The sum of a function over the parts. -/
private def weight (f : Word → ℤ) (p : Parts) : ℤ := (p.map f).sum
@[simp] private lemma weight_nil (f : Word → ℤ) : weight f [] = 0 := rfl
@[simp] private lemma weight_cons (f : Word → ℤ) (x : Word) (p : Parts) :
    weight f (x :: p) = f x + weight f p := rfl
@[simp] private lemma weight_append (f : Word → ℤ) (p q : Parts) :
    weight f (p ++ q) = weight f p + weight f q := by simp [weight]

/-- A function on words that is invariant under formal inversion and vanishes on words of length at
most one. -/
private def IsTest (f : Word → ℤ) : Prop := (∀ w, f (invRev w) = f w) ∧ (∀ w : Word, w.length ≤ 1 →
    f w = 0)

/-- Every test function has an even sum over the parts. -/
private def Balanced (p : Parts) := ∀ f, IsTest f → weight f p % 2 = 0

/-- The list `p'` has the concatenation of `p`, one more part, and the sums of test functions
obtained by replacing a part `x ++ y` with `x` and `y`. -/
private def Refines (p p' : Parts) (x y : Word) : Prop :=
  p'.flatten = p.flatten ∧ p'.length = p.length + 1 ∧
  ∀ f, IsTest f → weight f p' = weight f p - f (x ++ y) + f x + f y

/-- If `x ++ y` or its formal inverse is a part of `p`, then some `p'` refines `p` at `x`, `y`. -/
private lemma exists_refines {x y : Word} {p : Parts} (h : x ++ y ∈ p ∨ invRev (x ++ y) ∈ p) :
    ∃ p', Refines p p' x y := by
  rcases h with h | h
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem h
    refine ⟨a ++ x :: y :: b, by simp [List.append_assoc], by simp [Nat.add_assoc], ?_⟩
    intro f _; simp only [weight_append, weight_cons]; omega
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem h
    refine ⟨a ++ invRev y :: invRev x :: b, by simp [invRev_append], by simp [Nat.add_assoc], ?_⟩
    intro f hf; simp only [weight_append, weight_cons, hf.1]; omega

/-- The three lists of parts are balanced when taken together. -/
private def Joint (l p q : Parts) := Balanced (l ++ p ++ q)

/-- If `l`, `x :: p`, `(x ++ y) :: q` are balanced together, with `x` and `y` nonempty, then so are
`l`, `p`, `y :: q` after one of `l`, `p`, `q` is refined at `x`, `y`. -/
private lemma joint_refines {l p q : Parts} {x y : Word} (hx : x ≠ []) (hy : y ≠ [])
    (h : Joint l (x :: p) ((x ++ y) :: q)) :
    (∃ l', Refines l l' x y ∧ Joint l' p (y :: q)) ∨
    (∃ p', Refines p p' x y ∧ Joint l p' (y :: q)) ∨
    (∃ q', Refines q q' x y ∧ Joint l p (y :: q')) := by
  let b := fun w : Word => if w = x ++ y ∨ w = invRev (x ++ y) then (1 : ℤ) else 0
  have hb : IsTest b := by
    constructor
    · intro w
      have eq (u : Word) : invRev w = u ↔ w = invRev u := by
        rw [← invRev_injective.eq_iff (a := w) (b := invRev u), invRev_invRev]
      simp only [b, eq, invRev_invRev, or_comm]
    · intro w hw
      have lx : 0 < x.length := List.length_pos_iff.mpr hx
      have ly : 0 < y.length := List.length_pos_iff.mpr hy
      unfold b
      split
      · next he => rcases he with rfl | rfl <;> simp only [invRev_length,
          List.length_append] at hw <;> omega
      · rfl
  have mem : x ++ y ∈ l ++ p ++ q ∨ invRev (x ++ y) ∈ l ++ p ++ q := by
    by_contra! hh
    have hz : weight b (l ++ p ++ q) = 0 := by
      unfold weight
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ite_eq_right (by rintro (rfl | rfl) <;> [exact hh.1 hw; exact hh.2 hw])
    have lx : b x = 0 := by
      have ly : 0 < y.length := List.length_pos_iff.mpr hy
      unfold b; split
      · next he => rcases he with he | he <;> apply_fun List.length at he <;>
                     simp only [List.length_append, invRev_length] at he <;> omega
      · rfl
    have lxy : b (x ++ y) = 1 := by simp [b]
    have hh' := h b hb
    simp only [weight_append, weight_cons] at hh' hz
    omega
  simp only [List.mem_append] at mem
  rcases (show (x ++ y ∈ l ∨ invRev (x ++ y) ∈ l) ∨ (x ++ y ∈ p ∨ invRev (x ++ y) ∈ p) ∨
      (x ++ y ∈ q ∨ invRev (x ++ y) ∈ q) by tauto) with hl | hp | hq
  · obtain ⟨l', hl'⟩ := exists_refines hl
    refine .inl ⟨l', hl', ?_⟩
    intro f hf; have hh := h f hf; simp only [weight_append, weight_cons, hl'.2.2 f hf] at *; omega
  · obtain ⟨p', hp'⟩ := exists_refines hp
    refine .inr (.inl ⟨p', hp', ?_⟩)
    intro f hf; have hh := h f hf; simp only [weight_append, weight_cons, hp'.2.2 f hf] at *; omega
  · obtain ⟨q', hq'⟩ := exists_refines hq
    refine .inr (.inr ⟨q', hq', ?_⟩)
    intro f hf; have hh := h f hf; simp only [weight_append, weight_cons, hq'.2.2 f hf] at *; omega

private lemma joint_swap {l p q : Parts} (h : Joint l p q) : Joint l q p := by
  intro f hf; have hh := h f hf; simp only [weight_append] at *; omega

/-- If two of the lists in a balanced triple have the same concatenation, then the word of the third
has a balanced partition with at most as many parts as the three together. -/
private lemma exists_balanced_of_joint (l p q : Parts) (eq : p.flatten = q.flatten)
    (h : Joint l p q) :
    ∃ r : Parts, r.flatten = l.flatten ∧ Balanced r ∧ r.length ≤ l.length + p.length +
      q.length := by
  induction k : p.flatten.length + p.length +
    q.length using Nat.strong_induction_on generalizing l p q with
  | ind n ih =>
    have forward (l p q : Parts) (x y : Word) (he : x ≠ [])
        (heq : p.flatten = y ++ q.flatten) (hh : Joint l (x :: p) ((x ++ y) :: q))
        (hn : (x ++ p.flatten).length + (p.length + 1) + (q.length + 1) = n) :
        ∃ r : Parts, r.flatten = l.flatten ∧ Balanced r ∧ r.length ≤ l.length + (p.length + 1) +
          (q.length + 1) := by
      have le := List.length_pos_iff.mpr he
      rw [List.length_append] at hn
      by_cases hy : y = []
      · subst y
        simp only [List.nil_append, List.append_nil] at heq hh
        have hh' : Joint l p q := by
          intro f hf; have h1 := hh f hf; simp only [weight_append, weight_cons] at *; omega
        obtain ⟨r, hr, hb, hl⟩ := ih _ (by omega) l p q heq hh' rfl
        exact ⟨r, hr, hb, by omega⟩
      rcases joint_refines he hy hh with ⟨l', hl, hj⟩ | ⟨p', hp, hj⟩ | ⟨q', hq, hj⟩
      · obtain ⟨r, hr, hb, hrl⟩ := ih _ (by simp only [List.length_cons]; omega) l' p
          (y :: q) heq hj rfl
        exact ⟨r, hr.trans hl.1, hb, by rw [hl.2.1, List.length_cons] at hrl; omega⟩
      · obtain ⟨r, hr, hb, hrl⟩ := ih _ (by simp only [hp.1, hp.2.1, List.length_cons]; omega)
          l p' (y :: q) (hp.1.trans heq) hj rfl
        exact ⟨r, hr, hb, by rw [hp.2.1, List.length_cons] at hrl; omega⟩
      · obtain ⟨r, hr, hb, hrl⟩ := ih _ (by simp only [hq.2.1, List.length_cons]; omega)
          l p (y :: q') (by rw [List.flatten_cons, hq.1, heq]) hj rfl
        exact ⟨r, hr, hb, by rw [List.length_cons, hq.2.1] at hrl; omega⟩
    by_cases hn : p.flatten = []
    · have hz (s : Parts) (hs : s.flatten = []) (f) (hf : IsTest f) : weight f s = 0 := by
        induction s with
        | nil => rfl
        | cons w s ih =>
          simp only [List.flatten_cons, List.append_eq_nil_iff] at hs
          rw [weight_cons, hs.1, hf.2 _ (by decide), ih hs.2, zero_add]
      refine ⟨l, rfl, ?_, by omega⟩
      intro f hf; have he := h f hf; simpa [hz p hn f hf, hz q (eq.symm.trans hn) f hf] using he
    cases p with
    | nil => contradiction
    | cons x p =>
      cases q with
      | nil => exact (hn eq).elim
      | cons y q =>
        simp only [List.flatten_cons, List.length_cons] at eq k ⊢
        by_cases he : x = []
        · subst x; simp only [List.nil_append] at eq k
          have hh : Joint l p (y :: q) := by
            intro f hf; have h1 := h f hf; simpa [hf.2 [] (by decide)] using h1
          obtain ⟨r, hr, hb, hl⟩ := ih _ (by simp only [List.length_cons]; omega) l p
            (y :: q) eq hh rfl
          exact ⟨r, hr, hb, by rw [List.length_cons] at hl; omega⟩
        by_cases he' : y = []
        · subst y; simp only [List.nil_append] at eq
          have hh : Joint l (x :: p) q := by
            intro f hf; have h1 := h f hf; simpa [hf.2 [] (by decide)] using h1
          obtain ⟨r, hr, hb, hl⟩ := ih _ (by simp only [List.flatten_cons, List.length_cons]; omega)
            l (x :: p) q eq hh rfl
          exact ⟨r, hr, hb, by rw [List.length_cons] at hl; omega⟩
        have eq' := eq
        rcases List.append_eq_append_iff.mp eq with ⟨z, rfl, hz⟩ | ⟨z, rfl, hz⟩
        · exact forward _ _ _ _ _ he hz h k
        · obtain ⟨r, hr, hb, hl⟩ := forward _ _ _ _ _ he' hz (joint_swap h) (by rw [← eq']; omega)
          exact ⟨r, hr, hb, by omega⟩

/-! ### Products of commutators -/

/-- The element is a product of at most `k` commutators. -/
private def CommWidthLE {G : Type} [Group G] (x : G) (k : ℕ) : Prop :=
  ∃ l : List (G × G), l.length ≤ k ∧ (l.map fun p => ⁅p.1, p.2⁆).prod = x

/-- Two reduced words have the form `a ++ c` and `invRev c ++ b` with `a ++ b` reduced. -/
private lemma exists_cancel (u v : Word) (hu : IsReduced u) (hv : IsReduced v) :
    ∃ a b c : Word, u = a ++ c ∧ v = invRev c ++ b ∧ IsReduced (a ++ b) := by
  induction v generalizing u with
  | nil => exact ⟨u, [], [], by simp, rfl, by simpa⟩
  | cons y v ih =>
    by_cases h : IsReduced (u ++ y :: v)
    · exact ⟨u, y :: v, [], by simp, rfl, h⟩
    rw [FreeGroup.IsReduced, List.isChain_append] at h
    have hn := mt (fun hh => And.intro hu (And.intro hv hh)) h
    push Not at hn
    obtain ⟨x, hx, z, hz, hxz, hb⟩ := hn
    have hy : y = z := Option.some.inj hz
    subst z
    obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.mp hx
    have he : invRev [x] = [y] := by
      rcases x with ⟨i, b⟩; rcases y with ⟨j, c⟩
      change i = j at hxz; subst j; cases b <;> cases c <;> first | rfl | exact (hb rfl).elim
    obtain ⟨a, b, c, ha, hb', hr⟩ := ih s (List.IsChain.left_of_append hu) (List.IsChain.tail hv)
    exact ⟨a, b, c ++ [x], by rw [ha, List.append_assoc], by rw [invRev_append, he, hb']; simp, hr⟩

/-- The list has a certificate of size `k`: it is balanced together with two lists of parts that
have the same concatenation and at most `k` parts in all. -/
private def HasCert (l : Parts) (k : ℕ) : Prop :=
  ∃ p q : Parts, p.flatten = q.flatten ∧ Joint l p q ∧ p.length + q.length ≤ k

/-- The reduced words of two elements and of their product have a certificate of size nine. -/
private lemma hasCert_mul (x y : F₄) : HasCert [x.toWord, y.toWord, (x * y).toWord] 9 := by
  obtain ⟨a, b, c, hx, hy, hr⟩ := exists_cancel x.toWord y.toWord isReduced_toWord isReduced_toWord
  have hxy : (x * y).toWord = a ++ b := by
    have he : x * y = mk (a ++ b) := by
      have h₁ : x = mk (a ++ c) := by rw [← hx, mk_toWord]
      have h₂ : y = mk (invRev c ++ b) := by rw [← hy, mk_toWord]
      rw [h₁, h₂, ← mul_mk, ← mul_mk, ← inv_mk, ← mul_mk]; group
    rw [he, toWord_mk, hr.reduce_eq]
  rw [hx, hy, hxy]
  refine ⟨[a ++ c, invRev c ++ b, a ++ b], [a, c, invRev c, b, a, b], by simp, ?_, le_rfl⟩
  intro f hf; simp only [weight_append, weight_cons, weight_nil, hf.1]; omega

/-- The reduced words of the product of a list and of its members have a certificate of size nine
times the length of the list. -/
private lemma hasCert_prod (l : List F₄) : HasCert (l.prod.toWord :: l.map toWord)
    (9 * l.length) := by
  induction l with
  | nil =>
    refine ⟨[], [], rfl, ?_, le_rfl⟩
    intro f hf; simp [hf.2 [] (by decide)]
  | cons x l ih =>
    obtain ⟨p, q, hp, hq, hk⟩ := ih
    obtain ⟨a, b, ha, hb, hl⟩ := hasCert_mul x l.prod
    refine ⟨p ++ a, q ++ b, by simp [hp, ha],
      ?_, by simp only [List.length_append, List.length_cons]; omega⟩
    intro f hf
    have h₁ := hq f hf; have h₂ := hb f hf
    simp only [weight_append, weight_cons, weight_nil, List.prod_cons, List.map_cons] at *; omega

/-- The elements `x`, `y`, `x⁻¹`, `y⁻¹` for each pair `(x, y)` of the list in turn. -/
private def commBlocks (l : List (F₄ × F₄)) := l.flatMap (fun p => [p.1, p.2, p.1⁻¹, p.2⁻¹])
/-- The product of `commBlocks l` is the product of the commutators of `l`, its length is four times
that of `l`, and the reduced words of its members are balanced. -/
private lemma commBlocks_spec (l : List (F₄ × F₄)) :
    (commBlocks l).prod = (l.map fun p => ⁅p.1, p.2⁆).prod ∧ (commBlocks l).length = 4 * l.length ∧
    Balanced ((commBlocks l).map toWord) := by
  induction l with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons x l ih =>
    rw [show commBlocks (x :: l) = [x.1, x.2, x.1⁻¹, x.2⁻¹] ++ commBlocks l by rfl]
    refine ⟨by simp [ih.1, commutatorElement_def, mul_assoc],
      by simp only [List.length_append, List.length_cons, ih.2.1, List.length_nil]; omega, ?_⟩
    intro f hf; have h := ih.2.2 f hf
    simp only [List.map_append, List.map_cons, List.map_nil, weight_append, weight_cons, weight_nil,
      toWord_inv, hf.1]
    omega

/-- If the `n`-th term of the witness is a product of at most `k` commutators, then the `n`-th row
has a balanced partition into at most `36 * k + 19` parts. -/
private lemma exists_parts_of_commWidthLE {n k : ℕ} (h : CommWidthLE (witness n) k) :
    ∃ l : Parts, l.flatten = rowWord n ∧ Balanced l ∧ l.length ≤ 36 * k + 19 := by
  obtain ⟨l, hl, he⟩ := h
  obtain ⟨hm, hs, hb⟩ := commBlocks_spec l
  obtain ⟨p, q, hpq, hj, hk⟩ := hasCert_prod (commBlocks l ++ [genC, genD⁻¹])
  have hr : (commBlocks l ++ [genC, genD⁻¹]).prod.toWord = rowWord n := by
    rw [List.prod_append, hm, he]
    have hn : witness n = mk (rowWord n) * (genD * genC⁻¹) := by rw [mk_rowWord]; rfl
    rw [hn, List.prod_cons, List.prod_cons, List.prod_nil,
      show mk (rowWord n) * (genD * genC⁻¹) * (genC * (genD⁻¹ * 1)) = mk (rowWord n) by group,
      toWord_mk, (rowWord_isReduced n).reduce_eq]
  rw [hr, List.map_append] at hj
  have joint : Joint [rowWord n] p q := by
    intro f hf
    have h₁ := hb f hf
    have h₂ := hj f hf
    have h₃ := hf.2 genC.toWord (by decide)
    have h₄ := hf.2 genD⁻¹.toWord (by decide)
    simp only [weight_append, weight_cons, weight_nil, List.map_cons, List.map_nil] at h₂ ⊢; omega
  obtain ⟨r, hr', hb', hl'⟩ := exists_balanced_of_joint _ _ _ hpq joint
  simp only [List.length_append, hs, List.length_nil, List.length_cons] at hk hl'
  exact ⟨r, by simpa using hr', hb', by omega⟩

/-! ### Marked cuts and cores -/

/-- The image of a word under four substitutions. -/
private def fourfold (v : Word) : Word := substWord (substWord (substWord (substWord v)))
/-- The fourfold image of a letter has at most sixteen letters and contains $b$ or $b^{-1}$. -/
private lemma fourfold_singleton : ∀ x : Letter, (fourfold [x]).length ≤ 16 ∧ ∃ y ∈ fourfold [x],
    y.1 = 1 := by decide
private lemma fourfold_cons (x : Letter) (v : Word) : fourfold (x :: v) = fourfold
    [x] ++ fourfold v := by
  simp [fourfold]
private lemma fourfold_invRev (v : Word) : fourfold (invRev v) = invRev (fourfold v) := by
    simp [fourfold]

/-- Every factor of more than thirty-two letters of a fourfold image contains $b$ or $b^{-1}$. -/
private lemma exists_marker (v p u t : Word) (h : p ++ (u ++ t) = fourfold v) (hu : 32 < u.length) :
    ∃ y ∈ u, y.1 = 1 := by
  induction v generalizing p with
  | nil =>
    change p ++ (u ++ t) = [] at h
    simp at h; simp [h.2.1] at hu
  | cons x v ih =>
    rw [fourfold_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨z, hz, ht⟩ | ⟨z, hz, ht⟩
    · have hs := (fourfold_singleton x).1
      rw [hz, List.length_append] at hs
      cases v with
      | nil =>
        change u ++ t = z ++ [] at ht
        apply_fun List.length at ht; simp at ht; omega
      | cons w v =>
        rw [fourfold_cons, ← List.append_assoc] at ht
        have hw := fourfold_singleton w
        obtain ⟨y, hy, hey⟩ := hw.2
        have hl := hw.1
        rcases List.append_eq_append_iff.mp ht with ⟨a, he, _⟩ | ⟨a, he, _⟩
        · apply_fun List.length at he; simp only [List.length_append] at he; omega
        · exact ⟨y, by rw [he]; simp [hy], hey⟩
    · exact ih z ht.symm

/-- Every occurrence of $b$ in the image of a word ends the image of a prefix of the word. -/
private lemma exists_split_at_marker (v p t : Word) (h : p ++ (1, true) :: t = substWord v) :
    ∃ a b : Word, v = a ++ b ∧ substWord a = p ++ [(1, true)] ∧ substWord b = t := by
  induction v generalizing p with
  | nil => simp at h
  | cons x v ih =>
    rw [substWord_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨z, hz, ht⟩ | ⟨z, hz, ht⟩
    · cases z with
      | nil =>
        obtain ⟨a, b, ha, hb, hc⟩ := ih [] ht
        rw [List.append_nil] at hz
        exact ⟨x :: a, b, by rw [ha]; rfl, by rw [substWord_cons, hb, hz]; rfl, hc⟩
      | cons y z =>
        simp only [List.cons_append, List.cons.injEq] at ht
        have hm : (1, true) ∈ imgLetter x := by rw [hz, ← ht.1]; simp
        have hx : imgLetter x = [(3, true), (1, true)] :=
          (by decide : ∀ x : Letter, (1, true) ∈ imgLetter x → imgLetter x =
            [(3, true), (1, true)]) x hm
        have he := congrArg List.length hz
        rw [hx] at he
        simp at he
        have hp : p ≠ [] := by rintro rfl; rw [hx, ← ht.1] at hz; simp at hz
        have hz' : z = [] := List.length_eq_zero_iff.mp
          (by have := List.length_pos_iff.mpr hp; omega)
        subst z
        exact ⟨[x], v, rfl, by rw [← ht.1] at hz; simpa using hz, ht.2.symm⟩
    · obtain ⟨a, b, ha, hb, hc⟩ := ih z ht.symm
      exact ⟨x :: a, b, by rw [ha]; rfl, by rw [substWord_cons, hb, hz, List.append_assoc], hc⟩

/-- The cut between `p` and `q` lies just after a letter $b$ or just before a letter $b^{-1}$. -/
private def IsMarkedCut (p q : Word) := (∃ a, p = a ++ [(1, true)]) ∨ (∃ b, q = (1, false) :: b)
/-- Every marked cut of the image of a word comes from a cut of the word. -/
private lemma exists_split_of_isMarkedCut (v p q : Word) (h : p ++ q = substWord v)
    (hm : IsMarkedCut p q) :
    ∃ a b : Word, v = a ++ b ∧ substWord a = p ∧ substWord b = q := by
  rcases hm with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact exists_split_at_marker v r q (by simpa using h)
  · have hi : invRev r ++ (1, true) :: invRev p = substWord (invRev v) := by
      rw [substWord_invRev, ← h, invRev_append, invRev_cons, List.append_assoc]; rfl
    obtain ⟨a, b, ha, hb, hc⟩ := exists_split_at_marker _ _ _ hi
    refine ⟨invRev b, invRev a, ?_, by rw [substWord_invRev, hc, invRev_invRev], ?_⟩
    · rw [← invRev_append, ← ha, invRev_invRev]
    · rw [substWord_invRev, hb, invRev_append, invRev_invRev]; rfl

/-- The word `a` is a prefix of `w` of at most thirty-three letters that ends at a marked cut. -/
private def IsNearCut (w a : Word) := ∃ b, w = a ++ b ∧ a.length ≤ 33 ∧ IsMarkedCut a b
/-- A prefix of the word as in `IsNearCut`, if there is one, and the empty word otherwise. -/
private noncomputable def rim (w : Word) : Word := by
  classical
  exact if h : ∃ a, IsNearCut w a then h.choose else []

/-- The rim of a factor of more than sixty-six letters of a fourfold image ends at a marked cut. -/
private lemma isNearCut_rim (v p w t : Word) (h : p ++ (w ++ t) = fourfold v) (hl : 66 < w.length) :
    IsNearCut w (rim w) := by
  have hm := exists_marker v p (w.take 33) (w.drop 33 ++ t)
    (by rw [← List.append_assoc (w.take 33), List.take_append_drop, h]) (by simp; omega)
  obtain ⟨⟨i, b⟩, hx, hi⟩ := hm
  change i = 1 at hi; subst i
  obtain ⟨a, c, he⟩ := List.append_of_mem hx
  have hw : w = a ++ (1, b) :: (c ++ w.drop 33) := by
    conv => lhs; rw [← List.take_append_drop 33 w, he]
    simp
  have hs : a.length + (c.length + 1) ≤ 33 := by
    apply_fun List.length at he; simp at he; omega
  have hne : ∃ a, IsNearCut w a := by
    cases b
    · exact ⟨a, _, hw, by omega, .inr ⟨_, rfl⟩⟩
    · exact ⟨a ++ [(1, true)], c ++ w.drop 33, by simpa using hw, by simp; omega, .inl ⟨a, rfl⟩⟩
  unfold rim; rw [dite_eq_left hne]; exact hne.choose_spec

/-- A word of more than sixty-six letters with marked cuts near both ends consists of its rim, a
middle word and the formal inverse of the rim of its inverse, and both of these cuts are marked. -/
private lemma exists_core (w : Word) (hl : 66 < w.length) (h : IsNearCut w (rim w))
    (h' : IsNearCut (invRev w) (rim (invRev w))) :
    ∃ u : Word, w = rim w ++ u ++ invRev (rim (invRev w)) ∧
      IsMarkedCut (rim w) (u ++ invRev (rim (invRev w))) ∧
      IsMarkedCut (rim (invRev w)) (invRev u ++ invRev (rim w)) := by
  obtain ⟨b, hb, hs, hm⟩ := h
  obtain ⟨c, hc, ht, hn⟩ := h'
  have hh := congrArg invRev hc
  rw [invRev_invRev, invRev_append] at hh
  rcases List.append_eq_append_iff.mp (hb.symm.trans hh) with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
  · refine ⟨u, by rw [← hu]; exact hh, he ▸ hm, ?_⟩
    have hh' := congrArg invRev hu
    rw [invRev_invRev, invRev_append] at hh'
    rw [← hh']; exact hn
  · apply_fun List.length at hb
    apply_fun List.length at he
    simp only [List.length_append, invRev_length] at he hb; omega

/-- A left inverse of the substitution. -/
private def unsubst : F₄ →* F₄ := FreeGroup.lift fun i =>
  if i = 0 then genB * genC⁻¹ else if i = 1 then (genD * (genB * genC⁻¹))⁻¹ * genA else
    if i = 2 then genB else genD * (genB * genC⁻¹)
private lemma unsubst_subst (x : F₄) : unsubst (subst x) = x := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | mul x y hx hy => simp [hx, hy]
  | inv_of x hx => simp [hx]
  | of i => fin_cases i <;> simp [subst, unsubst, genA, genB, genC, genD] <;> group

/-- The reduced word of the image under `unsubst` of the word with its two rims removed. -/
private noncomputable def core (w : Word) : Word :=
  (unsubst ((mk (rim w))⁻¹ * mk w * mk (rim (invRev w)))).toWord
/-- Taking the core commutes with formal inversion. -/
private lemma core_invRev (w : Word) : core (invRev w) = invRev (core w) := by
  unfold core; rw [← toWord_inv, ← map_inv, invRev_invRev, ← inv_mk]; congr 2; group

/-- If a factor of an image has a marked cut near its start, its rim ends the image of a prefix. -/
private lemma exists_split_at_rim (p w t v : Word) (h : p ++ w ++ t = substWord v)
    (hn : IsNearCut w (rim w)) :
    ∃ a b : Word, v = a ++ b ∧ substWord a = p ++ rim w ∧ rim w ++ substWord b = w ++ t := by
  obtain ⟨q, he, _, hm⟩ := hn
  have hh : IsMarkedCut (p ++ rim w) (q ++ t) := by
    rcases hm with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact .inl ⟨p ++ z, by rw [hz, List.append_assoc]⟩
    · exact .inr ⟨z ++ t, by rw [hz]; rfl⟩
  have ht : p ++ rim w ++ (q ++ t) = substWord v := by
    rw [← h]
    conv => rhs; rw [he]
    simp only [List.append_assoc]
  obtain ⟨a, b, hv, ha, hb⟩ := exists_split_of_isMarkedCut v _ _ ht hh
  exact ⟨a, b, hv, ha, by rw [hb, ← List.append_assoc, ← he]⟩

/-- A factor of more than sixty-six letters of the image of a reduced word, with marked cuts near
both ends, comes from its core, up to the two rims. -/
private lemma exists_split_core (p w t v : Word) (h : p ++ w ++ t = substWord v)
    (hr : FreeGroup.IsReduced v)
    (hl : 66 < w.length) (hn : IsNearCut w (rim w)) (hn' : IsNearCut (invRev w) (rim (invRev w))) :
    ∃ a b : Word, v = a ++ (core w ++ b) ∧ substWord a = p ++ rim w ∧
        substWord b = invRev (rim (invRev w)) ++ t := by
  obtain ⟨u, hw, hm, hm'⟩ := exists_core w hl hn hn'
  obtain ⟨a, b, hv, ha, hb⟩ := exists_split_at_rim p w t v h hn
  have hb' : u ++ invRev (rim (invRev w)) ++ t = substWord b := by
    apply List.append_cancel_left (as := rim w)
    rw [hb]
    conv => rhs; rw [hw]
    simp only [List.append_assoc]
  have hi : invRev t ++ rim (invRev w) ++ invRev u = substWord (invRev b) := by
    rw [substWord_invRev, ← hb', invRev_append, invRev_append, invRev_invRev, List.append_assoc]
  have hmk : IsMarkedCut (invRev t ++ rim (invRev w)) (invRev u) := by
    rcases hm' with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact .inl ⟨invRev t ++ z, by rw [hz, List.append_assoc]⟩
    · have hne : invRev u ≠ [] := by
        have hu := congrArg List.length hw
        have h₁ := hn.choose_spec.2.1; have h₂ := hn'.choose_spec.2.1
        simp only [List.length_append, invRev_length] at hu
        intro h0; apply_fun List.length at h0; rw [invRev_length, List.length_nil] at h0; omega
      right
      generalize invRev u = r at hz hne ⊢
      cases r with
      | nil => contradiction
      | cons x xs => simp only [List.cons_append, List.cons.injEq] at hz; exact ⟨xs, by rw [hz.1]⟩
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_split_of_isMarkedCut _ _ _ hi hmk
  have he : b = invRev d ++ invRev c := by rw [← invRev_append, ← hcd, invRev_invRev]
  have hr' : FreeGroup.IsReduced (invRev d) := by
    rw [hv, he] at hr
    exact List.IsChain.left_of_append (List.IsChain.right_of_append hr)
  have hch : core w = invRev d := by
    have hu : u = substWord (invRev d) := by rw [substWord_invRev, hd, invRev_invRev]
    have ht : (mk (rim w))⁻¹ * mk w * mk (rim (invRev w)) = mk u := by
      conv => lhs; arg 1; arg 2; rw [hw, ← mul_mk, ← mul_mk, ← inv_mk]
      group
    unfold core
    rw [ht, hu, mk_substWord, unsubst_subst, toWord_mk, hr'.reduce_eq]
  exact ⟨a, invRev c, by rw [hv, he, hch],
    ha, by rw [substWord_invRev, hc, invRev_append, invRev_invRev]⟩

/-! ### Weaves and trails -/

/-- The word `g₀ w₀ g₁ w₁ …` that alternates the gaps of the first list with the parts of the
second. -/
private def weave : Parts → Parts → Word
  | g :: gs, w :: ws => g ++ (w ++ weave gs ws)
  | gs, _ => gs.flatten

/-- Every part has more than sixty-six letters. -/
private def AllLong (p : Parts) := ∀ w ∈ p, 66 < w.length

/-- Every integer-valued function invariant under formal inversion has an even sum over the parts.
-/
private def EvenSums (p : Parts) := ∀ f, (∀ w, f (invRev w) = f w) → weight f p % 2 = 0

/-- The image under the substitution of every gap has at most `k` letters. -/
private def GapsLE (k : ℕ) (gs : Parts) := ∀ g ∈ gs, (substWord g).length ≤ k

/-- If a list of parts has even sums, so has the list of their cores. -/
private lemma evenSums_core {p : Parts} (h : EvenSums p) : EvenSums (p.map core) := by
  intro f hf
  simpa [weight, Function.comp_def] using h (fun w => f (core w)) (by simp [core_invRev, hf])

/-- If there is one more gap than parts, every part is a factor of the woven word. -/
private lemma infix_weave (gs p : Parts) (hg : gs.length = p.length + 1) :
    ∀ w ∈ p, ∃ l r : Word, weave gs p = l ++ (w ++ r) := by
  induction p generalizing gs with
  | nil => simp
  | cons w p ih =>
    cases gs with
    | nil => simp at hg
    | cons g gs =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, _, rfl⟩
      · obtain ⟨l, r, he⟩ := ih gs (by simpa using hg) x hx
        exact ⟨g ++ w ++ l, r, by simp [weave, he]⟩

/-- The equations $\sigma^n(u_i) = x_i^{-1} g_i\,s(w_i)$ in the free group between the gaps $u_i$
and $g_i$ and the parts $w_i$, where $x_0$ is given, $x_{i+1} = s(w_i^{-1})$, and the last equation
has no factor $s$. -/
private def Trail (n : ℕ) (s : Word → F₄) : F₄ → Parts → Parts → Parts → Prop
  | x, [g], [], [u] => iter (mk u) n = x⁻¹ * mk g
  | x, g :: gs, w :: ws, u :: us => iter (mk u) n = x⁻¹ * mk g * s w ∧
      Trail n s (s (invRev w)) gs ws us
  | _, _, _, _ => False

/-- Let the image of a reduced word `v` be a prefix of at most thirty-three letters followed by the
weave of `gs` and `p`, with marked cuts near both ends of each of the long parts. Then `v` is the
weave of the cores of `p` with gaps that obey the same bound and form a trail of length one with
`gs`. -/
private lemma exists_descent_aux (v : Word) (hr : FreeGroup.IsReduced v) (gs p : Parts)
    (prefixW : Word)
    (he : prefixW ++ weave gs p = substWord v) (hs : prefixW.length ≤ 33)
    (hg : gs.length = p.length + 1) (k : ℕ) (hk : 264 ≤ k) (hb : GapsLE k gs)
    (hn : ∀ w ∈ p, 66 < w.length ∧ IsNearCut w (rim w) ∧ IsNearCut (invRev w) (rim (invRev w))) :
    ∃ us : Parts, weave us (p.map core) = v ∧ us.length = gs.length ∧ GapsLE k us ∧
      Trail 1 (fun w => mk (rim w)) (mk prefixW)⁻¹ gs p us := by
  induction p generalizing gs v prefixW with
  | nil =>
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hg
    have he' : substWord v = prefixW ++ g := by simpa [weave] using he.symm
    refine ⟨[v], by simp [weave], rfl, ?_, ?_⟩
    · intro u hu; obtain rfl := List.mem_singleton.mp hu
      have h := (length_substWord g).1; have h' := hb g (by simp)
      have h'' := (length_substWord u).2.2
      rw [he', substWord_append, List.length_append, List.length_append] at h''
      rw [he', List.length_append]; have := (length_substWord prefixW).2.1; omega
    · change subst (mk v) = _
      rw [← mk_substWord, he', ← mul_mk, inv_inv]
  | cons w p ih =>
    obtain _ | ⟨g, gs⟩ := gs
    · simp at hg
    obtain ⟨hl, h₁, h₂⟩ := hn w (by simp)
    obtain ⟨a, b, hv, ha, hb'⟩ := exists_split_core (prefixW ++ g) w (weave gs p) v
      (by rw [← he]; simp [weave]) hr hl h₁ h₂
    have h' : FreeGroup.IsReduced b := by
      rw [hv] at hr; exact List.IsChain.right_of_append (List.IsChain.right_of_append hr)
    obtain ⟨us, hw, hu, hu', ht⟩ := ih b h' gs (invRev (rim (invRev w))) hb'.symm
      (by rw [invRev_length]; exact h₂.choose_spec.2.1) (by simpa using hg)
      (fun x hx => hb _ (List.mem_cons_of_mem _ hx)) (fun x hx => hn _ (List.mem_cons_of_mem _ hx))
    refine ⟨a :: us, by rw [List.map_cons, weave, hw, hv], by simp [hu], ?_, ?_⟩
    · intro u hs'
      rcases List.mem_cons.mp hs' with rfl | hu''
      · have h := hb g (by simp)
        have hrim := (length_substWord (rim w)).2.1
        have hpre := (length_substWord prefixW).2.1
        have hlen := h₁.choose_spec.2.1
        have hle := (length_substWord u).2.2
        rw [ha, substWord_append, substWord_append] at hle
        simp only [List.length_append] at hle
        rw [ha, List.length_append, List.length_append]
        omega
      exact hu' u hu''
    · rw [Trail]
      refine ⟨?_, by simpa only [← inv_mk, inv_inv] using ht⟩
      change subst (mk a) = _
      rw [← mk_substWord, ha, ← mul_mk, ← mul_mk, inv_inv]

private lemma iter_mul (g h : F₄) (n : ℕ) : iter (g * h) n = iter g n * iter h n :=
  iterate_map_mul subst n g h

private lemma iter_inv (g : F₄) (n : ℕ) : iter g⁻¹ n = (iter g n)⁻¹ :=
  iterate_map_inv subst n g

private lemma iter_one (n : ℕ) : iter 1 n = 1 :=
  iterate_map_one subst n

/-- A trail of length `n` through `p` and one of length `m` through `p.map j` compose to a trail of
length `n + m`, if `j` commutes with formal inversion. -/
private lemma trail_comp {n m : ℕ} {s t : Word → F₄} {j : Word → Word} (hj : ∀ w, j (invRev w) =
    invRev (j w))
    {x y : F₄} {gs p us vs : Parts} (h : Trail n s x gs p us)
    (h' : Trail m t y us (p.map j) vs) :
    Trail (n + m) (fun w => s w * iter (t (j w)) n) (x * iter y n) gs p vs := by
  have ha (u : F₄) : iter u (n + m) = iter (iter u m) n := Function.iterate_add_apply _ _ _ _
  induction p generalizing x y gs us vs with
  | nil =>
    have aux {k : ℕ} {f : Word → F₄} {a : F₄} {l r : Parts} (hl : Trail k f a l [] r) :
        ∃ g u, l = [g] ∧ r = [u] ∧ iter (mk u) k = a⁻¹ * mk g := by
      match l, r with
      | [g], [u] => exact ⟨g, u, rfl, rfl, hl⟩
      | [], _ | _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _ => simp [Trail] at hl
    obtain ⟨g, u, rfl, rfl, hu⟩ := aux h
    obtain ⟨u', v, he, rfl, hv⟩ := aux h'
    cases he
    rw [Trail, ha, hv, iter_mul, iter_inv, hu]; group
  | cons w p ih =>
    cases gs <;> cases us <;> cases vs <;>
      simp only [List.map_cons, Trail] at h h' ⊢
    constructor
    · rw [ha, h'.1, iter_mul, iter_mul, iter_inv, h.1]; group
    · rw [hj]; exact ih h.2 h'.2

/-- There is an integer-valued function `φ` on the group such that $\sigma^{n+1}(g) = x^{-1} g y$
implies that the exponent sum of the third generator in $g$ has the parity of `φ y - φ x`. -/
private lemma exists_potential (n : ℕ) : ∃ φ : F₄ → ℤ, ∀ g x y : F₄,
    iter g (n + 1) = x⁻¹ * g * y → (expSum 2 g + φ x - φ y) % 2 = 0 := by
  let R₀ (x : F₄) := {y : F₄ | ∃ g, x * iter g (n + 1) = g * y}
  have ref (x : F₄) : (R₀ x).Nonempty := ⟨x, 1, by simp [iter_one]⟩
  classical
  let rep := fun s : Set F₄ => if h : s.Nonempty then h.choose else (1 : F₄)
  have path (x : F₄) : ∃ g, x * iter g (n + 1) = g * rep (R₀ x) := by
    unfold rep; rw [dite_eq_left (ref x)]; exact (ref x).choose_spec
  choose b hb using path
  refine ⟨fun x => -expSum 2 (b x), ?_⟩
  intro g x y h
  have eq : R₀ x = R₀ y := by
    ext z
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨g⁻¹ * a, ?_⟩
      rw [iter_mul, iter_inv, h]
      calc
        _ = g⁻¹ * (x * iter a (n + 1)) := by group
        _ = _ := by rw [ha]; group
    · rintro ⟨a, ha⟩
      refine ⟨g * a, ?_⟩
      rw [iter_mul, h]
      calc
        _ = g * (y * iter a (n + 1)) := by group
        _ = _ := by rw [ha]; group
  have hh (z : F₄) : iter (b z) (n + 1) = z⁻¹ * b z * rep (R₀ z) := by
    rw [mul_assoc, ← hb]; group
  have he := even_expSum_of_conj_iter (g * b y * (b x)⁻¹) x⁻¹ n (by
    rw [iter_mul, iter_mul, iter_inv, hh, hh, h, eq]; group)
  simp only [expSum_mul, expSum_inv] at he
  change (expSum 2 g + -expSum 2 (b x) - -expSum 2 (b y)) % 2 = 0
  rw [show expSum 2 g + -expSum 2 (b x) - -expSum 2 (b y) =
    expSum 2 g + expSum 2 (b y) + -expSum 2 (b x) by ring]
  exact he

/-- If a trail of positive length through parts with even sums, starting at $1$, returns to its
gaps, then their exponent sums in the third generator have an even total. -/
private lemma even_gaps_of_trail (n : ℕ) (s : Word → F₄) {gs p : Parts}
    (ht : Trail (n + 1) s 1 gs p gs)
    (hd : EvenSums p) : weight (fun w => expSum 2 (mk w)) gs % 2 = 0 := by
  obtain ⟨φ, hf⟩ := exists_potential n
  have aux (x : F₄) (gs p : Parts) (h : Trail (n + 1) s x gs p gs) :
      (weight (fun w => expSum 2 (mk w)) gs + φ x - φ 1 +
        weight (fun w => φ (s w) + φ (s (invRev w))) p) % 2 = 0 := by
    induction p generalizing x gs with
    | nil =>
      cases gs with
      | nil => simp [Trail] at h
      | cons g gs =>
        cases gs <;> simp only [Trail] at h
        simpa using hf (mk g) x 1 (by simpa using h)
    | cons w p ih =>
      cases gs with
      | nil => simp [Trail] at h
      | cons g gs =>
        rw [Trail] at h
        have ha := hf _ _ _ h.1
        have hb := ih _ _ h.2
        simp only [weight_cons]; omega
  have hu := aux 1 _ _ ht
  have he := hd (fun w => φ (s w) + φ (s (invRev w))) (by intro w; rw [invRev_invRev, add_comm])
  omega

/-! ### Descent on the rows -/

/-- Whether a word has more than sixty-six letters. -/
private def isLong (w : Word) : Bool := decide (66 < w.length)
/-- The long parts of a balanced list have even sums. -/
private lemma evenSums_filter {p : Parts} (h : Balanced p) : EvenSums (p.filter isLong) := by
  intro f hf
  let b : Word → ℤ := fun w => if isLong w then f w else 0
  have hb : IsTest b := by
    constructor
    · intro w; simp [b, isLong, hf]
    · intro w hw; simp [b, isLong, show ¬66 < w.length by omega]
  have eq (l : Parts) : weight f (l.filter isLong) = weight b l := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : isLong x <;> simp [b, hx] at ih ⊢ <;> omega
  rw [eq]; exact h b hb

/-- The weave of `gs` and `p` is also the weave of the long parts of `p` with gaps bounded by
`(p.length + 1) * (k + 132)`. -/
private lemma exists_absorb (p gs : Parts) (k : ℕ) (hg : gs.length = p.length + 1)
    (hk : GapsLE k gs) :
    ∃ us : Parts, weave us (p.filter isLong) = weave gs p ∧ us.length = (p.filter isLong).length +
      1 ∧
      GapsLE ((p.length + 1) * (k + 132)) us := by
  induction p generalizing gs with
  | nil =>
    refine ⟨gs, rfl, hg, fun g h => ?_⟩
    simpa using (hk g h).trans (Nat.le_add_right k 132)
  | cons w p ih =>
    obtain _ | ⟨g, gs⟩ := gs
    · simp at hg
    obtain ⟨us, hw, hl, hs⟩ := ih gs (by simpa using hg)
      (fun x h => hk x (List.mem_cons_of_mem _ h))
    have hkg := hk g (by simp)
    rw [List.length_cons, Nat.succ_mul]
    by_cases h : isLong w = true
    · rw [List.filter_cons_of_pos h]
      refine ⟨g :: us, by rw [weave, weave, hw], by simp [hl], ?_⟩
      intro a ha; rcases List.mem_cons.mp ha with rfl | ha
      · omega
      have := hs _ ha; omega
    rw [List.filter_cons_of_neg h]
    have hshort : (substWord w).length ≤ 132 := by
      simp [isLong] at h; have := (length_substWord w).2.1; omega
    obtain _ | ⟨u, us⟩ := us
    · simp at hl
    refine ⟨(g ++ w ++ u) :: us, ?_, hl, ?_⟩
    · rw [weave, ← hw]
      cases p.filter isLong <;> simp [weave]
    · intro a ha; rcases List.mem_cons.mp ha with rfl | ha
      · have := hs u (by simp)
        rw [substWord_append, substWord_append, List.length_append, List.length_append]; omega
      have := hs _ (List.mem_cons_of_mem _ ha); omega

/-- The lists `gs` and `p` weave the `n`-th row, there is one more gap than parts, the gaps are
bounded by `k`, and the parts have even sums. -/
private structure Fits (n k : ℕ) (gs p : Parts) : Prop where
  len : gs.length = p.length + 1
  row_eq : weave gs p = rowWord n
  small : GapsLE k gs
  even : EvenSums p

/-- The exponent sum of the third generator in a word. -/
private def expSumC (w : Word) := expSum 2 (mk w)
private lemma expSumC_append (x y : Word) : expSumC (x ++ y) = expSumC x + expSumC y := by
  unfold expSumC; rw [← mul_mk, expSum_mul]

/-- If a row is woven from gaps and parts with even sums, the gaps have an odd total exponent sum in
the third generator. -/
private lemma odd_gaps {n k : ℕ} {gs p : Parts} (h : Fits n k gs p) : weight expSumC gs % 2 =
    1 := by
  have eq (l r : Parts) (he : l.length = r.length + 1) :
      expSumC (weave l r) = weight expSumC l + weight expSumC r := by
    induction r generalizing l with
    | nil => obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp he; simp [weave]
    | cons w r ih =>
      cases l with
      | nil => simp at he
      | cons u l =>
        rw [weave, expSumC_append, expSumC_append, ih l (by simpa using he), weight_cons,
          weight_cons]
        omega
  have hw := eq gs p h.len
  rw [h.row_eq, expSumC, (expSum_rowWord n).2.2] at hw
  have hs := h.even (fun w => expSumC w % 2) (by
    intro w; unfold expSumC; rw [← inv_mk, expSum_inv]; omega)
  have par (l : Parts) : weight (fun w => expSumC w % 2) l % 2 = weight expSumC l % 2 := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [weight_cons]; omega
  rw [par] at hs; omega

/-- If gaps bounded by `k` and long parts weave row `n + 1`, with `3 ≤ n` and `264 ≤ k`, then the
cores of the parts weave row `n`, with gaps that form a trail of length one. -/
private lemma exists_descent {n k : ℕ} {gs p : Parts} (h : Fits (n + 1) k gs p) (hk : 264 ≤ k)
    (hn : 3 ≤ n) (hl : AllLong p) :
    ∃ us, Fits n k us (p.map core) ∧ Trail 1 (fun w => mk (rim w)) 1 gs p us := by
  have hs : weave gs p = substWord (rowWord n) := h.row_eq.trans (rowWord_succ _)
  have ht : ∃ v, weave gs p = fourfold v := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 3] at hs
    exact ⟨rowWord i, by rw [hs]; simp only [fourfold, rowWord_succ]⟩
  obtain ⟨v, hv⟩ := ht
  have hnear (w : Word) (hw : w ∈ p) :
      66 < w.length ∧ IsNearCut w (rim w) ∧ IsNearCut (invRev w) (rim (invRev w)) := by
    obtain ⟨l, r, he⟩ := infix_weave _ _ h.len w hw
    have hh := he.symm.trans hv
    refine ⟨hl w hw, isNearCut_rim _ _ _ _ hh (hl w hw),
      isNearCut_rim (invRev v) (invRev r) _ (invRev l) ?_ (by rw [invRev_length]; exact hl w hw)⟩
    rw [fourfold_invRev, ← hh, invRev_append, invRev_append, List.append_assoc]
  obtain ⟨us, he, hm, hb, htr⟩ := exists_descent_aux _ (rowWord_isReduced n) gs p [] hs
    (by decide) h.len k hk h.small hnear
  exact ⟨us, ⟨by simp [hm, h.len], he, hb, evenSums_core h.even⟩, by simpa [← one_eq_mk] using htr⟩

/-- The lists of at most `m + 1` gaps bounded by `k` all lie in one finite set. -/
private lemma finite_gaps (m k : ℕ) : ∃ t : Finset Parts, ∀ gs : Parts,
    gs.length ≤ m + 1 → GapsLE k gs → gs ∈ t := by
  classical
  let E := {w : Word | w.length ≤ k}
  have hE : E.Finite := List.finite_length_le Letter k
  have : Finite E := hE
  let t := {u : List E | u.length ≤ m + 1}
  have ht : t.Finite := List.finite_length_le E (m + 1)
  have H := ht.image (fun l => l.map (fun x => x.val))
  refine ⟨H.toFinset, fun gs hl hs => H.mem_toFinset.mpr ?_⟩
  have hmem (w : Word) (hw : w ∈ gs) : w ∈ E := (length_substWord w).1.trans (hs w hw)
  exact ⟨gs.attachWith (· ∈ E) hmem, by simpa [t], by simp⟩

/-- The gaps `us`, of odd total exponent sum in the third generator, form a trail of positive length
with `gs` through parts `r` with even sums, and `p` is the image of `r` under a map that commutes
with formal inversion. -/
private def Seen (us : Parts) (p : Parts) (gs : Parts) :=
  ∃ (r : Parts) (s : Word → F₄) (j : Word → Word) (a : ℕ),
    EvenSums r ∧ weight expSumC us % 2 = 1 ∧ (∀ w, j (invRev w) = invRev (j w)) ∧
    p = r.map j ∧ Trail (a + 1) s 1 us r gs

/-- No list of gaps is related to itself by `Seen`. -/
private lemma not_seen (gs p : Parts) : ¬ Seen gs p gs := by
  rintro ⟨r, s, j, a, hd, ho, _, _, ht⟩
  have hz := even_gaps_of_trail _ _ ht hd
  change weight expSumC gs % 2 = 0 at hz
  omega

/-- The relation `Seen` persists along a trail of length one, with the parts replaced by their
cores. -/
private lemma seen_step {us p gs vs : Parts} (h : Seen us p gs) {t : Word → F₄}
    (ht : Trail 1 t 1 gs p vs) :
    Seen us (p.map core) vs := by
  obtain ⟨r, s, j, a, hd, ho, hj, rfl, htr⟩ := h
  refine ⟨r, (fun w => s w * iter (t (j w)) (a + 1)), core ∘ j, a + 1, hd, ho, fun w => by
    simp [hj, core_invRev], List.map_map, ?_⟩
  simpa only [iter_one, one_mul] using trail_comp hj htr ht

/-- For `264 ≤ k`, the rows woven from at most `m` parts with even sums and gaps bounded by `k` have
bounded index. -/
private lemma exists_row_bound (m k : ℕ) (hk : 264 ≤ k) : ∃ N : ℕ, ∀ n gs p, Fits n k gs p →
    p.length ≤ m → n ≤ N := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    let k' := (m + 1) * (k + 132)
    have hk' : 264 ≤ k' := by unfold k'; rw [Nat.succ_mul]; omega
    have small : ∃ M : ℕ, ∀ n gs p, Fits n k gs p → p.length ≤ m → ¬AllLong p → n ≤ M := by
      by_cases hm : m = 0
      · subst m; exact ⟨0, by intro n gs p h hl; simp at hl; simp [hl, AllLong]⟩
      obtain ⟨M, hM⟩ := ih (m - 1) (by omega) k' hk'
      refine ⟨M, fun n gs p h hl ha => ?_⟩
      obtain ⟨us, he, hg, hs⟩ := exists_absorb p gs k h.len h.small
      have hu : (p.filter isLong).length < p.length := by
        have ht := List.length_filter_le isLong p
        by_contra! hz
        have hw : p.filter isLong = p := (List.filter_sublist (p := isLong) (l := p)).eq_of_length
          (by omega)
        apply ha
        intro w hw'
        rw [← hw] at hw'
        simpa [isLong] using (List.mem_filter.mp hw').2
      refine hM n us (p.filter isLong) ⟨hg, he.trans h.row_eq, ?_, evenSums_filter
        (fun f hf => h.even f hf.1)⟩ (by omega)
      intro g hg'; exact (hs g hg').trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨M, hM⟩ := small
    obtain ⟨t, ht⟩ := finite_gaps m k
    have bound (n : ℕ) (gs p : Parts) (h : Fits n k gs p) (hl : p.length ≤ m)
        (u : Finset Parts) (hu : ∀ z ∈ t, z ∉ u → Seen z p gs) : n ≤ M + 3 + u.card := by
      induction n generalizing gs p u with
      | zero => omega
      | succ n hrec =>
        by_cases ha : AllLong p
        · by_cases hn : 3 ≤ n
          · obtain ⟨vs, hv, htr⟩ := exists_descent h hk hn ha
            have hin : gs ∈ u := by
              by_contra hg; exact not_seen gs p (hu gs (ht gs (by rw [h.len]; omega) h.small) hg)
            have hprev := hrec vs (p.map core) hv (by simpa) (u.erase gs) (by
              intro z hz hne
              by_cases he : z = gs
              · subst z; exact ⟨p, _, core, 0, h.even, odd_gaps h, core_invRev, rfl, htr⟩
              · exact seen_step (hu z hz (fun hh => hne (Finset.mem_erase.mpr ⟨he, hh⟩))) htr)
            have hh := Finset.card_erase_add_one hin
            omega
          · omega
        · have hh := hM _ _ _ h hl ha; omega
    exact ⟨M + 3 + t.card, fun n gs p h hl => bound n gs p h hl t (fun _ hz hn => (hn hz).elim)⟩

/-- For every `k` some term of the witness is not a product of at most `k` commutators. -/
private lemma exists_not_commWidthLE (k : ℕ) : ∃ i, ¬ CommWidthLE (witness i) k := by
  let m := 36 * k + 19
  let b := (m + 1) * (264 + 132)
  have hb : 264 ≤ b := by unfold b; rw [Nat.succ_mul]; omega
  obtain ⟨N, hN⟩ := exists_row_bound m b hb
  refine ⟨N + 1, fun h => ?_⟩
  obtain ⟨p, he, hd, hl⟩ := exists_parts_of_commWidthLE h
  change p.length ≤ m at hl
  let gs : Parts := List.replicate (p.length + 1) []
  have hg : gs.length = p.length + 1 := List.length_replicate
  have hw (l : Parts) : weave (List.replicate (l.length + 1) []) l = l.flatten := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.length_cons, List.replicate_succ, weave, ih]; rfl
  have hs : GapsLE 264 gs := by
    intro g hg'; have eq := (List.mem_replicate.mp hg').2; rw [eq]; decide
  obtain ⟨us, hu, hlen, hsmall⟩ := exists_absorb p gs 264 hg hs
  exact Nat.not_succ_le_self N (hN (N + 1) us (p.filter isLong)
    ⟨hlen, hu.trans ((hw p).trans he), fun g h' => (hsmall g h').trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl)), evenSums_filter hd⟩
    ((List.length_filter_le _ _).trans hl))

/-- If a sequence is trivial in the abelianization, its terms are products of a bounded number of
commutators. -/
private lemma exists_commWidthLE (x : ℕ → F₄) (h : Group.Abelianization.of x = 1) :
    ∃ k, ∀ i, CommWidthLE (x i) k := by
  rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, commutator_eq_closure] at h
  have step (u v y : ℕ → F₄) (hy : ∃ k, ∀ i, CommWidthLE (y i) k) :
      ∃ k, ∀ i, CommWidthLE ((⁅u, v⁆ * y) i) k := by
    obtain ⟨k, hk⟩ := hy
    refine ⟨k + 1, fun i => ?_⟩
    obtain ⟨l, hl, he⟩ := hk i
    refine ⟨(u i, v i) :: l, Nat.succ_le_succ hl, ?_⟩
    rw [List.map_cons, List.prod_cons, he]
    rfl
  induction h using Subgroup.closure_induction_left with
  | one => exact ⟨0, fun i => ⟨[], le_rfl, rfl⟩⟩
  | mul_left x hx y _ ih =>
    obtain ⟨u, v, rfl⟩ := hx
    exact step u v y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨u, v, rfl⟩ := hx
    rw [commutatorElement_inv]
    exact step v u y ih

/--
**Abelianized Cartesian powers of free groups can have torsion.** For some integer $n \ge 2$, the
abelianization of the unrestricted (Cartesian) product $F_n^{\mathbb{N}}$ of countably many copies
of the free group $F_n$ of rank $n$ contains a nontrivial element of finite order. That is, the
torsion-freeness asked for in Kourovka Problem 13.18 fails.

The Kourovka Archive answers 13.18 "No, it may contain elements of order 2" (O. Kharlampovich and
A. Myasnikov, 2001).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of
Solved Problems, Problem 13.18 (A. M. Gaglione, D. Spellman); resolution: O. Kharlampovich and A.
Myasnikov, in: Knots, braids, and mapping class groups (New York, 1998), Amer. Math. Soc., 2001,
77-83, Kourovka Archive, Problem 13.18: No, it may contain elements of order 2.
-/
theorem cartesianPowerAbelianizationTorsionFree_refuted :
    ¬ cartesianPowerAbelianizationTorsionFree := by
  intro h
  have h1 : Group.Abelianization.of witness = 1 := by
    by_contra hn
    exact h 4 (by decide) _ hn (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨2, by decide, abelianization_witness_sq⟩)
  obtain ⟨k, hk⟩ := exists_commWidthLE _ h1
  obtain ⟨i, hi⟩ := exists_not_commWidthLE k
  exact hi (hk i)

end MathlibExt.GroupTheory.FreeGroupPowerAbelianizationKourovka13Problem18Wanted
