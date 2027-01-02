/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import MathlibExt.AlgebraicTopology.PolygonAttachment.Model
import MathlibExt.NumberTheory.ModularForms.CupPairing.OrbitSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cup squares in the polygonal model of a degree-m attachment to the circle

The ordered triangles of a coned polygon have a common outer edge after the boundary edges
are identified cyclically. We use its simplicial cochains directly, not a cellular diagonal
on the smaller CW presentation. There are no simplices above dimension two.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Example 3.9, pp. 208–209. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits

namespace AlgebraicTopology.PolygonAttachment

variable (m : ℕ)

@[expose] def d₀ : (Bool → ZMod m) →+ (Edge m → ZMod m) where
  toFun u e := u ((model m).δ (n := 0) 0 e) - u ((model m).δ (n := 0) 1 e)
  map_zero' := by ext; exact sub_self (0 : ZMod m)
  map_add' _ _ := by ext; simp; abel

@[expose] def d₁ : (Edge m → ZMod m) →+ (ZMod m → ZMod m) where
  toFun w i := w (face m i 0) - w (face m i 1) + w (face m i 2)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; abel

private lemma d₁_d₀ (u : Bool → ZMod m) : d₁ m (d₀ m u) = 0 := by
  ext i
  change u true - u true - (u true - u false) + (u true - u false) = 0
  abel

@[expose] def cochainSequence : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (d₀ m)) (AddCommGrpCat.ofHom (d₁ m)) (by
    apply ConcreteCategory.ext_apply
    exact d₁_d₀ m)

def zerothCoordinate : (d₀ m).ker ≃+ ZMod m where
  toFun u := u.val true
  invFun r := ⟨fun _ => r, funext fun _ => sub_self r⟩
  left_inv u := by
    apply Subtype.ext
    funext b
    cases b with
    | false => exact sub_eq_zero.mp (congrFun u.property (some 0))
    | true => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

abbrev OneCocycles := (d₁ m).ker

abbrev toCycles : (Bool → ZMod m) →+ OneCocycles m := (cochainSequence m).abToCycles

abbrev HOne := OneCocycles m ⧸ (toCycles m).range
abbrev HTwo := (ZMod m → ZMod m) ⧸ (d₁ m).range

def firstModelIso : (cochainSequence m).homology ≅ AddCommGrpCat.of (HOne m) :=
  (cochainSequence m).abHomologyIso

def secondModelIso : cokernel (cochainSequence m).g ≅ AddCommGrpCat.of (HTwo m) :=
  AddCommGrpCat.cokernelIsoQuotient _

abbrev class₁ (w : OneCocycles m) : HOne m := QuotientAddGroup.mk w
abbrev class₂ (w : ZMod m → ZMod m) : HTwo m := QuotientAddGroup.mk w

private def rim : OneCocycles m →+ ZMod m := (Pi.evalAddMonoidHom _ none).comp (d₁ m).ker.subtype

private lemma radial (w : OneCocycles m) (i : ZMod m) :
    w.val (some i) = w.val (some 0) + i * w.val none := by
  have step (j : ZMod m) : w.val (some (j + 1)) = w.val (some j) + w.val none := by
    have h := congrFun w.property j
    change w.val none - w.val (some (j + 1)) + w.val (some j) = 0 at h
    linear_combination -h
  have h (k : ℤ) : w.val (some (k : ZMod m)) = w.val (some 0) + (k : ZMod m) * w.val none := by
    refine Int.induction_on k ?_ ?_ ?_
    · simp
    · intro i ih
      rw [Int.cast_add, Int.cast_one, step, ih]; ring
    · intro i ih
      have hj : (((-(i : ℤ) - 1 : ℤ)) : ZMod m) + 1 = ((-(i : ℤ) : ℤ) : ZMod m) := by
        push_cast; ring
      have hc : (((-(i : ℤ) - 1 : ℤ)) : ZMod m) = ((-(i : ℤ) : ℤ) : ZMod m) - 1 := by
        push_cast; ring
      have := step (((-(i : ℤ) - 1 : ℤ)) : ZMod m)
      rw [hj, ih] at this
      linear_combination -this - w.val none * hc
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  exact h k

@[expose] def standard (t : ZMod m) : OneCocycles m :=
  ⟨fun e => e.elim t (fun i => i * t), by
    ext i
    change t - (i + 1) * t + i * t = 0
    ring⟩

private lemma rim_kernel : (toCycles m).range = (rim m).ker := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    exact sub_self _
  · intro h
    change w.val none = 0 at h
    refine ⟨fun b => if b then w.val (some 0) else 0, Subtype.ext (funext fun e => ?_)⟩
    cases e with
    | none => exact (sub_self _).trans h.symm
    | some i =>
      change (w.val (some 0) - 0) = w.val (some i)
      rw [radial m w i, h, mul_zero, add_zero, sub_zero]

/-- **First cohomology of the polygonal attachment.** In the polygon model all the outer edges
are identified and the radial edges, one for each element of $\mathbb Z/m$, remain distinct.
With coefficients in $\mathbb Z/m$, evaluation of a degree-one cocycle on the outer edge
identifies the first cohomology group with $\mathbb Z/m$. No assumption $m>0$ is needed: for
$m=0$ the same formulas describe the infinite diagram of `model 0`, with coefficients in
$\mathbb Z/0=\mathbb Z$. The $m$-gon with $m>0$ sides is the special case treated by Hatcher.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.9, pp. 208–209, for the case $m>0$. -/
def firstCoordinate : HOne m ≃+ ZMod m :=
  (QuotientAddGroup.quotientAddEquivOfEq (rim_kernel m)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (rim m) (fun t => ⟨standard m t, rfl⟩))

lemma firstCoordinate_class (w : OneCocycles m) :
    firstCoordinate m (class₁ m w) = w.val none := by rfl

-- The Alexander–Whitney front and back edges of the i-th triangle are its second
-- and zeroth faces, respectively.
@[expose] def triangleCup (u v : Edge m → ZMod m) (i : ZMod m) : ZMod m :=
  u (face m i 2) * v (face m i 0)

/-- **Cup product of two degree-one classes in the polygon model.**
The ordered triangles of the cyclically identified $m$-gon give a product from two first
cohomology classes with $\mathbb Z/m$ coefficients to second cohomology. On each triangle
it multiplies the first cocycle's value on the front radial edge by the second cocycle's value
on the back outer edge, and takes the class of the resulting two-cochain. No assumption $m>0$
is needed for the class to depend only on the two degree-one classes; for $m=0$ the same formula
is the product on the infinite diagram of `model 0`. The $m$-gon with $m>0$ sides is the special
case treated by Hatcher.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, pp. 206 and 209 (Example 3.9), for the case $m>0$. -/
def cup (a b : HOne m) : HTwo m :=
  Quotient.liftOn₂' a b (fun u v : OneCocycles m => class₂ m (triangleCup m u.val v.val)) (by
    intro u v u' v' hu hv
    have key : ∀ w w' : OneCocycles m, -w + w' ∈ (toCycles m).range →
        w'.val none = w.val none := by
      intro w w' h
      rw [rim_kernel] at h
      change -w.val none + w'.val none = 0 at h
      linear_combination h
    have eu := key u u' ((QuotientAddGroup.eq (s := (toCycles m).range)).mp (Quotient.sound' hu))
    have ev := key v v' ((QuotientAddGroup.eq (s := (toCycles m).range)).mp (Quotient.sound' hv))
    apply (QuotientAddGroup.eq (s := (d₁ m).range)).mpr
    refine ⟨fun e => e.elim ((u'.val (some 0) - u.val (some 0)) * v.val none) (fun _ => 0),
      funext fun i => ?_⟩
    change (u'.val (some 0) - u.val (some 0)) * v.val none - 0 + 0 =
      -(u.val (some i) * v.val none) + u'.val (some i) * v'.val none
    rw [radial m u i, radial m u' i, eu, ev]
    ring)

lemma cup_class (u v : OneCocycles m) :
    cup m (class₁ m u) (class₁ m v) = class₂ m (triangleCup m u.val v.val) := by rfl

abbrev alpha := class₁ m (standard m 1)
@[simp] lemma firstCoordinate_alpha : firstCoordinate m (alpha m) = 1 := by rfl

variable [NeZero m]

private def total : (ZMod m → ZMod m) →+ ZMod m :=
  ∑ i : ZMod m, Pi.evalAddMonoidHom _ i

private lemma total_apply (w : ZMod m → ZMod m) : total m w = ∑ i, w i := by
  simp [total, AddMonoidHom.finsetSum_apply]

private lemma sum_range_mod (w : ZMod m → ZMod m) :
    ∑ k ∈ Finset.range m, w k = ∑ i : ZMod m, w i := by
  simpa using (ModularCurve.CupPairing.OrbitSum.sum_zmod_cast m
    (fun j : ℤ ↦ w (j : ZMod m))).symm

private lemma prefix_step (w : ZMod m → ZMod m) (hw : total m w = 0) (i : ZMod m) :
    let p := fun j : ZMod m => ∑ k ∈ Finset.range j.val, w k
    p (i + 1) = p i + w i := by
  intro p
  have cast : (i.val : ZMod m) = i := ZMod.natCast_zmod_val _
  have h := i.val_lt
  by_cases e : i.val + 1 = m
  · have hz : i + 1 = 0 := by
      calc i + 1 = ((i.val + 1 : ℕ) : ZMod m) := by simp [cast]
           _ = (m : ZMod m) := congrArg (fun k : ℕ => (k : ZMod m)) e
           _ = 0 := ZMod.natCast_self _
    have hs := (sum_range_mod m w).trans ((total_apply m w).symm.trans hw)
    have hs := (congrArg (fun j => ∑ k ∈ Finset.range j, w (k : ZMod m)) e).trans hs
    rw [Finset.sum_range_succ, cast] at hs
    simpa [p, hz] using hs.symm
  · have hv : (i + 1).val = i.val + 1 := by
      conv_lhs => rw [← cast, ← Nat.cast_succ]
      exact ZMod.val_natCast_of_lt (by omega)
    simp only [p, hv, Finset.sum_range_succ, cast]

private lemma total_kernel : (d₁ m).range = (total m).ker := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    rw [AddMonoidHom.mem_ker, total_apply]
    change (∑ i : ZMod m, (v none - v (some (i + 1)) + v (some i))) = 0
    have shift := Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) (fun i => v (some i))
    simp only [Equiv.coe_addRight] at shift
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, shift, ZMod.card, nsmul_eq_mul]
  · intro h
    let p := fun j : ZMod m => ∑ k ∈ Finset.range j.val, w k
    refine ⟨fun e => e.elim 0 (fun i => -p i), funext fun i => ?_⟩
    change 0 - -p (i + 1) + -p i = w i
    have he := prefix_step m w h i
    change p (i + 1) = p i + w i at he
    rw [he]; abel

/-- **Second cohomology of the polygonal attachment.** With $\mathbb Z/m$ coefficients the
sum of the values of a two-cochain on the $m>0$ ordered triangles identifies its cohomology
class with an element of $\mathbb Z/m$. Every element occurs, and two cochains have the same
class exactly when their sums agree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.9, p. 209. -/
def secondCoordinate : HTwo m ≃+ ZMod m :=
  (QuotientAddGroup.quotientAddEquivOfEq (total_kernel m)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (total m) (fun t =>
      ⟨Pi.single 0 t, by rw [total_apply]; simp⟩))

lemma secondCoordinate_class (w : ZMod m → ZMod m) : secondCoordinate m (class₂ m w) = ∑ i, w i :=
  total_apply m w

private lemma total_cup (u v : OneCocycles m) :
    (∑ i, triangleCup m u.val v.val i) = (∑ i : ZMod m, i) * u.val none * v.val none := by
  change (∑ i : ZMod m, u.val (some i) * v.val none) = _
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod m))) rfl
    (fun i _ => congrArg (· * v.val none) (radial m u i))
  rw [h]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  simp [ZMod.card, nsmul_eq_mul, Finset.sum_mul]

lemma cup_coordinate (a b : HOne m) : secondCoordinate m (cup m a b) =
    (∑ i : ZMod m, i) * firstCoordinate m a * firstCoordinate m b := by
  refine Quotient.inductionOn₂' a b (fun u v => ?_)
  change secondCoordinate m (cup m (class₁ m u) (class₁ m v)) = _
  rw [cup_class, secondCoordinate_class, total_cup]
  rfl

private lemma residue_sum : (∑ i : ZMod m, i) =
    if Even m then ((m / 2 : ℕ) : ZMod m) else 0 := by
  classical
  have hs : (∑ i : ZMod m, i) = ((m * (m - 1) / 2 : ℕ) : ZMod m) := by
    rw [← sum_range_mod m (fun i => i), ← Finset.sum_range_id]
    simp
  rw [hs]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have he : m * (m - 1) = (k * (m - 1)) * 2 := by rw [hk]; ring
    have hp : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hz : (k : ZMod m) + k = 0 := by rw [← Nat.cast_add, ← hk, ZMod.natCast_self]
    rw [he, Nat.mul_div_cancel _ (by decide), show m / 2 = k by omega, Nat.cast_mul,
      Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub, mul_neg_one]
    exact neg_eq_of_add_eq_zero_left hz
  · have ho : m % 2 = 1 := by simpa [Nat.even_iff] using h
    have he : m * (m - 1) = (m * (m / 2)) * 2 := by
      rw [show m - 1 = m / 2 * 2 by omega]; ring
    rw [he, Nat.mul_div_cancel _ (by decide), Nat.cast_mul, ZMod.natCast_self, zero_mul]

abbrev beta := (secondCoordinate m).symm 1

/-- **Cup square in the polygonal model of the degree-m attachment.**
Give the polygonal attachment coefficients in $\mathbb Z/m$, where $m>0$. Let $\alpha$ be the
first cohomology class with outer edge value one and let $\beta$ be the second cohomology class
with total triangle value one. Then $\alpha\smile\alpha$ is zero for odd $m$ and is
$(m/2)\beta$ for even $m$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.9, pp. 208–209. -/
theorem cup_square : cup m (alpha m) (alpha m) = if Even m then (m / 2) • beta m else 0 := by
  classical
  apply (secondCoordinate m).injective
  rw [cup_coordinate, alpha, firstCoordinate_class]
  change (∑ i : ZMod m, i) * 1 * 1 = _
  rw [mul_one, mul_one, residue_sum]
  split_ifs <;> simp [beta, nsmul_eq_mul]

@[simp] lemma secondCoordinate_beta : secondCoordinate m (beta m) = 1 :=
  (secondCoordinate m).apply_symm_apply 1

lemma cup_square_order (hm : Even m) : addOrderOf (cup m (alpha m) (alpha m)) = 2 := by
  rw [← (secondCoordinate m).addOrderOf_eq (cup m _ _), cup_square, ite_eq_left hm,
    map_nsmul, secondCoordinate_beta, nsmul_eq_mul, mul_one]
  obtain ⟨k, he⟩ := hm
  have hk : 0 < k := by have := NeZero.pos m; omega
  have hd : k ∣ m := ⟨2, by omega⟩
  rw [show m / 2 = k by omega, ZMod.addOrderOf_coe k (NeZero.ne m), Nat.gcd_eq_right hd]
  exact Nat.div_eq_of_eq_mul_left hk (by omega)

end AlgebraicTopology.PolygonAttachment
