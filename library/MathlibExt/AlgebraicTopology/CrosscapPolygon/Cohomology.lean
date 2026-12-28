/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import MathlibExt.AlgebraicTopology.OrderedPolygonCochains
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Mod-two cochains on the polygon with paired sides in the same direction

The boundary word is the product of the squares of the $g$ rim loops. Each pair of sides
contributes two triangles to the cone from the center. The radial edge between the two
triangles is internal to that pair; the next radial edge starts the next pair, cyclically.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  Example 2.37, p. 141 and §3.2, Example 3.8, p. 208. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits

namespace AlgebraicTopology.CrosscapPolygon

abbrev F := ZMod 2

inductive Edge (g : ℕ)
  | rim (j : Fin g)
  | ray (j : Fin g) (second : Bool)
  deriving DecidableEq

abbrev Triangle (g : ℕ) := Fin g × Bool

variable {g : ℕ}

@[expose] def start : Edge g → Bool
  | .rim _ => true
  | .ray .. => false

@[expose] def front (t : Triangle g) : Edge g := .ray t.1 t.2
@[expose] def back (t : Triangle g) : Edge g := .rim t.1
@[expose] def diagonal (t : Triangle g) : Edge g :=
  if t.2 then .ray (finRotate g t.1) false else .ray t.1 true

/-- **Face presentation of the crosscap polygon.** The polygon with boundary word
$a_1^2\cdots a_g^2$ has one center and one rim vertex after identifying its paired sides.
Coning its sides gives two triangles and two radial edges for each of the $g$ rim loops.
For $g\geq1$ these are the ordered cells of the nonorientable surface polygon, with no cells
above dimension two. At $g=0$ this presentation only has the two vertices.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Example 2.37, p. 141 and §3.2, Example 3.8, p. 208, for positive genus. -/
@[expose] def Cells (g : ℕ) : ℕ → Type
  | 0 => Bool
  | 1 => Edge g
  | 2 => Triangle g
  | _ + 3 => Empty

@[expose] def face : {n : ℕ} → Fin (n + 2) → Cells g (n + 1) → Cells g n
  | 0, i, e => ![true, start e] i
  | 1, i, t => ![back t, diagonal t, front t] i
  | _ + 2, _, e => e.elim

-- The face identities include the repeated rim vertex, without treating a triangle as
-- determined by its vertex set.
lemma face_identity {n : ℕ} (i j : Fin (n + 2)) (h : i ≤ j) (x : Cells g (n + 2)) :
    face i (face j.succ x) = face j (face i.castSucc x) := by
  cases n with
  | zero =>
    obtain ⟨k, b⟩ := x
    cases b <;> fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  | succ n => exact x.elim

variable (g)

@[expose] def d₀ : (Bool → F) →+ (Edge g → F) :=
  OrderedPolygonCochains.dZero F (fun _ => true) start

@[expose] def d₁ : (Edge g → F) →+ (Triangle g → F) :=
  OrderedPolygonCochains.dOne F (fun t k => face (n := 1) k t)

@[expose] def cochains : ShortComplex AddCommGrpCat.{0} :=
  OrderedPolygonCochains.complex (E := Edge g) (T := Triangle g) F (fun _ => true) start
    (fun t k => face (n := 1) k t) (fun _ => rfl) (fun _ => rfl)
    (by rintro ⟨j, b⟩; cases b <;> rfl)

abbrev Cocycles := (d₁ g).ker
abbrev HOne := Cocycles g ⧸ (cochains g).abToCycles.range
abbrev HTwo := (Triangle g → F) ⧸ (d₁ g).range
abbrev classOne (w : Cocycles g) : HOne g := QuotientAddGroup.mk w
abbrev classTwo (w : Triangle g → F) : HTwo g := QuotientAddGroup.mk w

def firstModelIso : (cochains g).homology ≅ AddCommGrpCat.of (HOne g) := (cochains g).abHomologyIso
def secondModelIso : cokernel (cochains g).g ≅ AddCommGrpCat.of (HTwo g) :=
  AddCommGrpCat.cokernelIsoQuotient _

private def outer : Cocycles g →+ (Fin g → F) where
  toFun u j := u.val (.rim j)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cocycle_on_pair (u : Cocycles g) (j : Fin g) :
    u.val (.ray j true) = u.val (.ray j false) + u.val (.rim j) ∧
      u.val (.ray (finRotate g j) false) = u.val (.ray j false) := by
  have h₀ := congrFun u.property (j, false)
  have h₁ := congrFun u.property (j, true)
  change u.val (.rim j) - u.val (.ray j true) + u.val (.ray j false) = 0 at h₀
  change u.val (.rim j) - u.val (.ray (finRotate g j) false) + u.val (.ray j true) = 0 at h₁
  have he : u.val (.ray j true) = u.val (.ray j false) + u.val (.rim j) := by
    linear_combination -h₀
  refine ⟨he, ?_⟩
  have h : u.val (.rim j) + u.val (.rim j) = 0 := CharTwo.add_self_eq_zero _
  linear_combination -h₁ - h₀ + h

@[expose] def normalized (v : Fin g → F) : Cocycles g :=
  ⟨fun e => match e with
    | .rim j | .ray j true => v j
    | .ray _ false => 0, by
    funext ⟨j, b⟩
    cases b <;> simp [d₁, face, front, back, diagonal, CharTwo.add_self_eq_zero]⟩

private lemma outer_kernel : (cochains g).abToCycles.range = (outer g).ker := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : IsEmpty (Edge 0) := ⟨fun e => by cases e <;> exact Fin.elim0 ‹_›⟩
    ext u
    have hu : u = 0 := Subtype.ext (funext fun e => isEmptyElim e)
    subst hu
    exact iff_of_true (zero_mem _) (zero_mem _)
  have : NeZero g := ⟨hg.ne'⟩
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    funext j
    exact sub_self _
  · intro h
    have hr (j : Fin g) : u.val (.rim j) = 0 := congrFun h j
    have hbase (j : Fin g) : u.val (.ray j false) = u.val (.ray 0 false) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne g)
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have h' := (cocycle_on_pair _ u i.castSucc).2
        rw [show finRotate (n + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt] at h'
        exact h'.trans ih
    refine ⟨fun b => if b then u.val (.ray 0 false) else 0, Subtype.ext (funext fun e => ?_)⟩
    cases e with
    | rim j => exact (sub_self _).trans (hr j).symm
    | ray j b =>
      change u.val (.ray 0 false) - 0 = u.val (.ray j b)
      cases b <;> simp [hbase, (cocycle_on_pair g u j).1, hr]

/-- **First cohomology of the crosscap polygon modulo two.** For the polygon of genus
$g$ with attaching word $a_1^2\cdots a_g^2$, evaluating a one-cocycle on the $g$ oriented
rim loops identifies its first cohomology with $(\mathbb Z/2)^g$. At $g=0$ both sides are
trivial.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Example 2.37, p. 141 and §3.2, Example 3.8, p. 208, for positive genus;
that is the special case $g\geq1$. -/
def firstCoordinate : HOne g ≃+ (Fin g → F) := by
  let B : AddSubgroup (Cocycles g) := (cochains g).abToCycles.range
  have he : B = (outer g).ker := outer_kernel g
  exact (QuotientAddGroup.quotientAddEquivOfEq he).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (outer g) fun v => ⟨normalized g v, rfl⟩)

lemma firstCoordinate_class (u : Cocycles g) :
    firstCoordinate g (classOne g u) = fun j => u.val (.rim j) := by rfl

variable {g} in
private def next : Triangle g ≃ Triangle g where
  toFun t := if t.2 then (finRotate g t.1, false) else (t.1, true)
  invFun t := if t.2 then (t.1, false) else ((finRotate g).symm t.1, true)
  left_inv := by rintro ⟨j, b⟩; cases b <;> simp [-finRotate_apply, -finRotate_symm_apply]
  right_inv := by rintro ⟨j, b⟩; cases b <;> simp [-finRotate_apply, -finRotate_symm_apply]

private lemma diagonal_eq (t : Triangle g) : diagonal t = front (next t) := by
  rcases t with ⟨j, b⟩; cases b <;> rfl

private def total : (Triangle g → F) →+ F := ∑ t, Pi.evalAddMonoidHom _ t

private lemma total_apply (w : Triangle g → F) : total g w = ∑ t, w t := by
  simp [total, AddMonoidHom.finsetSum_apply]

private lemma total_d₁ (w : Edge g → F) : total g (d₁ g w) = 0 := by
  rw [total_apply]
  change ∑ t : Triangle g, (w (back t) - w (diagonal t) + w (front t)) = 0
  simp_rw [diagonal_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp next (fun t => w (front t))]
  rw [sub_add_cancel, Fintype.sum_prod_type]
  simp [back, show (2 : F) = 0 by decide]

private def onClass : HTwo g →+ F := QuotientAddGroup.lift _ (total g) (by
  rintro _ ⟨w, rfl⟩
  exact total_d₁ g w)

private lemma single_step (t : Triangle g) (r : F) :
    classTwo g (Pi.single (next t) r) = classTwo g (Pi.single t r) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  let w : Edge g → F := fun e => match e with
    | .rim _ => 0
    | .ray j b => (Pi.single (next t) r : Triangle g → F) (j, b)
  refine ⟨w, funext fun u => ?_⟩
  change w (back u) - w (diagonal u) + w (front u) = _
  rw [diagonal_eq]
  change 0 - (Pi.single (next t) r : Triangle g → F) (next u) +
      (Pi.single (next t) r : Triangle g → F) u =
    (Pi.single (next t) r : Triangle g → F) u - (Pi.single t r : Triangle g → F) u
  classical
  simp [Pi.single_apply, next.injective.eq_iff, sub_eq_neg_add]

private lemma single_constant [NeZero g] (t : Triangle g) (r : F) :
    classTwo g (Pi.single t r) = classTwo g (Pi.single (0, false) r) := by
  have h (j : Fin g) : classTwo g (Pi.single (j, false) r) =
      classTwo g (Pi.single (0, false) r) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne g)
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h₀ := single_step _ (i.castSucc, false) r
      have h₁ := single_step _ (i.castSucc, true) r
      change classTwo _ (Pi.single (finRotate (n + 1) i.castSucc, false) r) = _ at h₁
      rw [show finRotate (n + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt] at h₁
      exact h₁.trans (h₀.trans ih)
  rcases t with ⟨j, b⟩
  cases b
  · exact h j
  · exact (single_step g (j, false) r).trans (h j)

/-- **Mod-two orientation coordinate of the crosscap polygon.**
For positive genus $g$, summing the values on all $2g$ triangles of the coned polygon gives
an additive isomorphism from second cohomology with coefficients in $\mathbb Z/2$ to
$\mathbb Z/2$. The class of a cochain supported on any single triangle corresponds to its value.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.8, p. 208; the coordinate uses the sum of the triangles. -/
def orientationCoordinate [NeZero g] : HTwo g ≃+ F :=
  AddEquiv.ofBijective (onClass g) (by
    let η := (QuotientAddGroup.mk' (d₁ g).range).comp
      (AddMonoidHom.single (fun _ : Triangle g => F) (0, false))
    have left (c : HTwo g) : η (onClass g c) = c := by
      refine Quotient.inductionOn' c fun w => ?_
      change η (total g w) = classTwo g w
      rw [total_apply, map_sum]
      have h (t : Triangle g) : η (w t) = classTwo g (Pi.single t (w t)) :=
        (single_constant g t (w t)).symm
      simp_rw [h]
      change ∑ t, (QuotientAddGroup.mk' (d₁ g).range) (Pi.single t (w t)) = _
      rw [← map_sum, Finset.univ_sum_single]
      rfl
    refine ⟨Function.LeftInverse.injective left, fun r => ⟨η r, ?_⟩⟩
    change total g (Pi.single (0, false) r) = r
    rw [total_apply]; simp)

lemma orientationCoordinate_class [NeZero g] (w : Triangle g → F) :
    orientationCoordinate g (classTwo g w) = ∑ t, w t := total_apply g w

end AlgebraicTopology.CrosscapPolygon
