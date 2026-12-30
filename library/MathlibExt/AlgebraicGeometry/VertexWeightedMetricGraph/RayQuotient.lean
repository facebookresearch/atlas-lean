/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Travel

/-!
# The quotient attaching rays

A point of the quotient remembers a base point in the core and a height in each ray.
At most one of these heights can be nonzero. Together the base and heights distinguish
all points, even for rays attached at the same point of the core.
-/

@[expose] public noncomputable section
open scoped NNReal
namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

/-- **Ray attachment quotient.** Identify the zero of each ray with its specified core point. -/
def RaySpace {X : Type} {n : ℕ} (a : Fin n → X) := Quot (Relation.EqvGen (LegGluing X n a))

namespace RaySpace

variable {X : Type} {n : ℕ} (a : Fin n → X)

/-- **Ray quotient map.** Send a raw point in the core or on a ray to its quotient class. -/
def mk (p : LegPoints X n) : RaySpace a := Quot.mk _ p

/-- **Zero height gluing.** The start of a ray is its core attachment point. -/
theorem at_zero (i : Fin n) : mk a (.inr (i, 0)) = mk a (.inl (a i)) :=
  Quot.sound (.rel _ _ ⟨i, rfl, rfl⟩)

/-- **Ray coordinates.** A core point has zero height everywhere. A point on ray $i$ has
base the attachment point and height zero except in coordinate $i$. -/
def coord : RaySpace a → X × (Fin n → ℝ) :=
  Quot.lift (Sum.elim (fun x => (x, fun _ => 0)) (fun (p : Fin n × ℝ≥0) =>
    (a p.1, fun j => if j = p.1 then (p.2 : ℝ) else 0))) fun u v h => by
      induction h with
      | rel u v h =>
        obtain ⟨i, rfl, rfl⟩ := h
        simp
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

private theorem ray_eq_core (x : X) (i : Fin n) (s : ℝ≥0)
    (h : coord a (mk a (.inr (i, s))) = coord a (mk a (.inl x))) :
    mk a (.inr (i, s)) = mk a (.inl x) := by
  have hb : a i = x := congrArg Prod.fst h
  have ht := congrFun (congrArg Prod.snd h) i
  change (if i = i then (s : ℝ) else 0) = 0 at ht
  have hz : s = 0 := NNReal.coe_eq_zero.mp (by simpa using ht)
  subst s
  exact (at_zero a i).trans (congrArg (fun z => mk a (.inl z)) hb)

/-- **Faithfulness of ray coordinates.** The base and the ray heights determine a point uniquely. -/
theorem coord_injective : Function.Injective (coord a) := by
  intro x y
  induction x using Quot.inductionOn with
  | _ p =>
    induction y using Quot.inductionOn with
    | _ q =>
      rcases p with u | ⟨i, s⟩ <;> rcases q with v | ⟨j, t⟩ <;> intro h
      · exact congrArg (fun z => mk a (.inl z)) (congrArg Prod.fst h)
      · exact (ray_eq_core a u j t h.symm).symm
      · exact ray_eq_core a v i s h
      · have hi := congrFun (congrArg Prod.snd h) i
        change (if i = i then (s : ℝ) else 0) = (if i = j then (t : ℝ) else 0) at hi
        by_cases hij : i = j
        · subst j
          have he : s = t := NNReal.eq (by simpa using hi)
          cases he
          rfl
        · have hj := congrFun (congrArg Prod.snd h) j
          change (if j = i then (s : ℝ) else 0) = (if j = j then (t : ℝ) else 0) at hj
          have hs : s = 0 := NNReal.coe_eq_zero.mp (by simpa [hij] using hi)
          have ht : t = 0 := NNReal.coe_eq_zero.mp (by simpa [Ne.symm hij] using hj.symm)
          have hb : a i = a j := congrArg Prod.fst h
          subst s
          subst t
          exact (at_zero a i).trans <|
            (congrArg (fun z => mk a (.inl z)) hb).trans (at_zero a j).symm

end RaySpace
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
