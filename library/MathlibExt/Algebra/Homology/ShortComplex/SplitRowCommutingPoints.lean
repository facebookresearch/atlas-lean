/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowCommutatorCoordinates
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Points on which two split-row actions commute

Let s split S in a preadditive category, and let f,g:S→S. For a source P,
the subgroup K₂(P) consists of x:P→S₂ with x⋆f₂⋆g₂=x⋆g₂⋆f₂. It is the native
kernel of postcomposition by f₂⋆g₂-g₂⋆f₂. Write K₁(P) for the kernel of
postcomposition by f₁⋆g₁-g₁⋆f₁ on Hom(P,S₁).

The inclusion S.f maps K₁(P) into K₂(P), and the last map S.g maps K₂(P) into
Hom(P,S₃). Their kernel-image equality follows from the splitting and the
point commutator criterion. This describes commuting lifts without imposing
commutation on f and g or adding an endpoint-fiber constructor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Splitting

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C] {S : ShortComplex C}

/-- The commuting points are the kernel of the middle endpoint commutator.
\(K_2(P)=\ker(x\mapsto x\star(f_2g_2-g_2f_2))\).

Source: derived here. -/
def commutingPointSubgroup (f g : S ⟶ S) (P : C) : AddSubgroup (P ⟶ S.X₂) :=
  (Preadditive.rightComp P (f.τ₂ ≫ g.τ₂ - g.τ₂ ≫ f.τ₂)).ker

/-- Membership means that the two ordered middle actions agree on the point.
\(x\in K_2(P)\Longleftrightarrow (x\star f_2)\star g_2=(x\star g_2)\star f_2\).

Source: derived here. -/
theorem mem_commutingPointSubgroup_iff
    (f g : S ⟶ S) (P : C) (x : P ⟶ S.X₂) :
    x ∈ commutingPointSubgroup f g P ↔
      (x ≫ f.τ₂) ≫ g.τ₂ = (x ≫ g.τ₂) ≫ f.τ₂ := by
  change x ≫ (f.τ₂ ≫ g.τ₂ - g.τ₂ ≫ f.τ₂) = 0 ↔ _
  rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, sub_eq_zero]

/-- Source precomposition retains the commuting-point subgroup.
For \(u:Q\to P\), \(u\star K_2(P)\subseteq K_2(Q)\).

Source: derived here. -/
theorem commutingPointSubgroup_precompose
    (f g : S ⟶ S) {P Q : C} (u : Q ⟶ P) :
    commutingPointSubgroup f g P ≤
      (commutingPointSubgroup f g Q).comap (Preadditive.leftComp S.X₂ u) := by
  intro x hx
  change (u ≫ x) ≫ (f.τ₂ ≫ g.τ₂ - g.τ₂ ≫ f.τ₂) = 0
  change x ≫ (f.τ₂ ≫ g.τ₂ - g.τ₂ ≫ f.τ₂) = 0 at hx
  rw [Category.assoc, hx, Limits.comp_zero]

/-- The first commuting-point subgroup is the kernel of the first endpoint commutator.
\(K_1(P)=\ker(a\mapsto a\star(f_1g_1-g_1f_1))\).

Source: derived here. -/
def firstCommutingPointSubgroup (f g : S ⟶ S) (P : C) : AddSubgroup (P ⟶ S.X₁) :=
  (Preadditive.rightComp P (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).ker

/-- The row inclusion sends first commuting points to middle commuting points.
The additive map \(i:K_1(P)\to K_2(P)\) is \(a\mapsto a\star S.f\).
Its membership follows from the point-coordinate commutator formula.

Source: derived here. -/
def commutingPointFirstMap (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    firstCommutingPointSubgroup f g P →+ commutingPointSubgroup f g P where
  toFun a := ⟨a.val ≫ S.f, by
    apply (mem_commutingPointSubgroup_iff f g P _).2
    apply (point_actions_commute_iff_coordinates s f g _).2
    constructor
    · simpa only [Category.assoc, s.f_r, Category.comp_id, S.zero,
        Limits.comp_zero, Limits.zero_comp, add_zero] using a.property
    · simp only [Category.assoc, S.zero, Limits.comp_zero, Limits.zero_comp]⟩
  map_zero' := by
    apply Subtype.ext
    exact Limits.zero_comp _
  map_add' a b := by
    apply Subtype.ext
    exact Preadditive.add_comp _ _ _ _ _ _

/-- The inclusion of first commuting points is injective.
If \(a\star S.f=b\star S.f\), postcomposition by s.r gives \(a=b\).

Source: derived here. -/
theorem commutingPointFirstMap_injective
    (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    Function.Injective (commutingPointFirstMap s f g P) := by
  intro a b h
  apply Subtype.ext
  have hw := congrArg (fun x : commutingPointSubgroup f g P => x.val ≫ s.r) h
  simpa only [commutingPointFirstMap, Category.assoc, s.f_r, Category.comp_id] using hw

/-- A middle commuting point maps to its last endpoint.
The additive map \(p:K_2(P)\to\operatorname{Hom}(P,S_3)\) is \(x\mapsto x\star S.g\).

Source: derived here. -/
def commutingPointLastMap (f g : S ⟶ S) (P : C) :
    commutingPointSubgroup f g P →+ (P ⟶ S.X₃) where
  toFun x := x.val ≫ S.g
  map_zero' := Limits.zero_comp _
  map_add' x z := Preadditive.add_comp _ _ _ _ _ _

/-- The row inclusion and last-endpoint map compose to zero on commuting points.
\(p\circ i=0\), by the short-complex equation \(S.f\star S.g=0\).

Source: derived here. -/
theorem commutingPointLastMap_comp_first
    (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    (commutingPointLastMap f g P).comp (commutingPointFirstMap s f g P) = 0 := by
  apply AddMonoidHom.ext
  intro a
  change (a.val ≫ S.f) ≫ S.g = 0
  rw [Category.assoc, S.zero, Limits.comp_zero]

/-- A commuting middle point with zero endpoint has a first commuting-point lift.
For \(x\in K_2(P)\) with \(x\star S.g=0\), the lift is \(a=x\star s.r\in K_1(P)\).

Source: derived here. -/
theorem commutingPoint_middle_lift
    (s : S.Splitting) (f g : S ⟶ S) (P : C)
    (x : commutingPointSubgroup f g P) (hx : commutingPointLastMap f g P x = 0) :
    ∃ a : firstCommutingPointSubgroup f g P, commutingPointFirstMap s f g P a = x := by
  have hp := ((point_actions_commute_iff_coordinates s f g x.val).1
    ((mem_commutingPointSubgroup_iff f g P x.val).1 x.property)).1
  change x.val ≫ S.g = 0 at hx
  rw [hx, Limits.zero_comp, add_zero] at hp
  refine ⟨⟨x.val ≫ s.r, hp⟩, ?_⟩
  apply Subtype.ext
  change (x.val ≫ s.r) ≫ S.f = x.val
  rw [Category.assoc, s.r_f, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, hx, Limits.zero_comp, sub_zero]

/-- The first commuting-point image is exactly the kernel of the last map.
\(\operatorname{im}(i)=\ker(p)\), as subgroups of the middle commuting-point group.

Source: derived here. -/
theorem commutingPointFirstMap_range
    (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    (commutingPointFirstMap s f g P).range = (commutingPointLastMap f g P).ker := by
  apply AddSubgroup.ext
  intro x
  constructor
  · rintro ⟨a, rfl⟩
    change (a.val ≫ S.f) ≫ S.g = 0
    rw [Category.assoc, S.zero, Limits.comp_zero]
  · intro hx
    exact commutingPoint_middle_lift s f g P x hx

end CategoryTheory.ShortComplex.Splitting
