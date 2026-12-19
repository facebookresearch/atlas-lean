/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowCommutingPoints
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The obstruction to a commuting lift of a last endpoint

Let s split S in a preadditive category and let f,g:S→S. For a source P,
put A_P(a)=a⋆(f₁g₁-g₁f₁). The ordered defect difference is
d=sourceDefect(s,s,f⋆g)-sourceDefect(s,s,g⋆f). The obstruction of y:P→S₃ is
the class of y⋆d in Hom(P,S₁)/im(A_P), using the native additive quotient.

If the last endpoint maps commute, this class vanishes precisely when y
has a middle lift on which the two ordered actions agree. A representative
b with b⋆(f₁g₁-g₁f₁)=y⋆d gives the explicit lift -b⋆S.f+y⋆s.s. In particular,
the range of the last-endpoint map on commuting points is this obstruction
kernel. No projectivity, global section of this kernel map or faithful
coefficient reader is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Splitting

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C] {S : ShortComplex C}

/-- The endpoint obstruction is the class of the ordered defect difference.
For \(A_P(a)=a\star(f_1g_1-g_1f_1)\), it is
\(\omega_P(y)=[y\star(d_{fg}-d_{gf})]\in\operatorname{Hom}(P,S_1)/\operatorname{im}A_P\).

Source: derived here. -/
def commutingLiftObstruction (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    (P ⟶ S.X₃) →+
      (P ⟶ S.X₁) ⧸
        (Preadditive.rightComp P (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range :=
  (QuotientAddGroup.mk'
    (Preadditive.rightComp P (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range).comp
      (Preadditive.rightComp P
        (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)))

/-- A zero obstruction means that its representative lies in the first-commutator image.
\(\omega_P(y)=0\Longleftrightarrow\exists b,\ b\star(f_1g_1-g_1f_1)=y\star(d_{fg}-d_{gf})\).

Source: derived here. -/
theorem commutingLiftObstruction_eq_zero_iff
    (s : S.Splitting) (f g : S ⟶ S) (P : C) (y : P ⟶ S.X₃) :
    commutingLiftObstruction s f g P y = 0 ↔
      ∃ b : P ⟶ S.X₁,
        b ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) =
          y ≫ (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) := by
  change ((y ≫ (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f))) :
    (P ⟶ S.X₁) ⧸
      (Preadditive.rightComp P (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range) = 0 ↔ _
  exact QuotientAddGroup.eq_zero_iff _

/-- Every commuting middle point has zero last-endpoint obstruction.
For \(x\in K_2(P)\), \(\omega_P(x\star S.g)=0\); a representative is \(-x\star s.r\).

Source: derived here. -/
theorem commutingLiftObstruction_last_eq_zero
    (s : S.Splitting) (f g : S ⟶ S) (P : C)
    (x : commutingPointSubgroup f g P) :
    commutingLiftObstruction s f g P (commutingPointLastMap f g P x) = 0 := by
  apply (commutingLiftObstruction_eq_zero_iff s f g P _).2
  have hp := ((point_actions_commute_iff_coordinates s f g x.val).1
    ((mem_commutingPointSubgroup_iff f g P x.val).1 x.property)).1
  refine ⟨-(x.val ≫ s.r), ?_⟩
  change -(x.val ≫ s.r) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) = _
  rw [Preadditive.neg_comp]
  have he : (x.val ≫ S.g) ≫
      (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) =
      -((x.val ≫ s.r) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)) := by
    have hz : (x.val ≫ s.r) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) +
        (x.val ≫ S.g) ≫
          (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) = 0 := by
      simpa only [sourceDefect_comp] using hp
    calc
      _ = (x.val ≫ S.g) ≫
          (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) -
          ((x.val ≫ s.r) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) +
            (x.val ≫ S.g) ≫
              (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f))) := by
        rw [hz, sub_zero]
      _ = _ := by abel
  exact he.symm

/-- A representative of a zero obstruction yields a commuting middle lift.
If \(q_fq_g=q_gq_f\) and \(bA=y(d_{fg}-d_{gf})\), then
\(x=-b\star S.f+y\star s.s\) has \(x\star S.g=y\) and \(xf_2g_2=xg_2f_2\).

Source: derived here. -/
theorem commutingLift_from_representative
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) {P : C}
    (y : P ⟶ S.X₃) (b : P ⟶ S.X₁)
    (hb : b ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) =
      y ≫ (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f))) :
    (-b ≫ S.f + y ≫ s.s) ∈ commutingPointSubgroup f g P ∧
      (-b ≫ S.f + y ≫ s.s) ≫ S.g = y := by
  have hr : (-b ≫ S.f + y ≫ s.s) ≫ s.r = -b := by
    simp only [Preadditive.add_comp, Category.assoc, s.f_r, s.s_r,
      Category.comp_id, Limits.comp_zero, add_zero]
  have hy : (-b ≫ S.f + y ≫ s.s) ≫ S.g = y := by
    simp only [Preadditive.add_comp, Category.assoc, S.zero, s.s_g,
      Limits.comp_zero, Category.comp_id, zero_add]
  refine ⟨(mem_commutingPointSubgroup_iff f g P _).2 ?_, hy⟩
  apply (point_actions_commute_iff_first_obstruction s f g hq _).2
  rw [hr, hy, Preadditive.neg_comp]
  have hb' : b ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) =
      y ≫ (sourceDefect s s f ≫ g.τ₁ + f.τ₃ ≫ sourceDefect s s g -
        (sourceDefect s s g ≫ f.τ₁ + g.τ₃ ≫ sourceDefect s s f)) := by
    simpa only [sourceDefect_comp] using hb
  rw [hb']
  exact neg_add_cancel _

/-- Vanishing is exactly the existence of a commuting lift when the last endpoints commute.
Under \(q_fq_g=q_gq_f\), \(\omega_P(y)=0\Longleftrightarrow
\exists x\in K_2(P),\ x\star S.g=y\).

Source: derived here. -/
theorem commutingLiftObstruction_eq_zero_iff_lift
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (P : C) (y : P ⟶ S.X₃) :
    commutingLiftObstruction s f g P y = 0 ↔
      ∃ x : commutingPointSubgroup f g P, commutingPointLastMap f g P x = y := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (commutingLiftObstruction_eq_zero_iff s f g P y).1 h
    have hx := commutingLift_from_representative s f g hq y b hb
    exact ⟨⟨-b ≫ S.f + y ≫ s.s, hx.1⟩, hx.2⟩
  · rintro ⟨x, rfl⟩
    exact commutingLiftObstruction_last_eq_zero s f g P x

/-- The last-endpoint image is the obstruction kernel.
Under \(q_fq_g=q_gq_f\), \(\operatorname{im}(p)=\ker(\omega_P)\).
Together with the first-map range equality this gives the exact four-term row
\(K_1(P)\to K_2(P)\to\operatorname{Hom}(P,S_3)\to\operatorname{coker}(A_P)\).

Source: derived here. -/
theorem commutingPointLastMap_range
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (P : C) :
    (commutingPointLastMap f g P).range = (commutingLiftObstruction s f g P).ker := by
  apply AddSubgroup.ext
  intro y
  exact (commutingLiftObstruction_eq_zero_iff_lift s f g hq P y).symm

/-- The endpoint map takes values in the native obstruction kernel.
\(\bar p:K_2(P)\to\ker\omega_P\) sends \(x\) to \(x\star S.g\).

Source: derived here. -/
def commutingPointEndpointMap (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    commutingPointSubgroup f g P →+ (commutingLiftObstruction s f g P).ker where
  toFun x := ⟨commutingPointLastMap f g P x,
    commutingLiftObstruction_last_eq_zero s f g P x⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (commutingPointLastMap f g P)
  map_add' x z := by
    apply Subtype.ext
    exact map_add (commutingPointLastMap f g P) x z

/-- Commuting lifts exist for every element of the obstruction kernel.
If \(q_fq_g=q_gq_f\), \(\bar p\) is surjective; this asserts only the earned
kernel-valued endpoint map, not a section on all last points.

Source: derived here. -/
theorem commutingPointEndpointMap_surjective
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (P : C) :
    Function.Surjective (commutingPointEndpointMap s f g P) := by
  intro y
  obtain ⟨x, hx⟩ := (commutingLiftObstruction_eq_zero_iff_lift s f g hq P y.val).1
    y.property
  exact ⟨x, Subtype.ext hx⟩

end CategoryTheory.ShortComplex.Splitting
