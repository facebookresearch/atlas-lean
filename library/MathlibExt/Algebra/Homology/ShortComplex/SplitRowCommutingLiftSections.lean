/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowObstructionSourceNaturality

/-!
# Source-natural sections from an actual first-commutator factorization

Let s split S in a preadditive category. For f,g:S→S put
A=f₁g₁-g₁f₁ and D=d_{fg}-d_{gf}. Suppose the last endpoint maps commute
and an actual morphism b:S₃→S₁ satisfies b⋆A=D. This is a factorization
of the computed defect map through the first commutator, not an assumed
commuting lift or an expected isomorphism.

For every source P, y↦-(y⋆b)⋆S.f+y⋆s.s is an additive commuting lift and
a right inverse to the last-endpoint map. These sections commute with
precomposition of P. A commuting point decomposes into the explicit
section of its last endpoint and its first commuting residual
x⋆s.r+(x⋆S.g)⋆b. This supplements the unrestricted obstruction criterion
only when a genuine factorization has been provided.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Splitting

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C] {S : ShortComplex C}

/-- An actual defect factorization produces an additive commuting-lift section.
If \(bA=D\) and \(q_fq_g=q_gq_f\), then
\(j_P(y)=-(y\star b)\star S.f+y\star s.s\in K_2(P)\).

Source: derived here. -/
def commutingPointSection
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (b : S.X₃ ⟶ S.X₁)
    (hb : b ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) =
      sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) (P : C) :
    (P ⟶ S.X₃) →+ commutingPointSubgroup f g P where
  toFun y := ⟨-(y ≫ b) ≫ S.f + y ≫ s.s,
    (commutingLift_from_representative s f g hq y (y ≫ b)
      (by rw [Category.assoc, hb])).1⟩
  map_zero' := by
    apply Subtype.ext
    simp only [Limits.zero_comp, neg_zero, zero_add]
  map_add' y z := by
    apply Subtype.ext
    change -((y + z) ≫ b) ≫ S.f + (y + z) ≫ s.s =
      (-(y ≫ b) ≫ S.f + y ≫ s.s) + (-(z ≫ b) ≫ S.f + z ≫ s.s)
    simp only [Preadditive.add_comp, neg_add]
    abel

/-- The computed section is a right inverse to the actual last-endpoint map.
\(p_P\circ j_P=1_{\operatorname{Hom}(P,S_3)}\).

Source: derived here. -/
theorem commutingPointLastMap_section
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (b : S.X₃ ⟶ S.X₁)
    (hb : b ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) =
      sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) (P : C) :
    (commutingPointLastMap f g P).comp (commutingPointSection s f g hq b hb P) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro y
  change (-(y ≫ b) ≫ S.f + y ≫ s.s) ≫ S.g = y
  simp only [Preadditive.add_comp, Category.assoc, S.zero, s.s_g,
    Limits.comp_zero, Category.comp_id, zero_add]

/-- The factorization kills every original last-endpoint obstruction.
For every P and y, \(\omega_P(y)=0\), with representative \(y\star b\).

Source: derived here. -/
theorem commutingLiftObstruction_zero_of_factorization
    (s : S.Splitting) (f g : S ⟶ S) (b : S.X₃ ⟶ S.X₁)
    (hb : b ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) =
      sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) (P : C) :
    commutingLiftObstruction s f g P = 0 := by
  apply AddMonoidHom.ext
  intro y
  apply (commutingLiftObstruction_eq_zero_iff s f g P y).2
  exact ⟨y ≫ b, by rw [Category.assoc, hb]⟩

/-- The explicit commuting-lift sections are natural in the source object.
For \(u:Q\to P\), \(u^*j_P(y)=j_Q(u\star y)\).

Source: derived here. -/
theorem commutingPointSection_precompose
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (b : S.X₃ ⟶ S.X₁)
    (hb : b ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) =
      sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f))
    {P Q : C} (u : Q ⟶ P) (y : P ⟶ S.X₃) :
    commutingPointPrecompose f g u (commutingPointSection s f g hq b hb P y) =
      commutingPointSection s f g hq b hb Q (u ≫ y) := by
  apply Subtype.ext
  change u ≫ (-(y ≫ b) ≫ S.f + y ≫ s.s) =
    -((u ≫ y) ≫ b) ≫ S.f + (u ≫ y) ≫ s.s
  simp only [Preadditive.comp_add, Category.assoc, Preadditive.comp_neg]

/-- A commuting point has a first commuting residual after subtracting its section.
The residual is \(a=x\star s.r+(x\star S.g)\star b\in K_1(P)\).

Source: derived here. -/
def commutingPointFirstResidual
    (s : S.Splitting) (f g : S ⟶ S) (b : S.X₃ ⟶ S.X₁)
    (hb : b ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) =
      sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) (P : C) :
    commutingPointSubgroup f g P →+ firstCommutingPointSubgroup f g P where
  toFun x := ⟨x.val ≫ s.r + (x.val ≫ S.g) ≫ b, by
    have hp := ((point_actions_commute_iff_coordinates s f g x.val).1
      ((mem_commutingPointSubgroup_iff f g P x.val).1 x.property)).1
    change (x.val ≫ s.r + (x.val ≫ S.g) ≫ b) ≫
      (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) = 0
    rw [Preadditive.add_comp, Category.assoc, hb]
    simpa only [sourceDefect_comp] using hp⟩
  map_zero' := by
    apply Subtype.ext
    simp only [Limits.zero_comp, zero_add]
  map_add' x z := by
    apply Subtype.ext
    change (x.val + z.val) ≫ s.r + ((x.val + z.val) ≫ S.g) ≫ b =
      (x.val ≫ s.r + (x.val ≫ S.g) ≫ b) +
        (z.val ≫ s.r + (z.val ≫ S.g) ≫ b)
    simp only [Preadditive.add_comp]
    abel

/-- Every commuting point decomposes into its first residual and explicit endpoint section.
\(x=i_P(a(x))+j_P(p_Px)\), using the original split-row identity.

Source: derived here. -/
theorem commutingPoint_residual_section_decomposition
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (b : S.X₃ ⟶ S.X₁)
    (hb : b ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) =
      sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f))
    (P : C) (x : commutingPointSubgroup f g P) :
    x = commutingPointFirstMap s f g P (commutingPointFirstResidual s f g b hb P x) +
      commutingPointSection s f g hq b hb P (commutingPointLastMap f g P x) := by
  apply Subtype.ext
  change x.val = (x.val ≫ s.r + (x.val ≫ S.g) ≫ b) ≫ S.f +
    (-((x.val ≫ S.g) ≫ b) ≫ S.f + (x.val ≫ S.g) ≫ s.s)
  have hs := congrArg (fun k : S.X₂ ⟶ S.X₂ => x.val ≫ k) s.id
  simp only [Preadditive.comp_add, Category.comp_id, ← Category.assoc] at hs
  rw [Preadditive.add_comp, Preadditive.neg_comp]
  calc
    x.val = (x.val ≫ s.r) ≫ S.f + (x.val ≫ S.g) ≫ s.s := hs.symm
    _ = _ := by abel

end CategoryTheory.ShortComplex.Splitting
