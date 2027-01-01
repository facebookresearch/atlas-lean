/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse.SecondVariable
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ParameterMap

/-!
# Naturality of the second-variable connecting map

The connecting map is natural in both inputs and invertible under the stated vanishing.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor

namespace ModuleCat.UniverseTensor

universe u v
variable (R : Type u) [CommRing R]

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let S=(0→A→B→C→0) and S′=(0→A′→B′→C′→0) be short exact and f:S→S′ a
morphism with endpoint maps f_A,f_C. For M and q∈ℕ,
Tor_{q+1}(M,f_C)≫δ_{S′,q}=δ_{S,q}≫Tor_q(M,f_A). The equation uses the specified connecting maps
of the two sequences. -/
@[reassoc]
theorem nativeTorConnecting_naturality_sequence (M : ModuleCat.{max u v} R)
    {S S' : ShortComplex (ModuleCat.{max u v} R)} (f : S ⟶ S')
    (hS : S.ShortExact) (hS' : S'.ShortExact) (q : ℕ) :
    ((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).map f.τ₃ ≫
        nativeTorConnecting R M S' hS' q =
      nativeTorConnecting R M S hS q ≫
        ((Tor (ModuleCat.{max u v} R) q).obj M).map f.τ₁ :=
  LeftDerivedDelta.LDdelta_natural
    ((tensoringLeft (ModuleCat.{max u v} R)).obj M) q S' S f hS' hS

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For a coefficient map f:M→M′ and q∈ℕ, Tor_{q+1}(f,id_C)≫δ_{M′,q}=δ_{M,q}≫Tor_q(f,id_A). Thus the
boundary square retains the map in the variable not resolved by the short exact sequence. -/
@[reassoc]
theorem nativeTorConnecting_naturality_coefficient
    {M M' : ModuleCat.{max u v} R} (f : M ⟶ M')
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ) :
    ((Tor (ModuleCat.{max u v} R) (q + 1)).map f).app S.X₃ ≫
        nativeTorConnecting R M' S hS q =
      nativeTorConnecting R M S hS q ≫
        ((Tor (ModuleCat.{max u v} R) q).map f).app S.X₁ :=
  LeftDerivedDelta.LDdelta_natural_functor
    ((tensoringLeft (ModuleCat.{max u v} R)).map f) q S hS

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For M and q∈ℕ, assume Tor_{q+1}(M,B)=0 and the map Tor_q(id_M,a):Tor_q(M,A)→Tor_q(M,B) is zero.
Then δ_q:Tor_{q+1}(M,C)→Tor_q(M,A) is an isomorphism. Exactness makes it monic after the zero
incoming map and epic before the zero outgoing map. -/
theorem nativeTorConnecting_isIso (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (h₂ : IsZero (((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₂))
    (hf : ((Tor (ModuleCat.{max u v} R) q).obj M).map S.f = 0) :
    IsIso (nativeTorConnecting R M S hS q) := by
  let F := (tensoringLeft (ModuleCat.{max u v} R)).obj M
  change IsIso (LeftDerivedDelta.LDdelta F q S hS)
  let δ := LeftDerivedDelta.LDdelta F q S hS
  have h₂' : IsZero ((F.leftDerived (q + 1)).obj S.X₂) := h₂
  have hf' : (F.leftDerived q).map S.f = 0 := hf
  obtain ⟨wC, hC⟩ := LeftDerivedDelta.LDexact_C F q S hS
  obtain ⟨wA, hA⟩ := LeftDerivedDelta.LDexact_A F q S hS
  let C : ShortComplex (ModuleCat.{max u v} R) :=
    ShortComplex.mk ((F.leftDerived (q + 1)).map S.g) δ wC
  let A : ShortComplex (ModuleCat.{max u v} R) :=
    ShortComplex.mk δ ((F.leftDerived q).map S.f) wA
  have hg : (F.leftDerived (q + 1)).map S.g = 0 := h₂'.eq_of_src _ _
  have : Mono C.g := (C.exact_iff_mono hg).mp hC
  have : Epi A.f := (A.exact_iff_epi hf').mp hA
  change IsIso δ
  exact isIso_of_mono_of_epi _

end ModuleCat.UniverseTensor
