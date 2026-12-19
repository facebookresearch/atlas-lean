/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowCommutingLiftObstruction
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# The earned short exact sequence of commuting lifts

Let s split S in a preadditive category C, fix f,g:S→S and a source P.
The native additive groups K₁(P), K₂(P) and ker(ω_P) form a short complex
using the row inclusion and the kernel-valued last endpoint. Its first
map is injective, and it is always exact at K₂(P). If the last endpoint
maps commute, its last map is surjective by the explicit representative
lift, hence this is a short exact sequence of abelian groups.

All group carriers have the hom universe of C, regardless of its object
universe. C need not have a zero object and P need not be projective.
No global section or surjectivity onto all last endpoints is claimed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Splitting

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C] {S : ShortComplex C}

/-- The commuting-lift row is the native short complex of abelian groups
\(K_1(P)\xrightarrow{i}K_2(P)\xrightarrow{\bar p}\ker\omega_P\).
The zero composition uses only \(S.f\star S.g=0\).

Source: derived here. -/
def commutingLiftShortComplex (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    ShortComplex AddCommGrpCat.{vC} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (commutingPointFirstMap s f g P))
    (AddCommGrpCat.ofHom (commutingPointEndpointMap s f g P)) (by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro a
      apply Subtype.ext
      change (a.val ≫ S.f) ≫ S.g = 0
      rw [Category.assoc, S.zero, Limits.comp_zero])

/-- The native short complex is exact at its middle group.
\(\ker\bar p=\operatorname{im}i\), with the actual splitting giving the first lift.

Source: derived here. -/
theorem commutingLiftShortComplex_exact
    (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    (commutingLiftShortComplex s f g P).Exact := by
  apply (ShortComplex.ab_exact_iff _).2
  intro x hx
  have hlast : commutingPointLastMap f g P x = 0 :=
    congrArg (fun y : (commutingLiftObstruction s f g P).ker => y.val) hx
  exact commutingPoint_middle_lift s f g P x hlast

/-- The first arrow of the commuting-lift short complex is a monomorphism.
It is the original split inclusion restricted to the first commuting kernel.

Source: derived here. -/
theorem commutingLiftShortComplex_first_mono
    (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    Mono (commutingLiftShortComplex s f g P).f := by
  apply (AddCommGrpCat.mono_iff_injective _).2
  exact commutingPointFirstMap_injective s f g P

/-- The last arrow is an epimorphism when the last endpoint maps commute.
Its surjectivity is onto the earned obstruction kernel, not all Hom(P,S₃).

Source: derived here. -/
theorem commutingLiftShortComplex_last_epi
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (P : C) :
    Epi (commutingLiftShortComplex s f g P).g := by
  apply (AddCommGrpCat.epi_iff_surjective _).2
  exact commutingPointEndpointMap_surjective s f g hq P

/-- The actual commuting-lift row is short exact under last endpoint commutation.
\(0\to K_1(P)\to K_2(P)\to\ker\omega_P\to0\).
Neither projectivity of P nor a global choice of commuting lifts is needed.

Source: derived here. -/
theorem commutingLiftShortComplex_shortExact
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (P : C) :
    (commutingLiftShortComplex s f g P).ShortExact :=
  ShortExact.mk' (commutingLiftShortComplex_exact s f g P)
    (commutingLiftShortComplex_first_mono s f g P)
    (commutingLiftShortComplex_last_epi s f g hq P)

end CategoryTheory.ShortComplex.Splitting
