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

public import MathlibExt.Algebra.Category.ModuleCat.TorBalancedNaturality
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact

/-!
# Connecting maps and exact windows in the second variable

The projective horseshoe boundary gives the exact Tor window.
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
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For a coefficient M and q∈ℕ, this is δ_q:Tor_{q+1}^R(M,C)→Tor_q^R(M,A), the connecting
homomorphism of the left-derived tensor functor M⊗_R(-). It is obtained from the projective
horseshoe homology boundary. -/
def nativeTorConnecting (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ) :
    (((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₃) ⟶
      (((Tor (ModuleCat.{max u v} R) q).obj M).obj S.X₁) :=
  LeftDerivedDelta.LDdelta ((tensoringLeft (ModuleCat.{max u v} R)).obj M) q S hS

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For M and q∈ℕ, this diagram is Tor_{q+1}(M,A)→Tor_{q+1}(M,B)→Tor_{q+1}(M,C) --δ_q→
Tor_q(M,A)→Tor_q(M,B)→Tor_q(M,C). The four coefficient maps are induced by a,b, and the middle
arrow is the canonical connecting map. -/
abbrev nativeTorLongExactWindow (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ) :
    ComposableArrows (ModuleCat.{max u v} R) 5 :=
  LeftDerivedDelta.LDlongSequence
    ((tensoringLeft (ModuleCat.{max u v} R)).obj M) q S hS

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For M and q∈ℕ, the window
Tor_{q+1}(M,A)→Tor_{q+1}(M,B)→Tor_{q+1}(M,C)→Tor_q(M,A)→Tor_q(M,B)→Tor_q(M,C) is exact at each
of its four interior objects. The middle arrow is the left-derived tensor boundary δ_q. -/
theorem nativeTorLongExactWindow_exact (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ) :
    (nativeTorLongExactWindow R M S hS q).Exact :=
  LeftDerivedDelta.LDlongSequence_exact
    ((tensoringLeft (ModuleCat.{max u v} R)).obj M) q S hS

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For any fixed M, the map Tor_0^R(M,b):Tor_0^R(M,B)→Tor_0^R(M,C) is epic. Through Tor_0≅tensor,
it is the epimorphism id_M⊗b furnished by tensor right exactness. -/
theorem nativeTor_epi_zero (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) :
    Epi (((Tor (ModuleCat.{max u v} R) 0).obj M).map S.g) :=
  LeftDerivedDelta.LDepi_zero ((tensoringLeft (ModuleCat.{max u v} R)).obj M) S hS

end ModuleCat.UniverseTensor
