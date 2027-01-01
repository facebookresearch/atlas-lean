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

/-!
# Connecting maps and exact windows in the first variable

Tor symmetry transports the exact window, including its connecting map.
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
For N and q∈ℕ, let σ_{M,N}:Tor_q(M,N)≅Tor_q(N,M) denote the canonical Tor symmetry in the
indicated degree. This first-variable boundary Tor_{q+1}(C,N)→Tor_q(A,N) is
σ_{N,C}^{-1}≫δ_{N,q}≫σ_{N,A}, with symmetry degrees q+1 at the source and q at the target. -/
def nativeTorConnectingFirst (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ) :
    (((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).obj N) ⟶
      (((Tor (ModuleCat.{max u v} R) q).obj S.X₁).obj N) :=
  (nativeTorSymmetry R N S.X₃ (q + 1)).inv ≫ nativeTorConnecting R N S hS q ≫
    (nativeTorSymmetry R N S.X₁ q).hom

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For fixed N and q∈ℕ, this diagram is
Tor_{q+1}(A,N)→Tor_{q+1}(B,N)→Tor_{q+1}(C,N)→Tor_q(A,N)→Tor_q(B,N)→Tor_q(C,N). Its four maps
come from a,b in the first variable, and its middle map is the symmetry-transported connecting
homomorphism. -/
def nativeTorLongExactWindowFirst (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ) :
    ComposableArrows (ModuleCat.{max u v} R) 5 :=
  ComposableArrows.mk₅
    (((Tor (ModuleCat.{max u v} R) (q + 1)).map S.f).app N)
    (((Tor (ModuleCat.{max u v} R) (q + 1)).map S.g).app N)
    (nativeTorConnectingFirst R N S hS q)
    (((Tor (ModuleCat.{max u v} R) q).map S.f).app N)
    (((Tor (ModuleCat.{max u v} R) q).map S.g).app N)

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For N and q∈ℕ, the six canonical symmetry isomorphisms identify the first-variable window on
Tor_{q+1}(A,N), Tor_{q+1}(B,N), Tor_{q+1}(C,N), Tor_q(A,N), Tor_q(B,N), Tor_q(C,N) with the
second-variable window with N first. Naturality supplies the four coefficient squares, and the
definition of the first boundary supplies the connecting square. -/
private def nativeTorLongExactWindowFirstIso (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ) :
    nativeTorLongExactWindowFirst R N S hS q ≅ nativeTorLongExactWindow R N S hS q := by
  let E₁ := ((nativeTorSymmetryNatIso R (q + 1)).app N).symm
  let E₀ := ((nativeTorSymmetryNatIso R q).app N).symm
  refine ComposableArrows.isoMk₅
    (E₁.app S.X₁) (E₁.app S.X₂) (E₁.app S.X₃)
    (E₀.app S.X₁) (E₀.app S.X₂) (E₀.app S.X₃) ?_ ?_ ?_ ?_ ?_
  · exact E₁.hom.naturality S.f
  · exact E₁.hom.naturality S.g
  · change (E₁.app S.X₃).hom ≫ nativeTorConnecting R N S hS q ≫
        (E₀.app S.X₁).inv ≫ (E₀.app S.X₁).hom =
      (E₁.app S.X₃).hom ≫ nativeTorConnecting R N S hS q
    simp only [Iso.inv_hom_id, Category.comp_id]
  · exact E₀.hom.naturality S.f
  · exact E₀.hom.naturality S.g

/-- Let R be a commutative ring in universe u, with coefficient modules in W=max(u,v) for an
independent lift height v. Let 0→A→B→C→0 be a short exact sequence, with arrows a:A→B and b:B→C.
For N and q∈ℕ, the canonical first-variable window
Tor_{q+1}(A,N)→Tor_{q+1}(B,N)→Tor_{q+1}(C,N)→Tor_q(A,N)→Tor_q(B,N)→Tor_q(C,N) is exact at its
four interior objects. The result transports second-variable exactness through the complete
symmetry isomorphism. -/
theorem nativeTorLongExactWindowFirst_exact (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ) :
    (nativeTorLongExactWindowFirst R N S hS q).Exact :=
  ComposableArrows.exact_of_iso (nativeTorLongExactWindowFirstIso R N S hS q).symm
    (nativeTorLongExactWindow_exact R N S hS q)

end ModuleCat.UniverseTensor
