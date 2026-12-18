/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorKernelRangeCentralizerRepresentation
public import MathlibExt.Algebra.Homology.OperatorRangeCokernelCentralizerRepresentation

/-!
# Actual coefficient squares and powers transport through the full native exact diagrams

The original coefficient commutation square is equivalent to the
corresponding full exact-diagram square. The same criterion transports
all actual coefficient powers, without requiring the intertwiner to be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F G : J ⥤ ModuleCat.{vM} R}

/-- **The actual kernel/range coefficient square detects the original commuting square.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

Over a ring \(R\), let \(b\in\operatorname{End}F\), \(c\in\operatorname{End}G\),
\(u\in\operatorname{Cent}(\{b\})\), \(v\in\operatorname{Cent}(\{c\})\), and
\(p:F\to G\) satisfy \(bp=pc\). Then
\(\rho_b(u)\mathrm{KR}(p)=\mathrm{KR}(p)\rho_c(v)\iff up=pv\),
using original `asHom` coefficients and actual native sequence maps.

Source: derived here.
-/
theorem kernelRangeRepresentation_naturality_iff (b : End F) (c : End G)
    (u : Subring.centralizer ({b} : Set (End F)))
    (v : Subring.centralizer ({c} : Set (End G))) (p : F ⟶ G)
    (hp : b.asHom ≫ p = p ≫ c.asHom) :
    (kernelRangeCentralizerRepresentation b u).asHom ≫
        kernelRangeDiagramIntertwiner b.asHom c.asHom p hp =
      kernelRangeDiagramIntertwiner b.asHom c.asHom p hp ≫
        (kernelRangeCentralizerRepresentation c v).asHom ↔
      (u : End F).asHom ≫ p = p ≫ (v : End G).asHom := by
  constructor
  · intro h
    apply NatTrans.ext'
    funext j
    exact congrArg (fun φ : kernelRangeSequenceDiagram F b.asHom ⟶
      kernelRangeSequenceDiagram G c.asHom => (φ.app j).τ₂) h
  · intro h
    apply NatTrans.ext'
    funext j
    have hS := kernelRangeSequenceDiagram_shortExact F b.asHom j
    have hT := kernelRangeSequenceDiagram_shortExact G c.asHom j
    letI : Epi ((kernelRangeSequenceDiagram F b.asHom).obj j).g := hS.epi_g
    letI : Mono ((kernelRangeSequenceDiagram G c.asHom).obj j).f := hT.mono_f
    apply sequenceMap_ext_middle
    exact NatTrans.congr_app h j

/-- **The actual range/cokernel coefficient square detects the original commuting square.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For the same \(R,J,F,G,b,c,u,v,p\) with \(bp=pc\), the native quotient-row
square holds exactly when \(up=pv\) on the original coefficients. No isomorphism
or monicity of \(p\) is required.

Source: derived here.
-/
theorem rangeCokernelRepresentation_naturality_iff (b : End F) (c : End G)
    (u : Subring.centralizer ({b} : Set (End F)))
    (v : Subring.centralizer ({c} : Set (End G))) (p : F ⟶ G)
    (hp : b.asHom ≫ p = p ≫ c.asHom) :
    (rangeCokernelCentralizerRepresentation b u).asHom ≫
        rangeCokernelDiagramIntertwiner b.asHom c.asHom p hp =
      rangeCokernelDiagramIntertwiner b.asHom c.asHom p hp ≫
        (rangeCokernelCentralizerRepresentation c v).asHom ↔
      (u : End F).asHom ≫ p = p ≫ (v : End G).asHom := by
  constructor
  · intro h
    apply NatTrans.ext'
    funext j
    exact congrArg (fun φ : rangeCokernelSequenceDiagram F b.asHom ⟶
      rangeCokernelSequenceDiagram G c.asHom => (φ.app j).τ₂) h
  · intro h
    apply NatTrans.ext'
    funext j
    have hS := rangeCokernelSequenceDiagram_shortExact F b.asHom j
    have hT := rangeCokernelSequenceDiagram_shortExact G c.asHom j
    letI : Epi ((rangeCokernelSequenceDiagram F b.asHom).obj j).g := hS.epi_g
    letI : Mono ((rangeCokernelSequenceDiagram G c.asHom).obj j).f := hT.mono_f
    apply sequenceMap_ext_middle
    exact NatTrans.congr_app h j

/-- **An actual coefficient intertwiner carries all original End powers.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For \(u\in\operatorname{End}F\), \(v\in\operatorname{End}G\), and \(p:F\to G\)
with \(up=pv\), every \(n\in\mathbb N\) satisfies \(u^np=pv^n\).
The native reversed End multiplication is retained throughout the induction.

Source: derived here.
-/
theorem coefficientEndPower_intertwines (u : End F) (v : End G) (p : F ⟶ G)
    (h : u.asHom ≫ p = p ≫ v.asHom) (n : ℕ) :
    (u ^ n).asHom ≫ p = p ≫ (v ^ n).asHom := by
  induction n with
  | zero => simp only [pow_zero, End.one_asHom, Category.id_comp, Category.comp_id]
  | succ n ih =>
    calc
      (u ^ (n + 1)).asHom ≫ p = u.asHom ≫ ((u ^ n).asHom ≫ p) := by
        rw [pow_succ, End.mul_asHom, Category.assoc]
      _ = u.asHom ≫ (p ≫ (v ^ n).asHom) := by rw [ih]
      _ = (u.asHom ≫ p) ≫ (v ^ n).asHom := (Category.assoc _ _ _).symm
      _ = (p ≫ v.asHom) ≫ (v ^ n).asHom := by rw [h]
      _ = p ≫ (v ^ (n + 1)).asHom := by rw [pow_succ, End.mul_asHom, Category.assoc]

/-- **Original coefficient power transport gives the full kernel/range diagram power square.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For \(b,c,u,v,p\) and \(bp=pc\), \(up=pv\) as above, the actual native
square \(\rho_b(u)^n\mathrm{KR}(p)=\mathrm{KR}(p)\rho_c(v)^n\) holds for every \(n\).

Source: derived here.
-/
theorem kernelRangeRepresentation_power_naturality (b : End F) (c : End G)
    (u : Subring.centralizer ({b} : Set (End F)))
    (v : Subring.centralizer ({c} : Set (End G))) (p : F ⟶ G)
    (hp : b.asHom ≫ p = p ≫ c.asHom)
    (h : (u : End F).asHom ≫ p = p ≫ (v : End G).asHom) (n : ℕ) :
    ((kernelRangeCentralizerRepresentation b u) ^ n).asHom ≫
        kernelRangeDiagramIntertwiner b.asHom c.asHom p hp =
      kernelRangeDiagramIntertwiner b.asHom c.asHom p hp ≫
        ((kernelRangeCentralizerRepresentation c v) ^ n).asHom := by
  rw [← map_pow, ← map_pow]
  apply (kernelRangeRepresentation_naturality_iff b c (u ^ n) (v ^ n) p hp).mpr
  have hu : ((u ^ n : Subring.centralizer ({b} : Set (End F))) : End F) =
      (u : End F) ^ n := map_pow (Subring.subtype _) u n
  have hv : ((v ^ n : Subring.centralizer ({c} : Set (End G))) : End G) =
      (v : End G) ^ n := map_pow (Subring.subtype _) v n
  rw [hu, hv]
  exact coefficientEndPower_intertwines (u : End F) (v : End G) p h n

/-- **Original coefficient power transport gives the full range/cokernel diagram power square.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For the same original data and every \(n\), the quotient-row native maps satisfy
\(\rho_b(u)^n\mathrm{RC}(p)=\mathrm{RC}(p)\rho_c(v)^n\), without exactness assumptions on \(p\).

Source: derived here.
-/
theorem rangeCokernelRepresentation_power_naturality (b : End F) (c : End G)
    (u : Subring.centralizer ({b} : Set (End F)))
    (v : Subring.centralizer ({c} : Set (End G))) (p : F ⟶ G)
    (hp : b.asHom ≫ p = p ≫ c.asHom)
    (h : (u : End F).asHom ≫ p = p ≫ (v : End G).asHom) (n : ℕ) :
    ((rangeCokernelCentralizerRepresentation b u) ^ n).asHom ≫
        rangeCokernelDiagramIntertwiner b.asHom c.asHom p hp =
      rangeCokernelDiagramIntertwiner b.asHom c.asHom p hp ≫
        ((rangeCokernelCentralizerRepresentation c v) ^ n).asHom := by
  rw [← map_pow, ← map_pow]
  apply (rangeCokernelRepresentation_naturality_iff b c (u ^ n) (v ^ n) p hp).mpr
  have hu : ((u ^ n : Subring.centralizer ({b} : Set (End F))) : End F) =
      (u : End F) ^ n := map_pow (Subring.subtype _) u n
  have hv : ((v ^ n : Subring.centralizer ({c} : Set (End G))) : End G) =
      (v : End G) ^ n := map_pow (Subring.subtype _) v n
  rw [hu, hv]
  exact coefficientEndPower_intertwines (u : End F) (v : End G) p h n

end MathlibExt.OperatorDiagram
