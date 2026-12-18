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
# Actual coefficient powers are detected by the native full exact diagrams

Faithful ring representations preserve and reflect zero powers and
identity powers on the actual coefficient. These tests concern native
sequence endomorphisms, not an abstract support or dimension label.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F : J ⥤ ModuleCat.{vM} R}

/-- **The full kernel/range diagram detects the actual zero coefficient power.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(R,J,F,b\), \(u\in\operatorname{Cent}(\{b\})\), and \(n\in\mathbb N\),
\(\rho_{\mathrm{KR}}(u)^n=0\iff u^n=0\), with the original End product order.

Source: derived here.
-/
theorem kernelRangeCentralizerRepresentation_pow_zero_iff (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) (n : ℕ) :
    (kernelRangeCentralizerRepresentation b u) ^ n = 0 ↔ u ^ n = 0 := by
  rw [← map_pow]
  constructor
  · intro h
    apply kernelRangeCentralizerRepresentation_injective b
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

/-- **The full range/cokernel diagram detects the actual zero coefficient power.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For the same independently sized \(R,J,F,b,u,n\), the native quotient-row
representation satisfies \(\rho_{\mathrm{RC}}(u)^n=0\iff u^n=0\).

Source: derived here.
-/
theorem rangeCokernelCentralizerRepresentation_pow_zero_iff (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) (n : ℕ) :
    (rangeCokernelCentralizerRepresentation b u) ^ n = 0 ↔ u ^ n = 0 := by
  rw [← map_pow]
  constructor
  · intro h
    apply rangeCokernelCentralizerRepresentation_injective b
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

/-- **The full kernel/range diagram detects the actual identity coefficient power.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(u\in\operatorname{Cent}(\{b\})\), \(\rho_{\mathrm{KR}}(u)^n=1\)
holds precisely when \(u^n=1\), in the native endomorphism rings.

Source: derived here.
-/
theorem kernelRangeCentralizerRepresentation_pow_one_iff (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) (n : ℕ) :
    (kernelRangeCentralizerRepresentation b u) ^ n = 1 ↔ u ^ n = 1 := by
  rw [← map_pow]
  constructor
  · intro h
    apply kernelRangeCentralizerRepresentation_injective b
    simpa only [map_one] using h
  · intro h
    rw [h, map_one]

/-- **The full range/cokernel diagram detects the actual identity coefficient power.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For the same \(R,J,F,b,u,n\), the native represented coefficient has
\(\rho_{\mathrm{RC}}(u)^n=1\iff u^n=1\), retaining all original quotient components.

Source: derived here.
-/
theorem rangeCokernelCentralizerRepresentation_pow_one_iff (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) (n : ℕ) :
    (rangeCokernelCentralizerRepresentation b u) ^ n = 1 ↔ u ^ n = 1 := by
  rw [← map_pow]
  constructor
  · intro h
    apply rangeCokernelCentralizerRepresentation_injective b
    simpa only [map_one] using h
  · intro h
    rw [h, map_one]

end MathlibExt.OperatorDiagram
