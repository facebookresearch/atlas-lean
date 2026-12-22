/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: June Kim, Muse
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.FirstQuadrantStabilization

/-!
# Convergence of first-quadrant `E₂` cohomological spectral sequences

We define what it means for a first-quadrant cohomological `E₂` spectral
sequence to converge to a graded family of abutment objects.

Mathlib's page differentials have bidegree `(r, 1 - r)`:
`d_r : (p, q) → (p + r, q + 1 - r)`
(`ComplexShape.spectralSequenceNat`). The standard cohomological
convergence notion is therefore a **decreasing** filtration
`Hⁿ = F⁰ ⊇ F¹ ⊇ … ⊇ F^{n+1} = 0` with graded pieces
`Gr^p = F^p / F^{p+1} ≅ E∞^{p,n-p}`:

* an `AbutmentFiltration H n` is presented as `fil : ℕ → Subobject H`
  with `Antitone fil`, `fil 0 = ⊤`, and `fil (n + 1) = ⊥`;
  the `p`-th graded piece is `cokernel (fil (p + 1) → fil p)`;
* `ConvergesTo E H` bundles such filtrations on each `H n` with isomorphisms
  of graded pieces with the stable terms `E∞^{p,n-p}`.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits ZeroObject

variable (C : Type*) [Category C] [Abelian C]

namespace SpectralSequence

/-- A finite decreasing filtration `H = F⁰ ⊇ F¹ ⊇ … ⊇ F^{n+1} = 0` on `H`,
indexed so that `fil 0 = ⊤` and `fil (n + 1) = ⊥`. -/
structure AbutmentFiltration (H : C) (n : ℕ) where
  /-- the filtration steps, `fil 0 = ⊤`, decreasing -/
  fil : ℕ → Subobject H
  /-- the filtration is decreasing -/
  anti : Antitone fil
  /-- at the bottom: the filtration starts at the whole object -/
  top : fil 0 = ⊤
  /-- above the top: the filtration ends at zero -/
  bot : fil (n + 1) = ⊥

namespace AbutmentFiltration

variable {H : C} {n : ℕ} (F : AbutmentFiltration C H n)

/-- The `p`-th graded piece: `cokernel (fil (p + 1) → fil p)`. -/
noncomputable def graded (p : ℕ) : C :=
  cokernel (Subobject.ofLE (F.fil (p + 1)) (F.fil p) (F.anti (Nat.le_succ p)))

/-- The quotient map onto the `p`-th graded piece. -/
noncomputable def gradedEpi (p : ℕ) : (F.fil p : C) ⟶ F.graded C p :=
  cokernel.π _

end AbutmentFiltration

variable (E : E₂CohomologicalSpectralSequenceNat C)

/-- Convergence of a first-quadrant `E₂` cohomological spectral sequence to
a graded family of abutment objects: each `H n` carries a finite decreasing
filtration whose `p`-th graded piece is `E∞^{p,n-p}`. -/
structure ConvergesTo (H : ℕ → C) where
  /-- the finite filtration on each abutment object -/
  fil : ∀ n, AbutmentFiltration C (H n) n
  /-- graded pieces identify with the stable page terms -/
  gradedIso : ∀ (n p : ℕ) (_ : p ≤ n),
    (fil n).graded C p ≅ E.Einf C p (n - p)

end SpectralSequence

end CategoryTheory
