/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.JardenFiniteFiberClaim

/-!
# Tests for finite fibers of homogeneous polynomial maps

Apply the theorem to coordinatewise squaring and to the empty system in zero variables.
-/

open MvPolynomial MathlibExt.Algebra.JardenFiniteFiberClaimWanted

example (m : ℕ) (b : Fin m → ℂ) : Set.Finite {x : Fin m → ℂ | ∀ i, x i ^ 2 = b i} := by
  let f (i : Fin m) : MvPolynomial (Fin m) ℂ := X i ^ 2
  have hf (i : Fin m) : (f i).IsHomogeneous 2 := isHomogeneous_X_pow i 2
  have hz (x : Fin m → ℂ) : (∀ i, eval x (f i) = 0) ↔ x = 0 := by
    simp [f, funext_iff]
  simpa [f] using conjecture_holds m m 2 f hf hz b

example (b : Fin 0 → ℂ) : Set.Finite {x : Fin 0 → ℂ | ∀ i, eval x (0 : MvPolynomial _ ℂ) = b i} :=
  conjecture_holds 0 0 0 (fun _ => 0) (fun i => i.elim0)
    (fun _ => iff_of_true (fun i => i.elim0) (Subsingleton.elim _ _)) b
