/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.PersistenceIntervalCopies
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open CategoryTheory Limits Set MathlibExt.Topology.TDA

-- A real open interval has no first index. If one fibre has dimension d, the barcode on
-- that interval consists of exactly d copies (no finiteness assumption elsewhere is needed).
example {k : Type} [Field k] (W : ℝ ⥤ ModuleCat k) (r : Ioo (0 : ℝ) 1)
    [FiniteDimensional k (W.obj r.val)] (hz : ∀ t ∉ Ioo (0 : ℝ) 1, Subsingleton (W.obj t))
    (hi : ∀ s t : Ioo (0 : ℝ) 1, ∀ h : s.val ≤ t.val, IsIso (W.map (homOfLE h))) :
    Nonempty (W ≅ ∐ fun _ : Fin (Module.finrank k (W.obj r.val)) ↦
      intervalModule k (Ioo (0 : ℝ) 1) ordConnected_Ioo) := by
  obtain ⟨e, _⟩ := IntervalCopies.exists_intervalCopiesIso W ordConnected_Ioo r hi
    (Module.finBasis k (W.obj r.val)) hz
  exact ⟨e.symm⟩

-- Infinitely many copies, with the generator check at zero for every summand, not just abstract
-- pointwise isomorphisms. Neither the multiplicity space nor its basis is finite.
example :
    let W := (Functor.const ℝ).obj (ModuleCat.of ℚ (ℕ →₀ ℚ))
    let F := fun _ : ℕ ↦ intervalModule ℚ (univ : Set ℝ) ordConnected_univ
    ∃ e : (∐ F) ≅ W, ∀ i : ℕ, ((Sigma.ι F i ≫ e.hom).app 0).hom (fun _ ↦ 1) =
      Finsupp.single i 1 := by
  let W := (Functor.const ℝ).obj (ModuleCat.of ℚ (ℕ →₀ ℚ))
  let r : (univ : Set ℝ) := ⟨0, mem_univ _⟩
  refine IntervalCopies.exists_intervalCopiesIso W ordConnected_univ r ?_ Finsupp.basisSingleOne ?_
  · intro s t h
    change IsIso (𝟙 _)
    infer_instance
  · intro t ht
    exact (ht (mem_univ _)).elim
