/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.SubspaceIntersectionCertificates
import Mathlib.Basic.Real.Basic

open Set SubspaceIntersectionCertificates

-- Jiří Lebl, Basic Analysis II, v6.3, §8.1, Exercise 8.1.19, p. 19, https://www.jirka.org/ra/.
example {V ι : Type*} [AddCommGroup V] [Module ℝ V] (A : ι → Submodule ℝ V) :
    ∃ W : Submodule ℝ V, (W : Set V) = ⋂ i, (A i : Set V) :=
  ⟨iInf A, by ext x; simp⟩

-- Every coordinate equation in the coordinate-kernel example is necessary. With finitely
-- many coordinates this attains the codimension bound; with infinitely many none can be omitted.
private theorem coordinates {ι : Type*} (s : Finset ι) :
    let A := fun i : ι => (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).ker
    s.inf A = iInf A ↔ ∀ i, i ∈ s := by
  classical
  intro A; constructor
  · intro h j; by_contra hj
    let x : ι → ℝ := fun i => if i = j then 1 else 0
    have hx : x ∈ s.inf A := by
      rw [Finset.inf_eq_iInf]; simp only [Submodule.mem_iInf]
      intro i hi; change (if i = j then (1 : ℝ) else 0) = 0
      exact ite_eq_right (fun (e : i = j) => hj (e ▸ hi))
    rw [h] at hx
    have hz := (Submodule.mem_iInf A).mp hx j
    change (if j = j then (1 : ℝ) else 0) = 0 at hz; simp at hz
  · intro h; apply le_antisymm
    · exact le_iInf fun i => Finset.inf_le (h i)
    · exact Finset.le_inf fun i _ => iInf_le A i

example (d : ℕ) (s : Finset (Fin d)) :
    let A := fun i : Fin d => (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ).ker
    s.inf A = iInf A ↔ s = Finset.univ := by
  exact (coordinates s).trans Finset.eq_univ_iff_forall.symm

example (s : Finset ℕ) :
    let A := fun i : ℕ => (LinearMap.proj i : (ℕ → ℝ) →ₗ[ℝ] ℝ).ker
    s.inf A ≠ iInf A := by
  intro A he
  have hall := (coordinates s).mp he
  exact Set.infinite_univ (s.finite_toSet.subset (fun i _ => hall i))

-- In dimension d the inconsistent system from sharp_inconsistency needs all d+1 indices.
example (d : ℕ) : ∃ A : Option (Fin d) → AffineSubspace ℝ (Fin d → ℝ),
    iInf A = ⊥ ∧ ∀ s : Finset (Option (Fin d)), s.inf A = ⊥ → s.card = d + 1 := by
  obtain ⟨A, he, hd⟩ := sharp_inconsistency ℝ d
  refine ⟨A, he, fun s hs => ?_⟩
  have hall : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j => by
    by_contra hj; obtain ⟨x, hx⟩ := hd j
    have hmem : x ∈ s.inf A := by
      rw [Finset.inf_eq_iInf]; simp only [AffineSubspace.mem_iInf_iff]
      exact fun i hi => hx i (fun h => hj (h ▸ hi))
    rw [hs] at hmem; exact hmem
  simp [hall]
