/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CongruenceKernelFreeProfiniteKourovka3Problem40

/-!
# Consequences of the freeness of the congruence kernel of SL₂(ℤ)
-/

open MathlibExt.GroupTheory.CongruenceKernelFreeProfiniteKourovka3Problem40Wanted

/-- Level `n + 1 = 1` is the whole group. -/
example : (principalCongruenceSubgroup 0).toSubgroup = ⊤ := CongruenceSubgroup.Gamma_one_top

/-- The congruence kernel consists of the elements with trivial image at every level. -/
example (x : profiniteCompletionSL2) :
    x ∈ congruenceKernel ↔ ∀ n, x.1 (principalCongruenceSubgroup n) = 1 :=
  Subgroup.mem_iInf

/-- The congruence kernel is projective: homomorphisms with open kernel to a finite group lift along
surjections of finite groups. -/
example {A B : Type} [Group A] [Group B] [Finite B] (α : B →* A) (hα : Function.Surjective α)
    (φ : congruenceKernel →* A) (hφ : IsOpen (φ.ker : Set congruenceKernel)) :
    ∃ ψ : congruenceKernel →* B, IsOpen (ψ.ker : Set congruenceKernel) ∧ α.comp ψ = φ := by
  classical
  have : Finite A := Finite.of_surjective α hα
  obtain ⟨X, ι, hι, h⟩ := congruenceKernelFreeProfinite_holds
  have hfin : {x | φ (ι x) ≠ 1}.Finite := hι _ hφ (one_mem _)
  obtain ⟨ψ, ⟨hψ, hψι⟩, -⟩ := h B
    (fun x => if φ (ι x) = 1 then 1 else Function.surjInv hα (φ (ι x)))
    (hfin.subset fun x hx h => hx (by simp [h]))
  refine ⟨ψ, hψ, (h A _ hfin).unique ⟨?_, fun x => ?_⟩ ⟨hφ, fun _ => rfl⟩⟩
  · exact Subgroup.isOpen_mono (fun x hx => by simp [MonoidHom.mem_ker.mp hx]) hψ
  · rw [MonoidHom.comp_apply, hψι]
    split_ifs with hx
    · rw [map_one, hx]
    · exact Function.surjInv_eq hα _
