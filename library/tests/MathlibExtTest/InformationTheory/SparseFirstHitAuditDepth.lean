/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SparseFirstHitAuditDepth
import Mathlib.Tactic

open InformationTheory

-- Three names encode a binary state. With only singleton probes, a point-mass source
-- remains identifiable despite one arbitrarily faulty name whose identity is unknown.
example :
    let M := fun (a : Bool) (_ : Fin 3) => a
    let read := fun (p : Bool → ℝ) (S : Finset (Fin 3)) =>
      ∑ a,if ∀ i∈S,M a i=false then p a else 0
    let valid := fun (p : Bool → ℝ) => (∀ a,0≤p a) ∧ (∑ a,p a)=1 ∧
      (Finset.univ.filter fun a => 0 < p a).card≤1
    let fits := fun p (h : Finset (Fin 3) → ℝ) => ∃ F : Finset (Fin 3),F.card≤1 ∧
      ∀ S : Finset (Fin 3),S.card≤1 → Disjoint S F → h S=read p S
    ∀ p q,valid p → valid q → ∀ h,fits p h → fits q h → p=q := by
  have sep : ∀ F G : Finset (Fin 3),F.card≤1 → G.card≤1 → ∀ a b : Bool,a≠b →
      ∃ i,i∉F ∧ i∉G ∧ a≠b := by decide
  have h := (sparse_first_hit_audit_depth (fun (a : Bool) (_ : Fin 3) => a)
    (fun F => F.card≤1) 1 1 (by decide) (by decide)).mpr sep
  dsimp only at h ⊢
  intro p q vp vq tab hp hq
  apply h p q vp vq tab
  all_goals first
    | obtain ⟨F,f,reads⟩ := hp; exact ⟨F,f,fun S hs d => by simpa using reads S hs d⟩
    | obtain ⟨F,f,reads⟩ := hq; exact ⟨F,f,fun S hs d => by simpa using reads S hs d⟩
