/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic

/-! # Cantor–Bendixson stages under closed finite-to-one maps -/

public noncomputable section

open Set Function Filter Topology
open scoped CantorBendixson

namespace FiniteSubsetRank

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Ambient derived sets commute with closed finite-to-one continuous maps.**

If $X$ is $T_1$, $f:X\to Y$ is continuous and closed and each fiber is finite, then the
accumulation points of $f(A)$ are exactly the images of the accumulation points of $A$.
This one-step assertion permits arbitrary subsets $A$; no uniform fiber bound is needed.

Source: Derived here. C. Milliet, [*A remark on Cantor derivative*](https://arxiv.org/pdf/1104.0287), arXiv:1104.0287v1 (2011),
Lemma 1, p. 2, compares ranks for finite correspondences with a uniform multiplicity bound,
using continuity or openness. The closed-map image identity here is not that lemma. -/
theorem derived_image [T1Space X] (f : X → Y) (hc : Continuous f) (hf : IsClosedMap f)
    (fin : ∀ y, (f ⁻¹' {y}).Finite) (A : Set X) : derivedSet (f '' A) = f '' derivedSet A := by
  ext y
  rw [mem_derivedSet,accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt,
    ← image_sdiff_preimage,
    hf.closure_image_eq_of_continuous hc]; constructor
  · rintro ⟨x,hx,rfl⟩; refine ⟨x,?_,rfl⟩
    rw [mem_derivedSet,accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt]
    apply closure_mono (t := A \ {x}) (s := A \ f ⁻¹' {f x}) _ hx
    intro z hz; exact ⟨hz.1,fun eq ↦ hz.2 (congrArg f eq)⟩
  · rintro ⟨x,hx,rfl⟩; refine ⟨x,?_,rfl⟩
    rw [mem_closure_iff]; intro U ho hu
    let B := f ⁻¹' {f x} \ {x}
    have hb : IsOpen Bᶜ := (fin (f x)).sdiff.isClosed.isOpen_compl
    have hh : x ∈ U ∩ Bᶜ := ⟨hu,by simp [B]⟩
    obtain ⟨z,⟨hz,ha⟩,hne⟩ := accPt_iff_nhds.mp hx _ ((ho.inter hb).mem_nhds hh)
    exact ⟨z,hz.1,ha,fun he ↦ hz.2 ⟨he,hne⟩⟩

/-- **All ordinal derivative stages commute with closed finite-to-one images.**

Let $f:X\to Y$ be continuous and closed with finite fibers and $X$ a $T_1$ space. For a
closed subset $C$ and any ordinal $\alpha$, the image of the $\alpha$th relative derivative
of $C$ is the $\alpha$th relative derivative of $f(C)$. Neither surjectivity nor openness
of $f$ is assumed. The closed starting-set hypothesis concerns relative derivative stages.

Source: Stagewise identity derived here. For the transfinite derivative convention and the
related rank inequalities see C. Milliet, [*A remark on Cantor derivative*](https://arxiv.org/pdf/1104.0287), arXiv:1104.0287v1 (2011),
p. 2 and Lemma 1. The paper's isolated-point convention agrees with the usual one on
$T_1$ spaces. -/
theorem stages_image [T1Space X] (f : X → Y) (hc : Continuous f) (hf : IsClosedMap f)
    (fin : ∀ y, (f ⁻¹' {y}).Finite) {C : Set X} (hC : IsClosed C) (a : Ordinal.{u}) :
    (f '' C)ᵈ[a] = f '' Cᵈ[a] := by
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    rw [iteratedDerivedSet_succ,iteratedDerivedSet_succ,
      (isClosed_iteratedDerivedSet (hf _ hC) a).relDerivedSet_eq,
      (isClosed_iteratedDerivedSet hC a).relDerivedSet_eq,ih,derived_image f hc hf fin]
  | limit a ha ih =>
    rw [iteratedDerivedSet_limit ha,iteratedDerivedSet_limit ha]; ext y; constructor
    · intro hy; let B := f ⁻¹' {y}
      let S (i : Iio a) := Cᵈ[i.val]
      have : Nonempty (Iio a) := ⟨⟨0,ha.bot_lt⟩⟩
      have inter : ¬ Disjoint B (⋂ i, S i) := by
        intro hd
        obtain ⟨i,hi⟩ := (fin y).isCompact.elim_directed_family_closed S
          (fun i ↦ isClosed_iteratedDerivedSet hC i.val) hd (fun i j ↦ ⟨max i j,
            iteratedDerivedSet_antitone C (le_max_left i j),iteratedDerivedSet_antitone C
              (le_max_right i j)⟩)
        obtain ⟨x,hx,ex⟩ := ih i.val i.prop ▸ mem_iInter₂.mp hy i.val i.prop
        exact disjoint_left.mp hi ex hx
      obtain ⟨x,he,hs⟩ := not_disjoint_iff.mp inter
      exact ⟨x,mem_iInter₂.mpr fun i h ↦ mem_iInter.mp hs ⟨i,h⟩,he⟩
    · rintro ⟨x,hx,rfl⟩; apply mem_iInter₂.mpr; intro i hi; rw [ih _ hi]
      exact ⟨x,mem_iInter₂.mp hx i hi,rfl⟩

end FiniteSubsetRank
