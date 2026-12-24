/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Extension.LimitLocus
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

/-! # A partial homeomorphism with two competing inverse limits -/

public noncomputable section

open Set Filter Function Topology TopologicalSpace OnePoint

namespace ExtensionDomain

local notation "X₀" => Bool × OnePoint ℕ
local notation "Y₀" => OnePoint (Bool × ℕ)
local notation "src" => Prod.map (id : Bool → Bool) ((↑) : ℕ → OnePoint ℕ)
local notation "dst" => ((↑) : Bool × ℕ → Y₀)
local notation "A₀" => range src
local notation "B₀" => range dst

/-- **Two source ends can extend forward but neither can extend both ways.**

Identify the finite labels $(b,n)$ of two convergent sequences with the same labels in the
one-point compactification of the discrete union of the sequences. This identification is
a homeomorphism of the finite parts. Its forward limit locus is the whole source: a
continuous extension sends both sequence ends to the single target infinity. The inverse
limit locus consists of the finite labels only. Every homeomorphic extension between
larger subspaces of these same ambient spaces therefore adds no points at either end.

Source: Two-end example derived here. For the classical Polish-space two-sided extension
problem see C. B. Switzer, [*Weak Baumgartner Axioms and Universal Spaces*](https://arxiv.org/pdf/2502.10029v2),
§1.1, Fact 1.6(2), p. 4. That fact does not describe this example. -/
theorem two_ends : ∃ (e : A₀ ≃ₜ B₀) (p : C(X₀, Y₀)),
    (∀ z, (e ⟨src z, mem_range_self z⟩).val = dst z ∧ p (src z) = dst z) ∧
    (∀ b, p (b, ∞) = ∞) ∧ locus (fun a ↦ (e a).val) = univ ∧
    locus (fun b ↦ (e.symm b).val) = B₀ ∧
    ∀ (S : Set X₀) (T : Set Y₀) (i : A₀ ⊆ S), B₀ ⊆ T → ∀ k : S ≃ₜ T,
      (∀ a, (k (inclusion i a)).val = (e a).val) → S = A₀ ∧ T = B₀ := by
  have emb : IsEmbedding src := IsEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe.isEmbedding
  let h := emb.toHomeomorph; let j := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
    (X := Bool × ℕ) (Y := Y₀)
  let e := h.symm.trans j
  have eold (z : Bool × ℕ) : (e ⟨src z, mem_range_self z⟩).val = dst z := by simp [h, j, e]
  have rev (z : Bool × ℕ) : (e.symm ⟨dst z, mem_range_self z⟩).val = src z := by simp [e, h, j]
  have endNat : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 ∞) := by
    simpa [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using
      (OnePoint.tendsto_coe_infty (X := ℕ))
  have each (b : Bool) : Tendsto (fun n : ℕ ↦ dst (b, n)) atTop (𝓝 ∞) := by
    have embB : Injective (Prod.mk b : ℕ → Bool × ℕ) := fun _ _ eq ↦ congrArg Prod.snd eq
    have h := embB.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h
    apply Tendsto.comp (g := dst) _ h
    simpa [coclosedCompact_eq_cocompact, cocompact_eq_cofinite] using
      (OnePoint.tendsto_coe_infty (X := Bool × ℕ))
  let line (b : Bool) := OnePoint.continuousMapMkNat _ ∞ (each b)
  let p : C(X₀, Y₀) := ⟨fun z ↦ line z.1 z.2,
    continuous_prod_of_discrete_left.mpr fun b ↦ (line b).continuous⟩
  have fold (a : A₀) : p a.val = (e a).val := by
    obtain ⟨z, hz⟩ := a.prop; have aeq : a = ⟨src z, mem_range_self z⟩ := Subtype.ext hz.symm
    rw [aeq, eold]; rfl
  have denseA : Dense A₀ := (denseRange_id.prodMap OnePoint.denseRange_coe : DenseRange src)
  have fwd : locus (fun a ↦ (e a).val) = univ := eq_univ_of_forall fun x ↦ by
    refine ⟨denseA x, p x, ?_⟩
    have tt : Tendsto (Subtype.val : A₀ → X₀) (comap Subtype.val (𝓝 x)) (𝓝 x) := tendsto_comap
    exact (show (fun a : A₀ ↦ (e a).val) = p ∘ Subtype.val from funext fun a ↦ (fold a).symm) ▸
      (p.continuous.tendsto x).comp tt
  let g : C(B₀, X₀) := ⟨fun b ↦ (e.symm b).val, continuous_subtype_val.comp e.symm.continuous⟩
  have bg := (greatest g).choose
  have no : (∞ : Y₀) ∉ locus g := by
    rintro ⟨_, v, lim⟩
    have bad (b : Bool) : (b, (∞ : OnePoint ℕ)) = v := by
      let u (n : ℕ) : B₀ := ⟨dst (b, n), mem_range_self _⟩
      have cv : Tendsto u atTop (comap Subtype.val (𝓝 (∞ : Y₀))) := tendsto_comap_iff.mpr (each b)
      apply tendsto_nhds_unique (f := fun n : ℕ ↦ src (b, n))
        (tendsto_const_nhds.prodMk_nhds endNat)
      convert lim.comp cv using 1; exact funext fun _ ↦ (rev _).symm
    exact Bool.false_ne_true (congrArg Prod.fst ((bad false).trans (bad true).symm))
  have boundInv (x : Y₀) : x ∈ locus g → x ∈ B₀ := by
    induction x using OnePoint.rec with
    | infty => exact fun hm ↦ (no hm).elim
    | coe z => exact fun _ ↦ mem_range_self z
  have inv : locus g = B₀ := Subset.antisymm (fun _ hx ↦ boundInv _ hx) bg
  refine ⟨e, p, fun z ↦ ⟨eold z, rfl⟩, fun _ ↦ rfl, fwd, inv, ?_⟩
  intro S T i j k old
  let r : C(T, X₀) := ⟨fun t ↦ (k.symm t).val, continuous_subtype_val.comp k.symm.continuous⟩
  have rOld (b : B₀) : r (inclusion j b) = g b := by
    have eq : k (inclusion i (e.symm b)) = inclusion j b :=
      Subtype.ext (by simpa using old (e.symm b))
    exact congrArg Subtype.val ((congrArg k.symm eq).symm.trans (k.symm_apply_apply _))
  obtain ⟨_, _, _, _, bound⟩ := greatest g
  obtain ⟨tSub, _⟩ := bound j (fun t _ ↦ OnePoint.denseRange_coe t) r rOld
  have tEq := ((inv ▸ tSub : T ⊆ B₀)).antisymm j
  refine ⟨subset_antisymm (fun x hx ↦ ?_) i, tEq⟩
  let t := k ⟨x, hx⟩; let b : B₀ := ⟨t.val, tEq ▸ t.prop⟩
  have same : k (inclusion i (e.symm b)) = t := Subtype.ext (by simpa using old (e.symm b))
  have xb : (e.symm b).val = x := congrArg Subtype.val (k.injective same)
  exact xb ▸ (e.symm b).prop

end ExtensionDomain
