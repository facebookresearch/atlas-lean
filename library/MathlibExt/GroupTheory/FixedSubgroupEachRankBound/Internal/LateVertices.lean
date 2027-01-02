/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.IllegalTurns
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Basic
import MathlibExt.Dynamics.FiniteTransformationPowers
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.IteratedDerivatives
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.OrbitCount
import MathlibExt.GroupTheory.FreeGroup.SubgroupMembership

/-!
# The map of a tree is injective on late vertices

Let `r` be a train track representative of an automorphism of a free group of finite rank, with at
least one and at most `N / 2` orbits of edges. Its map is injective on the image of its `N`-th
iterate.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

namespace Rep

variable {n : ℕ} {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {J : Type} [Fintype J] {r : Rep φ J}

omit [Fintype J] in
private theorem stabilizer_fg [Finite J] [Nonempty J] (v : r.V) :
    (MulAction.stabilizer (FreeGroup (Fin n)) v).FG := by
  have := Fintype.ofFinite J
  obtain ⟨K, _, _, B, _, D, e, -, -⟩ := exists_data r.T
  obtain ⟨g, k₀, rfl⟩ := D.x_surj v
  have h1 := (MulAction.stabilizerEquivStabilizerOfOrbitRel
    (G := FreeGroup (Fin n)) (a := g • D.x k₀) (b := D.x k₀) ⟨g, rfl⟩).trans (e k₀)
  rw [← Group.fg_iff_subgroup_fg]
  exact Group.fg_of_surjective (f := h1.symm.toMonoidHom) h1.symm.surjective

-- If there are at least one and at most `N / 2` orbits of edges, a train track map does not
-- identify two different vertices in the image of its `N`-th iterate.
public theorem late_injective [Nonempty J] (h : r.IsTrainTrack) {N : ℕ}
    (hJ : 2 * Fintype.card J ≤ N) (v w : r.V) (hvw : r.f (r.f^[N] v) = r.f (r.f^[N] w)) :
    r.f^[N] v = r.f^[N] w := by
  obtain ⟨c, δ, hδ⟩ := h.exists_drv_data
  have hcard : Fintype.card (J × Bool) ≤ N := by
    rw [Fintype.card_prod, Fintype.card_bool]; omega
  -- iterates and orbits
  have hiter : ∀ (l : ℕ) (g : FreeGroup (Fin n)) τ, ∃ g' : FreeGroup (Fin n),
      r.f^[l] (g • r.org τ) = g' • r.org (δ^[l] τ) := by
    intro l
    induction l with
    | zero => exact fun g τ => ⟨g, rfl⟩
    | succ l ih =>
      intro g τ
      obtain ⟨g', hg'⟩ := ih g τ
      refine ⟨φ g' * c (δ^[l] τ), ?_⟩
      rw [Function.iterate_succ_apply', hg', r.f_smul, (hδ _).1, Function.iterate_succ_apply',
        mul_smul]
  have hequiv : ∀ l : ℕ, ∃ Φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n), ∀ g x,
      r.f^[l] (g • x) = Φ g • r.f^[l] x := by
    intro l
    induction l with
    | zero => exact ⟨MulEquiv.refl _, fun _ _ => rfl⟩
    | succ l ih =>
      obtain ⟨Φ, hΦ⟩ := ih
      refine ⟨Φ.trans φ, fun g x => ?_⟩
      rw [Function.iterate_succ_apply', hΦ, r.f_smul, Function.iterate_succ_apply']; rfl
  -- late vertices are periodic up to the group
  have hper : ∀ v : r.V, ∃ P, 0 < P ∧ ∀ m, ∃ g : FreeGroup (Fin n),
      r.f^[P * m] (r.f^[N] v) = g • r.f^[N] v := by
    intro v
    obtain ⟨e, he⟩ := Tree.exists_at r.T v
    obtain ⟨b, hb⟩ := r.exists_org he
    obtain ⟨k, hk⟩ := hiter N e.1 (e.2, b)
    obtain ⟨P, hP, hP'⟩ : δ^[N] (e.2, b) ∈ Function.periodicPts δ := by
      rw [← Nat.add_sub_cancel' hcard, Function.iterate_add_apply]
      exact Function.iterate_card_mem_periodicPts δ _
    refine ⟨P, hP, fun m => ?_⟩
    rw [hb, hk]
    obtain ⟨g', hg'⟩ := hiter (P * m) k (δ^[N] (e.2, b))
    rw [hP'.mul_const m] at hg'
    exact ⟨g' * k⁻¹, by rw [hg', mul_smul, inv_smul_smul]⟩
  set a₀ := r.f^[N] v
  set b₀ := r.f^[N] w
  obtain ⟨P₁, hP₁, h1⟩ := hper v
  obtain ⟨P₂, hP₂, h2⟩ := hper w
  obtain ⟨g₁, hg₁⟩ := h1 P₂
  obtain ⟨g₂, hg₂⟩ := h2 P₁
  rw [mul_comm P₂ P₁] at hg₂
  set P := P₁ * P₂
  have hP : 0 < P := Nat.mul_pos hP₁ hP₂
  have hsame : r.f^[P] a₀ = r.f^[P] b₀ := by
    obtain ⟨m, hm⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
    rw [hm, Function.iterate_succ_apply, Function.iterate_succ_apply, hvw]
  obtain ⟨Φ, hΦ⟩ := hequiv P
  have hb₀ : b₀ = (g₂⁻¹ * g₁) • a₀ := by
    rw [mul_smul, ← hg₁, hsame]; exact (inv_smul_eq_iff.2 hg₂).symm
  let ψ : FreeGroup (Fin n) ≃* FreeGroup (Fin n) := Φ.trans (MulAut.conj g₁⁻¹)
  have hψ : ∀ y, ψ y • a₀ = g₁⁻¹ • r.f^[P] (y • a₀) := by
    intro y
    change (g₁⁻¹ * Φ y * g₁⁻¹⁻¹) • a₀ = _
    rw [hΦ, hg₁, inv_inv, mul_smul, mul_smul]
  have key := MetaMathlibExt.FreeGroupMembership.mem_of_map_mem (stabilizer_fg a₀) ψ
    (fun y hy => by
      rw [MulAction.mem_stabilizer_iff] at hy ⊢
      rw [hψ, hy, hg₁, inv_smul_smul]) (x := g₂⁻¹ * g₁) (by
      rw [MulAction.mem_stabilizer_iff, hψ, ← hb₀, ← hsame, hg₁, inv_smul_smul])
  rw [hb₀]
  exact key.symm

end Rep

end MetaMathlibExt.FreeSplitting.Internal
