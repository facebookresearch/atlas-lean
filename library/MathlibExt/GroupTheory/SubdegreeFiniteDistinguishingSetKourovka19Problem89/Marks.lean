/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Diagonals

/-!
# Marking points in each orbit

For a faithful action of a finite group whose derived subgroup is detected by
simple projections of order at most `m`, we choose a subset whose stabilizer
projects properly under every simple projection of order `m`. For a faithful
abelian action a single mark per orbit suffices for a trivial stabilizer.
-/

namespace DistinguishingSet

open MulAction Subgroup Function
open scoped Pointwise

variable {G Y : Type} [Group G] [MulAction G Y]

private theorem orbit_marks (a : Y → G) :
    ∃ M : Set Y, ∀ y : Y, ∃ x : Y, y ∈ orbit G x ∧
      ∀ g ∈ stabilizer G M, ∀ z ∈ ({x, a x • x} : Set Y), g • z ∈ ({x, a x • x} : Set Y) := by
  let q := Quotient.mk (orbitRel G Y)
  let pair (x : Y) : Set Y := {x, a x • x}
  let M := {z : Y | z ∈ pair (q z).out}
  refine ⟨M, fun y => ?_⟩
  let x := (q y).out
  have hx : q x = q y := Quotient.out_eq _
  refine ⟨x, orbitRel_apply.mp (Quotient.exact hx.symm), fun g hg z hz => ?_⟩
  have hq (u : G) (v : Y) : q (u • v) = q v := Quotient.sound ⟨u, rfl⟩
  have hzq : q z = q y := by
    rcases Set.mem_insert_iff.mp hz with rfl | h
    · exact hx
    · rw [Set.mem_singleton_iff.mp h, hq, hx]
  have hm : z ∈ M := by
    change z ∈ pair (q z).out
    rw [hzq]
    exact hz
  have ht : g • z ∈ M := (mem_stabilizer_iff.mp hg) ▸ Set.smul_mem_smul_set hm
  change g • z ∈ pair (q (g • z)).out at ht
  rw [hq, hzq] at ht
  exact ht

private theorem pair_commutator (L : Subgroup G) (x y : Y)
    (h : ∀ g ∈ L, ∀ z ∈ ({x, y} : Set Y), g • z ∈ ({x, y} : Set Y)) :
    ⁅L, L⁆ ≤ stabilizer G x ⊓ stabilizer G y := by
  have alt (g : G) (hg : g ∈ L) :
      (g • x = x ∧ g • y = y) ∨ (g • x = y ∧ g • y = x) := by
    have hx := h g hg x (by simp)
    have hy := h g hg y (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl ⟨hx, hy.trans (smul_left_cancel g (hx.trans hy.symm))⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inl ⟨hx.trans (smul_left_cancel g (hy.trans hx.symm)), hy⟩
  refine commutator_le.mpr fun g hg k hk => ?_
  have he : g⁻¹ • k⁻¹ • x = k⁻¹ • g⁻¹ • x ∧ g⁻¹ • k⁻¹ • y = k⁻¹ • g⁻¹ • y := by
    rcases alt _ (L.inv_mem hg) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases alt _ (L.inv_mem hk) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [h1, h2, h3, h4]
  simp only [mem_inf, mem_stabilizer_iff, commutatorElement_def, mul_smul, he.1, he.2,
    smul_inv_smul, and_self]

variable [FaithfulSMul G Y]

/-- For a faithful action of a commutative group, there is a subset with trivial
setwise stabilizer. -/
public theorem abelian_marks (G Y : Type) [Group G] [MulAction G Y] [FaithfulSMul G Y]
    (h : IsMulCommutative G) : ∃ M : Set Y, stabilizer G M = ⊥ := by
  obtain ⟨M, hm⟩ := orbit_marks (fun _ : Y => (1 : G))
  refine ⟨M, eq_bot_iff.mpr fun g hg => mem_bot.mpr ?_⟩
  apply eq_of_smul_eq_smul (α := Y)
  intro y
  obtain ⟨x, hx, ht⟩ := hm y
  have he : g • x = x := by simpa using ht g hg x (by simp)
  obtain ⟨u, rfl⟩ := hx
  have hc := mem_center_iff.mp ((center_eq_top_iff.mpr h).ge (mem_top g)) u
  rw [one_smul, ← mul_smul, ← hc, mul_smul, he]

/-- In a faithful action of a finite group, if simple projections of order at
most `m` detect the derived subgroup, some subset has a setwise stabilizer
mapping properly under every simple projection of order `m`. -/
public theorem DetectsDerived.marks [Finite G] {m : ℕ} (hd : DetectsDerived m G) (Y : Type)
    [MulAction G Y] [FaithfulSMul G Y] : ∃ M : Set Y, ∀ p : SimpleProjection G,
      Nat.card p.S = m → (stabilizer G M).map p.proj ≠ ⊤ := by
  choose a ha using fun x : Y => hd.break_diagonals (stabilizer G x)
  obtain ⟨M, hm⟩ := orbit_marks a
  refine ⟨M, fun p hp hfull => ?_⟩
  let L := stabilizer G M
  have hder : ⁅L, L⁆.map p.proj = ⊤ := by
    rw [Subgroup.map_commutator, show L.map p.proj = ⊤ from hfull]
    exact p.derived
  have hnorm : p.support.Normal :=
    normal_iInf_normal fun _ => normal_iInf_normal fun hn => normal_iInf_normal fun _ => hn
  have hbot : p.support = ⊥ := by
    refine eq_bot_iff.mpr fun g hg => mem_bot.mpr ?_
    apply eq_of_smul_eq_smul (α := Y)
    intro y
    obtain ⟨x, hx, ht⟩ := hm y
    have hl : p.support ≤ stabilizer G x := by
      apply ha x p hp
      intro s
      obtain ⟨v, hv, he⟩ := hder.ge (mem_top s)
      obtain ⟨hvx, hvy⟩ := pair_commutator L x (a x • x) ht hv
      refine ⟨v, hvx, mem_stabilizer_iff.mpr ?_, he⟩
      rw [mul_smul, mul_smul, mem_stabilizer_iff.mp hvy, inv_smul_smul]
    obtain ⟨u, rfl⟩ := hx
    have hf := mem_stabilizer_iff.mp (hl (hnorm.conj_mem g hg u⁻¹))
    rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at hf
    rw [one_smul, hf]
  have ht := p.map_support
  rw [hbot, Subgroup.map_bot] at ht
  exact bot_ne_top ht

end DistinguishingSet
