/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A quaternary anisotropic form over the p-adic numbers -/

namespace MetaMathlibExt

private lemma normOne {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (u : ℤ_[p]) :
    ‖u ^ 2 + 1‖ = 1 := by
  apply PadicInt.isUnit_iff.mp; by_contra hn
  have mem : u^2+1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact hn
  change PadicInt.toZMod (u^2+1) = 0 at mem
  rw [map_add,map_one,map_pow] at mem
  apply (ZMod.exists_sq_eq_neg_one_iff.mp ?_) hp
  exact ⟨PadicInt.toZMod u, by rw [← sq,eq_neg_of_add_eq_zero_left mem]⟩

private lemma normLarger {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (x y : ℚ_[p])
    (h : ‖x‖ ≤ ‖y‖) : ‖x^2+y^2‖ = ‖y‖^2 := by
  by_cases hy : y = 0
  · subst y; simp at h; simp [h]
  let u : ℤ_[p] := ⟨x/y, by
    change ‖x/y‖ ≤ 1; rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hy)).mpr h⟩
  have e : x^2+y^2 = y^2*((u^2+1 : ℤ_[p]) : ℚ_[p]) := by
    push_cast; change _ = y^2*((x/y)^2+1); field_simp
  rw [e,norm_mul,norm_pow,PadicInt.norm_coe,normOne hp,mul_one]

private lemma binary {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (x y : ℚ_[p]) :
    ∃ t : ℚ_[p], ‖x^2+y^2‖ = ‖t‖^2 ∧ (t = 0 ↔ x = 0 ∧ y = 0) := by
  rcases le_total ‖x‖ ‖y‖ with h | h
  · refine ⟨y,normLarger hp x y h,?_,⟩
    constructor
    · rintro rfl; exact ⟨(by simpa using h), rfl⟩
    · exact And.right
  · refine ⟨x,by rw [add_comm]; exact normLarger hp y x h,?_⟩
    constructor
    · rintro rfl; exact ⟨rfl, (by simpa using h)⟩
    · exact And.left

/-- **A four-variable quadratic form is anisotropic over the p-adics at primes 3 modulo 4.**
If $p$ is prime with $p\equiv3\pmod4$, then $x^2+y^2+pz^2+pw^2=0$ over $\mathbb Q_p$
forces all four coordinates to vanish.

Source: P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
Chapter 2, Example 2.29, p. 73. -/
public theorem padic_three_mod_four_quaternary_anisotropy (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (x y z w : ℚ_[p]) (h : x ^ 2 + y ^ 2 + p * z ^ 2 + p * w ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨a,ha,za⟩ := binary hp x y
  obtain ⟨b,hb,zb⟩ := binary hp z w
  have e : x^2+y^2 = -((p : ℚ_[p])*(z^2+w^2)) := by linear_combination h
  have E := congrArg (fun t : ℚ_[p] ↦ ‖t‖) e
  change ‖x^2+y^2‖ = ‖-((p : ℚ_[p])*(z^2+w^2))‖ at E
  rw [ha,norm_neg,norm_mul,hb,Padic.norm_p] at E
  have pp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  by_cases h₁ : a = 0
  · obtain ⟨rfl,rfl⟩ := za.mp h₁; rw [h₁,norm_zero,zero_pow (by decide : 2≠0)] at E
    have h₂ : b = 0 := by
      rcases mul_eq_zero.mp E.symm with H | H
      · exact (inv_ne_zero (by positivity) H).elim
      · simpa using H
    exact ⟨rfl,rfl,zb.mp h₂⟩
  · have h₂ : b ≠ 0 := by rintro rfl; simp [h₁] at E
    rw [Padic.norm_eq_zpow_neg_valuation h₁,Padic.norm_eq_zpow_neg_valuation h₂] at E
    have eqpow : (p:ℝ)^(-a.valuation*2) = (p:ℝ)^((-1:ℤ) + -b.valuation*2) := by
      simpa [zpow_add₀ (by positivity : (p:ℝ)≠0),zpow_mul] using E
    have H := (zpow_right_inj₀ (by positivity : 0 < (p:ℝ)) pp.ne').mp eqpow
    omega

end MetaMathlibExt
