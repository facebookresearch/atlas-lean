/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace

/-!
# Restricting an ordinary character to quaternion elements

Averaging an operator of fourth power one extracts an integral eigenspace multiplicity.
Applying this to the fourth-root twists recovers the integer value at a real order-four class
and the multiplicity that measures the degree lost at its square.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

private theorem sum_four_trace {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U : Module.End ℂ V) (h : U ^ 4 = 1) : ∃ r : ℕ,
    (4 : ℂ) * r = LinearMap.trace ℂ V (1 + U + U ^ 2 + U ^ 3) := by
  let A := 1 + U + U ^ 2 + U ^ 3
  have hAU : A * U = A := by
    simp only [A, add_mul, one_mul, ← sq, ← pow_succ, h]
    abel
  have h2 : A * U ^ 2 = A := by rw [sq, ← mul_assoc, hAU, hAU]
  have h3 : A * U ^ 3 = A := by rw [pow_succ, ← mul_assoc, h2, hAU]
  have hAA : A * A = (4 : ℂ) • A := by
    conv_lhs => arg 2; change 1 + U + U ^ 2 + U ^ 3
    rw [mul_add, mul_add, mul_add, mul_one, hAU, h2, h3]
    module
  let E := (4 : ℂ)⁻¹ • A
  have hE : IsIdempotentElem E := by
    change ((4 : ℂ)⁻¹ • A) * ((4 : ℂ)⁻¹ • A) = _
    rw [smul_mul_smul_comm, hAA, smul_smul]
    norm_num [E]
  refine ⟨Module.finrank ℂ (LinearMap.range E), ?_⟩
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem E).mpr hE).trace
  change LinearMap.trace ℂ V ((4 : ℂ)⁻¹ • A) = _ at htr
  rw [map_smul, smul_eq_mul] at htr
  change _ = LinearMap.trace ℂ V A
  linear_combination -4 * htr

private theorem fourier_rank {G : Type} [Group G] (c : Irr G) (p : G) (hp : p ^ 4 = 1)
    (z : ℂ) (hz : z ^ 4 = 1) : ∃ r : ℕ, (4 : ℂ) * r = Irr.charFun G c 1 + z * Irr.charFun G c p +
      z ^ 2 * Irr.charFun G c (p ^ 2) + z ^ 3 * Irr.charFun G c (p ^ 3) := by
  let V := (Irr.repBundle G c).val
  let ρ : Representation ℂ G V := V.ρ
  have hT : (z • ρ p) ^ 4 = 1 := by rw [smul_pow, ← map_pow, hp, hz, map_one, one_smul]
  obtain ⟨r, hr⟩ := sum_four_trace (z • ρ p) hT
  refine ⟨r, ?_⟩
  simpa only [smul_pow, ← map_pow, map_add, map_smul, smul_eq_mul, Irr.charFun_eq_repBundle_char,
    Representation.character, map_one, ρ, V] using hr

/-- **Integer value and degree defect on a real order-four class.** For a finite-dimensional
irreducible complex character $\chi$, suppose $p^4=1$ and $p^3$ is conjugate to $p$. Then
$\chi(p)$ is a rational integer and $\chi(1)-\chi(p^2)=4r$ for a nonnegative integer $r$.
The case $r=0$ is included. The multiplicities are obtained from the three fourth-root
idempotents with weights $1,-1,i$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, quaternion restriction and the table (14.16), p. 317)][dade1971simple]. -/
public theorem real_fourth_character_data {G : Type} [Group G] (c : Irr G) (p : G) (hp : p ^ 4 = 1)
    (hreal : IsConj p (p ^ 3)) : ∃ (b : ℤ) (r : ℕ), Irr.charFun G c p = b ∧
      Irr.charFun G c (p ^ 2) = Irr.charFun G c 1 - 4 * r := by
  have h3 : Irr.charFun G c (p ^ 3) = Irr.charFun G c p := by
    obtain ⟨g, hg⟩ := isConj_iff.mp hreal
    rw [← hg, ← Irr.charFun_repBundle, FDRep.char_conj]
  obtain ⟨a, ha⟩ := fourier_rank c p hp 1 (by norm_num)
  obtain ⟨d, hd⟩ := fourier_rank c p hp (-1) (by norm_num)
  obtain ⟨r, hr⟩ := fourier_rank c p hp Complex.I (by norm_num [pow_succ, Complex.I_mul_I])
  rw [h3] at ha hd hr
  norm_num [pow_succ, Complex.I_mul_I] at ha hd hr
  refine ⟨(a : ℤ) - d, r, ?_, ?_⟩
  · push_cast
    linear_combination (hd - ha) / 4
  · rw [sq]
    linear_combination hr

private abbrev Q := QuaternionGroup 2

private abbrev axis : Q := QuaternionGroup.xa 0

private abbrev centerPoint : Q := QuaternionGroup.a 2

/-- **Quaternion multiplicities under full fusion.** Suppose $f:Q_8\to G$ sends the six elements
of order four into one conjugacy class. Write $p=f(j)$ for the image of one quaternion generator
and $t=f(-1)$. For every irreducible character of degree $d$ there are $b\in\mathbb Z$ and
$r,m\ge0$ with $\chi(p)=b$, $\chi(t)=d-4r$, and $d=4m+2r-3b$. Here $m$ is the multiplicity of
the trivial representation on restriction to $Q_8$. No faithfulness is required.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, (14.16) and Lemma 14.14, pp. 316–317)][dade1971simple]. -/
public theorem fused_quaternion_character_data {G : Type} [Group G] (f : QuaternionGroup 2 →* G)
    (hf : ∀ q : QuaternionGroup 2, q * q ≠ 1 → IsConj (f (QuaternionGroup.xa 0)) (f q))
    (c : Irr G) : ∃ (b : ℤ) (r m : ℕ), Irr.charFun G c (f (QuaternionGroup.xa 0)) = b ∧
      Irr.charFun G c (f (QuaternionGroup.a 2)) = Irr.charFun G c 1 - 4 * r ∧
      Irr.charFun G c 1 = 4 * (m : ℂ) + 2 * r - 3 * b := by
  classical
  let χ := Irr.charFun G c
  let V := (Irr.repBundle G c).val
  let ρ : Representation ℂ Q V := V.ρ.comp f
  have h4 : f axis ^ 4 = 1 := by rw [← map_pow, show axis ^ 4 = 1 by decide, map_one]
  have hreal : IsConj (f axis) (f axis ^ 3) := by
    rw [← map_pow]
    exact hf _ (by decide)
  obtain ⟨b, r, hb, hr⟩ := real_fourth_character_data c (f axis) h4 hreal
  have ht : f axis ^ 2 = f centerPoint := by rw [← map_pow]; rfl
  rw [ht] at hr
  let m := Module.finrank ℂ ρ.invariants
  have hen : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have invertCard : Invertible (Nat.card Q : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hmean := ρ.card_inv_mul_sum_char_eq_finrank
  change (Nat.card Q : ℂ)⁻¹ * ∑ q : Q, Representation.character V.ρ (f q) = m at hmean
  have hv (q : Q) : Representation.character V.ρ (f q) = χ (f q) :=
    (Irr.charFun_eq_repBundle_char G c _).symm
  let S := Finset.univ.filter fun q : Q ↦ q ≠ 1 ∧ q ≠ centerPoint
  have h6 : S.card = 6 := by decide +revert
  have hs (q : Q) (hq : q ∈ S) : χ (f q) = χ (f axis) := by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨g, hg⟩ := isConj_iff.mp (hf q ((by decide : ∀ y : Q,
      y ≠ 1 → y ≠ centerPoint → y * y ≠ 1) q h1 h2))
    simp only [χ, ← hg, ← Irr.charFun_repBundle, FDRep.char_conj]
  have hun : (Finset.univ : Finset Q) = insert 1 (insert centerPoint S) := by
    ext q
    by_cases hq : q = 1 <;> by_cases hz : q = centerPoint <;> simp [S, hq, hz]
  have htS : centerPoint ∉ S := by simp [S]
  have h1S : (1 : Q) ∉ insert centerPoint S := by simp [S, show (1 : Q) ≠ centerPoint by decide]
  rw [hen] at hmean
  simp only [hv] at hmean
  rw [hun, Finset.sum_insert h1S, Finset.sum_insert htS, Finset.sum_congr rfl hs,
    Finset.sum_const, h6, nsmul_eq_mul, map_one] at hmean
  change (8 : ℂ)⁻¹ * (Irr.charFun G c 1 + (Irr.charFun G c (f centerPoint) +
    6 * Irr.charFun G c (f axis))) = m at hmean
  rw [hr, hb] at hmean
  exact ⟨b, r, m, hb, hr, by linear_combination 4 * hmean⟩

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
