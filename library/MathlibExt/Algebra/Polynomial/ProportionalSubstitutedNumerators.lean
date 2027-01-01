/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Equal reduced composites have proportional numerators
-/

public section

namespace Polynomial

/-- **Equal reduced composites have proportional numerators.** Let $K$ be a field, let
$f_1, f_2 \in K[x]$ be nonconstant, and for $i = 1, 2$ let $a_i, b_i \in K[T]$ be relatively prime
with $b_i \ne 0$. If the fractions $a_1(f_1)/b_1(f_1)$ and $a_2(f_2)/b_2(f_2)$ are equal in the
field `RatFunc K` of rational functions, the fraction field of $K[x]$, then
$a_1(f_1) = c \, a_2(f_2)$ for some nonzero $c \in K$. Here $a_i(f_i)$ is the composite
`a_i.comp f_i`. The roadmap page also assumes that the common value is nonconstant; the
conclusion holds without that assumption.

Source: the ATLAS roadmap page *Equal reduced composites have proportional numerators*, after
[Robert M. Beals, Joseph L. Wetherell and Michael E. Zieve, *Polynomials with a common
composite*, *Israel Journal of Mathematics* **174** (2009), 93–117][beals2009polynomials]
(not read; unverified); read in arXiv:0707.1552v2, whose numbering and pages are used:
Theorem 3.1, first proof, from the cross-multiplied identity through the proportionality of the
numerators, §3, p. 4. -/
theorem exists_comp_eq_C_mul_comp_of_div_eq_div {K : Type*} [Field K]
    {f₁ f₂ a₁ a₂ b₁ b₂ : K[X]} (hf₁ : 0 < f₁.natDegree) (hf₂ : 0 < f₂.natDegree)
    (hab₁ : IsCoprime a₁ b₁) (hab₂ : IsCoprime a₂ b₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : algebraMap K[X] (RatFunc K) (a₁.comp f₁) / algebraMap K[X] (RatFunc K) (b₁.comp f₁) =
      algebraMap K[X] (RatFunc K) (a₂.comp f₂) / algebraMap K[X] (RatFunc K) (b₂.comp f₂)) :
    ∃ c : K, c ≠ 0 ∧ a₁.comp f₁ = C c * a₂.comp f₂ := by
  have hB : ∀ {b f : K[X]}, 0 < f.natDegree → b ≠ 0 → b.comp f ≠ 0 := by
    intro b f hf hb hbf
    rcases comp_eq_zero_iff.mp hbf with h | ⟨-, h⟩
    · exact hb h
    · have h' := congrArg natDegree h
      rw [natDegree_C] at h'
      omega
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hB₁ : algebraMap K[X] (RatFunc K) (b₁.comp f₁) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (hB hf₁ hb₁)
  have hB₂ : algebraMap K[X] (RatFunc K) (b₂.comp f₂) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (hB hf₂ hb₂)
  have hcross : a₁.comp f₁ * b₂.comp f₂ = a₂.comp f₂ * b₁.comp f₁ := by
    apply hinj
    rw [div_eq_div_iff hB₁ hB₂] at heq
    simpa only [map_mul] using heq
  have hc₁ : IsCoprime (a₁.comp f₁) (b₁.comp f₁) := hab₁.map (compRingHom f₁)
  have hc₂ : IsCoprime (a₂.comp f₂) (b₂.comp f₂) := hab₂.map (compRingHom f₂)
  have hd₁ : a₁.comp f₁ ∣ a₂.comp f₂ := hc₁.dvd_of_dvd_mul_right ⟨b₂.comp f₂, hcross.symm⟩
  have hd₂ : a₂.comp f₂ ∣ a₁.comp f₁ := hc₂.dvd_of_dvd_mul_right ⟨b₁.comp f₁, hcross⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hd₁ hd₂
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨r⁻¹, inv_ne_zero hr.ne_zero, ?_⟩
  rw [← hu, ← hru, mul_comm (a₁.comp f₁), ← mul_assoc, ← C_mul, inv_mul_cancel₀ hr.ne_zero, C_1,
    one_mul]

end Polynomial
