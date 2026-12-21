/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Balanced binary codes and small-bias column generators

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Definitions 24.2.10–24.2.11, p. 463, and Proposition
24.2.12, p. 464.
-/

public section

namespace Cslib.CodingTheory

open Matrix Finset LinearCode

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [Nonempty σ]

/-- **Balanced binary code.** Distinct words have relative Hamming distance in
$[1/2-\varepsilon,1/2+\varepsilon]$, with the denominator equal to the block length.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Definition 24.2.11, p. 463. -/
@[expose] def IsBalancedBinaryCode (C : LinearCode (ZMod 2) σ) (ε : ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (hammingDist x y : ℝ) / Fintype.card σ ∈ Set.Icc (1/2 - ε) (1/2 + ε)

/-- **Small-bias generator.** For a uniformly drawn seed $j$, the probability that a nonzero
binary linear functional is one on $g(j)$ differs from $1/2$ by at most $\varepsilon$.
Different seeds are allowed to give the same point.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Definition 24.2.10, p. 463, for uniformly sampled binary
seeds; the definition here allows any finite nonempty seed type. -/
@[expose] noncomputable def IsSmallBiasGenerator (g : σ → κ → ZMod 2) (ε : ℝ) : Prop :=
  ∀ ℓ : Module.Dual (ZMod 2) (κ → ZMod 2), ℓ ≠ 0 →
    |(((PMF.uniformFintype σ).map (fun j ↦ ℓ (g j))) 1).toReal - 1/2| ≤ ε

private theorem probability_one (v : σ → ZMod 2) :
    (((PMF.uniformFintype σ).map v) 1).toReal = (hammingNorm v : ℝ) / Fintype.card σ := by
  classical
  have h (x : ZMod 2) : 1 = x ↔ x ≠ 0 := (by decide : ∀ a : ZMod 2, 1 = a ↔ a ≠ 0) x
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, h, ← sum_filter,
    sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    div_eq_mul_inv, hammingNorm]

private theorem band_iff (z ε : ℝ) : |z - 1/2| ≤ ε ↔ z ∈ Set.Icc (1/2 - ε) (1/2 + ε) := by
  rw [abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

private theorem smallBias_iff (G : Matrix κ σ (ZMod 2)) (ε : ℝ) :
    IsSmallBiasGenerator G.col ε ↔ ∀ m : κ → ZMod 2, m ≠ 0 →
      (hammingNorm (encode G m) : ℝ) / Fintype.card σ ∈ Set.Icc (1/2 - ε) (1/2 + ε) := by
  let e := (dotForm (F := ZMod 2) (ι := κ)).toDual dotForm_nondegenerate
  have ev (m : κ → ZMod 2) : (fun j ↦ e m (G.col j)) = encode G m := rfl
  constructor
  · intro h m hm
    have H := h (e m) (fun h0 ↦ hm (e.map_eq_zero_iff.mp h0))
    simpa only [ev, probability_one, band_iff] using H
  · intro h ℓ hℓ
    obtain ⟨m, rfl⟩ := e.surjective ℓ
    have hm : m ≠ 0 := fun h0 ↦ hℓ (h0 ▸ e.map_zero)
    simpa only [ev, probability_one, band_iff] using h m hm

/-- **Small bias implies balance.** If the uniformly sampled column of a binary matrix passes
every nonzero linear test within $\varepsilon$ of fair, all distinct words in the row-generated
code have relative distance within $\varepsilon$ of $1/2$. No rank assumption is needed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Proposition 24.2.12(2), p. 464, for a binary seed space; the
implication here allows arbitrary finite nonempty seed types. -/
theorem IsSmallBiasGenerator.isBalancedBinaryCode {G : Matrix κ σ (ZMod 2)} {ε : ℝ}
    (h : IsSmallBiasGenerator G.col ε) : IsBalancedBinaryCode (ofGenerator G) ε := by
  intro x hx y hy hxy
  obtain ⟨a, rfl⟩ := mem_ofGenerator.mp hx
  obtain ⟨b, rfl⟩ := mem_ofGenerator.mp hy
  have hm : a - b ≠ 0 := sub_ne_zero.mpr (fun he ↦ hxy (he ▸ rfl))
  have hz := (smallBias_iff G ε).mp h (a-b) hm
  rw [hammingDist_eq_hammingNorm_sub]
  exact (show encode G (a-b) = encode G a - encode G b from sub_vecMul G a b) ▸ hz

/-- **Balance is equivalent to small bias for an injective encoder.** Let $G$ be a binary
matrix whose rows generate the code. With distinct messages encoding to distinct words, the
distance requirement on the generated code is exactly the small-bias requirement on the indexed
columns of $G$, with the same $\varepsilon$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Proposition 24.2.12(1)–(2), p. 464. The generator-to-code
direction here allows any finite nonempty seed type. -/
theorem isBalancedBinaryCode_iff_isSmallBiasGenerator {G : Matrix κ σ (ZMod 2)}
    (hinj : Function.Injective (encode G)) (ε : ℝ) :
    IsBalancedBinaryCode (ofGenerator G) ε ↔ IsSmallBiasGenerator G.col ε := by
  refine ⟨fun h ↦ (smallBias_iff G ε).mpr (fun m hm ↦ ?_), fun h ↦ h.isBalancedBinaryCode⟩
  have hzero : encode G 0 = 0 := zero_vecMul G
  have hn : encode G m ≠ 0 := fun h0 ↦ hm (hinj (h0.trans hzero.symm))
  simpa only [hammingDist_zero_right] using
    h (encode G m) (encode_mem_ofGenerator G m) 0 (ofGenerator G).zero_mem hn

/-- **Small bias below $1/2$ forces injectivity.** If the column generator has bias strictly
below $1/2$, distinct messages have distinct encodings.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.2, Definition 24.2.10, p. 463, for the small-bias condition.
The injectivity consequence for $\varepsilon<1/2$ is proved here. -/
theorem IsSmallBiasGenerator.injective_encode {G : Matrix κ σ (ZMod 2)} {ε : ℝ}
    (h : IsSmallBiasGenerator G.col ε) (hε : ε < 1 / 2) : Function.Injective (encode G) := by
  intro a b hab
  by_contra hn
  have hzero : encode G (a-b) = 0 := (sub_vecMul G a b).trans (sub_eq_zero.mpr hab)
  have hlo := ((smallBias_iff G ε).mp h _ (sub_ne_zero.mpr hn)).1
  rw [hzero] at hlo
  simp only [hammingNorm_zero, Nat.cast_zero, zero_div] at hlo
  linarith

end Cslib.CodingTheory
