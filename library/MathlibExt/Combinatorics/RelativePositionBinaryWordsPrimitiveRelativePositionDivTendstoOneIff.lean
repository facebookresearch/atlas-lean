/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import MathlibExt.Combinatorics.Words.LetterFrequencyEquivalences


/-!
# Relative position asymptotic to n and the golden ratio
For a primitive binary substitution and a fixed point containing both letters infinitely
often, the normalized relative position tends to one exactly when the golden vector is
a right eigenvector of the incidence matrix.
A positive right eigenvector `(u, 1)` of the incidence matrix gives the normalized relative
position the limit `u - 1 / u`, which is one for positive `u` exactly when `u` is the golden ratio.
Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position
in Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5
(arXiv:2410.12173), Lemma 41 (`jis-2025-25.1.5-lem-41`).
-/
namespace MetaMathlibExt
open Filter Topology

-- The positive root of the quadratic satisfied by the ratio of the eigenvector's coordinates.
private theorem exists_pos_eigenvector (a : ℕ) {b c : ℕ} (d : ℕ) (hb : 0 < b) (hc : 0 < c) :
    ∃ u : ℝ, 0 < u ∧ ∃ k : ℝ,
      ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![u, 1] =
        k • ![u, 1] := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  let s := √((a - d : ℝ) ^ 2 + 4 * b * c)
  have hs : s ^ 2 = (a - d : ℝ) ^ 2 + 4 * b * c := Real.sq_sqrt (by positivity)
  have hlt : |(a - d : ℝ)| < s :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith [mul_pos hb' hc'])
  let u := (a - d + s) / (2 * c)
  have hu : a * u + b = (c * u + d) * u := by
    dsimp only [u]
    field_simp
    linarith [hs]
  refine ⟨u, div_pos (by linarith [(abs_lt.mp hlt).1]) (by positivity), c * u + d, ?_⟩
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hu
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

open Filter Topology in
/-- **Relative position asymptotic to $n$ and the golden ratio.** Let $\varrho$ be a substitution
on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$), and suppose $\varrho$ is primitive (some power of $M$ has all
entries positive). Let $w$ be a one-sided fixed point of $\varrho$ (so $\varrho(w) = w$) in which
both letters occur infinitely often, let $p_a(n)$ and $p_b(n)$ be the positions of the $n$-th $a$
and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$. Then $r(n)/n \to 1$ as
$n \to \infty$ if and only if $(\varphi, 1)^T$ is an eigenvector of $M$, where
$\varphi = (1 + \sqrt 5)/2$ is the golden ratio.

Since $(\varphi, 1)^T$ is positive, this is the same as being a right Perron–Frobenius
eigenvector of $M$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 41
(`jis-2025-25.1.5-lem-41`). -/
public theorem primitive_relativePosition_div_tendsto_one_iff (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w) :
    Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 1) ↔
      ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
          (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec
          ![Real.goldenRatio, 1] = c • ![Real.goldenRatio, 1]
    := by
  -- A positive eigenvector $(u, 1)^T$ gives the normalized relative position the limit $u - 1/u$.
  have hlim {u k : ℝ} (hu : 0 < u)
      (heig : ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec
          ![u, 1] = k • ![u, 1]) :
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (u - 1 / u)) := by
    have hd₀ : 0 < 1 / (u + 1) := by positivity
    have hd₁ : 1 / (u + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have ha : 1 - 1 / (u + 1) = u / (u + 1) := by field_simp; ring
    have hfa := tendsto_letterCount_div_of_primitive_substitution ϱ hprim hu heig hfix
    rw [← ha] at hfa
    convert tendsto_relativePosition_div_of_frequency hd₀ hd₁
      (((letter_frequency_tfae hw hd₀ hd₁).out 1 2).mpr hfa) using 2
    rw [ha]
    field_simp
    ring
  constructor
  · intro h
    obtain ⟨hb, hc⟩ := count_pos_of_primitive_substitution ϱ hprim
    obtain ⟨u, hu, k, hk⟩ := exists_pos_eigenvector ((ϱ true).count true)
      ((ϱ false).count false) hb hc
    have h₁ : u - 1 / u = 1 := tendsto_nhds_unique (hlim hu hk) h
    have hφ : u = Real.goldenRatio := by
      field_simp at h₁
      nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
    exact ⟨k, hφ ▸ hk⟩
  · rintro ⟨k, hk⟩
    simpa only [one_div, Real.inv_goldenRatio, sub_neg_eq_add, Real.goldenRatio_add_goldenConj]
      using hlim Real.goldenRatio_pos hk

end MetaMathlibExt
