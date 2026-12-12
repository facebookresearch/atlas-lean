/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Norm of an ideal dividing an integer

Let `K` be a number field of degree `n = [K : ℚ]`, let `d ≥ 1` be an integer and let `D` be an
ideal of the ring of integers `𝓞 K` that contains `d`. Then the absolute norm `N(D)` divides
`d ^ n`, which bounds `log N(D)` between `0` and `n log d`; when `d = p ^ k` is a prime power,
`N(D)` is a power `p ^ h` with `h ≤ n k`. Raynaud uses this for the different of an isogeny of
degree `d` in the proof of Corollaire 2.1.4 of *Hauteurs et isogénies*.

## Main results

* `NumberField.absNorm_dvd_pow_of_span_natCast_le`: if `d 𝓞 K ⊆ D` with `d ≥ 1`, then `N(D)`
  divides `d ^ n`, the logarithmic bounds hold, and for `d = p ^ k` the norm is `p ^ h` with
  `h ≤ n k`.

## References

* M. Raynaud, *Hauteurs et isogénies*, Exposé VII in *Séminaire sur les pinceaux arithmétiques :
  la conjecture de Mordell*, Astérisque 127 (1985), 199–234.
-/

@[expose] public section

open scoped NumberField

namespace NumberField

/-- **Norm of an ideal dividing an integer.** Let $K$ be a number field of degree
$n = [K:\mathbb{Q}]$ with ring of integers $\mathcal{O}$, let
$\operatorname{N}(D) = \#(\mathcal{O}/D)$ be the absolute norm of a nonzero ideal $D$ of
$\mathcal{O}$ (`Ideal.absNorm`), let $d \ge 1$ be an integer, and let $D$ be an ideal of
$\mathcal{O}$ with $d\mathcal{O} \subseteq D$.

1. $\operatorname{N}(D)$ divides $d^n$. In particular
   $0 \le \log \operatorname{N}(D) \le n \log d$, and
   $\bigl\lvert -\frac{n}{2} \log d + \log \operatorname{N}(D) \bigr\rvert \le \frac{n}{2} \log d$.
2. If $d = p^k$ with $p$ prime and $k \ge 0$, then $\operatorname{N}(D) = p^h$ for an integer $h$
   with $0 \le h \le nk$, and $-\frac{n}{2} \log d + \log \operatorname{N}(D) = \frac{m}{2} \log p$
   with $m = 2h - nk$ and $\lvert m \rvert \le nk$.

Here $d$, $k$ and $h$ are natural numbers, $m$ is the integer $2h - nk$, and $\log$ is the
natural logarithm `Real.log`. (M. Raynaud, *Hauteurs et isogénies*, Astérisque 127 (1985),
proof of Corollaire 2.1.4, pp. 207–208, where $D$ is the different of an isogeny of degree $d$.)
-/
theorem absNorm_dvd_pow_of_span_natCast_le {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (hd : 1 ≤ d) {D : Ideal (𝓞 K)} (hD : Ideal.span {(d : 𝓞 K)} ≤ D) :
    (Ideal.absNorm D ∣ d ^ Module.finrank ℚ K ∧
      0 ≤ Real.log (Ideal.absNorm D) ∧
      Real.log (Ideal.absNorm D) ≤ Module.finrank ℚ K * Real.log d ∧
      |-(Module.finrank ℚ K / 2 : ℝ) * Real.log d + Real.log (Ideal.absNorm D)| ≤
        Module.finrank ℚ K / 2 * Real.log d) ∧
    ∀ p k : ℕ, p.Prime → d = p ^ k →
      ∃ h : ℕ, Ideal.absNorm D = p ^ h ∧ h ≤ Module.finrank ℚ K * k ∧
        -(Module.finrank ℚ K / 2 : ℝ) * Real.log d + Real.log (Ideal.absNorm D) =
          ((2 * h - Module.finrank ℚ K * k : ℤ) : ℝ) / 2 * Real.log p ∧
        |(2 * h - Module.finrank ℚ K * k : ℤ)| ≤ Module.finrank ℚ K * k := by
  set n := Module.finrank ℚ K with hn
  have hdvd : Ideal.absNorm D ∣ d ^ n := by
    rw [hn, ← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le hD
  have hpos : 0 < Ideal.absNorm D := Nat.pos_of_dvd_of_pos hdvd (by positivity)
  have hle : (Ideal.absNorm D : ℝ) ≤ (d : ℝ) ^ n := by
    exact_mod_cast Nat.le_of_dvd (by positivity) hdvd
  have hlog₀ : 0 ≤ Real.log (Ideal.absNorm D) := Real.log_nonneg (by exact_mod_cast hpos)
  have hlog₁ : Real.log (Ideal.absNorm D) ≤ n * Real.log d := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hpos) hle
  refine ⟨⟨hdvd, hlog₀, hlog₁, abs_le.2 ⟨by linarith, by linarith⟩⟩, ?_⟩
  rintro p k hp rfl
  rw [← pow_mul, mul_comm k] at hdvd
  obtain ⟨h, hh, hN⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  refine ⟨h, hN, hh, ?_, abs_le.2 ⟨by omega, by omega⟩⟩
  rw [hN]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

end NumberField
