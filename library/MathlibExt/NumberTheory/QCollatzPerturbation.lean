/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QAnalogCollatz

/-! # One-step perturbations of the q-Collatz map -/

namespace MetaMathlibExt

@[expose] public section

open PowerSeries

/-- **One-step q-Collatz perturbations with arbitrary offset.** Fix $A, B, V \in \mathbb{F}_2[[q]]$
with nonzero constant coefficients for $A$ and $V$ and no restriction on $B$. For every
$n \in \mathbb{N}$ and $U \in \mathbb{F}_2[[q]]$, there is a $W \in \mathbb{F}_2[[q]]$ with
nonzero constant coefficient such that
$T_{A,B}(U + q^{n+1} V) = T_{A,B}(U) + q^n W$, where $T_{A,B}$ is the q-Collatz map.

Source: Kenneth G. Monks, *On q-Analogs of the 3x+1 Dynamical System*, Journal of Integer
Sequences 28 (2025), Article 25.6.8, Lemma 7 (`jis-2025-25.6.8-lem-7`). The extension to
arbitrary $B$ is derived here. -/
public theorem qCollatz_add_X_pow_mul_of_odd_multiplier (A B : PowerSeries (ZMod 2))
    (hA : constantCoeff A ≠ 0) (n : ℕ) (U V : PowerSeries (ZMod 2))
    (hV : constantCoeff V ≠ 0) :
    ∃ W : PowerSeries (ZMod 2), constantCoeff W ≠ 0 ∧
      qCollatz A B (U + X ^ (n + 1) * V) = qCollatz A B U + X ^ n * W := by
  have hShift (u v : PowerSeries (ZMod 2)) : qShift (u + X * v) = qShift u + v := by
    ext i
    simp [qShift, coeff_succ_X_mul]
  have hpow : X ^ (n + 1) * V = X * (X ^ n * V) := by rw [pow_succ', mul_assoc]
  rw [hpow]
  by_cases hU : constantCoeff U = 0
  · exact ⟨V, hV, by simp [qCollatz, hU, hShift]⟩
  · have h : A * (U + X * (X ^ n * V)) + B =
        (A * U + B) + X * (X ^ n * (A * V)) := by ring
    refine ⟨A * V, ?_, ?_⟩
    · simpa only [map_mul] using mul_ne_zero hA hV
    · simp [qCollatz, hU, h, hShift]

-- The cited statement and named callers retain `hB`; the general companion does not need it.
set_option linter.unusedVariables false in
/-- **A perturbation at $q^{n+1}$ moves to $q^n$ under $T_{A,B}$.** Let $A, B, U, V$ be power
series in $\mathbb{F}_2[[q]]$ with $A$, $B$ and $V$ odd (constant term $1$), let $T_{A,B}$ be the
$q$-analog of the $3x+1$ map, and let $n \ge 0$ be an integer. Then there is an odd power series
$W \in \mathbb{F}_2[[q]]$ with $T_{A,B}(U + q^{n+1} V) = T_{A,B}(U) + q^n W$.

Source: Kenneth G. Monks, *On q-Analogs of the 3x+1 Dynamical System*, Journal of Integer
Sequences 28 (2025), Article 25.6.8, Lemma 7 (`jis-2025-25.6.8-lem-7`). -/
@[nolint unusedArguments]
public theorem qCollatz_add_X_pow_mul (A B : PowerSeries (ZMod 2))
    (hA : constantCoeff A ≠ 0) (hB : constantCoeff B ≠ 0) (n : ℕ) (U V : PowerSeries (ZMod 2))
    (hV : constantCoeff V ≠ 0) :
    ∃ W : PowerSeries (ZMod 2), constantCoeff W ≠ 0 ∧
      qCollatz A B (U + X ^ (n + 1) * V) = qCollatz A B U + X ^ n * W :=
  qCollatz_add_X_pow_mul_of_odd_multiplier A B hA n U V hV

end

end MetaMathlibExt
