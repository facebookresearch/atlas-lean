/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.GCongr

/-!
# Size and error budgets for hardness amplification

The explicit gate counts and error rates shared by the modules of the worst-case to
average-case hardness amplification: the cost of a lookup table on a few wires, the size of the
circuit that the worst-case to mild-hardness reduction builds, the mild-hardness error rate, and
the size budget of the test circuits in the derandomized XOR lemma.
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

set_option autoImplicit false

/-- **Bit strings of a fixed length.** Assignments of booleans to $n$ inputs. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- **Cost of a lookup table.** A Boolean function of $b$ wires is computed by at most
$2^b + b + 1$ gates: $b$ negations, one conjunction per accepted assignment and one
disjunction. -/
def lookupCost (b : ℕ) : ℕ := 2 ^ b + b + 1

/-- **Size of the worst-case reconstruction circuit.** The gate budget
$(2\ell+1)\bigl((m 2^h + 1) K (m L(h) + s + L(2K)) + L(K)\bigr) + 2(2\ell+1)(2\ell+3) + \ell + 8$,
where $L$ is the lookup cost, of the circuit that computes a function on $\ell$ bits from a circuit
of size $s$ for its low-degree extension over a field of $K$-bit elements in $m$ variables with
blocks of $h$ bits. -/
def wtmSize (ℓ m h K s : ℕ) : ℕ :=
  (2 * ℓ + 1) * ((m * 2 ^ h + 1) * K * (m * lookupCost h + s + lookupCost (2 * K)) +
    lookupCost K) + 2 * (2 * ℓ + 1) * (2 * ℓ + 3) + ℓ + 8

/-- **Mild-hardness error rate.** The rate $\delta_1 = 1 / (2^{m+4} K (m(2^h - 1) + 1))$ of the
low-degree extension in $m$ variables with blocks of $h$ bits over a field of $K$-bit elements. -/
def mildDelta (m h K : ℕ) : ℚ := 1 / (2 ^ (m + 4) * K * (m * (2 ^ h - 1) + 1))

/-- **Test budget of the derandomized XOR lemma.** The gate budget
$s + 2(D + 2n + \kappa) + k(L(a) + 6) + 4$ of the circuits that the hybrid argument tests against
the model, for a circuit of size $s$, a seed with design universe $D$, blocks of $n$ bits, hash
index length $\kappa$, $k$ copies and design intersections at most $a$. -/
def dxorTest (s D n κ k a : ℕ) : ℕ := s + 2 * (D + 2 * n + κ) + k * (lookupCost a + 6) + 4

/-- **Monotonicity of the trial circuit size.** `wtmSize ℓ m h K s` is monotone in $s$. -/
theorem wtmSize_mono (ℓ m h K : ℕ) {s s' : ℕ} (hs : s ≤ s') :
    wtmSize ℓ m h K s ≤ wtmSize ℓ m h K s' := by
  unfold wtmSize
  gcongr

end Cslib.Complexity.NisanWigderson.Amplification
