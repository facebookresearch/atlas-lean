/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.GreaterThan
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open GreaterThanSearch

/-- **Randomized and deterministic communication for unsigned comparison.** For $n\ge 1$,
let the parties hold $n$-bit integers $a,b$. Deterministic communication for deciding $a\ge b$
costs exactly $n+1$ bits. For every real error tolerance $\varepsilon>0$, a public-coin protocol
has error at most $\varepsilon$ on each input pair and worst-case cost at most
$144(\lceil\log_2(n+1)\rceil+k+1)+2$ bits, where $k$ is the least nonnegative integer with
$2^k\ge 1/\varepsilon$. In particular, inverse-polynomial error costs logarithmic communication.

Source: N. Nisan, *The communication complexity of threshold gates*, in *Combinatorics, Paul
Erdős is Eighty*, Vol. 1 (1993), §3.1, Theorem 1a (the comparison protocol in its proof), read
in the author-hosted version <https://www.cs.huji.ac.il/~noam/publications/cc-thrshold.pdf>; the
displayed constants and the deterministic equality are proved here. -/
theorem greaterThan_communication_bounds {n : ℕ} (hn : 0 < n) :
    commComplexity (greaterThan n) = n + 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
        (P : PublicCoinProtocol (Fin (2 ^ n)) (Fin (2 ^ n)) R),
        P.cost ≤ 144 * (Nat.clog 2 (n + 1) + Nat.clog 2 ⌈1 / ε⌉₊ + 1) + 2 ∧
        ∀ a b, (P.errorProb (greaterThan n) a b : ℝ) ≤ ε := by
  refine ⟨commComplexity_greaterThan hn, fun ε hε => ?_⟩
  let k := Nat.clog 2 ⌈1 / ε⌉₊
  refine ⟨_, inferInstance, inferInstance, publicProtocol n k, cost_publicProtocol_le _ _, ?_⟩
  intro a b
  have h : (1 / ε : ℝ) ≤ (2 : ℝ) ^ k := calc
    _ ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈1 / ε⌉₊
  have he : ((publicProtocol n k).errorProb (greaterThan n) a b : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
    have bound := (Rat.cast_le (K := ℝ)).mpr (error_publicProtocol_le (k := k) a b)
    simpa using bound
  rw [div_pow, one_pow] at he
  exact he.trans ((div_le_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ hε).mp h]))

end MathlibExt.Computability.CommunicationComplexity
