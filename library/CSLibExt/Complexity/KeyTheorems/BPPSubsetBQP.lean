/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.Acceptance

/-!
# BPP is contained in BQP

Every language with a polynomial-time verifier of bounded error is decided with the same error
bounds by a polynomial-time generated family of polynomial-size quantum circuits.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory Cslib.Complexity.DenseSAT
open Cslib.Complexity.CookLevin.Hardness Compiler

/-- If the generated circuit realizes the exact random-string count, the BPP bounds transfer. -/
private theorem of_exact_count (L : List Bool → Bool) (hL : L ∈ BPP)
    (simulate : ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
      ∃ (a s : Polynomial ℕ) (g : List Bool → List QGate), IsPolyTime g ∧
        (∀ x, (g x).length ≤ s.eval x.length) ∧
        (∀ x, ∀ G ∈ g x, QGateWellFormed (x.length + a.eval x.length) G) ∧
        ∀ x, acceptProb (applyCircuit _ (g x) (bqpInitState x (a.eval x.length))) =
          ({r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true}.ncard : ℝ) /
            2 ^ (p.eval x.length)) : L ∈ BQP := by
  obtain ⟨p, R, hR, herr⟩ := hL
  obtain ⟨a, s, g, hg, hs, hw, hcount⟩ := simulate p R hR
  refine ⟨a, s, g, hg, hs, hw, fun x => ?_⟩
  rw [hcount]
  have hd : (0 : ℝ) < 2 ^ p.eval x.length := by positivity
  constructor
  · intro hx
    rw [div_le_div_iff₀ (by norm_num) hd, mul_comm _ (3 : ℝ)]
    exact_mod_cast (herr x).1 hx
  · intro hx
    rw [div_le_div_iff₀ hd (by norm_num), mul_comm _ (3 : ℝ), one_mul]
    exact_mod_cast (herr x).2 hx

/-- **BPP is contained in BQP.** Every language decided with bounded error by a probabilistic
polynomial-time verifier (`BPP`) is decided with bounded error by a uniform family of
polynomial-size quantum circuits (`BQP`) (E. Bernstein and U. Vazirani, *Quantum complexity
theory*, SIAM J. Comput. 26 (1997), 1411–1473, Theorem 8.2.2 in the author-hosted version dated
September 8, 1997, where `BQP` is defined by quantum Turing machines; here `BQP` is the circuit
class `Cslib.Complexity.Classes.BQP`). -/
public theorem bpp_subset_bqp :
    BPP ⊆ BQP := by
  intro L hL
  apply of_exact_count L hL
  intro p R hR
  obtain ⟨M⟩ := hR
  let V : Ver R := MetaMathlibExt.TM2Composition.compComputable ToCanonical.computable M
  let E := vE V
  have he : EncAccept V E := encX_acc V.tm (vacc V)
  exact ⟨ancillas V E p, p + 6 * ancillas V E p + 3, gates V E p, gates_poly V E p,
    fun x => (gate_checks V E p he x).2, fun x => (gate_checks V E p he x).1, actual_count V E p he⟩

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
