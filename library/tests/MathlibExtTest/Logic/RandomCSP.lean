/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.RandomCSP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Random constraints for parity and nullary predicates

Exactly four bit triples have even parity. The uniform measure on these four triples
is uniform on each pair of coordinates, despite the deterministic third bit. The nullary
test specializes the optimum bound to the predicate rejecting its unique input.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter RandomCSP
open scoped Topology

namespace RandomCSPTest

/-- **Three-variable XOR predicate.** Encoding $+1$ by false, the predicate
$P(a,b,c)=[abc=1]$ accepts precisely when the XOR of the three bits is false. -/
def threeXor (z : Fin 3 → Bool) : Bool := !(xor (xor (z 0) (z 1)) (z 2))

private def solutions := univ.filter fun z => threeXor z

private theorem count_solutions : solutions.card = 4 := by decide

/-- **Density of three-variable XOR.** Four of the eight sign triples satisfy the predicate,
so $\rho(P)=1/2$. -/
theorem density_threeXor : density threeXor = 1 / 2 := by
  change (solutions.card : ℝ) / 2 ^ 3 = _
  rw [count_solutions]
  norm_num

private def cylinder (S : Finset (Fin 3)) (b : Fin 3 → Bool) :=
  univ.filter fun z : Fin 3 → Bool => ∀ i ∈ S, z i = b i

private theorem count_cylinders : ∀ (S : Finset (Fin 3)), S.card ≤ 2 → ∀ b : Fin 3 → Bool,
    (solutions ∩ cylinder S b).card * 2 ^ S.card = 4 := by decide

/-- **Pairwise uniform support.** Under the uniform law on even-parity triples, fixing bits on
any coordinate set $S$ of size at most two has probability $2^{-|S|}$. -/
theorem supportsUniform_threeXor : SupportsUniform threeXor 2 := by
  have hne : (solutions : Set (Fin 3 → Bool)).Nonempty := by
    exact Finset.coe_nonempty.mpr (card_pos.mp (by rw [count_solutions]; decide))
  refine ⟨uniformOn (solutions : Set (Fin 3 → Bool)),
    isProbabilityMeasure_uniformOn solutions.finite_toSet hne, ?_, ?_⟩
  · have hset : {z | threeXor z = true} = (solutions : Set (Fin 3 → Bool)) := by
      ext z; simp [solutions]
    rw [hset, uniformOn_self solutions.finite_toSet hne]
  · intro S hS b
    have hset : {z | ∀ i ∈ S, z i = b i} = (cylinder S b : Set (Fin 3 → Bool)) := by
      ext z; simp [cylinder]
    rw [hset, uniformOn_apply_finset, count_solutions]
    have hcount := count_cylinders S hS b
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    field_simp
    exact_mod_cast hcount

/-- **Random three-variable XOR at tolerance one quarter.** For all sufficiently large constant
$\Delta$, with $m=\lceil\Delta n\rceil$ independent constraints, the probability that at most
three quarters can be satisfied tends to one. -/
theorem tendsto_threeXor : ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ Δ ≥ Δ₀,
    Tendsto (fun n : ℕ => (instanceLaw 3 n ⌈Δ * n⌉₊).real {I | optimum threeXor I ≤ 3 / 4})
      atTop (𝓝 1) := by
  simpa only [density_threeXor, show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num] using
    tendsto_optimum_le threeXor (by norm_num : (0 : ℝ) < 1 / 4)

/-- **Nullary rejecting predicate.** For $P()=0$ and tolerance $1/4$, the limiting bound
specializes to $\Pr[\operatorname{opt}(I)\le1/4]\to1$ at sufficiently large constant density. -/
theorem tendsto_nullary_false : ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ Δ ≥ Δ₀,
    Tendsto (fun n : ℕ => (instanceLaw 0 n ⌈Δ * n⌉₊).real
      {I | optimum (fun _ => false) I ≤ 1 / 4}) atTop (𝓝 1) := by
  simpa [density] using
    tendsto_optimum_le (k := 0) (fun _ => false) (by norm_num : (0 : ℝ) < 1 / 4)

/-- **Always certifying is unsound.** At density one and tolerance one quarter, a procedure
which always reports a certificate fails on three identical, jointly satisfiable constraints. -/
theorem not_stronglyRefutes_always :
    ¬ StronglyRefutes threeXor 1 (1 / 4) (C := Unit) (fun _ _ => some ()) := by
  intro h
  let c : Constraint 3 3 := (⟨id, Function.injective_id⟩, fun _ => false)
  let I : Fin ⌈(1 : ℝ) * (3 : ℕ)⌉₊ → Constraint 3 3 := fun _ => c
  have hupper := h.1 3 I rfl
  have hle := (sup'_le_iff univ_nonempty _).mp hupper (fun _ => false) (mem_univ _)
  norm_num [I, c, score, threeXor, density_threeXor] at hle

attribute [inherit_doc threeXor] threeXor.eq_1

end RandomCSPTest
