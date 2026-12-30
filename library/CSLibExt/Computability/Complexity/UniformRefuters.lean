/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.UniformRefutersDefs
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
import CSLibExt.Computability.Complexity.UniformRefuters.Internal.BruteForce
import CSLibExt.Computability.Complexity.UniformRefuters.Internal.Circuit
import CSLibExt.Computability.Complexity.UniformRefuters.Internal.Compile
import CSLibExt.Computability.Complexity.UniformRefuters.Internal.Growth
import CSLibExt.Computability.Complexity.UniformRefuters.Internal.Pipe
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Nat.Size

/-!
# Uniform refuters imply subexponential algorithms for NP

This module proves `Cslib.UniformRefutersWanted.uniform_refuters_imply_np_subexponential_time`.

## Map of the proof

- `Internal/Compile.lean` turns every polynomial-time map of bit strings into a finite-state binary
  multi-tape machine (`Internal.exists_machine_of_isPolyTime`). The circuit encodings below are
  written by such a machine.
- `Internal/Pipe.lean` runs one finite-state binary multi-tape machine on the output of another
  (`Internal.exists_pipe`). The final machine is a chain of three machines joined this way.
- `Internal/BruteForce.lean` decides every NP problem by exhaustive search of its witnesses on the
  multi-tape model, in time exponential in a polynomial of the input length
  (`Internal.exists_exp_machine`). It decides the language `L` of the refuter on the refuter's
  short output.
- `Internal/Circuit.lean` gives, for an NP problem `L'`, co-nondeterministic circuits on any
  positive, polynomially bounded, polynomial-time computable number of ordinary inputs. The
  circuit of an input `x` ignores its ordinary inputs and is true exactly when `L' x` is false.
  These circuits have polynomial-time encodings and size at most the number of ordinary inputs
  plus a polynomial in the length of `x` (`Internal.exists_coCircuits`). They are the circuits
  handed to the refuter.
- `Internal/Growth.lean` gives the estimates for the number of ordinary inputs, which is
  `(J * (ℓ + 1)) ^ K + n₀ + 1` when the input length has `ℓ` binary digits; `n₀` is the refuter's
  length threshold. For positive `δ` and `K * δ ≥ 1`, some `J ≥ 1` makes these circuits meet the
  refuter's size bound (`Internal.exists_size_param`, `Internal.two_pow_le_two_rpow`). For every
  `ε > 0`, a running time of at most `2` to a polynomial in `ℓ` is at most the rounded
  subexponential bound plus an additive constant (`Internal.exists_le_subexponentialTime`).
- This file chains the circuit-writing machine, the refuter and the exhaustive search: on input
  `x`, the refuter outputs a word `w` such that `L w = L' x`.
-/

public section

set_option autoImplicit false

namespace Cslib.UniformRefutersWanted

open Cslib.Circuits
open MetaMathlibExt.BitstringEncoding

/-- **Uniform refuters imply subexponential algorithms for NP.** If an NP language `L`
has one deterministic finite-state multi-tape refuter which, on every encoded `(1ⁿ,D)`
with `n ≥ n₀` and `D` of size at most `2^(n^δ)`, runs in time `2^(c*n+b)` and outputs an
`n`-bit word on which `D` disagrees with `L`, then every NP language belongs to
`DTIME[2^(n^ε)]` for every real `ε > 0`.

Circuits use the standard De Morgan basis with fan-in at most two; size counts all nodes,
including witness inputs, following Arora and Barak, *Computational Complexity: A Modern
Approach*, §6.1 (the background circuit model cited in the source's §2.2). The time bound
in the conclusion is rounded upward. The Boolean-valued NP problem is converted to its
accepted set for the multi-tape `DTIME` API. A fixed input-length threshold makes explicit
the eventual-length convention of the source's lower-bound formulation (§1.2); its proof
uses only sufficiently large lengths. The page's all-length hypothesis is the instance
`n₀ = 0`.

Source: Chen, Li and Oliveira, "On the Unprovability of Circuit Size Bounds in Intuitionistic
S¹₂", *Logical Methods in Computer Science* 21(3), 2025, Lemma 3.1, §3 and footnote 7,
DOI 10.46298/lmcs-21(3:26)2025, arXiv:2404.11841v5.
See also Oliveira, "SIGACT News Complexity Theory Column 124: Meta-Mathematics of
Computational Complexity Theory", *ACM SIGACT News* 56(1), 2025, Lemma 5.7,
DOI 10.1145/3726856.3726862, arXiv:2504.04416v1. -/
theorem uniform_refuters_imply_np_subexponential_time
    (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) (δ : ℝ) (hδ : 0 < δ)
    (h_refuter : ∃ c b k s n₀ : ℕ, ∃ R : Turing.MultiTapeTM k Bool (Fin (s + 1)),
      ∀ (n : ℕ), n₀ ≤ n → ∀ D : CoCircuit n,
        (D.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) →
          R.RunsInTime D.encode (2 ^ (c * n + b)) ∧
          ∃ w : List Bool, R.Computes D.encode w ∧ w.length = n ∧ D.eval w ≠ L w) :
    ∀ (L' : MetaMathlibExt.ComplexityTheory.DecisionProblem),
      L' ∈ MetaMathlibExt.ComplexityTheory.NP →
        ∀ ε : ℝ, 0 < ε →
          {w : List Bool | L' w = true} ∈
            Cslib.Turing.MultiTapeTM.DTIME (subexponentialTime ε) := by
  intro L' hL' ε hε
  obtain ⟨c, b, k, s, n₀, R, hR⟩ := h_refuter
  obtain ⟨kG, SG, hSG, G, qG, hG⟩ := Internal.exists_exp_machine hL
  obtain ⟨P, hP⟩ := Internal.exists_coCircuits hL'
  -- An integer exponent `K` with `1 ≤ K δ`, and the number `m N` of ordinary inputs of the
  -- circuit for an input of length `N`.
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 ≤ (K : ℝ) * δ := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    exact ⟨K, by rw [div_lt_iff₀ hδ] at hK; linarith⟩
  obtain ⟨J, hJ1, hJ⟩ := Internal.exists_size_param K (n₀ + 1) P
  let M : Polynomial ℕ := (Polynomial.C J * (Polynomial.X + 1)) ^ K + Polynomial.C (n₀ + 1)
  let m : ℕ → ℕ := fun N => M.eval N.size
  have hmeval (N : ℕ) : m N = (J * (N.size + 1)) ^ K + (n₀ + 1) := by simp [m, M]
  have hm : Cslib.Complexity.PolynomialEncoding.PolyRaw m :=
    (Cslib.Complexity.PolynomialEncoding.PolyRaw.encLen.comp
      (Cslib.Complexity.PolynomialEncoding.PolyRaw.polyEval M
        Cslib.Complexity.PolynomialEncoding.PolyRaw.id)).congr fun N => by
      simp only [m, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  have hmr (N : ℕ) : m N ≤ M.eval N :=
    MetaMathlibExt.TM2Composition.eval_mono M (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hm1 (N : ℕ) : 1 ≤ m N := by rw [hmeval]; omega
  obtain ⟨D, hDpoly, hD⟩ := hP m M hm hmr hm1
  obtain ⟨kF, NF, F, qF, hF⟩ := Internal.exists_machine_of_isPolyTime hDpoly
  obtain ⟨k₂, S₂, hS₂, RG, hRG⟩ := Internal.exists_pipe R G
  obtain ⟨k₃, S₃, hS₃, T, hT⟩ := Internal.exists_pipe F RG
  -- The composed machine computes `L'` within `U` steps.
  let U : ℕ → ℕ := fun N =>
    3 * qF.eval N + 2 * 2 ^ (c * m N + b) + m N + 2 ^ qG.eval (m N) + 12
  have hrun (x : List Bool) : T.Computes x [L' x] ∧ T.RunsInTime x (U x.length) := by
    have hsize : ((D x).size : ℝ) ≤ (2 : ℝ) ^ ((m x.length : ℝ) ^ δ) := by
      have h₁ := (hD x).1
      have h₂ := hJ x.length.size
      have h₃ : P.eval x.length ≤ P.eval (2 ^ x.length.size) :=
        MetaMathlibExt.TM2Composition.eval_mono P (Nat.lt_size_self _).le
      have h₁' : (D x).size ≤ (J * (x.length.size + 1)) ^ K + (n₀ + 1) + P.eval x.length :=
        h₁.trans_eq (by rw [hmeval])
      have h₄ : (D x).size ≤ 2 ^ (J * (x.length.size + 1)) := by omega
      have h₅ := Internal.two_pow_le_two_rpow hδ hK (y := J * (x.length.size + 1))
        (m := m x.length) (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by rw [hmeval]; omega)
      calc ((D x).size : ℝ) ≤ ((2 ^ (J * (x.length.size + 1)) : ℕ) : ℝ) := by exact_mod_cast h₄
        _ = (2 : ℝ) ^ (J * (x.length.size + 1)) := by push_cast; ring
        _ ≤ _ := h₅
    obtain ⟨hRt, w, hRc, hwlen, hwne⟩ := hR (m x.length) (by rw [hmeval]; omega) (D x) hsize
    have hLw : L w = L' x := by
      rw [(hD x).2 w] at hwne
      cases hw : L w <;> cases hx : L' x <;> simp_all
    have h₁ := hRG (D x).encode w [L w] (2 ^ (c * m x.length + b)) (2 ^ qG.eval w.length)
      hRc hRt (hG w).1 (hG w).2
    have h₂ := hT x (D x).encode [L w] (qF.eval x.length) _ (hF x).1 (hF x).2.1 h₁.1 h₁.2
    refine ⟨hLw ▸ h₂.1, h₂.2.mono ?_⟩
    have h₃ := (hF x).2.2
    rw [hwlen]
    simp only [U]
    omega
  -- `U` is bounded by `2 ^ E (size N)` for a polynomial `E`.
  obtain ⟨cF, eF, -, hqF⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow qF
  let E : Polynomial ℕ := (Polynomial.X + Polynomial.C cF) * Polynomial.C eF + 2 +
    (Polynomial.C c * M + Polynomial.C (b + 1)) + M + qG.comp M + 4
  have hUE (N : ℕ) : U N ≤ 2 ^ (E + 3).eval N.size := by
    set ℓ := N.size with hℓ
    have hS : E.eval ℓ = ((ℓ + cF) * eF + 2) + (c * m N + (b + 1)) + m N + qG.eval (m N) + 4 := by
      simp [E, m, Polynomial.eval_comp, ← hℓ]
    have t₁ : 3 * qF.eval N ≤ 2 ^ E.eval ℓ := by
      have a₁ : qF.eval N ≤ 2 ^ ((ℓ + cF) * eF) :=
        (MetaMathlibExt.TM2Composition.eval_mono qF (Nat.lt_size_self N).le).trans
          ((hqF _).trans ((Nat.pow_le_pow_left (Internal.two_pow_add_le ℓ cF) eF).trans_eq
            (pow_mul ..).symm))
      calc 3 * qF.eval N ≤ 2 ^ 2 * 2 ^ ((ℓ + cF) * eF) := by omega
        _ = 2 ^ ((ℓ + cF) * eF + 2) := by rw [← pow_add, add_comm]
        _ ≤ 2 ^ E.eval ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t₂ : 2 * 2 ^ (c * m N + b) ≤ 2 ^ E.eval ℓ :=
      calc 2 * 2 ^ (c * m N + b) = 2 ^ (c * m N + (b + 1)) := by ring
        _ ≤ 2 ^ E.eval ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t₃ : m N ≤ 2 ^ E.eval ℓ :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have t₄ : 2 ^ qG.eval (m N) ≤ 2 ^ E.eval ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t₅ : 12 ≤ 2 ^ E.eval ℓ :=
      (show 12 ≤ 2 ^ 4 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Polynomial.eval_add, Polynomial.eval_ofNat, pow_add]
    simp only [U]
    omega
  obtain ⟨C, hC⟩ := Internal.exists_le_subexponentialTime hε (E + 3) U hUE
  have htime : Cslib.Turing.MultiTapeTM.TimeBoundedBy T
      (fun n => 1 * subexponentialTime ε n + C) := fun x =>
    (hrun x).2.mono (by
      change _ ≤ 1 * subexponentialTime ε x.length + C
      have := hC x.length
      omega)
  refine Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mpr
    ⟨1, C, k₃, S₃, hS₃, T, fun x => ?_, htime, _, htime.spaceBoundedBy⟩
  have hind : Turing.MultiTapeTM.indicator {w : List Bool | L' w = true} x = L' x := by
    by_cases hx : L' x = true <;> simp [Turing.MultiTapeTM.indicator, hx]
  rw [hind]
  exact (hrun x).1

end Cslib.UniformRefutersWanted
