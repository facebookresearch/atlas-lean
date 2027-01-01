/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CSLibExt.Coding.ReedSolomon
public import CSLibExt.Computability.Decidability.RAMMachines

/-!
# Robust Shamir reconstruction in BGW

Over a finite field with decidable equality and a bijective labelling, take `n` distinct
nonzero Shamir points, a natural threshold `t` with `3 * t < n` and a polynomial of degree
at most `t`. At most `t` parties may broadcast arbitrary symbols; all others broadcast their
evaluations. The target covers every decoder returning a candidate whenever one lies within
the unique-decoding radius, including Berlekamp–Welch with any sound and complete key solver.
It also asks for polynomial-time reconstruction with unit-cost field operations.
-/

namespace CSLibExt.Crypto.Protocols.BGW

open Cslib.Crypto.Protocols.SecretSharing Cslib.CodingTheory.ReedSolomon Cslib.Decidability
open Polynomial

/-- **Robust Shamir reconstruction by Reed–Solomon decoding.** Let `F` be a finite field with
field elements bijectively labelled by `0, …, q - 1` and with decidable equality. The Shamir
parameters give `n` distinct nonzero points `α` (so `n < q`) and a natural threshold `t < n`.
Suppose `3 * t < n`, allowing `n = 1, t = 0`. For every polynomial `f` of degree at most `t`,
the honest evaluations belong to the length-`n`, dimension-`t + 1` Reed–Solomon code of
minimum distance `n - t > 2 * t`. Let `y` agree with those evaluations outside a set of at
most `t` parties, with no condition on the reports inside the set.

The Hamming distance from `y` to the honest word is at most `t`, which is at most the
unique-decoding radius `r = ⌊(n - (t + 1)) / 2⌋`. A candidate for a word is a polynomial of
degree at most `t` whose evaluations are within distance `r` of that word. The only candidate
for `y` is `f`. Berlekamp–Welch with any sound and complete key-equation solver for radius `r`
returns `f`. For any decoder, possibly randomized, that returns only candidates and never
fails whenever a candidate exists, the decoded polynomial and its value at zero on input `y`
are jointly `(f, f(0))` with probability one.

One deterministic RAM program suffices for all these fields, labellings and parameters. It
halts on every broadcast vector in polynomially many steps in `n` and, under the stated
corruption bound, writes the labels of the `t + 1` coefficients in increasing order, with
the secret in register zero. The input gives the public parameters and broadcasts, not the
corrupt set. It uses the no-erasure layout of `Cslib.CodingTheory.ReedSolomon.decoderInput`:
indexed field-operation tables supply unit-cost arithmetic.

Source: ATLAS, *Robust Shamir reconstruction against malicious parties via Reed–Solomon
decoding* (af_2ac58fe3fedad24c90171dd0, theorem and proof sketch). The time model follows
`Cslib.CodingTheory.ReedSolomon.cubicTimeErrorsErasures` (errors only). -/
public theorem_wanted robustShamirReconstruction :
    ∃ (program : List RAMInstr) (c d : ℕ),
      ∀ {F : Type} [field : Field F] [decEq : DecidableEq F] {q n : ℕ} (label : F ≃ Fin q)
        (params : Shamir.Params F (Fin n)) (y : Fin n → F),
        let t := params.threshold
        let α := params.point
        let k := t + 1
        let r := (n - k) / 2
        let fits := fun (z : Fin n → F) (p : F[X]) =>
          p.degree < (k : WithBot ℕ) ∧ hammingDist z (encode α p) ≤ r
        let num := fun x : F => (label x).val
        let header := [n, k, q, num 0, num 1] ++ List.ofFn (num ∘ α) ++ List.ofFn (num ∘ y)
        let offsets := List.ofFn fun i : Fin q => header.length + q + i.val * (2 + 2 * q)
        let tables := (List.finRange q).flatMap fun i =>
          let x := label.symm i
          [num (-x), num x⁻¹] ++ List.ofFn (fun j => num (x + label.symm j)) ++
            List.ofFn (fun j => num (x * label.symm j))
        let out := ramExecN program (c * (n + 1) ^ d) (ramInit (header ++ offsets ++ tables))
        3 * t < n →
          program.length ≤ out.pc ∧
          Module.finrank F (code α k) = k ∧ (code α k).minDist = (n - t : ℕ) ∧
          2 * t < n - t ∧ t ≤ r ∧
          ∀ (f : F[X]) (bad : Finset (Fin n)), f.natDegree ≤ t → bad.card ≤ t →
            (∀ i, i ∉ bad → y i = f.eval (α i)) →
            encode α f ∈ code α k ∧ hammingDist y (encode α f) ≤ t ∧
            (∀ p, fits y p ↔ p = f) ∧
            (∀ S : KeySolver α k r, decode S y = some f) ∧
            (∀ D : (Fin n → F) → PMF (Option F[X]),
              (∀ z, (∃ p, fits z p) → ∀ o ∈ (D z).support, ∃ p, fits z p ∧ o = some p) →
              (D y).map (Option.map fun p => (p, p.eval 0)) (some (f, f.eval 0)) = 1) ∧
            (∀ j : Fin k, out.regs j = num (f.coeff j)) ∧ out.regs 0 = num (f.eval 0)

end CSLibExt.Crypto.Protocols.BGW
