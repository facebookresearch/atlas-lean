/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ReedMullerMajorityLogic
public import CSLibExt.Coding.ReedMuller
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Algebra.Field.ZMod
import Batteries.Util.ProofWanted

/-! # Radius and running time of binary majority-logic decoding -/

public section

namespace Cslib.CodingTheory.ReedMuller

open Cslib.Decidability

/-- **Majority-logic decoding up to half the binary Reed–Muller distance.** Let $0\le r<m$,
$n=2^m$ and $d=2^{m-r}$. The binary Reed–Muller code of order $r$ has minimum distance $d$.
From a received evaluation table with fewer than $d/2$ erroneous entries, the decoder recovers
all coefficients of the transmitted squarefree polynomial. It has a uniform $O(n^2)$-time
implementation: one unit-cost random-access program, with a constant independent of $m,r$ and
the received table, halts within this bound and returns the majority-logic coefficients.
Input consists of $m,r$ and the received bits; input points and output monomials are ordered by
binary mask, with coordinate zero the least significant bit. Ties in the majority vote are set
to zero; correctness inside the stated radius does not require a tie rule.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §13.2.2, Theorem 13.2.6, p. 280, and Algorithm 13.2.1 with Lemma 13.2.5, pp. 279–280; the uniform random-access-machine formulation of the time bound is this statement's. -/
theorem_wanted majorityLogicDecoding :
    ∃ (program : List RAMInstr) (C : ℕ), ∀ (m r : ℕ), r < m →
      let n := 2 ^ m
      let d := 2 ^ (m - r)
      let mask := fun j : Fin n ↦ Finset.univ.filter fun i : Fin m ↦ j.val.testBit i.val
      (code (ZMod 2) (Fin m) r).minDist = (d : ℕ∞) ∧
      ∀ w : Finset (Fin m) → ZMod 2,
        let a := majorityLogicDecode r w
        let input := m :: r :: List.ofFn (fun j : Fin n ↦ (w (mask j)).val)
        let out := ramExecN program (C * n ^ 2) (ramInit input)
        (program.length ≤ out.pc ∧ ∀ j : Fin n, out.regs j = (a (mask j)).val) ∧
          ∀ b : Finset (Fin m) → ZMod 2, (∀ S, r < S.card → b S = 0) →
            2 * hammingDist w (fun X ↦ ∑ S ∈ X.powerset, b S) < d → a = b

end Cslib.CodingTheory.ReedMuller
