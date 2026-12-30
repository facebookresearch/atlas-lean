/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.QuantumInformation.ErrorSyndrome
public import CSLibExt.QuantumInformation.StabilizerNormalizer
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The syndrome map is a homomorphism with kernel the normalizer

For a stabilizer group with independent generators, the error syndrome turns products of Pauli
operators into sums, vanishes exactly on the normalizer of the group, and takes the same value
on two operators exactly when they lie in the same coset of the normalizer.

## Main results

* `errorSyndrome_homomorphism_ker_normalizer`: the three properties, and the resulting
  distinction of two errors whose quotient lies outside the normalizer.

## Implementation notes

The page's prerequisite `stabilizer_normalizer_eq_centralizer` is a theorem, so it enters the
proof rather than the statement; the page's proof prerequisite, the commutation rule
`PauliGroup.toMatrix_mul_toMatrix`, enters only through its form for group elements,
`PauliGroup.commute_iff`, which has its own page.

## References

* [D. Gottesman, *Stabilizer codes and quantum error correction*
  (§3.2, the paragraph after (3.9)) (not read; unverified)][gottesman1997stabilizer]
* [D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation* (§3.4) (not read; unverified)][gottesman2010introduction]
-/

public section

namespace Cslib.CodingTheory

open WantedExt.QuantumInformation.ErrorSyndromeWanted
open Cslib.StabilizerGroupWanted Cslib.StabilizerNormalizerWanted

/-- **The syndrome map is a homomorphism with kernel the normalizer.** Let `S` be a stabilizer
group on `n` qubits (`IsStabilizerGroup`) with `k ≤ n` and generators $M_1, \dots, M_{n-k}$ in
`S` whose binary vectors are linearly independent over `ZMod 2` and which generate `S`, and let
$f(E)$ be the error syndrome of a Pauli operator `E` (`errorSyndrome`). Write $N(S)$ for the
normalizer of `S` in the Pauli group (`Subgroup.normalizer`). For all Pauli operators `E` and
`F`:

1. $f(EF) = f(E) + f(F)$;
2. $f(E) = 0$ if and only if $E \in N(S)$;
3. $f(E) = f(F)$ if and only if `E` and `F` lie in the same coset of $N(S)$, that is, they have
   the same image in the quotient of the Pauli group by $N(S)$.

In particular, if $E_a^{-1} E_b \notin N(S)$ then $f(E_a) \ne f(E_b)$, so measuring the
generators distinguishes the two errors; the inverse of a Pauli operator is its adjoint
(`PauliGroup.conjTranspose_toMatrix`). Part 1 is the additivity of the symplectic form in its
first argument together with `PauliGroup.vec_mul`; part 2 combines `PauliGroup.commute_iff`
with `stabilizer_normalizer_eq_centralizer`, an operator commuting with every generator
commuting with all of `S`.

Source: [D. Gottesman, *Stabilizer codes and quantum error correction*
(§3.2, the paragraph after (3.9)) (not read; unverified)][gottesman1997stabilizer].

Source: [D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
computation* (§3.4) (not read; unverified)][gottesman2010introduction]. -/
theorem errorSyndrome_homomorphism_ker_normalizer {n k : ℕ} (hk : k ≤ n)
    (S : Subgroup (PauliGroup n)) (hS : IsStabilizerGroup S)
    (M : Fin (n - k) → PauliGroup n) (hmem : ∀ j, M j ∈ S)
    (hind : LinearIndependent (ZMod 2) fun j => (M j).vec)
    (hgen : S = Subgroup.closure (Set.range M)) :
    let f := fun E : PauliGroup n => (errorSyndrome hk S hS M hmem hind hgen E).1
    (∀ E F : PauliGroup n, f (E * F) = f E + f F) ∧
    (∀ E : PauliGroup n, f E = 0 ↔ E ∈ Subgroup.normalizer (S : Set (PauliGroup n))) ∧
    (∀ E F : PauliGroup n, f E = f F ↔
      (E : PauliGroup n ⧸ Subgroup.normalizer (S : Set (PauliGroup n))) = F) ∧
    (∀ Ea Eb : PauliGroup n, Ea⁻¹ * Eb ∉ Subgroup.normalizer (S : Set (PauliGroup n)) →
      f Ea ≠ f Eb) := by
  intro f
  -- Each coordinate of the syndrome is a symplectic product.
  have hf : ∀ E j, f E j = PauliGroup.symplecticForm n E.vec (M j).vec := fun E j =>
    ((errorSyndrome hk S hS M hmem hind hgen E).2 j).2.2.1
  have hmul : ∀ E F : PauliGroup n, f (E * F) = f E + f F := by
    intro E F
    funext j
    rw [Pi.add_apply, hf, hf, hf, PauliGroup.vec_mul, map_add, LinearMap.add_apply]
  -- An operator commuting with every generator commutes with all of `S`.
  have hker : ∀ E : PauliGroup n,
      f E = 0 ↔ E ∈ Subgroup.normalizer (S : Set (PauliGroup n)) := by
    intro E
    rw [(stabilizer_normalizer_eq_centralizer S hS).2.1, hgen, Subgroup.centralizer_closure,
      Subgroup.mem_centralizer_iff, Set.forall_mem_range, funext_iff]
    refine forall_congr' fun j => ?_
    rw [hf, Pi.zero_apply, ← PauliGroup.commute_iff]
    exact eq_comm
  have hcoset : ∀ E F : PauliGroup n, f E = f F ↔
      (E : PauliGroup n ⧸ Subgroup.normalizer (S : Set (PauliGroup n))) = F := by
    intro E F
    rw [QuotientGroup.eq, ← hker, ← left_eq_add (a := f E), ← hmul, mul_inv_cancel_left]
  refine ⟨hmul, hker, hcoset, fun Ea Eb h hab => h ?_⟩
  exact QuotientGroup.eq.1 ((hcoset Ea Eb).1 hab)

end Cslib.CodingTheory
