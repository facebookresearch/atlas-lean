/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.QuantumInformation.QuditPauli
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Abel
import CSLibExt.Coding.LinearCode


/-!
# Commutation in the qudit error group

For a prime `p` and a finite field `F` algebra over `ZMod p`, phased qudit Pauli operators
commute exactly when their trace-symplectic form vanishes.

The private helpers `MathlibExt.QuantumInformation.QuditPauliWanted.phase_add` and
`MathlibExt.QuantumInformation.QuditPauliWanted.phase_injective` give phase arithmetic and
injectivity. `MathlibExt.QuantumInformation.QuditPauliWanted.pauli_apply` computes matrix entries,
and `MathlibExt.QuantumInformation.QuditPauliWanted.pauli_mul` computes products. The proof
cancels the nonzero global phases, then the common shifted matrix, which has the entry `1` in the
column of the zero input.

## Main results

* `MathlibExt.QuantumInformation.QuditPauliWanted.qudit_pauli_commute_iff` characterizes
  commutation by the vanishing trace-symplectic form, independently of the scalar phases.

## References

* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
  finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
  Section II, Lemma 5.
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.QuantumInformation.QuditPauliWanted

open Cslib.CodingTheory MathlibExt.QuantumInformation.QuditPauli

private theorem phase_add (p : ℕ) [Fact p.Prime] (s t : ZMod p) :
    omega p ^ (s + t).val = omega p ^ s.val * omega p ^ t.val :=
  (AddChar.zmodChar p
    (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).pow_eq_one).map_add_eq_mul s t

private theorem phase_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun s : ZMod p => omega p ^ s.val) := by
  intro s t h
  apply ZMod.val_injective
  exact (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero).pow_inj
    (ZMod.val_lt s) (ZMod.val_lt t) h

private theorem pauli_apply (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (n : ℕ) (a b y x : Fin n → F) :
    quditPauli p a b y x =
      if y = x + a then omega p ^ (Algebra.trace (ZMod p) F (b ⬝ᵥ x)).val else 0 := by
  simp only [quditPauli, Matrix.of_apply, quditZ, Matrix.mul_diagonal, quditX, ite_mul, one_mul,
    zero_mul, Fintype.prod_ite_zero, funext_iff, Pi.add_apply]
  congr 1
  exact (map_sum ((AddChar.zmodChar p
    (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).pow_eq_one).toAddMonoidHom.comp
      (Algebra.trace (ZMod p) F).toAddMonoidHom) (fun i => b i * x i) Finset.univ).symm

private theorem pauli_mul (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (n : ℕ) (a b a' b' : Fin n → F) :
    quditPauli p a b * quditPauli p a' b' =
      omega p ^ (Algebra.trace (ZMod p) F (b ⬝ᵥ a')).val •
        quditPauli p (a + a') (b + b') := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauli_apply p F n, mul_ite,
    mul_zero, Fintype.sum_ite_eq', add_assoc, add_comm a']
  split_ifs
  · rw [← phase_add, ← phase_add, ← map_add, ← map_add, dotProduct_add, add_dotProduct]
    abel_nf
  · rw [zero_mul]

/-- **Commutation in the qudit error group.**
Let `p` be a prime, `F` a finite field with `q = p ^ m` elements (an algebra over `ZMod p`),
`tr : F → ZMod p` its trace, `ω = e ^ (2 π i / p)`, and for `a, b ∈ F ^ n` let
`X(a) Z(b) = X(a₁) Z(b₁) ⊗ ⋯ ⊗ X(aₙ) Z(bₙ)` on `(ℂ ^ q) ^ ⊗ n` (`quditPauli`), where
`X(a) |x⟩ = |x + a⟩` and `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`. Two elements `ω ^ c X(a) Z(b)` and
`ω ^ c' X(a') Z(b')` of the error group `G_n` commute exactly when the trace-symplectic form
`tr (b · a' - b' · a)` vanishes.

Source: A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
Section II, Lemma 5. -/
public theorem qudit_pauli_commute_iff (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (n : ℕ)
    (c c' : ZMod p) (a b a' b' : Fin n → F) :
    Commute (omega p ^ c.val • quditPauli p a b) (omega p ^ c'.val • quditPauli p a' b') ↔
      Algebra.trace (ZMod p) F (b ⬝ᵥ a' - b' ⬝ᵥ a) = 0 := by
  have hω (s : ZMod p) : omega p ^ s.val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hM : quditPauli p (a + a') (b + b') ≠ 0 := fun h => by
    simpa [pauli_apply p F n] using congrFun₂ h (a + a') 0
  rw [commute_iff_eq, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (omega p ^ c'.val),
    smul_right_inj (mul_ne_zero (hω c) (hω c')), pauli_mul, pauli_mul, add_comm a', add_comm b',
    smul_left_inj hM, (phase_injective p).eq_iff, map_sub, sub_eq_zero]

end MathlibExt.QuantumInformation.QuditPauliWanted
