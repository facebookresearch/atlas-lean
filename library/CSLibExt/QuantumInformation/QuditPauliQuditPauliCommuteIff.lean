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
cancels nonzero global phases by evaluating the common shifted matrix at the zero input.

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
    omega p ^ (s + t).val = omega p ^ s.val * omega p ^ t.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _
    (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero).pow_eq_one).symm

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
  classical
  simp only [quditPauli, Matrix.of_apply, quditZ, Matrix.mul_diagonal, quditX]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Fintype.prod_ite_zero]
  have hshift : (∀ i, y i = x i + a i) ↔ y = x + a := by
    simp only [funext_iff, Pi.add_apply]
  let χ : F →+ Additive ℂ :=
    { toFun := fun z => Additive.ofMul (omega p ^ (Algebra.trace (ZMod p) F z).val)
      map_zero' := by simp
      map_add' := by
        intro u v
        change omega p ^ (Algebra.trace (ZMod p) F (u + v)).val =
          omega p ^ (Algebra.trace (ZMod p) F u).val *
            omega p ^ (Algebra.trace (ZMod p) F v).val
        rw [map_add, phase_add] }
  have hprod : omega p ^ (Algebra.trace (ZMod p) F (b ⬝ᵥ x)).val =
      ∏ i, omega p ^ (Algebra.trace (ZMod p) F (b i * x i)).val :=
    map_sum χ (fun i => b i * x i) Finset.univ
  simp only [hshift, ← hprod]

private theorem pauli_mul (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (n : ℕ) (a b a' b' : Fin n → F) :
    quditPauli p a b * quditPauli p a' b' =
      omega p ^ (Algebra.trace (ZMod p) F (b ⬝ᵥ a')).val •
        quditPauli p (a + a') (b + b') := by
  classical
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauli_apply p F n]
  by_cases h : y = x + (a + a')
  · rw [ite_eq_left h, Finset.sum_eq_single (x + a')]
    · have hy : y = (x + a') + a := by rw [h, add_comm a a', ← add_assoc]
      rw [ite_eq_left hy, ite_eq_left rfl]
      have hsum : b ⬝ᵥ (x + a') + b' ⬝ᵥ x = b ⬝ᵥ a' + (b + b') ⬝ᵥ x := by
        rw [dotProduct_add, add_dotProduct]
        abel
      rw [← phase_add, ← phase_add, ← map_add, ← map_add, hsum]
    · intro z _ hz
      rw [ite_eq_right hz, mul_zero]
    · exact fun hmem => absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right h, mul_zero]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z = x + a'
    · by_cases hy : y = z + a
      · exfalso
        apply h
        rw [hy, hz, add_assoc, add_comm a' a]
      · rw [ite_eq_right hy, zero_mul]
    · rw [ite_eq_right hz, mul_zero]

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
  classical
  have hphase : omega p ^ c.val * omega p ^ c'.val ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
      (pow_ne_zero _ (Complex.exp_ne_zero _))
  change (omega p ^ c.val • quditPauli p a b) *
      (omega p ^ c'.val • quditPauli p a' b') =
    (omega p ^ c'.val • quditPauli p a' b') *
      (omega p ^ c.val • quditPauli p a b) ↔ _
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    pauli_mul p F n, pauli_mul p F n]
  simp only [smul_smul]
  rw [add_comm a' a, add_comm b' b]
  constructor
  · intro h
    have he := congrArg (fun M : Matrix (Fin n → F) (Fin n → F) ℂ => M (a + a') 0) h
    simp only [Matrix.smul_apply, smul_eq_mul, pauli_apply p F n, zero_add,
      ite_true, dotProduct_zero, map_zero, ZMod.val_zero, pow_zero, mul_one] at he
    have hp : omega p ^ (Algebra.trace (ZMod p) F (b ⬝ᵥ a')).val =
        omega p ^ (Algebra.trace (ZMod p) F (b' ⬝ᵥ a)).val := by
      apply mul_left_cancel₀ hphase
      simpa only [mul_assoc, mul_comm, mul_left_comm] using he
    rw [map_sub, sub_eq_zero]
    exact phase_injective p hp
  · intro h
    have ht : Algebra.trace (ZMod p) F (b ⬝ᵥ a') =
        Algebra.trace (ZMod p) F (b' ⬝ᵥ a) := sub_eq_zero.mp (by simpa only [map_sub] using h)
    rw [ht]
    congr 1
    simp only [mul_left_comm]

end MathlibExt.QuantumInformation.QuditPauliWanted
