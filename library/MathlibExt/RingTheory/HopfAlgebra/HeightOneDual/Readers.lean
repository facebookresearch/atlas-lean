/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.HeightOneDual.Algebra
import Mathlib.Tactic

/-!
# Coefficient readers in the full finite dual
-/

@[expose] public noncomputable section
open Polynomial Coalgebra
open scoped TensorProduct
namespace AdjoinRoot.HeightOne
variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
attribute [local instance] hopf cocomm
local notation "A" => AdjoinRoot ((X : K[X]) ^ p)
local notation "D" => CartierDual K A
local notation "z" => AdjoinRoot.root ((X : K[X]) ^ p)

-- A reader outside the power basis is zero, including the first omitted exponent p.
def reader (n : ℕ) : D :=
  if h : n < p then CartierDual.ofDual K A ((basis K p).coord ⟨n, h⟩) else 0

lemma reader_power (n k : ℕ) : reader K p n (z ^ k) =
    if n = k ∧ k < p then 1 else 0 := by
  unfold reader; split_ifs with hn hk
  · simp [Module.Basis.coord_apply, coeff_pow, hk.1]
  · have h : k ≠ (⟨n, hn⟩ : Fin p).val := by change k ≠ n; omega
    rw [CartierDual.ofDual_apply, Module.Basis.coord_apply, coeff_pow, ite_eq_right h]
  · omega
  · rfl

lemma reader_ext {a b : D} (h : ∀ i : Fin p, a (z ^ i.val) = b (z ^ i.val)) : a = b :=
  (CartierDual.toDual K A).injective <| (basis K p).ext fun i => by rw [basis_at]; exact h i

private lemma delta_expansion (k : ℕ) : Coalgebra.comul (R := K) (z ^ k) =
    ∑ a ∈ Finset.range (k + 1), k.choose a • ((z ^ a) ⊗ₜ[K] (z ^ (k - a))) := by
  change Bialgebra.comulAlgHom K A (z ^ k) = _
  rw [map_pow, comul_t, add_pow]; apply Finset.sum_congr rfl; intro i _
  simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_comm]

private lemma product_power (f g : D) (k : ℕ) : (f * g) (z ^ k) =
    ∑ a ∈ Finset.range (k + 1), k.choose a • (f (z ^ a) * g (z ^ (k - a))) := by
  rw [CartierDual.mul_apply, delta_expansion, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_nsmul]; rfl

/-- **Multiplication of truncated coefficient readers counts binomial choices.**
On the full finite dual of $K[t]/(t^p)$ with primitive even generator in characteristic $p$
(or in characteristic two), let $d_n$ read the coefficient of $t^n$ and set $d_n=0$ for
$n\ge p$. Then $d_i d_j=\binom{i+j}{i}d_{i+j}$, including products past the top basis vector.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the truncated-polynomial self-duality over the prime
field. This multiplication formula is derived here with the ordinary tensor product. -/
lemma reader_mul (i j : ℕ) : reader K p i * reader K p j =
    ((i + j).choose i : K) • reader K p (i + j) := by
  apply reader_ext; intro k
  change _ = ((i + j).choose i : K) * reader K p (i + j) (z ^ k.val)
  rw [product_power, reader_power]; simp_rw [reader_power]
  by_cases he : i + j = k.val
  · rw [ite_eq_left ⟨he, k.isLt⟩, Finset.sum_eq_single i]
    · simp [show i < p by omega, show j < p by omega, ← he]
    · intro a _ ha; simp [Ne.symm ha]
    · simp [show i ≤ k.val by omega]
  · rw [ite_eq_right (by tauto), mul_zero]; apply Finset.sum_eq_zero
    intro a ha; have h := Finset.mem_range.mp ha
    by_cases e : i = a
    · subst a; simp [show j ≠ k.val - i by omega]
    · simp [e]

lemma reader_zero : reader K p 0 = 1 := by
  apply reader_ext; intro k
  rw [reader_power, CartierDual.one_apply]
  change _ = Bialgebra.counitAlgHom K A (z ^ k.val)
  rw [map_pow, counit_t]; by_cases h : k.val = 0 <;>
    simp [h, eq_comm, k.isLt, (Fact.out : p.Prime).ne_zero]

/-- **Powers of the degree-one functional are factorial multiples of the readers.**
In the ordinary finite dual of the primitive truncation $K[t]/(t^p)$ in prime characteristic
$p$, the $n$th convolution power of $d_1$ is $n!d_n$. In particular its $p$th power is zero.
The coproduct here is the one for an even generator or for characteristic two.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the truncated-polynomial half over the prime field.
The factorial normalization is derived here. -/
lemma reader_one_pow (n : ℕ) : reader K p 1 ^ n = (n.factorial : K) • reader K p n := by
  induction n with
  | zero => simp [reader_zero]
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, reader_mul, smul_smul, Nat.choose_succ_self_right,
      Nat.factorial_succ, Nat.cast_mul, mul_comm]

end AdjoinRoot.HeightOne
