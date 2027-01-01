/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.Costs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The low-degree extension of a Boolean function

A Boolean function $f$ on $\ell$ bits is split into $m$ blocks of $h$ bits, each block read as a
number below $2^h$, and extended to the polynomial $\hat f$ on $\mathbb{Z}_p^m$ of degree below
$2^h$ in each variable that agrees with $f$ on the embedded cube. Restricted to a line,
$\hat f$ is a univariate polynomial of degree at most $m(2^h - 1)$, so its value at a point is a
fixed linear combination of its values at $d + 1$ other points of the line (Lagrange
interpolation). The mild-hardness function reads one bit of $\hat f$ at a point given in
binary.

## References

* [S. Vadhan, *Pseudorandomness* (§7.5.1, Theorem 7.42; §7.5.2, Lemmas 7.47 and 7.48; §7.9,
  p. 281)][vadhan2012pseudorandomness]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§17.5.4,
  Definition 17.22; §17.6, Theorem 17.24)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

set_option autoImplicit false

open Polynomial

/-- **Bit at a position.** Bit $i$ of an assignment $x$ of $\ell$ inputs, false when
$i \ge \ell$. -/
def bitAt {ℓ : ℕ} (x : Bits ℓ) (i : ℕ) : Bool :=
  if h : i < ℓ then x ⟨i, h⟩ else false

/-- **Value of a block of bits.** The number $\sum_{b < \mathrm{len}} 2^b x_{\mathrm{start}+b}$
read from the bits of $x$ at positions $\mathrm{start}, \dots, \mathrm{start} + \mathrm{len} - 1$,
least significant first, bits beyond the length reading as false. -/
def blockVal {N : ℕ} (x : Bits N) (start len : ℕ) : ℕ :=
  ∑ b : Fin len, if bitAt x (start + b.val) then 2 ^ b.val else 0

/-- **Embedding of the cube.** Coordinate $c < m$ of the embedding of an assignment $x$ of $\ell$
inputs is the number read from bits $ch, \dots, ch + h - 1$ of $x$. -/
def blockEmb (ℓ m h : ℕ) (x : Bits ℓ) (c : Fin m) : ℕ :=
  blockVal x (c.val * h) h

/-- **Lagrange basis on $\{0, \dots, 2^h - 1\}$.** The polynomial function
$L_a(t) = \prod_{b < 2^h, b \ne a} (t - b)/(a - b)$ on $\mathbb{Z}_p$; it is $1$ at $a$ and $0$ at
the other points below $2^h$ when $a < 2^h \le p$ and $p$ is prime. -/
def lagBasis (p h a : ℕ) (t : ZMod p) : ZMod p :=
  ∏ b ∈ (Finset.range (2 ^ h)).erase a, (t - b) * ((a : ZMod p) - b)⁻¹

/-- **Low-degree extension.** For a Boolean function $f$ on $\ell$ bits, the function
$\hat f(z) = \sum_{x : f(x)} \prod_{c < m} L_{e(x)_c}(z_c)$ on $\mathbb{Z}_p^m$, where $e$ is the
block embedding with blocks of $h$ bits. -/
def lde (p ℓ m h : ℕ) (f : Bits ℓ → Bool) (z : Fin m → ZMod p) : ZMod p :=
  ∑ x : Bits ℓ, if f x then ∏ c, lagBasis p h (blockEmb ℓ m h x c) (z c) else 0

/-- **Lagrange coefficients at $0$.** The coefficient
$\lambda_i = \prod_{j \ne i} (j+1)/((j+1) - (i+1))$ of the value at $i + 1$ in the interpolation
of a polynomial of degree at most $d$ at $0$ from its values at $1, \dots, d + 1$. -/
def lagCoeff (p d : ℕ) (i : Fin (d + 1)) : ZMod p :=
  ∏ j ∈ Finset.univ.erase i, (((j : ℕ) + 1 : ℕ) : ZMod p) *
    ((((j : ℕ) + 1 : ℕ) : ZMod p) - (((i : ℕ) + 1 : ℕ) : ZMod p))⁻¹

/-- **The mild-hardness function.** Read an input $y$ of $mK + \kappa$ bits as $m$ numbers $z_c$
of $K$ bits followed by a number $j$ of $\kappa$ bits; the value is bit $j$ of the residue
$\hat f(z) \in \{0, \dots, p-1\}$ when every $z_c < p$ and $j < K$, and false otherwise. -/
def mildFun (p ℓ m h K κ : ℕ) (f : Bits ℓ → Bool) (y : Bits (m * K + κ)) : Bool :=
  if (∀ c : Fin m, blockVal y (c.val * K) K < p) ∧ blockVal y (m * K) κ < K then
    (lde p ℓ m h f (fun c => (blockVal y (c.val * K) K : ZMod p))).val.testBit
      (blockVal y (m * K) κ)
  else false

/-! ### Block values -/

private lemma blockVal_succ {N : ℕ} (x : Bits N) (s n : ℕ) :
    blockVal x s (n + 1) = blockVal x s n + if bitAt x (s + n) then 2 ^ n else 0 := by
  simp only [blockVal, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- **A block value is below $2^{\mathrm{len}}$.** The number read from $\mathrm{len}$ bits is
less than $2^{\mathrm{len}}$. -/
theorem blockVal_lt {N : ℕ} (x : Bits N) (s n : ℕ) : blockVal x s n < 2 ^ n := by
  induction n with
  | zero => simp [blockVal]
  | succ n ih =>
    rw [blockVal_succ, pow_succ, mul_two]
    split <;> omega

-- Equal block values have equal bits.
private lemma bitAt_eq_of_blockVal_eq {N : ℕ} {x y : Bits N} {s n b : ℕ}
    (hxy : blockVal x s n = blockVal y s n) (hb : b < n) :
    bitAt x (s + b) = bitAt y (s + b) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blockVal_succ, blockVal_succ] at hxy
    have hx := blockVal_lt x s n
    have hy := blockVal_lt y s n
    have htop : bitAt x (s + n) = bitAt y (s + n) := by
      cases h1 : bitAt x (s + n) <;> cases h2 : bitAt y (s + n) <;>
        simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, add_zero] at hxy <;>
        first | rfl | omega
    rw [htop] at hxy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · exact ih (Nat.add_right_cancel hxy) hb
    · exact htop

-- The block embedding is injective when the blocks cover all inputs.
private lemma eq_of_blockEmb_eq {ℓ m h : ℕ} (hℓ : ℓ ≤ m * h) {x y : Bits ℓ}
    (hxy : ∀ c, blockEmb ℓ m h x c = blockEmb ℓ m h y c) : x = y := by
  funext i
  have hi : (i : ℕ) < m * h := lt_of_lt_of_le i.isLt hℓ
  have hh : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have hc : (i : ℕ) / h < m := (Nat.div_lt_iff_lt_mul hh).2 hi
  have key := bitAt_eq_of_blockVal_eq
    (show blockVal x ((i : ℕ) / h * h) h = blockVal y ((i : ℕ) / h * h) h from hxy ⟨_, hc⟩)
    (Nat.mod_lt (i : ℕ) hh)
  rw [Nat.div_add_mod'] at key
  simpa [bitAt] using key

/-! ### The Lagrange basis on the cube -/

private lemma natCast_ne_natCast {p a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    (a : ZMod p) ≠ b := by
  rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact hab

private lemma lagBasis_self {p h a : ℕ} [Fact p.Prime] (hp : 2 ^ h ≤ p) (ha : a < 2 ^ h) :
    lagBasis p h a a = 1 := by
  refine Finset.prod_eq_one fun b hb => ?_
  obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
  rw [Finset.mem_range] at hb
  exact mul_inv_cancel₀ (sub_ne_zero.2
    (natCast_ne_natCast (ha.trans_le hp) (hb.trans_le hp) (Ne.symm hba)))

private lemma lagBasis_of_ne {p h a b : ℕ} (hb : b < 2 ^ h) (hab : b ≠ a) :
    lagBasis p h a b = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hab, Finset.mem_range.2 hb⟩) (by simp)

/-- **The extension agrees with the function on the cube.** For $\ell \le mh$ and
$2^h \le p$ with $p$ prime, the low-degree extension $\hat f$ takes the value $f(x) \in \{0, 1\}$
at the embedding of every $x \in \{0,1\}^\ell$. -/
theorem lde_blockEmb {p ℓ m h : ℕ} [Fact p.Prime] (hℓ : ℓ ≤ m * h) (hp : 2 ^ h ≤ p)
    (f : Bits ℓ → Bool) (x : Bits ℓ) :
    lde p ℓ m h f (fun c => (blockEmb ℓ m h x c : ZMod p)) = if f x then 1 else 0 := by
  have hprod : ∀ y : Bits ℓ,
      (∏ c, lagBasis p h (blockEmb ℓ m h y c) (blockEmb ℓ m h x c : ZMod p)) =
        if y = x then 1 else 0 := by
    intro y
    split_ifs with hyx
    · subst hyx
      exact Finset.prod_eq_one fun c _ => lagBasis_self hp (blockVal_lt _ _ _)
    · obtain ⟨c, hc⟩ : ∃ c, blockEmb ℓ m h x c ≠ blockEmb ℓ m h y c := by
        by_contra hne
        exact hyx (eq_of_blockEmb_eq hℓ fun c => not_not.1 fun hc => hne ⟨c, hc⟩).symm
      exact Finset.prod_eq_zero (Finset.mem_univ c) (lagBasis_of_ne (blockVal_lt _ _ _) hc)
  simp only [lde, hprod]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    simp [hyx]
  · exact fun hx => absurd (Finset.mem_univ x) hx

/-! ### Restriction to a line -/

-- The Lagrange basis function `lagBasis p h a` as a polynomial.
private noncomputable def lagPoly (p h a : ℕ) : (ZMod p)[X] :=
  ∏ b ∈ (Finset.range (2 ^ h)).erase a, (X - C (b : ZMod p)) * C (((a : ZMod p) - b)⁻¹)

private lemma eval_lagPoly (p h a : ℕ) (t : ZMod p) :
    (lagPoly p h a).eval t = lagBasis p h a t := by
  simp only [lagPoly, lagBasis, eval_prod, eval_mul, eval_sub, eval_X, eval_C]

private lemma natDegree_lagPoly {p h a : ℕ} (ha : a < 2 ^ h) :
    (lagPoly p h a).natDegree ≤ 2 ^ h - 1 := by
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun b _ =>
    (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _)).trans ?_)
  rw [smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_range.2 ha), Finset.card_range]

private lemma natDegree_lagPoly_comp {p h a : ℕ} (ha : a < 2 ^ h) (u w : ZMod p) :
    ((lagPoly p h a).comp (C u + X * C w)).natDegree ≤ 2 ^ h - 1 := by
  refine natDegree_comp_le.trans ?_
  have h1 : (C u + X * C w).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_C_le _ _).trans natDegree_X_le))
  calc _ ≤ (2 ^ h - 1) * 1 := Nat.mul_le_mul (natDegree_lagPoly ha) h1
    _ = 2 ^ h - 1 := mul_one _

/-- **The extension restricted to a line has low degree.** For every line
$t \mapsto e + t v$ in $\mathbb{Z}_p^m$ there is a univariate polynomial $Q$ of degree at most
$m(2^h - 1)$ with $Q(t) = \hat f(e + t v)$ for all $t \in \mathbb{Z}_p$. -/
theorem exists_poly_lde_line {p ℓ m h : ℕ} [Fact p.Prime] (f : Bits ℓ → Bool)
    (e v : Fin m → ZMod p) :
    ∃ Q : (ZMod p)[X], Q.natDegree ≤ m * (2 ^ h - 1) ∧
      ∀ t : ZMod p, Q.eval t = lde p ℓ m h f (e + t • v) := by
  refine ⟨∑ x : Bits ℓ, if f x then
      ∏ c, (lagPoly p h (blockEmb ℓ m h x c)).comp (C (e c) + X * C (v c)) else 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
    split_ifs
    · calc _ ≤ ∑ c, ((lagPoly p h (blockEmb ℓ m h x c)).comp (C (e c) + X * C (v c))).natDegree :=
            natDegree_prod_le _ _
        _ ≤ ∑ _c : Fin m, (2 ^ h - 1) :=
            Finset.sum_le_sum fun c _ => natDegree_lagPoly_comp (blockVal_lt _ _ _) _ _
        _ = m * (2 ^ h - 1) := by simp
    · simp
  · intro t
    simp only [lde, eval_finsetSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · simp only [eval_prod, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_lagPoly]
    · simp

/-! ### Interpolation at zero -/

private lemma inv_sub_mul_zero_sub {F : Type*} [Field F] (A B : F) :
    (A - B)⁻¹ * (0 - B) = B * (B - A)⁻¹ := by
  rw [show B - A = -(A - B) by ring, inv_neg]
  ring

/-- **Interpolation at $0$ from the points $1, \dots, d + 1$.** For a prime $p > d + 1$ and a
polynomial $Q$ over $\mathbb{Z}_p$ of degree at most $d$,
$Q(0) = \sum_{i \le d} \lambda_i Q(i + 1)$ with the Lagrange coefficients $\lambda_i$. -/
theorem eval_zero_eq_sum_lagCoeff {p d : ℕ} [Fact p.Prime] (hd : d + 1 < p) (Q : (ZMod p)[X])
    (hQ : Q.natDegree ≤ d) :
    Q.eval 0 = ∑ i : Fin (d + 1), lagCoeff p d i * Q.eval (((i : ℕ) + 1 : ℕ) : ZMod p) := by
  have hinj : Set.InjOn (fun i : Fin (d + 1) => (((i : ℕ) + 1 : ℕ) : ZMod p))
      (Finset.univ : Finset (Fin (d + 1))) := by
    intro i _ j _ hij
    have hi := i.isLt
    have hj := j.isLt
    simp only at hij
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hij
    exact Fin.ext (by omega)
  have hdeg : Q.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le hQ).trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, mul_comm]
  congr 1
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X,
    lagCoeff]
  exact Finset.prod_congr rfl fun j _ => inv_sub_mul_zero_sub _ _

end Cslib.Complexity.NisanWigderson.Amplification
