/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.Costs
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters of the hardness amplification

For a hardness exponent $c$ and an input length $\ell$: $m = 128c$ variables, blocks of $h = \lceil
\ell/m \rceil$ bits, field elements of $K = h + \lceil \log_2 m \rceil + 3$ bits, the least prime $p
> 2^{K-1}$, index bits $\kappa = \lceil \log_2 K \rceil$, mild-hardness input length $n_1 = mK +
\kappa$, design intersections $a = 40h$, design universe $D_1 = \lfloor 10 n_1^2 / a \rfloor + 1$,
hash index bits $\kappa_2 = 4h$, $k = 2^{\kappa_2}$ copies, seed length $n_2 = D_1 + ((n_1 +
\kappa_2) + n_1)$, output-length factor $A = 2m$, advantage exponent $U = \lfloor \ell / A \rfloor$,
model grid $M = 2^{4h + U + 1}$ and mild-hardness size $s_1 = M^2(\mathrm{dt} + 1 + 5(2M+1)) + 2$.
For all large $\ell$ these satisfy the side conditions of the worst-case to mild reduction and of
the derandomized XOR lemma, and the size and advantage bounds close.
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

set_option autoImplicit false

/-- **Number of variables.** $m = 128c$. -/
def pM (c : ℕ) : ℕ := 128 * c

/-- **Output-length factor.** $A = 2m = 256c$. -/
def pA (c : ℕ) : ℕ := 2 * pM c

/-- **Block length.** $h = \lceil \ell / m \rceil$. -/
def pH (c ℓ : ℕ) : ℕ := (ℓ + pM c - 1) / pM c

/-- **Field element length.** $K = h + \lceil \log_2 m \rceil + 3$. -/
def pK (c ℓ : ℕ) : ℕ := pH c ℓ + Nat.clog 2 (pM c) + 3

/-- **Field size.** The least prime $p > 2^{K-1}$. -/
def pP (c ℓ : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (2 ^ (pK c ℓ - 1) + 1))

/-- **Index length.** $\kappa = \lceil \log_2 K \rceil$. -/
def pKappa (c ℓ : ℕ) : ℕ := Nat.clog 2 (pK c ℓ)

/-- **Mild-hardness input length.** $n_1 = mK + \kappa$. -/
def pN1 (c ℓ : ℕ) : ℕ := pM c * pK c ℓ + pKappa c ℓ

/-- **Design intersection bound.** $a = 40h$. -/
def pInter (c ℓ : ℕ) : ℕ := 40 * pH c ℓ

/-- **Design universe.** $D_1 = \lfloor 10 n_1^2 / a \rfloor + 1$. -/
def pD1 (c ℓ : ℕ) : ℕ := 10 * pN1 c ℓ ^ 2 / pInter c ℓ + 1

/-- **Hash index length.** $\kappa_2 = 4h$. -/
def pKappa2 (c ℓ : ℕ) : ℕ := 4 * pH c ℓ

/-- **Number of XOR copies.** $k = 2^{\kappa_2}$. -/
def pCopies (c ℓ : ℕ) : ℕ := 2 ^ pKappa2 c ℓ

/-- **Seed length.** $n_2 = D_1 + ((n_1 + \kappa_2) + n_1)$. -/
def pN2 (c ℓ : ℕ) : ℕ := pD1 c ℓ + ((pN1 c ℓ + pKappa2 c ℓ) + pN1 c ℓ)

/-- **Advantage exponent.** $U = \lfloor \ell / A \rfloor$. -/
def pU (c ℓ : ℕ) : ℕ := ℓ / pA c

/-- **Model grid size.** $M = 2^{4h + U + 1}$. -/
def pGrid (c ℓ : ℕ) : ℕ := 2 ^ (4 * pH c ℓ + pU c ℓ + 1)

/-- **Mild-hardness size.** $s_1 = M^2(\mathrm{dt} + 1 + 5(2M + 1)) + 2$ with $\mathrm{dt}$ the test
budget of $2^U$, $D_1$, $n_1$, $\kappa_2$, $k$, $a$. -/
def pS1 (c ℓ : ℕ) : ℕ :=
  pGrid c ℓ ^ 2 * (dxorTest (2 ^ pU c ℓ) (pD1 c ℓ) (pN1 c ℓ) (pKappa2 c ℓ) (pCopies c ℓ)
    (pInter c ℓ) + 1 + (2 * pGrid c ℓ + 1) * 5) + 2

/-- **Mild-hardness rate.** $\delta_1$ for $m$, $h$, $K$. -/
def pDelta1 (c ℓ : ℕ) : ℚ := mildDelta (pM c) (pH c ℓ) (pK c ℓ)

/-- **Good parameters.** The side conditions and closing bounds that hold for all large
$\ell$. -/
structure GoodParams (c ℓ : ℕ) : Prop where
  m_pos : 0 < pM c
  le_mh : ℓ ≤ pM c * pH c ℓ
  prime : (pP c ℓ).Prime
  deg_le : pM c * (2 ^ pH c ℓ - 1) + 2 ≤ pP c ℓ
  lt_p : 2 ^ (pK c ℓ - 1) < pP c ℓ
  p_le : pP c ℓ ≤ 2 ^ pK c ℓ
  K_le : pK c ℓ ≤ 2 ^ pKappa c ℓ
  le_K : 2 ^ pKappa c ℓ ≤ 2 * pK c ℓ
  n1_pos : 0 < pN1 c ℓ
  inter_pos : 0 < pInter c ℓ
  inter_lt : pInter c ℓ < pN1 c ℓ
  design_bound : 10 * pN1 c ℓ ^ 2 < pInter c ℓ * pD1 c ℓ
  nthRoot_eq : Nat.nthRoot 10 (2 ^ pInter c ℓ) = pCopies c ℓ
  n2_le : pN2 c ℓ ≤ pA c * (ℓ + 1)
  delta_pos : 0 < pDelta1 c ℓ
  delta_le : pDelta1 c ℓ ≤ 1
  grid_delta : 2 ≤ (pGrid c ℓ : ℚ) * pDelta1 c ℓ
  advantage : (pCopies c ℓ : ℚ) / pGrid c ℓ + 12 / (pCopies c ℓ * pDelta1 c ℓ ^ 2) ≤
    2 / 2 ^ pU c ℓ
  size : wtmSize ℓ (pM c) (pH c ℓ) (pK c ℓ) (pS1 c ℓ) ^ c < 2 ^ ℓ

/-! ### Bounds by powers of two -/

private theorem self_le_two_pow (n : ℕ) : n ≤ 2 ^ n := n.lt_two_pow_self.le

private theorem le_two_pow_mono {a e f : ℕ} (ha : a ≤ 2 ^ e) (hef : e ≤ f) : a ≤ 2 ^ f :=
  ha.trans (Nat.pow_le_pow_right (by norm_num) hef)

private theorem add_le' {a b e f g : ℕ} (ha : a ≤ 2 ^ e) (hb : b ≤ 2 ^ f) (he : e < g)
    (hf : f < g) : a + b ≤ 2 ^ g := by
  have h1 : 2 ^ e ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ f ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ g = 2 * 2 ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  omega

private theorem mul_le' {a b e f g : ℕ} (ha : a ≤ 2 ^ e) (hb : b ≤ 2 ^ f) (h : e + f ≤ g) :
    a * b ≤ 2 ^ g :=
  (Nat.mul_le_mul ha hb).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h)

private theorem sq_le_two_pow_self {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

private theorem lookupCost_le (b : ℕ) : lookupCost b ≤ 2 ^ (b + 2) := by
  have h1 := b.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h3 : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
  unfold lookupCost
  omega

private theorem lookupCost_add_le (b : ℕ) : lookupCost b + 6 ≤ 2 ^ (b + 3) := by
  have h1 := b.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h3 : 2 ^ (b + 3) = 8 * 2 ^ b := by ring
  unfold lookupCost
  omega

/-! ### The size bound -/

private theorem s1_bound (m h U cl K κ n1 D1 M : ℕ) (hh : 1 ≤ h) (hcl : cl ≤ m)
    (hK : K = h + cl + 3) (hκ : κ ≤ K) (hn1 : n1 = m * K + κ) (hD1 : D1 ≤ 10 * n1 ^ 2 + 1)
    (hU : U ≤ h) (hM : M ≤ 2 ^ (5 * h + 1)) :
    M ^ 2 * (dxorTest (2 ^ U) D1 n1 (4 * h) (2 ^ (4 * h)) (40 * h) + 1 + (2 * M + 1) * 5) + 2 ≤
      2 ^ (54 * h + 4 * m + 24) := by
  have bm := self_le_two_pow m
  have bh := self_le_two_pow h
  have bK : K ≤ 2 ^ (h + m + 3) := le_two_pow_mono (self_le_two_pow K) (by omega)
  have bκ : κ ≤ 2 ^ (h + m + 3) := le_two_pow_mono (hκ.trans (self_le_two_pow K)) (by omega)
  have bn1 : n1 ≤ 2 ^ (2 * m + h + 4) := by
    rw [hn1]
    exact add_le' (mul_le' (g := 2 * m + h + 3) bm bK (by omega)) bκ (by omega) (by omega)
  have bD1 : D1 ≤ 2 ^ (4 * m + 2 * h + 13) := by
    refine hD1.trans (add_le' (e := 4 * m + 2 * h + 12) (f := 0) ?_ (by norm_num) (by omega)
      (by omega))
    rw [sq]
    exact mul_le' (by norm_num : 10 ≤ 2 ^ 4) (mul_le' (g := 4 * m + 2 * h + 8) bn1 bn1 (by omega))
      (by omega)
  have bseed : 2 * (D1 + 2 * n1 + 4 * h) ≤ 2 ^ (4 * m + 2 * h + 16) := by
    have b2n : 2 * n1 ≤ 2 ^ (2 * m + h + 5) := mul_le' (by norm_num : 2 ≤ 2 ^ 1) bn1 (by omega)
    have b4h : 4 * h ≤ 2 ^ (h + 2) := mul_le' (by norm_num : 4 ≤ 2 ^ 2) bh (by omega)
    exact mul_le' (by norm_num : 2 ≤ 2 ^ 1)
      (add_le' (g := 4 * m + 2 * h + 15) (add_le' (g := 4 * m + 2 * h + 14) bD1 b2n
        (by omega) (by omega)) b4h (by omega) (by omega)) (by omega)
  have bk : 2 ^ (4 * h) * (lookupCost (40 * h) + 6) ≤ 2 ^ (44 * h + 3) :=
    mul_le' le_rfl (lookupCost_add_le _) (by omega)
  have bU : 2 ^ U ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hU
  have bdt : dxorTest (2 ^ U) D1 n1 (4 * h) (2 ^ (4 * h)) (40 * h) ≤
      2 ^ (44 * h + 4 * m + 19) := by
    unfold dxorTest
    exact add_le' (add_le' (g := 44 * h + 4 * m + 18) (add_le' (g := 44 * h + 4 * m + 17) bU
      bseed (by omega) (by omega)) bk (by omega) (by omega)) (by norm_num : 4 ≤ 2 ^ 2)
      (by omega) (by omega)
  have b5 : (2 * M + 1) * 5 ≤ 2 ^ (5 * h + 6) :=
    mul_le' (add_le' (g := 5 * h + 3) (mul_le' (g := 5 * h + 2) (by norm_num : 2 ≤ 2 ^ 1) hM
      (by omega)) (by norm_num : 1 ≤ 2 ^ 0) (by omega) (by omega))
      (by norm_num : 5 ≤ 2 ^ 3) (by omega)
  have binner := add_le' (g := 44 * h + 4 * m + 21) (add_le' (g := 44 * h + 4 * m + 20) bdt
    (by norm_num : 1 ≤ 2 ^ 0) (by omega) (by omega)) b5 (by omega) (by omega)
  have bM2 : M ^ 2 ≤ 2 ^ (10 * h + 2) := by
    rw [sq]
    exact mul_le' hM hM (by omega)
  exact add_le' (mul_le' (g := 54 * h + 4 * m + 23) bM2 binner (by omega))
    (by norm_num : 2 ≤ 2 ^ 1) (by omega) (by omega)

private theorem wtm_bound (ℓ m h cl K s1 : ℕ) (hcl : cl ≤ m) (hK : K = h + cl + 3)
    (hℓ : ℓ ≤ m * h) (hs1 : s1 ≤ 2 ^ (54 * h + 4 * m + 24)) :
    wtmSize ℓ m h K s1 ≤ 2 ^ (57 * h + 7 * m + 36) := by
  have bm := self_le_two_pow m
  have bh := self_le_two_pow h
  have bℓ : ℓ ≤ 2 ^ (m + h) := hℓ.trans (mul_le' bm bh le_rfl)
  have bK : K ≤ 2 ^ (h + m + 3) := le_two_pow_mono (self_le_two_pow K) (by omega)
  have b2l1 : 2 * ℓ + 1 ≤ 2 ^ (m + h + 2) :=
    add_le' (mul_le' (g := m + h + 1) (by norm_num : 2 ≤ 2 ^ 1) bℓ (by omega))
      (by norm_num : 1 ≤ 2 ^ 0) (by omega) (by omega)
  have b2l3 : 2 * ℓ + 3 ≤ 2 ^ (m + h + 3) :=
    add_le' (mul_le' (g := m + h + 1) (by norm_num : 2 ≤ 2 ^ 1) bℓ (by omega))
      (by norm_num : 3 ≤ 2 ^ 2) (by omega) (by omega)
  have lh : m * lookupCost h ≤ 2 ^ (m + h + 2) := mul_le' bm (lookupCost_le h) (by omega)
  have l2K : lookupCost (2 * K) ≤ 2 ^ (2 * h + 2 * m + 8) :=
    le_two_pow_mono (lookupCost_le _) (by omega)
  have lK : lookupCost K ≤ 2 ^ (h + m + 5) := le_two_pow_mono (lookupCost_le _) (by omega)
  have mid := add_le' (g := 54 * h + 4 * m + 26) (add_le' (g := 54 * h + 4 * m + 25) lh hs1
    (by omega) (by omega)) l2K (by omega) (by omega)
  have f1 : m * 2 ^ h + 1 ≤ 2 ^ (m + h + 1) :=
    add_le' (mul_le' (g := m + h) bm le_rfl le_rfl) (by norm_num : 1 ≤ 2 ^ 0) (by omega)
      (by omega)
  have f2 := add_le' (g := 56 * h + 6 * m + 31)
    (mul_le' (g := 56 * h + 6 * m + 30) (mul_le' (g := 2 * m + 2 * h + 4) f1 bK (by omega)) mid
      (by omega)) lK (by omega) (by omega)
  have f3 := mul_le' (g := 57 * h + 7 * m + 33) b2l1 f2 (by omega)
  have f4 : 2 * (2 * ℓ + 1) * (2 * ℓ + 3) ≤ 2 ^ (2 * m + 2 * h + 6) :=
    mul_le' (mul_le' (g := m + h + 3) (by norm_num : 2 ≤ 2 ^ 1) b2l1 (by omega)) b2l3 (by omega)
  unfold wtmSize
  exact add_le' (add_le' (g := 57 * h + 7 * m + 35) (add_le' (g := 57 * h + 7 * m + 34) f3 f4
    (by omega) (by omega)) bℓ (by omega) (by omega)) (by norm_num : 8 ≤ 2 ^ 3) (by omega)
    (by omega)

/-! ### The seed length -/

private theorem n2_bound (m h ℓ n1 : ℕ) (hm : 128 ≤ m) (hh : 3 * (m + 3) ≤ h) (hh10 : 10 ≤ h)
    (hn1 : n1 ≤ (m + 1) * (h + m + 3)) (hℓ : m * h + 1 ≤ ℓ + m) :
    10 * n1 ^ 2 / (40 * h) + 1 + ((n1 + 4 * h) + n1) ≤ 2 * m * (ℓ + 1) := by
  have h3 : 128 * m ≤ m * m := Nat.mul_le_mul_right _ hm
  have hdiv : 10 * n1 ^ 2 / (40 * h) ≤ m * m * h := by
    apply Nat.div_le_of_le_mul
    have e1 : n1 ^ 2 ≤ ((m + 1) * (h + m + 3)) ^ 2 := Nat.pow_le_pow_left hn1 2
    have hh' : 3 * (h + m + 3) ≤ 4 * h := by omega
    have e2 : 9 * (h + m + 3) ^ 2 ≤ 16 * h ^ 2 := by nlinarith [Nat.mul_le_mul hh' hh']
    have e3 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    have e4 : 9 * ((m + 1) * (h + m + 3)) ^ 2 ≤ 32 * (m ^ 2 * h ^ 2) := by
      calc 9 * ((m + 1) * (h + m + 3)) ^ 2 = (m + 1) ^ 2 * (9 * (h + m + 3) ^ 2) := by ring
        _ ≤ (2 * m ^ 2) * (16 * h ^ 2) := Nat.mul_le_mul e3 e2
        _ = 32 * (m ^ 2 * h ^ 2) := by ring
    have e5 : 40 * h * (m * m * h) = 40 * (m ^ 2 * h ^ 2) := by ring
    rw [e5]
    generalize n1 ^ 2 = A at e1 ⊢
    generalize ((m + 1) * (h + m + 3)) ^ 2 = B at e1 e4
    generalize m ^ 2 * h ^ 2 = C at e4 ⊢
    omega
  have h1 : 10 * (m * m) ≤ h * (m * m) := Nat.mul_le_mul_right _ hh10
  have h2 : 128 * (m * h) ≤ m * (m * h) := Nat.mul_le_mul_right _ hm
  have h4 : h ≤ m * h := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : 2 * m * (m * h + 1) ≤ 2 * m * (ℓ + m) := Nat.mul_le_mul_left _ hℓ
  linarith

/-! ### The block length -/

private theorem pH_spec (c ℓ : ℕ) (hc : 0 < c) :
    ℓ ≤ pM c * pH c ℓ ∧ pM c * pH c ℓ + 1 ≤ ℓ + pM c := by
  have hm : 0 < pM c := by unfold pM; omega
  have h1 := Nat.div_add_mod (ℓ + pM c - 1) (pM c)
  have h2 := Nat.mod_lt (ℓ + pM c - 1) hm
  unfold pH
  constructor <;> omega

/-- **The parameters are good for all large input lengths.** -/
theorem goodParams_eventually (c : ℕ) (hc : 0 < c) : ∃ ℓ₀, ∀ ℓ, ℓ₀ ≤ ℓ → GoodParams c ℓ := by
  refine ⟨pM c * (10 * pM c + 28), fun ℓ hℓ => ?_⟩
  have hm128 : 128 ≤ pM c := by unfold pM; omega
  have hm0 : 0 < pM c := by omega
  obtain ⟨hlh, hhl⟩ := pH_spec c ℓ hc
  have hH0 : 10 * pM c + 28 ≤ pH c ℓ := Nat.le_of_mul_le_mul_left (hℓ.trans hlh) hm0
  have hcl : Nat.clog 2 (pM c) ≤ pM c := Nat.clog_le_of_le_pow (self_le_two_pow _)
  have hmcl : pM c ≤ 2 ^ Nat.clog 2 (pM c) := Nat.le_pow_clog (by norm_num) _
  have hK : pK c ℓ = pH c ℓ + Nat.clog 2 (pM c) + 3 := rfl
  have hκ : pKappa c ℓ ≤ pK c ℓ := Nat.clog_le_of_le_pow (self_le_two_pow _)
  have hn1 : pN1 c ℓ = pM c * pK c ℓ + pKappa c ℓ := rfl
  have hU2 : 2 * pU c ℓ ≤ pH c ℓ := by
    have h1 : pU c ℓ * pA c ≤ ℓ := Nat.div_mul_le_self ℓ (pA c)
    have h2 : pM c * (2 * pU c ℓ) ≤ pM c * pH c ℓ := by
      have : pM c * (2 * pU c ℓ) = pU c ℓ * pA c := by unfold pA; ring
      omega
    exact Nat.le_of_mul_le_mul_left h2 hm0
  -- the reciprocal of the mild-hardness rate
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ,
      Dn = 2 ^ (pM c + 4) * pK c ℓ * (pM c * (2 ^ pH c ℓ - 1) + 1) := ⟨_, rfl⟩
  have hq : pM c * (2 ^ pH c ℓ - 1) + 1 ≤ 2 ^ (Nat.clog 2 (pM c) + pH c ℓ) := by
    have h1 : pM c * (2 ^ pH c ℓ - 1) + 1 ≤ pM c * 2 ^ pH c ℓ := by
      have : 1 ≤ 2 ^ pH c ℓ := Nat.one_le_two_pow
      rw [Nat.mul_sub_one]
      have : pM c ≤ pM c * 2 ^ pH c ℓ := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    exact h1.trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hmcl)
  have hDpos : 0 < Dn := by
    rw [hDn]
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have hsub : ((2 ^ pH c ℓ - 1 : ℕ) : ℚ) = (2 : ℚ) ^ pH c ℓ - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    norm_num
  have hδ : pDelta1 c ℓ = 1 / (Dn : ℚ) := by
    rw [pDelta1, mildDelta, hDn]
    push_cast [hsub]
    ring
  have hDq : (0 : ℚ) < Dn := by exact_mod_cast hDpos
  -- the field size
  have hK1 : pK c ℓ - 1 = Nat.clog 2 (pM c) + pH c ℓ + 2 := by omega
  have hspec := Nat.find_spec (Nat.exists_infinite_primes (2 ^ (pK c ℓ - 1) + 1))
  obtain ⟨q, hq', hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ (pK c ℓ - 1)) (by positivity)
  have hPq : pP c ℓ ≤ q := Nat.find_min' _ ⟨hlt, hq'⟩
  have h2K : 2 * 2 ^ (pK c ℓ - 1) = 2 ^ pK c ℓ := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hPlt : 2 ^ (pK c ℓ - 1) < pP c ℓ := hspec.1
  -- the index length
  have hK2 : 1 < pK c ℓ := by omega
  have hpred : 2 ^ (pKappa c ℓ - 1) < pK c ℓ := Nat.pow_pred_clog_lt_self 2 hK2
  have hκpos : 1 ≤ pKappa c ℓ := by
    by_contra h0
    have h00 : pKappa c ℓ = 0 := by omega
    have := Nat.le_pow_clog (b := 2) (by norm_num) (pK c ℓ)
    have h01 : Nat.clog 2 (pK c ℓ) = 0 := h00
    rw [h01, pow_zero] at this
    omega
  -- the reconstruction size
  have hs1 : pS1 c ℓ ≤ 2 ^ (54 * pH c ℓ + 4 * pM c + 24) :=
    s1_bound (pM c) (pH c ℓ) (pU c ℓ) (Nat.clog 2 (pM c)) (pK c ℓ) (pKappa c ℓ) (pN1 c ℓ)
      (pD1 c ℓ) (pGrid c ℓ) (by omega) hcl hK hκ hn1
      (by unfold pD1; exact Nat.add_le_add_right (Nat.div_le_self _ _) 1) (by omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hwtm := wtm_bound ℓ (pM c) (pH c ℓ) (Nat.clog 2 (pM c)) (pK c ℓ) (pS1 c ℓ) hcl hK hlh hs1
  refine
    { m_pos := hm0
      le_mh := hlh
      prime := hspec.2
      deg_le := ?_
      lt_p := hPlt
      p_le := hPq.trans (hle.trans h2K.le)
      K_le := Nat.le_pow_clog (by norm_num) _
      le_K := ?_
      n1_pos := ?_
      inter_pos := ?_
      inter_lt := ?_
      design_bound := Nat.lt_mul_div_succ _ (by unfold pInter; omega)
      nthRoot_eq := ?_
      n2_le := ?_
      delta_pos := by rw [hδ]; exact one_div_pos.2 hDq
      delta_le := by
        rw [hδ, div_le_one hDq]
        exact_mod_cast hDpos
      grid_delta := ?_
      advantage := ?_
      size := ?_ }
  · have h1 : pM c * (2 ^ pH c ℓ - 1) ≤ 2 ^ Nat.clog 2 (pM c) * 2 ^ pH c ℓ :=
      Nat.mul_le_mul hmcl (Nat.sub_le _ _)
    have h4 : 2 ^ (pK c ℓ - 1) = 4 * (2 ^ Nat.clog 2 (pM c) * 2 ^ pH c ℓ) := by
      rw [hK1]
      ring
    have h5 : 1 ≤ 2 ^ Nat.clog 2 (pM c) * 2 ^ pH c ℓ := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · have h1 : 2 ^ pKappa c ℓ = 2 * 2 ^ (pKappa c ℓ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hκpos]
    omega
  · rw [hn1]
    have : 0 < pM c * pK c ℓ := Nat.mul_pos hm0 (by omega)
    omega
  · unfold pInter
    omega
  · have : 128 * pK c ℓ ≤ pM c * pK c ℓ := Nat.mul_le_mul_right _ hm128
    rw [hn1]
    unfold pInter
    omega
  · change Nat.nthRoot 10 (2 ^ (40 * pH c ℓ)) = 2 ^ (4 * pH c ℓ)
    rw [show 40 * pH c ℓ = 4 * pH c ℓ * 10 by ring, pow_mul, Nat.nthRoot_pow (by norm_num)]
  · change 10 * pN1 c ℓ ^ 2 / (40 * pH c ℓ) + 1 + ((pN1 c ℓ + 4 * pH c ℓ) + pN1 c ℓ) ≤
      2 * pM c * (ℓ + 1)
    refine n2_bound (pM c) (pH c ℓ) ℓ (pN1 c ℓ) hm128 (by omega) (by omega) ?_ hhl
    rw [hn1]
    calc pM c * pK c ℓ + pKappa c ℓ ≤ pM c * (pH c ℓ + pM c + 3) + (pH c ℓ + pM c + 3) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = (pM c + 1) * (pH c ℓ + pM c + 3) := by ring
  · -- `2 ≤ M δ`
    have hgridN : 2 * Dn ≤ pGrid c ℓ := by
      rw [hDn]
      change _ ≤ 2 ^ (4 * pH c ℓ + pU c ℓ + 1)
      have bK : pK c ℓ ≤ 2 ^ (pH c ℓ + pM c + 3) :=
        le_two_pow_mono (self_le_two_pow _) (by omega)
      exact mul_le' (by norm_num : 2 ≤ 2 ^ 1)
        (mul_le' (g := pM c + 4 + (pH c ℓ + pM c + 3) + (Nat.clog 2 (pM c) + pH c ℓ))
          (mul_le' (g := pM c + 4 + (pH c ℓ + pM c + 3)) le_rfl bK le_rfl) hq le_rfl)
        (by omega)
    rw [hδ, mul_one_div, le_div_iff₀ hDq]
    exact_mod_cast hgridN
  · -- the advantage bound
    have hadvN : 8 * Dn ^ 2 * 2 ^ pU c ℓ ≤ 2 ^ (4 * pH c ℓ) := by
      have bK2 : pK c ℓ ^ 2 ≤ 2 ^ pK c ℓ := sq_le_two_pow_self (by omega)
      have hD2 : Dn ^ 2 =
          (2 ^ (pM c + 4)) ^ 2 * pK c ℓ ^ 2 * (pM c * (2 ^ pH c ℓ - 1) + 1) ^ 2 := by
        rw [hDn]
        ring
      have b1 : (2 ^ (pM c + 4)) ^ 2 ≤ 2 ^ (2 * pM c + 8) := by
        rw [sq]
        exact mul_le' le_rfl le_rfl (by omega)
      have b3 : (pM c * (2 ^ pH c ℓ - 1) + 1) ^ 2 ≤
          2 ^ (2 * Nat.clog 2 (pM c) + 2 * pH c ℓ) := by
        rw [sq]
        exact mul_le' hq hq (by omega)
      rw [hD2]
      exact mul_le' (mul_le' (g := 3 + (2 * pM c + 8 + pK c ℓ +
          (2 * Nat.clog 2 (pM c) + 2 * pH c ℓ))) (by norm_num : 8 ≤ 2 ^ 3)
        (mul_le' (mul_le' b1 bK2 le_rfl) b3 le_rfl) le_rfl) le_rfl (by omega)
    have hadvQ : 8 * (Dn : ℚ) ^ 2 * 2 ^ pU c ℓ ≤ 2 ^ (4 * pH c ℓ) := by exact_mod_cast hadvN
    have hk : (pCopies c ℓ : ℚ) = 2 ^ (4 * pH c ℓ) := by
      simp [pCopies, pKappa2]
    have hM : (pGrid c ℓ : ℚ) = 2 ^ (4 * pH c ℓ) * 2 ^ pU c ℓ * 2 := by
      rw [pGrid]
      push_cast
      ring
    rw [hk, hM, hδ]
    have hX : (0 : ℚ) < 2 ^ (4 * pH c ℓ) := by positivity
    have hZ : (0 : ℚ) < 2 ^ pU c ℓ := by positivity
    have e1 : (2 : ℚ) ^ (4 * pH c ℓ) / (2 ^ (4 * pH c ℓ) * 2 ^ pU c ℓ * 2) =
        1 / (2 * 2 ^ pU c ℓ) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    have e2 : (12 : ℚ) / (2 ^ (4 * pH c ℓ) * (1 / (Dn : ℚ)) ^ 2) =
        12 * (Dn : ℚ) ^ 2 / 2 ^ (4 * pH c ℓ) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_div_eq_mul_div]
    have e3 : 12 * (Dn : ℚ) ^ 2 / 2 ^ (4 * pH c ℓ) ≤ 3 / (2 * 2 ^ pU c ℓ) := by
      rw [div_le_div_iff₀ hX (by positivity)]
      calc 12 * (Dn : ℚ) ^ 2 * (2 * 2 ^ pU c ℓ) = 3 * (8 * (Dn : ℚ) ^ 2 * 2 ^ pU c ℓ) := by ring
        _ ≤ 3 * 2 ^ (4 * pH c ℓ) := mul_le_mul_of_nonneg_left hadvQ (by norm_num)
    have e4 : (1 : ℚ) / (2 * 2 ^ pU c ℓ) + 3 / (2 * 2 ^ pU c ℓ) = 2 / 2 ^ pU c ℓ := by
      rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [e1, e2]
    exact (add_le_add le_rfl e3).trans e4.le
  · -- the size bound
    have hE : (57 * pH c ℓ + 7 * pM c + 36) * c < ℓ := by
      have h1 : (57 * pH c ℓ + 7 * pM c + 36) * c < 128 * (pH c ℓ - 1) * c :=
        Nat.mul_lt_mul_of_pos_right (by omega) hc
      have h2 : 128 * (pH c ℓ - 1) * c + pM c = pM c * pH c ℓ := by
        obtain ⟨h', hh'⟩ : ∃ h', pH c ℓ = h' + 1 := ⟨pH c ℓ - 1, by omega⟩
        rw [hh', Nat.add_sub_cancel]
        unfold pM
        ring
      omega
    calc wtmSize ℓ (pM c) (pH c ℓ) (pK c ℓ) (pS1 c ℓ) ^ c
        ≤ (2 ^ (57 * pH c ℓ + 7 * pM c + 36)) ^ c := Nat.pow_le_pow_left hwtm c
      _ = 2 ^ ((57 * pH c ℓ + 7 * pM c + 36) * c) := by rw [← pow_mul]
      _ < 2 ^ ℓ := Nat.pow_lt_pow_right (by norm_num) hE

end Cslib.Complexity.NisanWigderson.Amplification
