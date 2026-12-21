/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination

/-!
# The groups of order $4q$: actions, orders and commutativity

For every natural number $q$, there are homomorphisms $\varphi_1 : C_4 \to \operatorname{Aut}(C_q)$
and $\varphi_2 : C_2 \times C_2 \to \operatorname{Aut}(C_q)$ under which the generator $1$ of
$C_4$, and both $(1, 0)$ and $(0, 1)$, act by inversion, and, for every integer $z$ with
$z^2 \equiv -1 \pmod q$, a homomorphism $\varphi_3 : C_4 \to \operatorname{Aut}(C_q)$ under which
$1$ acts by $x \mapsto x^z$ (`exists_inversion_and_zpow_actions`).

Let $q > 3$ be a prime. Let the generator $1$ of $C_4$ act on $C_q$ by inversion through
$\varphi_1$, let $(1, 0)$ and $(0, 1)$ in $C_2 \times C_2$ both act by inversion through
$\varphi_2$, and, for an integer $z$ with $z^2 \equiv -1 \pmod q$, let $1 \in C_4$ act by
$x \mapsto x^z$ through $\varphi_3$. Then the groups $C_q \times C_4$,
$C_q \times (C_2 \times C_2)$, $C_q \rtimes_{\varphi_1} C_4$,
$C_q \rtimes_{\varphi_2} (C_2 \times C_2)$ and $C_q \rtimes_{\varphi_3} C_4$ have order $4q$, the
two direct products are abelian and the three semidirect products are not
(`card_eq_four_mul_and_isMulCommutative`).
-/

public section

namespace MathlibExt.GroupTheory.GroupsOfOrderFourQ

-- A homomorphism out of `C_n` may send the generator `1` to any `σ` with `σ ^ n = 1`.
private theorem exists_monoidHom_ofAdd_one {H : Type*} [Group H] (n : ℕ) (σ : H)
    (hσ : σ ^ n = 1) : ∃ f : Multiplicative (ZMod n) →* H, f (Multiplicative.ofAdd 1) = σ := by
  refine ⟨AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift n ⟨zmultiplesHom (Additive H) (Additive.ofMul σ), ?_⟩), ?_⟩
  · simp only [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hσ, ofMul_one]
  · change Additive.toMul (ZMod.lift n _ (1 : ZMod n)) = σ
    rw [← Int.cast_one, ZMod.lift_coe]
    simp

/-- **The actions defining the groups of order $4q$.** Let $q$ be a natural number, and write
$C_q$, $C_4$ and $C_2 \times C_2$ for the groups $\mathbb{Z}/q\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$
and $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, written multiplicatively; for $q = 0$,
$C_0 = \mathbb{Z}$ is infinite cyclic. There is a
homomorphism $\varphi_1 : C_4 \to \operatorname{Aut}(C_q)$ under which the generator $1$ of $C_4$
acts by inversion $x \mapsto x^{-1}$, and a homomorphism
$\varphi_2 : C_2 \times C_2 \to \operatorname{Aut}(C_q)$ under which $(1, 0)$ and $(0, 1)$ both act
by inversion. For every integer $z$ with $z^2 \equiv -1 \pmod q$, there is a homomorphism
$\varphi_3 : C_4 \to \operatorname{Aut}(C_q)$ under which $1$ acts by $x \mapsto x^z$.

Source: Derived here from the repository page
[Groups of order 4q for an odd prime q > 3](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/groups-of-order-4q.md),
which credits [H. Dietrich, B. Eick and X. Pan, *Groups whose orders factorise into at most four
primes* (in the authors’ corrected arXiv copy, §2.1, Theorem 2.1(a), p. 2; §2.2, Theorem 2.2,
Notation 2.3 and Table 1, p. 3; §3.4, p. 10 (specialize $p=2$, $q>3$))][dietrich2022groups]
(not read; unverified) -/
theorem exists_inversion_and_zpow_actions {q : ℕ} :
    (∃ φ₁ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod q)),
        ∀ x, φ₁ (Multiplicative.ofAdd 1) x = x⁻¹) ∧
      (∃ φ₂ : Multiplicative (ZMod 2 × ZMod 2) →* MulAut (Multiplicative (ZMod q)),
        ∀ x, φ₂ (Multiplicative.ofAdd (1, 0)) x = x⁻¹ ∧
          φ₂ (Multiplicative.ofAdd (0, 1)) x = x⁻¹) ∧
      ∀ z : ℤ, z ^ 2 ≡ -1 [ZMOD q] →
        ∃ φ₃ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod q)),
          ∀ x, φ₃ (Multiplicative.ofAdd 1) x = x ^ z := by
  let ι : MulAut (Multiplicative (ZMod q)) := MulEquiv.inv _
  have hι2 : ι ^ 2 = 1 := by ext x; simp [ι, pow_two]
  obtain ⟨φ₁, hφ₁⟩ := exists_monoidHom_ofAdd_one 4 ι (by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hι2, one_pow])
  obtain ⟨f, hf⟩ := exists_monoidHom_ofAdd_one 2 ι hι2
  refine ⟨⟨φ₁, fun x ↦ by simp [hφ₁, ι]⟩,
    ⟨f.comp (AddMonoidHom.toMultiplicative
      (AddMonoidHom.coprod (AddMonoidHom.id _) (AddMonoidHom.id _))), fun x ↦ by simp [hf, ι]⟩,
    fun z hz ↦ ?_⟩
  have hpow (k : ℤ) (x : Multiplicative (ZMod q)) :
      x ^ k = Multiplicative.ofAdd ((k : ZMod q) * Multiplicative.toAdd x) := by
    rw [← zsmul_eq_mul, ofAdd_zsmul, ofAdd_toAdd]
  have hz' : (z : ZMod q) ^ 2 = -1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ q).2 hz
    push_cast at h
    exact h
  -- Since `z * (-z) ≡ 1`, the map `x ↦ x ^ z` is an automorphism with inverse `x ↦ x ^ (-z)`.
  let σ : MulAut (Multiplicative (ZMod q)) :=
    { toFun := fun x ↦ x ^ z
      invFun := fun x ↦ x ^ (-z)
      left_inv := fun x ↦ by
        simp only
        rw [← zpow_mul, hpow]
        push_cast
        rw [show (z : ZMod q) * -z = 1 by linear_combination -hz', one_mul, ofAdd_toAdd]
      right_inv := fun x ↦ by
        simp only
        rw [← zpow_mul, hpow]
        push_cast
        rw [show -(z : ZMod q) * z = 1 by linear_combination -hz', one_mul, ofAdd_toAdd]
      map_mul' := fun x y ↦ mul_zpow x y z }
  have hσ4 : σ ^ 4 = 1 := by
    ext x
    simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply]
    change (((x ^ z) ^ z) ^ z) ^ z = x
    rw [← zpow_mul, ← zpow_mul, ← zpow_mul, hpow]
    push_cast
    rw [show (z : ZMod q) * (z * (z * z)) = 1 by
        linear_combination ((z : ZMod q) ^ 2 - 1) * hz', one_mul, ofAdd_toAdd]
  obtain ⟨φ₃, hφ₃⟩ := exists_monoidHom_ofAdd_one 4 σ hσ4
  exact ⟨φ₃, fun x ↦ by rw [hφ₃]; rfl⟩

/-- **Orders and commutativity of the groups of order $4q$.** Let $q > 3$ be a prime, and write
$C_q$, $C_4$ and $C_2 \times C_2$ for the groups $\mathbb{Z}/q\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$
and $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, written multiplicatively. Let
$\varphi_1 : C_4 \to \operatorname{Aut}(C_q)$ be a homomorphism under which the generator $1$ of
$C_4$ acts by inversion $x \mapsto x^{-1}$, and let
$\varphi_2 : C_2 \times C_2 \to \operatorname{Aut}(C_q)$ be a homomorphism under which $(1, 0)$
and $(0, 1)$ both act by inversion. Then each of the groups $C_q \times C_4$,
$C_q \times (C_2 \times C_2)$, $C_q \rtimes_{\varphi_1} C_4$ and
$C_q \rtimes_{\varphi_2} (C_2 \times C_2)$ has $4q$ elements, the two direct products are abelian,
and the two semidirect products are not. Moreover, for every integer $z$ with
$z^2 \equiv -1 \pmod q$ and every homomorphism $\varphi_3 : C_4 \to \operatorname{Aut}(C_q)$ under
which $1$ acts by $x \mapsto x^z$, the group $C_q \rtimes_{\varphi_3} C_4$ has $4q$ elements and
is not abelian.

Source: Derived here from the repository page
[Groups of order 4q for an odd prime q > 3](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/groups-of-order-4q.md),
which credits [H. Dietrich, B. Eick and X. Pan, *Groups whose orders factorise into at most four
primes* (in the authors’ corrected arXiv copy, §2.1, Theorem 2.1(a), p. 2; §2.2, Theorem 2.2,
Notation 2.3 and Table 1, p. 3; §3.4, p. 10 (specialize $p=2$, $q>3$))][dietrich2022groups]
(not read; unverified) -/
theorem card_eq_four_mul_and_isMulCommutative {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (φ₁ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod q)))
    (hφ₁ : ∀ x, φ₁ (Multiplicative.ofAdd 1) x = x⁻¹)
    (φ₂ : Multiplicative (ZMod 2 × ZMod 2) →* MulAut (Multiplicative (ZMod q)))
    (hφ₂ : ∀ x, φ₂ (Multiplicative.ofAdd (1, 0)) x = x⁻¹ ∧
      φ₂ (Multiplicative.ofAdd (0, 1)) x = x⁻¹) :
    Nat.card (Multiplicative (ZMod q) × Multiplicative (ZMod 4)) = 4 * q ∧
      Nat.card (Multiplicative (ZMod q) × Multiplicative (ZMod 2 × ZMod 2)) = 4 * q ∧
      Nat.card (Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4)) = 4 * q ∧
      Nat.card (Multiplicative (ZMod q) ⋊[φ₂] Multiplicative (ZMod 2 × ZMod 2)) = 4 * q ∧
      IsMulCommutative (Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ∧
      IsMulCommutative (Multiplicative (ZMod q) × Multiplicative (ZMod 2 × ZMod 2)) ∧
      ¬IsMulCommutative (Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4)) ∧
      ¬IsMulCommutative (Multiplicative (ZMod q) ⋊[φ₂] Multiplicative (ZMod 2 × ZMod 2)) ∧
      ∀ z : ℤ, z ^ 2 ≡ -1 [ZMOD q] →
        ∀ φ₃ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod q)),
          (∀ x, φ₃ (Multiplicative.ofAdd 1) x = x ^ z) →
            Nat.card (Multiplicative (ZMod q) ⋊[φ₃] Multiplicative (ZMod 4)) = 4 * q ∧
              ¬IsMulCommutative (Multiplicative (ZMod q) ⋊[φ₃] Multiplicative (ZMod 4)) := by
  have hcard (A : Type) [Fintype A] : Nat.card (Multiplicative A) = Nat.card A := by
    simp [Nat.card_eq_fintype_card]
  have : Fact (2 < q) := ⟨by omega⟩
  have hCq : Nat.card (Multiplicative (ZMod q)) = q := by
    have : NeZero q := ⟨hq.ne_zero⟩
    rw [hcard, Nat.card_zmod]
  have hC4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by rw [hcard, Nat.card_zmod]
  have hV : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [hcard, Nat.card_prod, Nat.card_zmod]
  -- Inversion moves the generator `x = ofAdd 1` of `C_q`, since `q ≠ 2`.
  have hinv : (Multiplicative.ofAdd (1 : ZMod q))⁻¹ ≠ Multiplicative.ofAdd 1 := by
    rw [← ofAdd_neg, Ne, Multiplicative.ofAdd.apply_eq_iff_eq]
    exact ZMod.neg_one_ne_one
  -- In a commutative semidirect product the action is trivial.
  have hsemi {K : Type} [Group K] (φ : K →* MulAut (Multiplicative (ZMod q))) (k : K)
      (hk : φ k (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1) :
      ¬IsMulCommutative (Multiplicative (ZMod q) ⋊[φ] K) := by
    intro hc
    apply hk
    apply SemidirectProduct.inl_injective (φ := φ)
    rw [SemidirectProduct.inl_aut, hc.is_comm.comm (SemidirectProduct.inr k), mul_assoc,
      ← map_mul, mul_inv_cancel, map_one SemidirectProduct.inr, mul_one]
  refine ⟨by rw [Nat.card_prod, hCq, hC4, mul_comm], by rw [Nat.card_prod, hCq, hV, mul_comm],
    by rw [SemidirectProduct.card, hCq, hC4, mul_comm],
    by rw [SemidirectProduct.card, hCq, hV, mul_comm], inferInstance, inferInstance,
    hsemi φ₁ (Multiplicative.ofAdd 1) (by rw [hφ₁]; exact hinv),
    hsemi φ₂ (Multiplicative.ofAdd (1, 0)) (by rw [(hφ₂ _).1]; exact hinv),
    fun z hz φ₃ hφ₃ ↦ ⟨by rw [SemidirectProduct.card, hCq, hC4, mul_comm],
      hsemi φ₃ (Multiplicative.ofAdd 1) ?_⟩⟩
  -- `x ↦ x ^ z` fixes `x` only if `z ≡ 1`, and then `z ^ 2 ≡ 1`, not `-1`.
  rw [hφ₃, ← ofAdd_zsmul, Ne, Multiplicative.ofAdd.apply_eq_iff_eq, zsmul_one]
  intro h1
  have h := (ZMod.intCast_eq_intCast_iff _ _ q).2 hz
  push_cast at h
  rw [h1, one_pow] at h
  exact ZMod.neg_one_ne_one h.symm

end MathlibExt.GroupTheory.GroupsOfOrderFourQ
