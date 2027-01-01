/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CrossedProduct
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CyclicFactor
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimeRootAction

/-!
# The order of a cyclic action that moves a root of unity

Let `L` be a field of characteristic zero in the `n × n` matrices over a division ring, `n ≠ 0`. Let
a unit `u` act on `L` as an automorphism `σ` with `σ ^ p ^ (t + 1) = 1`, where `p` is a prime, and
let `u ^ p ^ (t + 1)` be the image of an element of order `p ^ s`. If `σ ^ p ^ t` moves some root of
unity in `L`, then `p ^ (t + 1) ≤ 8 * n * p ^ s` (`prime_orbit_bound`).

In that case `σ ^ p ^ t` moves a root of unity whose order is a prime or a power of `p`: consider a
moved root of unity of least order. The first case is `cyclic_factor_bound`, and `p_action_le` for
`u ^ 2` settles the second.
-/

noncomputable section
namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

variable {L E : Type} [Field L] [DivisionRing E] {p t n : ℕ}

private lemma prime_root_moved (hp : p.Prime) (τ : L ≃+* L) (hτ : τ ^ p = 1)
    (h : ∃ z : L, 0 < orderOf z ∧ τ z ≠ z) :
    (∃ q : ℕ, q.Prime ∧ ∃ z : L, orderOf z = q ∧ τ z ≠ z) ∨
    ∃ k : ℕ, ∃ z : L, orderOf z = p ^ k ∧ τ z ≠ z := by
  classical
  let P (n : ℕ) := ∃ z : L, orderOf z = n ∧ 0 < n ∧ τ z ≠ z
  obtain ⟨a, ha, hat⟩ := h
  have hex : ∃ n, P n := ⟨_, a, rfl, ha, hat⟩
  obtain ⟨z, hz, hn, hne⟩ := Nat.find_spec hex
  have hpos : 0 < orderOf z := hz.symm ▸ hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hne (map_zero _)
  have hh (q : ℕ) (hq : q.Prime) (hd : q ∣ orderOf z) : τ (z ^ q) = z ^ q := by
    have hsm := orderOf_pow_of_dvd hq.ne_zero hd
    have hlt : orderOf (z ^ q) < Nat.find hex := by
      rw [← hz, hsm]
      exact Nat.div_lt_self hpos hq.one_lt
    have hp' : 0 < orderOf (z ^ q) := by rw [hsm]; exact Nat.div_pos (Nat.le_of_dvd hpos hd) hq.pos
    exact not_not.mp fun h' => Nat.find_min hex hlt ⟨_, rfl, hp', h'⟩
  let r := τ z / z
  have hr : r ≠ 1 := fun h => hne ((div_eq_one_iff_eq hz0).mp h)
  have hord (q : ℕ) (hq : q.Prime) (hd : q ∣ orderOf z) : orderOf r = q := by
    have hd' : r ^ q = 1 := by
      rw [show r = τ z / z from rfl, div_pow, ← map_pow, hh q hq hd, div_self (pow_ne_zero _ hz0)]
    exact (hq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hd')).resolve_left
      (mt orderOf_eq_one_iff.mp hr)
  by_cases hfix : τ r = r
  · right
    have hpow (i : ℕ) : (τ ^ i) z = r ^ i * z := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ' τ, RingAut.mul_apply, ih, map_mul, map_pow, hfix, pow_succ, mul_assoc,
          show r * z = τ z from div_mul_cancel₀ _ hz0]
    have hrp : r ^ p = 1 := by
      apply mul_right_cancel₀ hz0
      rw [← hpow, hτ, one_mul]
      rfl
    have heq : orderOf r = p :=
      (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hrp)).resolve_left
        (mt orderOf_eq_one_iff.mp hr)
    exact ⟨_, z, Nat.eq_prime_pow_of_unique_prime_dvd hpos.ne'
      (fun {q} hq hd => (hord q hq hd).symm.trans heq), hne⟩
  · obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show orderOf z ≠ 1 from fun h =>
      hne (by rw [orderOf_eq_one_iff.mp h, map_one]))
    exact Or.inl ⟨q, hq, r, hord q hq hd, hfix⟩

-- If `σ ^ p ^ t` moves a root of unity, the order `p ^ (t + 1)` of `σ` is at most `8 * n * p ^ s`.
public theorem prime_orbit_bound [NeZero n] [CharZero L] (hp : p.Prime)
    (ι : L →+* Matrix (Fin n) (Fin n) E) (u : (Matrix (Fin n) (Fin n) E)ˣ) (σ : L ≃+* L)
    (ε : L) {s : ℕ}
    (hu : ∀ x, u.val * ι x = ι (σ x) * u.val) (hue : u.val ^ p ^ (t + 1) = ι ε)
    (hε : orderOf ε = p ^ s) (hσ : σ ^ p ^ (t + 1) = 1)
    (h : ∃ z : L, 0 < orderOf z ∧ (σ ^ p ^ t) z ≠ z) : p ^ (t + 1) ≤ 8 * n * p ^ s := by
  rcases prime_root_moved hp (σ ^ p ^ t) (by rw [← pow_mul, ← pow_succ, hσ]) h with
    ⟨q, hq, ξ, hξ, hm⟩ | ⟨k, ξ, hξ, hm⟩
  · exact cyclic_factor_bound hp hq ι u σ ξ ε hu hue hε hξ hσ (dvd_of_pow_fixed hp σ ξ hσ hm)
  have hfix : σ ε = ε := by
    apply ι.injective
    apply u.isUnit.mul_left_inj.mp
    rw [← hu, ← hue]
    exact (Commute.self_pow _ _).eq
  have hεk : ε ^ p ^ k = 1 := by
    by_cases hle : s ≤ k
    · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hε]; exact pow_dvd_pow _ hle)
    have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hprim : IsPrimitiveRoot ε (p ^ s) := hε ▸ IsPrimitiveRoot.orderOf _
    obtain ⟨i, _, hi⟩ := hprim.eq_pow_of_pow_eq_one (ξ := ξ)
      (orderOf_dvd_iff_pow_eq_one.mp (by rw [hξ]; exact pow_dvd_pow _ (le_of_not_ge hle)))
    have he (j : ℕ) : (σ ^ j) ε = ε := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', RingAut.mul_apply, ih, hfix]
    exact False.elim (hm (by rw [← hi, map_pow, he]))
  have hc (a : L) : u.val ^ 2 * ι a = ι ((σ ^ 2) a) * u.val ^ 2 :=
    pow_mul_eq ι σ u.val hu 2 a
  have hf := dvd_of_pow_fixed hp σ ξ hσ hm
  have hp0 : 0 < p ^ s := pow_pos hp.pos _
  have hn : 0 < n := NeZero.pos _
  have hnn : n ≤ n * p ^ s := Nat.le_mul_of_pos_right _ hp0
  by_cases h2 : p = 2
  · have hft (i : ℕ) (hi : ((σ ^ 2) ^ i) ξ = ξ) : p ^ t ∣ i := by
      rw [← pow_mul, ← h2] at hi
      have hdiv := hf _ hi
      rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos] at hdiv
      exact hdiv
    have he : (u.val ^ 2) ^ p ^ t = ι ε := by rw [← pow_mul, ← h2, ← pow_succ', hue]
    have hle := p_action_le hp ι σ ξ ε (u.val ^ 2) hξ hεk hft he hc
    rw [pow_succ, h2, mul_assoc]
    rw [h2] at hle hnn
    omega
  · have hft (i : ℕ) (hi : ((σ ^ 2) ^ i) ξ = ξ) : p ^ (t + 1) ∣ i := by
      rw [← pow_mul] at hi
      have hcop := hp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp
        Nat.prime_two).mp h2)
      exact (hcop.pow_left _).dvd_of_dvd_mul_left (hf _ hi)
    have he : (u.val ^ 2) ^ p ^ (t + 1) = ι (ε ^ 2) := by rw [pow_right_comm, hue, map_pow]
    have hle := p_action_le hp ι σ ξ (ε ^ 2) (u.val ^ 2) hξ (by rw [pow_right_comm, hεk, one_pow])
      hft he hc
    rw [mul_assoc]
    omega

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
