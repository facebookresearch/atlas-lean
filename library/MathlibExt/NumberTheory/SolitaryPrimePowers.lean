/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.GeomSum

/-!
# Prime powers are solitary

## References

* C. Defant, [*An extension of the abundancy index to certain quadratic rings*](https://arxiv.org/abs/1506.05416v1),
  §1, p. 2, final two listed properties of the classical abundancy index.
-/

namespace MetaMathlibExt

open Finset ArithmeticFunction

/-- **Strict increase of abundancy along proper divisibility.** If $0<m<n$ and $m$ divides
$n$, then the sum of the divisors divided by the number is strictly greater for $n$ than for $m$.

Source: C. Defant, [*An extension of the abundancy index to certain quadratic rings*](https://arxiv.org/abs/1506.05416v1),
§1, p. 2, final two listed properties of the classical abundancy index; stated there without
proof, the argument here is derived. -/
public theorem abundancy_lt_of_proper_dvd {m n : ℕ} (hm : 0 < m) (hlt : m < n) (hd : m ∣ n) :
    m.abundancyIndex < n.abundancyIndex := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 1 < k := by by_contra! h; interval_cases k <;> simp_all
  have hmn : m*k ≠ 0 := mul_ne_zero hm.ne' (by omega)
  let S := m.divisors.image (fun d ↦ d*k)
  have sub : S ⊆ (m*k).divisors.erase 1 := by
    rintro z hz; obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    have hp := Nat.pos_of_mem_divisors hd
    exact mem_erase.mpr ⟨(by nlinarith : d*k ≠ 1),Nat.mem_divisors.mpr
      ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) k,hmn⟩⟩
  have hmap : ∑ d ∈ S, d = (∑ d ∈ m.divisors, d)*k := by
    dsimp [S]; rw [sum_image, sum_mul]
    exact (mul_left_injective₀ (by omega : k ≠ 0)).injOn
  have htot := sum_erase_add (m*k).divisors id (Nat.one_mem_divisors.mpr hmn)
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ ↦ x) sub (by intros; omega)
  simp only [id_eq] at htot; rw [hmap] at hsum
  rw [Nat.abundancyIndex,Nat.abundancyIndex,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show (∑ d ∈ m.divisors, d)*(m*k) < (∑ d ∈ (m*k).divisors, d)*m by
    calc
      _ = ((∑ d ∈ m.divisors, d)*k)*m := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hm)

/-- **Prime powers are solitary.** For every prime $p$ and exponent $k\ge0$, a positive
integer $n$ has the same abundancy index as $p^k$ if and only if $n=p^k$.

Source: C. Defant, [*An extension of the abundancy index to certain quadratic rings*](https://arxiv.org/abs/1506.05416v1),
§1, p. 2, final two listed properties of the classical abundancy index; stated there without
proof, the argument here is derived. -/
public theorem prime_pow_abundancy_eq_iff {p n : ℕ} (hp : p.Prime) (k : ℕ) (hn : 0 < n) :
    n.abundancyIndex = (p^k).abundancyIndex ↔ n = p^k := by
  refine ⟨fun h ↦ ?_,fun h ↦ h ▸ rfl⟩
  have hpk := pow_pos hp.pos k
  have eqn : sigma 1 n * p^k = sigma 1 (p^k) * n := by
    rw [Nat.abundancyIndex,Nat.abundancyIndex, ← sigma_one_apply, ← sigma_one_apply,
      div_eq_div_iff (by positivity) (by positivity)] at h
    exact_mod_cast h
  have hc : p.Coprime (sigma 1 (p^k)) := by
    rw [hp.coprime_iff_not_dvd, sigma_one_apply_prime_pow hp, geom_sum_succ,
      Nat.dvd_add_right (dvd_mul_right _ _)]
    exact hp.not_dvd_one
  have hd : p^k ∣ n := (hc.pow_left k).dvd_of_dvd_mul_left (eqn ▸ dvd_mul_left _ _)
  by_contra he
  exact (abundancy_lt_of_proper_dvd hpk (lt_of_le_of_ne (Nat.le_of_dvd hn hd) (Ne.symm he)) hd).ne
    h.symm

end MetaMathlibExt
