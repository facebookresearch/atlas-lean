/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.ErdosGrahamCovering
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.Order.BigOperators.ProdDivSubOne
import MathlibExt.Data.Int.CardIntervalMod

/-!
# No covering system of divisor form for a non-intersecting integer

The main result is `not_covering_of_nonintersecting`: if an integer admits a
congruence set of divisor form whose distinct classes overlap only at coprime
moduli, then no congruence set of divisor form covers the integers. This is
Theorem 3.2 of Adenwalla's paper on a question of Erdős and Graham, proved
following the paper through its Lemma 3.1, the reciprocal-sum estimate of its
Proposition 2.3, the covering estimate of its Lemma 2.2, and a direct count
for the remaining case of twice a prime power.

Lemma 3.1 is `card_primeFactors_div_minFac_lt`: if `n > 1` is non-intersecting
and `p` is its smallest prime factor, then `n / p` has fewer than `p` distinct
prime factors.

## References

* Sarosh Adenwalla, *A Question of Erdős and Graham on Covering Systems*,
  INTEGERS 26 (2026), Article A52, pp. 1–10, Section 1, Lemma 3.1, Theorem 3.2,
  and the non-intersection argument in Proposition 4.1 (p. 7).
  https://math.colgate.edu/~integers/aa52/aa52.pdf
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosGrahamCoveringWanted

/-- `a` gives a CD congruence set of `n`: the classes
`a d (mod d)` for the divisors `d > 1` of `n`, where
two distinct classes overlap (share an integer) only
if their moduli are coprime.

Source: Sarosh Adenwalla, "A Question of Erdős and
Graham on Covering Systems", INTEGERS 26 (2026),
Article A52, Section 1 (CD congruence set of `n`). -/
def IsCDCongruenceSetOf (n : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ d ∈ n.divisors, ∀ d' ∈ n.divisors, 1 < d → 1 < d' → d ≠ d' →
    (∃ x : ℤ, x ≡ a d [ZMOD (d : ℤ)] ∧ x ≡ a d' [ZMOD (d' : ℤ)]) →
      Nat.Coprime d d'

/-- `n` is non-intersecting if it has a CD congruence
set.

Source: Sarosh Adenwalla, "A Question of Erdős and
Graham on Covering Systems", INTEGERS 26 (2026),
Article A52, Section 1. -/
def IsNonIntersecting (n : ℕ) : Prop :=
  ∃ a : ℕ → ℤ, IsCDCongruenceSetOf n a

/-- Characteristic example: a prime is
non-intersecting (its only divisor `d > 1` is itself).

Source: Sarosh Adenwalla, "A Question of Erdős and
Graham on Covering Systems", INTEGERS 26 (2026),
Article A52, Section 1. -/
theorem isNonIntersecting_of_prime {p : ℕ} (hp : p.Prime) :
    IsNonIntersecting p := by
  refine ⟨fun _ => 0, fun d hd d' hd' h1 h1' hne _ => ?_⟩
  rw [Nat.Prime.divisors hp, Finset.mem_insert, Finset.mem_singleton] at hd hd'
  omega

private theorem lower_power_not_congruent {p i j : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hij : i < j) {x : ℤ} (hx : x ≡ (p : ℤ) ^ (i - 1) [ZMOD (p : ℤ) ^ i])
    (hy : x ≡ (p : ℤ) ^ (j - 1) [ZMOD (p : ℤ) ^ j]) : False := by
  have hz : (p : ℤ) ^ (j - 1) ≡ 0 [ZMOD (p : ℤ) ^ i] :=
    Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  have h := hx.symm.trans ((hy.of_dvd (pow_dvd_pow _ hij.le)).trans hz)
  have hd : p ^ i ∣ p ^ (i - 1) := by exact_mod_cast Int.modEq_zero_iff_dvd.mp h
  exact (pow_lt_pow_right₀ hp.one_lt (by omega : i - 1 < i)).not_ge
    (Nat.le_of_dvd (pow_pos hp.pos _) hd)

/-- **Prime powers are non-intersecting.** For prime `p` and any `k : ℕ`, `p ^ k` is
non-intersecting. The proof uses the disjoint classes `p ^ (i - 1)` modulo `p ^ i` for
`1 ≤ i ≤ k`; when `k = 0` there are no such classes. -/
theorem isNonIntersecting_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsNonIntersecting (p ^ k) := by
  let a : ℕ → ℤ := fun d => (d / p : ℕ)
  have hres (i : ℕ) (hi : 0 < i) : a (p ^ i) = (p : ℤ) ^ (i - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    change ((p ^ (j + 1) / p : ℕ) : ℤ) = (p : ℤ) ^ j
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos, Nat.cast_pow]
  refine ⟨a, fun d hd e he hd₁ he₁ hne ⟨x, hx, hy⟩ => False.elim ?_⟩
  obtain ⟨i, _, rfl⟩ := (Nat.mem_divisors_prime_pow hp k).mp hd
  obtain ⟨j, _, rfl⟩ := (Nat.mem_divisors_prime_pow hp k).mp he
  have hi : 0 < i := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd₁
  have hj : 0 < j := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he₁
  rw [hres i hi, Nat.cast_pow] at hx
  rw [hres j hj, Nat.cast_pow] at hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact lower_power_not_congruent hp hi h hx hy
  · exact hne rfl
  · exact lower_power_not_congruent hp hj h hy hx

/-- A finite geometric sum with ratio `1 / p`, for a natural number `p ≥ 2`, is less than
`p / (p - 1)`. -/
private theorem geom_sum_inv_lt {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (1 : ℚ) / (p : ℚ) ^ j < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := one_pos.trans hp1
  simp_rw [one_div, ← inv_pow]
  rw [lt_div_iff₀ (sub_pos.mpr hp1)]
  calc (∑ j ∈ Finset.range (k + 1), (p : ℚ)⁻¹ ^ j) * ((p : ℚ) - 1)
      = p * ((∑ j ∈ Finset.range (k + 1), (p : ℚ)⁻¹ ^ j) * (1 - (p : ℚ)⁻¹)) := by field_simp
    _ = p * (1 - (p : ℚ)⁻¹ ^ (k + 1)) := by rw [geom_sum_mul_neg]
    _ < p := mul_lt_of_lt_one_right hp0 (sub_lt_self _ (by positivity))

/-- The Chinese remainder theorem for integers: two congruences that agree
modulo the greatest common divisor of their moduli have a common solution. -/
private theorem exists_int_modEq_of_modEq_gcd {m n : ℕ} {A B : ℤ}
    (h : A ≡ B [ZMOD (Nat.gcd m n : ℤ)]) :
    ∃ x : ℤ, x ≡ A [ZMOD (m : ℤ)] ∧ x ≡ B [ZMOD (n : ℤ)] := by
  obtain ⟨k, hk⟩ := h.dvd
  rw [Nat.gcd_eq_gcd_ab] at hk
  refine ⟨A + m * (m.gcdA n * k), Int.modEq_iff_dvd.mpr ⟨-(m.gcdA n * k), by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨m.gcdB n * k, by linear_combination hk⟩⟩

/-- **CD congruence sets via residues modulo the gcd.** An assignment is a CD congruence set
of `n` exactly when the residues assigned to distinct nontrivial divisors that are not coprime
disagree modulo their greatest common divisor. -/
theorem isCDCongruenceSetOf_iff_not_modEq_gcd {n : ℕ} {a : ℕ → ℤ} :
    IsCDCongruenceSetOf n a ↔
      ∀ ⦃d e⦄, d ∈ n.divisors → e ∈ n.divisors → 1 < d → 1 < e → d ≠ e →
        ¬ Nat.Coprime d e → ¬ a d ≡ a e [ZMOD (d.gcd e : ℤ)] := by
  constructor
  · intro ha d e hd he hd₁ he₁ hne hcop hmod
    exact hcop (ha d hd e he hd₁ he₁ hne (exists_int_modEq_of_modEq_gcd hmod))
  · intro h d hd e he hd₁ he₁ hne
    rintro ⟨x, hxd, hxe⟩
    by_contra hcop
    apply h hd he hd₁ he₁ hne hcop
    exact (hxd.of_dvd (by exact_mod_cast Nat.gcd_dvd_left d e)).symm.trans
      (hxe.of_dvd (by exact_mod_cast Nat.gcd_dvd_right d e))

/-- **Lemma 3.1**: if `n > 1` is non-intersecting and
`p` is the smallest prime dividing `n`, then `n / p`
has fewer than `p` distinct prime divisors.

Source: Sarosh Adenwalla, "A Question of Erdős and
Graham on Covering Systems", INTEGERS 26 (2026),
Article A52, Lemma 3.1 (`integers-2026-A52-lem-3-1`). -/
theorem card_primeFactors_div_minFac_lt (n : ℕ) (hn : 1 < n)
    (h : IsNonIntersecting n) :
    (n / n.minFac).primeFactors.card < n.minFac := by
  obtain ⟨a, ha⟩ := h
  rw [isCDCongruenceSetOf_iff_not_modEq_gcd] at ha
  by_contra! hcon
  have hp : n.minFac.Prime := Nat.minFac_prime hn.ne'
  have : NeZero n.minFac := ⟨hp.ne_zero⟩
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  -- The cofactors `1` and the primes dividing `n / p` outnumber the residues modulo `p`.
  have hone : 1 ∉ (n / n.minFac).primeFactors := fun h1 =>
    Nat.not_prime_one (Nat.prime_of_mem_primeFactors h1)
  have hlt : (Finset.univ : Finset (ZMod n.minFac)).card <
      (insert 1 (n / n.minFac).primeFactors).card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_insert_of_notMem hone]
    omega
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun x => (a (n.minFac * x) : ZMod n.minFac)) fun _ _ => Finset.mem_univ _
  have hmem : ∀ z ∈ insert 1 (n / n.minFac).primeFactors,
      n.minFac * z ∈ n.divisors ∧ 1 < n.minFac * z := by
    intro z hz
    have hz' : 0 < z ∧ z ∣ n / n.minFac := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨one_pos, one_dvd _⟩
      · exact ⟨Nat.pos_of_mem_primeFactors hz, Nat.dvd_of_mem_primeFactors hz⟩
    exact ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hpdvd).mp hz'.2, by omega⟩,
      hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hz'.1)⟩
  have hcop : Nat.Coprime x y := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.coprime_one_left y
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Nat.coprime_one_right x
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
      (Nat.prime_of_mem_primeFactors hy)).mpr hxy
  have hgcd : (n.minFac * x).gcd (n.minFac * y) = n.minFac := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  refine ha (hmem x hx).1 (hmem y hy).1 (hmem x hx).2 (hmem y hy).2
    (fun h => hxy (Nat.eq_of_mul_eq_mul_left hp.pos h)) ?_ ?_
  · rw [Nat.coprime_iff_gcd_eq_one, hgcd]
    exact hp.ne_one
  · rw [hgcd]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp heq

/-- At most `N / d` naturals below `N` lie in a given residue class modulo
`d`, when `0 < d` and `d ∣ N`. -/
private theorem card_filter_range_modEq_le {d N : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    (v : ℤ) :
    ((Finset.range N).filter fun x : ℕ => (x : ℤ) ≡ v [ZMOD (d : ℤ)]).card ≤ N / d := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_intModEq_card hd, Nat.mod_eq_zero_of_dvd hdN,
    Nat.cast_zero, ite_eq_right (Int.emod_nonneg _ (by exact_mod_cast hd.ne')).not_gt, add_zero]

/-- Twice a partial geometric sum is less than the next power, for ratio
at least `3`. -/
private theorem two_mul_sum_pow_lt {q : ℕ} (hq : 3 ≤ q) (α : ℕ) :
    2 * ∑ j ∈ Finset.range α, q ^ j < q ^ α := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans (Nat.le_of_succ_le hq))
  rw [← geom_sum_mul_add, mul_comm, Nat.lt_add_one_iff]
  exact Nat.mul_le_mul_left _ (Nat.le_of_succ_le_succ hq)

/-- No congruence set of divisor form covers the integers when the integer
is twice a power of an odd prime (the exponent may be zero): projecting to
residues modulo `q ^ α`, each residue class modulo a divisor other than `2`
becomes a class modulo a positive power of `q`, at most two for each power,
and their total size is less than `q ^ α`. -/
private theorem not_covering_of_two_mul_prime_pow {q α : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (b : ℕ → ℤ)
    (hcov : Int.IsCoveringSystem
      (((2 * q ^ α).divisors.filter (fun d => 1 < d)).image (fun d => (b d, d)))) :
    False := by
  have hq3 : 3 ≤ q := by
    have h2 := hq.two_le
    omega
  have h2M : ¬ (2 : ℕ) ∣ q ^ α := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow h)).symm
  -- The residues modulo `q ^ α` that lie in the class of `r` modulo `q ^ (j + 1)`.
  let C (r : ℤ) (j : ℕ) : Finset ℕ :=
    (Finset.range (q ^ α)).filter fun y : ℕ => (y : ℤ) ≡ r [ZMOD ((q ^ (j + 1) : ℕ) : ℤ)]
  have hC (r : ℤ) {j : ℕ} (hj : j ∈ Finset.range α) : (C r j).card ≤ q ^ (α - 1 - j) := by
    have hjα : j + 1 ≤ α := Finset.mem_range.mp hj
    refine (card_filter_range_modEq_le (pow_pos hq.pos _) (pow_dvd_pow q hjα) r).trans_eq ?_
    rw [Nat.pow_div hjα hq.pos, Nat.sub_sub, add_comm 1 j]
  have range_subset_projected_classes : Finset.range (q ^ α) ⊆
      (Finset.range α).biUnion fun j => C (b (q ^ (j + 1))) j ∪ C (b (2 * q ^ (j + 1))) j := by
    intro y hy
    obtain ⟨z, hzM, hz2⟩ : ∃ z : ℤ, z ≡ (y : ℤ) [ZMOD ((q ^ α : ℕ) : ℤ)] ∧
        ¬ z ≡ b 2 [ZMOD (2 : ℤ)] := by
      by_cases hpar : (y : ℤ) ≡ b 2 [ZMOD (2 : ℤ)]
      · refine ⟨(y : ℤ) + ((q ^ α : ℕ) : ℤ), Int.add_modEq_right, fun hz => h2M ?_⟩
        exact_mod_cast Int.add_modEq_left_iff.mp (hz.trans hpar.symm)
      · exact ⟨y, Int.ModEq.refl _, hpar⟩
    obtain ⟨c, hc, hcz⟩ := hcov z
    obtain ⟨d, hdD, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_filter, Nat.mem_divisors] at hdD
    obtain ⟨⟨hddiv, _⟩, hd1⟩ := hdD
    have hd2 : d ≠ 2 := by
      rintro rfl
      exact hz2 hcz
    obtain ⟨u, v, hu, hv, hd⟩ := exists_dvd_and_dvd_of_dvd_mul hddiv
    obtain ⟨i, hiα, rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    have hdi : d = q ^ i ∨ d = 2 * q ^ i := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hu with rfl | rfl <;> simp [hd]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
      rintro rfl
      rw [pow_zero, mul_one] at hdi
      omega)
    have hyb : y ∈ C (b d) j := Finset.mem_filter.mpr ⟨hy,
      (hzM.of_dvd (by exact_mod_cast pow_dvd_pow q hiα)).symm.trans
        (hcz.of_dvd (by exact_mod_cast hd ▸ dvd_mul_left _ u))⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hiα, Finset.mem_union.mpr ?_⟩
    rcases hdi with h | h
    · exact Or.inl (h ▸ hyb)
    · exact Or.inr (h ▸ hyb)
  refine lt_irrefl (q ^ α) ?_
  calc q ^ α = (Finset.range (q ^ α)).card := (Finset.card_range _).symm
    _ ≤ _ := Finset.card_le_card range_subset_projected_classes
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range α, 2 * q ^ (α - 1 - j) := Finset.sum_le_sum fun j hj =>
        (Finset.card_union_le _ _).trans ((add_le_add (hC _ hj) (hC _ hj)).trans_eq
          (two_mul _).symm)
    _ = 2 * ∑ j ∈ Finset.range α, q ^ j := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun j => q ^ j)]
    _ < q ^ α := two_mul_sum_pow_lt hq3 α

/-- For a nonzero `n` with a prime factor `p`, the prime factors of `n` are `p` and
the prime factors of `n / p`. -/
private theorem primeFactors_eq_insert_div {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hpn : p ∣ n) : n.primeFactors = insert p (n / p).primeFactors := by
  obtain ⟨m, rfl⟩ := hpn
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.primeFactors_mul hp.ne_zero (right_ne_zero_of_mul hn),
    hp.primeFactors, Finset.insert_eq]

/-- If the smallest prime factor of `n > 1` does not divide `n` twice, then the
prime factors of `n / n.minFac` are the prime factors of `n` other than the
smallest one. -/
private theorem primeFactors_div_of_not_sq_dvd {n : ℕ} (hn : 1 < n)
    (h2 : ¬ n.minFac ^ 2 ∣ n) :
    (n / n.minFac).primeFactors = n.primeFactors.erase n.minFac := by
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  rw [primeFactors_eq_insert_div (by omega) (Nat.minFac_prime hn.ne') hpdvd,
    Finset.erase_insert]
  intro h
  rw [pow_two, ← Nat.dvd_div_iff_mul_dvd hpdvd] at h2
  exact h2 (Nat.dvd_of_mem_primeFactors h)

/-- If the smallest prime factor of `n > 1` divides `n` twice, then dividing
by it does not change the set of prime factors. -/
private theorem primeFactors_div_of_sq_dvd {n : ℕ} (hn : 1 < n)
    (h2 : n.minFac ^ 2 ∣ n) :
    (n / n.minFac).primeFactors = n.primeFactors := by
  have hp : n.minFac.Prime := Nat.minFac_prime hn.ne'
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  rw [pow_two, ← Nat.dvd_div_iff_mul_dvd hpdvd] at h2
  rw [primeFactors_eq_insert_div (by omega) hp hpdvd, Finset.insert_eq_of_mem]
  exact Nat.mem_primeFactors.mpr ⟨hp, h2, (Nat.div_pos (Nat.minFac_le (by omega)) hp.pos).ne'⟩

/-- **Lemma 2.2** in divisor form: if the residue classes of divisor form
cover the integers, then the sum of the reciprocals of the divisors
greater than `1` is at least `1`. -/
private theorem one_le_sum_inv_divisors_of_covering {n : ℕ} (b : ℕ → ℤ)
    (hcov : Int.IsCoveringSystem
      ((n.divisors.filter (fun d => 1 < d)).image (fun d => (b d, d)))) :
    (1 : ℚ) ≤ ∑ d ∈ n.divisors.filter (fun d => 1 < d), (1 : ℚ) / d := by
  set S := n.divisors.filter (fun d => 1 < d)
  have hle := one_le_sum_inv_moduli (S.orderEmbOfFin rfl) (fun i => b (S.orderEmbOfFin rfl i))
    (fun i => Nat.pos_of_mem_divisors (Finset.mem_of_mem_filter _ (S.orderEmbOfFin_mem rfl i))) (by
      rw [Int.indexedCoveringClasses_isCoveringSystem_iff]
      intro z
      obtain ⟨c, hc, hcz⟩ := hcov z
      obtain ⟨d, hdD, rfl⟩ := Finset.mem_image.mp hc
      rw [← Finset.mem_coe, ← S.range_orderEmbOfFin rfl] at hdD
      obtain ⟨i, rfl⟩ := hdD
      exact ⟨i, hcz⟩)
  conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl, Finset.sum_map]
  exact hle

/-- Let `n > 1` have smallest prime factor `p`, and suppose `n / p` has fewer
than `p` distinct prime factors, as Lemma 3.1 gives for a non-intersecting `n`.
Then the reciprocal sum over the divisors of `n` is less than `2`, except in the
case where `p` is `2` and does not divide `n` twice, which is handled separately.
The proof is the paper's Theorem 3.2, Cases 1a and 2: the divisor sum factors
into geometric sums, each less than `q / (q - 1)`, and the product of the
`q / (q - 1)` over the prime factors `q ≠ p` telescopes. The factor at `p` is
`1 + 1 / p` when `p` divides `n` only once. -/
private theorem sum_inv_divisors_lt_two {n : ℕ} (hn : 1 < n)
    (hcard : (n / n.minFac).primeFactors.card < n.minFac)
    (hcase : n.minFac ^ 2 ∣ n ∨ (n.minFac ≠ 2 ∧ ¬ n.minFac ^ 2 ∣ n)) :
    ∑ d ∈ n.divisors, (1 : ℚ) / d < 2 := by
  have hn0 : n ≠ 0 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime hn.ne'
  have hpP : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn0⟩
  have hsum_eq := add_left_cancel (sum_inv_divisors_one_lt_eq n (by omega)).2
  rw [← Finset.mul_prod_erase _ _ hpP] at hsum_eq
  have hcardE := Finset.card_erase_add_one hpP
  have hp2 : (2 : ℚ) ≤ n.minFac := by exact_mod_cast hp.two_le
  have hEprime : ∀ q ∈ n.primeFactors.erase n.minFac, q.Prime ∧ n.minFac + 1 ≤ q := by
    intro q hq
    obtain ⟨hqne, hqmem⟩ := Finset.mem_erase.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqmem
    exact ⟨hqp, (Nat.minFac_le_of_dvd hqp.two_le (Nat.dvd_of_mem_primeFactors hqmem)).lt_of_ne
      hqne.symm⟩
  have hgeom_pos {q : ℕ} (hq : q.Prime) :
      0 < ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j := by
    have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
    exact Finset.sum_pos (fun j _ => by positivity) Finset.nonempty_range_add_one
  have hprod_pos : 0 < ∏ q ∈ n.primeFactors.erase n.minFac,
      ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j :=
    Finset.prod_pos fun q hq => hgeom_pos (hEprime q hq).1
  rw [hsum_eq]
  rcases hcase with hsq | ⟨hpne, hnsq⟩
  · -- The smallest prime factor occurs at least twice.
    rw [primeFactors_div_of_sq_dvd hn hsq] at hcard
    have hcardQ : ((n.primeFactors.erase n.minFac).card : ℚ) + 2 ≤ n.minFac := by
      exact_mod_cast (by omega : (n.primeFactors.erase n.minFac).card + 2 ≤ n.minFac)
    have hbound := (Finset.prod_le_prod₀ (fun q hq => (hgeom_pos (hEprime q hq).1).le)
      fun q hq => (geom_sum_inv_lt (hEprime q hq).1.two_le (n.factorization q)).le).trans
      (Finset.prod_natCast_div_natCast_sub_one_le (K := ℚ) _ _ hp.one_le
        fun q hq => (hEprime q hq).2)
    have hlt := geom_sum_inv_lt hp.two_le (n.factorization n.minFac)
    refine (mul_lt_mul hlt hbound hprod_pos ((hgeom_pos hp).trans hlt).le).trans_le ?_
    have hpm1 : (0 : ℚ) < n.minFac - 1 := by linarith
    rw [mul_comm, div_mul_div_cancel₀ (by positivity), div_le_iff₀ hpm1, Nat.cast_add]
    linarith
  · -- The smallest prime factor occurs once, and is odd.
    rw [primeFactors_div_of_not_sq_dvd hn hnsq] at hcard
    have hcardQ : ((n.primeFactors.erase n.minFac).card : ℚ) + 1 ≤ n.minFac := by
      exact_mod_cast hcard
    have hfacp : n.factorization n.minFac = 1 := by
      have hge := (hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
      have hlt := mt (hp.pow_dvd_iff_le_factorization hn0).mpr hnsq
      omega
    have hgeomp : (∑ j ∈ Finset.range (n.factorization n.minFac + 1),
          (1 : ℚ) / (n.minFac : ℚ) ^ j) = 1 + 1 / (n.minFac : ℚ) := by
      simp [hfacp, Finset.sum_range_succ]
    have hqge : ∀ q ∈ n.primeFactors.erase n.minFac, n.minFac + 1 + 1 ≤ q := by
      intro q hq
      obtain ⟨hqp, hlt⟩ := hEprime q hq
      obtain ⟨r, hr⟩ := hp.odd_of_ne_two hpne
      obtain ⟨s, hs⟩ := hqp.odd_of_ne_two (by have := hp.two_le; omega)
      omega
    rw [hgeomp]
    rcases (n.primeFactors.erase n.minFac).eq_empty_or_nonempty with hempty | hne
    · rw [hempty, Finset.prod_empty, mul_one]
      have hlt1 : (1 : ℚ) / (n.minFac : ℚ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    · have hbound := (Finset.prod_lt_prod_of_nonempty₀
        (fun q hq => hgeom_pos (hEprime q hq).1)
        (fun q hq => geom_sum_inv_lt (hEprime q hq).1.two_le (n.factorization q)) hne).trans_le
        (Finset.prod_natCast_div_natCast_sub_one_le (K := ℚ) _ _ (Nat.le_add_left 1 _) hqge)
      refine (mul_lt_mul_of_pos_left hbound (by positivity)).trans_le ?_
      rw [one_add_div (by positivity), Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_comm,
        div_mul_div_cancel₀ (by positivity), div_le_iff₀ (by positivity)]
      linarith

/-- The remaining case of Theorem 3.2: for `n > 1`, the smallest prime factor is `2`,
it occurs once, and `n / 2` has at most one prime factor (as Lemma 3.1 gives). Then
`n` is twice a power of an odd prime, with exponent zero when `n = 2`, and admits no
covering system of divisor form. -/
private theorem not_covering_of_minFac_two {n : ℕ} (hn : 1 < n)
    (hp2 : n.minFac = 2) (hsq : ¬ n.minFac ^ 2 ∣ n)
    (hcard : (n / n.minFac).primeFactors.card < n.minFac) (b : ℕ → ℤ)
    (hcov : Int.IsCoveringSystem
      ((n.divisors.filter (fun d => 1 < d)).image (fun d => (b d, d)))) : False := by
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  rw [hp2] at hpdvd hsq hcard
  obtain ⟨m, rfl⟩ := hpdvd
  rw [Nat.mul_div_cancel_left _ two_pos] at hcard
  rw [pow_two, Nat.mul_dvd_mul_iff_left two_pos] at hsq
  obtain ⟨q, k, hq, hq2, rfl⟩ : ∃ q k : ℕ, q.Prime ∧ q ≠ 2 ∧ m = q ^ k := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hcard with h0 | h1
    · have h : m = 0 ∨ m = 1 := by simpa using h0
      exact ⟨3, 0, Nat.prime_three, by norm_num, by omega⟩
    · obtain ⟨q, k, hq, hk, rfl⟩ :=
        (isPrimePow_nat_iff _).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr h1)
      exact ⟨q, k, hq, fun h => hsq (h ▸ dvd_pow_self q hk.ne'), rfl⟩
  exact not_covering_of_two_mul_prime_pow hq hq2 b hcov

/-- **Theorem 3.2**: there does not exist any `n` such
that a congruence set of the form
`{a_d (mod d) : d ∣ n, d > 1}`, where `a_d (mod d)` and
`a_{d'} (mod d')` overlap only if `gcd d d' = 1`, is a
covering set. In the paper's terminology: a
non-intersecting integer (one admitting a congruence
set of divisor form whose distinct classes overlap
only at coprime moduli) admits no covering congruence
set of divisor form at all; the two witnesses are
quantified independently below.

Source: Sarosh Adenwalla, "A Question of Erdős and
Graham on Covering Systems", Theorem 3.2. -/
theorem not_covering_of_nonintersecting (n : ℕ)
    (hnonint : ∃ a : ℕ → ℤ,
      ∀ d d' : ℕ, d ∣ n → d' ∣ n → 1 < d → 1 < d' →
        d ≠ d' →
          (∃ x : ℤ, x ≡ a d [ZMOD (d : ℤ)] ∧
            x ≡ a d' [ZMOD (d' : ℤ)]) →
          Nat.Coprime d d') :
    ¬ ∃ b : ℕ → ℤ, Int.IsCoveringSystem
        ((n.divisors.filter (fun d => 1 < d)).image
          (fun d => (b d, d))) := by
  rintro ⟨b, hcov⟩
  by_cases hn1 : 1 < n
  · obtain ⟨a, ha⟩ := hnonint
    have hcard := card_primeFactors_div_minFac_lt n hn1 ⟨a, by
      intro d hd d' hd'
      exact ha d d' (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd')⟩
    by_cases hcase : n.minFac = 2 ∧ ¬ n.minFac ^ 2 ∣ n
    · exact not_covering_of_minFac_two hn1 hcase.1 hcase.2 hcard b hcov
    · have hsum2 := sum_inv_divisors_lt_two hn1 hcard (by tauto)
      have hge := one_le_sum_inv_divisors_of_covering b hcov
      have hsum := (sum_inv_divisors_one_lt_eq n (by omega)).1
      linarith
  · obtain ⟨c, hc, -⟩ := hcov 0
    rw [Finset.mem_image] at hc
    obtain ⟨d, hd, -⟩ := hc
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, hn0⟩, hd1⟩ := hd
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    omega

end MathlibExt.NumberTheory.ErdosGrahamCoveringWanted
