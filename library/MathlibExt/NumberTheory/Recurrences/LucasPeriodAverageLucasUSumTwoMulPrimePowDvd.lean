/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Prime-power divisibility of Lucas sums

Let $U$ be the Lucas sequence with integer parameters $P$ and $Q \ne 0$, let $\ell$ be a prime and
let $e \ge 1$ with $\ell^e \mid P$, $\ell^{e+1} \nmid P$ and $Q \equiv -1 \pmod{\ell^{e+1}}$. Then
$P - Q - 1$ is divisible by $\ell^e$ and not by $\ell^{e+1}$, and $\ell^i$ divides
$U_1 + \cdots + U_{2m\ell^i}$ for all $m, i \ge 0$. Křížek and Somer state this for an odd prime
$\ell$, a nondegenerate pair $(P, Q)$ with $P \ne 0$ and $P - Q - 1 \ne 0$, and $m, i \ge 1$
(Lemma 2.1).

## Implementation notes

The $n$-th power of the companion matrix $M$ of the recurrence has first column
$(U_{n+1}, U_n)$. The hypotheses give $M^2 \equiv 1 \pmod{\ell^e}$, and the $\ell$-th power of an
integer matrix congruent to $1$ modulo $\ell^k$, with $k \ge 1$, is congruent to $1$ modulo
$\ell^{k+1}$. Hence $U_{2m\ell^i} \equiv 0$ and $U_{2m\ell^i + 1} \equiv 1 \pmod{\ell^{e+i}}$,
and the sum formula $(P - Q - 1)(U_1 + \cdots + U_n) = U_{n+1} - 1 - Q U_n$ gives the
divisibility. Neither step uses nondegeneracy or the oddness of $\ell$. The source argues instead
with the period of $U$ modulo $\ell^{e+i}$.

## References

* [M. Křížek and L. Somer, *Period Lengths Modulo n and Average of Terms of Second Order Linear
  Recurrences* (Lemma 2.1, p. 21)][krizek2024periodlengths]
-/

namespace MetaMathlibExt

@[expose] public section

-- The companion matrix of the recurrence `U (n + 2) = P * U (n + 1) - Q * U n`.
private def lucasCompanion (params : LucasSequenceParams) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![params.p, -params.q; 1, 0]

private theorem lucasCompanion_pow_apply (params : LucasSequenceParams) (n : ℕ) :
    (lucasCompanion params ^ n) 0 0 = lucasU params (n + 1) ∧
      (lucasCompanion params ^ n) 1 0 = lucasU params n := by
  induction n with
  | zero => simp [lucasU_one, lucasU_zero]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, ih.1,
      ih.2, lucasU_add_two]
    simp [lucasCompanion, sub_eq_add_neg]

-- Reduction of integer matrices modulo `c`. This helper and the next two are adapted, for
-- `2 × 2` matrices, from the private `reduceMatrix`, `reduceMatrix_eq_iff` and
-- `reduceMatrix_pow_eq_one_lift` of `LucasPeriodAverageThree.lean`.
private abbrev reduceMod (c : ℕ) : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod c) :=
  (Int.castRingHom (ZMod c)).mapMatrix

private theorem reduceMod_eq_iff {c : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℤ} :
    reduceMod c A = reduceMod c B ↔ ∀ i j, (c : ℤ) ∣ (A - B) i j := by
  constructor
  · intro h i j
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c).mp
      (congrArg (fun C : Matrix (Fin 2) (Fin 2) (ZMod c) => C i j) h.symm)
  · intro h
    ext i j
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c).mpr (h i j)).symm

-- An `ℓ`-th power gains one factor `ℓ`: modulo `ℓ` every term of the geometric sum is `1`.
private theorem reduceMod_pow_eq_one_lift {ℓ k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : reduceMod (ℓ ^ k) A = 1) : reduceMod (ℓ ^ (k + 1)) (A ^ ℓ) = 1 := by
  have hAm : ∀ i j, ((ℓ ^ k : ℕ) : ℤ) ∣ (A - 1) i j :=
    reduceMod_eq_iff.mp (hA.trans (map_one _).symm)
  have hAℓ : reduceMod ℓ A = 1 := by
    rw [← map_one (reduceMod ℓ), reduceMod_eq_iff]
    exact fun i j => (Int.natCast_dvd_natCast.mpr (dvd_pow_self ℓ (by omega))).trans (hAm i j)
  let G := ∑ t ∈ Finset.range ℓ, A ^ t
  have hG : reduceMod ℓ G = 0 := by
    simp only [G, map_sum, map_pow, hAℓ, one_pow, Finset.sum_const, Finset.card_range]
    ext i j
    change ℓ • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) i j = 0
    simp [nsmul_eq_mul]
  have hGℓ : ∀ i j, (ℓ : ℤ) ∣ G i j := by
    simpa only [map_zero, sub_zero] using reduceMod_eq_iff.mp (hG.trans (map_zero _).symm)
  rw [← map_one (reduceMod (ℓ ^ (k + 1))), reduceMod_eq_iff]
  intro i j
  rw [← mul_geom_sum, pow_succ, Nat.cast_mul, Matrix.mul_apply]
  exact Finset.dvd_sum fun t _ => mul_dvd_mul (hAm i t) (hGℓ t j)

-- If `ℓ ^ e` divides `P` and `Q + 1`, with `e ≥ 1`, then `M ^ (2 * m * ℓ ^ i) ≡ 1` modulo
-- `ℓ ^ (e + i)`, where `M` is the companion matrix.
private theorem reduceMod_lucasCompanion_pow (params : LucasSequenceParams) {ℓ e : ℕ}
    (he : 1 ≤ e) (hp : (ℓ : ℤ) ^ e ∣ params.p) (hq : (ℓ : ℤ) ^ e ∣ params.q + 1) (m i : ℕ) :
    reduceMod (ℓ ^ (e + i)) (lucasCompanion params ^ (2 * m * ℓ ^ i)) = 1 := by
  have hbase : reduceMod (ℓ ^ e) (lucasCompanion params ^ 2) = 1 := by
    have hp0 : (params.p : ZMod (ℓ ^ e)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hp
    have hq1 : (params.q : ZMod (ℓ ^ e)) = -1 := by
      have h : ((params.q + 1 : ℤ) : ZMod (ℓ ^ e)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hq
      push_cast at h
      linear_combination h
    rw [map_pow]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [lucasCompanion, sq, Matrix.mul_apply, Fin.sum_univ_two, hp0, hq1]
  have hlift (i : ℕ) : reduceMod (ℓ ^ (e + i)) (lucasCompanion params ^ (2 * ℓ ^ i)) = 1 := by
    induction i with
    | zero => simpa using hbase
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, pow_mul, ← add_assoc]
      exact reduceMod_pow_eq_one_lift (by omega) ih
  rw [mul_right_comm, pow_mul, map_pow, hlift i, one_pow]

/-- **Prime-power divisibility of Lucas sums for every prime.** Let $U$ be the Lucas sequence
$U_0 = 0$, $U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$ with integer parameters $P$ and $Q \ne 0$. Let
$\ell$ be a prime and $e \ge 1$ with $\ell^e \mid P$, $\ell^{e+1} \nmid P$ and
$Q \equiv -1 \pmod{\ell^{e+1}}$. Then $\ell^e \mid P - Q - 1$ and $\ell^{e+1} \nmid P - Q - 1$, and
$\ell^i \mid U_1 + U_2 + \cdots + U_{2m\ell^i}$ for all integers $m, i \ge 0$; for $m = 0$ the sum
is empty and equals $0$.

Source: [M. Křížek and L. Somer, *Period Lengths Modulo n and Average of Terms of Second Order
Linear Recurrences* (Lemma 2.1, p. 21)][krizek2024periodlengths], which is stated there for an
odd prime $\ell$, a nondegenerate pair $(P, Q)$ with $P \ne 0$ and $P - Q - 1 \ne 0$, and
$m, i \ge 1$. -/
public theorem lucasU_sum_two_mul_prime_pow_dvd_of_prime (params : LucasSequenceParams)
    (ℓ e : ℕ) (hℓ : ℓ.Prime) (he : 1 ≤ e) (hae : (ℓ : ℤ) ^ e ∣ params.p)
    (hae' : ¬ (ℓ : ℤ) ^ (e + 1) ∣ params.p) (hb : -params.q ≡ 1 [ZMOD (ℓ : ℤ) ^ (e + 1)]) :
    ((ℓ : ℤ) ^ e ∣ params.p - params.q - 1 ∧ ¬ (ℓ : ℤ) ^ (e + 1) ∣ params.p - params.q - 1) ∧
    ∀ m i : ℕ, (ℓ : ℤ) ^ i ∣ ∑ k ∈ Finset.Icc 1 (2 * m * ℓ ^ i), lucasU params k := by
  have hq : (ℓ : ℤ) ^ (e + 1) ∣ params.q + 1 := by
    simpa [add_comm] using hb.dvd
  have hqe : (ℓ : ℤ) ^ e ∣ params.q + 1 := (pow_dvd_pow _ (Nat.le_succ e)).trans hq
  have hval : (ℓ : ℤ) ^ e ∣ params.p - params.q - 1 := by
    rw [show params.p - params.q - 1 = params.p - (params.q + 1) by ring]
    exact dvd_sub hae hqe
  have hval' : ¬ (ℓ : ℤ) ^ (e + 1) ∣ params.p - params.q - 1 := by
    intro h
    apply hae'
    rw [show params.p = params.p - params.q - 1 + (params.q + 1) by ring]
    exact dvd_add h hq
  refine ⟨⟨hval, hval'⟩, fun m i => ?_⟩
  have hne : params.p - params.q - 1 ≠ 0 := fun h => hval' (h ▸ dvd_zero _)
  have hred := reduceMod_lucasCompanion_pow params he hae hqe m i
  rw [← map_one (reduceMod (ℓ ^ (e + i))), reduceMod_eq_iff] at hred
  obtain ⟨h00, h10⟩ := lucasCompanion_pow_apply params (2 * m * ℓ ^ i)
  have h1 : (ℓ : ℤ) ^ (e + i) ∣ lucasU params (2 * m * ℓ ^ i + 1) - 1 := by
    simpa [Matrix.sub_apply, h00] using hred 0 0
  have h2 : (ℓ : ℤ) ^ (e + i) ∣ lucasU params (2 * m * ℓ ^ i) := by
    simpa [Matrix.sub_apply, h10] using hred 1 0
  have hJ : (ℓ : ℤ) ^ (e + i) ∣
      (params.p - params.q - 1) * ∑ k ∈ Finset.Icc 1 (2 * m * ℓ ^ i), lucasU params k := by
    rw [(lucasU_sum_formula params (2 * m * ℓ ^ i)).1 hne]
    exact dvd_sub h1 (dvd_mul_of_dvd_right h2 _)
  obtain ⟨c, hc⟩ := hval
  have hcℓ : ¬ (ℓ : ℤ) ∣ c := by
    rintro ⟨d, rfl⟩
    exact hval' ⟨d, by rw [hc]; ring⟩
  have hcop : IsCoprime ((ℓ : ℤ) ^ i) c := by
    refine IsCoprime.pow_left ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hℓ).mpr fun h => hcℓ (Int.natCast_dvd.mpr h)
  rw [hc, pow_add, mul_assoc] at hJ
  exact hcop.dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (pow_ne_zero e (by exact_mod_cast hℓ.ne_zero))).mp hJ)

-- Nondegeneracy and the oddness of `ℓ` are not needed: see
-- `lucasU_sum_two_mul_prime_pow_dvd_of_prime`.
set_option linter.unusedVariables false in
/-- **Prime-power divisibility of Lucas sums.** Let $U$ be the Lucas sequence $U_0 = 0$,
$U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$ with $(P, Q)$ nondegenerate. Let $\ell$ be an odd prime
and $e \ge 1$ with $\ell^e \mid P$, $\ell^{e+1} \nmid P$ and $Q \equiv -1 \pmod{\ell^{e+1}}$.
Then $\ell^e \mid P - Q - 1$ and $\ell^{e+1} \nmid P - Q - 1$, and
$\ell^i \mid U_1 + U_2 + \cdots + U_{2m\ell^i}$ for all $m \ge 1$ and $i \ge 1$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Lemma 2.1
(`integers-2024-A36-lem-2-1`). -/
@[nolint unusedArguments]
public theorem lucasU_sum_two_mul_prime_pow_dvd (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (ℓ e : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠
        2) (he : 1 ≤ e)
    (hae : (ℓ : ℤ) ^ e ∣ params.p) (hae' : ¬ (ℓ : ℤ) ^ (e + 1) ∣ params.p)
    (hb : -params.q ≡ 1 [ZMOD (ℓ : ℤ) ^ (e + 1)]) :
    ((ℓ : ℤ) ^ e ∣ params.p - params.q - 1 ∧ ¬ (ℓ : ℤ) ^ (e + 1) ∣ params.p - params.q - 1) ∧
    ∀ m i : ℕ, 1 ≤ m → 1 ≤ i →
      (ℓ : ℤ) ^ i ∣ ∑ k ∈ Finset.Icc 1 (2 * m * ℓ ^ i), lucasU params k :=
  (lucasU_sum_two_mul_prime_pow_dvd_of_prime params ℓ e hℓ he hae hae' hb).imp_right
    fun h m i _ _ => h m i

end

end MetaMathlibExt
