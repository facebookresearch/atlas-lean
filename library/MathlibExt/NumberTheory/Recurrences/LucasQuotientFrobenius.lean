/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.LucasOddMultipleDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
import Mathlib.Tactic.Ring

/-! # Frobenius test for Lucas quotients

Write `N = |U_{2m}/P|` and `2s = N - (D/N)`. In the Dickson congruence at `2s`,
reducing modulo the two factors `U_m` and `V_m/P` forces `s/m` to be even:
otherwise the factors require opposite signs. Conversely, when `2m ∣ s` and the
sign is correct, the Euler–Lucas test suffices. The recurrence for the quotients
then translates the condition on `N` modulo four into one on `m`.
-/

namespace MetaMathlibExt

private theorem quotient_mod_four (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hQ : L.q = 1 ∨ L.q = -1) (m : ℕ) (hm : Odd m) (h3 : Odd L.p → ¬ 3 ∣ m)
    (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    (Odd L.p → (lucasU L (2 * m) / L.p ≡ δ [ZMOD 4] ↔ (m : ℤ) ≡ δ [ZMOD 6])) ∧
    (Even L.p → lucasU L (2 * m) / L.p ≡ m [ZMOD 4]) := by
  let W (n : ℕ) := lucasU L (2 * n) / L.p
  have h0 : W 0 = 0 := by simp [W, lucasU_zero]
  have h1 : W 1 = 1 := by simp [W, lucasU_two, hP]
  have hrec (c : ℤ) (hc : L.p ^ 2 - 2 * L.q ≡ c [ZMOD 4]) (n : ℕ) :
      W (n + 2) ≡ c * W (n + 1) - W n [ZMOD 4] := by
    have hsq : L.q ^ 2 = 1 := by rcases hQ with h | h <;> rw [h] <;> norm_num
    change lucasU L (2 * (n + 2)) / L.p ≡ _ [ZMOD 4]
    rw [lucasU_two_mul_div_add_two L hP, hsq, one_mul]
    exact (hc.mul_right _).sub (Int.ModEq.refl _)
  constructor
  · intro hp
    have hnot := h3 hp
    obtain ⟨a, ha⟩ := hp
    have hc : L.p ^ 2 - 2 * L.q ≡ -1 [ZMOD 4] := by
      rw [ha, Int.modEq_iff_dvd]
      rcases hQ with h | h
      · exact ⟨-(a ^ 2 + a), by rw [h]; ring⟩
      · exact ⟨-(a ^ 2 + a + 1), by rw [h]; ring⟩
    have hstep (n : ℕ) : W (n + 3) ≡ W n [ZMOD 4] := by
      refine (hrec _ hc (n + 1)).trans ?_
      convert ((hrec _ hc n).mul_left (-1)).sub (Int.ModEq.refl (W (n + 1))) using 1
      ring
    have hperiod (k r : ℕ) : W (3 * k + r) ≡ W r [ZMOD 4] := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 3 * (k + 1) + r = 3 * k + r + 3 by omega]
        exact (hstep _).trans ih
    have hrem : W m ≡ W (m % 3) [ZMOD 4] := by
      simpa only [Nat.div_add_mod] using hperiod (m / 3) (m % 3)
    have h2 : W 2 ≡ -1 [ZMOD 4] := by simpa only [h1, h0, mul_one, sub_zero] using hrec _ hc 0
    change W m ≡ δ [ZMOD 4] ↔ _
    have hodd := Nat.odd_iff.mp hm
    rcases (show m % 3 = 1 ∨ m % 3 = 2 by omega) with hr | hr
    · rw [hr, h1] at hrem
      rcases hδ with h | h <;> rw [h] <;> unfold Int.ModEq at * <;> omega
    · rw [hr] at hrem
      have hneg := hrem.trans h2
      rcases hδ with h | h <;> rw [h] <;> unfold Int.ModEq at * <;> omega
  · rintro ⟨a, ha⟩
    have hc : L.p ^ 2 - 2 * L.q ≡ 2 [ZMOD 4] := by
      rw [ha, Int.modEq_iff_dvd]
      rcases hQ with h | h
      · exact ⟨1 - a ^ 2, by rw [h]; ring⟩
      · exact ⟨-a ^ 2, by rw [h]; ring⟩
    have hall (n : ℕ) : W n ≡ n [ZMOD 4] := by
      induction n using Nat.twoStepInduction with
      | zero => simp [h0]
      | one => simp [h1]
      | more n ih ih' =>
        refine (hrec _ hc n).trans ?_
        convert (ih'.mul_left 2).sub ih using 1
        push_cast
        ring
    exact hall m

private theorem sign_eq_of_modEq_twice {N d x y : ℤ} (hN : Odd N)
    (hd : d ∣ N) (hunit : ¬ IsUnit d) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (h : 2 * x ≡ 2 * y [ZMOD d]) : x = y := by
  have hcop : IsCoprime N 4 := by
    convert hN.isCoprime_two.mul_right hN.isCoprime_two using 1
    norm_num
  have h4 : ¬ d ∣ 4 := fun h4 => hunit (hcop.isUnit_of_dvd' hd h4)
  have hdvd := h.dvd
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at hdvd ⊢ <;>
    exact h4 hdvd

private theorem even_half_of_dickson (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (m : ℕ) (hm5 : 5 ≤ m) (hm : Odd m) (N : ℕ) (hN : Odd N)
    (hNz : (N : ℤ) = lucasU L (2 * m) / L.p) (s e : ℕ) (hms : m ∣ s)
    (hV : lucasV L (2 * s) ≡ 2 * L.q ^ e [ZMOD N]) :
    Even s ∧ L.q ^ e = 1 := by
  have hdiv := (p_dvd_lucasU_two_mul_and_lucasV_of_odd L).2 m hm
  have hfac : (N : ℤ) = lucasU L m * (lucasV L m / L.p) := by
    rw [hNz, lucasU_two_mul_eq_lucasU_mul_lucasV, Int.mul_ediv_assoc _ hdiv]
  have hodd := (Int.odd_natCast N).mpr hN
  have hsign (j : ℕ) : L.q ^ j = 1 ∨ L.q ^ j = -1 := by
    rcases hQ with h | h
    · simp [h]
    · rw [h]
      exact Int.isUnit_iff.mp (IsUnit.neg isUnit_one |>.pow j)
  obtain ⟨hu, hv⟩ := lucasU_dvd_and_lucasV_dvd_of_dvd L m s hms
  -- The factor U_m sees the positive sign in the doubling formula.
  have heq : L.q ^ s = L.q ^ e := by
    have hU : lucasU L m ∣ (N : ℤ) := by rw [hfac]; exact dvd_mul_right _ _
    have hunit : ¬ IsUnit (lucasU L m) := by
      intro h
      exact not_lucasU_dvd_lucasU_of_lt L hP hD m (by omega) 1 one_pos (by omega) h.dvd
    apply sign_eq_of_modEq_twice hodd hU hunit (hsign s) (hsign e)
    refine Int.ModEq.trans ?_ (Int.ModEq.of_dvd hU hV)
    rw [lucasV_two_mul, lucasV_sq_eq, Int.modEq_iff_dvd]
    convert dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) (L.p ^ 2 - 4 * L.q) using 1
    ring
  -- If s/m were odd, the other factor would see the opposite sign.
  have heven : Even (s / m) := by
    by_contra hn
    have hW : lucasV L m / L.p ∣ (N : ℤ) := by rw [hfac]; exact dvd_mul_left _ _
    have hunit : ¬ IsUnit (lucasV L m / L.p) := by
      intro h
      have hg := (lucas_abs_strictMono_of_discr_pos L hP hD).2.1
      have hmono : StrictMono (fun i : ℕ => |lucasV L (i + 1)|) :=
        strictMono_nat_of_lt_succ fun i => hg (i + 1) (by omega)
      have hlt : |L.p| < |lucasV L m| := by
        simpa only [Nat.zero_add, lucasV_one, Nat.sub_add_cancel (show 1 ≤ m by omega)] using
          hmono (show 0 < m - 1 by omega)
      rw [← Int.mul_ediv_cancel' hdiv, abs_mul] at hlt
      rcases Int.isUnit_iff.mp h with h | h <;> simp [h] at hlt
    have hv' := (Int.ediv_dvd_of_dvd hdiv).trans (hv (Nat.not_even_iff_odd.mp hn))
    have hneg : -(L.q ^ s) = L.q ^ e := by
      apply sign_eq_of_modEq_twice hodd hW hunit (by rcases hsign s with h | h <;> simp [h])
        (hsign e)
      refine Int.ModEq.trans ?_ (Int.ModEq.of_dvd hW hV)
      rw [lucasV_two_mul, Int.modEq_iff_dvd]
      ring_nf
      exact dvd_pow hv' (by decide)
    rcases hsign s with h | h <;> omega
  have hs : Even s := by rw [← Nat.mul_div_cancel' hms]; exact heven.mul_left _
  refine ⟨hs, ?_⟩
  rw [← heq]
  rcases hQ with h | h
  · simp [h]
  · rw [h, hs.neg_one_pow]

private theorem quotient_frobenius_iff_mod_four (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm5 : 5 ≤ m) (hm : Odd m)
    (N : ℕ) (hNz : (N : ℤ) = lucasU L (2 * m) / L.p) (hN : IsLucasPseudoprime L N)
    (hcop : Int.gcd N (L.p * (L.p ^ 2 - 4 * L.q)) = 1)
    (hidx : 2 * m ∣ lucasPseudoprimeIndex L N) :
    IsLucasFrobeniusPseudoprime L N ↔
      (N : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) N [ZMOD 4] ∧
      (L.q = -1 → jacobiSym (L.p ^ 2 - 4 * L.q) N = 1) := by
  obtain ⟨hodd, hlt, hprime, hQD, -⟩ := hN
  have hP : L.p ≠ 0 := by intro h; simp [h] at hNz; omega
  let δ := jacobiSym (L.p ^ 2 - 4 * L.q) N
  have hδ : δ = 1 ∨ δ = -1 := jacobiSym.eq_one_or_neg_one
    (Int.isCoprime_iff_gcd_eq_one.mp
      (Int.isCoprime_iff_gcd_eq_one.mpr hcop).of_mul_right_right.symm)
  let s := lucasPseudoprimeIndex L N / 2
  have htwo := dvd_trans (dvd_mul_right 2 m) hidx
  have hms : m ∣ s := (Nat.dvd_div_iff_mul_dvd htwo).mpr hidx
  have hs : 2 * s = lucasPseudoprimeIndex L N := Nat.mul_div_cancel' htwo
  have hsz : 2 * (s : ℤ) = (N : ℤ) - δ := by
    rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, hs]
    exact Int.toNat_of_nonneg (by rcases hδ with h | h <;> omega : (0 : ℤ) ≤ N - δ)
  constructor
  · rintro ⟨-, -, -, -, hDickson⟩
    obtain ⟨-, -, -, -, hV⟩ := hDickson
    rw [← hs] at hV
    obtain ⟨heven, he⟩ := even_half_of_dickson L hP hD hQ m hm5 hm N hodd hNz s _ hms hV
    refine ⟨?_, fun hq => ?_⟩
    · change (N : ℤ) % 4 = δ % 4
      have := Nat.even_iff.mp heven
      omega
    · rcases hδ with h | h
      · exact h
      · change L.q ^ ((1 - δ) / 2).toNat = 1 at he
        rw [hq, h] at he
        norm_num at he
  · rintro ⟨hmod, hsign⟩
    change (N : ℤ) % 4 = δ % 4 at hmod
    have heven : Even s := Nat.even_iff.mpr (by omega)
    have hdiv := (Nat.coprime_two_left.mpr hm).mul_dvd_of_dvd_of_dvd heven.two_dvd hms
    have hU : (N : ℤ) ∣ lucasU L s := by
      rw [hNz]
      exact (Int.ediv_dvd_of_dvd ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m)).trans
        (lucasU_dvd_and_lucasV_dvd_of_dvd L _ _ hdiv).1
    have hj : jacobiSym L.q N = 1 ∧ L.q ^ ((N - 1) / 2) = 1 := by
      rcases hQ with h | h
      · simp [h, jacobiSym.one_left]
      · have hδ1 : δ = 1 := hsign h
        have h4 : N % 4 = 1 := by omega
        rw [h, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_one_mod_four h4,
          (show Even ((N - 1) / 2) from Nat.even_iff.mpr (by omega)).neg_one_pow]
        exact ⟨rfl, rfl⟩
    apply isLucasFrobeniusPseudoprime_of_isEulerLucasPseudoprime L hL N
    · exact ⟨hodd, hlt, hprime, hQD, fun _ => hU, fun h => by omega⟩
    · refine ⟨hodd, hlt, hprime, ?_, ?_⟩
      · exact Int.isCoprime_iff_gcd_eq_one.mp
          (Int.isCoprime_iff_gcd_eq_one.mpr hQD).of_mul_right_left.symm
      · rw [hj.1, hj.2]
    · rcases hQ with h | h <;> simpa [h] using hcop

/-- **When $|U_{2m}/P|$ is a Frobenius pseudoprime, for $Q = \pm 1$.** Let $P$ and $Q$ be integers
with $Q = 1$ or $Q = -1$ such that the Lucas pair $(P, Q)$ is nondegenerate, let $U_n$ be the
Lucas sequence $U(P, Q)$, and let $D = P^2 - 4Q$. Let $m \ge 5$ be either an odd prime or a Lucas
pseudoprime for $(P, Q)$, with $\gcd(m, PD) = 1$ and with $3 \nmid m$ if $P$ is odd, and write
$\left(\frac{D}{m}\right)$ for the Jacobi symbol. Suppose that $P$ is odd, or $P$ is even and
$Q = -1$, and put $N_2 = |U_{2m}/P|$. Then $D > 0$ and $N_2$ is a Lucas pseudoprime for $(P, Q)$.
Moreover, $N_2$ is a Frobenius pseudoprime for $(P, Q)$ if and only if:
$m \equiv \left(\frac{D}{m}\right) \pmod 6$ and $\left(\frac{D}{m}\right) = 1$, when $P$ is odd
and $Q = -1$; $m \equiv \left(\frac{D}{m}\right) \pmod 6$, when $P$ is odd and $Q = 1$; and
$m \equiv \left(\frac{D}{m}\right) \pmod 4$ and $\left(\frac{D}{m}\right) = 1$, when $P$ is even
and $Q = -1$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.10 (`integers-2025-A107-thm-6-10`). -/
public theorem lucasU_two_mul_div_isLucasFrobeniusPseudoprime_iff
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (m : ℕ)
    (hm5 : 5 ≤ m) (hm : (m.Prime ∧ Odd m) ∨ IsLucasPseudoprime L m)
    (hmD : Int.gcd m (L.p * (L.p ^ 2 - 4 * L.q)) = 1) (h3 : Odd L.p → ¬ 3 ∣ m)
    (hPQ : Odd L.p ∨ (Even L.p ∧ L.q = -1)) :
    0 < L.p ^ 2 - 4 * L.q ∧ IsLucasPseudoprime L (lucasU L (2 * m) / L.p).natAbs ∧
    (Odd L.p → L.q = -1 →
      (IsLucasFrobeniusPseudoprime L (lucasU L (2 * m) / L.p).natAbs ↔
        (m : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) m [ZMOD 6] ∧
          jacobiSym (L.p ^ 2 - 4 * L.q) m = 1)) ∧
    (Odd L.p → L.q = 1 →
      (IsLucasFrobeniusPseudoprime L (lucasU L (2 * m) / L.p).natAbs ↔
        (m : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) m [ZMOD 6])) ∧
    (Even L.p → L.q = -1 →
      (IsLucasFrobeniusPseudoprime L (lucasU L (2 * m) / L.p).natAbs ↔
        (m : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) m [ZMOD 4] ∧
          jacobiSym (L.p ^ 2 - 4 * L.q) m = 1)) := by
  let N := (lucasU L (2 * m) / L.p).natAbs
  obtain ⟨hD, hcop, -, hlucas⟩ :=
    lucasU_two_mul_div_isLucasPseudoprime_of_q_eq_one_or_neg_one L hL hQ m hm5 hm hmD h3
  have hN : IsLucasPseudoprime L N := hlucas hPQ
  have hodd : Odd (lucasU L (2 * m) / L.p) := by
    have h := (Int.odd_natCast N).mpr hN.1
    rcases Int.natAbs_eq (lucasU L (2 * m) / L.p) with he | he
    · rw [he]; exact h
    · rw [he]; exact h.neg
  obtain ⟨hNz, hjac, hidx⟩ := lucasU_two_mul_div_index L hL hQ m hm hmD hodd hPQ
  have hmodd : Odd m := hm.elim And.right And.left
  have hF := quotient_frobenius_iff_mod_four L hL hQ hD m hm5 hmodd N hNz hN
    (by rw [hNz]; exact hcop) hidx
  rw [hjac, hNz] at hF
  have hP : L.p ≠ 0 := by intro h; simp [h] at hodd
  have hδ := jacobiSym.eq_one_or_neg_one
    (Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_gcd_eq_one.mpr hmD).of_mul_right_right.symm)
  obtain ⟨ho, he⟩ := quotient_mod_four L hP hQ m hmodd h3 _ hδ
  refine ⟨hD, hN, fun hp hq => ?_, fun hp hq => ?_, fun hp hq => ?_⟩
  · rw [hF, ho hp]
    simp [hq]
  · rw [hF, ho hp]
    simp [hq]
  · rw [hF, show ∀ x : ℤ, (lucasU L (2 * m) / L.p ≡ x [ZMOD 4]) ↔
        ((m : ℤ) ≡ x [ZMOD 4]) from fun _ => ⟨(he hp).symm.trans, (he hp).trans⟩]
    simp [hq]

end MetaMathlibExt
