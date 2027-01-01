/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionFieldMultiplicityOmegaMultNoNormalOrderHFull
import MathlibExt.Combinatorics.Coding.IrreducibleAlphabetCount
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Linarith

/-!
# No normal order for higher multiplicities on h-free polynomials

As in the proof of Theorem 4, every `k`-free monic polynomial gives a zero of `ωₖ`.
We derive a lower bound for their number by counting multiples of prime squares.
The strict lower inequality in the definition fails at these zeros even when `G = 0`.

## References

* [Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
  h-Free and h-Full Polynomials over Function Fields* (Theorem 4, pp. 7, 23–24)][arevalo2025prime].
-/

open Filter Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

/--
**Constant functions are degree-nondecreasing.** Let $F$ be a field and $U$ a set of
polynomials over $F$. For every real number $c$, the constant function with value $c$ is
degree-nondecreasing on $U$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 3 (definition preceding the requested normal-order results).
-/
public theorem isDegreeNondecreasing_const (F : Type*) [Field F]
    (U : Set (Polynomial F)) (c : ℝ) :
    IsDegreeNondecreasing F U (fun _ => c) := by
  intro f₁ f₂ hf₁ hf₂ hdeg
  exact le_rfl

private lemma omegaMult_eq_zero_of_mem_hFree {F : Type*} [Field F] {k : ℕ} {f : F[X]}
    (hf : f ∈ hFree F k) : omegaMult F k f = 0 := by
  classical
  rw [omegaMult, ite_eq_right hf.1.ne_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P hP heq
  obtain ⟨hi, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hf.1.ne_zero).mp
    (Multiset.mem_toFinset.mp hP)
  apply hf.2 P ⟨hm, hi⟩
  apply pow_dvd_of_le_multiplicity
  rw [multiplicity_eq_count_normalizedFactors hi, hm.normalize_eq_self, heq]

-- The extra factor of two for degrees ≥ 2 matters over the two-element field.
private lemma squareCover_bound {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (a : ℕ → ℕ)
    (h₁ : a 1 ≤ q ^ (n - 1)) (ha : ∀ d, 2 ≤ d → 2 * d ≤ n → 2 * a d ≤ q ^ (n - d)) :
    4 * (∑ i ∈ Finset.range (n / 2), a (i + 1)) ≤ 3 * q ^ n := by
  have step (d : ℕ) (hd : d < n) : 2 * q ^ (n - (d + 1)) ≤ q ^ (n - d) := by
    calc
      _ ≤ q * q ^ (n - (d + 1)) := Nat.mul_le_mul_right _ hq
      _ = _ := by rw [← pow_succ', show n - (d + 1) + 1 = n - d by omega]
  have bound (m : ℕ) (hm : m + 1 ≤ n / 2) :
      2 * (∑ i ∈ Finset.range (m + 1), a (i + 1)) + q ^ (n - (m + 1)) ≤ 3 * q ^ (n - 1) := by
    induction m with
    | zero => simp only [Finset.sum_range_one, zero_add]; omega
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hprev := ih (by omega)
      have hterm := ha (m + 1 + 1) (by omega) (by omega)
      have hstep := step (m + 1) (by omega)
      omega
  have hb := bound (n / 2 - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n / 2)] at hb
  have hs := step 0 (by omega)
  simp only [Nat.sub_zero, zero_add] at hs
  omega

open scoped Classical in
private lemma card_hFree_lower (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk : 1 < k) (hn : 2 ≤ n) :
    Fintype.card F ^ n ≤ 4 * ((fixedDegreeMonic F n).filter (· ∈ hFree F k)).card := by
  let q := Fintype.card F
  let primes (d : ℕ) := (fixedDegreeMonic F d).filter Irreducible
  -- The image may count a polynomial more than once across degrees, which is harmless.
  let cover (d : ℕ) := ((primes d) ×ˢ (fixedDegreeMonic F (n - 2 * d))).image
    fun p => p.1 ^ 2 * p.2
  have hsub : (fixedDegreeMonic F n).filter (· ∉ hFree F k) ⊆
      (Finset.range (n / 2)).biUnion (fun i => cover (i + 1)) := by
    intro f hf
    obtain ⟨hfn, hbad⟩ := Finset.mem_filter.mp hf
    obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp hfn
    have hdiv : ¬∀ P ∈ monicIrreducible F, ¬P ^ k ∣ f := fun h => hbad ⟨hm, h⟩
    push Not at hdiv
    obtain ⟨P, ⟨hP, hi⟩, hPf⟩ := hdiv
    obtain ⟨g, rfl⟩ := (pow_dvd_pow P hk).trans hPf
    have hg := (hP.pow 2).of_mul_monic_left hm
    rw [(hP.pow 2).natDegree_mul hg, hP.natDegree_pow] at hd
    have hpos := hi.natDegree_pos
    refine Finset.mem_biUnion.mpr ⟨P.natDegree - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hpos]
    refine Finset.mem_image.mpr ⟨(P, g), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨mem_fixedDegreeMonic.mpr ⟨hP, rfl⟩, hi⟩
    · exact mem_fixedDegreeMonic.mpr ⟨hg, by dsimp; omega⟩
  have hcard (d : ℕ) : (cover d).card ≤ (primes d).card * q ^ (n - 2 * d) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, card_fixedDegreeMonic]
  have hbound : 4 * (∑ i ∈ Finset.range (n / 2), (cover (i + 1)).card) ≤ 3 * q ^ n := by
    apply squareCover_bound Fintype.one_lt_card hn (fun d => (cover d).card)
    · refine (hcard 1).trans ?_
      have hle : (primes 1).card ≤ q ^ 1 :=
        (Finset.card_filter_le _ _).trans_eq (card_fixedDegreeMonic F 1)
      refine (Nat.mul_le_mul_right _ hle).trans_eq ?_
      rw [← pow_add, show 1 + (n - 2 * 1) = n - 1 by omega]
    · intro d hd hdn
      have he : (primes d : Set F[X]) = {P | P.Monic ∧ Irreducible P ∧ P.natDegree = d} := by
        ext P
        simp only [primes, Finset.mem_coe, Finset.mem_filter,
          mem_fixedDegreeMonic, Set.mem_ofPred_eq]
        tauto
      have hp := (FiniteField.monic_irreducible_count_bounds F d hd).2.2
      rw [← he, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hp
      calc
        _ ≤ d * ((primes d).card * q ^ (n - 2 * d)) := Nat.mul_le_mul hd (hcard d)
        _ ≤ q ^ d * q ^ (n - 2 * d) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hp
        _ = _ := by rw [← pow_add, show d + (n - 2 * d) = n - d by omega]
  have hbad := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsplit := (fixedDegreeMonic F n).card_filter_add_card_filter_not (· ∈ hFree F k)
  rw [card_fixedDegreeMonic] at hsplit
  dsimp only [q] at hbound
  omega

/--
**$\omega_k$ has no normal order on $h$-free polynomials for $1 < k < h$.** Let $F$ be a finite
field, let $h \ge 2$ and $1 < k < h$, and let $S_h$ be the set of $h$-free monic polynomials over
$F$. Let $G$ be a real-valued function on polynomials over $F$ that is nonnegative on $S_h$ and
degree-nondecreasing on $S_h$, that is, $G(f_2) \le G(f_1)$ whenever $f_1, f_2 \in S_h$ and
$\deg f_2 \le \deg f_1$. Then $\omega_k$, the number of monic irreducible factors of multiplicity
exactly $k$, viewed as a real-valued function, does not have normal order $G$ on $S_h$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 4.
-/
public theorem omegaMult_no_normalOrder_hFree
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h k : ℕ) (hh : 2 ≤ h) (hk₁ : 1 < k) (hkh : k < h)
    (G : Polynomial F → ℝ)
    (hGnonneg : ∀ f ∈ hFree F h, 0 ≤ G f)
    (hGmono : IsDegreeNondecreasing F (hFree F h) G) :
    ¬HasNormalOrder F (hFree F h) (fun f => (omegaMult F k f : ℝ)) G := by
  classical
  intro horder
  have hsmall := (horder.2.2.2 (1 / 2) (by norm_num)).def (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop 2).and hsmall).exists
  simp only [Real.norm_natCast] at hsmall
  let M := fixedDegreeMonic F n
  let bad := M.filter fun f => f ∈ hFree F h ∧
    ¬((1 - 1 / 2) * G f < (omegaMult F k f : ℝ) ∧ (omegaMult F k f : ℝ) < (1 + 1 / 2) * G f)
  have hsub : M.filter (· ∈ hFree F k) ⊆ bad := by
    intro f hf
    obtain ⟨hfm, hfk⟩ := Finset.mem_filter.mp hf
    have hfh : f ∈ hFree F h :=
      ⟨hfk.1, fun P hP hdiv => hfk.2 P hP ((pow_dvd_pow P hkh.le).trans hdiv)⟩
    refine Finset.mem_filter.mpr ⟨hfm, hfh, fun hgood => ?_⟩
    -- It suffices that G is nonnegative at the least possible degree.
    have hone := one_mem_hFree F h (lt_of_lt_of_le (by decide : 0 < 2) hh)
    have hG := (hGnonneg 1 hone).trans (hGmono hfh hone (by simp))
    have hlt := hgood.1
    rw [omegaMult_eq_zero_of_mem_hFree hfk, Nat.cast_zero] at hlt
    exact (not_lt_of_ge (mul_nonneg (by norm_num) hG)) hlt
  have hM : M.card = Fintype.card F ^ n := card_fixedDegreeMonic F n
  have hlower : M.card ≤ 4 * bad.card := by
    rw [hM]
    exact (card_hFree_lower F hk₁ hn).trans (Nat.mul_le_mul_left 4 (Finset.card_le_card hsub))
  have hpos : 0 < (M.card : ℝ) := by
    rw [hM]
    exact_mod_cast pow_pos (Fintype.card_pos (α := F)) n
  have hupper : (bad.card : ℝ) ≤ 1 / 8 * M.card :=
    hsmall.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _))
      (by norm_num))
  have hlower' : (M.card : ℝ) ≤ 4 * bad.card := by exact_mod_cast hlower
  linarith

end MetaMathlibExt
