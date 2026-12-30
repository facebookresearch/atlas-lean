/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.NumberTheory.MockThetaCoefficients
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The $p$-dissection of $f_1$

This module proves the $p$-dissection of the Euler product $f_1$: for a prime $p \ge 5$,
`eulerProduct_p_dissection` writes $f_1$ as a sum of signed Ramanujan theta terms indexed by
$t \ne c$ plus a central Euler-product term, and shows each non-central offset differs from
the central offset modulo $p$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Lemma 2.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

namespace eulerProduct_p_dissection

open Function

private def hit (n : ℕ) (j : ℤ) : ℤ :=
  if j * (3 * j + 1) = 2 * n then (-1) ^ j.natAbs else 0

private theorem hit_finite (n : ℕ) : HasFiniteSupport (hit n) := by
  apply (Finset.Icc (-(2 * n : ℤ) - 1) (2 * n : ℤ)).finite_toSet.subset
  intro j hj
  have h : j * (3 * j + 1) = 2 * n := by
    by_contra h
    exact hj (ite_eq_right h)
  simp only [Finset.mem_coe, Finset.mem_Icc]
  constructor <;> nlinarith [sq_nonneg j, sq_nonneg (j + 1), h]

private theorem coeff_pentagonal (n : ℕ) :
    coeff n (pentagonalSeries ℤ) = ∑ᶠ j, hit n j := by
  have key : ∀ x : ℤ, (x * (3 * x + 1) = 2 * (n : ℤ)) ↔ pentagonal (-x) = n := by
    intro x
    have h := two_mul_natCast_pentagonal_neg x
    omega
  by_cases h : ∃ k, pentagonal k = n
  · obtain ⟨k₀, hk₀⟩ := h
    have hLHS : coeff n (pentagonalSeries ℤ) = (Int.negOnePow k₀ : ℤ) := by
      rw [← hk₀]
      exact coeff_pentagonalSeries_pentagonal _ _
    rw [hLHS]
    have hsingle : ∀ x : ℤ, x ≠ -k₀ → hit n x = 0 := by
      intro x hx
      simp only [hit]
      apply ite_eq_right
      intro hcond
      apply hx
      have hmem : pentagonal (-x) = n := (key x).mp hcond
      have heq : -x = k₀ := pentagonal_injective (by rw [hmem, hk₀])
      linarith [heq]
    rw [finsum_eq_single _ _ hsingle]
    have hx0 : (-k₀) * (3 * (-k₀) + 1) = 2 * (n : ℤ) := by
      have hmem : pentagonal (-(-k₀)) = n := by simpa using hk₀
      exact (key _).mpr hmem
    simp only [hit, ite_eq_left hx0, Int.natAbs_neg]
    exact Int.coe_negOnePow ℤ k₀
  · have h' : n ∉ Set.range pentagonal := h
    rw [coeff_pentagonalSeries_eq_zero ℤ h']
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    simp only [hit]
    apply ite_eq_right
    intro hcond
    exact h ⟨-x, (key x).mp hcond⟩

private theorem neg_one_pow_sq (x : ℕ) : (-1 : ℤ) ^ (x ^ 2) = (-1 : ℤ) ^ x :=
  neg_one_pow_congr (by simp [Nat.even_pow])

private theorem sign_split {p : ℕ} (hp_odd : Odd p) (m t : ℤ) :
    (-1 : ℤ) ^ (m * (p : ℤ) + t).natAbs =
      (-1 : ℤ) ^ t.natAbs * (-1 : ℤ) ^ (m.natAbs ^ 2) := by
  have hpz : ¬ Even (p : ℤ) := by simpa using hp_odd
  rw [← pow_add]
  apply neg_one_pow_congr
  simp [Int.even_add, Nat.even_add, Nat.even_pow, Int.even_mul, hpz, iff_comm]

private theorem coeff_shift {a b s : ℕ} (ha : 0 < a) (hb : 0 < b) (εt : ℤ) (n : ℕ)
    (j : ℤ → ℤ)
    (hexp : ∀ m, 2 * ((s : ℤ) + ramanujanThetaExponent a b m) = j m * (3 * j m + 1))
    (hsign : ∀ m, (-1 : ℤ) ^ (j m).natAbs = εt * (-1 : ℤ) ^ (m.natAbs ^ 2)) :
    coeff n (C εt * (X ^ s * ramanujanThetaMonomial (-1) a b)) =
      ∑ᶠ m, hit n (j m) := by
  rw [coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hs
  · rw [coeff_ramanujanThetaMonomial (-1) ha hb, mul_finsum]
    apply finsum_congr
    intro m
    have hsub : ((n - s : ℕ) : ℤ) = (n : ℤ) - s := Int.natCast_sub hs
    have hcond : (ramanujanThetaExponent a b m = ((n - s : ℕ) : ℤ)) ↔
        (j m * (3 * j m + 1) = 2 * (n : ℤ)) := by
      rw [hsub]
      constructor <;> intro h' <;> linarith [hexp m, h']
    simp only [hcond]
    by_cases hc : j m * (3 * j m + 1) = 2 * (n : ℤ) <;> simp [hc, hsign m, hit]
  · rw [mul_zero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro m
    simp only [hit]
    apply ite_eq_right
    intro hcond
    have hdeg := sq_le_ramanujanThetaExponent ha hb m
    have hn : n < s := not_le.mp hs
    nlinarith [hexp m, hcond, hdeg, sq_nonneg (m : ℤ), hn]

/-- For a natural number $p$ and an integer $H$ with $p = 2H + 1$, the sum over $\mathbb{Z}$ of a
finitely supported integer function splits into its sums over the residue classes $t$ modulo $p$
with $-H \le t \le H$. The regrouping by division with remainder follows the row decomposition in
`MathlibExt.NumberTheory.MockThetaCoefficients`, with the remainders shifted by $H$. -/
private theorem decomp (p : ℕ) (H : ℤ) (hH : (p : ℤ) = 2 * H + 1)
    (f : ℤ → ℤ) (hf : HasFiniteSupport f) :
    ∑ᶠ j, f j = ∑ t ∈ Finset.Icc (-H) H, ∑ᶠ m, f (m * (p : ℤ) + t) := by
  have : NeZero p := ⟨by omega⟩
  let e := (Equiv.prodComm (Fin p) ℤ).trans ((Int.divModEquiv p).symm.trans (Equiv.subRight H))
  rw [← finsum_comp_equiv e, finsum_curry _ (hf.fun_comp_of_injective e.injective),
    finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun r _ ↦ (r : ℤ) - H) (fun r _ ↦ ?_) (fun r _ s _ h ↦ ?_)
    (fun t ht ↦ ?_) (fun r _ ↦ finsum_congr fun m ↦ congrArg f (add_sub_assoc _ _ _))
  · rw [Finset.mem_Icc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Icc] at ht
    exact ⟨⟨(t + H).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- For every integer $t$, the number $3t^2 + t$ is nonnegative and even. -/
private theorem offset_spec (t : ℤ) : 0 ≤ 3 * t ^ 2 + t ∧ 2 ∣ 3 * t ^ 2 + t := by
  have h := Int.two_dvd_mul_add_one t
  have heq : 3 * t ^ 2 + t = 2 * t ^ 2 + t * (t + 1) := by ring
  constructor
  · nlinarith [sq_nonneg t, Int.le_self_sq (-t)]
  · omega

/-- For an integer $x$ that is nonnegative and even, twice the natural number $x / 2$ is $x$. -/
private theorem two_mul_toNat_half {x : ℤ} (hx : 0 ≤ x ∧ 2 ∣ x) :
    2 * ((x / 2).toNat : ℤ) = x := by
  omega

private theorem coeff_class {p : ℕ} (hp_odd : Odd p) {H : ℤ} (hH : (p : ℤ) = 2 * H + 1)
    {t : ℤ} (ht : t ∈ Finset.Icc (-H) H) (n : ℕ) :
    coeff n (((-1 : ℤ⟦X⟧) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
      ramanujanThetaMonomial (-1) ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat
        ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat)) =
      ∑ᶠ m, hit n (m * (p : ℤ) + t) := by
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  set sN : ℕ := ((3 * t ^ 2 + t) / 2).toNat with hsN
  set AN : ℕ := ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat with hAN
  set BN : ℕ := ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat with hBN
  have h0p : 0 < p := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := by positivity
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := by omega
  have hlo : -(3 * (p : ℤ) - 4) ≤ 6 * t + 1 ∧ 6 * t + 1 ≤ 3 * (p : ℤ) - 2 := by
    constructor <;> linarith [ht1, ht2, hH]
  have hpo : Odd ((p : ℤ) ^ 2) := ((Int.odd_natCast p).mpr hp_odd).pow
  have ho1 : Odd (3 * (p : ℤ) ^ 2) := Odd.mul (⟨1, rfl⟩ : Odd (3 : ℤ)) hpo
  have ho2 : Odd ((6 * t + 1) * (p : ℤ)) :=
    Odd.mul ((⟨3 * t, by ring⟩ : Odd (6 * t + 1))) ((Int.odd_natCast p).mpr hp_odd)
  have hdiv_X : (2 : ℤ) ∣ 3 * (p : ℤ) ^ 2 + (6 * t + 1) * p :=
    even_iff_two_dvd.mp (ho1.add_odd ho2)
  have hdiv_Y : (2 : ℤ) ∣ 3 * (p : ℤ) ^ 2 - (6 * t + 1) * p :=
    even_iff_two_dvd.mp (ho1.sub_odd ho2)
  have hnn_X : (0 : ℤ) ≤ 3 * (p : ℤ) ^ 2 + (6 * t + 1) * p := by
    have hle := mul_le_mul_of_nonneg_right hlo.1 hp0
    linarith [hle]
  have hnn_Y : (0 : ℤ) ≤ 3 * (p : ℤ) ^ 2 - (6 * t + 1) * p := by
    have hle := mul_le_mul_of_nonneg_right hlo.2 hp0
    linarith [hle]
  have hs2 : 2 * (sN : ℤ) = 3 * t ^ 2 + t := two_mul_toNat_half (offset_spec t)
  have hA2 : 2 * (AN : ℤ) = 3 * (p : ℤ) ^ 2 + (6 * t + 1) * p :=
    two_mul_toNat_half ⟨hnn_X, hdiv_X⟩
  have hB2 : 2 * (BN : ℤ) = 3 * (p : ℤ) ^ 2 - (6 * t + 1) * p :=
    two_mul_toNat_half ⟨hnn_Y, hdiv_Y⟩
  have hABp : (AN : ℤ) + (BN : ℤ) = 3 * (p : ℤ) ^ 2 := by linarith [hA2, hB2]
  have hABm : (AN : ℤ) - (BN : ℤ) = (6 * t + 1) * p := by linarith [hA2, hB2]
  have ha : 0 < AN := by
    have hle := mul_le_mul_of_nonneg_right hlo.1 hp0
    have h1 : (1 : ℤ) ≤ (AN : ℤ) := by linarith [hA2, hle, hp1]
    have hpos : (0 : ℤ) < (AN : ℤ) := by linarith [h1]
    exact Nat.cast_pos.mp hpos
  have hb : 0 < BN := by
    have hle := mul_le_mul_of_nonneg_right hlo.2 hp0
    have h1 : (1 : ℤ) ≤ (BN : ℤ) := by linarith [hB2, hle, hp1]
    have hpos : (0 : ℤ) < (BN : ℤ) := by linarith [h1]
    exact Nat.cast_pos.mp hpos
  have hC : ((-1 : ℤ⟦X⟧) ^ t.natAbs) = C ((-1 : ℤ) ^ t.natAbs) := by simp
  rw [hC, mul_assoc]
  refine coeff_shift ha hb ((-1 : ℤ) ^ t.natAbs) n (fun m ↦ m * (p : ℤ) + t) ?_ ?_
  · intro m
    have e1 := two_mul_ramanujanThetaExponent AN BN m
    linear_combination e1 + hs2 + (m ^ 2) * hABp + m * hABm
  · intro m
    exact sign_split hp_odd m t

private theorem theta_sym (ε : ℤ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ramanujanThetaMonomial ε a b = ramanujanThetaMonomial ε b a := by
  apply PowerSeries.ext
  intro n
  rw [coeff_ramanujanThetaMonomial ε ha hb, coeff_ramanujanThetaMonomial ε hb ha]
  conv_lhs => rw [← finsum_comp_equiv (Equiv.neg ℤ)]
  apply finsum_congr
  intro m
  have e1 : (-m) * (-m + 1) = m * (m - 1) := by ring
  have e2 : (-m) * (-m - 1) = m * (m + 1) := by ring
  have hdeg : ramanujanThetaExponent a b (-m) = ramanujanThetaExponent b a m := by
    simp only [ramanujanThetaExponent, e1, e2]
    exact add_comm _ _
  change (if ramanujanThetaExponent a b (-m) = (n : ℤ) then ε ^ ((-m).natAbs ^ 2) else 0) =
    (if ramanujanThetaExponent b a m = (n : ℤ) then ε ^ (m.natAbs ^ 2) else 0)
  rw [hdeg, Int.natAbs_neg]

private theorem theta_two_one_base :
    ramanujanThetaMonomial (-1) 2 1 = pentagonalSeries ℤ := by
  apply PowerSeries.ext
  intro n
  rw [coeff_pentagonal]
  simpa using coeff_shift (a := 2) (b := 1) (s := 0) two_pos one_pos 1 n (fun m ↦ m)
    (fun m ↦ by linear_combination two_mul_ramanujanThetaExponent 2 1 m)
    (fun m ↦ by rw [one_mul, neg_one_pow_sq])

private theorem theta_scale {k : ℕ} (hk : k ≠ 0) :
    ramanujanThetaMonomial (-1) (2 * k) k =
      expand k hk (ramanujanThetaMonomial (-1) 2 1) := by
  apply PowerSeries.ext
  intro n
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  have h2k : 0 < 2 * k := by omega
  rw [coeff_ramanujanThetaMonomial (-1) h2k hk0, coeff_expand]
  have hdeg : ∀ m : ℤ,
      ramanujanThetaExponent (2 * k) k m = (k : ℤ) * ramanujanThetaExponent 2 1 m := by
    intro m
    simp only [ramanujanThetaExponent, Nat.cast_mul, Nat.cast_ofNat]
    ring
  by_cases hdiv : k ∣ n
  · rw [ite_eq_left hdiv, coeff_ramanujanThetaMonomial (-1) (by norm_num) (by norm_num)]
    obtain ⟨q, hq⟩ := hdiv
    have hnk : n / k = q := by rw [hq]; exact Nat.mul_div_cancel_left q hk0
    rw [hnk]
    apply finsum_congr
    intro m
    have hcond : (ramanujanThetaExponent (2 * k) k m = (n : ℤ)) ↔
        (ramanujanThetaExponent 2 1 m = ((q : ℕ) : ℤ)) := by
      rw [hdeg m, hq]
      push_cast
      constructor
      · intro h'
        exact mul_left_cancel₀ (show (k : ℤ) ≠ 0 by exact_mod_cast hk) h'
      · intro h'
        rw [h']
    simp only [hcond]
  · rw [ite_eq_right hdiv]
    apply finsum_eq_zero_of_forall_eq_zero
    intro m
    apply ite_eq_right
    intro hcond'
    have hdvd : k ∣ n := by
      rw [← Int.ofNat_dvd, ← hcond', hdeg m]
      exact dvd_mul_right _ _
    exact hdiv hdvd

private theorem theta_two_one_eq_euler {k : ℕ} (hk : k ≠ 0) :
    ramanujanThetaMonomial (-1) (2 * k) k = qEulerProduct k := by
  rw [theta_scale hk, theta_two_one_base, qEulerProduct_eq_expand k hk]

/-- Let $p \ge 5$ be a prime, and let $c = (p-1)/6$ if $p \equiv 1 \pmod 6$ and $c = (-p-1)/6$
otherwise. Then $6c + 1$ is $p$ or $-p$. -/
private theorem central_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    6 * c + 1 = (p : ℤ) ∨ 6 * c + 1 = -(p : ℤ) := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := fun h ↦ by
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  split_ifs at hc <;> omega

/-- Let $p \ge 5$ be a prime, and let $c = (p-1)/6$ if $p \equiv 1 \pmod 6$ and $c = (-p-1)/6$
otherwise. Then $24 \cdot (3c^2 + c)/2 = p^2 - 1$. -/
private theorem central_mul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    24 * ((3 * c ^ 2 + c) / 2) = (p : ℤ) ^ 2 - 1 := by
  have h2 := Int.mul_ediv_cancel' (offset_spec c).2
  linear_combination 12 * h2 + sq_eq_sq_iff_eq_or_eq_neg.mpr (central_eq hp hp5 c hc)

private theorem central_offset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    ((3 * c ^ 2 + c) / 2).toNat = (p ^ 2 - 1) / 24 := by
  have h24 := central_mul hp hp5 c hc
  have hP : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := Nat.cast_pow p 2
  omega

/-- For an integer $x$ and a natural number $n$ with $x = 2n$, the natural number $x / 2$ is
$n$. -/
private theorem toNat_half {x : ℤ} {n : ℕ} (h : x = 2 * n) : (x / 2).toNat = n := by
  omega

private theorem central_theta {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    ramanujanThetaMonomial (-1) ((3 * (p : ℤ) ^ 2 + (6 * c + 1) * p) / 2).toNat
      ((3 * (p : ℤ) ^ 2 - (6 * c + 1) * p) / 2).toNat = qEulerProduct (p ^ 2) := by
  have hk0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  obtain hσ | hσ := central_eq hp hp5 c hc
  · rw [hσ, toNat_half (n := 2 * p ^ 2) (by push_cast; ring),
      toNat_half (n := p ^ 2) (by push_cast; ring)]
    exact theta_two_one_eq_euler hk0
  · rw [hσ, toNat_half (n := p ^ 2) (by push_cast; ring),
      toNat_half (n := 2 * p ^ 2) (by push_cast; ring),
      theta_sym (-1) _ _ (by positivity) (by positivity)]
    exact theta_two_one_eq_euler hk0

private theorem offset_ne {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {H : ℤ} (hH : (p : ℤ) = 2 * H + 1)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6)
    {t : ℤ} (ht : t ∈ Finset.Icc (-H) H) (htc : t ≠ c) :
    ¬ (3 * t ^ 2 + t) / 2 ≡ ((p : ℤ) ^ 2 - 1) / 24 [ZMOD p] := by
  intro hcon
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  have h0p : 0 < p := by omega
  have hdvd := Int.modEq_iff_dvd.mp hcon
  have hmul : (p : ℤ) ∣ 24 * (((p : ℤ) ^ 2 - 1) / 24 - (3 * t ^ 2 + t) / 2) :=
    dvd_mul_of_dvd_right hdvd 24
  have h2s := Int.mul_ediv_cancel' (offset_spec t).2
  have h24p : 24 * (((p : ℤ) ^ 2 - 1) / 24) = (p : ℤ) ^ 2 - 1 :=
    Int.mul_ediv_cancel' ⟨_, (central_mul hp hp5 c hc).symm⟩
  have hval : 24 * (((p : ℤ) ^ 2 - 1) / 24 - (3 * t ^ 2 + t) / 2) =
      ((p : ℤ) ^ 2 - 1) - 12 * (3 * t ^ 2 + t) := by
    linear_combination h24p - 12 * h2s
  rw [hval] at hmul
  have hsq : ((p : ℤ) ^ 2 - 1) - 12 * (3 * t ^ 2 + t) = (p : ℤ) ^ 2 - (6 * t + 1) ^ 2 := by
    ring
  rw [hsq] at hmul
  have hsqdvd : (p : ℤ) ∣ (6 * t + 1) ^ 2 := by
    have hpp : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ (by norm_num)
    have h := dvd_sub hpp hmul
    have heq : (p : ℤ) ^ 2 - ((p : ℤ) ^ 2 - (6 * t + 1) ^ 2) = (6 * t + 1) ^ 2 := by ring
    rwa [heq] at h
  have hdvd1 : (p : ℤ) ∣ 6 * t + 1 := by
    have h1 : p ∣ (6 * t + 1).natAbs ^ 2 := by
      have h2 := Int.natAbs_dvd_natAbs.mpr hsqdvd
      rwa [Int.natAbs_natCast, pow_two, Int.natAbs_mul, ← pow_two] at h2
    have h2 := hp.dvd_of_dvd_pow h1
    exact Int.natCast_dvd.mpr h2
  obtain ⟨k, hk⟩ := hdvd1
  have hbound : |6 * t + 1| < 3 * (p : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [ht1, ht2, hH]
  have hkbound : |k| < 3 := by
    by_contra hcon'
    have h3le : (3 : ℤ) ≤ |k| := le_of_not_gt hcon'
    have hp0' : (0 : ℤ) ≤ (p : ℤ) := by positivity
    have hle : (p : ℤ) * 3 ≤ (p : ℤ) * |k| := mul_le_mul_of_nonneg_left h3le hp0'
    have hp0'' : (0 : ℤ) < (p : ℤ) := by exact_mod_cast h0p
    have habs : |6 * t + 1| = (p : ℤ) * |k| := by rw [hk, abs_mul, abs_of_pos hp0'']
    have hlt : (p : ℤ) * |k| < 3 * (p : ℤ) := by linarith [hbound, habs]
    linarith [hle, hlt]
  have hodd61 : Odd (6 * t + 1) := ⟨3 * t, by ring⟩
  have hoddk : Odd k := by
    rw [hk] at hodd61
    by_contra hcon'
    have hcases := Int.even_or_odd k
    have heven : Even k := by tauto
    have hev : Even ((p : ℤ) * k) := heven.mul_left _
    exact (Int.not_even_iff_odd.mpr hodd61) hev
  have hk1 : k = 1 ∨ k = -1 := by
    obtain ⟨j, hj⟩ := hoddk
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hkbound
    omega
  have hcp := central_eq hp hp5 c hc
  rcases hk1 with rfl | rfl <;> omega

private theorem main {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    qEulerProduct 1 =
        ∑ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase c,
          (-1) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
            ramanujanThetaMonomial (-1) ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat
              ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat +
          (-1) ^ c.natAbs * X ^ ((p ^ 2 - 1) / 24) * qEulerProduct (p ^ 2) ∧
      ∀ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase c,
        ¬ (3 * t ^ 2 + t) / 2 ≡ ((p : ℤ) ^ 2 - 1) / 24 [ZMOD p] := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set H : ℤ := ((p : ℤ) - 1) / 2 with hHdef
  have hH : (p : ℤ) = 2 * H + 1 := by
    have h2dvd : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      obtain ⟨k, hk⟩ := hp_odd
      have hkp : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      exact ⟨(k : ℤ), by linarith [hkp]⟩
    have h2H : 2 * (((p : ℤ) - 1) / 2) = (p : ℤ) - 1 := Int.mul_ediv_cancel' h2dvd
    rw [hHdef]
    linarith [h2H]
  have hcmem : c ∈ Finset.Icc (-H) H := by
    have hcp := central_eq hp hp5 c hc
    rw [Finset.mem_Icc]
    omega
  constructor
  · apply PowerSeries.ext
    intro n
    rw [qEulerProduct_one, coeff_pentagonal, map_add, map_sum]
    have hdecomp := decomp p H hH (hit n) (hit_finite n)
    rw [hdecomp]
    have hcentral : coeff n ((-1 : ℤ⟦X⟧) ^ c.natAbs * X ^ ((p ^ 2 - 1) / 24) *
        qEulerProduct (p ^ 2)) = ∑ᶠ m, hit n (m * (p : ℤ) + c) := by
      rw [← central_offset hp hp5 c hc, ← central_theta hp hp5 c hc]
      exact coeff_class hp_odd hH hcmem n
    have herase := Finset.add_sum_erase (Finset.Icc (-H) H)
      (fun t ↦ ∑ᶠ m, hit n (m * (p : ℤ) + t)) hcmem
    rw [← herase]
    have hsum : (∑ t ∈ (Finset.Icc (-H) H).erase c, ∑ᶠ m, hit n (m * (p : ℤ) + t)) =
        (∑ t ∈ (Finset.Icc (-H) H).erase c,
          coeff n ((-1 : ℤ⟦X⟧) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
            ramanujanThetaMonomial (-1)
              ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat
              ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat)) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (coeff_class hp_odd hH (Finset.mem_of_mem_erase ht) n).symm
    rw [hsum, ← hcentral]
    exact add_comm _ _
  · intro t ht
    rw [Finset.mem_erase] at ht
    exact offset_ne hp hp5 hH c hc ht.2 ht.1

end eulerProduct_p_dissection

open eulerProduct_p_dissection in
/-- **The $p$-dissection of $f_1$.** Let $p \ge 5$ be a prime, let
$f_k = \prod_{m \ge 1} (1 - q^{km})$ for $k \ge 1$, and let
$f(a, b) = \sum_{m \in \mathbb{Z}} a^{m(m+1)/2} b^{m(m-1)/2}$ be Ramanujan's general theta
function. Put $c = (p-1)/6$ if $p \equiv 1 \pmod 6$ and $c = (-p-1)/6$ otherwise. Then, as
integer power series,
$$
f_1 = \sum_{t=-(p-1)/2,\ t \ne c}^{(p-1)/2} (-1)^t q^{(3t^2+t)/2}
f\bigl(-q^{(3p^2+(6t+1)p)/2}, -q^{(3p^2-(6t+1)p)/2}\bigr) +
(-1)^c q^{(p^2-1)/24} f_{p^2}.
$$
Moreover, $(3t^2 + t)/2 \not\equiv (p^2 - 1)/24 \pmod p$ for every integer $t$ with
$-(p-1)/2 \le t \le (p-1)/2$ and $t \ne c$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Lemma 2 (`integers-2025-A72-lem-2`). -/
public theorem eulerProduct_p_dissection (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    let c : ℤ := if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6
    𝔣 1 =
        ∑ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase c,
          (-1) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
            ramanujanThetaMonomial (-1) ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat
              ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat +
          (-1) ^ c.natAbs * X ^ ((p ^ 2 - 1) / 24) * 𝔣 (p ^ 2) ∧
      ∀ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase c,
        ¬ (3 * t ^ 2 + t) / 2 ≡ ((p : ℤ) ^ 2 - 1) / 24 [ZMOD p]
    := by
  intro c
  exact main hp hp5 c rfl

end

end MetaMathlibExt
