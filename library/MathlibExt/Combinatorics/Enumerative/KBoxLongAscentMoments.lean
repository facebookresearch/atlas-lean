/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KBoxPaths
import MathlibExt.Combinatorics.Enumerative.KBoxReturnGF
import MathlibExt.RingTheory.PowerSeries.LagrangeBurmannCoefficient
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Long-ascent moments of box paths

Translate the ascent marker by one: its linear and quadratic coefficients count marked
ascents and unordered pairs of marked ascents. Extract them from the long-ascent functional
equations by Lagrange–Bürmann inversion.
-/

namespace MetaMathlibExt

open PowerSeries Finset

private abbrev P := Polynomial ℤ
private abbrev S := PowerSeries P

private theorem deriv_product {R : Type*} [CommRing R] (f g : PowerSeries R) :
    derivative (f * g) = f * derivative g + g * derivative f := derivative.leibniz f g

-- The coefficient extractor for B = U/(1+U), where U = x(1+U)^{k+1}(U+t).
private theorem marked_coeff {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (t : P) (B U : S)
    (hU : U = X * (1 + U) ^ (k + 1) * (U + C t))
    (hB : B = X * (1 + U) ^ k * (U + C t)) :
    (n : P) * coeff n B = coeff (n - 1) ((1 + X : S) ^ ((k + 1) * n - 2) * (X + C t) ^ n) := by
  let H : S := 1 + X
  let I := invOfUnit H 1
  have hI : H * I = 1 := mul_invOfUnit H 1 (by simp [H])
  have hU0 : constantCoeff U = 0 := by
    calc constantCoeff U = _ := congrArg constantCoeff hU
         _ = 0 := by simp
  have hs := HasSubst.of_constantCoeff_zero' hU0
  let ev := substAlgHom (R := P) hs
  have evH : ev H = 1 + U := by simp [ev, H, substAlgHom_X]
  have evC : ev (C t) = C t := by
    dsimp only [ev]
    rw [coe_substAlgHom, subst_C t]
    rfl
  have evX : ev X = U := by simp [ev, substAlgHom_X]
  have hfix : U = X * subst U (H ^ (k + 1) * (X + C t)) := by
    rw [← coe_substAlgHom hs]
    change U = X * ev _
    rw [map_mul, map_pow, evH, map_add, evX, evC, ← mul_assoc, ← hU]
  have hBU : B * (1 + U) = U := by
    calc B * (1 + U) = _ := congrArg (· * (1 + U)) hB
         _ = X * (1 + U) ^ (k + 1) * (U + C t) := by rw [pow_succ]; ring
         _ = U := hU.symm
  have hunit : (1 + U) * ev I = 1 := by simpa only [map_mul, evH, map_one] using congrArg ev hI
  have evg : subst U (1 - I) = B := by
    rw [← coe_substAlgHom hs]
    change ev (1 - I) = B
    rw [map_sub, map_one]
    linear_combination -hunit - congrArg (· * ev I) hBU + congrArg (B * ·) hunit
  have hd : derivative (1 - I) * H ^ 2 = 1 := by
    have hdI := congrArg derivative hI
    have hdH : derivative H = 1 := by simp [H]
    have hh : derivative (H * I) = H * derivative I + I * derivative H :=
      deriv_product H I
    rw [hh, hdH, derivative_one, mul_one] at hdI
    rw [map_sub, derivative_one, zero_sub]
    linear_combination hI - H * hdI
  have h2 : 2 ≤ (k + 1) * n := by nlinarith
  have hlag := fps_lagrange_burmann_coeff' U (H ^ (k + 1) * (X + C t)) (1 - I) hfix n hn
  rw [evg, mul_pow, ← pow_mul] at hlag
  refine hlag.trans (congrArg (coeff (n - 1)) ?_)
  change derivative (1 - I) * (H ^ ((k + 1) * n) * (X + C t) ^ n) = _
  rw [show H ^ ((k + 1) * n) = H ^ 2 * H ^ ((k + 1) * n - 2) by rw [← pow_add]; congr 1; omega,
    ← mul_assoc, ← mul_assoc, hd, one_mul]

-- Coefficient extraction commutes with expanding a polynomial about marker 1.
private theorem shifted_marker {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n : P) * (∑ w ∈ kBoxPaths k n, (1 + Polynomial.X : P) ^ skewLongAscents w) =
      coeff (n - 1) ((1 + X : S) ^ ((k + 1) * n - 2) *
        ((1 + X) + C (Polynomial.X : P)) ^ n) := by
  let shift : P →+* P := Polynomial.eval₂RingHom Polynomial.C (1 + Polynomial.X)
  let G := PowerSeries.map shift (augmentedKDyckLongAscentGF (k + 1))
  let B := PowerSeries.map shift (kBoxLongAscentGF k)
  have ht : shift Polynomial.X = 1 + Polynomial.X := Polynomial.eval₂_X ..
  obtain ⟨hB, hG⟩ := kBoxLongAscentGF_functional_equations
  have hb := congrArg (PowerSeries.map shift) (hB k hk)
  have hg := congrArg (PowerSeries.map shift) (hG (k + 1) (by omega))
  simp only [map_add, map_one, map_mul, map_pow, map_sub, map_X, map_C, ht] at hb hg
  have hc : (C (1 + Polynomial.X) : S) = 1 + C Polynomial.X := by rw [map_add, map_one]
  rw [← hc] at hb hg
  change B = X * G ^ k * (G - 1 + C (1 + Polynomial.X)) at hb
  change G = 1 + X * G ^ (k + 1) * (G - 1 + C (1 + Polynomial.X)) at hg
  have hu : 1 + (G - 1) = G := by ring
  have h := marked_coeff hk hn (1 + Polynomial.X) B (G - 1)
    (by rw [hu]; linear_combination hg) (by rwa [hu])
  have hcoeff : coeff n B = ∑ w ∈ kBoxPaths k n, (1 + Polynomial.X : P) ^ skewLongAscents w := by
    simp only [B, PowerSeries.coeff_map, kBoxLongAscentGF, coeff_mk,
      ite_eq_right (by omega : n ≠ 0), map_sum, map_pow, ht]
  rw [hcoeff] at h
  rwa [show (X + C (1 + Polynomial.X) : S) = (1 + X) + C Polynomial.X by rw [hc]; ring] at h

private theorem coeff_one_add_pow {R : Type*} [CommRing R] (a m : ℕ) :
    coeff m ((1 + X : PowerSeries R) ^ a) = (a.choose m : R) := by
  calc
    _ = coeff m (((1 + Polynomial.X : Polynomial R) ^ a).toPowerSeries) := by simp
    _ = _ := (Polynomial.coeff_coe _ _).trans (Polynomial.coeff_one_add_X_pow R a m)

-- Take the d-th marker coefficient after expanding the final power binomially.
private theorem marker_coefficient (a n m d : ℕ) :
    (coeff m ((1 + X : S) ^ a * ((1 + X) + C (Polynomial.X : P)) ^ n)).coeff d =
      (n.choose d : ℤ) * (a + (n - d)).choose m := by
  let H : S := 1 + X
  change (coeff m (H ^ a * (H + C (Polynomial.X : P)) ^ n)).coeff d = _
  rw [add_comm H _, add_pow (C (Polynomial.X : P)) H n, Finset.mul_sum, map_sum,
    Polynomial.finsetSum_coeff]
  have term (j : ℕ) :
      (coeff m (H ^ a * ((C (Polynomial.X : P)) ^ j * H ^ (n - j) * (n.choose j : S)))).coeff d =
        if d = j then (n.choose j : ℤ) * (a + (n - j)).choose m else 0 := by
    have hrewrite : H ^ a * ((C (Polynomial.X : P)) ^ j * H ^ (n - j) * (n.choose j : S)) =
        C (((n.choose j : ℤ) : P) * Polynomial.X ^ j) * H ^ (a + (n - j)) := by
      rw [map_mul, map_pow, pow_add]
      simp only [Int.cast_natCast, map_natCast]
      ring
    rw [hrewrite, coeff_C_mul, coeff_one_add_pow]
    rw [show (((n.choose j : ℤ) : P) * Polynomial.X ^ j * ((a + (n - j)).choose m : P)) =
        Polynomial.C ((n.choose j : ℤ) * (a + (n - j)).choose m) * Polynomial.X ^ j by
      simp; ring, Polynomial.coeff_C_mul_X_pow]
  simp only [term]
  by_cases hd : d ≤ n
  · simp [hd]
  · simp [hd, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hd)]

-- Marking d of a path's ascents contributes choose(la,d), not la^d.
private theorem binomial_moment {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (d : ℕ) :
    n * ∑ w ∈ kBoxPaths k n, (skewLongAscents w).choose d =
      n.choose d * (((k + 1) * n - 2) + (n - d)).choose (n - 1) := by
  have h := congrArg (fun p : P => p.coeff d) (shifted_marker hk hn)
  change (((n : P) * _) : P).coeff d = _ at h
  rw [show (n : P) = Polynomial.C (n : ℤ) by simp, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, marker_coefficient] at h
  simp only [Polynomial.coeff_one_add_X_pow] at h
  exact_mod_cast h

private theorem two_mul_choose_two (s : ℕ) : 2 * s.choose 2 = s * (s - 1) := by
  cases s with
  | zero => decide
  | succ s => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq s 1).symm

/-- **Long ascents of box paths: sum and sum of squares.** Let $k \ge 1$ and $n \ge 1$, let
$B_n^{(k)}$ be the set of $k$-box paths of size $n$, and for a path $w$ let $\mathrm{la}(w)$ be
its number of long ascents. Then
$$\sum_{w \in B_n^{(k)}} \mathrm{la}(w) = \binom{(k+2)n-3}{n-1}$$
and
$$\bigl((k+2)n-3\bigr) \sum_{w \in B_n^{(k)}} \mathrm{la}(w)^2 =
\bigl((k+1)n^2-n-1\bigr) \binom{(k+2)n-3}{n-1}.$$

The source states the second identity divided by $(k+2)n-3$, that is, with the sum of
$\mathrm{la}(w)^2$ equal to $\frac{(k+1)n^2-n-1}{(k+2)n-3}\binom{(k+2)n-3}{n-1}$; at $k = n = 1$
the cleared form reads $0 = 0$.

Source: Zhang and Zhuang, *A Subfamily of Skew Dyck Paths Related to `k`-ary
Trees*, Journal of Integer Sequences 27 (2024), Article 24.2.4, Lemma 17 (p. 19)
(`jis-2024-24.2.4-lem-17`). -/
public theorem sum_kBoxPaths_longAscents {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ w ∈ kBoxPaths k n, skewLongAscents w = ((k + 2) * n - 3).choose (n - 1) ∧
      ((k + 2) * n - 3) * ∑ w ∈ kBoxPaths k n, skewLongAscents w ^ 2 =
        ((k + 1) * n ^ 2 - n - 1) * ((k + 2) * n - 3).choose (n - 1) := by
  let M := (k + 2) * n - 3
  have hA : 2 ≤ (k + 1) * n := by nlinarith
  have hM : (k + 1) * n - 2 + (n - 1) = M := by dsimp [M]; simp only [Nat.add_mul]; omega
  have first := binomial_moment hk hn 1
  simp only [Nat.choose_one_right, hM] at first
  have h₁ := Nat.eq_of_mul_eq_mul_left hn first
  refine ⟨h₁, ?_⟩
  have factorial := binomial_moment hk hn 2
  have raw (s : ℕ) : s ^ 2 = s + 2 * s.choose 2 := by
    rw [two_mul_choose_two]
    cases s with
    | zero => simp
    | succ s => simp; ring
  have twice : 2 * ∑ w ∈ kBoxPaths k n, (skewLongAscents w).choose 2 =
      (n - 1) * (((k + 1) * n - 2) + (n - 2)).choose (n - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      _ = 2 * (n * ∑ w ∈ kBoxPaths k n, (skewLongAscents w).choose 2) := by ac_rfl
      _ = _ := by rw [factorial, ← Nat.mul_assoc, two_mul_choose_two]; ac_rfl
  simp_rw [fun w => raw (skewLongAscents w)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, twice]
  by_cases hn1 : n = 1
  · subst n
    simp [M]
  · have hn2 : 2 ≤ n := by omega
    have hN : (k + 1) * n - 2 + (n - 2) + 1 = M := by omega
    let N := (k + 1) * n - 2 + (n - 2)
    change M * (M.choose (n - 1) + (n - 1) * N.choose (n - 1)) =
      ((k + 1) * n ^ 2 - n - 1) * M.choose (n - 1)
    have hchoose := Nat.choose_mul_succ_eq N (n - 1)
    change N + 1 = M at hN
    rw [hN] at hchoose
    have hfactor : M + (n - 1) * (M - (n - 1)) = (k + 1) * n ^ 2 - n - 1 := by
      have hmn : n - 1 ≤ M := by omega
      have hm : M + 3 = (k + 2) * n := by dsimp [M]; omega
      have hlarge : n + 1 ≤ (k + 1) * n ^ 2 := by nlinarith [Nat.mul_self_le_mul_self hn]
      rw [show (k + 1) * n ^ 2 - n - 1 = (k + 1) * n ^ 2 - (n + 1) by omega]
      zify [hmn, hn, hlarge] at hm ⊢
      linear_combination (n : ℤ) * hm
    rw [← hfactor, Nat.mul_add, Nat.add_mul]
    congr 1
    calc
      _ = (n - 1) * (N.choose (n - 1) * M) := by ac_rfl
      _ = _ := by rw [hchoose]; ac_rfl

-- Unlike the translated marker used for moments, the ordinary marker selects paths
-- with exactly two long ascents. In the binomial expansion only the term of marker
-- degree two survives; its power of the size variable leaves just a linear coefficient.
private theorem two_marker_coefficient (a n : ℕ) (hn : 1 ≤ n) :
    (coeff n ((1 + X : S) ^ a * (X + C (Polynomial.X : P)) ^ (n + 1))).coeff 2 =
      ((n + 1).choose 2 : ℤ) * a := by
  let H : S := 1 + X
  change (coeff n (H ^ a * (X + C (Polynomial.X : P)) ^ (n + 1))).coeff 2 = _
  rw [add_comm X (C (Polynomial.X : P)), add_pow (C (Polynomial.X : P)) X (n + 1),
    Finset.mul_sum, map_sum, Polynomial.finsetSum_coeff]
  have term (j : ℕ) :
      (coeff n (H ^ a * ((C (Polynomial.X : P)) ^ j * X ^ (n + 1 - j) *
        ((n + 1).choose j : S)))).coeff 2 =
        if 2 = j then ((n + 1).choose 2 : ℤ) * a else 0 := by
    have hrewrite : H ^ a * ((C (Polynomial.X : P)) ^ j * X ^ (n + 1 - j) *
        ((n + 1).choose j : S)) =
        C (((((n + 1).choose j : ℕ) : ℤ) : P) * Polynomial.X ^ j) *
          (H ^ a * X ^ (n + 1 - j)) := by
      rw [map_mul, map_pow]
      simp only [Int.cast_natCast, map_natCast]
      ring
    rw [hrewrite, coeff_C_mul, coeff_mul_X_pow']
    by_cases hle : n + 1 - j ≤ n
    · rw [ite_eq_left hle, coeff_one_add_pow]
      rw [show ((((n + 1).choose j : ℤ) : P) * Polynomial.X ^ j *
          (a.choose (n - (n + 1 - j)) : P)) =
          Polynomial.C (((n + 1).choose j : ℤ) * a.choose (n - (n + 1 - j))) *
            Polynomial.X ^ j by simp; ring, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : 2 = j
      · subst j
        rw [show n - (n + 1 - 2) = 1 by omega, Nat.choose_one_right, ite_eq_left rfl]
      · simp [hj]
    · have hj : 2 ≠ j := by omega
      simp [hle, hj]
  have hmem : 2 ∈ Finset.range (n + 1 + 1) := Finset.mem_range.mpr (by omega)
  simp only [term, Finset.sum_ite_eq, ite_eq_left hmem]

-- Specialize the Lagrange–Bürmann extraction of Zhang and Zhuang (Theorem 13)
-- to size n + 1 and marker degree two, as in the derivation of Theorem 15.
private theorem twice_card_two_longAscents {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    2 * ((kBoxPaths k (n + 1)).filter fun w => skewLongAscents w = 2).card =
      n * ((k + 1) * (n + 1) - 2) := by
  let G := augmentedKDyckLongAscentGF (k + 1)
  obtain ⟨hB, hG⟩ := kBoxLongAscentGF_functional_equations
  have hb := hB k hk
  have hg := hG (k + 1) (by omega)
  change kBoxLongAscentGF k = X * G ^ k * (G - 1 + C Polynomial.X) at hb
  change G = 1 + X * G ^ (k + 1) * (G - 1 + C Polynomial.X) at hg
  have hu : 1 + (G - 1) = G := by ring
  have h := marked_coeff hk (by omega : 1 ≤ n + 1) Polynomial.X (kBoxLongAscentGF k) (G - 1)
    (by rw [hu]; linear_combination hg) (by rwa [hu])
  rw [kBoxLongAscentGF, coeff_mk, ite_eq_right (by omega : n + 1 ≠ 0), Nat.add_sub_cancel] at h
  have htwo := congrArg (fun p : P => p.coeff 2) h
  change (((n + 1 : ℕ) : P) * _).coeff 2 = _ at htwo
  rw [show ((n + 1 : ℕ) : P) = Polynomial.C ((n + 1 : ℕ) : ℤ) by simp,
    Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, two_marker_coefficient _ _ hn] at htwo
  simp only [Polynomial.coeff_X_pow, eq_comm (a := 2), Finset.sum_boole] at htwo
  have hcount : (n + 1) * ((kBoxPaths k (n + 1)).filter fun w => skewLongAscents w = 2).card =
      (n + 1).choose 2 * ((k + 1) * (n + 1) - 2) := by exact_mod_cast htwo
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1)
  calc
    _ = 2 * ((n + 1) * ((kBoxPaths k (n + 1)).filter fun w => skewLongAscents w = 2).card) :=
      by ac_rfl
    _ = _ := by rw [hcount, ← Nat.mul_assoc, two_mul_choose_two, Nat.add_sub_cancel, mul_assoc]

/-- **Second polygonal numbers count box paths with two long ascents.** Let $K \ge 4$ and
$n \ge 1$. Then $n\bigl((K-2)n + (K-4)\bigr)$ is twice the number of $(K-3)$-box paths of size
$n + 1$ with exactly two long ascents (maximal runs of at least two $U$ steps). Equivalently,
the $n$th second $K$-gonal number $n\bigl((K-2)n + (K-4)\bigr)/2$, the $K$-gonal formula
$m\bigl((K-2)m - (K-4)\bigr)/2$ at $m = -n$, equals this number of paths.

The source states this for $K \ge 3$, where the case $K = 3$ uses its convention for $0$-box
paths.

Source: Zhang and Zhuang, *A Subfamily of Skew Dyck Paths Related to `k`-ary
Trees*, Journal of Integer Sequences 27 (2024), Article 24.2.4, Theorem 15
(`jis-2024-24.2.4-thm-15`). -/
public theorem second_polygonal_eq_card_kBoxPaths_two_longAscents {K n : ℕ}
    (hK : 4 ≤ K) (hn : 1 ≤ n) :
    n * ((K - 2) * n + (K - 4)) =
      2 * ((kBoxPaths (K - 3) (n + 1)).filter fun w => skewLongAscents w = 2).card := by
  rw [twice_card_two_longAscents (by omega : 1 ≤ K - 3) hn]
  have hK' : K - 3 + 1 = K - 2 := by omega
  have hsum : (K - 2) * n + (K - 4) = (K - 3 + 1) * (n + 1) - 2 := by
    rw [hK', Nat.mul_add, Nat.mul_one, Nat.add_sub_assoc (by omega : 2 ≤ K - 2)]
    congr 1
  rw [hsum]

end MetaMathlibExt
