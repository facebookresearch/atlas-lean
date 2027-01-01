/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.CoprimePrimeSquareCubeSplit
public import MathlibExt.NumberTheory.CubeFactorGCD
public import MathlibExt.NumberTheory.CubeSubCube
public import MathlibExt.NumberTheory.CubeSubMulCube
public import MathlibExt.NumberTheory.CubeSubTwoMulCube
public import MathlibExt.NumberTheory.PrimeGCDCubeSplit
public import MathlibExt.NumberTheory.SqAddAddOneEqThreeMulCube
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime squares times cubes on either side of a cube

`MetaMathlibExt.not_cube_sub_one_eq_prime_sq_mul_cube_and_cube_add_one` rules out
simultaneous representations of `x ^ 3 - 1` and `x ^ 3 + 1` as prime squares
times integer cubes. The proof uses the gcds of the linear and quadratic
factors, gaps between cubes, and a descent in the Eisenstein integers.
-/

namespace MetaMathlibExt

private theorem gcd_three_cases (x : ℤ) : Int.gcd x 3 = 1 ∨ Int.gcd x 3 = 3 :=
  (Nat.dvd_prime Nat.prime_three).mp
    (Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_right x 3))

private theorem gcd_three_eq_one {x : ℤ} (h : ¬ (3 : ℤ) ∣ x) : Int.gcd x 3 = 1 :=
  (gcd_three_cases x).resolve_right fun he ↦ h (by simpa [he] using Int.gcd_dvd_left x 3)

private theorem odd_cube : Odd (3 : ℕ) := by decide

namespace Eisenstein

open NumberField IsCyclotomicExtension.Rat.Three

private abbrev K := CyclotomicField 3 ℚ

private abbrev E := 𝓞 K

private instance instCyclotomic : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

private instance instNumberField : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K

private instance instPrincipal : IsPrincipalIdealRing E := IsCyclotomicExtension.Rat.three_pid K

private theorem root_spec : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ K

private noncomputable abbrev ζ : E := root_spec.toInteger

private theorem root_quadratic : ζ ^ 2 + ζ + 1 = 0 := eta_sq_add_eta_add_one root_spec

/-- The Eisenstein integer $a + b\zeta$ for integers $a,b$, where $\zeta$ is the distinguished
primitive cube root of unity in the third cyclotomic field over $\mathbb{Q}$. -/
@[expose] public noncomputable def pair (a b : ℤ) : 𝓞 (CyclotomicField 3 ℚ) :=
  letI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  a + b * (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger

private noncomputable def basis : Module.Basis (Fin 2) ℤ E :=
  root_spec.integralPowerBasis.basis.reindex
    (finCongr (root_spec.integralPowerBasis_dim.trans (Nat.totient_prime Nat.prime_three)))

private theorem basis_apply (i : Fin 2) : basis i = ζ ^ i.val := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.coe_basis, root_spec.integralPowerBasis_gen]
  rfl

/-- Every algebraic integer in the third cyclotomic field over $\mathbb{Q}$ is $a+b\zeta$ for
some integers $a,b$, where $\zeta$ is the distinguished primitive cube root of unity. -/
public theorem exists_pair (z : 𝓞 (CyclotomicField 3 ℚ)) : ∃ a b : ℤ, z = pair a b := by
  refine ⟨basis.repr z 0, basis.repr z 1, ?_⟩
  conv_lhs => rw [← basis.sum_repr z]
  simp [Fin.sum_univ_two, basis_apply, pair, Algebra.smul_def]

/-- Let $\zeta$ be the distinguished primitive cube root of unity in the third cyclotomic field
over $\mathbb{Q}$. If $a+b\zeta=c+d\zeta$ for integers $a,b,c,d$, then $a=c$ and $b=d$. -/
public theorem pair_eq {a b c d : ℤ} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have coords (a b : ℤ) : pair a b = a • basis 0 + b • basis 1 := by
    simp [basis_apply, pair, Algebra.smul_def]
  rw [coords, coords] at h
  have h₀ := congrArg (fun z : E ↦ basis.repr z 0) h
  have h₁ := congrArg (fun z : E ↦ basis.repr z 1) h
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply] at h₀ h₁
  exact ⟨by simpa using h₀, by simpa using h₁⟩

private theorem pair_cube (r s : ℤ) :
    pair r s ^ 3 = pair (r ^ 3 - 3 * r * s ^ 2 + s ^ 3) (3 * r * s * (r - s)) := by
  have h₃ : ζ ^ 3 = 1 := root_spec.toInteger_cube_eq_one
  unfold pair
  push_cast
  linear_combination 3 * (r : E) * (s : E) ^ 2 * root_quadratic + (s : E) ^ 3 * h₃

private theorem neg_pair (a b : ℤ) : -pair a b = pair (-a) (-b) := by
  unfold pair
  push_cast
  ring

private theorem pair_mul_root (a b : ℤ) : pair a b * ζ = pair (-b) (a - b) := by
  unfold pair
  push_cast
  linear_combination (b : E) * root_quadratic

private theorem pair_mul_root_sq (a b : ℤ) : pair a b * ζ ^ 2 = pair (b - a) (-a) := by
  rw [pow_two, ← mul_assoc, pair_mul_root, pair_mul_root]
  congr 1 <;> ring

private theorem coprime_pair {a b : ℤ} (hab : IsCoprime a b)
    (ha : ¬ (3 : ℤ) ∣ a) (hb : (3 : ℤ) ∣ b) :
    IsCoprime (pair a b) (pair (a - b) (-b)) := by
  let N := a ^ 2 - a * b + b ^ 2
  have hN : (N : E) = pair a b * pair (a - b) (-b) := by
    unfold N pair
    push_cast
    linear_combination (b : E) ^ 2 * root_quadratic
  have hN3 : ¬ (3 : ℤ) ∣ N := by
    intro h
    apply ha
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd N 3).mpr h
    have hbzero := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mpr hb
    have ha' : (a : ZMod 3) ^ 2 = 0 := by simpa [N, hbzero] using hzero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp
      (eq_zero_of_pow_eq_zero ha')
  obtain ⟨u, v, huv⟩ := hab
  have huv' : (u : E) * a + (v : E) * b = 1 := by exact_mod_cast huv
  obtain ⟨i, j, hij⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (gcd_three_eq_one hN3)
  have hij' : (i : E) * N + (j : E) * 3 = 1 := by exact_mod_cast hij
  let δ : E := 2 * ζ + 1
  let c : E := v - u * ζ
  -- The conjugate factors generate both their norm and the square root of `-3`.
  have hδ : (δ * u + c) * pair a b - c * pair (a - b) (-b) = δ := by
    unfold δ c pair
    push_cast
    linear_combination (2 * ζ + 1) * huv'
  have hδsq : δ ^ 2 = -3 := by
    unfold δ
    linear_combination 4 * root_quadratic
  refine ⟨(i : E) * pair (a - b) (-b) - j * δ * (δ * u + c), j * δ * c, ?_⟩
  rw [hN, ← neg_neg (3 : E), ← hδsq] at hij'
  linear_combination hij' - (j : E) * δ * hδ

private theorem eq_cube_of_norm_cube {a b n : ℤ} (hab : IsCoprime a b)
    (ha : ¬ (3 : ℤ) ∣ a) (hb : (3 : ℤ) ∣ b) (h : a ^ 2 - a * b + b ^ 2 = n ^ 3) :
    ∃ r s : ℤ, IsCoprime r s ∧ a = r ^ 3 - 3 * r * s ^ 2 + s ^ 3 ∧
      b = 3 * r * s * (r - s) := by
  have hprod : pair a b * pair (a - b) (-b) = (n : E) ^ 3 := by
    have hc : ((a ^ 2 - a * b + b ^ 2 : ℤ) : E) = (n : E) ^ 3 := by exact_mod_cast h
    push_cast at hc
    unfold pair
    push_cast
    linear_combination hc - (b : E) ^ 2 * root_quadratic
  obtain ⟨z, ε, he⟩ := exists_associated_pow_of_mul_eq_pow' (coprime_pair hab ha hb) hprod
  have hex : ∃ w : E, pair a b = w ^ 3 := by
    obtain ⟨r, s, hr⟩ := exists_pair z
    let A := r ^ 3 - 3 * r * s ^ 2 + s ^ 3
    let B := 3 * r * s * (r - s)
    have hz : z ^ 3 = pair A B := by rw [hr, pair_cube]
    have hB : (3 : ℤ) ∣ B := ⟨r * s * (r - s), by dsimp [B]; ring⟩
    -- A nontrivial rotation cannot preserve divisibility of the second coordinate by three.
    have hε := IsCyclotomicExtension.Rat.Three.Units.mem root_spec ε
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with hε | hε | hε | hε | hε | hε
    · exact ⟨z, by simpa only [hε, Units.val_one, mul_one] using he.symm⟩
    · refine ⟨-z, ?_⟩
      rw [odd_cube.neg_pow]
      simpa only [hε, Units.val_neg, Units.val_one, mul_neg_one] using he.symm
    all_goals
      exfalso
      rw [hε] at he
      simp only [Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at he
      rw [hz] at he
    · have he' := pair_eq ((pair_mul_root A B).symm.trans he)
      exact ha (he'.1 ▸ dvd_neg.mpr hB)
    · rw [mul_neg, pair_mul_root, neg_pair] at he
      have he' := pair_eq he
      omega
    · have he' := pair_eq ((pair_mul_root_sq A B).symm.trans he)
      exact ha (he'.1 ▸ dvd_sub hB (dvd_neg.mp (he'.2.symm ▸ hb)))
    · rw [mul_neg, pair_mul_root_sq, neg_pair] at he
      have he' := pair_eq he
      omega
  obtain ⟨w, hw⟩ := hex
  obtain ⟨r, s, hr⟩ := exists_pair w
  rw [hr, pair_cube] at hw
  obtain ⟨ha', hb'⟩ := pair_eq hw
  have hcop : IsCoprime r s := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hrg := Int.gcd_dvd_left r s
    have hsg := Int.gcd_dvd_right r s
    have hga : (Int.gcd r s : ℤ) ∣ a := by
      rw [ha']
      exact dvd_add (dvd_sub (dvd_pow hrg (by decide)) ((hrg.mul_left 3).mul_right _))
        (dvd_pow hsg (by decide))
    have hgb : (Int.gcd r s : ℤ) ∣ b := by
      rw [hb']
      exact ((hrg.mul_left 3).mul_right s).mul_right _
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp ((isUnit_iff_dvd_one).mp
      (hab.isUnit_of_dvd' hga hgb)))
  exact ⟨r, s, hcop, ha', hb'⟩

end Eisenstein

private theorem coprime_sub_right {u v : ℤ} (h : IsCoprime u v) : IsCoprime u (u - v) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a + b, -b, by linear_combination hab⟩

private theorem cubes_of_three_dvd_first {x y z w : ℤ}
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (h : x * y * z = 3 * w ^ 3) (hx : (3 : ℤ) ∣ x) :
    ∃ a b c : ℤ, x = 3 * a ^ 3 ∧ y = b ^ 3 ∧ z = c ^ 3 := by
  obtain ⟨t, ht⟩ := hx
  have htprod : t * (y * z) = w ^ 3 := by
    rw [ht] at h
    apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
    linear_combination h
  rw [ht] at hxy hxz
  have hty := hxy.of_mul_left_right
  have htz := hxz.of_mul_left_right
  obtain ⟨⟨a, ha⟩, ⟨m, hm⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd (hty.mul_right htz) odd_cube htprod
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hyz odd_cube hm
  exact ⟨a, b, c, by rw [ht, ha], hb, hc⟩

private theorem three_mul_cube_of_product {r s w : ℤ} (hcop : IsCoprime r s) (hw : w ≠ 0)
    (h : r * s * (r - s) = 3 * w ^ 3) :
    ∃ u v c : ℤ, IsCoprime u v ∧ u ^ 3 - v ^ 3 = 3 * c ^ 3 ∧
      c ≠ 0 ∧ c.natAbs ≤ w.natAbs := by
  have hrs := coprime_sub_right hcop
  have hsr : IsCoprime s (r - s) := by
    simpa only [neg_sub] using (coprime_sub_right hcop.symm).neg_right
  have primeThree : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hd : (3 : ℤ) ∣ r * s * (r - s) := ⟨_, h⟩
  have rootCop {u v : ℤ} (h : IsCoprime (u ^ 3) (v ^ 3)) : IsCoprime u v :=
    (h.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide))
  have bound {a b c : ℤ} (he : 3 * a ^ 3 * b ^ 3 * c ^ 3 = 3 * w ^ 3) :
      a ≠ 0 ∧ a.natAbs ≤ w.natAbs := by
    have hw' : w = a * (b * c) := odd_cube.pow_injective (by
      change w ^ 3 = (a * (b * c)) ^ 3
      apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
      linear_combination -he)
    have ha : a ≠ 0 := left_ne_zero_of_mul (hw' ▸ hw)
    have hbc : b * c ≠ 0 := right_ne_zero_of_mul (hw' ▸ hw)
    refine ⟨ha, ?_⟩
    rw [hw', Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hbc)
  rcases primeThree.dvd_or_dvd hd with hd | hd
  · rcases primeThree.dvd_or_dvd hd with hr | hs
    · obtain ⟨a, u, v, ha, hu, hv⟩ := cubes_of_three_dvd_first hcop hrs hsr h hr
      have huv : IsCoprime u v := rootCop (by rwa [hv, hu] at hsr)
      have he : u ^ 3 - (-v) ^ 3 = 3 * a ^ 3 := by linear_combination ha - hu - hv
      exact ⟨u, -v, a, huv.neg_right, he, bound (by rwa [hv, hu, ha] at h)⟩
    · have hp : s * r * (r - s) = 3 * w ^ 3 := by simpa only [mul_comm s r] using h
      obtain ⟨a, u, v, ha, hu, hv⟩ := cubes_of_three_dvd_first hcop.symm hsr hrs hp hs
      have huv : IsCoprime u v := rootCop (by rwa [hv, hu] at hrs)
      have he : u ^ 3 - v ^ 3 = 3 * a ^ 3 := by linear_combination ha - hu + hv
      exact ⟨u, v, a, huv, he, bound (by rwa [hv, hu, ha] at hp)⟩
  · have hp : (r - s) * r * s = 3 * w ^ 3 := by linear_combination h
    obtain ⟨a, u, v, ha, hu, hv⟩ := cubes_of_three_dvd_first hrs.symm hsr.symm hcop hp hd
    have huv : IsCoprime u v := rootCop (by rwa [hu, hv] at hcop)
    have he : u ^ 3 - v ^ 3 = 3 * a ^ 3 := by linear_combination ha - hu + hv
    exact ⟨u, v, a, huv, he, bound (by rwa [ha, hu, hv] at hp)⟩

private theorem cube_sub_eq_three_mul_cube_descent (m : ℕ) (u v w : ℤ)
    (hm : w.natAbs = m) (hw : w ≠ 0) (hcop : IsCoprime u v) (h : u ^ 3 - v ^ 3 = 3 * w ^ 3) :
    False := by
  induction m using Nat.strong_induction_on generalizing u v w with
  | ind m ih =>
    have hmod := congrArg (fun n : ℤ ↦ (n : ZMod 9)) h
    push_cast at hmod
    have table : ∀ x y z : ZMod 9, x ^ 3 - y ^ 3 = 3 * z ^ 3 →
        3 * z = 0 ∧ 3 * (x - y) = 0 := by decide
    obtain ⟨hw3, huv3⟩ := table _ _ _ hmod
    have dvd9 {x : ℤ} (hx : 3 * (x : ZMod 9) = 0) : (9 : ℤ) ∣ 3 * x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact hx)
    have hwd : (3 : ℤ) ∣ w := by have := dvd9 hw3; omega
    have huv : (3 : ℤ) ∣ u - v := by
      have := dvd9 (x := u - v) (by push_cast; exact huv3)
      omega
    obtain ⟨t, ht⟩ := huv
    -- Remove the ramified factor from the quadratic factor of the difference of cubes.
    let N := v ^ 2 + (u - v) * (v + t)
    have hN : (u - v) * N = w ^ 3 := by
      dsimp [N]
      apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
      linear_combination h - (u - v) ^ 2 * ht
    have hv : ¬ (3 : ℤ) ∣ v := by
      intro hv
      have hu : (3 : ℤ) ∣ u := by omega
      exact (by decide : ¬ IsUnit (3 : ℤ)) (hcop.isUnit_of_dvd' hu hv)
    have hvN : ¬ (3 : ℤ) ∣ N := by
      intro hN3
      apply hv
      have hsq : (3 : ℤ) ∣ v ^ 2 := by
        have hdiff : (3 : ℤ) ∣ u - v := ⟨t, ht⟩
        have hmul := hdiff.mul_right (v + t)
        simpa [N] using dvd_sub hN3 hmul
      exact (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow hsq
    have ht9 : (9 : ℤ) ∣ t := by
      have hd : (27 : ℤ) ∣ w ^ 3 := by
        obtain ⟨j, hj⟩ := hwd
        exact ⟨j ^ 3, by rw [hj]; ring⟩
      rw [← hN] at hd
      have hc' : IsCoprime ((3 : ℤ) ^ 3) N :=
        (Int.isCoprime_iff_gcd_eq_one.mpr (gcd_three_eq_one hvN)).symm.pow_left
      have hm := hc'.dvd_of_dvd_mul_right (by norm_num at hd ⊢; exact hd)
      norm_num at hm
      omega
    have hcop' := (coprime_sub_right hcop.symm).neg_right
    rw [neg_sub] at hcop'
    have hcopN : IsCoprime (u - v) N := hcop'.symm.pow_right.add_mul_left_right _
    obtain ⟨⟨d, hd⟩, ⟨n, hn⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcopN odd_cube hN
    have he : w = d * n := odd_cube.pow_injective (by
      change w ^ 3 = (d * n) ^ 3
      rw [mul_pow, ← hd, ← hn, hN])
    have ha : ¬ (3 : ℤ) ∣ u - t := by
      intro hdiv
      apply hv
      omega
    have hpair : IsCoprime (u - t) t := by
      obtain ⟨i, j, hij⟩ := hcop
      exact ⟨i + j, i - 2 * j, by linear_combination hij + j * ht⟩
    obtain ⟨r, s, hrs, -, hs⟩ := Eisenstein.eq_cube_of_norm_cube hpair ha (by omega)
      (n := n) (by linear_combination hn + (u - t) * ht)
    have hd3 : (3 : ℤ) ∣ d := by
      apply (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow (n := 3)
      rw [← hd, ht]
      exact dvd_mul_right _ _
    obtain ⟨k, hk⟩ := hd3
    have hprod : r * s * (r - s) = 3 * k ^ 3 := by
      rw [hk] at hd
      apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
      linear_combination hd - ht - 3 * hs
    have hk0 : k ≠ 0 := by intro hz; simp [he, hk, hz] at hw
    have hn0 : n ≠ 0 := by intro hz; simp [he, hz] at hw
    -- The old right-hand root is `3 * k * n`, so splitting the new product decreases it.
    have hsize : k.natAbs < m := by
      rw [← hm, he, hk, Int.natAbs_mul, Int.natAbs_mul]
      have hle := Nat.le_mul_of_pos_right (3 * k.natAbs) (Int.natAbs_pos.mpr hn0)
      have hkpos := Int.natAbs_pos.mpr hk0
      change 3 * k.natAbs ≤ _ at hle
      change k.natAbs < 3 * k.natAbs * n.natAbs
      omega
    obtain ⟨a, b, c, hab, heq, hc0, hcle⟩ := three_mul_cube_of_product hrs hk0 hprod
    exact ih c.natAbs (lt_of_le_of_lt hcle hsize) a b c rfl hc0 hab heq

private theorem quadratic_cube_with_nine_mul_cube {x w c : ℤ}
    (h : x ^ 2 + x + 1 = w ^ 3) (hc : x + 1 = 9 * c ^ 3) : x = -1 := by
  have hcop : IsCoprime (1 : ℤ) (x + 1) := ⟨1, 0, by ring⟩
  obtain ⟨r, s, hrs, -, hs⟩ := Eisenstein.eq_cube_of_norm_cube (n := w) hcop
    (by decide) (by rw [hc]; exact ⟨3 * c ^ 3, by ring⟩) (by linear_combination h)
  by_contra hx
  have hc0 : c ≠ 0 := by intro hz; subst c; simp at hc; omega
  have hprod : r * s * (r - s) = 3 * c ^ 3 := by
    apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
    linear_combination hc - hs
  obtain ⟨a, b, k, hab, heq, hk0, -⟩ := three_mul_cube_of_product hrs hc0 hprod
  exact cube_sub_eq_three_mul_cube_descent k.natAbs a b k rfl hk0 hab heq

private theorem split_sub {p : ℕ} (hp : p.Prime) {x a : ℤ}
    (h : x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3) (h3 : ¬ (3 : ℤ) ∣ x - 1) :
    (∃ u : ℤ, x - 1 = u ^ 3) ∨ ∃ v : ℤ, x ^ 2 + x + 1 = v ^ 3 := by
  have hprod : (x - 1) * (x ^ 2 + x + 1) = (p : ℤ) ^ 2 * a ^ 3 := by linear_combination h
  have hcop := (gcd_sub_one_sq_add_add_one x).1.trans (gcd_three_eq_one h3)
  obtain ⟨u, v, huv | huv⟩ := cube_split_of_mul_eq_prime_sq_mul_cube_of_gcd_eq_one hp hprod hcop
  · exact Or.inl ⟨u, huv.1⟩
  · exact Or.inr ⟨v, huv.2⟩

private theorem neg_sub_eq {p : ℕ} {x a : ℤ} (h : x ^ 3 + 1 = (p : ℤ) ^ 2 * a ^ 3) :
    (-x) ^ 3 - 1 = (p : ℤ) ^ 2 * (-a) ^ 3 := by linear_combination -h

private theorem neg_add_eq {p : ℕ} {x a : ℤ} (h : x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3) :
    (-x) ^ 3 + 1 = (p : ℤ) ^ 2 * (-a) ^ 3 := by linear_combination -h

private theorem lt_cube_succ {u v : ℤ} (h : u ^ 3 < v ^ 3) : (u + 1) ^ 3 ≤ v ^ 3 :=
  odd_cube.pow_le_pow.mpr (by have := odd_cube.pow_lt_pow.mp h; omega)

private theorem quad_of_cube_ne_cube {u v : ℤ} (hu : 1 ≤ u) :
    (u ^ 3) ^ 2 + u ^ 3 + 1 ≠ v ^ 3 := by
  intro h
  have hlo : (u ^ 2) ^ 3 < v ^ 3 := by rw [← h]; nlinarith [pow_nonneg (by omega : 0 ≤ u) 3]
  have hhi := lt_cube_succ hlo
  rw [← h] at hhi
  have hh := mul_nonneg (pow_nonneg (by omega : 0 ≤ u) 3) (by omega : 0 ≤ u - 1)
  nlinarith [sq_nonneg u]

private theorem no_solution_three_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x a b : ℤ} (hx : 2 ≤ x) (hx3 : (3 : ℤ) ∣ x)
    (h₁ : x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3) (h₂ : x ^ 3 + 1 = (q : ℤ) ^ 2 * b ^ 3) :
    False := by
  obtain ⟨u, hu⟩ | ⟨u, hu⟩ := split_sub hp h₁ (by omega)
  all_goals obtain ⟨v, hv⟩ | ⟨v, hv⟩ := split_sub hq (neg_sub_eq h₂) (by omega)
  · have h := (cube_sub_cube_eq_two_or_one_iff (-v) u).1.mp (by linear_combination hv + hu)
    have hv' : -v = 1 := congrArg Prod.fst h
    have hplus : x + 1 = (-v) ^ 3 := by linear_combination -hv
    rw [hv'] at hplus
    norm_num at hplus
    omega
  · have hu' : 1 ≤ u := by
      apply odd_cube.pow_le_pow.mp
      norm_num
      omega
    apply quad_of_cube_ne_cube hu' (v := v)
    rw [← hv, ← hu]
    ring
  · have hv' : 1 ≤ -v := by
      apply odd_cube.pow_le_pow.mp
      rw [show (-v) ^ 3 = x + 1 by linear_combination hv]
      norm_num
      omega
    have hquad : ((-v) ^ 3) ^ 2 - (-v) ^ 3 + 1 = u ^ 3 := by
      rw [show (-v) ^ 3 = x + 1 by linear_combination hv, ← hu]
      ring
    have hv2 : 2 ≤ -v := by
      by_contra! he
      have hz : -v = 1 := by omega
      have hs : x + 1 = (-v) ^ 3 := by linear_combination -hv
      rw [hz] at hs
      norm_num at hs
      omega
    let z := -v
    change 2 ≤ z at hv2
    change (z ^ 3) ^ 2 - z ^ 3 + 1 = u ^ 3 at hquad
    have hz2 := sq_pos_of_ne_zero (by omega : z ≠ 0)
    have hgap : (z ^ 2 - 1) ^ 3 < u ^ 3 := by
      rw [← hquad]
      nlinarith [mul_nonneg (pow_nonneg (by omega : 0 ≤ z) 3) (by omega : 0 ≤ z - 1),
        mul_nonneg hz2.le (by nlinarith : 0 ≤ z ^ 2 - 1),
        mul_nonneg hz2.le (by omega : 0 ≤ z - 2)]
    have hhi := lt_cube_succ hgap
    rw [sub_add_cancel, ← hquad] at hhi
    nlinarith [mul_pos hz2 (by omega : 0 < z - 1)]
  · have hvpos : 1 ≤ v := by
      apply odd_cube.pow_le_pow.mp
      rw [← hv]
      norm_num
      nlinarith [mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ x + 1)]
    have hvsq : x ≤ v ^ 2 := by
      by_contra! hlt
      have h₄ : v ^ 4 ≤ (x - 1) ^ 2 := by
        rw [show v ^ 4 = (v ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) (by omega) _
      nlinarith [mul_nonneg (pow_nonneg (by omega : 0 ≤ v) 3) (by omega : 0 ≤ v - 1)]
    have hlt : v ^ 3 < u ^ 3 := by rw [← hu, ← hv]; linarith
    have hhi := lt_cube_succ hlt
    nlinarith

private theorem prime_sq_not_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ (p : ℤ) ^ 2 ∣ (q : ℤ) := by
  intro h
  have h' : p ^ 2 ∣ q := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  rcases (Nat.dvd_prime hq).mp h' with he | he
  · nlinarith [hp.two_le]
  · have hpq : p ∣ q := he ▸ dvd_pow_self p (by decide : 2 ≠ 0)
    rcases (Nat.dvd_prime hq).mp hpq with he' | he' <;> nlinarith [hp.two_le]

private theorem sq_mul_cube_ne_neg_two (p a : ℤ) : p ^ 2 * a ^ 3 ≠ -2 := by
  intro h
  have hz := congrArg (fun n : ℤ ↦ (n : ZMod 4)) h
  push_cast at hz
  exact (by decide : ∀ r s : ZMod 4, r ^ 2 * s ^ 3 ≠ -2) _ _ hz

private theorem no_solution_three_dvd_add_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x a b : ℤ} (hx : (3 : ℤ) ∣ x + 1)
    (h₁ : x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3) (h₂ : x ^ 3 + 1 = (q : ℤ) ^ 2 * b ^ 3) :
    False := by
  have hxm : x ≠ -1 := by
    rintro rfl
    apply sq_mul_cube_ne_neg_two (p : ℤ) a
    linear_combination -h₁
  have hx2 : x ≠ 2 := by
    rintro rfl
    exact prime_sq_not_dvd_prime hp (by decide : Nat.Prime 7) ⟨a ^ 3, by linear_combination h₁⟩
  have hnine : ¬ (9 : ℤ) ∣ x ^ 2 - x + 1 := by
    obtain ⟨t, ht⟩ := hx
    have hx' : x = 3 * t - 1 := by omega
    rw [hx', show (3 * t - 1) ^ 2 - (3 * t - 1) + 1 = 9 * (t ^ 2 - t) + 3 by ring]
    omega
  have hg : Int.gcd (x + 1) (x ^ 2 - x + 1) = 3 := by
    rw [(gcd_sub_one_sq_add_add_one x).2]
    apply (gcd_three_cases (x + 1)).resolve_left
    intro he
    have hd := Int.dvd_coe_gcd hx (dvd_refl (3 : ℤ))
    rw [he] at hd
    exact (by decide : ¬ (3 : ℤ) ∣ 1) (by exact_mod_cast hd)
  have hfac : (x + 1) * (x ^ 2 - x + 1) = (q : ℤ) ^ 2 * b ^ 3 := by linear_combination h₂
  have h3cube (w : ℤ) (hw : x ^ 2 - x + 1 = 3 * w ^ 3) : False := by
    rcases (sq_add_add_one_eq_three_mul_cube_iff x w).2.mp hw with hh | hh
    · exact hx2 (congrArg Prod.fst hh)
    · exact hxm (congrArg Prod.fst hh)
  have hlin : ∃ v : ℤ, x + 1 = 9 * v ^ 3 := by
    obtain ⟨u, v, huv | huv | huv | huv | huv⟩ :=
      cube_split_of_mul_eq_prime_sq_mul_cube_of_gcd_prime hq hfac (hg ▸ Nat.prime_three)
    all_goals rw [hg] at huv
    · exact (h3cube v huv.2).elim
    · exact (hnine ⟨(q : ℤ) ^ 2 * v ^ 3, by linear_combination huv.2⟩).elim
    · exact (h3cube u huv.1).elim
    · exact (hnine ⟨v ^ 3, by linear_combination huv.2⟩).elim
    · exact ⟨v, by linear_combination huv.2⟩
  obtain ⟨v, hv⟩ := hlin
  obtain ⟨u, hu⟩ | ⟨u, hu⟩ := split_sub hp h₁ (by omega)
  · have he : u ^ 3 = 9 * v ^ 3 - 2 := by linear_combination hv - hu
    have hz := congrArg (fun n : ℤ ↦ (n : ZMod 9)) he
    push_cast at hz
    have hz' : (u : ZMod 9) ^ 3 = -2 := by
      simpa only [show (9 : ZMod 9) = 0 by decide, zero_mul, zero_sub] using hz
    exact (by decide : ∀ z : ZMod 9, z ^ 3 ≠ -2) _ hz'
  · exact hxm (quadratic_cube_with_nine_mul_cube hu hv)

@[expose] public section

/-- **$x^3 - 1$ and $x^3 + 1$ are not both a prime square times a cube.** There are no primes
$p$, $q$ and integers $x$, $a$, $b$ with $x^3 - 1 = p^2 a^3$ and $x^3 + 1 = q^2 b^3$.

As in the paper, $x$, $a$, $b$ range over all integers, with no positivity assumption.

Source: Jialai She, *Nonexistence of Consecutive Powerful Triplets Around Cubes
with Prime-Square Factors*, INTEGERS 25 (2025), Article A103, Theorem 1
(`integers-2025-A103-thm-1`). -/
public theorem not_cube_sub_one_eq_prime_sq_mul_cube_and_cube_add_one
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x a b : ℤ) :
    ¬ (x ^ 3 - 1 = (p : ℤ) ^ 2 * a ^ 3 ∧ x ^ 3 + 1 = (q : ℤ) ^ 2 * b ^ 3)
 := by
  rintro ⟨h₁, h₂⟩
  rcases (by omega : (3 : ℤ) ∣ x ∨ (3 : ℤ) ∣ x + 1 ∨ (3 : ℤ) ∣ -x + 1) with hx | hx | hx
  · rcases lt_trichotomy x 0 with hn | rfl | hp'
    · exact no_solution_three_dvd hq hp (by omega) (dvd_neg.mpr hx)
        (neg_sub_eq h₂) (neg_add_eq h₁)
    · have h : (p : ℤ) ^ 2 ∣ (-1 : ℤ) := ⟨a ^ 3, by linear_combination h₁⟩
      have hh : p ^ 2 ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mpr h)
      have he := Nat.dvd_one.mp hh
      nlinarith [hp.two_le]
    · exact no_solution_three_dvd hp hq (by omega) hx h₁ h₂
  · exact no_solution_three_dvd_add_one hp hq hx h₁ h₂
  · exact no_solution_three_dvd_add_one hq hp hx (neg_sub_eq h₂) (neg_add_eq h₁)

end

end MetaMathlibExt
