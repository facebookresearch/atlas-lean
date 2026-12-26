/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamanujanSum
import Mathlib.Data.ZMod.Units

/-!
# Identities for Ramanujan sums

We evaluate the sum of the primitive complex roots of unity and derive its Ramanujan-sum
counterpart. We also prove invariance under multiplication by a unit, the divisor evaluation,
the gcd bound, and the sum of squared norms over a complete residue system.

The proofs are adapted from an earlier finite Fourier formalization of
[F. Ge, *Solution to the index conjecture in zero-sum theory*][ge2020index].
-/

open Finset

namespace MetaMathlibExt

private noncomputable def primitiveSum (n : ℕ) : ℂ := ∑ z ∈ primitiveRoots n ℂ, z

private theorem primitiveSum_zero : primitiveSum 0 = 0 := by simp [primitiveSum]

private theorem roots_sum {n : ℕ} (hn : 0 < n) :
    ∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z = if n = 1 then 1 else 0 := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [Polynomial.nthRootsFinset_def, hz.nthRoots_eq (one_pow n),
    Multiset.toFinset_map, Multiset.toFinset_range]
  simp only [mul_one]
  rw [sum_image]
  · split_ifs with h
    · simp [h]
    · exact hz.geom_sum_eq_zero (by omega)
  · intro i hi j hj he
    exact hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) he

private theorem sum_divisors_primitiveSum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, primitiveSum d = if n = 1 then 1 else 0 := by
  classical
  rw [← roots_sum hn, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  exact (sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij)).symm

/-- The sum of the primitive complex `n`th roots of unity is the Möbius function of `n`. -/
public theorem sum_primitiveRoots_eq_moebius (n : ℕ) :
    ∑ z ∈ primitiveRoots n ℂ, z = (ArithmeticFunction.moebius n : ℂ) := by
  change primitiveSum n = _
  let f : ArithmeticFunction ℂ := ⟨primitiveSum, primitiveSum_zero⟩
  have hf : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f = 1 := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    · rw [ArithmeticFunction.coe_zeta_mul_apply]
      change ∑ d ∈ k.divisors, primitiveSum d = _
      rw [sum_divisors_primitiveSum k (Nat.pos_of_ne_zero hk)]
      simp [ArithmeticFunction.one_apply]
  have he := congrArg (fun t : ArithmeticFunction ℂ =>
    (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * t) hf
  rw [← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul, mul_one] at he
  exact congrArg (fun t : ArithmeticFunction ℂ => t n) he

/-- Multiplying the argument of a Ramanujan sum by a unit modulo the modulus preserves
the sum. The multiplier is represented by its least nonnegative residue. -/
public theorem ramanujanSum_mul_unit {n : ℕ} [NeZero n] (t : ℤ) (u : (ZMod n)ˣ) :
    ramanujanSum n (t * u.val.val) = ramanujanSum n t := by
  simp only [ramanujanSum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun g => ?_
  change ZMod.stdAddChar (g.val * ((t : ZMod n) * u.val)) =
    ZMod.stdAddChar ((u.val * g.val) * (t : ZMod n))
  congr 1
  ac_rfl

/-- The Ramanujan sum at one is the Möbius function of the modulus. -/
public theorem ramanujanSum_one (n : ℕ) [NeZero n] :
    ramanujanSum n 1 = (ArithmeticFunction.moebius n : ℂ) := by
  classical
  rw [← sum_primitiveRoots_eq_moebius]
  simp only [ramanujanSum, Int.cast_one, mul_one]
  refine sum_bij (fun g _ => ZMod.stdAddChar (g : ZMod n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro g _
    rw [mem_primitiveRoots (NeZero.pos n), ZMod.stdAddChar_apply,
      ZMod.toCircle_apply]
    convert Complex.isPrimitiveRoot_exp_of_coprime g.val.val n (NeZero.ne n)
      (ZMod.val_coe_unit_coprime g) using 1
    congr 1
    ring
  · intro g _ h _ he
    exact Units.ext (ZMod.injective_stdAddChar he)
  · intro z hz
    obtain ⟨k, hk, hc, he⟩ := (Complex.isPrimitiveRoot_iff z n (NeZero.ne n)).mp
      ((mem_primitiveRoots (NeZero.pos n)).mp hz)
    refine ⟨ZMod.unitOfCoprime k hc, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ← Int.cast_natCast, ZMod.stdAddChar_coe]
    convert he using 1
    congr 1
    push_cast
    ring

private theorem sum_comp_surjective {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    ∑ x : G, F (f x) = (Nat.card f.ker : ℂ) * ∑ y : H, F y := by
  classical
  calc
    ∑ x : G, F (f x) = ∑ y : H, ∑ x : {x // f x = y}, F (f x) :=
      (Fintype.sum_fiberwise (fun x => f x) (fun x => F (f x))).symm
    _ = ∑ y : H, (Nat.card f.ker : ℂ) * F y := by
      apply sum_congr rfl
      intro y _
      simp_rw [(fun (x : {x // f x = y}) => x.property)]
      rw [sum_const, card_univ, nsmul_eq_mul]
      congr 1
      rw [← Nat.card_eq_fintype_card]
      exact congrArg (fun k : ℕ => (k : ℂ))
        (Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hf y))
    _ = _ := (mul_sum _ _ _).symm

private theorem stdAddChar_mul_divisor {n q d : ℕ} [NeZero n] [NeZero q] (hn : n = q * d)
    (x : ZMod n) : ZMod.stdAddChar ((d : ZMod n) * x) =
      ZMod.stdAddChar (ZMod.castHom (show q ∣ n from ⟨d, hn⟩) (ZMod q) x) := by
  have hd : d ≠ 0 := by intro h; simp only [h, mul_zero] at hn; exact NeZero.ne n hn
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_mul]
  rw [show ((d * x.val : ℕ) : ZMod n) = ((d * x.val : ℤ) : ZMod n) by push_cast; rfl]
  rw [show (x.val : ZMod q) = ((x.val : ℤ) : ZMod q) by push_cast; rfl]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [show (n : ℂ) = (q : ℂ) * d by exact_mod_cast hn]
  field_simp

private theorem ramanujanSum_natCast_eq_card_ker_mul_moebius {n q d : ℕ} [NeZero n] [NeZero q]
    (hn : n = q * d) :
    ramanujanSum n d =
      (Nat.card (ZMod.unitsMap (show q ∣ n from ⟨d, hn⟩)).ker : ℂ) *
      (ArithmeticFunction.moebius q : ℂ) := by
  let f := ZMod.unitsMap (show q ∣ n from ⟨d, hn⟩)
  calc
    ramanujanSum n d = ∑ g : (ZMod n)ˣ, ZMod.stdAddChar ((f g : (ZMod q)ˣ) : ZMod q) := by
      simp only [ramanujanSum, Int.cast_natCast]
      apply sum_congr rfl
      intro g _
      rw [mul_comm]
      exact stdAddChar_mul_divisor hn _
    _ = (Nat.card f.ker : ℂ) * ramanujanSum q 1 := by
      simpa only [ramanujanSum, Int.cast_one, mul_one] using
        sum_comp_surjective f (ZMod.unitsMap_surjective _) (fun g => ZMod.stdAddChar (g : ZMod q))
    _ = _ := by rw [ramanujanSum_one]

private theorem totient_divisor_card {n q d : ℕ} [NeZero n] [NeZero q] (hn : n = q * d) :
    n.totient = Nat.card (ZMod.unitsMap (show q ∣ n from ⟨d, hn⟩)).ker * q.totient := by
  simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using
    (Subgroup.card_ker_mul_card_of_surjective
      (ZMod.unitsMap_surjective (show q ∣ n from ⟨d, hn⟩))).symm

/-- At the divisor `d` of `n = q * d`, the Ramanujan sum is the Möbius function of `q`
times the ratio of the totients of `n` and `q`. The natural-number quotient is exact.
The modulus `n` is nonzero, so the factorization also implies that `q` is nonzero. -/
public theorem ramanujanSum_natCast_of_eq_mul {n q d : ℕ} [NeZero n] (hn : n = q * d) :
    ramanujanSum n d = (↑(n.totient / q.totient) : ℂ) * (ArithmeticFunction.moebius q : ℂ) := by
  have : NeZero q := ⟨left_ne_zero_of_mul (hn ▸ NeZero.ne n)⟩
  rw [ramanujanSum_natCast_eq_card_ker_mul_moebius hn, totient_divisor_card hn,
    Nat.mul_div_cancel _ (Nat.totient_pos.mpr (NeZero.pos q))]

private theorem divisor_factor_gcd {n d : ℕ} (hd : d ∣ n)
    (u : (ZMod n)ˣ) : ((u : ZMod n) * (d : ZMod n)).val.gcd n = d := by
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod, ← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.gcd_mul_of_coprime_of_dvd (ZMod.val_coe_unit_coprime u) hd

/-- The norm of a Ramanujan sum is bounded by the greatest common divisor of its argument
and modulus. -/
public theorem norm_ramanujanSum_le_gcd {n : ℕ} [NeZero n] (t : ℤ) :
    ‖ramanujanSum n t‖ ≤ (Int.gcd t n : ℝ) := by
  classical
  obtain ⟨d, hd, u, hu, htu⟩ := ZMod.eq_unit_mul_divisor (t : ZMod n)
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨q, hn⟩ := hd
  have hq : q ≠ 0 := by intro h; simp only [h, mul_zero] at hn; exact NeZero.ne n hn
  have : NeZero q := ⟨hq⟩
  have hn' : n = q * d := by rw [hn, mul_comm]
  let f := ZMod.unitsMap (show q ∣ n from ⟨d, hn'⟩)
  have hcard : Nat.card f.ker ≤ d := by
    have hdiv (x : f.ker) : (x.val : ZMod n).val % q = 1 % q := by
      have hx := x.property
      rw [MonoidHom.mem_ker, Units.ext_iff] at hx
      have hx' : ((x.val : ZMod n).val : ZMod q) = 1 := by
        change ZMod.castHom (show q ∣ n from ⟨d, hn'⟩) (ZMod q) (x.val : ZMod n) = 1 at hx
        conv at hx => lhs; rhs; rw [← ZMod.natCast_zmod_val (x.val : ZMod n)]
        simpa only [map_natCast] using hx
      have := congrArg ZMod.val hx'
      rw [ZMod.val_natCast, show (1 : ZMod q) = ((1 : ℕ) : ZMod q) by simp,
        ZMod.val_natCast] at this
      exact this
    have hdv (x : f.ker) : (x.val : ZMod n).val / q < d := by
      exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hq)).mpr (by
        simpa [hn] using (ZMod.val_lt (x.val : ZMod n)))
    let e (x : f.ker) : Fin d := ⟨(x.val : ZMod n).val / q, hdv x⟩
    have he : Function.Injective e := by
      intro x y hxy
      have heq : (x.val : ZMod n).val / q = (y.val : ZMod n).val / q :=
        congrArg Fin.val hxy
      apply Subtype.ext
      apply Units.ext
      apply ZMod.val_injective n
      have hx := Nat.mod_add_div (x.val : ZMod n).val q
      have hy := Nat.mod_add_div (y.val : ZMod n).val q
      rw [hdiv x, heq] at hx
      rw [hdiv y] at hy
      omega
    simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective e he
  have hgcd : Int.gcd t n = d := by
    rw [← Int.gcd_emod, ← ZMod.val_intCast, Int.gcd_natCast_natCast, htu]
    exact divisor_factor_gcd ⟨q, hn⟩ u
  have hsum : ramanujanSum n t = ramanujanSum n ((d : ℤ) * u.val.val) := by
    have hcast : (t : ZMod n) = (((d : ℤ) * u.val.val : ℤ) : ZMod n) := by
      simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm] using htu
    simp only [ramanujanSum, hcast]
  rw [hgcd, hsum, ramanujanSum_mul_unit, ramanujanSum_natCast_eq_card_ker_mul_moebius hn',
    norm_mul]
  have hmub : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_intCast] using (show |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q)))
  calc
    ‖(Nat.card f.ker : ℂ)‖ * ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ Nat.card f.ker := by
      simpa only [Complex.norm_natCast, mul_one] using mul_le_mul_of_nonneg_left hmub
        (Nat.cast_nonneg (α := ℝ) (Nat.card f.ker))
    _ ≤ d := by exact_mod_cast hcard

private theorem ramanujanSum_val_eq_sum {n : ℕ} [NeZero n] (m : ZMod n) :
    ramanujanSum n m.val = ∑ g : (ZMod n)ˣ, ZMod.stdAddChar (m * (g : ZMod n)) := by
  simp only [ramanujanSum, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]

/-- Over a full residue system the sum of squared norms of the Ramanujan sums is the
modulus times its totient. -/
public theorem sum_norm_ramanujanSum_sq (n : ℕ) [NeZero n] :
    ∑ k : ZMod n, ‖ramanujanSum n k.val‖ ^ 2 = (n : ℝ) * n.totient := by
  have hc (k : ZMod n) : star (ramanujanSum n k.val) =
      ∑ g : (ZMod n)ˣ, ZMod.stdAddChar (-(k * (g : ZMod n))) := by
    simp only [ramanujanSum_val_eq_sum, star_sum, Complex.star_def, ZMod.stdAddChar_apply,
      ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  have hsum (x : ZMod n) : ∑ k : ZMod n, ZMod.stdAddChar (k * x) =
      if x = 0 then (n : ℂ) else 0 := by
    simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using AddChar.sum_mulShift x
      (ZMod.isPrimitive_stdAddChar n)
  have he : ∑ k : ZMod n, (‖ramanujanSum n k.val‖ ^ 2 : ℂ) = (n : ℂ) * n.totient := by
    simp_rw [← Complex.mul_conj', ← Complex.star_def, hc, ramanujanSum_val_eq_sum, sum_mul, mul_sum,
      ← AddChar.map_add_eq_mul]
    simp only [← sub_eq_add_neg, ← mul_sub]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (ZMod n))), hsum]
    have heq (g h : (ZMod n)ˣ) : (g : ZMod n) - (h : ZMod n) = 0 ↔ g = h := by
      rw [sub_eq_zero, Units.val_inj]
    simp only [heq, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul]
    ring
  apply Complex.ofReal_injective
  push_cast
  exact he

/-- **Hölder's evaluation of the Ramanujan sum.** For $n>0$ and an integer $t$, put
$q=n/\gcd(n,t)$. Then $c_n(t)=\mu(q)\varphi(n)/\varphi(q)$, with an exact totient quotient.

Source: L. Tóth, [*Proofs, generalizations and analogs of Menon's identity*](https://arxiv.org/pdf/2110.07271v1), §2.7, (2.10), p. 13. -/
public theorem ramanujanSum_holder (n : ℕ) [NeZero n] (t : ℤ) :
    ramanujanSum n t = let q := n / Int.gcd t n
      (↑(n.totient / q.totient) : ℂ) * (ArithmeticFunction.moebius q : ℂ) := by
  obtain ⟨d, hd, u, ⟨u, rfl⟩, ht⟩ := ZMod.eq_unit_mul_divisor (t : ZMod n)
  have hg : Int.gcd t n = d := by
    rw [← Int.gcd_emod, ← ZMod.val_intCast, Int.gcd_natCast_natCast, ht]
    exact divisor_factor_gcd hd u
  have he : (t : ZMod n) = (((d : ℤ) * u.val.val : ℤ) : ZMod n) := by
    simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm] using ht
  have hs : ramanujanSum n t = ramanujanSum n ((d : ℤ) * u.val.val) := by
    simp only [ramanujanSum, he]
  dsimp only
  rw [hs, ramanujanSum_mul_unit, hg]
  exact ramanujanSum_natCast_of_eq_mul (Nat.div_mul_cancel hd).symm

/-- **Multiplicativity of Ramanujan sums in the modulus.** For coprime positive integers $m,n$
 and every integer $t$, one has $c_{mn}(t)=c_m(t)c_n(t)$.

Source: L. Tóth, [*Proofs, generalizations and analogs of Menon's identity*](https://arxiv.org/pdf/2110.07271v1), §2.7, (2.10), p. 13, for Hölder's evaluation; multiplicativity in the modulus is derived here from it. -/
public theorem ramanujanSum_coprime_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (t : ℤ) : ramanujanSum (m*n) t = ramanujanSum m t * ramanujanSum n t := by
  let a := t.natAbs
  have hm := Nat.gcd_dvd_right a m
  have hn := Nat.gcd_dvd_right a n
  have hg : a.gcd (m*n) = a.gcd m * a.gcd n := by
    apply Nat.dvd_antisymm
    · exact gcd_mul_dvd_mul_gcd a m n
    · apply Nat.dvd_gcd
      · exact (Nat.Coprime.of_dvd hm hn h).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..)
          (Nat.gcd_dvd_left ..)
      · exact Nat.mul_dvd_mul hm hn
  have hmd := Nat.div_dvd_of_dvd hm
  have hnd := Nat.div_dvd_of_dvd hn
  have hc := Nat.Coprime.of_dvd hmd hnd h
  dsimp [a] at hg hm hn hmd hnd hc
  simp only [ramanujanSum_holder, Int.gcd_def, Nat.cast_mul, Int.natAbs_mul, Int.natAbs_natCast, hg,
    ← Nat.div_mul_div_comm hm hn, Nat.totient_mul h, Nat.totient_mul hc,
    ← Nat.div_mul_div_comm (Nat.totient_dvd_of_dvd hmd) (Nat.totient_dvd_of_dvd hnd),
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
  ring

end MetaMathlibExt
