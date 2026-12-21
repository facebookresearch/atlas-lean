/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DucciLengthCoprime
public import MathlibExt.NumberTheory.DucciSequence
public import MathlibExt.NumberTheory.DucciCoefficientReduction
public import MathlibExt.NumberTheory.DucciCoefficientVanishing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# A prime power bound for Ducci sequences

`ducciMaxLength_le_prime_pow` bounds the preperiod by studying powers of the
difference between the identity and the negative cyclic shift.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.DucciWanted

section Helpers

open Finset Function Fin.NatCast

variable {R : Type*} [Ring R] {p : ℕ}

-- Keep one factor of x as well as p in every interior term of the binomial expansion.
private theorem binomial_remainder (hp : p.Prime) (x : R) (k : ℕ) :
    (p : R) * x ∣ (x + 1) ^ (p ^ k) - 1 - x ^ (p ^ k) := by
  have hq := pow_pos hp.pos k
  generalize he : p ^ k = q at hq ⊢
  cases q with
  | zero => omega
  | succ q =>
    rw [(Commute.one_right x).add_pow, sum_range_succ, sum_range_succ']
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right]
    rw [add_right_comm, add_sub_cancel_right, add_sub_cancel_right]
    apply dvd_sum
    intro i hi
    have hi' := mem_range.mp hi
    obtain ⟨b, hb⟩ := hp.dvd_choose_pow (n := k) (Nat.succ_ne_zero i) (by omega)
    rw [he] at hb
    refine ⟨x ^ i * (b : R), ?_⟩
    rw [hb, Nat.cast_mul, pow_succ', ← mul_assoc, ← (Nat.cast_commute p (x * x ^ i)).eq]
    simp only [mul_assoc]

-- Each block of p - 1 powers of a contributes a factor p when multiplied by z.
private theorem block_dvd (hp : p.Prime) {a z : R} (hc : Commute a z)
    (ha : (p : R) ∣ a - z) (hz : (p : R) * z ∣ z ^ p) (l : ℕ) :
    (p : R) ^ l ∣ a ^ (l * (p - 1)) * z ∧ (p : R) ^ l ∣ a ^ (l * (p - 1) + 1) := by
  have hstep : (p : R) * z ∣ a ^ (p - 1) * z := by
    obtain ⟨v, hv⟩ := ha.trans (hc.sub_dvd_pow_sub_pow (p - 1))
    rw [(hc.pow_left _).eq, ← sub_add_cancel (a ^ (p - 1)) (z ^ (p - 1)), hv,
      mul_add, ← mul_assoc, (Nat.cast_commute p z).symm.eq, ← pow_succ',
      Nat.sub_add_cancel hp.one_le]
    exact dvd_add (dvd_mul_right ..) hz
  induction l with
  | zero => simp
  | succ l ih =>
    have hfirst : (p : R) ^ (l + 1) ∣ a ^ ((l + 1) * (p - 1)) * z := by
      obtain ⟨v, hv⟩ := hstep
      rw [Nat.succ_mul, pow_add a, mul_assoc, hv, mul_assoc (p : R),
        ← mul_assoc, (Nat.cast_commute p _).symm.eq, mul_assoc, ← mul_assoc _ z, pow_succ']
      exact mul_dvd_mul_left _ (ih.1.mul_right v)
    refine ⟨hfirst, ?_⟩
    have hle : l * (p - 1) + 1 ≤ (l + 1) * (p - 1) := by
      rw [Nat.succ_mul]
      have := hp.two_le
      omega
    obtain ⟨v, hv⟩ := ha
    rw [pow_succ a]
    apply (dvd_sub_left hfirst).mp
    rw [← mul_sub, hv, ← mul_assoc, (Nat.cast_commute p _).symm.eq, mul_assoc, pow_succ']
    exact mul_dvd_mul_left _ ((ih.2.trans (pow_dvd_pow a hle)).mul_right v)

private theorem difference_pow_dvd (hp : p.Prime) (k l : ℕ) (x : R)
    (hx : x ^ (p ^ (k + 1)) = 1) :
    (p : R) ^ l ∣ (x - 1) ^ (p ^ k * (l * (p - 1) + 1)) := by
  let z := x ^ (p ^ k) - 1
  let a := (x - 1) ^ (p ^ k)
  have hc : Commute a z :=
    (((Commute.refl x).sub_left (Commute.one_left x)).pow_left _).pow_right _
      |>.sub_right (Commute.one_right _)
  have ha := binomial_remainder hp (x - 1) k
  rw [sub_add_cancel] at ha
  have haz : (p : R) ∣ a - z := by
    rw [← neg_sub]
    exact dvd_neg.mpr ((dvd_mul_right _ _).trans ha)
  have hz := binomial_remainder hp z 1
  rw [pow_one, show z + 1 = x ^ (p ^ k) from sub_add_cancel .., ← pow_mul, ← pow_succ,
    hx, sub_self, zero_sub, dvd_neg] at hz
  rw [pow_mul]
  exact (block_dvd hp hc haz hz l).2

variable {m n : ℕ} [NeZero n]

private def ducciShift (m n : ℕ) [NeZero n] : Module.End (ZMod m) (Fin n → ZMod m) :=
  LinearMap.funLeft (ZMod m) (ZMod m) (fun i => i + 1)

private theorem ducciShift_pow_apply (r : ℕ) (x : Fin n → ZMod m) (i : Fin n) :
    (ducciShift m n ^ r) x i = x (i + (r : Fin n)) := by
  induction r generalizing i with
  | zero => simp [one_apply_eq_self]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (ducciShift m n ^ r) x (i + 1) = x (i + ((r + 1 : ℕ) : Fin n))
    rw [ih, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : Fin n)]

private theorem ducciShift_pow_length :
    ducciShift m n ^ n = 1 := by
  ext x i
  simp [ducciShift_pow_apply]

-- The geometric sum kills the transient part after e steps. On fixed vectors of T
-- it acts by multiplication by d, which is invertible modulo m.
private theorem period_of_difference [NeZero m] {d e : ℕ} (hd : d.Coprime m)
    (hz : ((-ducciShift m n) ^ d - 1) ^ e = 0) :
    ∃ β > 0, IsPeriodicPt (ducciMap m n) β ((ducciMap m n)^[e] (ducciBasic m n)) := by
  let T := -ducciShift m n
  let D := 1 - T
  let G := ∑ i ∈ range d, T ^ i
  have hD : ⇑D = ducciMap m n := by
    ext x i
    simp only [D, T, sub_neg_eq_add, LinearMap.add_apply, one_apply_eq_self]
    rfl
  have hc : Commute G D := (geom_sum_mul_neg T d).trans (mul_neg_geom_sum T d).symm
  have hz' : G ^ e * D ^ e = 0 := by
    rw [← hc.mul_pow, show G * D = 1 - T ^ d from geom_sum_mul_neg T d, ← neg_sub,
      neg_pow (T ^ d - 1) e, show (T ^ d - 1) ^ e = 0 from hz, mul_zero]
  let K := LinearMap.ker (G ^ e)
  let step : K → K := fun x => ⟨D x, by
    change (G ^ e) (D x) = 0
    rw [← mul_apply_eq_comp, (hc.pow_left e).eq, mul_apply_eq_comp,
      LinearMap.mem_ker.mp x.property, map_zero]⟩
  have hinj : Injective step := by
    intro x y h
    let v := (x : Fin n → ZMod m) - y
    have hv : D v = 0 := (map_sub D _ _).trans (sub_eq_zero.mpr (congrArg Subtype.val h))
    have ht : T v = v := (sub_eq_zero.mp hv).symm
    have ht' (i : ℕ) : (T ^ i) v = v := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, mul_apply_eq_comp, ht, ih]
    have hg : G v = (d : ZMod m) • v := by
      simp [G, LinearMap.sum_apply, ht', Nat.cast_smul_eq_nsmul]
    have hg' (i : ℕ) : (G ^ i) v = (d : ZMod m) ^ i • v := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hg, smul_smul, pow_succ]
    have hu : IsUnit (d : ZMod m) := by
      rw [← ZMod.coe_unitOfCoprime d hd]
      exact Units.isUnit _
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (hu.pow e).smul_left_cancel.mp
    rw [smul_zero, ← hg']
    exact LinearMap.mem_ker.mp (K.sub_mem x.property y.property)
  let x : K := ⟨(D ^ e) (ducciBasic m n), by
    change (G ^ e) ((D ^ e) (ducciBasic m n)) = 0
    rw [← mul_apply_eq_comp, hz', LinearMap.zero_apply]⟩
  obtain ⟨β, hβ, hper⟩ := mem_periodicPts.mp (hinj.mem_periodicPts x)
  rw [← hD, ← pow_apply_eq_iterate]
  exact ⟨β, hβ, hper.map (show Semiconj Subtype.val step D from fun _ => rfl)⟩

private theorem map_iterate_ducciBasic {d : ℕ} (f : ZMod m →+* ZMod d) (r : ℕ) (i : Fin n) :
    f ((ducciMap m n)^[r] (ducciBasic m n) i) = (ducciMap d n)^[r] (ducciBasic d n) i := by
  have hf : Semiconj (fun x i => f (x i)) (ducciMap m n) (ducciMap d n) := by
    intro x
    ext j
    simp only [ducciMap_apply, map_add]
  have hb : (fun i => f (ducciBasic m n i)) = ducciBasic d n := by
    ext j
    simp only [ducciBasic_apply]
    split <;> simp
  exact congrFun ((hf.iterate_right r) (ducciBasic m n)) i |>.trans (by rw [hb])

private theorem ducci_iterate_eq_mul_iff {p d : ℕ} (hcop : p.Coprime d) {a b : ℕ} :
    (ducciMap (p * d) n)^[a] (ducciBasic (p * d) n) =
        (ducciMap (p * d) n)^[b] (ducciBasic (p * d) n) ↔
      (ducciMap p n)^[a] (ducciBasic p n) = (ducciMap p n)^[b] (ducciBasic p n) ∧
      (ducciMap d n)^[a] (ducciBasic d n) = (ducciMap d n)^[b] (ducciBasic d n) := by
  let E := ZMod.chineseRemainder hcop
  let f := (RingHom.fst (ZMod p) (ZMod d)).comp E.toRingHom
  let g := (RingHom.snd (ZMod p) (ZMod d)).comp E.toRingHom
  constructor
  · intro h
    exact ⟨funext fun i => by rw [← map_iterate_ducciBasic f, ← map_iterate_ducciBasic f, h],
      funext fun i => by rw [← map_iterate_ducciBasic g, ← map_iterate_ducciBasic g, h]⟩
  · rintro ⟨h₁, h₂⟩
    ext i
    apply E.injective
    apply Prod.ext
    · change f ((ducciMap (p * d) n)^[a] (ducciBasic (p * d) n) i) = _
      exact (map_iterate_ducciBasic f a i).trans ((congrFun h₁ i).trans
        (map_iterate_ducciBasic f b i).symm)
    · change g ((ducciMap (p * d) n)^[a] (ducciBasic (p * d) n) i) = _
      exact (map_iterate_ducciBasic g a i).trans ((congrFun h₂ i).trans
        (map_iterate_ducciBasic g b i).symm)

end Helpers

/-- **Theorem 1 (3)**: for even `n = p^k n₁` and
`m = p^l m₁` with `p` prime, `k, l ≥ 1`,
`gcd(n₁, m₁) = 1` and `p ∤ n₁, m₁`,
`L_m(n) ≤ p^{k-1} (l (p - 1) + 1)`.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Theorem 1, part 3 (`integers-2026-A17-thm-1`). -/
public theorem ducciMaxLength_le_prime_pow (m n p k l n₁ m₁ : ℕ) [NeZero m] [NeZero n] (hn : Even n)
    (hp : p.Prime) (hk : 1 ≤ k) (hl : 1 ≤ l) (hn₁ : n = p ^ k * n₁) (hm₁ : m = p ^ l * m₁)
    (hcop : Nat.Coprime n₁ m₁) (hpn : ¬ p ∣ n₁) (hpm : ¬ p ∣ m₁) :
    ducciMaxLength m n ≤ p ^ (k - 1) * (l * (p - 1) + 1)
    := by
  subst m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero m₁ := ⟨fun h => NeZero.ne (p ^ l * m₁) (by simp [h])⟩
  have hpm' := hp.coprime_iff_not_dvd.mpr hpm
  have hnm : n.Coprime m₁ := by
    rw [hn₁]
    exact (hpm'.pow_left _).mul_left hcop
  let e := p ^ k * (l * (p - 1) + 1)
  have he : 1 ≤ e := Nat.mul_pos (pow_pos hp.pos _)
    (Nat.add_pos_left (Nat.mul_pos hl (Nat.sub_pos_of_lt hp.one_lt)) _)
  have hshift (a : ℕ) : (-ducciShift a n) ^ n = 1 := by
    rw [hn.neg_pow (ducciShift a n), ducciShift_pow_length]
  have hz : ((-ducciShift (p ^ l) n) ^ n₁ - 1) ^ e = 0 := by
    have hx : ((-ducciShift (p ^ l) n) ^ n₁) ^ (p ^ (k + 1)) = 1 := by
      rw [← pow_mul, Nat.mul_comm, ← hn₁, hshift]
    have hd := difference_pow_dvd hp k l _ hx
    have hzero : (p : Module.End (ZMod (p ^ l)) (Fin n → ZMod (p ^ l))) ^ l = 0 := by
      rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ l)) _), ZMod.natCast_self, map_zero]
    rw [hzero, zero_dvd_iff] at hd
    exact hd
  obtain ⟨β₁, hβ₁, hper₁⟩ := period_of_difference
    ((hp.coprime_iff_not_dvd.mpr hpn).symm.pow_right l) hz
  obtain ⟨β₂, hβ₂, hper₂⟩ := period_of_difference (e := 1) (n := n) hnm
    (by rw [hshift, sub_self, pow_one])
  have hper₂' := (hper₂.apply_iterate (e - 1)).mul_const β₁
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel he, Nat.mul_comm β₂] at hper₂'
  change ducciMaxLength (p ^ l * m₁) n ≤ e
  apply ducciMaxLength_le (Nat.mul_pos hβ₁ hβ₂)
  apply (ducci_iterate_eq_mul_iff (hpm'.pow_left l)).mpr
  rw [Nat.add_comm e, Function.iterate_add_apply, Function.iterate_add_apply]
  exact ⟨hper₁.mul_const β₂, hper₂'⟩

end MathlibExt.NumberTheory.DucciWanted
