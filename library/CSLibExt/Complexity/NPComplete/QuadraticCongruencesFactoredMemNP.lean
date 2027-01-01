/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticCongruencesFactoredDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.PrimalityCertificate
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# QUADRATIC CONGRUENCES with a factored modulus belongs to NP

The verifier checks the underlying congruence, the prime factorization and the local roots.
For each prime power `m`, it checks that the list has no duplicates, that every entry is a
root below `m`, and that some listed `x` and `z` (not necessarily distinct) satisfy
`x + z ≡ 0 [MOD m]`. For each listed root `u` and each power `d` of the prime with an exponent
below the binary length of the modulus `b`, it also checks that if `u + d` is a root modulo `m`,
then `(u + d) % m` is listed.

A certificate consists of a number, which must be a positive solution of the congruence below the
bound of the instance, and a list of primality certificates (`Cslib.Complexity.primalityCheck`),
which must contain an accepted one for the base of every entry of the factorization.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticCongruencesFactored

open BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Completeness of the local roots -/

private def ClosedStep (a m d : ℕ) (l : List ℕ) : Prop :=
  ∀ u ∈ l, (u + d) ^ 2 ≡ a [MOD m] → (u + d) % m ∈ l

private theorem fill {a m c d x y : ℕ} {l : List ℕ}
    (hm : c * d = m) (hc : c ∣ d) (hx : x ∈ l) (hxl : x < m)
    (hroot : x ^ 2 ≡ a [MOD m]) (hy : y < m) (he : x ≡ y [MOD d])
    (hz : y + x ≡ 0 [MOD c]) (hstep : ClosedStep a m d l) : y ∈ l := by
  have hdm : d ∣ m := hm ▸ dvd_mul_left _ _
  have hsum : c ∣ x + x := Nat.modEq_zero_iff_dvd.mp
    (((he.of_dvd hc).add_right x).trans hz)
  have walk (k : ℕ) : (x + d * k) % m ∈ l := by
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt hxl] using hx
    | succ k ih =>
      have heq : (x + d * k) % m + d ≡ x + d * (k + 1) [MOD m] := by
        rw [Nat.mul_succ, ← add_assoc]
        exact (Nat.mod_modEq _ _).add_right _
      have hsq : x ^ 2 ≡ (x + d * (k + 1)) ^ 2 [MOD m] := by
        rw [Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (Nat.le_add_right _ _) _), Nat.sq_sub_sq,
          Nat.add_sub_cancel_left, add_right_comm, ← hm]
        exact Nat.mul_dvd_mul (dvd_add hsum (hc.trans (dvd_mul_right _ _))) (dvd_mul_right _ _)
      exact (show _ % m = _ % m from heq) ▸
        hstep _ ih ((heq.pow 2).trans (hsq.symm.trans hroot))
  have hym : y + m ≡ y [MOD m] := Nat.add_mod_right _ _
  have he' := he.trans (hym.symm.of_dvd hdm)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : x ≤ y + m)).mp he'
  simpa only [← hk, Nat.add_sub_of_le (by omega : x ≤ y + m), Nat.add_mod_right,
    Nat.mod_eq_of_lt hy] using walk k

private theorem allRoots {a p e : ℕ} {l : List ℕ} (hp : p.Prime)
    (hl : ∀ u ∈ l, u < p ^ e ∧ u ^ 2 ≡ a [MOD p ^ e])
    (hpair : ∃ x ∈ l, ∃ z ∈ l, x + z ≡ 0 [MOD p ^ e])
    (hs : ∀ d, d ∣ p ^ e → ClosedStep a (p ^ e) d l) :
    ∀ y < p ^ e, y ^ 2 ≡ a [MOD p ^ e] → y ∈ l := by
  rintro y hy hroot
  obtain ⟨x, hx, z, hz, hxz⟩ := hpair
  obtain ⟨hxl, hxr⟩ := hl _ hx
  obtain ⟨hzl, hzr⟩ := hl _ hz
  let m := p ^ e
  have hym : y + m ≡ y [MOD m] := Nat.add_mod_right _ _
  have hd : x ^ 2 ≡ (y + m) ^ 2 [MOD m] := hxr.trans (hroot.symm.trans (hym.symm.pow 2))
  have hle : x ≤ y + m := by unfold m; omega
  rw [Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle _), Nat.sq_sub_sq, Nat.dvd_mul] at hd
  obtain ⟨c, d, hsum, hdiff, he⟩ := hd
  have hc : c ∣ m := he ▸ dvd_mul_right _ _
  have hd : d ∣ m := he ▸ dvd_mul_left _ _
  have hxy := ((Nat.modEq_iff_dvd' hle).mpr hdiff).trans (hym.of_dvd hd)
  have hyx := ((hym.symm.of_dvd hc).add_right x).trans (Nat.modEq_zero_iff_dvd.mpr hsum)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hc
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
  rcases le_total i j with hij | hji
  · exact fill he (by rw [hi, hj]; exact Nat.pow_dvd_pow _ hij) hx hxl hxr hy hxy hyx (hs _ hd)
  · have hzy : z ≡ y [MOD c] := (Nat.ModEq.refl x).add_left_cancel
      ((hxz.of_dvd hc).trans (by rw [add_comm]; exact hyx.symm))
    exact fill ((mul_comm _ _).trans he) (by rw [hi, hj]; exact Nat.pow_dvd_pow _ hji)
      hz hzl hzr hy hzy ((hxy.symm.add_right z).trans (hxz.of_dvd hd)) (hs _ hc)

private theorem opposite {a m w : ℕ} {l : List ℕ} (hm : 0 < m) (hw : w ^ 2 ≡ a [MOD m])
    (hl : ∀ u < m, u ^ 2 ≡ a [MOD m] → u ∈ l) : ∃ x ∈ l, ∃ z ∈ l, x + z ≡ 0 [MOD m] := by
  let x := w % m
  let z := (m - x) % m
  have hx := Nat.mod_lt w hm
  have he : x ^ 2 ≡ a [MOD m] := ((Nat.mod_modEq w m).pow 2).trans hw
  have hz : x + z ≡ 0 [MOD m] := by
    apply ((Nat.mod_modEq (m - x) m).add_left x).trans
    rw [Nat.add_sub_of_le hx.le, Nat.modEq_zero_iff_dvd]
  refine ⟨x, hl _ hx he, z, hl _ (Nat.mod_lt _ hm) (Nat.ModEq.trans ?_ he), hz⟩
  rw [pow_two, pow_two]
  have h₁ : z * z + x * z ≡ 0 [MOD m] := by
    simpa only [add_mul, zero_mul, add_comm] using hz.mul_right z
  have h₂ : x * x + x * z ≡ 0 [MOD m] := by
    simpa only [mul_add, mul_zero] using hz.mul_left x
  exact (Nat.ModEq.refl _).add_right_cancel (h₁.trans h₂.symm)

/-! ### The verifier -/

/-- Whether `l` has no duplicates, every `u` in `l` satisfies `u < m` and `u ^ 2 ≡ a [MOD m]`, some
`x` and `z` in `l` satisfy `x + z ≡ 0 [MOD m]`, and `(u + d) % m` is in `l` for all `d` in `ds` and
`u` in `l` with `(u + d) ^ 2 ≡ a [MOD m]`. -/
private def rootsCheck (a m : ℕ) (ds l : List ℕ) : Bool :=
  decide (l.dedup = l) && (l.all fun u => decide (u < m ∧ u * u % m = a % m)) &&
    (l.any fun x => l.any fun z => decide ((x + z) % m = 0)) &&
    ds.all fun d => l.all fun u =>
      !decide ((u + d) * (u + d) % m = a % m) || decide ((u + d) % m ∈ l)

/-- The power `p ^ i` when `i` is at most the binary length of `b`, and `p ^ b.size` otherwise. -/
private def power (b p i : ℕ) : ℕ := (((encodeNat b).take i).map fun _ => p).prod

private theorem power_eq {b i : ℕ} (h : i < b.size) (p : ℕ) : power b p i = p ^ i := by
  simp [power, BinaryNatEncoding.length_encodeNat, h.le]

/-- Let `p` be prime, let `e < b.size`, and let `a` be congruent to a square modulo `p ^ e`. With
the steps `p ^ i` for `i < b.size`, the check accepts exactly the lists without duplicates of all
`y < p ^ e` with `y ^ 2 ≡ a [MOD p ^ e]`. -/
private theorem rootsCheck_iff {a b p e w : ℕ} {l : List ℕ} (hp : p.Prime) (he : e < b.size)
    (hw : w ^ 2 ≡ a [MOD p ^ e]) :
    rootsCheck a (power b p e) ((List.range b.size).map (power b p)) l = true ↔
      l.Nodup ∧ (∀ y ∈ l, y < p ^ e ∧ y ^ 2 ≡ a [MOD p ^ e]) ∧
        ∀ y < p ^ e, y ^ 2 ≡ a [MOD p ^ e] → y ∈ l := by
  simp only [rootsCheck, power_eq he, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true,
    List.dedup_eq_self, ← pow_two, ← imp_iff_not_or, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hl => ⟨fun ⟨hpair, hs⟩ => ?_, fun hr => ?_⟩
  · refine allRoots hp hl hpair fun d hd => ?_
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hi := hi.trans_lt he
    exact hs _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, power_eq hi p⟩)
  · have hm : 0 < p ^ e := pow_pos hp.pos e
    exact ⟨opposite hm hw hr, fun d _ u _ hu =>
      hr _ (Nat.mod_lt _ hm) (((Nat.mod_modEq _ _).pow 2).trans hu)⟩

/-- A number, for the solution of the congruence, and a list of primality certificates. -/
private abbrev Certificate := ℕ × List (List (ℕ × List ℕ))

/-- The check of a certificate against an instance. -/
private def check (z : QuadraticCongruencesFactoredInstance × Certificate) : Bool :=
  let a := z.1.1.1
  let b := z.1.1.2.1
  let x := z.2.1
  decide (0 < a ∧ 0 < b ∧ 0 < x ∧ x < z.1.1.2.2 ∧ x * x % b = a % b) &&
    decide ((z.1.2.map Prod.fst).dedup = z.1.2.map Prod.fst) &&
    decide ((z.1.2.map fun t => power b t.1 t.2.1).prod = b) &&
    z.1.2.all fun t => (z.2.2.any fun c => primalityCheck c t.1) &&
      decide (0 < t.2.1 ∧ t.2.1 < (encodeNat b).length) &&
      rootsCheck a (power b t.1 t.2.1) ((List.range (encodeNat b).length).map (power b t.1)) t.2.2

attribute [local fun_prop] PolyRaw.listProd BinaryNatGcd.mod2 BinaryNatGcd.polyRaw_bits
  polyRaw_primalityCheck in
private theorem polyCheck : PolyRaw check := by
  unfold check rootsCheck power
  fun_prop

private theorem pow_dvd_prod {l : List (ℕ × ℕ × List ℕ)} {t : ℕ × ℕ × List ℕ} (h : t ∈ l) :
    t.1 ^ t.2.1 ∣ (l.map fun t => t.1 ^ t.2.1).prod :=
  List.dvd_prod (List.mem_map_of_mem h)

/-- The check accepts exactly when the instance is well formed, the number of the certificate is a
positive solution of the congruence below the bound of the instance, and the certificate has an
accepted primality certificate for the base of every entry of the factorization. -/
private theorem check_iff {i : QuadraticCongruencesFactoredInstance} {x : ℕ}
    {C : List (List (ℕ × List ℕ))} : check (i, x, C) = true ↔
      WellFormed i ∧ (0 < x ∧ x < i.1.2.2 ∧ x ^ 2 ≡ i.1.1 [MOD i.1.2.1]) ∧
        ∀ t ∈ i.2, ∃ c ∈ C, primalityCheck c t.1 = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, BinaryNatEncoding.length_encodeNat, and_assoc, ← pow_two]
  constructor
  · rintro ⟨ha, hb, hx, hxc, hm, hn, hprod, ht⟩
    rw [List.map_congr_left fun t h => power_eq (ht t h).2.2.1 t.1] at hprod
    refine ⟨⟨⟨ha, hb, hx.trans hxc⟩, fun t h => ?_, hn, hprod⟩, hx, hxc, hm,
      fun t h => (ht t h).1⟩
    obtain ⟨⟨c, -, hc⟩, he, hlt, hr⟩ := ht t h
    have hp := prime_of_primalityCheck hc
    exact ⟨hp, he, (rootsCheck_iff hp hlt (Nat.ModEq.of_dvd (hprod ▸ pow_dvd_prod h) hm)).mp hr⟩
  · rintro ⟨⟨⟨ha, hb, -⟩, hf, hn, hprod⟩, hx, hxc, hm, hC⟩
    have hd (t) (h : t ∈ i.2) : t.1 ^ t.2.1 ∣ i.1.2.1 := hprod ▸ pow_dvd_prod h
    have hlt (t) (h : t ∈ i.2) : t.2.1 < i.1.2.1.size :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (((Nat.pow_le_pow_left (hf t h).1.two_le _).trans (Nat.le_of_dvd hb (hd t h))).trans_lt
          (Nat.lt_size_self _))
    refine ⟨ha, hb, hx, hxc, hm, hn, ?_, fun t h => ⟨hC t h, (hf t h).2.1, hlt t h, ?_⟩⟩
    · rwa [List.map_congr_left fun t h => power_eq (hlt t h) t.1]
    · exact (rootsCheck_iff (hf t h).1 (hlt t h) (hm.of_dvd (hd t h))).mpr (hf t h).2.2

/-- **QUADRATIC CONGRUENCES with a factored modulus belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem quadraticCongruencesFactored_mem_NP :
    quadraticCongruencesFactoredDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod hn (polyCanonical_prod hn hn))
      (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn (polyCanonical_list hn)))))
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod dn dn))
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list dn)))))
    (polyCanonical_prod hn (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod hn (polyCanonical_list hn)))))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod dn (polyDecodable_list dn)))))
    (P := fun i => WellFormed i ∧ QuadraticCongruences.QuadraticCongruencesFeasible i.1)
    (fun s => ?_) polyCheck (fun i c h => ?_) (34 * Polynomial.X ^ 3 + 3 * Polynomial.X + 1)
    fun i ⟨hw, x, hx⟩ => ?_
  · cases h : bitDecode (α := QuadraticCongruencesFactoredInstance) s <;>
      simp [quadraticCongruencesFactoredDec, h]
  · obtain ⟨hw, hx, -⟩ := check_iff.mp h
    exact ⟨hw, c.1, hx⟩
  · -- One primality certificate for each entry of the factorization.
    choose! f hf hlen using fun (p : ℕ) (hp : p.Prime) => exists_primalityCheck hp
    refine ⟨(x, i.2.map fun t => f t.1), check_iff.mpr ⟨hw, hx, fun t ht =>
      ⟨_, List.mem_map_of_mem ht, hf _ (hw.2.1 t ht).1⟩⟩, ?_⟩
    generalize hN : (bitEncode i).length = N
    have hi := PolyRaw.length_encode_prod i
    have hc := PolyRaw.length_encode_prod i.1
    have hc' := PolyRaw.length_encode_prod i.1.2
    have hxs := PolyRaw.length_encode_nat_mono hx.2.1.le
    have hl := PolyRaw.length_le_encode_list i.2
    have hC := PolyRaw.length_encode_list_le (i.2.map fun t => f t.1) (17 * N ^ 2) (by
      rintro _ hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      refine (hlen _ (hw.2.1 t ht).1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
      rw [← BinaryNatEncoding.length_bitEncode, ← hN]
      exact (PolyRaw.length_encode_fst_le t).trans
        ((PolyRaw.length_encode_mem_le ht).trans (PolyRaw.length_encode_snd_le i)))
    rw [List.length_map] at hC
    rw [PolyRaw.length_encode_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    have := hC.trans (Nat.mul_le_mul_right _ (show i.2.length ≤ N by omega))
    have : N * (2 * (17 * N ^ 2) + 1) = 34 * N ^ 3 + N := by ring
    omega

end MetaMathlibExt.Complexity.NPComplete.QuadraticCongruencesFactored
