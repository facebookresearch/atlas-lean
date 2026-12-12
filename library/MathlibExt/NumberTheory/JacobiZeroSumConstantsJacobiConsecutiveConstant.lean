/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import MathlibExt.Combinatorics.Additive.ConsecutiveWeightedZeroSumRingProd
import MathlibExt.NumberTheory.JacobiKernelLift
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower
import MathlibExt.NumberTheory.WeightedZeroSumCoprimeLift
import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants
import MathlibExt.NumberTheory.UnitSquareThreeSumset


/-!
# Consecutive constants for Jacobi-symbol-one weights

For an odd squarefree modulus, the Jacobi-symbol-one consecutive constant is three in the
prime case and `2 ^ Ω n` in the nonprime case when every prime divisor is at least seven.
The prime case uses the quadratic-residue constant. The nonprime upper bound uses CRT
zero sums or a divisible half-word; the lower bound uses the unit-weight product bound.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7
(arXiv:2111.14477).
-/

open scoped ArithmeticFunction.Omega

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `ℤ_n` has an
`A`-weighted zero-sum subsequence of consecutive terms; `C_A(n)` is its least element. -/
local notation "consecutiveSet" n:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n,
  ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧
      ∑ i ∈ Finset.Icc s t, a i * x i = 0}

private theorem jacobi_one_eq_unit_squares (p : ℕ) (hp : p.Prime) :
    jacobiOneSet p = {x : ZMod p | ∃ y : ZMod p, IsUnit y ∧ y ^ 2 = x} := by
  have : Fact p.Prime := ⟨hp⟩
  ext x
  constructor
  · rintro ⟨hx, hJ⟩
    have hsq : IsSquare x := by
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
        ZMod.isSquare_of_jacobiSym_eq_one hJ
    obtain ⟨y, hy⟩ := hsq
    refine ⟨y, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (fun h => hx.ne_zero (by simp [hy, h]))
    · simpa only [pow_two] using hy.symm
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy.pow 2, ?_⟩
    have hc : (y.val : ℤ).gcd p = 1 := by
      simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec] using
        ZMod.val_coe_unit_coprime hy.unit
    have heq : jacobiSym ((y ^ 2).val : ℤ) p = jacobiSym ((y.val : ℤ) ^ 2) p := by
      apply jacobiSym.mod_left'
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
      simp
    exact heq.trans (jacobiSym.sq_one' hc)

private noncomputable def squarefree_crt (n : ℕ) (hsf : Squarefree n) :
    ZMod n ≃+* ∀ p : n.primeFactors, ZMod (p : ℕ) := by
  have heq : n = ∏ p : n.primeFactors, (p : ℕ) := by
    exact (Nat.prod_primeFactors_of_squarefree hsf).symm.trans
      (Finset.prod_coe_sort n.primeFactors (fun p : ℕ => p)).symm
  exact (ZMod.ringEquivCongr heq).trans
    (ZMod.prodEquivPi (fun p : n.primeFactors => (p : ℕ)) (by
      intro p q hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors q.property)).mpr (fun h => hpq (Subtype.ext h))))

private theorem squarefree_crt_apply (n : ℕ) (hsf : Squarefree n) (x : ZMod n)
    (p : n.primeFactors) :
    squarefree_crt n hsf x p = ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p) x :=
  RingHom.congr_fun (RingHom.ext_zmod
    ((Pi.evalRingHom (fun p : n.primeFactors => ZMod (p : ℕ)) p).comp
      (squarefree_crt n hsf).toRingHom) _) x

open scoped Classical in
private theorem unit_zero_sum_of_counts (n k : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (x : Fin k → ZMod n)
    (h2 : ∀ p : n.primeFactors,
      2 ≤ (Finset.univ.filter fun i => IsUnit (squarefree_crt n hsf (x i) p)).card) :
    ∃ a : Fin k → ZMod n, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0 := by
  classical
  let e := squarefree_crt n hsf
  have hpforce (p : n.primeFactors) : ∃ a : Fin k → ZMod p,
      (∀ i, IsUnit (a i)) ∧ ∑ i, a i * e (x i) p = 0 := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    have : NeZero (p : ℕ) := ⟨hp.ne_zero⟩
    have hp2 := hn.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors p.property)
    let f := ZMod.ringEquivCongr (pow_one (p : ℕ))
    have hu (i : Fin k) : Nat.Coprime (f.symm (e (x i) p)).val p ↔ IsUnit (e (x i) p) := by
      dsimp only [f]
      rw [ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val,
        ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    have hc : 2 ≤ (Finset.univ.filter fun i => Nat.Coprime (f.symm (e (x i) p)).val p).card := by
      convert h2 p using 1
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu, e]
    obtain ⟨a, ha, hz⟩ := unit_weighted_zero_sum_prime_power p 1 k hp hp2
      (fun i => f.symm (e (x i) p)) hc
    refine ⟨fun i => f (a i), fun i => (ha i).map f, ?_⟩
    simpa only [map_sum, map_mul, f.apply_symm_apply, map_zero] using congrArg f hz
  choose a ha hz using hpforce
  refine ⟨fun i => e.symm (fun p => a p i), ?_, ?_⟩
  · intro i
    exact (Pi.isUnit_iff.mpr (fun p => ha p i)).map e.symm
  · apply e.injective
    ext p
    simpa only [map_sum, map_mul, e.apply_symm_apply, map_zero,
      Finset.sum_apply, Pi.mul_apply, Pi.zero_apply] using hz p

private theorem jacobi_one_mem (n : ℕ) (hn : Odd n) : (1 : ZMod n) ∈ jacobiOneSet n := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  refine ⟨isUnit_one, ?_⟩
  apply (jacobiSym.mod_left' ?_).trans (jacobiSym.one_left n)
  apply (ZMod.intCast_eq_intCast_iff _ _ n).mp
  simp

private theorem kernel_weight_same_product (n p : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (hp : p.Prime) (hpn : p ∣ n) (x b : ZMod n) (hb : IsUnit b)
    (hx : ZMod.castHom hpn (ZMod p) x = 0) :
    ∃ a ∈ jacobiOneSet n, a * x = b * x := by
  obtain ⟨m, rfl⟩ := hpn
  have hcop := Nat.coprime_of_squarefree_mul hsf
  have hpnsq : ¬ IsSquare p := by
    rintro ⟨t, ht⟩
    have ht1 : t = 1 := Nat.isUnit_iff.mp (hp.squarefree t (by rw [ht]))
    exact hp.ne_one (by simpa only [ht1, one_mul] using ht)
  let f := ZMod.castHom (dvd_mul_right p m) (ZMod p)
  let g := ZMod.castHom (dvd_mul_left m p) (ZMod m)
  obtain ⟨a, ha, hab⟩ := units_subset_image_jacobi_kernel p m hn hpnsq hcop (g b) (hb.map g)
  refine ⟨a, ha, (ZMod.chineseRemainder hcop).injective ?_⟩
  have he : (ZMod.chineseRemainder hcop).toRingHom = f.prod g := Subsingleton.elim _ _
  change (ZMod.chineseRemainder hcop).toRingHom (a * x) =
    (ZMod.chineseRemainder hcop).toRingHom (b * x)
  rw [he]
  apply Prod.ext
  · change f (a * x) = f (b * x)
    simp only [map_mul, f, hx, mul_zero]
  · change g (a * x) = g (b * x)
    simp only [map_mul, g, hab]

open scoped Classical in
private theorem jacobi_zero_sum_of_few_units (n k : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (x : Fin k → ZMod n)
    (h2 : ∀ p : n.primeFactors,
      2 ≤ (Finset.univ.filter fun i => IsUnit (squarefree_crt n hsf (x i) p)).card)
    (h1 : (Finset.univ.filter fun i => IsUnit (x i)).card ≤ 1) :
    HasWeightedZeroSum (jacobiOneSet n) x := by
  classical
  obtain ⟨b, hb, hz⟩ := unit_zero_sum_of_counts n k hn hsf x h2
  have hnorm : ∃ a : Fin k → ZMod n, (∀ i, IsUnit (a i)) ∧
      (∑ i, a i * x i = 0) ∧ ∀ i, IsUnit (x i) → a i = 1 := by
    by_cases hu : ∃ j, IsUnit (x j)
    · obtain ⟨j, hj⟩ := hu
      let u := (hb j).unit
      refine ⟨fun i => (↑u⁻¹ : ZMod n) * b i, fun i => u⁻¹.isUnit.mul (hb i), ?_, ?_⟩
      · simpa only [Finset.mul_sum, ← mul_assoc, mul_zero] using
          congrArg ((↑u⁻¹ : ZMod n) * ·) hz
      · intro i hi
        have hij : i = j := Finset.card_le_one.mp h1 i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        subst i
        change (↑u⁻¹ : ZMod n) * b j = 1
        rw [← (hb j).unit_spec]
        exact Units.inv_mul u
    · exact ⟨b, hb, hz, fun i hi => (hu ⟨i, hi⟩).elim⟩
  obtain ⟨b, hb, hz, hnorm⟩ := hnorm
  have hrep (i : Fin k) : ∃ a ∈ jacobiOneSet n, a * x i = b i * x i := by
    by_cases hi : IsUnit (x i)
    · exact ⟨1, jacobi_one_mem n hn, by rw [hnorm i hi]⟩
    · have hp : ∃ p : n.primeFactors, ¬ IsUnit (squarefree_crt n hsf (x i) p) := by
        by_contra! h
        exact hi (by simpa using (Pi.isUnit_iff.mpr h).map (squarefree_crt n hsf).symm)
      obtain ⟨p, hp⟩ := hp
      have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      have hpx : squarefree_crt n hsf (x i) p = 0 := by
        simpa only [isUnit_iff_ne_zero, not_ne_iff] using hp
      exact kernel_weight_same_product n p hn hsf Fact.out (Nat.dvd_of_mem_primeFactors p.property)
        (x i) (b i) (hb i) (by rwa [squarefree_crt_apply] at hpx)
  choose a ha heq using hrep
  exact ⟨a, ha, (Finset.sum_congr rfl (fun i _ => heq i)).trans hz⟩

private theorem square_crt_kernel (p m : ℕ) (hn : Odd (p * m)) (hp : p.Prime)
    (hcop : p.Coprime m) (r : ZMod p) (hr : IsUnit r) :
    (ZMod.chineseRemainder hcop).symm (r ^ 2, 1) ∈ jacobiOneSet (p * m) := by
  have hm0 : m ≠ 0 := (Nat.odd_mul.mp hn).2.pos.ne'
  have : NeZero (p * m) := ⟨hn.pos.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let e := ZMod.chineseRemainder hcop
  let f := ZMod.castHom (dvd_mul_right p m) (ZMod p)
  let g := ZMod.castHom (dvd_mul_left m p) (ZMod m)
  let v := e.symm (r ^ 2, 1)
  have he : e.toRingHom = f.prod g := Subsingleton.elim _ _
  have hv : f v = r ^ 2 ∧ g v = 1 := by
    have h := e.apply_symm_apply (r ^ 2, 1)
    change e.toRingHom v = _ at h
    rw [he] at h
    exact Prod.mk.inj h
  refine ⟨?_, ?_⟩
  · exact (Prod.isUnit_iff.mpr ⟨hr.pow 2, isUnit_one⟩).map e.symm
  · change jacobiSym (v.val : ℤ) (p * m) = 1
    rw [jacobiSym.mul_right' _ hp.ne_zero hm0]
    have hJp : jacobiSym (v.val : ℤ) p = 1 := by
      have hc : (r.val : ℤ).gcd p = 1 := by
        simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec] using
          ZMod.val_coe_unit_coprime hr.unit
      apply (jacobiSym.mod_left' ?_).trans (jacobiSym.sq_one' hc)
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
      have hfv : (v.val : ZMod p) = r ^ 2 :=
        (ZMod.cast_eq_val v).symm.trans ((ZMod.castHom_apply v).symm.trans hv.1)
      simpa only [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val] using hfv
    have hJm : jacobiSym (v.val : ℤ) m = 1 := by
      apply (jacobiSym.mod_left' ?_).trans (jacobiSym.one_left m)
      apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
      simpa only [g, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast, Int.cast_one] using
        hv.2
    rw [hJp, hJm, one_mul]

open scoped Classical in
private theorem jacobi_zero_sum_of_three_coprime (n k : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (x : Fin k → ZMod n)
    (h2 : ∀ p : n.primeFactors,
      2 ≤ (Finset.univ.filter fun i => IsUnit (squarefree_crt n hsf (x i) p)).card)
    (h3 : ∃ p : n.primeFactors,
      3 ≤ (Finset.univ.filter fun i => IsUnit (squarefree_crt n hsf (x i) p)).card) :
    HasWeightedZeroSum (jacobiOneSet n) x := by
  classical
  obtain ⟨b, hb, hz⟩ := unit_zero_sum_of_counts n k hn hsf x h2
  obtain ⟨p, h3⟩ := h3
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hpn := Nat.dvd_of_mem_primeFactors p.property
  have h7p := h7 p p.property
  have h3' : 3 ≤ (Finset.univ.filter fun i => IsUnit (ZMod.castHom hpn (ZMod p) (x i))).card := by
    convert h3 using 1
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, squarefree_crt_apply]
  clear h3 h2 h7
  generalize hpv : (p : ℕ) = q at hp hpn h7p h3'
  obtain ⟨m, hm⟩ := hpn
  subst n
  have hcop := Nat.coprime_of_squarefree_mul hsf
  have hqnsq : ¬ IsSquare q := by
    rintro ⟨t, ht⟩
    have ht1 : t = 1 := Nat.isUnit_iff.mp (hp.squarefree t (by rw [ht]))
    exact hp.ne_one (by simpa only [ht1, one_mul] using ht)
  let e := ZMod.chineseRemainder hcop
  let f := ZMod.castHom (dvd_mul_right q m) (ZMod q)
  let g := ZMod.castHom (dvd_mul_left m q) (ZMod m)
  have he : e.toRingHom = f.prod g := Subsingleton.elim _ _
  have hlift (i : Fin k) : ∃ a ∈ jacobiOneSet (q * m), g a = g (b i) :=
    units_subset_image_jacobi_kernel q m hn hqnsq hcop (g (b i)) ((hb i).map g)
  choose a ha hag using hlift
  let d := ZMod.ringEquivCongr (pow_one q)
  have hc : 3 ≤ (Finset.univ.filter fun i => IsUnit (d.symm (f (a i) * f (x i)))).card := by
    convert h3' using 1
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnit_map_iff,
      IsUnit.mul_iff, (ha i).1.map f, true_and, f]
  obtain ⟨c, hc, hcz⟩ := unit_square_weighted_zero_sum_prime_power q 1 k hp h7p
    (fun i => d.symm (f (a i) * f (x i))) hc
  have hr (i : Fin k) : ∃ r : ZMod q, IsUnit r ∧ r ^ 2 = d (c i) := by
    obtain ⟨r, hr, hr2⟩ := hc i
    exact ⟨d r, hr.map d, by rw [← map_pow, hr2]⟩
  choose r hr hr2 using hr
  let v (i : Fin k) := e.symm ((r i) ^ 2, 1)
  have hv (i : Fin k) : v i ∈ jacobiOneSet (q * m) := square_crt_kernel q m hn hp hcop (r i) (hr i)
  have hvg (i : Fin k) : g (v i) = 1 := by
    have h := e.apply_symm_apply ((r i) ^ 2, 1)
    change e.toRingHom (v i) = _ at h
    rw [he] at h
    exact congrArg Prod.snd h
  have hvf (i : Fin k) : f (v i) = (r i) ^ 2 := by
    have h := e.apply_symm_apply ((r i) ^ 2, 1)
    change e.toRingHom (v i) = _ at h
    rw [he] at h
    exact congrArg Prod.fst h
  refine ⟨fun i => a i * v i, ?_, e.injective ?_⟩
  · intro i
    refine ⟨(ha i).1.mul (hv i).1, ?_⟩
    rw [ZMod.val_mul, Int.natCast_mod, ← jacobiSym.mod_left, Int.natCast_mul,
      jacobiSym.mul_left, (ha i).2, (hv i).2, one_mul]
  · rw [map_zero]
    change e.toRingHom (∑ i, a i * v i * x i) = 0
    rw [he]
    apply Prod.ext
    · change f (∑ i, a i * v i * x i) = 0
      have h := congrArg d hcz
      simpa only [map_sum, map_mul, d.apply_symm_apply, map_zero, hvf, hr2,
        mul_left_comm, mul_assoc] using h
    · change g (∑ i, a i * v i * x i) = 0
      simpa only [map_sum, map_mul, hvg, mul_one, hag, map_zero] using congrArg g hz

private theorem consecutive_of_full_zero_sum (n k : ℕ) (hk : 0 < k) (A : Set (ZMod n))
    (x : Fin k → ZMod n) (h : HasWeightedZeroSum A x) :
    HasConsecutiveWeightedZeroSumSubseq A x := by
  obtain ⟨a, ha, hz⟩ := h
  refine ⟨Finset.univ, ⟨⟨0, hk⟩, Finset.mem_univ _⟩, ⟨0, k, ?_⟩, a, fun i _ => ha i, hz⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
  exact ⟨Nat.zero_le _, i.isLt.le⟩

private theorem consecutive_lift_of_zero_coordinate (p m k : ℕ) (hn : p * m ≠ 0)
    (hcop : p.Coprime m)
    (x : Fin k → ZMod (p * m))
    (hx : ∀ i, ZMod.castHom (dvd_mul_right p m) (ZMod p) (x i) = 0)
    (A : Set (ZMod (p * m)))
    (hA : {z : ZMod m | IsUnit z} ⊆ ZMod.castHom (dvd_mul_left m p) (ZMod m) '' A)
    (h : HasConsecutiveWeightedZeroSumSubseq {z : ZMod m | IsUnit z}
      (fun i => ZMod.castHom (dvd_mul_left m p) (ZMod m) (x i))) :
    HasConsecutiveWeightedZeroSumSubseq A x := by
  classical
  have : NeZero (p * m) := ⟨hn⟩
  obtain ⟨J, hJ, hI, b, hb, hz⟩ := h
  let e : Fin J.card ≃ J := J.equivFin.symm
  have hreindex (f : Fin k → ZMod m) : ∑ i, f (e i) = ∑ i ∈ J, f i :=
    (e.sum_comp (fun j => f j)).trans (Finset.sum_coe_sort J f)
  have hdiv (i : Fin J.card) : (p : ZMod (p * m)) ∣ x (e i) := by
    have hxi := hx (e i)
    rw [← ZMod.natCast_zmod_val (x (e i)), map_natCast] at hxi
    have hd : p ∣ (x (e i)).val := (ZMod.natCast_eq_zero_iff _ _).mp hxi
    obtain ⟨v, hv⟩ := hd
    exact ⟨(v : ZMod (p * m)), by rw [← ZMod.natCast_zmod_val (x (e i)), hv, Nat.cast_mul]⟩
  obtain ⟨a, ha, hsum⟩ := weighted_zero_sum_of_image p m J.card hcop (fun i => x (e i)) hdiv
    A {z : ZMod m | IsUnit z} hA ⟨fun i => b (e i), fun i => hb _ (e i).property,
      (hreindex _).trans hz⟩
  let w (i : Fin k) := if hi : i ∈ J then a (e.symm ⟨i, hi⟩) else 0
  have hw (i : Fin J.card) : w (e i) = a i := by simp [w]
  refine ⟨J, hJ, hI, w, ?_, ?_⟩
  · intro i hi
    simpa only [w, dite_eq_left hi] using ha (e.symm ⟨i, hi⟩)
  · have hreindex' (f : Fin k → ZMod (p * m)) : ∑ i, f (e i) = ∑ i ∈ J, f i :=
      (e.sum_comp (fun j => f j)).trans (Finset.sum_coe_sort J f)
    rw [← hreindex']
    simpa only [hw] using hsum

private theorem consecutive_of_embedding (n k l : ℕ) (A : Set (ZMod n))
    (x : Fin k → ZMod n) (f : Fin l ↪ Fin k)
    (hf : ∀ s t : Fin l, s ≤ t → f s ≤ f t)
    (hI : ∀ s t : Fin l, (Finset.Icc s t).map f = Finset.Icc (f s) (f t))
    (h : HasConsecutiveWeightedZeroSumSubseq A (fun i => x (f i))) :
    HasConsecutiveWeightedZeroSumSubseq A x := by
  classical
  obtain ⟨s, t, hst, a, ha, hz⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp h
  let b := Function.extend f a (fun _ => 0)
  have hb (i : Fin l) : b (f i) = a i := f.injective.extend_apply a (fun _ => 0) i
  apply hasConsecutiveWeightedZeroSumSubseq_iff.mpr
  refine ⟨f s, f t, hf s t hst, b, ?_, ?_⟩
  · intro i hi
    rw [← hI] at hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    rw [hb]
    exact ha j hj
  · rw [← hI, Finset.sum_map]
    simpa only [hb] using hz

open scoped Classical in
private theorem half_without_nonzero (p l : ℕ) (y : Fin (l + l) → ZMod p)
    (h : (Finset.univ.filter fun i => y i ≠ 0).card ≤ 1) :
    ∃ f : Fin l ↪ Fin (l + l),
      (∀ s t : Fin l, s ≤ t → f s ≤ f t) ∧
      (∀ s t : Fin l, (Finset.Icc s t).map f = Finset.Icc (f s) (f t)) ∧ ∀ i, y (f i) = 0 := by
  classical
  by_cases hf : ∀ i : Fin l, y (i.castAdd l) = 0
  · exact ⟨Fin.castAddEmb l, fun i j h => by change i.val ≤ j.val; exact h,
      Fin.map_castAddEmb_Icc l, hf⟩
  · push Not at hf
    obtain ⟨i, hi⟩ := hf
    refine ⟨Fin.natAddEmb l, fun _ _ h => Nat.add_le_add_left h l, Fin.map_natAddEmb_Icc l, ?_⟩
    intro j
    by_contra hj
    have heq : i.castAdd l = j.natAdd l := Finset.card_le_one.mp h _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    have heqv : i.val = l + j.val := congrArg Fin.val heq
    have := i.isLt
    omega

private theorem unit_consecutive_upper (n : ℕ) (hn : Odd n) (hsf : Squarefree n) :
    2 ^ Ω n ∈ weightedConsecutiveDefiningSet n {z : ZMod n | IsUnit z} := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨pow_pos (by decide) _, fun x => ?_⟩
    by_cases hn1 : n = 1
    · subst n
      exact consecutive_of_full_zero_sum 1 _ (pow_pos (by decide) _) _ x
        ⟨fun _ => 1, fun _ => isUnit_one, Subsingleton.elim _ _⟩
    · by_cases h2 : ∀ p : n.primeFactors,
          2 ≤ (Finset.univ.filter fun i => IsUnit (squarefree_crt n hsf (x i) p)).card
      · exact consecutive_of_full_zero_sum n _ (pow_pos (by decide) _) _ x
          (unit_zero_sum_of_counts n _ hn hsf x h2)
      · push Not at h2
        obtain ⟨p, hp⟩ := h2
        have hP := Nat.prime_of_mem_primeFactors p.property
        have hpn := Nat.dvd_of_mem_primeFactors p.property
        have hs : (Finset.univ.filter fun i =>
            IsUnit (ZMod.castHom hpn (ZMod p) (x i))).card ≤ 1 := by
          have hle : (Finset.univ.filter fun i =>
              IsUnit (squarefree_crt n hsf (x i) p)).card ≤ 1 := by omega
          convert hle using 1
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, squarefree_crt_apply]
        generalize hpv : (p : ℕ) = q at hP hpn hs
        clear p hp hpv
        obtain ⟨m, rfl⟩ := hpn
        have hmo := (Nat.odd_mul.mp hn).2
        have hmsf := hsf.squarefree_of_dvd (dvd_mul_left m q)
        have hcop := Nat.coprime_of_squarefree_mul hsf
        have hmLt : m < q * m := by nlinarith [hP.two_le, hmo.pos]
        have hU := ih m hmLt hmo hmsf
        have hlen : 2 ^ Ω (q * m) = 2 ^ Ω m + 2 ^ Ω m := by
          rw [ArithmeticFunction.cardFactors_mul hP.ne_zero hmo.pos.ne',
            ArithmeticFunction.cardFactors_apply_prime hP, pow_add, pow_one]
          omega
        revert hs x
        rw [hlen]
        intro x hs
        let l := 2 ^ Ω m
        let f := ZMod.castHom (dvd_mul_right q m) (ZMod q)
        let g := ZMod.castHom (dvd_mul_left m q) (ZMod m)
        have : Fact q.Prime := ⟨hP⟩
        have hs' : (Finset.univ.filter fun i => f (x i) ≠ 0).card ≤ 1 := by
          convert hs using 1
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnit_iff_ne_zero, f]
        obtain ⟨e, he, hI, hex⟩ := half_without_nonzero q l (fun i => f (x i)) hs'
        have hA : {z : ZMod m | IsUnit z} ⊆ g '' {z : ZMod (q * m) | IsUnit z} := by
          rintro y hy
          have : NeZero (q * m) := ⟨hn.pos.ne'⟩
          obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (dvd_mul_left m q) hy.unit
          refine ⟨v, v.isUnit, ?_⟩
          dsimp only [g]
          rw [ZMod.castHom_apply, ← ZMod.unitsMap_val (dvd_mul_left m q), hv, hy.unit_spec]
        apply consecutive_of_embedding (q * m) _ l _ x e he hI
        exact consecutive_lift_of_zero_coordinate q m l hn.pos.ne' hcop (fun i => x (e i)) hex _ hA
          (hU.2 (fun i => g (x (e i))))

open scoped Classical in
private theorem zero_term_of_two_units (n k : ℕ) (hsf : Squarefree n) (hk : 3 ≤ k)
    (x : Fin k → ZMod n) (h1 : 1 < (Finset.univ.filter fun i => IsUnit (x i)).card)
    (h3 : ∀ p : n.primeFactors,
      (Finset.univ.filter fun i => IsUnit (squarefree_crt n hsf (x i) p)).card < 3) :
    ∃ i, x i = 0 := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  have hpair : ({u, v} : Finset (Fin k)).card = 2 := Finset.card_pair huv
  have hrem : (Finset.univ \ {u, v} : Finset (Fin k)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff]
    simpa only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair] using
      (show 0 < k - 2 by omega)
  obtain ⟨w, hw⟩ := hrem
  refine ⟨w, (squarefree_crt n hsf).injective ?_⟩
  ext p
  rw [map_zero, Pi.zero_apply]
  have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  apply not_ne_iff.mp
  intro hwp
  let J := Finset.univ.filter fun i => IsUnit (squarefree_crt n hsf (x i) p)
  have hsub : {u, v} ⊆ J := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hu).2.map (squarefree_crt n hsf)).map
          (Pi.evalRingHom (fun p : n.primeFactors => ZMod (p : ℕ)) p)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hv).2.map (squarefree_crt n hsf)).map
          (Pi.evalRingHom (fun p : n.primeFactors => ZMod (p : ℕ)) p)⟩
  have hlt : J.card < 3 := by
    convert h3 p using 1
    congr 1
    ext i
    simp only [J, Finset.mem_filter, Finset.mem_univ]
  have hle : J.card ≤ 2 := by omega
  have heq : {u, v} = J := Finset.eq_of_subset_of_card_le hsub (by rw [hpair]; exact hle)
  have hwJ : w ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUnit_iff_ne_zero.mpr hwp⟩
  exact (Finset.mem_sdiff.mp hw).2 (heq.symm ▸ hwJ)

private theorem jacobi_consecutive_upper (n : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (hnp : ¬ n.Prime) (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) :
    2 ^ Ω n ∈ weightedConsecutiveDefiningSet n (jacobiOneSet n) := by
  classical
  refine ⟨pow_pos (by decide) _, fun x => ?_⟩
  by_cases hn1 : n = 1
  · subst n
    exact consecutive_of_full_zero_sum 1 _ (pow_pos (by decide) _) _ x
      ⟨fun _ => 1, fun _ => jacobi_one_mem 1 (by decide), Subsingleton.elim _ _⟩
  · have hΩ0 : 0 < Ω n :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by have := hn.pos; omega)
    have hΩ1 : Ω n ≠ 1 := fun h => hnp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
    have hΩ2 : 2 ≤ Ω n := by omega
    have hk : 3 ≤ 2 ^ Ω n := (show 3 ≤ 2 ^ 2 by decide).trans
      (pow_le_pow_right₀ (by decide) hΩ2)
    by_cases h2 : ∀ p : n.primeFactors,
        2 ≤ (Finset.univ.filter fun i => IsUnit (squarefree_crt n hsf (x i) p)).card
    · by_cases h3 : ∃ p : n.primeFactors,
          3 ≤ (Finset.univ.filter fun i => IsUnit (squarefree_crt n hsf (x i) p)).card
      · exact consecutive_of_full_zero_sum n _ (pow_pos (by decide) _) _ x
          (jacobi_zero_sum_of_three_coprime n _ hn hsf h7 x h2 h3)
      · by_cases h1 : (Finset.univ.filter fun i => IsUnit (x i)).card ≤ 1
        · exact consecutive_of_full_zero_sum n _ (pow_pos (by decide) _) _ x
            (jacobi_zero_sum_of_few_units n _ hn hsf x h2 h1)
        · push Not at h3 h1
          obtain ⟨i, hi⟩ := zero_term_of_two_units n _ hsf hk x h1 h3
          exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr
            ⟨i, i, le_rfl, fun _ => 1, fun _ _ => jacobi_one_mem n hn, by simp [hi]⟩
    · push Not at h2
      obtain ⟨p, hp⟩ := h2
      have hP := Nat.prime_of_mem_primeFactors p.property
      have hpn := Nat.dvd_of_mem_primeFactors p.property
      have hs : (Finset.univ.filter fun i =>
          IsUnit (ZMod.castHom hpn (ZMod p) (x i))).card ≤ 1 := by
        have hle : (Finset.univ.filter fun i =>
            IsUnit (squarefree_crt n hsf (x i) p)).card ≤ 1 := by omega
        convert hle using 1
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, squarefree_crt_apply]
      generalize hpv : (p : ℕ) = q at hP hpn hs
      clear p hp hpv h7
      obtain ⟨m, rfl⟩ := hpn
      have hmo := (Nat.odd_mul.mp hn).2
      have hmsf := hsf.squarefree_of_dvd (dvd_mul_left m q)
      have hcop := Nat.coprime_of_squarefree_mul hsf
      have hU := unit_consecutive_upper m hmo hmsf
      have hlen : 2 ^ Ω (q * m) = 2 ^ Ω m + 2 ^ Ω m := by
        rw [ArithmeticFunction.cardFactors_mul hP.ne_zero hmo.pos.ne',
          ArithmeticFunction.cardFactors_apply_prime hP, pow_add, pow_one]
        omega
      revert hs x
      rw [hlen]
      intro x hs
      let l := 2 ^ Ω m
      let f := ZMod.castHom (dvd_mul_right q m) (ZMod q)
      let g := ZMod.castHom (dvd_mul_left m q) (ZMod m)
      have : Fact q.Prime := ⟨hP⟩
      have hs' : (Finset.univ.filter fun i => f (x i) ≠ 0).card ≤ 1 := by
        convert hs using 1
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnit_iff_ne_zero, f]
      obtain ⟨e, he, hI, hex⟩ := half_without_nonzero q l (fun i => f (x i)) hs'
      have hqnsq : ¬ IsSquare q := by
        rintro ⟨t, ht⟩
        have ht1 : t = 1 := Nat.isUnit_iff.mp (hP.squarefree t (by rw [ht]))
        exact hP.ne_one (by simpa only [ht1, one_mul] using ht)
      have hA : {z : ZMod m | IsUnit z} ⊆ g '' jacobiOneSet (q * m) := by
        rintro y hy
        exact units_subset_image_jacobi_kernel q m hn hqnsq hcop y hy
      apply consecutive_of_embedding (q * m) _ l _ x e he hI
      exact consecutive_lift_of_zero_coordinate q m l hn.pos.ne' hcop (fun i => x (e i)) hex _ hA
        (hU.2 (fun i => g (x (e i))))

private theorem unit_consecutive_prime (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    IsLeast (weightedConsecutiveDefiningSet p {z : ZMod p | IsUnit z}) 2 := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · simpa only [ArithmeticFunction.cardFactors_apply_prime hp, pow_one] using
      unit_consecutive_upper p ho hp.squarefree
  · rintro k ⟨hk, hx⟩
    by_contra h
    have hk1 : k = 1 := by omega
    subst k
    obtain ⟨s, t, hst, a, ha, hz⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp (hx (fun _ => 1))
    have ht : t = s := Subsingleton.elim _ _
    have ha0 := (ha s (Finset.mem_Icc.mpr ⟨le_rfl, hst⟩)).ne_zero
    exact ha0 (by simpa only [ht, Finset.Icc_self, Finset.sum_singleton, mul_one] using hz)

private theorem unit_consecutive_constant (n : ℕ) (hn : Odd n) (hsf : Squarefree n) :
    IsLeast (weightedConsecutiveDefiningSet n {z : ZMod n | IsUnit z}) (2 ^ Ω n) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨unit_consecutive_upper n hn hsf, ?_⟩
    intro k hk
    by_cases hn1 : n = 1
    · subst n
      simp only [ArithmeticFunction.cardFactors_one, pow_zero]
      have hkpos : 0 < k := hk.1
      omega
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      have hpo := hn.of_dvd_nat hpn
      obtain ⟨m, rfl⟩ := hpn
      have hmo := (Nat.odd_mul.mp hn).2
      have hmsf := hsf.squarefree_of_dvd (dvd_mul_left m p)
      have hcop := Nat.coprime_of_squarefree_mul hsf
      have hmLt : m < p * m := by nlinarith [hp.two_le, hmo.pos]
      have hmc := ih m hmLt hmo hmsf
      have hpc := unit_consecutive_prime p hp hpo
      let S := weightedConsecutiveDefiningSet (p * m) {z : ZMod (p * m) | IsUnit z}
      have hex : ∃ c, c ∈ S := ⟨2 ^ Ω (p * m), unit_consecutive_upper (p * m) hn hsf⟩
      let c := Nat.find hex
      have hmin : IsLeast S c := Nat.isLeast_find hex
      let e := ZMod.chineseRemainder hcop
      have hprod : 2 * 2 ^ Ω m ≤ c := by
        apply consecutive_prod_ring_ge (R := ZMod p) (R' := ZMod m) (M := ZMod p) (N := ZMod m)
          {z : ZMod p | IsUnit z} {z : ZMod m | IsUnit z}
          (by simpa only [weightedConsecutiveDefiningSet,
            hasConsecutiveWeightedZeroSumSubseq_iff, smul_eq_mul] using hpc)
          (by simpa only [weightedConsecutiveDefiningSet,
            hasConsecutiveWeightedZeroSumSubseq_iff, smul_eq_mul] using hmc)
        constructor
        · refine ⟨hmin.1.1, fun x => ?_⟩
          obtain ⟨s, t, hst, a, ha, hz⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp
            (hmin.1.2 (fun i => e.symm (x i)))
          refine ⟨s, t, hst, fun i => e (a i), ?_, ?_⟩
          · intro i hi
            exact Prod.isUnit_iff.mp ((ha i hi).map e)
          · change ∑ i ∈ Finset.Icc s t, e (a i) * x i = 0
            simpa only [map_sum, map_mul, e.apply_symm_apply, map_zero] using congrArg e hz
        · rintro l ⟨hl, hx⟩
          apply hmin.2
          refine ⟨hl, fun y => ?_⟩
          obtain ⟨s, t, hst, b, hb, hz⟩ := hx (fun i => e (y i))
          apply hasConsecutiveWeightedZeroSumSubseq_iff.mpr
          refine ⟨s, t, hst, fun i => e.symm (b i), ?_, ?_⟩
          · intro i hi
            exact (Prod.isUnit_iff.mpr (hb i hi)).map e.symm
          · change ∑ i ∈ Finset.Icc s t, b i * e (y i) = 0 at hz
            simpa only [map_sum, map_mul, e.symm_apply_apply, map_zero] using congrArg e.symm hz
      have hpow : 2 ^ Ω (p * m) = 2 * 2 ^ Ω m := by
        rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hmo.pos.ne',
          ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
      rw [hpow]
      exact hprod.trans (hmin.2 hk)

/-- **Consecutive constant for the weights of Jacobi symbol one.** For a
natural number $n$ and $A \subseteq \mathbb{Z}/n\mathbb{Z}$, let $C_A(n)$ denote the least positive
integer $k$ such that every sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}/n\mathbb{Z}$ has a block of
consecutive terms $x_s, \dots, x_t$ with $s \le t$ and weights $a_s, \dots, a_t \in A$ such that
$a_s x_s + \dots + a_t x_t = 0$. Let $n$ be an odd squarefree natural number and let
$S(n)$ be the set of units $x$ of $\mathbb{Z}/n\mathbb{Z}$ with Jacobi symbol
$\left(\frac{x}{n}\right) = 1$. If $n$ is prime, then $C_{S(n)}(n) = 3$. If $n$ is not prime and
every prime divisor of $n$ is at least $7$, then $C_{S(n)}(n) = 2^{\Omega(n)}$, where $\Omega(n)$ is
the number of prime factors of $n$ counted with multiplicity.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 24
(`jis-2024-24.1.7-thm-24`). -/
public theorem jacobi_consecutive_constant (n : ℕ) (hn : Odd n) (hsf : Squarefree n) :
    (n.Prime → IsLeast (consecutiveSet n (jacobiOneSet n)) 3) ∧
    (¬ n.Prime → (∀ p ∈ n.primeFactors, 7 ≤ p) →
      IsLeast (consecutiveSet n (jacobiOneSet n)) (2 ^ Ω n))
    := by
  constructor
  · intro hp
    rw [jacobi_one_eq_unit_squares n hp]
    exact (quadratic_residue_weighted_zero_sum_constants n hp (hn.ne_two_of_dvd_nat dvd_rfl)).1
  · intro hnp h7
    have hU : IsLeast (consecutiveSet n {z : ZMod n | IsUnit z}) (2 ^ Ω n) := by
      simpa only [weightedConsecutiveDefiningSet, hasConsecutiveWeightedZeroSumSubseq_iff] using
        unit_consecutive_constant n hn hsf
    refine ⟨?_, ?_⟩
    · simpa only [weightedConsecutiveDefiningSet, hasConsecutiveWeightedZeroSumSubseq_iff] using
        jacobi_consecutive_upper n hn hsf hnp h7
    · rintro k ⟨hk, hx⟩
      apply hU.2
      refine ⟨hk, fun x => ?_⟩
      obtain ⟨s, t, hst, a, ha, hz⟩ := hx x
      exact ⟨s, t, hst, a, fun i hi => (ha i hi).1, hz⟩


end

end MetaMathlibExt
