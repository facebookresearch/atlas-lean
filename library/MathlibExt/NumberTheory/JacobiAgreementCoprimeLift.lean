/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import Mathlib.Data.Finset.Preimage
import MathlibExt.NumberTheory.JacobiAgreementChineseRemainder
import MathlibExt.NumberTheory.JacobiKernelLift
import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants
import MathlibExt.NumberTheory.UnitSquareThreeSumset
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower

/-!
# Lifting the Jacobi kernel into the Jacobi agreement set

For odd `n` and prime divisors `p` and `p'` of `n` with `p` coprime to `n / p`, every unit
of Jacobi symbol one modulo `n / p` lifts to a unit modulo `n` whose Jacobi symbol agrees
with its Legendre symbol modulo `p'`. When `p = p'` we lift with residue one modulo `p`;
otherwise we prescribe the sign modulo `p` to match the sign already fixed modulo `p'`.

For distinct primes $p',q$ at least seven, the Jacobi agreement weights modulo $p'q$
correspond under the Chinese remainder theorem to units modulo $p'$ and nonzero squares
modulo $q$. The weighted Davenport constant for these weights is four: the supports of the
coordinate words determine a cancelling subword of any four-term word, and a bad pair
modulo $q$ together with an isolated term modulo $p'$ gives a three-term obstruction.

## References

* Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to the
  Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, pp. 1–17,
  Lemma 28 (statement on p. 10, proof on pp. 10–11).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul/paul4.pdf
* In the same article, Theorem 34 (p. 13), using Lemma 9 (p. 4), Lemma 16 and Corollary 19
  (p. 6), and Observation 30 and Lemma 31 (p. 11). The CRT lift is reused from
  `jacobi_kernel_prod_units_subset_crt_image`. The component sums use
  `unit_weighted_zero_sum_prime_power`, `unit_square_weighted_zero_sum_prime_power`, and
  `quadratic_residue_weighted_zero_sum_constants`.
* Simon Griffiths, *The Erdős–Ginzburg–Ziv theorem with units*, Discrete Mathematics 308
  (2008), pp. 5473–5484, Lemma 2.1, the original source for Lemma 16.
* M. N. Chintamani and B. K. Moriya, *Generalizations of some zero sum theorems*, Proceedings
  of the Indian Academy of Sciences (Mathematical Sciences) 122 (2012), pp. 15–21, Lemma 1,
  the three-square-weight result underlying Corollary 19.
* D. J. Grynkiewicz, L. E. Marchan and O. Ordaz, *A weighted generalization of two
  theorems of Gao*, Ramanujan Journal 28 (2012), pp. 323–340, Lemma 3.1, cited for the
  lower-bound construction underlying Lemma 9.
* Sukumar Das Adhikari and Purusottam Rath, *Davenport constant with weights and some related
  questions*, INTEGERS 6 (2006), Article A30, Theorem 3(i), for the quadratic-residue-weighted
  Davenport constant used in Theorem 34.
-/

namespace MetaMathlibExt

/-- **Jacobi kernel set.** `S(n)` consists of the units `x` of `ZMod n` for which the Jacobi
symbol of `x.val` modulo `n` is one. For positive `n`, `x.val` is the least nonnegative
representative. -/
@[expose] public def jacobiOneSet (n : ℕ) : Set (ZMod n) :=
  {x : ZMod n | IsUnit x ∧ jacobiSym ((x.val : ℕ) : ℤ) n = 1}

/-- **Jacobi agreement set.** `L(n;p)` consists of the units `x` of `ZMod n` for which the Jacobi
symbols of `x.val` modulo `n` and modulo `p` agree. -/
@[expose] public def jacobiEqSet (n p : ℕ) : Set (ZMod n) :=
  {x : ZMod n | IsUnit x ∧ jacobiSym ((x.val : ℕ) : ℤ) n = jacobiSym ((x.val : ℕ) : ℤ) p}

/-- **Membership in the Jacobi kernel set.** A residue `x` modulo `n` belongs precisely when
it is a unit and `x.val` has Jacobi symbol one modulo `n`. -/
public theorem mem_jacobiOneSet_iff {n : ℕ} {x : ZMod n} :
    x ∈ jacobiOneSet n ↔ IsUnit x ∧ jacobiSym x.val n = 1 := Iff.rfl

/-- **Membership in the Jacobi agreement set.** A residue `x` modulo `n` belongs precisely when
it is a unit and the Jacobi symbols of `x.val` modulo `n` and modulo `p` agree. -/
public theorem mem_jacobiEqSet_iff {n p : ℕ} {x : ZMod n} :
    x ∈ jacobiEqSet n p ↔ IsUnit x ∧ jacobiSym x.val n = jacobiSym x.val p := Iff.rfl

/-- **Lifting the Jacobi kernel into the Jacobi agreement set.** Let $n$ be an odd natural number
and let $p$, $p'$ be prime divisors of $n$ with $p$ coprime to $n' = n/p$. For a residue $x$ modulo
$N$ and an odd $m$, write $(x/m)$ for the Jacobi symbol $(a/m)$ of the representative
$0 \le a < N$ of $x$. Let $U(m)$ be the group of units of $\mathbb{Z}_m = \mathbb{Z}/m\mathbb{Z}$,
let $S(n') = \{y \in U(n') : (y/n') = 1\}$ and $L(n;p') = \{x \in U(n) : (x/n) = (x/p')\}$, and
let $f_{n,n'} : \mathbb{Z}_n \to \mathbb{Z}_{n'}$ be reduction modulo $n'$. Then
$S(n') \subseteq f_{n,n'}(L(n;p'))$: every $y \in S(n')$ equals $f_{n,n'}(x)$ for some
$x \in L(n;p')$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Lemma 28
(`jis-2024-24.1.7-lem-28`). -/
public theorem jacobi_kernel_subset_image_jacobi_eq_legendre (n p p' : ℕ) (hn : Odd n)
    (hp : p.Prime) (hp' : p'.Prime) (hpn : p ∣ n) (hp'n : p' ∣ n)
    (hcop : Nat.Coprime p (n / p)) (y : ZMod (n / p)) (hy : y ∈ jacobiOneSet (n / p)) :
    ∃ x ∈ jacobiEqSet n p', ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p)) x = y := by
  obtain ⟨hyu, hyJ⟩ := mem_jacobiOneSet_iff.mp hy
  have hm : n / p * p = n := Nat.div_mul_cancel hpn
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : NeZero (n / p) := ⟨(Nat.div_ne_zero_iff_of_dvd hpn).mpr ⟨hn.pos.ne', hp.ne_zero⟩⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (n / p * p) := ⟨hm.trans_ne hn.pos.ne'⟩
  -- Choose the residue modulo `p` before applying CRT.
  obtain ⟨z, hz, hsign⟩ : ∃ z : ZMod p, IsUnit z ∧
      ∀ a : ℕ, a ≡ z.val [MOD p] → a ≡ y.val [MOD n / p] →
        jacobiSym z.val p = jacobiSym a p' := by
    by_cases h : p = p'
    · subst p'
      exact ⟨1, isUnit_one, fun _ ha _ ↦ (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr ha)).symm⟩
    · have hp'm : p' ∣ n / p := ((hp'.dvd_mul).mp (hm.symm ▸ hp'n)).resolve_right
        (fun hdiv ↦ h ((Nat.prime_dvd_prime_iff_eq hp' hp).mp hdiv).symm)
      have hycop : Nat.Coprime y.val (n / p) := by
        simpa only [IsUnit.unit_spec] using ZMod.val_coe_unit_coprime hyu.unit
      have hycop' : (y.val : ℤ).gcd p' = 1 := by
        simpa only [Int.gcd_natCast_natCast] using hycop.coprime_dvd_right hp'm
      obtain ⟨z, hz, hJ⟩ : ∃ z : ZMod p, IsUnit z ∧ jacobiSym z.val p = jacobiSym y.val p' := by
        rcases jacobiSym.eq_one_or_neg_one hycop' with hJ | hJ
        · refine ⟨1, isUnit_one, ?_⟩
          rw [hJ, ZMod.val_one'' hp.ne_one, Nat.cast_one, jacobiSym.one_left]
        · have : Fact p.Prime := ⟨hp⟩
          obtain ⟨z, hnonsq⟩ := FiniteField.exists_nonsquare
            ((ZMod.ringChar_zmod_n p).trans_ne (hn.ne_two_of_dvd_nat hpn))
          have hneg : jacobiSym z.val p = -1 := by
            apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
            simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hnonsq
          refine ⟨z, isUnit_iff_ne_zero.mpr ?_, hneg.trans hJ.symm⟩
          rintro rfl
          exact hnonsq ⟨0, by simp⟩
      exact ⟨z, hz, fun _ _ ha ↦ hJ.trans
        (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (ha.of_dvd hp'm))).symm⟩
  let e := ZMod.chineseRemainder hcop.symm
  let w := e.symm (y, z)
  have hw : ((w.val : ZMod (n / p)), (w.val : ZMod p)) = (y, z) := by
    calc
      _ = e (w.val : ZMod (n / p * p)) := (map_natCast e w.val).symm
      _ = (y, z) := by rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
  let x := ZMod.ringEquivCongr hm w
  have hxval : x.val = w.val := ZMod.ringEquivCongr_val hm w
  have hxy : x.val ≡ y.val [MOD n / p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [hxval, ZMod.natCast_zmod_val]
    exact congrArg Prod.fst hw
  have hxz : x.val ≡ z.val [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [hxval, ZMod.natCast_zmod_val]
    exact congrArg Prod.snd hw
  refine ⟨x, mem_jacobiEqSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · have hyz : IsUnit (y, z) := Prod.isUnit_iff.mpr ⟨hyu, hz⟩
    exact (hyz.map e.symm.toRingHom).map (ZMod.ringEquivCongr hm).toRingHom
  · have hmul := jacobiSym.mul_right (x.val : ℤ) (n / p) p
    rw [hm] at hmul
    rw [hmul, jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hxy), hyJ, one_mul,
      jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hxz)]
    exact hsign _ hxz hxy
  · rw [ZMod.castHom_apply, ZMod.cast_eq_val, (ZMod.natCast_eq_natCast_iff ..).mpr hxy,
      ZMod.natCast_zmod_val]

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `ℤ_n` has an
`A`-weighted zero-sum subsequence; `D_A(n)` is its least element. -/
local notation "davenportSet" n:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i * x i = 0}

private lemma chineseRemainder_eq_val_cast {p q : ℕ} [NeZero (p * q)] (hcop : p.Coprime q)
    (x : ZMod (p * q)) : ZMod.chineseRemainder hcop x = ((x.val : ZMod p), (x.val : ZMod q)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rfl

public theorem unit_square_mem_jacobiOneSet (n : ℕ) [NeZero n] (y : ZMod n) (hu : IsUnit y) :
    y ^ 2 ∈ jacobiOneSet n := by
  refine ⟨hu.pow 2, ?_⟩
  have hc : (y.val : ℤ).gcd n = 1 := by
    simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec] using ZMod.val_coe_unit_coprime hu.unit
  have hm : ((y ^ 2).val : ℤ) % n = (y.val : ℤ) ^ 2 % n :=
    (ZMod.intCast_eq_intCast_iff ..).mp (by simp)
  exact (jacobiSym.mod_left' hm).trans (jacobiSym.sq_one' hc)

/- At a prime dividing the nonunit, the product vanishes; lift the weight unchanged
on the complementary factor. Adapted from `JacobiZeroSumConstantsJacobiDavenportConstant`
and `JacobiZeroSumConstantsJacobiWeightedZeroSumOfFewUnits`. -/
public theorem jacobi_weight_for_nonunit (n : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (x a : ZMod n) (hx : ¬ IsUnit x) (ha : IsUnit a) :
    ∃ b ∈ jacobiOneSet n, b * x = a * x := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hcop : ¬ Nat.Coprime x.val n := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  obtain ⟨m, rfl⟩ := hpn
  have hpm := Nat.coprime_of_squarefree_mul hsf
  let g := ZMod.castHom (dvd_mul_left m p) (ZMod m)
  obtain ⟨b, hb, hbg⟩ := units_subset_image_jacobi_kernel p m hn hp.prime.not_isSquare
    hpm (g a) (ha.map g)
  refine ⟨b, hb, (ZMod.chineseRemainder hpm).injective ?_⟩
  simp only [g, ZMod.castHom_apply, ZMod.cast_eq_val] at hbg
  have hzero : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hpx
  simp only [map_mul, chineseRemainder_eq_val_cast, Prod.mk_mul_mk, hzero, mul_zero, hbg]

-- Scale all weights so the possible unit term has weight one, then fix the other weights.
public theorem jacobi_weighted_zero_sum_of_unit_weights (n k : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (x : Fin k → ZMod n) (h : HasWeightedZeroSum {a : ZMod n | IsUnit a} x)
    (hx : ∀ i j, IsUnit (x i) → IsUnit (x j) → i = j) :
    HasWeightedZeroSum (jacobiOneSet n) x := by
  classical
  let : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨a, ha, hs⟩ := h
  obtain ⟨c, hcu, hc⟩ : ∃ c : ZMod n, IsUnit c ∧ ∀ i, IsUnit (x i) → c * a i = 1 := by
    by_cases hu : ∃ i, IsUnit (x i)
    · obtain ⟨i, hi⟩ := hu
      refine ⟨↑((ha i).unit⁻¹), Units.isUnit _, fun j hj => ?_⟩
      have hji := hx j i hj hi
      subst j
      simpa only [IsUnit.unit_spec] using Units.inv_mul (ha i).unit
    · exact ⟨1, isUnit_one, fun i hi => (hu ⟨i, hi⟩).elim⟩
  have h1 : (1 : ZMod n) ∈ jacobiOneSet n := by
    simpa only [one_pow] using unit_square_mem_jacobiOneSet n 1 isUnit_one
  have hfix (i : Fin k) : ∃ b ∈ jacobiOneSet n, b * x i = (c * a i) * x i := by
    by_cases hui : IsUnit (x i)
    · exact ⟨1, h1, by rw [hc i hui]⟩
    · exact jacobi_weight_for_nonunit n hn hsf (x i) (c * a i) hui (hcu.mul (ha i))
  choose b hb hbx using hfix
  refine ⟨b, hb, ?_⟩
  simp only [hbx, mul_assoc, ← Finset.mul_sum, hs, mul_zero]

-- Agreement cancels the symbol at `p`; the symbol at `q` must therefore be one.
private lemma mem_jacobiEqSet_mul_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hcop : p.Coprime q) (x : ZMod (p * q)) :
    x ∈ jacobiEqSet (p * q) p ↔
      IsUnit (ZMod.chineseRemainder hcop x).1 ∧
        ∃ t : ZMod q, IsUnit t ∧ t ^ 2 = (ZMod.chineseRemainder hcop x).2 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let e := ZMod.chineseRemainder hcop
  have hpval : (x.val : ZMod p) = (e x).1 :=
    congrArg Prod.fst (chineseRemainder_eq_val_cast hcop x).symm
  have hqval : (x.val : ZMod q) = (e x).2 :=
    congrArg Prod.snd (chineseRemainder_eq_val_cast hcop x).symm
  constructor
  · intro hx
    obtain ⟨hu, hj⟩ := mem_jacobiEqSet_iff.mp hx
    have hu' : IsUnit (e x) := hu.map e.toRingHom
    obtain ⟨hu₁, hu₂⟩ := Prod.isUnit_iff.mp hu'
    have hjp : jacobiSym x.val p ≠ 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, ne_eq, legendreSym.eq_zero_iff,
        Int.cast_natCast, hpval]
      exact hu₁.ne_zero
    have hjq : jacobiSym x.val q = 1 := by
      rw [jacobiSym.mul_right] at hj
      exact mul_right_cancel₀ hjp (by simpa only [one_mul, mul_comm] using hj)
    have hs : IsSquare (e x).2 := by
      simpa only [Int.cast_natCast, hqval] using ZMod.isSquare_of_jacobiSym_eq_one hjq
    obtain ⟨t, ht⟩ := hs
    exact ⟨hu₁, t, (isUnit_pow_iff two_ne_zero).mp (by simpa only [sq, ← ht] using hu₂),
      by rw [sq, ht]⟩
  · rintro ⟨hu, t, ht, ht₂⟩
    have hunit : IsUnit (e x).2 := ht₂ ▸ ht.pow 2
    have hjq : jacobiSym (e x).2.val q = 1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      exact (legendreSym.eq_one_iff' q (by simpa only [ZMod.natCast_zmod_val] using
        hunit.ne_zero)).mpr (by rw [ZMod.natCast_zmod_val, ← ht₂]; exact IsSquare.sq t)
    have hsf : Squarefree (p * q) := (Nat.squarefree_mul hcop).mpr ⟨hp.prime.squarefree,
      hq.prime.squarefree⟩
    have hdiv : p * q / p = q := Nat.mul_div_cancel_left q hp.pos
    let d := ZMod.ringEquivCongr hdiv
    let v := d.symm (e x).2
    have hvval : v.val = (e x).2.val := by
      dsimp only [v, d]
      rw [ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val]
    have hv : IsUnit v ∧ jacobiSym v.val (p * q / p) = 1 :=
      ⟨hunit.map d.symm.toRingHom, by rwa [hvval, hdiv]⟩
    obtain ⟨y, hy, hyq, hyp⟩ := jacobi_kernel_prod_units_subset_crt_image (p * q) p
      ((hp.odd_of_ne_two hp2).mul (hq.odd_of_ne_two hq2)) hsf hp (dvd_mul_right p q) v hv (e x).1 hu
    have hyq' : (y.val : ZMod q) = (e x).2 := by
      have h := congrArg d hyq
      rwa [ZMod.castHom_apply, ZMod.cast_eq_val, map_natCast, d.apply_symm_apply] at h
    have hyp' : (y.val : ZMod p) = (e x).1 := by
      simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hyp
    have hyx : y = x :=
      e.injective ((chineseRemainder_eq_val_cast hcop y).trans (Prod.ext hyp' hyq'))
    exact hyx ▸ mem_jacobiEqSet_iff.mpr hy

-- Lift the weights on a selected subword; their products sum to zero in both coordinates.
private lemma jacobiEqSet_subseq_of_components {p q k m : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hcop : p.Coprime q) (x : Fin k → ZMod (p * q))
    (f : Fin m ↪ Fin k) (I : Finset (Fin m)) (hI : I.Nonempty)
    (a : Fin m → ZMod p) (b : Fin m → ZMod q)
    (ha : ∀ i ∈ I, IsUnit (a i)) (hb : ∀ i ∈ I, ∃ t : ZMod q, IsUnit t ∧ t ^ 2 = b i)
    (hs₁ : ∑ i ∈ I, a i * (ZMod.chineseRemainder hcop (x (f i))).1 = 0)
    (hs₂ : ∑ i ∈ I, b i * (ZMod.chineseRemainder hcop (x (f i))).2 = 0) :
    ∃ J : Finset (Fin k), J.Nonempty ∧
      ∃ w : Fin k → ZMod (p * q), (∀ i ∈ J, w i ∈ jacobiEqSet (p * q) p) ∧
        ∑ i ∈ J, w i * x i = 0 := by
  classical
  let e := ZMod.chineseRemainder hcop
  let c (i : Fin m) := e.symm (a i, b i)
  let w := Function.extend f c (fun _ => 1)
  have hw (i : Fin m) : w (f i) = c i := f.injective.extend_apply c _ i
  refine ⟨I.map f, hI.map, w, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    apply (mem_jacobiEqSet_mul_iff hp2 hq2 hcop _).mpr
    simpa only [hw, c, e, RingEquiv.apply_symm_apply] using And.intro (ha i hi) (hb i hi)
  · rw [Finset.sum_map]
    apply e.injective
    simp only [map_sum, map_mul, hw, c, RingEquiv.apply_symm_apply, map_zero]
    exact Prod.ext (by simpa only [Prod.fst_sum, Prod.fst_mul, Prod.fst_zero, e] using hs₁)
      (by simpa only [Prod.snd_sum, Prod.snd_mul, Prod.snd_zero, e] using hs₂)

-- Use the prime-power results at exponent one, transporting to `ZMod p`.
public lemma unit_weighted_zero_sum_prime_of_two_nonzero {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : Fin k → ZMod p) (h : 2 ≤ (Finset.univ.filter fun i => x i ≠ 0).card) :
    ∃ a : Fin k → ZMod p, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0 := by
  classical
  let e := ZMod.ringEquivCongr (pow_one p)
  have hcop (i : Fin k) : Nat.Coprime (e.symm (x i)).val p ↔ x i ≠ 0 := by
    dsimp only [e]
    rw [ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val, ← ZMod.isUnit_iff_coprime,
      ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
  obtain ⟨a, ha, hsum⟩ := unit_weighted_zero_sum_prime_power p 1 k Fact.out hp2
    (fun i => e.symm (x i)) (by simpa only [hcop] using h)
  refine ⟨fun i => e (a i), fun i => (ha i).map e.toRingHom, ?_⟩
  simpa only [map_sum, map_mul, RingEquiv.apply_symm_apply, map_zero] using congrArg e hsum

private lemma square_weights_of_three_nonzero {q k : ℕ} [Fact q.Prime] (h7q : 7 ≤ q)
    (x : Fin k → ZMod q) (h : 3 ≤ (Finset.univ.filter fun i => x i ≠ 0).card) :
    ∃ b : Fin k → ZMod q, (∀ i, ∃ t : ZMod q, IsUnit t ∧ t ^ 2 = b i) ∧
      ∑ i, b i * x i = 0 := by
  classical
  let e := ZMod.ringEquivCongr (pow_one q)
  have hu (i : Fin k) : IsUnit (e.symm (x i)) ↔ x i ≠ 0 := by
    rw [isUnit_map_iff, isUnit_iff_ne_zero]
  obtain ⟨b, hb, hsum⟩ := unit_square_weighted_zero_sum_prime_power q 1 k Fact.out h7q
    (fun i => e.symm (x i)) (by simpa only [hu] using h)
  refine ⟨fun i => e (b i), ?_, ?_⟩
  · intro i
    obtain ⟨t, ht, ht₂⟩ := hb i
    exact ⟨e t, ht.map e.toRingHom, by rw [← map_pow, ht₂]⟩
  · simpa only [map_sum, map_mul, RingEquiv.apply_symm_apply, map_zero] using congrArg e hsum

private lemma four_mem_jacobiEqSet_davenport {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (h7q : 7 ≤ q) (hcop : p.Coprime q) :
    4 ∈ davenportSet (p * q) (jacobiEqSet (p * q) p) := by
  classical
  refine ⟨by decide, fun x => ?_⟩
  let e := ZMod.chineseRemainder hcop
  let u (i : Fin 4) := (e (x i)).1
  let v (i : Fin 4) := (e (x i)).2
  have square_one : ∃ t : ZMod q, IsUnit t ∧ t ^ 2 = 1 := ⟨1, isUnit_one, one_pow 2⟩
  by_cases hz : ∃ i, u i = 0 ∧ v i = 0
  · obtain ⟨i, hi₁, hi₂⟩ := hz
    refine jacobiEqSet_subseq_of_components hp2 hq2 hcop x (Function.Embedding.refl _) {i}
      (Finset.singleton_nonempty i) (fun _ => 1) (fun _ => 1) (fun _ _ => isUnit_one)
      (fun _ _ => square_one) ?_ ?_
    · simpa only [Finset.sum_singleton, Function.Embedding.refl_apply, one_mul] using hi₁
    · simpa only [Finset.sum_singleton, Function.Embedding.refl_apply, one_mul] using hi₂
  push Not at hz
  by_cases hqz : 2 ≤ (Finset.univ.filter fun i => v i = 0).card
  · -- Two terms with zero `q`-coordinate have nonzero `p`-coordinate.
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 2)
      (by simpa only [Fintype.card_fin] using hqz)
    have hv (i : Fin 2) : v (f i) = 0 := (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).2
    have hu (i : Fin 2) : u (f i) ≠ 0 := fun h => hz (f i) h (hv i)
    obtain ⟨a, ha, has⟩ := unit_weighted_zero_sum_prime_of_two_nonzero hp2
      (fun i => u (f i)) (by simp [hu])
    refine jacobiEqSet_subseq_of_components hp2 hq2 hcop x f Finset.univ Finset.univ_nonempty
      a (fun _ => 1) (fun i _ => ha i) (fun _ _ => square_one) has ?_
    exact Finset.sum_eq_zero fun i _ => by
      change 1 * v (f i) = 0
      rw [hv, mul_zero]
  by_cases hpu : 2 ≤ (Finset.univ.filter fun i => u i ≠ 0).card
  · -- The entire word now has enough nonzero entries in each coordinate.
    have hqcard : (Finset.univ.filter fun i => v i = 0).card +
        (Finset.univ.filter fun i => v i ≠ 0).card = 4 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => v i = 0)
    have hqu : 3 ≤ (Finset.univ.filter fun i => v i ≠ 0).card := by omega
    obtain ⟨a, ha, has⟩ := unit_weighted_zero_sum_prime_of_two_nonzero hp2 u hpu
    obtain ⟨b, hb, hbs⟩ := square_weights_of_three_nonzero h7q v hqu
    exact jacobiEqSet_subseq_of_components hp2 hq2 hcop x (Function.Embedding.refl _)
      Finset.univ Finset.univ_nonempty a b (fun i _ => ha i) (fun i _ => hb i) has hbs
  · -- At least three terms have zero `p`-coordinate; use the Davenport bound at `q` there.
    have hpcard : (Finset.univ.filter fun i => u i = 0).card +
        (Finset.univ.filter fun i => u i ≠ 0).card = 4 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => u i = 0)
    have hpz : 3 ≤ (Finset.univ.filter fun i => u i = 0).card := by omega
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 3)
      (by simpa only [Fintype.card_fin] using hpz)
    have hu (i : Fin 3) : u (f i) = 0 := (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).2
    obtain ⟨I, hI, b, hb, hbs⟩ :=
      (quadratic_residue_weighted_zero_sum_constants q Fact.out hq2).2.1.2 (fun i => v (f i))
    refine jacobiEqSet_subseq_of_components hp2 hq2 hcop x f I hI (fun _ => 1) b
      (fun _ _ => isUnit_one) hb ?_ hbs
    exact Finset.sum_eq_zero fun i _ => by
      change 1 * u (f i) = 0
      rw [hu, mul_zero]

-- Put a square-weighted zero-sum-free pair in the `q`-coordinate and isolate a
-- nonzero `p`-coordinate at index zero.
private lemma exists_jacobiEqSet_bad_triple {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hcop : p.Coprime q) :
    ∃ x : Fin 3 → ZMod (p * q), ∀ (I : Finset (Fin 3)), I.Nonempty →
      ∀ a : Fin 3 → ZMod (p * q), (∀ i ∈ I, a i ∈ jacobiEqSet (p * q) p) →
        ∑ i ∈ I, a i * x i ≠ 0 := by
  classical
  have no_pair_forcing : ¬ ∀ y : Fin 2 → ZMod q, ∃ J : Finset (Fin 2), J.Nonempty ∧
      ∃ b : Fin 2 → ZMod q, (∀ i ∈ J, ∃ t : ZMod q, IsUnit t ∧ t ^ 2 = b i) ∧
        ∑ i ∈ J, b i * y i = 0 := by
    intro h
    have := (quadratic_residue_weighted_zero_sum_constants q Fact.out hq2).2.2
      (show 2 ∈ davenportSet q {w | ∃ t : ZMod q, IsUnit t ∧ t ^ 2 = w} from ⟨by decide, h⟩)
    exact (by decide : ¬ (3 : ℕ) ≤ 2) this
  obtain ⟨y, hy⟩ := not_forall.mp no_pair_forcing
  let e := ZMod.chineseRemainder hcop
  let x : Fin 3 → ZMod (p * q) := Fin.cons (e.symm (1, 0)) (fun i => e.symm (0, y i))
  have hx₀ : e (x 0) = (1, 0) := by simp [x]
  have hxₛ (i : Fin 2) : e (x i.succ) = (0, y i) := by simp [x]
  refine ⟨x, fun I hI a ha hsum => ?_⟩
  have hw (i : Fin 3) (hi : i ∈ I) := (mem_jacobiEqSet_mul_iff hp2 hq2 hcop _).mp (ha i hi)
  have hp_sum : ∑ i ∈ I, (e (a i)).1 * (e (x i)).1 = 0 := by
    simpa only [map_sum, map_mul, map_zero, Prod.fst_sum, Prod.fst_mul, Prod.fst_zero]
      using congrArg (fun z => (e z).1) hsum
  have hq_sum : ∑ i ∈ I, (e (a i)).2 * (e (x i)).2 = 0 := by
    simpa only [map_sum, map_mul, map_zero, Prod.snd_sum, Prod.snd_mul, Prod.snd_zero]
      using congrArg (fun z => (e z).2) hsum
  have h0 : (0 : Fin 3) ∉ I := by
    intro h0
    rw [Finset.sum_eq_single_of_mem 0 h0, hx₀] at hp_sum
    · exact (hw 0 h0).1.ne_zero (by simpa using hp_sum)
    · intro i _ hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp [hxₛ]
  let f := Fin.succEmb 2
  let J := I.preimage f f.injective.injOn
  have hJI : J.map f = I := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_preimage.mp hj
    · intro hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (fun h => h0 (h ▸ hi))
      exact Finset.mem_map.mpr ⟨j, Finset.mem_preimage.mpr hi, rfl⟩
  have hJ : J.Nonempty := Finset.map_nonempty.mp (hJI.symm ▸ hI)
  apply hy
  refine ⟨J, hJ, fun i => (e (a (f i))).2, fun i hi => (hw (f i) (Finset.mem_preimage.mp hi)).2, ?_⟩
  rw [← hJI, Finset.sum_map] at hq_sum
  change ∑ i ∈ J, (e (a (f i))).2 * (e (x i.succ)).2 = 0 at hq_sum
  simpa only [hxₛ] using hq_sum

/-- **Davenport constant of the Jacobi–Legendre weights modulo a product of two primes.** For a
natural number $n$ and $A \subseteq \mathbb{Z}/n\mathbb{Z}$, let $D_A(n)$ denote the least positive
integer $k$ such that every sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}/n\mathbb{Z}$ has a
nonempty set $J$ of indices and weights $a_i \in A$ for $i \in J$ with
$\sum_{i \in J} a_i x_i = 0$. Let $p'$ and $q$ be distinct primes with $p' \ge 7$ and $q \ge 7$, let
$n = p'q$, and let $L(n;p')$ be the set of units $x$ of $\mathbb{Z}/n\mathbb{Z}$ whose Jacobi symbol
$\left(\frac{x}{n}\right)$ equals the Legendre symbol $\left(\frac{x}{p'}\right)$. Then
$D_{L(n;p')}(n) = 4$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 34
(`jis-2024-24.1.7-thm-34`). -/
public theorem jacobi_eq_legendre_davenport_constant_two_primes (p' q : ℕ)
    (hp' : p'.Prime) (hq : q.Prime) (hne : p' ≠ q) (h7p : 7 ≤ p') (h7q : 7 ≤ q) :
    IsLeast (davenportSet (p' * q) (jacobiEqSet (p' * q) p')) 4 := by
  classical
  let : Fact p'.Prime := ⟨hp'⟩
  let : Fact q.Prime := ⟨hq⟩
  have hp2 : p' ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hcop : p'.Coprime q := (Nat.coprime_primes hp' hq).mpr hne
  refine ⟨four_mem_jacobiEqSet_davenport hp2 hq2 h7q hcop, fun k hk => ?_⟩
  by_contra! hlt
  obtain ⟨x, hx⟩ := exists_jacobiEqSet_bad_triple hp2 hq2 hcop
  let f : Fin k ↪ Fin 3 := Fin.castLEEmb (by omega)
  obtain ⟨I, hI, a, ha, hsum⟩ := hk.2 (fun i => x (f i))
  let b := Function.extend f a (fun _ => 1)
  have hb (i : Fin k) : b (f i) = a i := f.injective.extend_apply a _ i
  apply hx (I.map f) hI.map b
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    rw [hb]
    exact ha i hi
  · simpa only [Finset.sum_map, hb] using hsum

end MetaMathlibExt
