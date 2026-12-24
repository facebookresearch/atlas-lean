/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# A divisor-weighted Euler product over monic polynomials

The Möbius sum over monic polynomials coprime to a fixed monic modulus has an Euler-product
main term and an error bound in terms of the minimum prime exponent.
-/

open Polynomial UniqueFactorizationMonoid Filter Asymptotics

namespace MetaMathlibExt

/-- **The norm of a nonzero polynomial.** Let $F$ be a finite field with $q$ elements. For every
nonzero $f \in F[T]$, the norm of $f$ is $|f| = q^{\deg f}$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of the
norm. -/
public theorem fqNorm_of_ne_zero {F : Type*} [Field F] [Fintype F] {f : F[X]} (hf : f ≠ 0) :
    fqNorm f = (Fintype.card F : ℝ) ^ f.natDegree := by
  classical
  simp [fqNorm, hf]

/-- **Multiplicativity of the norm.** Let $F$ be a finite field with $q$ elements, and let
$|f| = q^{\deg f}$ be the norm of a nonzero $f \in F[T]$. For all nonzero $f, g \in F[T]$,
$|fg| = |f| \, |g|$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of the
norm. -/
public theorem fqNorm_mul {F : Type*} [Field F] [Fintype F] {f g : F[X]} (hf : f ≠ 0)
    (hg : g ≠ 0) : fqNorm (f * g) = fqNorm f * fqNorm g := by
  rw [fqNorm_of_ne_zero (mul_ne_zero hf hg), fqNorm_of_ne_zero hf, fqNorm_of_ne_zero hg,
    natDegree_mul hf hg, pow_add]

/-- **The divisor functions at $1$.** Let $F$ be a field and $h$ a natural number. Then
$d_h(1) = 1$, where $d_h(f)$ is the number of $h$-tuples of monic polynomials in $F[T]$ whose
product is $f$: the only such tuple for $f = 1$ has every entry equal to $1$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of
`d_h`. -/
public theorem monicDivisorCount_one {F : Type*} [Field F] (h : ℕ) :
    monicDivisorCount h (1 : F[X]) = 1 := by
  rw [monicDivisorCount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun _ => 1, fun _ => monic_one, by simp⟩, ?_⟩
  rintro ⟨v, hv, hprod⟩
  apply Subtype.ext
  funext i
  have hdvd : v i ∣ 1 := hprod ▸ Finset.dvd_prod_of_mem v (Finset.mem_univ i)
  exact (hv i).isUnit_iff.mp (isUnit_of_dvd_one hdvd)

/-- **The divisor function $d_0$ vanishes away from $1$.** Let $F$ be a field and let $f \in F[T]$
with $f \ne 1$. Then $d_0(f) = 0$, where $d_h(f)$ is the number of $h$-tuples of monic
polynomials in $F[T]$ whose product is $f$: the only $0$-tuple is the empty one, whose product
is $1$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of
`d_h`. -/
public theorem monicDivisorCount_zero_of_ne_one {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 1) :
    monicDivisorCount 0 f = 0 := by
  rw [monicDivisorCount, Nat.card_eq_zero]
  left
  refine ⟨?_⟩
  rintro ⟨v, _, hv⟩
  exact hf (by simpa using hv.symm)

open monicDirichletConv_bFreeIndicator_moebius abs_sum_moebius_kappaPow_le

namespace DivisorEuler

variable {F : Type*} [Field F]

private abbrev Tuples (n : ℕ) (f : F[X]) :=
  {v : Fin n → F[X] // (∀ i, (v i).Monic) ∧ ∏ i, v i = f}

private theorem finite_tuples (n : ℕ) {f : F[X]} (hf : f.Monic) : Finite (Tuples n f) := by
  let g (v : Tuples n f) (i : Fin n) : ↥(divisors hf) :=
    ⟨v.val i, mem_divisors.mpr ⟨v.property.1 i,
      (Finset.dvd_prod_of_mem v.val (Finset.mem_univ i)).trans (dvd_of_eq v.property.2)⟩⟩
  exact Finite.of_injective g fun _ _ e => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun e i))

-- Classify a tuple by the product of its tail. The first factor is then forced.
private theorem count_succ (n : ℕ) {f : F[X]} (hf : f.Monic) :
    monicDivisorCount (n + 1) f = ∑ d ∈ divisors hf, monicDivisorCount n d := by
  classical
  let T := Σ d : ↥(divisors hf), Tuples n d.val
  let g (a : T) : Tuples (n + 1) f := by
    obtain ⟨d, v⟩ := a
    have hd := mem_divisors.mp d.property
    refine ⟨Fin.cons (f /ₘ d.val) v.val, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact monic_quotient hd.1 hf hd.2
      | succ j => simpa using v.property.1 j
    · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, v.property.2]
      rw [mul_comm, mul_quotient hd.1 hd.2]
  have inj : Function.Injective g := by
    rintro ⟨a, u⟩ ⟨b, v⟩ e
    have he : u.val = v.val := by
      funext i
      simpa [g] using congrFun (congrArg Subtype.val e) i.succ
    have hab : a = b := Subtype.ext (u.property.2.symm.trans (he ▸ v.property.2))
    subst b
    rw [show u = v from Subtype.ext he]
  have surj : Function.Surjective g := by
    rintro ⟨v, hv, hprod⟩
    rw [Fin.prod_univ_succ, mul_comm] at hprod
    let d := ∏ i : Fin n, v i.succ
    have hd : d.Monic := monic_prod_of_monic _ _ fun i _ => hv i.succ
    refine ⟨⟨⟨d, mem_divisors.mpr ⟨hd, v 0, hprod.symm⟩⟩,
      ⟨fun i => v i.succ, fun i => hv i.succ, rfl⟩⟩, Subtype.ext ?_⟩
    have hq : f /ₘ d = v 0 := by rw [← hprod, mul_divByMonic_cancel_left _ hd]
    change Fin.cons (f /ₘ d) (Fin.tail v) = v
    rw [hq, Fin.cons_self_tail]
  let : ∀ d : ↥(divisors hf), Finite (Tuples n d.val) :=
    fun d => finite_tuples n (mem_divisors.mp d.property).1
  exact (Nat.card_congr (Equiv.ofBijective g ⟨inj, surj⟩)).symm.trans
    (Nat.card_sigma.trans (Finset.sum_coe_sort _ (monicDivisorCount n)))

private def Multiplicative {R : Type*} [Mul R] (w : F[X] → R) : Prop :=
  ∀ ⦃a b⦄, Monic a → Monic b → IsCoprime a b → w (a * b) = w a * w b

-- A monic divisor of a coprime product splits uniquely, with first factor gcd d a.
private theorem sum_mul {R : Type*} [NonUnitalNonAssocSemiring R] {w : F[X] → R}
    (hw : Multiplicative w)
    {a b : F[X]} (ha : a.Monic) (hb : b.Monic) (hab : IsCoprime a b) :
    ∑ d ∈ divisors (ha.mul hb), w d = (∑ d ∈ divisors ha, w d) * ∑ d ∈ divisors hb, w d := by
  classical
  have cop {x y : F[X]} (hx : x ∈ divisors ha) (hy : y ∈ divisors hb) : IsCoprime x y :=
    (hab.of_isCoprime_of_dvd_left (mem_divisors.mp hx).2).of_isCoprime_of_dvd_right
      (mem_divisors.mp hy).2
  rw [Finset.sum_mul_sum, ← Finset.sum_product _ _ (fun z => w z.1 * w z.2)]
  symm
  refine Finset.sum_bij (fun z _ => z.1 * z.2) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h
    obtain ⟨hm, hd⟩ := mem_divisors.mp hx
    obtain ⟨hn, he⟩ := mem_divisors.mp hy
    exact mem_divisors.mpr ⟨hm.mul hn, mul_dvd_mul hd he⟩
  · rintro ⟨x, y⟩ h ⟨u, v⟩ k (e : x * y = u * v)
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp k
    have hxu : x ∣ u := (cop hx hv).dvd_mul_right_iff.mp (e ▸ dvd_mul_right x y)
    have hux : u ∣ x := (cop hu hy).dvd_mul_right_iff.mp (e.symm ▸ dvd_mul_right u v)
    have he := eq_of_monic_of_associated (mem_divisors.mp hx).1 (mem_divisors.mp hu).1
      (dvd_dvd_iff_associated.mp ⟨hxu, hux⟩)
    change x = u at he
    subst u
    exact Prod.ext rfl (mul_left_cancel₀ (mem_divisors.mp hx).1.ne_zero e)
  · intro d hd
    obtain ⟨hm, hdvd⟩ := mem_divisors.mp hd
    have ht := (normalize_eq_self_iff_monic (gcd_ne_zero_of_left hm.ne_zero)).mp
      (StrongNormalizedGCDMonoid.normalize_gcd d a)
    have he := mul_quotient ht (gcd_dvd_left d a)
    refine ⟨(gcd d a, d /ₘ gcd d a), Finset.mem_product.mpr
      ⟨mem_divisors.mpr ⟨ht, gcd_dvd_right d a⟩,
        mem_divisors.mpr ⟨monic_quotient ht hm (gcd_dvd_left d a), ?_⟩⟩, he⟩
    apply (mul_dvd_mul_iff_left ht.ne_zero).mp
    rw [he, dvd_gcd_mul_iff_dvd_mul]
    exact hdvd
  · intro z hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    exact (hw (mem_divisors.mp hx).1 (mem_divisors.mp hy).1 (cop hx hy)).symm

private theorem sum_pow {R : Type*} [AddCommMonoid R] (w : F[X] → R) {p : F[X]}
    (hp : p.Monic) (hi : Irreducible p) (k : ℕ) :
    ∑ d ∈ divisors (hp.pow k), w d = ∑ i ∈ Finset.range (k + 1), w (p ^ i) := by
  symm
  refine Finset.sum_bij (fun i _ => p ^ i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i h
    exact mem_divisors.mpr ⟨hp.pow _, pow_dvd_pow _ (Nat.le_of_lt_succ (Finset.mem_range.mp h))⟩
  · intro i _ j _ e
    have h := congrArg natDegree e
    rw [natDegree_pow, natDegree_pow] at h
    exact Nat.eq_of_mul_eq_mul_right hi.natDegree_pos h
  · intro d hd
    obtain ⟨hm, he⟩ := mem_divisors.mp hd
    obtain ⟨i, h, ha⟩ := (dvd_prime_pow hi.prime k).mp he
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le h),
      (eq_of_monic_of_associated hm (hp.pow i) ha).symm⟩

private theorem count_mul (n : ℕ) : Multiplicative (monicDivisorCount (F := F) n) := by
  induction n with
  | zero =>
    intro a b ha hb _
    by_cases h : a = 1
    · simp [h, monicDivisorCount_one]
    have hn : a * b ≠ 1 := fun e => h (ha.isUnit_iff.mp (isUnit_of_dvd_one ⟨b, e.symm⟩))
    rw [monicDivisorCount_zero_of_ne_one hn, monicDivisorCount_zero_of_ne_one h, zero_mul]
  | succ n ih =>
    intro a b ha hb hc
    rw [count_succ n (ha.mul hb), count_succ n ha, count_succ n hb, sum_mul ih ha hb hc]

private theorem count_pow {p : F[X]} (hp : p.Monic) (hi : Irreducible p) (n k : ℕ) :
    monicDivisorCount n (p ^ k) = n.multichoose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [monicDivisorCount_one]
    | succ k =>
      have hn : p ^ (k + 1) ≠ 1 := fun e => hi.not_isUnit
        (isUnit_of_dvd_one (e ▸ dvd_pow_self p (Nat.succ_ne_zero k)))
      simp [monicDivisorCount_zero_of_ne_one hn]
  | succ n ih =>
    rw [count_succ n (hp.pow k), sum_pow _ hp hi]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq, show n + 1 + k - 1 = k + n by omega,
      Nat.choose_symm_add]

private noncomputable def divisorSum (w : F[X] → ℝ) (a : F[X]) : ℝ :=
  ∑ᶠ d ∈ {d : F[X] | d.Monic ∧ d ∣ a}, w d

private theorem sum_eq (w : F[X] → ℝ) {a : F[X]} (ha : a.Monic) :
    divisorSum w a = ∑ d ∈ divisors ha, w d := by
  have h : {d : F[X] | d.Monic ∧ d ∣ a} = ↑(divisors ha) := by
    ext d
    exact mem_divisors.symm
  rw [divisorSum, h, finsum_mem_coe_finset]

private theorem sum_one (w : F[X] → ℝ) : divisorSum w 1 = w 1 := by
  classical
  have hd : divisors (monic_one (R := F)) = {1} := by
    ext d
    rw [mem_divisors, Finset.mem_singleton]
    exact ⟨fun h => h.1.isUnit_iff.mp (isUnit_of_dvd_one h.2), by rintro rfl; simp⟩
  rw [sum_eq w monic_one, hd, Finset.sum_singleton]

private theorem sum_mult {w : F[X] → ℝ} (hw : Multiplicative w) :
    Multiplicative (divisorSum w) := by
  intro a b ha hb hc
  rw [sum_eq _ (ha.mul hb), sum_eq _ ha, sum_eq _ hb, sum_mul hw ha hb hc]

section Local

variable [Fintype F]

private noncomputable def phiRatio (a : F[X]) : ℝ :=
  divisorSum (fun d => (moebius d : ℝ) / fqNorm d) a

private noncomputable def coeff (n : ℕ) (a : F[X]) : ℝ :=
  divisorSum (fun d => (monicDivisorCount n d : ℝ) * phiRatio d) a

private theorem coeff_mul (n : ℕ) : Multiplicative (coeff (F := F) n) := by
  have hφ : Multiplicative (phiRatio (F := F)) := by
    apply sum_mult
    intro a b ha hb hc
    dsimp only
    rw [hc.isRelPrime.moebius_mul, Int.cast_mul, fqNorm_mul ha.ne_zero hb.ne_zero]
    ring
  apply sum_mult
  intro a b ha hb hc
  dsimp only
  rw [count_mul n ha hb hc, Nat.cast_mul, hφ ha hb hc]
  ring

private theorem phi_one : phiRatio (1 : F[X]) = 1 := by
  simp [phiRatio, sum_one, fqNorm_of_ne_zero one_ne_zero]

private theorem phi_pow {p : F[X]} (hp : p.Monic) (hi : Irreducible p) (k : ℕ) :
    phiRatio (p ^ (k + 1)) = 1 - 1 / fqNorm p := by
  rw [phiRatio, sum_eq _ (hp.pow _), sum_pow _ hp hi]
  induction k with
  | zero => simp [Finset.sum_range_succ, hi.moebius_eq, neg_div,
      fqNorm_of_ne_zero one_ne_zero, sub_eq_add_neg]
  | succ k ih =>
    have hz : ¬ Squarefree (p ^ (k + 1 + 1)) := fun h => hi.not_isUnit
      (h p (by rw [← pow_two]; exact pow_dvd_pow _ (by omega)))
    rw [Finset.sum_range_succ, ih, moebius_of_not_squarefree hz]
    simp

private noncomputable def localCoeff (n k : ℕ) (p : F[X]) : ℝ :=
  ((k + n).choose n : ℝ) + 1 / fqNorm p * (1 - ((k + n).choose n : ℝ))

private theorem coeff_pow {p : F[X]} (hp : p.Monic) (hi : Irreducible p) (n k : ℕ) :
    coeff n (p ^ k) = localCoeff n k p := by
  rw [coeff, sum_eq _ (hp.pow k), sum_pow _ hp hi, Finset.sum_range_succ']
  simp only [pow_zero, phi_one, monicDivisorCount_one, Nat.cast_one, one_mul,
    count_pow hp hi, phi_pow hp hi, ← Finset.sum_mul, ← Nat.cast_sum]
  have h := Nat.sum_range_multichoose k n
  rw [Finset.sum_range_succ', Nat.multichoose_zero_right] at h
  rw [localCoeff, ← h]
  push_cast
  ring

end Local

private abbrev Away (m : F[X]) := {p : F[X] // p.Monic ∧ Irreducible p ∧ ¬ p ∣ m}

variable {m : F[X]}

private noncomputable def radical (t : Finset (Away m)) := ∏ p ∈ t, p.val

private theorem radical_monic (t : Finset (Away m)) : (radical t).Monic :=
  monic_prod_of_monic _ _ fun p _ => p.property.1

private theorem radical_coprime (hm : m.Monic) (t : Finset (Away m)) :
    IsCoprime (radical t) m := by
  apply isCoprime_of_irreducible_dvd (fun h => hm.ne_zero h.2)
  intro q hq hqt hqm
  obtain ⟨p, _, hp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqt
  exact p.property.2.2 ((hq.associated_of_dvd p.property.2.1 hp).symm.dvd.trans hqm)

private theorem dvd_radical (p : Away m) (t : Finset (Away m)) : p.val ∣ radical t ↔ p ∈ t := by
  refine ⟨fun h => ?_, fun h => Finset.dvd_prod_of_mem _ h⟩
  obtain ⟨u, hu, hpu⟩ := (p.property.2.1.prime.dvd_finsetProd_iff _).mp h
  have he : p = u := Subtype.ext (eq_of_monic_of_associated p.property.1 u.property.1
    (p.property.2.1.associated_of_dvd u.property.2.1 hpu))
  rwa [he]

private theorem radical_injective : Function.Injective (radical (m := m)) := by
  intro s t h
  ext p
  rw [← dvd_radical, ← dvd_radical, h]

private theorem range_radical {r : F[X]} (hr : r.Monic) (hc : IsCoprime r m)
    (hs : Squarefree r) : r ∈ Set.range (radical (m := m)) := by
  classical
  let s : Finset F[X] := ⟨normalizedFactors r,
    (squarefree_iff_nodup_normalizedFactors hr.ne_zero).mp hs⟩
  refine ⟨s.subtype (fun p => p.Monic ∧ Irreducible p ∧ ¬ p ∣ m), ?_⟩
  refine (Finset.prod_subtype_of_mem (s := s)
    (p := fun p => p.Monic ∧ Irreducible p ∧ ¬ p ∣ m) id ?_).trans ?_
  · intro p hp
    obtain ⟨hi, hm, hd⟩ := (Polynomial.mem_normalizedFactors_iff hr.ne_zero).mp hp
    exact ⟨hm, hi, fun h => hi.not_isUnit ((hc.of_isCoprime_of_dvd_left hd).isUnit_of_dvd h)⟩
  · rw [← Finset.prod_val]
    exact (prod_normalizedFactors_eq hr.ne_zero).trans hr.normalize_eq_self

variable [Fintype F]

private noncomputable def term (κ : F[X] → ℕ) (n : ℕ) (r : F[X]) : ℝ :=
  (moebius r : ℝ) / fqNorm (kappaPow κ r) * coeff n (kappaPow κ r)

private noncomputable def atom (κ : F[X] → ℕ) (n : ℕ) (p : Away m) : ℝ :=
  -(1 / fqNorm p.val ^ κ p * localCoeff n (κ p) p.val)

private noncomputable def cost (κ : F[X] → ℕ) (p : Away m) := κ p * p.val.natDegree

private theorem radical_formula (κ : F[X] → ℕ) (n : ℕ) (t : Finset (Away m)) :
    term κ n (radical t) = ∏ p ∈ t, atom κ n p ∧
      (kappaPow κ (radical t)).natDegree = ∑ p ∈ t, cost κ p := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [radical, term, kappaPow_one, coeff, sum_one, phi_one, monicDivisorCount_one,
      fqNorm_of_ne_zero one_ne_zero]
  | @insert p t hp ih =>
    have hm := p.property.1
    have hi := p.property.2.1
    have hc := (hi.isCoprime_or_dvd (radical t)).resolve_right (mt (dvd_radical p t).mp hp)
    have hk : IsCoprime p.val (kappaPow κ (radical t)) := by
      apply (hi.isCoprime_or_dvd _).resolve_right
      intro hd
      exact hi.not_isUnit (hc.isUnit_of_dvd (dvd_of_dvd_kappaPow κ hi hd))
    have he : radical (insert p t) = p.val * radical t := Finset.prod_insert hp
    have hr := (radical_monic t).ne_zero
    have hkm := kappaPow_monic κ (radical t)
    rw [he, Finset.prod_insert hp, Finset.sum_insert hp, ← ih.1, ← ih.2, term, term,
      kappaPow_mul κ hm.ne_zero hr, kappaPow_of_irreducible κ hm hi,
      coeff_mul n (hm.pow _) hkm hk.pow_left, coeff_pow hm hi,
      fqNorm_mul (hm.pow _).ne_zero hkm.ne_zero, hc.isRelPrime.moebius_mul,
      natDegree_mul (hm.pow _).ne_zero hkm.ne_zero, natDegree_pow, cost, hi.moebius_eq,
      fqNorm_of_ne_zero (hm.pow _).ne_zero, natDegree_pow, mul_comm (κ p), pow_mul,
      atom, fqNorm_of_ne_zero hm.ne_zero]
    push_cast
    exact ⟨by ring, by rw [mul_comm]⟩

private theorem partial_eq (κ : F[X] → ℕ)
    (hκ : ∀ p : F[X], p.Monic → Irreducible p → 2 ≤ κ p) (hm : m.Monic) (n N : ℕ) :
    ∑ᶠ r ∈ {r : F[X] | r.Monic ∧ (kappaPow κ r).natDegree ≤ N ∧ IsCoprime r m},
        term κ n r =
      ∑' t : Finset (Away m), if ∑ p ∈ t, cost κ p ≤ N then ∏ p ∈ t, atom κ n p else 0 := by
  classical
  let S := {r : F[X] | r.Monic ∧ (kappaPow κ r).natDegree ≤ N ∧ IsCoprime r m}
  have hS : S.Finite := (finite_monics N).subset fun r hr => ⟨hr.1,
    (natDegree_le_of_dvd (dvd_kappaPow κ (fun p hm hi => by have := hκ p hm hi; omega) hr.1)
      (kappaPow_monic κ r).ne_zero).trans hr.2.1⟩
  let w := S.indicator (term κ n)
  have hw : Function.support w ⊆ Set.range (radical (m := m)) := by
    intro r h
    have hr := Set.mem_of_indicator_ne_zero h
    refine range_radical hr.1 hr.2.2 (by_contra fun hn => h ?_)
    simp [w, hr, term, moebius_of_not_squarefree hn]
  rw [finsum_mem_eq_finite_toFinset_sum _ hS]
  calc
    _ = ∑' r, w r := by
      rw [tsum_eq_sum (s := hS.toFinset) (fun r h => Set.indicator_of_notMem
        (mt hS.mem_toFinset.mpr h) _)]
      exact Finset.sum_congr rfl fun r h => (Set.indicator_of_mem (hS.mem_toFinset.mp h) _).symm
    _ = ∑' t : Finset (Away m), w (radical t) := (radical_injective.tsum_eq hw).symm
    _ = _ := by
      apply tsum_congr
      intro t
      simp [w, Set.indicator, S, radical_monic, radical_coprime hm, (radical_formula κ n t).1,
        (radical_formula κ n t).2]

-- The local coefficient lies between one and the number of unrestricted tuples.
private theorem norm_localCoeff_le (p : Away m) (n k : ℕ) :
    ‖localCoeff n k p.val‖ ≤ ((k + n).choose n : ℝ) := by
  have hq : 1 ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hp : 1 ≤ fqNorm p.val := by
    rw [fqNorm_of_ne_zero p.property.1.ne_zero]
    exact one_le_pow₀ hq
  have hc : 1 ≤ ((k + n).choose n : ℝ) := Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
  have h0 : 0 ≤ 1 / fqNorm p.val := by have := zero_lt_one.trans_le hp; positivity
  have h1 : 1 / fqNorm p.val ≤ 1 := div_le_self zero_le_one hp
  rw [Real.norm_eq_abs, abs_le, localCoeff]
  constructor <;> nlinarith

-- Absorb the binomial coefficient into the small gap between r and s. This is uniform
-- in κ, which need not be bounded even on the primes away from m.
private theorem summable_scaled (κ : F[X] → ℕ) (m : F[X]) (n : ℕ) {r s : ℝ}
    (hr : 0 < r) (hrk : 1 < r * (kappaMin κ : ℝ)) (hrs : r < s) :
    Summable fun p : Away m => ‖atom κ n p‖ *
      (Fintype.card F : ℝ) ^ ((1 - s) * (cost κ p : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    unfold q
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 := zero_lt_one.trans hq
  let a := q ^ (r - s)
  have ha : 0 ≤ a := Real.rpow_nonneg hq0.le _
  have hgeom := summable_choose_mul_geometric_of_norm_lt_one n (r := a)
    (by rw [Real.norm_eq_abs, abs_of_nonneg ha]
        exact Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr hrs))
  let C := ∑' k : ℕ, ((k + n).choose n : ℝ) * a ^ k
  let incl (p : Away m) : {p : F[X] // p.Monic ∧ Irreducible p} :=
    ⟨p.val, p.property.1, p.property.2.1⟩
  have hinj : Function.Injective incl := fun _ _ e => Subtype.ext (congrArg
    (fun p : {p : F[X] // p.Monic ∧ Irreducible p} => p.val) e)
  apply (((summable_primeWeight κ hr hrk).comp_injective hinj).mul_left C).of_nonneg_of_le
    (fun _ => by positivity)
  intro p
  let d := cost κ p
  have hkd : κ p ≤ d := Nat.le_mul_of_pos_right _ p.property.2.1.natDegree_pos
  have hpow : fqNorm p.val ^ κ p = q ^ (d : ℝ) := by
    rw [fqNorm_of_ne_zero p.property.1.ne_zero, ← pow_mul, mul_comm, Real.rpow_natCast]
    rfl
  have hb : ‖localCoeff n (κ p) p.val‖ * q ^ ((r - s) * (d : ℝ)) ≤ C := by
    refine le_trans ?_ (hgeom.le_tsum (κ p) (fun _ _ => by positivity))
    apply mul_le_mul (norm_localCoeff_le p n _) _ (by positivity) (by positivity)
    dsimp only [a]
    rw [← Real.rpow_mul_natCast hq0.le]
    exact Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonpos_left (by exact_mod_cast hkd) (sub_nonpos.mpr hrs.le))
  change ‖atom κ n p‖ * q ^ ((1 - s) * (d : ℝ)) ≤ C * q ^ (-r * (d : ℝ))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [atom, norm_neg, norm_mul, hpow, Real.norm_eq_abs (1 / _), abs_of_nonneg (by positivity),
    one_div, ← Real.rpow_neg hq0.le, mul_comm (q ^ _), mul_assoc, mul_assoc,
    ← Real.rpow_add hq0, ← Real.rpow_add hq0]
  ring_nf

-- A weighted, absolutely convergent Euler expansion controls the entire omitted tail.
private theorem truncation {ι : Type*} (w : ι → ℝ) (d : ι → ℕ) {q s u : ℝ}
    (hq : 1 < q) (hs : s ≤ 1) (hu : s ≤ u)
    (hw : Summable fun i => ‖w i‖ * q ^ ((1 - s) * (d i : ℝ))) :
    (fun N : ℕ => (∑' t : Finset ι, if ∑ i ∈ t, d i ≤ N then ∏ i ∈ t, w i else 0) -
      ∏' i, (1 + w i)) =O[atTop] fun N : ℕ => q ^ ((u - 1) * (N + 1)) := by
  have hq0 := zero_lt_one.trans hq
  let A (t : Finset ι) := ∏ i ∈ t, w i
  let D (t : Finset ι) := ∑ i ∈ t, d i
  let B (t : Finset ι) := ‖A t‖ * q ^ ((1 - s) * (D t : ℝ))
  have hB : Summable B := by
    convert summable_finsetProd_of_summable_nonneg (fun _ => by positivity) hw using 1
    funext t
    simp only [B, D, A, norm_prod, Finset.prod_mul_distrib, Nat.cast_sum, Finset.mul_sum,
      Real.rpow_sum_of_pos hq0]
  have hA : Summable A := hB.of_norm_bounded fun t => le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_rpow hq.le (mul_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg _)))
  refine IsBigO.of_bound (∑' t, B t) (Eventually.of_forall fun N => ?_)
  let f (t : Finset ι) := if D t ≤ N then A t else 0
  have hf : Summable f := by
    convert hA.indicator {t | D t ≤ N} using 1
    funext t
    simp [Set.indicator, f]
  change ‖(∑' t, f t) - ∏' i, (1 + w i)‖ ≤ _
  rw [tprod_one_add hA, ← hf.tsum_sub hA, Real.norm_eq_abs (q ^ _),
    abs_of_nonneg (by positivity), ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (hf.sub hA).norm).trans
    (((hf.sub hA).norm).tsum_le_tsum (fun t => ?_) (hB.mul_right _))
  change ‖f t - A t‖ ≤ B t * _
  by_cases ht : D t ≤ N
  · rw [show f t = A t from ite_eq_left ht, sub_self, norm_zero]
    unfold B
    positivity
  unfold B
  rw [show f t = 0 from ite_eq_right ht, zero_sub, norm_neg, mul_assoc, ← Real.rpow_add hq0]
  apply le_mul_of_one_le_right (norm_nonneg _)
  apply Real.one_le_rpow hq.le
  have hD : (N : ℝ) + 1 ≤ D t := by exact_mod_cast Nat.lt_of_not_ge ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hD),
    mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (N : ℝ) + 1 by positivity)]

end DivisorEuler

open DivisorEuler

/-- **Euler-product asymptotic with the $(h-1)$-divisor function over $\kappa$-th powers.** Let
$F$ be a finite field with $q$ elements, write $|f| = q^{\deg f}$ for nonzero $f \in F[T]$, and let
$\mu$ be the Möbius function of $F[T]$. Let $\kappa$ assign a natural number to each polynomial in
$F[T]$, with $\kappa(P) \ge 2$ for every monic irreducible $P$. For monic $r = \prod_P P^{\nu_P}$
write $r^\kappa = \prod_P P^{\nu_P \kappa(P)}$, and let $\kappa_{\min}$ be the minimum of
$\kappa(P)$ over the monic irreducible $P$. Let $m \in F[T]$ be monic, let $h \ge 1$, let
$d_{h-1}$ be the $(h-1)$-divisor function, and put $C_P = \binom{h + \kappa(P) - 1}{\kappa(P)}$.
Then for every $\varepsilon > 0$, as $N \to \infty$,

$$\sum_{\substack{r \text{ monic},\ \deg r^\kappa \le N \\ \gcd(r, m) = 1}}
\frac{\mu(r)}{|r^\kappa|} \sum_{f \mid r^\kappa} d_{h-1}(f) \sum_{g \mid f} \frac{\mu(g)}{|g|} =
\prod_{P \nmid m} \left(1 - \frac{1}{|P|^{\kappa(P)}}
\left(C_P + \frac{1}{|P|} (1 - C_P)\right)\right) +
O\left(q^{(1/\kappa_{\min} + \varepsilon - 1)(N + 1)}\right),$$

where $f$ runs over the monic divisors of $r^\kappa$, $g$ over the monic divisors of $f$, and $P$
over the monic irreducible polynomials not dividing $m$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Proposition 1
(`integers-2026-A80-prop-1`). -/
public theorem sum_moebius_kappaPow_divisorCount_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {m : F[X]}
    (hm : m.Monic) {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ =>
      (∑ᶠ r ∈ {r : F[X] | r.Monic ∧ (kappaPow κ r).natDegree ≤ N ∧ IsCoprime r m},
          (moebius r : ℝ) / fqNorm (kappaPow κ r) *
            ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ kappaPow κ r}, (monicDivisorCount (h - 1) f : ℝ) *
              ∑ᶠ g ∈ {g : F[X] | g.Monic ∧ g ∣ f}, (moebius g : ℝ) / fqNorm g) -
        ∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
          (1 - 1 / fqNorm (P : F[X]) ^ κ P *
            ((Nat.choose (h + κ P - 1) (κ P) : ℝ) +
              1 / fqNorm (P : F[X]) * (1 - (Nat.choose (h + κ P - 1) (κ P) : ℝ))))) =O[atTop]
      fun N : ℕ => (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + ε - 1) * (N + 1)) := by
  have hk : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
  have hk0 : 0 < (kappaMin κ : ℝ) := by linarith
  have hlt : 1 / (kappaMin κ : ℝ) < 1 := (div_lt_iff₀ hk0).mpr (by linarith)
  obtain ⟨s, hs, hsu⟩ := exists_between (lt_min hlt (lt_add_of_pos_right _ hε))
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  have hr0 := lt_trans (one_div_pos.mpr hk0) hr
  have hw := summable_scaled κ m (h - 1) hr0 ((div_lt_iff₀ hk0).mp hr) hrs
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  refine (truncation (atom (m := m) κ (h - 1)) (cost κ) hq
    (lt_min_iff.mp hsu).1.le (lt_min_iff.mp hsu).2.le hw).congr ?_ (fun _ => rfl)
  intro N
  refine congrArg₂ (· - ·) (partial_eq κ hκ hm (h - 1) N).symm ?_
  apply tprod_congr
  intro p
  have he : h + κ p - 1 = κ p + (h - 1) := by omega
  rw [he, Nat.choose_symm_add]
  rfl

end MetaMathlibExt
