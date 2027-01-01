/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteFieldLine.MonicDegrees

/-!
# Reciprocal roots of the monic generating polynomial

Counting each prime power dividing a monic polynomial with the degree of its base
as weight gives the coefficient recurrence for the logarithmic derivative.
-/

open Finset Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt.FiniteFieldLine

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Monic irreducibles over `K` whose degrees divide the positive integer `m`, with the
empty set at zero. -/
@[expose] public noncomputable def primeSlice (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (m : ℕ) : Finset K[X] :=
  by classical exact (m.divisors.biUnion (fixedDegreeMonic K)).filter Irreducible

/-- For `m > 0`, a polynomial over the finite field `K` belongs to `primeSlice K m`
exactly when it is monic and irreducible and its degree divides `m`. -/
public lemma mem_primeSlice {P : K[X]} {m : ℕ} (hm : 0 < m) :
    P ∈ primeSlice K m ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∣ m := by
  classical
  simp only [primeSlice, mem_filter, mem_biUnion, Nat.mem_divisors, hm.ne', ne_eq,
    not_false_eq_true, and_true, mem_fixedDegreeMonic]
  constructor
  · rintro ⟨⟨d, hd, hp, rfl⟩, hi⟩
    exact ⟨hp, hi, hd⟩
  · rintro ⟨hp, hi, hd⟩
    exact ⟨⟨_, hd, hp, rfl⟩, hi⟩

/-- For a multiplicative weight `w` over a finite field, sum `deg P * w(P)^e` over
monic irreducibles `P` and positive `e` with `e deg P = m`. The sum at zero is empty. -/
@[expose] public noncomputable def moment (w : K[X] →* ℂ) (m : ℕ) : ℂ :=
  ∑ P ∈ primeSlice K m, (P.natDegree : ℂ) * w P ^ (m / P.natDegree)

open Classical in
private lemma divisor_degrees {f : K[X]} (hf : f.Monic) :
    (∑ i ∈ range f.natDegree, ∑ P ∈ primeSlice K (i + 1) with
      P ^ ((i + 1) / P.natDegree) ∣ f, P.natDegree) = f.natDegree := by
  let t := normalizedFactors f
  have hfactor {P : K[X]} (hp : P ∈ t) : P.Monic ∧ Irreducible P := by
    have h := prime_of_normalized_factor P hp
    exact ⟨(normalize_normalized_factor P hp) ▸ monic_normalize h.ne_zero, h.irreducible⟩
  have dvd {P : K[X]} (hp : P.Monic) (hi : Irreducible P) (k : ℕ) :
      P ^ k ∣ f ↔ k ≤ t.count P := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k hp.ne_zero) hf.ne_zero,
      hi.normalizedFactors_pow, hp.normalize_eq_self, Multiset.le_count_iff_replicate_le]
  have hsum : (∑ P ∈ t.toFinset, ∑ _ ∈ range (t.count P), P.natDegree) = f.natDegree := by
    simp only [sum_const, card_range, ← sum_multiset_map_count]
    rw [← natDegree_multiset_prod t (by
      intro h0
      exact (hfactor h0).1.ne_zero rfl)]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
      (prod_normalizedFactors hf.ne_zero))
  refine Eq.trans ?_ hsum
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun x _ => ⟨x.2, (x.1 + 1) / x.2.natDegree - 1⟩) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨i, P⟩ hx
    obtain ⟨_, hm, hdiv⟩ := (show i < f.natDegree ∧ P ∈ primeSlice K (i + 1) ∧
      P ^ ((i + 1) / P.natDegree) ∣ f by simpa only [mem_sigma, mem_filter, mem_range] using hx)
    obtain ⟨hp, hi, hd⟩ := (mem_primeSlice (Nat.succ_pos i)).mp hm
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) hd) hi.natDegree_pos
    have hc := (dvd hp hi _).mp hdiv
    exact mem_sigma.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hpos.trans_le hc)),
      mem_range.mpr ((Nat.sub_lt hpos Nat.one_pos).trans_le hc)⟩
  · rintro ⟨i, P⟩ hx ⟨j, Q⟩ hy he
    have hpq : P = Q := congrArg Sigma.fst he
    subst Q
    have hd (k : ℕ) (hk : P ∈ primeSlice K (k + 1)) :
        ((k + 1) / P.natDegree - 1 + 1) * P.natDegree = k + 1 := by
      obtain ⟨_, hi, hd⟩ := (mem_primeSlice (Nat.succ_pos k)).mp hk
      rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hd) hi.natDegree_pos),
        Nat.div_mul_cancel hd]
    have h := congrArg (fun u : (Σ _ : K[X], ℕ) => (u.2 + 1) * P.natDegree) he
    dsimp at h
    rw [hd i (mem_filter.mp (mem_sigma.mp hx).2).1,
      hd j (mem_filter.mp (mem_sigma.mp hy).2).1] at h
    rw [Nat.succ.inj h]
  · rintro ⟨P, j⟩ hx
    obtain ⟨hp, hi⟩ := hfactor (P := P) (Multiset.mem_toFinset.mp (mem_sigma.mp hx).1)
    have hdiv := (dvd hp hi (j + 1)).mpr (mem_range.mp (mem_sigma.mp hx).2)
    have hle := natDegree_le_of_dvd hdiv hf.ne_zero
    rw [natDegree_pow] at hle
    have hpos : 0 < (j + 1) * P.natDegree := Nat.mul_pos (Nat.succ_pos j) hi.natDegree_pos
    refine ⟨⟨(j + 1) * P.natDegree - 1, P⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range, mem_filter, Nat.sub_add_cancel hpos,
        Nat.mul_div_cancel _ hi.natDegree_pos]
      exact ⟨(Nat.sub_lt hpos Nat.one_pos).trans_le hle,
        (mem_primeSlice hpos).mpr ⟨hp, hi, dvd_mul_left _ _⟩, hdiv⟩
    · simp only [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ hi.natDegree_pos,
        Nat.add_sub_cancel]

open Classical in
private lemma sum_multiples (w : K[X] →* ℂ) {g : K[X]} (hg : g.Monic) {m : ℕ}
    (hd : g.natDegree ≤ m) :
    w g * sliceSum w (m - g.natDegree) = ∑ f ∈ fixedDegreeMonic K m with g ∣ f, w f := by
  rw [sliceSum, mul_sum]
  refine sum_bij (fun f _ => g * f) ?_ ?_ ?_ (fun f _ => (map_mul w g f).symm)
  · intro f h
    obtain ⟨hf, he⟩ := mem_fixedDegreeMonic.mp h
    exact mem_filter.mpr ⟨mem_fixedDegreeMonic.mpr ⟨hg.mul hf, by
      rw [hg.natDegree_mul hf, he, Nat.add_sub_of_le hd]⟩, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hg.ne_zero he
  · intro f h
    obtain ⟨hf, a, rfl⟩ := mem_filter.mp h
    obtain ⟨hm, he⟩ := mem_fixedDegreeMonic.mp hf
    have ha := hg.of_mul_monic_left hm
    rw [hg.natDegree_mul ha] at he
    exact ⟨a, mem_fixedDegreeMonic.mpr ⟨ha, by omega⟩, rfl⟩

/-- For any multiplicative weight on polynomials over a finite field, convolution of its
positive prime power moments with its monic sums gives the degree times each monic sum. -/
public lemma recurrence (w : K[X] →* ℂ) (m : ℕ) :
    ∑ i ∈ range (m + 1), moment w (i + 1) * sliceSum w (m - i) =
      ((m : ℂ) + 1) * sliceSum w (m + 1) := by
  classical
  calc
    _ = ∑ i ∈ range (m + 1), ∑ f ∈ fixedDegreeMonic K (m + 1),
        (∑ P ∈ primeSlice K (i + 1) with P ^ ((i + 1) / P.natDegree) ∣ f,
          (P.natDegree : ℂ)) * w f := by
      refine sum_congr rfl fun i hi => ?_
      simp only [moment, sum_filter, sum_mul]
      rw [sum_comm (s := fixedDegreeMonic K (m + 1))]
      refine sum_congr rfl fun P hp => ?_
      obtain ⟨hP, _, hd⟩ := (mem_primeSlice (Nat.succ_pos i)).mp hp
      let g := P ^ ((i + 1) / P.natDegree)
      have hg : g.natDegree = i + 1 := by rw [show g = _ from rfl, natDegree_pow,
        Nat.div_mul_cancel hd]
      have hgm : g.natDegree ≤ m + 1 := hg ▸ mem_range.mp hi
      have he := sum_multiples w (hP.pow ((i + 1) / P.natDegree)) hgm
      rw [show (m + 1) - g.natDegree = m - i by omega] at he
      rw [mul_assoc, ← map_pow, he, mul_sum, sum_filter]
      exact sum_congr rfl fun f _ => by split <;> simp
    _ = _ := by
      rw [sum_comm, sliceSum, mul_sum]
      refine sum_congr rfl fun f hf => ?_
      obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp hf
      rw [← sum_mul]
      congr 1
      have he := divisor_degrees hm
      rw [hd] at he
      exact_mod_cast he

private noncomputable def factors (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun z => 1 - C z * X).prod

private lemma split_factors (f : ℂ[X]) (hf : f.coeff 0 = 1) :
    ∃ s : Multiset ℂ, s.card ≤ f.natDegree ∧ f = factors s := by
  induction f using WellFounded.induction (measure (natDegree (R := ℂ))).wf with
  | h f ih =>
    by_cases h : f.natDegree = 0
    · exact ⟨0, by simp, by rw [eq_C_of_natDegree_eq_zero h, hf]; simp [factors]⟩
    obtain ⟨y, hy⟩ := (IsAlgClosed.splits f).exists_eval_eq_zero
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)).ne'
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [← coeff_zero_eq_eval_zero, hf] at hy
      exact one_ne_zero hy
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot y from hy)
    let b := C (-y) * g
    have hb : f = (1 - C y⁻¹ * X) * b := by
      have he : (1 - C y⁻¹ * X) * C (-y) = X - C y := by
        rw [sub_mul, one_mul, mul_right_comm, ← C_mul, mul_neg, inv_mul_cancel₀ hy0]
        simp; ring
      rw [hg, ← he, mul_assoc]
    have hb0 : b.coeff 0 = 1 := by
      rw [hb, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul (X * b),
        coeff_X_mul_zero, mul_zero, sub_zero] at hf
      exact hf
    have hne : g ≠ 0 := by
      rintro rfl
      simp [hg] at hf
    have hd : f.natDegree = b.natDegree + 1 := by
      rw [hg, natDegree_mul (X_sub_C_ne_zero _) hne, natDegree_X_sub_C,
        show b = C (-y) * g from rfl, natDegree_C_mul (neg_ne_zero.mpr hy0), add_comm]
    obtain ⟨s, hs, he⟩ := ih b (show b.natDegree < f.natDegree by omega) hb0
    refine ⟨y⁻¹ ::ₘ s, by rw [Multiset.card_cons]; omega, ?_⟩
    rw [hb, he]
    simp [factors]

private lemma root_recurrence (s : Multiset ℂ) (m : ℕ) :
    ∑ i ∈ range (m + 1), -(s.map (· ^ (i + 1))).sum * (factors s).coeff (m - i) =
      ((m : ℂ) + 1) * (factors s).coeff (m + 1) := by
  induction s using Multiset.induction_on generalizing m with
  | empty =>
    rw [show factors 0 = 1 by simp [factors], coeff_one]
    simp
  | @cons z s ih =>
    let f := factors s
    let g := factors (z ::ₘ s)
    have hg : g = f - C z * (X * f) := by
      simp [g, f, factors, sub_mul, mul_assoc]
    have hzero : g.coeff 0 = f.coeff 0 := by simp [hg]
    have hsucc (k : ℕ) : g.coeff (k + 1) = f.coeff (k + 1) - z * f.coeff k := by
      rw [hg, coeff_sub, coeff_C_mul, coeff_X_mul]
    have hgeom (k : ℕ) : ∑ i ∈ range (k + 1), z ^ (i + 1) * g.coeff (k - i) =
        z * f.coeff k := by
      induction k with
      | zero => simp [hzero]
      | succ k hk =>
        rw [sum_range_succ']
        simp only [Nat.add_sub_add_right, Nat.sub_zero, hsucc]
        simp_rw [pow_succ' z (_ + 1), mul_assoc, ← mul_sum]
        rw [hk]; ring
    let u := fun i : ℕ => -(s.map (· ^ (i + 1))).sum
    have hu : ∑ i ∈ range (m + 1), u i * g.coeff (m - i) =
        ((m : ℂ) + 1) * f.coeff (m + 1) - z * (m * f.coeff m) := by
      have hprev : ∑ i ∈ range m, u i * f.coeff (m - 1 - i) = (m : ℂ) * f.coeff m := by
        cases m with
        | zero => simp
        | succ m => simpa [u, f] using ih m
      rw [← show (∑ i ∈ range (m + 1), u i * f.coeff (m - i)) = _ from ih m,
        ← hprev, sum_range_succ, sum_range_succ, Nat.sub_self, hzero, mul_sum]
      rw [add_sub_right_comm, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hlt := mem_range.mp hi
      have he : g.coeff (m - i) = f.coeff (m - i) - z * f.coeff (m - 1 - i) := by
        simpa only [show m - 1 - i + 1 = m - i by omega] using hsucc (m - 1 - i)
      rw [he]; ring
    change (∑ i ∈ range (m + 1), -((z ::ₘ s).map (· ^ (i + 1))).sum * g.coeff (m - i)) =
      _ * g.coeff (m + 1)
    simp only [Multiset.map_cons, Multiset.sum_cons, neg_add, add_mul, sum_add_distrib,
      neg_mul, sum_neg_distrib]
    rw [hgeom, show (∑ i ∈ range (m + 1), (s.map (· ^ (i + 1))).sum * g.coeff (m - i)) =
      -(((m : ℂ) + 1) * f.coeff (m + 1) - z * (m * f.coeff m)) from by
        simpa only [u, neg_mul, sum_neg_distrib, neg_neg] using congrArg Neg.neg hu, hsucc]
    ring

/-- If the degree sums of a multiplicative weight vanish from `n` onwards, its positive
prime power moments are negatives of power sums of at most `n - 1` complex numbers. -/
public theorem exists_spectrum (w : K[X] →* ℂ) {n : ℕ}
    (h : ∀ j ≥ n, sliceSum w j = 0) :
    ∃ s : Multiset ℂ, s.card ≤ n - 1 ∧ ∀ m : ℕ, 0 < m →
      moment w m = -(s.map (· ^ m)).sum := by
  let f : ℂ[X] := ∑ i ∈ range n, C (sliceSum w i) * X ^ i
  have hf (i : ℕ) : f.coeff i = sliceSum w i := by
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    split
    · rfl
    · exact (h i (by omega)).symm
  have hd : f.natDegree ≤ n - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun i hi =>
    (hf i).trans (h _ (by omega))
  obtain ⟨s, hs, he⟩ := split_factors f ((hf 0).trans (sliceSum_zero _))
  refine ⟨s, hs.trans hd, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hrec := root_recurrence s m
    simp_rw [← he, hf] at hrec
    have hh := (recurrence w m).trans hrec.symm
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, sliceSum_zero, mul_one, mul_one] at hh
    have hsum : ∑ i ∈ range m, moment w (i + 1) * sliceSum w (m - i) =
        ∑ i ∈ range m, -(s.map (· ^ (i + 1))).sum * sliceSum w (m - i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [ih _ (Nat.succ_lt_succ (mem_range.mp hi)) (Nat.succ_pos _)]
    rw [hsum] at hh
    exact add_left_cancel hh

end MetaMathlibExt.FiniteFieldLine
