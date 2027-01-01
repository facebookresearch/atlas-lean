/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO
import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# A degree-weighted Möbius sum over a finite field

For a monic modulus and exponents at least two on monic irreducibles, the sum weighted by the
variable-power degree has an Euler-product main term with error
$O(q^{(1/\kappa_{\min}+\varepsilon-1)(N+1)})$ for every $\varepsilon>0$.

## References

* [H. Jaber and M. Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free Polynomials
  over Function Fields* (Proposition 3, pp. 18–19)][JaberLalin2026]
-/

open Polynomial UniqueFactorizationMonoid Filter Asymptotics

namespace MetaMathlibExt

open monicDirichletConv_bFreeIndicator_moebius

variable {F : Type*} [Field F]

private lemma coe_divs {a : F[X]} (ha : a.Monic) :
    (divisors ha : Set F[X]) = {b | b.Monic ∧ b ∣ a} :=
  Set.ext fun _ => mem_divisors

-- A divisor is determined by its valuation at the new prime and its prime-to-p part.
private lemma sum_divs_pow_mul {p a : F[X]} (hp : p.Monic) (hi : Irreducible p) (ha : a.Monic)
    (hpa : ¬ p ∣ a) (k : ℕ) (w : F[X] → ℝ) :
    ∑ f ∈ divisors ((hp.pow k).mul ha), w f =
      ∑ j ∈ Finset.range (k + 1), ∑ b ∈ divisors ha, w (p ^ j * b) := by
  classical
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun z _ => p ^ z.1 * z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j, b⟩ hz
    obtain ⟨hj, hb⟩ := Finset.mem_product.mp hz
    exact mem_divisors.mpr ⟨(hp.pow j).mul (mem_divisors.mp hb).1,
      mul_dvd_mul (pow_dvd_pow p (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (mem_divisors.mp hb).2⟩
  · rintro ⟨i, b⟩ hb ⟨j, c⟩ hc e
    have val (n : ℕ) {b : F[X]} (hb : b ∈ divisors ha) : emultiplicity p (p ^ n * b) = n := by
      rw [emultiplicity_mul hi.prime, emultiplicity_pow_self_of_prime hi.prime,
        emultiplicity_eq_zero.mpr (fun h => hpa (h.trans (mem_divisors.mp hb).2)), add_zero]
    have hij : i = j := by
      exact_mod_cast (val i (Finset.mem_product.mp hb).2).symm.trans
        ((congrArg (emultiplicity p) e).trans (val j (Finset.mem_product.mp hc).2))
    subst j
    exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero _ hi.ne_zero) e)
  · intro f hf
    obtain ⟨hfm, hfd⟩ := mem_divisors.mp hf
    obtain ⟨j, b, hpb, rfl⟩ := WfDvdMonoid.max_power_factor hfm.ne_zero hi
    have hj : j ≤ k := by
      have h := (pow_dvd_iff_le_emultiplicity.mp ((dvd_mul_right (p ^ j) b).trans hfd))
      rw [emultiplicity_mul hi.prime, emultiplicity_pow_self_of_prime hi.prime,
        emultiplicity_eq_zero.mpr hpa, add_zero] at h
      exact_mod_cast h
    have hcop : IsCoprime (p ^ k) b := (hi.coprime_iff_not_dvd.mpr hpb).pow_left
    have hb := hcop.symm.dvd_mul_left_iff.mp
      ((dvd_mul_left b (p ^ j)).trans hfd)
    exact ⟨(j, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      mem_divisors.mpr ⟨(hp.pow j).of_mul_monic_left hfm, hb⟩⟩, rfl⟩

section Divisors

variable [Fintype F]

private noncomputable def innerSum (f : F[X]) : ℝ :=
  ∑ᶠ g ∈ {g : F[X] | g.Monic ∧ g ∣ f}, (moebius g : ℝ) / fqNorm g

private noncomputable def divisorWeight (a : F[X]) : ℝ :=
  ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ a}, innerSum f

private lemma innerSum_eq {b : F[X]} (hb : b.Monic) : innerSum b =
    ∏ᶠ t ∈ {t : F[X] | t.Monic ∧ Irreducible t ∧ t ∣ b}, (1 - 1 / fqNorm t) := by
  unfold innerSum
  convert monic_sum_moebius_div_norm hb using 1
  · exact finsum_mem_congr rfl fun g hg => by simp [fqNorm, hg.1.ne_zero]
  · exact finprod_mem_congr rfl fun t ht => by simp [fqNorm, ht.1.ne_zero]

private lemma innerSum_pow_succ_mul {p b : F[X]} (hp : p.Monic) (hi : Irreducible p)
    (hb : b.Monic) (hn : ¬ p ∣ b) (j : ℕ) :
    innerSum (p ^ (j + 1) * b) = (1 - 1 / fqNorm p) * innerSum b := by
  let S := {t : F[X] | t.Monic ∧ Irreducible t ∧ t ∣ b}
  have hS : S.Finite := (divisors hb).finite_toSet.subset fun _ ht =>
    mem_divisors.mpr ⟨ht.1, ht.2.2⟩
  have he : {t : F[X] | t.Monic ∧ Irreducible t ∧ t ∣ p ^ (j + 1) * b} = insert p S := by
    ext t
    constructor
    · rintro ⟨hm, ht, hd⟩
      obtain h | h := ht.prime.dvd_mul.mp hd
      · exact Or.inl (eq_of_monic_of_associated hm hp
          (ht.associated_of_dvd hi (ht.prime.dvd_of_dvd_pow h)))
      · exact Or.inr ⟨hm, ht, h⟩
    · rintro (rfl | ⟨hm, ht, hd⟩)
      · exact ⟨hp, hi, (dvd_pow_self _ (Nat.succ_ne_zero j)).trans (dvd_mul_right _ _)⟩
      · exact ⟨hm, ht, hd.trans (dvd_mul_left _ _)⟩
  have hnot : p ∉ S := fun h => hn h.2.2
  rw [innerSum_eq ((hp.pow _).mul hb), innerSum_eq hb, he, finprod_mem_insert _ hnot hS]

private lemma divisorWeight_pow_mul {p a : F[X]} (hp : p.Monic) (hi : Irreducible p)
    (ha : a.Monic) (hn : ¬ p ∣ a) (k : ℕ) : divisorWeight (p ^ k * a) =
    (1 + k * (1 - 1 / fqNorm p)) * divisorWeight a := by
  classical
  simp only [divisorWeight, ← coe_divs ((hp.pow k).mul ha), ← coe_divs ha, finsum_mem_coe_finset,
    sum_divs_pow_mul hp hi ha hn]
  rw [Finset.sum_range_succ' _ k]
  simp only [pow_zero, one_mul]
  have he (j : ℕ) : ∑ b ∈ divisors ha, innerSum (p ^ (j + 1) * b) =
      (1 - 1 / fqNorm p) * ∑ b ∈ divisors ha, innerSum b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => innerSum_pow_succ_mul hp hi (mem_divisors.mp hb).1
      (fun h => hn (h.trans (mem_divisors.mp hb).2)) j
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end Divisors

private abbrev Away (m : F[X]) := {p : F[X] // p.Monic ∧ Irreducible p ∧ ¬ p ∣ m}

variable {m : F[X]}

private noncomputable def radical (t : Finset (Away m)) : F[X] := ∏ p ∈ t, p.val

private noncomputable def powered (κ : F[X] → ℕ) (t : Finset (Away m)) : F[X] :=
  ∏ p ∈ t, p.val ^ κ p

private def shift (κ : F[X] → ℕ) (p : Away m) := κ p * p.val.natDegree

private def weightDegree (κ : F[X] → ℕ) (t : Finset (Away m)) := ∑ p ∈ t, shift κ p

private noncomputable def localMass [Fintype F] (κ : F[X] → ℕ) (p : Away m) : ℝ :=
  1 + κ p * (1 - 1 / fqNorm p.val)

private lemma powered_monic (κ : F[X] → ℕ) (t : Finset (Away m)) : (powered κ t).Monic :=
  monic_prod_of_monic t _ fun p _ => p.property.1.pow _

open scoped Classical in
private lemma factors_radical (t : Finset (Away m)) :
    normalizedFactors (radical t) = t.val.map Subtype.val := by
  classical
  rw [radical, ← Finset.prod_map_val, normalizedFactors_prod_eq]
  · rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun p _ => p.property.1.normalize_eq_self
  · intro p hp
    obtain ⟨P, _, rfl⟩ := Multiset.mem_map.mp hp
    exact P.property.2.1

private lemma powered_eq (κ : F[X] → ℕ) (t : Finset (Away m)) :
    kappaPow κ (radical t) = powered κ t := by
  classical
  simp only [kappaPow, factors_radical, Multiset.map_map, Finset.prod_map_val, powered,
    Function.comp_def]

private lemma degree_powered (κ : F[X] → ℕ) (t : Finset (Away m)) :
    (powered κ t).natDegree = weightDegree κ t := by
  rw [powered, natDegree_prod _ _ fun p _ => pow_ne_zero _ p.property.1.ne_zero]
  simp only [natDegree_pow, weightDegree, shift]

private lemma not_dvd_powered (κ : F[X] → ℕ) {p : Away m} {t : Finset (Away m)} (hp : p ∉ t) :
    ¬ p.val ∣ powered κ t := by
  intro hd
  obtain ⟨b, hb, hd⟩ := (p.property.2.1.prime.dvd_finsetProd_iff _).mp hd
  have hassoc := p.property.2.1.associated_of_dvd b.property.2.1
    (p.property.2.1.prime.dvd_of_dvd_pow hd)
  exact hp ((Subtype.ext (eq_of_monic_of_associated p.property.1 b.property.1 hassoc)) ▸ hb)

private lemma divisorWeight_powered [Fintype F] (κ : F[X] → ℕ) (t : Finset (Away m)) :
    divisorWeight (powered κ t) = ∏ p ∈ t, localMass κ p := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have he : {b : F[X] | b.Monic ∧ b ∣ 1} = {1} := by
      ext b
      exact ⟨fun h => h.1.isUnit_iff.mp (isUnit_of_dvd_one h.2),
        by rintro rfl; exact ⟨monic_one, dvd_rfl⟩⟩
    simp only [powered, Finset.prod_empty, divisorWeight, he, finsum_mem_singleton, innerSum,
      moebius_one]
    simp [fqNorm]
  | @insert p t hp ih =>
    rw [show powered κ (insert p t) = p.val ^ κ p * powered κ t by simp [powered, hp],
      divisorWeight_pow_mul p.property.1 p.property.2.1 (powered_monic κ t)
        (not_dvd_powered κ hp), ih, Finset.prod_insert hp, localMass]

private lemma radical_monic (t : Finset (Away m)) : (radical t).Monic :=
  monic_prod_of_monic t _ fun p _ => p.property.1

private lemma squarefree_radical (t : Finset (Away m)) : Squarefree (radical t) := by
  classical
  rw [squarefree_iff_nodup_normalizedFactors (radical_monic t).ne_zero, factors_radical]
  exact t.nodup.map Subtype.val_injective

private lemma moebius_radical (t : Finset (Away m)) :
    (moebius (radical t) : ℝ) = (-1) ^ t.card := by
  classical
  have h : (factors (radical t)).card = t.card := by
    simpa [normalizedFactors] using congrArg Multiset.card (factors_radical t)
  simp [(squarefree_radical t).moebius_eq, h]

private lemma radical_injective : Function.Injective (radical (m := m)) := by
  intro s t h
  apply Finset.val_injective
  apply Multiset.map_injective Subtype.val_injective
  rw [← factors_radical, ← factors_radical, h]

private lemma exists_radical {r : F[X]} (hr : r.Monic) (hs : Squarefree r)
    (hm : m.Monic) (hc : IsCoprime r m) : ∃ t : Finset (Away m), radical t = r := by
  classical
  let S := (normalizedFactors r).toFinset
  let t : Finset (Away m) := S.subtype _
  have hd := disjoint_normalizedFactors hc.isRelPrime
  have he : t.map (Function.Embedding.subtype _) = S := by
    apply Finset.subtype_map_of_mem
    intro p hp
    have hpr := Multiset.mem_toFinset.mp hp
    obtain ⟨hi, hmon, -⟩ := (Polynomial.mem_normalizedFactors_iff hr.ne_zero).mp hpr
    exact ⟨hmon, hi, fun hpm => (Multiset.disjoint_left.mp hd hpr)
      ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mpr ⟨hi, hmon, hpm⟩)⟩
  refine ⟨t, ?_⟩
  calc
    radical t = (t.map (Function.Embedding.subtype _)).prod id := by rw [Finset.prod_map]; rfl
    _ = r := by
      rw [he, ← Finset.prod_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
        ((squarefree_iff_nodup_normalizedFactors hr.ne_zero).mp hs), prod_normalizedFactors_eq
        hr.ne_zero, hr.normalize_eq_self]

private def eligible (κ : F[X] → ℕ) (m : F[X]) (N : ℕ) : Set F[X] :=
  {r | r.Monic ∧ (kappaPow κ r).natDegree ≤ N ∧ IsCoprime r m}

private lemma finite_eligible [Finite F] (κ : F[X] → ℕ)
    (hκ : ∀ p : F[X], p.Monic → Irreducible p → 2 ≤ κ p) (m : F[X]) (N : ℕ) :
    (eligible κ m N).Finite := by
  classical
  apply (finite_monics N).subset
  intro r hr
  have hn : kappaPow κ r ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp h
    exact pow_ne_zero _ (ne_zero_of_mem_normalizedFactors hp) he
  exact ⟨hr.1, (natDegree_le_of_dvd (dvd_kappaPow κ (fun p hp hi => by have := hκ p hp hi; omega)
    hr.1) hn).trans hr.2.1⟩

private lemma radical_eligible (κ : F[X] → ℕ) (N : ℕ) (t : Finset (Away m)) :
    radical t ∈ eligible κ m N ↔ weightDegree κ t ≤ N := by
  have hc : IsCoprime (radical t) m := IsCoprime.prod_left fun p _ =>
    p.property.2.1.coprime_iff_not_dvd.mpr p.property.2.2
  simp only [eligible, Set.mem_ofPred_eq, powered_eq, degree_powered, radical_monic, hc, and_true,
    true_and]

variable [Fintype F]

private noncomputable def atom (κ : F[X] → ℕ) (p : Away m) : ℝ :=
  -localMass κ p / (Fintype.card F : ℝ) ^ shift κ p

private noncomputable def weightedTerm (κ : F[X] → ℕ) (r : F[X]) : ℝ :=
  (moebius r : ℝ) * (kappaPow κ r).natDegree / fqNorm (kappaPow κ r) * divisorWeight (kappaPow κ r)

private lemma weightedTerm_radical (κ : F[X] → ℕ) (t : Finset (Away m)) :
    weightedTerm κ (radical t) = weightDegree κ t * ∏ p ∈ t, atom κ p := by
  rw [weightedTerm, moebius_radical, powered_eq, divisorWeight_powered, fqNorm,
    ite_eq_right (powered_monic κ t).ne_zero, degree_powered]
  simp only [atom, Finset.prod_div_distrib, Finset.prod_neg, Finset.prod_pow_eq_pow_sum,
    weightDegree]
  ring

-- Once all prime factors below the cutoff are included, the truncated subset sum is exact.
private lemma eventually_subset_sum (κ : F[X] → ℕ)
    (hκ : ∀ p : F[X], p.Monic → Irreducible p → 2 ≤ κ p) (hm : m.Monic) (N : ℕ) :
    ∀ᶠ S : Finset (Away m) in atTop,
      (∑ t ∈ S.powerset with weightDegree κ t ≤ N, (weightDegree κ t : ℝ) * ∏ p ∈ t, atom κ p) =
        ∑ᶠ r ∈ eligible κ m N, weightedTerm κ r := by
  classical
  let hfin := finite_eligible κ hκ m N
  let U := hfin.toFinset.filter Squarefree
  let V := U.preimage (radical (m := m)) radical_injective.injOn
  have hV {t : Finset (Away m)} : t ∈ V ↔ weightDegree κ t ≤ N := by
    simp only [V, U, Finset.mem_preimage, Finset.mem_filter, hfin.mem_toFinset, radical_eligible,
      squarefree_radical, and_true]
  filter_upwards [eventually_ge_atTop (V.biUnion id)] with S hS
  have he : S.powerset.filter (fun t => weightDegree κ t ≤ N) = V := by
    ext t
    rw [Finset.mem_filter, Finset.mem_powerset, ← hV]
    exact ⟨And.right, fun ht => ⟨(Finset.subset_biUnion_of_mem id ht).trans hS, ht⟩⟩
  rw [he, finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← Finset.sum_filter_of_ne (s := hfin.toFinset) (p := Squarefree)]
  · refine Finset.sum_bij (fun t _ => radical t) (fun t ht => Finset.mem_preimage.mp ht)
      (fun _ _ _ _ e => radical_injective e) ?_ (fun t _ => (weightedTerm_radical κ t).symm)
    intro r hr
    obtain ⟨he, hs⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrm, -, hc⟩ := hfin.mem_toFinset.mp he
    obtain ⟨t, rfl⟩ := exists_radical hrm hs hm hc
    exact ⟨t, Finset.mem_preimage.mpr hr, rfl⟩
  · intro r _ hn
    by_contra hs
    exact hn (by simp [weightedTerm, moebius_of_not_squarefree hs])

private lemma card_gt_one : 1 < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card (α := F)

private lemma norm_prime_ge_two (p : Away m) : 2 ≤ fqNorm p.val := by
  simp only [fqNorm, ite_eq_right p.property.1.ne_zero]
  exact (show (2 : ℝ) ≤ Fintype.card F by exact_mod_cast Fintype.one_lt_card (α := F)).trans
    (by simpa using pow_le_pow_right₀ (card_gt_one (F := F)).le p.property.2.1.natDegree_pos)

private lemma mass_bounds (κ : F[X] → ℕ) (p : Away m) :
    0 ≤ localMass κ p ∧ localMass κ p ≤ (shift κ p : ℝ) + 1 := by
  have hx := norm_prime_ge_two p
  have hx' : 0 ≤ 1 - 1 / fqNorm p.val :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hk : (κ p : ℝ) ≤ shift κ p := by
    exact_mod_cast Nat.le_mul_of_pos_right (κ p) p.property.2.1.natDegree_pos
  unfold localMass
  constructor
  · positivity
  · linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (κ p))
      (sub_le_self (1 : ℝ) (one_div_nonneg.mpr (by linarith : 0 ≤ fqNorm p.val)))]

private noncomputable def correction (κ : F[X] → ℕ) (p : Away m) : ℝ :=
  (shift κ p : ℝ) * atom κ p / (1 + atom κ p)

private lemma local_factors (κ : F[X] → ℕ) (p : Away m) :
    let x := fqNorm p.val
    let k := κ p
    1 + atom κ p = 1 - (k + 1 : ℝ) / x ^ k + (k : ℝ) / x ^ (k + 1) ∧
      correction κ p = -((k : ℝ) * p.val.natDegree * (x * (k + 1) - k) /
        (x ^ (k + 1) - x * (k + 1) + k)) := by
  intro x k
  have hx : x ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 2).trans_le (norm_prime_ge_two p))
  have hq : (Fintype.card F : ℝ) ^ shift κ p = x ^ k := by
    simp [shift, x, k, fqNorm, p.property.1.ne_zero, mul_comm (κ p), pow_mul]
  have ha : atom κ p = -(x * (k + 1) - k) / x ^ (k + 1) := by
    rw [atom, localMass, hq, pow_succ]
    change -(1 + (k : ℝ) * (1 - 1 / x)) / x ^ k = _
    field_simp
    ring
  have hden : x ^ (k + 1) * (1 + atom κ p) = x ^ (k + 1) - x * (k + 1) + k := by
    rw [ha]
    field_simp
    ring
  constructor
  · rw [ha, pow_succ]
    field_simp
    ring
  · rw [correction, ← hden, ha, shift, Nat.cast_mul]
    change (k : ℝ) * p.val.natDegree * (_ / _) / _ = _
    rw [mul_div_assoc, div_div, mul_comm (x ^ (k + 1))]
    ring

private lemma factor_ge_quarter (κ : F[X] → ℕ) (p : Away m) (hk : 2 ≤ κ p) :
    1 / 4 ≤ 1 + atom κ p := by
  rw [(local_factors κ p).1]
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have h := one_div_four_le_bFreeEulerFactor hq (by omega : 0 < κ p) p.property.2.1.natDegree_pos
  simpa only [fqNorm, ite_eq_right p.property.1.ne_zero, zpow_neg, zpow_natCast, div_eq_mul_inv,
    mul_comm (κ p) p.val.natDegree, mul_comm (κ p + 1) p.val.natDegree, pow_mul] using h

private noncomputable def major (κ : F[X] → ℕ) (s : ℝ) (p : Away m) : ℝ :=
  ((shift κ p : ℝ) + 1) ^ 2 * (Fintype.card F : ℝ) ^ (-s * (shift κ p : ℝ))

private lemma summable_major (κ : F[X] → ℕ) {s : ℝ} (hk : 0 < (kappaMin κ : ℝ))
    (hs : 1 / (kappaMin κ : ℝ) < s) : Summable (major (m := m) κ s) := by
  let forget (p : Away m) : {P : F[X] // P.Monic ∧ Irreducible P} :=
    ⟨p.val, p.property.1, p.property.2.1⟩
  have hinj : Function.Injective forget := fun _ _ h => Subtype.ext
    (congrArg (Subtype.val : {P : F[X] // P.Monic ∧ Irreducible P} → F[X]) h)
  have h := summable_monicPrime_kappaDegree κ (s := s) ((one_div_pos.mpr hk).trans hs)
    ((div_lt_iff₀ hk).mp hs)
  exact h.comp_injective (i := forget) hinj

private lemma atom_bound (κ : F[X] → ℕ) (s : ℝ) (p : Away m) :
    ((shift κ p : ℝ) + 1) * |atom κ p| ≤ major κ s p *
      (Fintype.card F : ℝ) ^ ((s - 1) * (shift κ p : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := zero_lt_one.trans (card_gt_one (F := F))
  let d := shift κ p
  change ((d : ℝ) + 1) * |-(localMass κ p) / q ^ d| ≤
    (((d : ℝ) + 1) ^ 2 * q ^ (-s * (d : ℝ))) * q ^ ((s - 1) * (d : ℝ))
  rw [mul_assoc, ← Real.rpow_add hq, show -s * (d : ℝ) + (s - 1) * d = -(d : ℝ) by ring,
    Real.rpow_neg hq.le, Real.rpow_natCast, abs_div, abs_neg, abs_of_nonneg (mass_bounds κ p).1,
    abs_of_pos (pow_pos hq _), div_eq_mul_inv, ← mul_assoc, pow_two]
  gcongr
  exact (mass_bounds κ p).2

-- Mark one prime in each subset to obtain the first moment of the product.
private lemma marked_product {ι : Type*} (d a : ι → ℝ) (ha : ∀ i, 1 + a i ≠ 0) (S : Finset ι) :
    (∑ t ∈ S.powerset, (∑ i ∈ t, d i) * ∏ i ∈ t, a i) =
      (∏ i ∈ S, (1 + a i)) * ∑ i ∈ S, d i * a i / (1 + a i) := by
  classical
  rw [sum_powerset_mul_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.prod_erase_mul S (fun i => 1 + a i) hp]
  field_simp [ha p]

private lemma sum_le_prod_succ {ι : Type*} (d : ι → ℕ) (t : Finset ι) :
    (∑ p ∈ t, d p) + 1 ≤ ∏ p ∈ t, (d p + 1) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have h (a b : ℕ) : a + b + 1 ≤ (a + 1) * (b + 1) := by nlinarith [Nat.zero_le (a * b)]
    exact (h _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma finite_tail (κ : F[X] → ℕ) {s : ℝ} (hs : s ≤ 1) (N : ℕ) (S : Finset (Away m)) :
    let d := weightDegree κ (m := m)
    let w (t : Finset (Away m)) := (d t : ℝ) * ∏ p ∈ t, atom κ p
    |(∑ t ∈ S.powerset with d t ≤ N, w t) - ∑ t ∈ S.powerset, w t| ≤
      (Fintype.card F : ℝ) ^ ((s - 1) * (N + 1 : ℝ)) * ∏ p ∈ S, (1 + major κ s p) := by
  classical
  intro d w
  let q : ℝ := Fintype.card F
  have hq : 1 < q := card_gt_one (F := F)
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hM (p : Away m) : 0 ≤ major κ s p := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hq₀.le _)
  have hterm (t : Finset (Away m)) (ht : ¬ d t ≤ N) : |w t| ≤
      q ^ ((s - 1) * (N + 1 : ℝ)) * ∏ p ∈ t, major κ s p := by
    have hb : (d t : ℝ) ≤ ∏ p ∈ t, ((shift κ p : ℝ) + 1) := by
      exact_mod_cast (Nat.le_succ _).trans (sum_le_prod_succ (shift κ) t)
    have he : (∏ p ∈ t, q ^ ((s - 1) * (shift κ p : ℝ))) = q ^ ((s - 1) * (d t : ℝ)) := by
      rw [← Real.rpow_sum_of_pos hq₀, ← Finset.mul_sum, ← Nat.cast_sum]
      rfl
    have hd : (N + 1 : ℝ) ≤ d t := by exact_mod_cast Nat.lt_of_not_ge ht
    calc
      |w t| = (d t : ℝ) * ∏ p ∈ t, |atom κ p| := by
        simp [w, abs_mul, Finset.abs_prod]
      _ ≤ (∏ p ∈ t, ((shift κ p : ℝ) + 1)) * ∏ p ∈ t, |atom κ p| := by gcongr
      _ ≤ (∏ p ∈ t, major κ s p) * ∏ p ∈ t, q ^ ((s - 1) * (shift κ p : ℝ)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => atom_bound κ s p
      _ ≤ _ := by
        rw [he, mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq.le
          (mul_le_mul_of_nonpos_left hd (sub_nonpos.mpr hs))) (Finset.prod_nonneg fun p _ => hM p)
  let T := S.powerset.filter fun t => ¬ d t ≤ N
  have split := Finset.sum_filter_add_sum_filter_not S.powerset (fun t => d t ≤ N) w
  change |(∑ t ∈ S.powerset with d t ≤ N, w t) - ∑ t ∈ S.powerset, w t| ≤ _
  rw [← split, sub_add_cancel_left, abs_neg]
  calc
    |∑ t ∈ T, w t| ≤ ∑ t ∈ T, |w t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ T, q ^ ((s - 1) * (N + 1 : ℝ)) * ∏ p ∈ t, major κ s p :=
      Finset.sum_le_sum fun t ht => hterm t (Finset.mem_filter.mp ht).2
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.prod_one_add]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq₀.le _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        fun t _ _ => Finset.prod_nonneg fun p _ => hM p

private lemma euler_convergence (κ : F[X] → ℕ)
    (hκ : ∀ p : F[X], p.Monic → Irreducible p → 2 ≤ κ p) {s : ℝ} (hs : s ≤ 1)
    (hM : Summable (major (m := m) κ s)) :
    Multipliable (fun p : Away m => 1 + atom κ p) ∧ Summable (correction (m := m) κ) := by
  have hb (p : Away m) : ((shift κ p : ℝ) + 1) * |atom κ p| ≤ major κ s p := by
    refine (atom_bound κ s p).trans (mul_le_of_le_one_right (by unfold major; positivity) ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (card_gt_one (F := F)).le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (Nat.cast_nonneg _))
  constructor
  · apply multipliable_one_add_of_summable
    exact hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      (le_mul_of_one_le_left (abs_nonneg _)
        (le_add_of_nonneg_left (Nat.cast_nonneg (shift κ p)))).trans (hb p)
  · apply Summable.of_norm
    apply (hM.mul_left 4).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    have hfac := factor_ge_quarter κ p (hκ p p.property.1 p.property.2.1)
    have hpos : 0 < 1 + atom κ p := by linarith
    rw [Real.norm_eq_abs, correction, abs_div, abs_of_pos hpos, abs_mul, Nat.abs_cast]
    apply (div_le_iff₀ hpos).mpr
    have hM₀ : 0 ≤ major κ s p := by unfold major; positivity
    nlinarith [hb p, abs_nonneg (atom κ p), mul_nonneg hM₀ (sub_nonneg.mpr hfac)]

private lemma moment_estimate (κ : F[X] → ℕ)
    (hκ : ∀ p : F[X], p.Monic → Irreducible p → 2 ≤ κ p) (hm : m.Monic)
    {s : ℝ} (hs : s ≤ 1) (hM : Summable (major (m := m) κ s)) :
    (fun N : ℕ => (∑ᶠ r ∈ eligible κ m N, weightedTerm κ r) -
        (∏' p : Away m, (1 + atom κ p)) * ∑' p : Away m, correction κ p) =O[atTop]
      fun N : ℕ => (Fintype.card F : ℝ) ^ ((s - 1) * (N + 1 : ℝ)) := by
  classical
  let M := major (m := m) κ s
  obtain ⟨hprod, hcorr⟩ := euler_convergence κ hκ hs hM
  have hbound : Multipliable fun p => 1 + M p := Real.multipliable_one_add_of_summable hM
  apply IsBigO.of_bound (∏' p, (1 + M p))
  filter_upwards [] with N
  let u := (Fintype.card F : ℝ) ^ ((s - 1) * (N + 1 : ℝ))
  let A := ∑ᶠ r ∈ eligible κ m N, weightedTerm κ r
  have h₁ := (tendsto_const_nhds (x := A) (f := atTop (α := Finset (Away m)))).sub
    (Tendsto.mul hprod.hasProd hcorr.hasSum)
  have h₂ := (tendsto_const_nhds (x := u) (f := atTop (α := Finset (Away m)))).mul hbound.hasProd
  change ‖A - _‖ ≤ _ * ‖u‖
  have hu : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu, mul_comm _ u]
  apply le_of_tendsto_of_tendsto h₁.abs h₂
  filter_upwards [eventually_subset_sum κ hκ hm N] with S hS
  have hresult := finite_tail κ hs N S
  have hmark := marked_product (fun p : Away m => (shift κ p : ℝ)) (atom κ)
    (fun p => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
      (factor_ge_quarter κ p (hκ p p.property.1 p.property.2.1)))) S
  simp only [← Nat.cast_sum] at hmark
  change (∑ t ∈ S.powerset, (weightDegree κ t : ℝ) * ∏ p ∈ t, atom κ p) = _ at hmark
  dsimp only at hresult
  rw [hS, hmark] at hresult
  exact hresult

/-- **Euler-product asymptotic for a Möbius sum weighted by $\deg r^\kappa$.** Let $F$ be a finite
field with $q$ elements, write $|f| = q^{\deg f}$ for nonzero $f \in F[T]$, and let $\mu$ be the
Möbius function of $F[T]$. Let $\kappa$ assign a natural number to each polynomial in $F[T]$, with
$\kappa(P) \ge 2$ for every monic irreducible $P$. For monic $r = \prod_P P^{\nu_P}$ write
$r^\kappa = \prod_P P^{\nu_P \kappa(P)}$, and let $\kappa_{\min}$ be the minimum of $\kappa(P)$
over the monic irreducible $P$. Let $m \in F[T]$ be monic. Then for every $\varepsilon > 0$, as
$N \to \infty$,

$$\sum_{\substack{r \text{ monic},\ \deg r^\kappa \le N \\ \gcd(r, m) = 1}}
\frac{\mu(r) \deg r^\kappa}{|r^\kappa|} \sum_{f \mid r^\kappa} \sum_{g \mid f} \frac{\mu(g)}{|g|}
= -\prod_{P \nmid m} \left(1 - \frac{\kappa(P) + 1}{|P|^{\kappa(P)}} +
\frac{\kappa(P)}{|P|^{\kappa(P) + 1}}\right)
\sum_{P \nmid m} \frac{\kappa(P) \deg P \, (|P| (\kappa(P) + 1) - \kappa(P))}
{|P|^{\kappa(P) + 1} - |P| (\kappa(P) + 1) + \kappa(P)} +
O\left(q^{(1/\kappa_{\min} + \varepsilon - 1)(N + 1)}\right),$$

where $f$ runs over the monic divisors of $r^\kappa$, $g$ over the monic divisors of $f$, and $P$
in the product and in the sum over the monic irreducible polynomials not dividing $m$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Proposition 3
(`integers-2026-A80-prop-3`). -/
public theorem sum_moebius_natDegree_kappaPow_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {m : F[X]}
    (hm : m.Monic) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ =>
      (∑ᶠ r ∈ {r : F[X] | r.Monic ∧ (kappaPow κ r).natDegree ≤ N ∧ IsCoprime r m},
          (moebius r : ℝ) * (kappaPow κ r).natDegree / fqNorm (kappaPow κ r) *
            ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ kappaPow κ r},
              ∑ᶠ g ∈ {g : F[X] | g.Monic ∧ g ∣ f}, (moebius g : ℝ) / fqNorm g) +
        (∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
            (1 - (κ P + 1 : ℝ) / fqNorm (P : F[X]) ^ κ P +
              (κ P : ℝ) / fqNorm (P : F[X]) ^ (κ P + 1))) *
          ∑' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
            (κ P : ℝ) * (P : F[X]).natDegree * (fqNorm (P : F[X]) * (κ P + 1) - κ P) /
              (fqNorm (P : F[X]) ^ (κ P + 1) - fqNorm (P : F[X]) * (κ P + 1) + κ P)) =O[atTop]
      fun N : ℕ => (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + ε - 1) * (N + 1)) := by
  let _nonemptyPrimes : Nonempty {p : F[X] // p.Monic ∧ Irreducible p} :=
    ⟨⟨X, monic_X, irreducible_X⟩⟩
  have hk : (2 : ℝ) ≤ kappaMin κ := by
    exact_mod_cast (le_ciInf (fun p : {p : F[X] // p.Monic ∧ Irreducible p} =>
      hκ p p.property.1 p.property.2) : 2 ≤ kappaMin κ)
  have hk₀ : (0 : ℝ) < kappaMin κ := by linarith
  let a := 1 / (kappaMin κ : ℝ)
  let s := min 1 (a + ε)
  have ha : a < 1 := (div_lt_iff₀ hk₀).mpr (by linarith)
  have hs : a < s := lt_min ha (lt_add_of_pos_right _ hε)
  have h := moment_estimate κ hκ hm (min_le_left 1 (a + ε)) (summable_major κ hk₀ hs)
  simp_rw [(local_factors κ _).2, (local_factors κ _).1] at h
  simp only [tsum_neg, mul_neg, sub_neg_eq_add] at h
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [] with N
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_le (card_gt_one (F := F)).le
    (mul_le_mul_of_nonneg_right (sub_le_sub_right (min_le_right 1 (a + ε)) 1) (by positivity))

end MetaMathlibExt
