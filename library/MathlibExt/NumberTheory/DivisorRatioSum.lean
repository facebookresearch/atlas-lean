/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import MathlibExt.NumberTheory.RoughNumberSieve

/-!
# Sums of ratios of consecutive divisors

For an integer `n > 0` and a divisor `p > 1` of `n`, the sum of consecutive divisor ratios
is at least `τ(n / p) / p`: for every divisor `d` of `n / p`, the predecessor of `p * d`
in the increasing divisor list is at least `d`. The sieve bound for integers with no small
prime factor shows that bounded divisor counts occur on a set of density zero. Together
these give density one for each fixed superlevel set of the ratio sum, answering the first
question of Erdős Problem 673 in its fixed-threshold formulation.

## References

* Paul Erdős, *Some unconventional problems in number theory*, Astérisque **61** (1979),
  73–82, pp. 73–74. https://www.numdam.org/item/AST_1979__61__73_0/
* Paul Erdős, *Some of my favourite problems which recently have been solved*,
  International Mathematical Conference, North-Holland (1982), 59–79, Part II, §6.
  https://combinatorica.hu/~p_erdos/1982-33.pdf
* T. F. Bloom, *Erdős Problem #673*, first question and Terence Tao's lower bound.
  https://www.erdosproblems.com/673
* Florian Luca and Makoko Campbell Manape, *On the Euler Function of Linearly Recurrent
  Sequences*, The Fibonacci Quarterly **62**, no. 4 (2024), 316–328, Lemma 2 (p. 318),
  for the rough-number estimate used as `MetaMathlibExt.card_minFac_gt_le_div_log`.
  https://www.mathstat.dal.ca/FQ/Papers/62-4/luca09162024rev2.pdf
* A prior Lean proof of the first question, `G_tendsToInfinityAlmostAll`, in `plby/lean-proofs`,
  `src/latest/ErdosProblems/Erdos673.lean`, at commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`.
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos673.lean#L728
* Gérald Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Cambridge
  Studies in Advanced Mathematics **46**, Cambridge University Press (1995), p. 397,
  cited by Luca and Manape for the rough-number estimate.

Source: T. F. Bloom, Erdős Problems, Problem #673, https://www.erdosproblems.com/673 (status
PROVED). UnsolvedMath record UM-30006977 (`EP-673`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DivisorRatioSumErdosProblem673Wanted

/-- `G(n) = ∑_{1 ≤ i < τ(n)} d_i / d_{i+1}`, where `1 = d_1 < ⋯ < d_{τ(n)} = n` are the divisors
of `n`: the sum of the ratios of consecutive entries of the increasing list of divisors. -/
noncomputable def divisorRatioSum (n : ℕ) : ℝ :=
  (((n.divisors.sort (· ≤ ·)).zip (n.divisors.sort (· ≤ ·)).tail).map
    fun p : ℕ × ℕ => (p.1 : ℝ) / p.2).sum

/-- Erdős Problem 673, first question: `G(n) → ∞` for almost all `n`, i.e. for every `K` the set
of `n` with `G(n) > K` has natural density `1`. -/
def divisorRatioSumTendsToInfinityAlmostAll : Prop :=
  ∀ K : ℝ, {n : ℕ | K < divisorRatioSum n}.HasDensity 1

end MathlibExt.NumberTheory.DivisorRatioSumErdosProblem673Wanted

end

namespace MathlibExt.NumberTheory

open DivisorRatioSumErdosProblem673Wanted

/-- **Computing the sum from a divisor list.** If `l` is a strictly increasing list whose entries
are the divisors of `n`, the divisor ratio sum is the sum of the consecutive ratios in `l`. -/
public theorem divisorRatioSum_eq_of_sorted {n : ℕ} {l : List ℕ} (hl : l.SortedLT)
    (hdiv : l.toFinset = n.divisors) :
    divisorRatioSum n = ((l.zip l.tail).map fun p : ℕ × ℕ ↦ (p.1 : ℝ) / p.2).sum := by
  have heq : n.divisors.sort = l := (Finset.sortedLT_sort _).eq_of_mem_iff hl fun d ↦ by
    rw [Finset.mem_sort, ← hdiv, List.mem_toFinset]
  simp only [divisorRatioSum, heq]

end MathlibExt.NumberTheory

namespace MathlibExt.NumberTheory.DivisorRatioSumErdosProblem673Wanted

open Filter Finset
open scoped BigOperators Topology

-- Each d ∣ n/p supplies a distinct denominator p*d with a predecessor at least d.
private lemma card_divisors_div_le_divisorRatioSum {n p : ℕ} (hn : n ≠ 0) (hp : 1 < p)
    (hpn : p ∣ n) : ((n / p).divisors.card : ℝ) / p ≤ divisorRatioSum n := by
  classical
  let l := n.divisors.sort
  let L := l.zip l.tail
  have hlen : L.length = l.length - 1 := by
    simp [L, List.length_zip, List.length_tail]
  have hpair (i : Fin L.length) : L[i.val] =
      (l[i.val]'(by have := i.isLt; omega), l[i.val + 1]'(by have := i.isLt; omega)) := by
    simp only [L, List.getElem_zip, List.getElem_tail]
  have hdvd (d : ℕ) (hd : d ∈ (n / p).divisors) : d ∈ l ∧ p * d ∈ l := by
    have hd' := Nat.dvd_of_mem_divisors hd
    simp only [l, Finset.mem_sort, Nat.mem_divisors]
    refine ⟨⟨hd'.trans (Nat.div_dvd_of_dvd hpn), hn⟩, ⟨?_, hn⟩⟩
    calc
      p * d ∣ p * (n / p) := Nat.mul_dvd_mul_left p hd'
      _ = n := Nat.mul_div_cancel' hpn
  have hsorted : l.SortedLT := Finset.sortedLT_sort _
  have hindex (d : {d // d ∈ (n / p).divisors}) :
      ∃ i : Fin L.length, L[i.val].2 = p * d.val ∧ d.val ≤ L[i.val].1 := by
    obtain ⟨hd, hpd⟩ := hdvd d.val d.property
    obtain ⟨a, ha, hva⟩ := List.getElem_of_mem hd
    obtain ⟨b, hb, hvb⟩ := List.getElem_of_mem hpd
    have hmul : d.val < p * d.val := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp (Nat.pos_of_mem_divisors d.property)
    have hab : a < b := (hsorted.getElem_lt_getElem_iff (hi := ha) (hj := hb)).mp (by
      simpa only [hva, hvb] using hmul)
    let i : Fin L.length := ⟨b - 1, by omega⟩
    have hib : i.val + 1 = b := by dsimp [i]; omega
    refine ⟨i, ?_, ?_⟩
    · rw [hpair]
      simpa only [Prod.snd, hib] using hvb
    · rw [hpair, ← hva]
      apply hsorted.getElem_le_getElem_iff.mpr
      omega
  choose i hi using hindex
  calc
    _ = ∑ _ : {d // d ∈ (n / p).divisors}, (1 : ℝ) / p := by simp [div_eq_mul_inv]
    _ ≤ ∑ j : Fin L.length, (L[j.val].1 : ℝ) / L[j.val].2 := by
      apply sum_le_sum_of_injOn i
      · intro a _ b _ hab
        apply Subtype.ext
        apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
        rw [← (hi a).1, ← (hi b).1, hab]
      · exact subset_univ _
      · intro d _
        rw [(hi d).1, Nat.cast_mul]
        have hd : (0 : ℝ) < d.val := by exact_mod_cast Nat.pos_of_mem_divisors d.property
        calc
          1 / (p : ℝ) = (d.val : ℝ) / ((p : ℝ) * d.val) := by
            have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
            field_simp
          _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast (hi d).2) (by positivity)
      · intros
        positivity
    _ = divisorRatioSum n := by
      simpa only [divisorRatioSum, L, l] using
        (Fin.sum_univ_fun_getElem L fun x : ℕ × ℕ ↦ (x.1 : ℝ) / x.2)

-- Count the elements below N by filtering the initial segment of naturals.
private lemma partialDensity_eq_filter_card (A : Set ℕ) (N : ℕ) [DecidablePred (· ∈ A)] :
    A.partialDensity Set.univ N = ((Finset.range N).filter (· ∈ A)).card / (N : ℝ) := by
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

-- A bounded least prime factor reduces membership to a density-zero set of cofactors.
private lemma hasDensity_zero_of_minFac_quotient (A : Set ℕ)
    (hA : ∀ P : ℕ, 2 ≤ P → ∃ B : Set ℕ, B.HasDensity 0 ∧
      ∀ n ∈ A, 1 < n → n.minFac ≤ P → n / n.minFac ∈ B) : A.HasDensity 0 := by
  classical
  obtain ⟨C, hC⟩ := MetaMathlibExt.card_minFac_gt_le_div_log
  have hlog : Tendsto (fun P : ℕ ↦ Real.log (P : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun P : ℕ ↦ C / Real.log (P : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  rw [Set.HasDensity, tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun N ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [partialDensity_eq_filter_card]
    exact ha.trans_le (by positivity)
  obtain ⟨P, hP, hPε⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hlim.eventually_lt_const (show 0 < ε / 2 by positivity))).exists
  obtain ⟨B, hB, hquot⟩ := hA P hP
  have hsmall : Tendsto (fun N : ℕ ↦ 2 / (N : ℝ) + (P + 1 : ℝ) *
      B.partialDensity Set.univ N) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).add (hB.const_mul (P + 1 : ℝ))
  filter_upwards [eventually_ge_atTop P,
    hsmall.eventually_lt_const (show 0 < ε / 2 by positivity)] with N hPN hNε
  let R := (Icc 1 N).filter (fun n ↦ (P : ℝ) < (n.minFac : ℝ))
  let Q := (range N).filter (· ∈ B)
  let T := (range (P + 1) ×ˢ Q).image (fun x : ℕ × ℕ ↦ x.1 * x.2)
  have hsub : (range N).filter (· ∈ A) ⊆ range 2 ∪ R ∪ T := by
    intro n hn
    obtain ⟨hnN, hnA⟩ := mem_filter.mp hn
    by_cases hn1 : 1 < n
    · by_cases hnP : n.minFac ≤ P
      · refine mem_union_right _ (mem_image.mpr ⟨(n.minFac, n / n.minFac), ?_, ?_⟩)
        · exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnP),
            mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self _ _).trans_lt
              (mem_range.mp hnN)), hquot n hnA hn1 hnP⟩⟩
        · exact Nat.mul_div_cancel' (Nat.minFac_dvd n)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, (mem_range.mp hnN).le⟩, by exact_mod_cast lt_of_not_ge hnP⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
  have hcard : ((range N).filter (· ∈ A)).card ≤ 2 + R.card + (P + 1) * Q.card := calc
    _ ≤ (range 2 ∪ R ∪ T).card := card_le_card hsub
    _ ≤ (range 2 ∪ R).card + T.card := card_union_le _ _
    _ ≤ 2 + R.card + (P + 1) * Q.card := by
      exact add_le_add (by simpa only [card_range] using card_union_le (range 2) R)
        (by simpa only [card_product, card_range] using
          (card_image_le : T.card ≤ (range (P + 1) ×ˢ Q).card))
  have hR : (R.card : ℝ) ≤ C * N / Real.log P := by
    simpa [R] using hC (N : ℝ) P (by exact_mod_cast hP) (by exact_mod_cast hPN)
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR' : (R.card : ℝ) / N ≤ C / Real.log P := by
    apply (div_le_iff₀ hN).mpr
    rwa [div_mul_eq_mul_div]
  rw [partialDensity_eq_filter_card] at hNε ⊢
  calc
    _ ≤ (2 + (R.card : ℝ) + (P + 1 : ℝ) * Q.card) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) hN.le
    _ = (2 / (N : ℝ) + (P + 1 : ℝ) * (Q.card / (N : ℝ))) + R.card / (N : ℝ) := by
      ring
    _ < ε := by linarith

-- Removing a divisor greater than one strictly decreases the divisor count.
private lemma card_divisors_quotient_lt {n p : ℕ} (hn : 0 < n) (hp : 1 < p) (hpn : p ∣ n) :
    (n / p).divisors.card < n.divisors.card := by
  have hlt : n / p < n := Nat.div_lt_self hn hp
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hpn), ?_⟩
  intro heq
  have hmem : n ∈ (n / p).divisors := heq ▸ Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
  exact hlt.not_ge (Nat.divisor_le hmem)

private lemma hasDensity_zero_card_divisors_le (t : ℕ) :
    {n : ℕ | n.divisors.card ≤ t}.HasDensity 0 := by
  induction t with
  | zero =>
    exact Nat.hasDensity_zero_of_finite ((Set.finite_singleton 0).subset fun n hn ↦ by
      by_contra h
      have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, h⟩
      exact (not_lt_of_ge hn) (Finset.card_pos.mpr ⟨n, hmem⟩))
  | succ t ih =>
    apply hasDensity_zero_of_minFac_quotient
    intro P _
    refine ⟨_, ih, fun n hn hn1 _ ↦ ?_⟩
    exact Nat.le_of_lt_succ ((card_divisors_quotient_lt (by omega)
      (Nat.minFac_prime (by omega)).one_lt (Nat.minFac_dvd n)).trans_le hn)

-- Up to N the two complementary sets partition the initial segment of length N.
private lemma hasDensity_one_compl_of_zero {A : Set ℕ} (hA : A.HasDensity 0) :
    Aᶜ.HasDensity 1 := by
  classical
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hA
  refine (sub_zero (1 : ℝ) ▸ h).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  simp only [partialDensity_eq_filter_card]
  have heq : (((range N).filter (· ∈ A)).card : ℝ) +
      (((range N).filter (· ∈ Aᶜ)).card : ℝ) = N := by
    exact_mod_cast (by simpa only [card_range, Set.mem_compl_iff] using
      (card_filter_add_card_filter_not (s := range N) (fun n ↦ n ∈ A)))
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp
  linarith

/-- **Divergence of the divisor ratio sum for almost all integers.** For every real `K`,
`G(n) > K` on a set of natural density one. Tao's bounds are `τ(n/m)/m ≤ G(n) ≤ τ(n)` for
any divisor `m > 1` of a positive `n`. For even positive `n` this gives `τ(n)/4 ≤ G(n)`;
there is no uniform positive constant in this lower comparison for all `n`, since
`G(p) = 1/p` and `τ(p) = 2` for a prime `p`.

Sources: T. F. Bloom, *Erdős Problems*, Problem #673, https://www.erdosproblems.com/673
(T. Tao's observation); P. Erdős, *Some of my favourite problems which recently have been
solved* (1982), pp. 59–79, §6. -/
public theorem divisorRatioSumTendsToInfinityAlmostAll_holds :
    divisorRatioSumTendsToInfinityAlmostAll := by
  intro K
  have hbad : {n : ℕ | divisorRatioSum n ≤ K}.HasDensity 0 := by
    apply hasDensity_zero_of_minFac_quotient
    intro P _
    obtain ⟨t, ht⟩ := exists_nat_gt (max K 0 * (P : ℝ))
    refine ⟨_, hasDensity_zero_card_divisors_le t, fun n hn hn1 hnP ↦ ?_⟩
    have hp : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
    have hp' : (0 : ℝ) < n.minFac := by exact_mod_cast (show 0 < n.minFac by omega)
    have hK : ((n / n.minFac).divisors.card : ℝ) / n.minFac ≤ K :=
      (card_divisors_div_le_divisorRatioSum (by omega) hp (Nat.minFac_dvd n)).trans hn
    have hle : ((n / n.minFac).divisors.card : ℝ) ≤ t := calc
      _ ≤ K * (n.minFac : ℝ) := (div_le_iff₀ hp').mp hK
      _ ≤ max K 0 * (P : ℝ) := mul_le_mul (le_max_left _ _) (by exact_mod_cast hnP)
        hp'.le (le_max_right _ _)
      _ ≤ t := ht.le
    exact_mod_cast hle
  simpa only [Set.compl_ofPred, not_le] using hasDensity_one_compl_of_zero hbad

end MathlibExt.NumberTheory.DivisorRatioSumErdosProblem673Wanted
