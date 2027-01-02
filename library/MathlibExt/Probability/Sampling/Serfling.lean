/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Sampling.WithoutReplacement
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-size Hoeffding–Serfling bounds

A sample is a uniformly chosen subset of population labels revealed in uniformly random
order. Separate labels may carry the same value. With $m>0$ omitted labels and $k$ further
draws after the next one, the conditional-mean increment is $m/(m+k)$ times the difference
between the revealed value
and the mean *before* that draw. The omitted sample yields a second bound for the same sum.
-/

noncomputable section

namespace Finset.Serfling

open Finset Real

variable {ι : Type*}

private abbrev avg (s : Finset ι) (c : ι → ℝ) := (∑ i ∈ s, c i) / s.card
private abbrev dev (s : Finset ι) (c : ι → ℝ) (k : ℕ) (t : Finset ι) := ∑ i ∈ t, c i - k * avg s c

/-- **Squared reveal coefficients.** With $m>0$ labels omitted and $n$ labels sampled,
sum $[m/(m+j)]^2$ for $0\le j<n$. At a reveal with $j$ subsequent draws the range of
the conditional-mean increment is $m/(m+j)$ times the range of the values still available.
Using the full population range bounds it from above; equality need not hold at every reveal.

Source: R. Bardenet and O.-A. Maillard, *Concentration inequalities for sampling without
replacement*,
[§2, proof of Propositions 2.2–2.3, pp. 7–9](https://arxiv.org/pdf/1309.4029v2#page=9),
in particular the reciprocal-square sum preceding Theorem 2.4. -/
@[expose] public def revealCost (m n : ℕ) : ℝ := ∑ j ∈ range n, ((m : ℝ) / (m + j : ℕ)) ^ 2

private lemma reveal_succ (m n : ℕ) :
    revealCost m (n + 1) = revealCost m n + ((m : ℝ) / (m + n : ℕ)) ^ 2 := sum_range_succ ..

/-- **Serfling correction from the reveal coefficients.** The forward proxy is at most
$n(m+1)/(m+n)$, and exchanging the included and omitted samples gives the competing proxy
$m(n+1)/(m+n)$. The smaller of the two is the finite-population correction for the sum.

Source: Bardenet and Maillard,
[§2, (10), Corollary 2.5 and (14), pp. 7–10](https://arxiv.org/pdf/1309.4029v2#page=10);
R. J. Serfling, *Probability inequalities for the sum in sampling without replacement*,
Ann. Statist. 2 (1974), 39–48. -/
public theorem revealCost_le (m n : ℕ) (hm : 0 < m) :
    revealCost m n ≤ n * ((m : ℝ) + 1) / (m + n : ℕ) := by
  induction n with
  | zero => simp [revealCost]
  | succ n ih =>
    rw [reveal_succ]; refine (add_le_add_left ih _).trans ?_
    push_cast; have M : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have N := Nat.cast_nonneg (α := ℝ) n
    field_simp; nlinarith [mul_nonneg M.le N]

private lemma reveal_sum [DecidableEq ι] (s : Finset ι) (k : ℕ) (f : Finset ι → ℝ) :
    ∑ i ∈ s, ∑ t ∈ (s.erase i).powersetCard k, f (insert i t) =
      ((k + 1 : ℕ) : ℝ) * ∑ t ∈ s.powersetCard (k + 1), f t := by
  classical
  have one i (hi : i ∈ s) : ∑ t ∈ (s.erase i).powersetCard k, f (insert i t) =
      ∑ t ∈ (s.powersetCard (k + 1)).filter (fun t ↦ i ∈ t), f t := by
    apply sum_nbij' (insert i) (fun t ↦ t.erase i)
    · intro t ht; have sub := (mem_powersetCard.mp ht).1
      have ne : i ∉ t := fun e ↦ notMem_erase i s (sub e)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (sub.trans (erase_subset _ _)),
        ?_⟩, mem_insert_self ..⟩
      rw [card_insert_of_notMem ne, (mem_powersetCard.mp ht).2]
    · intro t ht; obtain ⟨hp, mem⟩ := mem_filter.mp ht
      refine mem_powersetCard.mpr ⟨erase_subset_erase _ (mem_powersetCard.mp hp).1, ?_⟩
      rw [card_erase_of_mem mem, (mem_powersetCard.mp hp).2]; omega
    · intro t ht; apply erase_insert
      exact fun mem ↦ notMem_erase _ _ ((mem_powersetCard.mp ht).1 mem)
    · intro t ht; exact insert_erase (mem_filter.mp ht).2
    · intros; rfl
  rw [sum_congr rfl one]; simp_rw [sum_filter]; rw [sum_comm, mul_sum]
  apply sum_congr rfl; intro t ht
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp ht).1,
    sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2]

private lemma mean_increment [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (c : ι → ℝ)
    {m k : ℕ} (hm : 0 < m) (hs : s.card = (m + k) + 1) :
    c i + k * avg (s.erase i) c - (k + 1 : ℕ) * avg s c =
      (m : ℝ) / (m + k : ℕ) * (c i - avg s c) := by
  have e := sum_erase_add s c hi
  unfold avg; rw [card_erase_of_mem hi, hs, Nat.add_sub_cancel]; push_cast
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  field_simp; linear_combination ((m : ℝ) + k + 1) * k * e

private lemma one_mgf (s : Finset ι) (c : ι → ℝ) {R : ℝ} (hR : 0 < R)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ R) (hpos : s.Nonempty) (θ : ℝ) :
    ∑ i ∈ s, exp (θ * (c i - avg s c)) ≤ s.card * exp ((θ * R) ^ 2 / 8) := by
  have B := Finset.avg_exp_le s c hR hc hpos θ
  have pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hpos)
  have E (i) : exp (θ * (c i - avg s c)) = exp (θ * c i) * exp (-(θ * avg s c)) := by
    rw [← exp_add]; ring_nf
  simp_rw [E, ← sum_mul]
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp B) (exp_pos _).le).trans_eq ?_
  change exp (θ * avg s c + _) * _ * _ = _; rw [mul_right_comm, ← exp_add]; ring_nf

/-- **Exponential moment for a fixed-size sample drawn without replacement.** Among equally
likely $n$-subsets of a population of $m+n$ labels in $[0,R]$, the centered sum has average
exponential moment at most $\exp((\lambda R)^2 V/8)$ for every real $\lambda$, where
$V$ is the sum of the squared reveal coefficients. The proof uses successive draws from
the remaining population, not independence of the sampled labels.

Source: Bardenet and Maillard,
[§2, Propositions 2.2–2.3 and their proofs, pp. 6–9](https://arxiv.org/pdf/1309.4029v2#page=7).
Here the reciprocal-square proxy is retained before its relaxation to Serfling's factor. -/
public theorem sum_exp_le (s : Finset ι) (c : ι → ℝ) (m n : ℕ) (hm : 0 < m) (size : s.card = m + n)
    {R : ℝ} (hR : 0 < R) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ R) (θ : ℝ) :
    ∑ t ∈ s.powersetCard n, exp (θ * ((∑ i ∈ t, c i) - n * ((∑ i ∈ s, c i) / s.card))) ≤
      s.card.choose n * exp ((θ * R) ^ 2 / 8 * revealCost m n) := by
  classical
  change ∑ t ∈ s.powersetCard n, exp (θ * dev s c n t) ≤ _
  induction n generalizing s with
  | zero => simp [dev, revealCost]
  | succ k ih =>
    let u : ℝ := m / (m + k : ℕ)
    let C := (θ * R) ^ 2 / 8
    have card : s.card = (m + k) + 1 := by omega
    have rem i (hi : i ∈ s) : (s.erase i).card = m + k := by
      rw [card_erase_of_mem hi, card, Nat.add_sub_cancel]
    have line i (hi : i ∈ s) :
        ∑ t ∈ (s.erase i).powersetCard k, exp (θ * dev s c (k + 1) (insert i t)) ≤
          exp ((θ * u) * (c i - avg s c)) * ((m + k).choose k * exp (C * revealCost m k)) := by
      let s' := s.erase i
      have e t (ht : t ∈ s'.powersetCard k) : exp (θ * dev s c (k + 1) (insert i t)) =
          exp ((θ * u) * (c i - avg s c)) * exp (θ * dev s' c k t) := by
        have ne : i ∉ t := fun v ↦ notMem_erase i s ((mem_powersetCard.mp ht).1 v)
        rw [← exp_add]; congr 1; unfold dev; rw [sum_insert ne]
        dsimp only [u, s']; linear_combination θ * (mean_increment hi c hm card)
      rw [sum_congr rfl e, ← mul_sum]; apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      simpa only [s', rem i hi] using
        ih (s.erase i) (rem i hi) (fun j hj ↦ hc j (mem_of_mem_erase hj))
    have pos : s.Nonempty := card_pos.mp (by omega)
    have agg := sum_le_sum line
    rw [reveal_sum s k (fun t ↦ exp (θ * dev s c (k + 1) t)), ← sum_mul] at agg
    have bins : (s.card : ℝ) * (m + k).choose k =
        (s.card.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [card]; exact_mod_cast Nat.add_one_mul_choose_eq (m + k) k
    apply le_of_mul_le_mul_left (a := ((k + 1 : ℕ) : ℝ)) _ (by positivity)
    have single := one_mgf s c hR hc pos (θ * u)
    refine (agg.trans (mul_le_mul_of_nonneg_right single (by positivity))).trans_eq ?_
    change ((s.card : ℝ) * exp (((θ * u) * R) ^ 2 / 8)) *
      ((m + k).choose k * exp (C * revealCost m k)) = _
    calc _ = ((s.card : ℝ) * (m + k).choose k) *
          exp (((θ * u) * R) ^ 2 / 8 + C * revealCost m k) := by rw [exp_add]; ring
         _ = _ := by rw [bins, reveal_succ]; unfold u C; ring_nf

private lemma sum_complement [DecidableEq ι] {s : Finset ι} {m n : ℕ} (size : s.card = m + n)
    (f : Finset ι → ℝ) :
    ∑ t ∈ s.powersetCard n, f (s \ t) = ∑ u ∈ s.powersetCard m, f u := by
  apply sum_nbij' (fun t ↦ s \ t) (fun u ↦ s \ u)
  · intro t ht; obtain ⟨sub, c⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset sub, size, c]; omega⟩
  · intro t ht; obtain ⟨sub, c⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset sub, size, c]; omega⟩
  · intro t ht; exact sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1
  · intro t ht; exact sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1
  · intros; rfl

private lemma neg_dev [DecidableEq ι] {s t : Finset ι} {m n : ℕ} (size : s.card = m + n)
    (hm : 0 < m) (sub : t ⊆ s) (c : ι → ℝ) : dev s c n t = -dev s c m (s \ t) := by
  have e := sum_sdiff sub (f := c)
  have nonzero : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < s.card by omega)).ne'
  have tot : (s.card : ℝ) * avg s c = ∑ i ∈ s, c i := by unfold avg; field_simp
  rw [size, Nat.cast_add] at tot; unfold dev at *; linarith

private lemma dev_shift {s t : Finset ι} {n : ℕ} (hs : 0 < s.card) (ht : t.card = n)
    (c : ι → ℝ) (a : ℝ) :
    dev s (fun i ↦ c i - a) n t = dev s c n t := by
  unfold dev avg; simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ht]
  field_simp [(Nat.cast_pos.mpr hs : (0 : ℝ) < s.card).ne']; ring

/-- **Two-sided choice of the exponential-moment proxy.** The centered sample sum is the
negative centered omitted sum, so its moment bound uses the smaller of the forward and
reverse sums of squared coefficients. Population values may lie in any interval $[a,b]$.

Source: Bardenet and Maillard, [§2, (12)–(13), pp. 8–9](https://arxiv.org/pdf/1309.4029v2#page=9),
and the complementary-sample relation used there. This is for a fixed sample size. -/
public theorem mgf_min (s : Finset ι) (c : ι → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (size : s.card = m + n) {a b : ℝ} (ab : a < b) (rangeC : ∀ i ∈ s, c i ∈ Set.Icc a b) (θ : ℝ) :
    (∑ t ∈ s.powersetCard n, exp (θ * ((∑ i ∈ t, c i) - n * ((∑ i ∈ s, c i) / s.card)))) /
        s.card.choose n ≤
      exp ((θ * (b - a)) ^ 2 / 8 * min (revealCost m n) (revealCost n m)) := by
  classical
  let R := b - a
  have shifted : ∀ i ∈ s, 0 ≤ c i - a ∧ c i - a ≤ R := fun i hi ↦
    ⟨sub_nonneg.mpr (rangeC i hi).1, sub_le_sub_right (rangeC i hi).2 _⟩
  have direct {u v : ℕ} (pos : 0 < u) (eq : s.card = u + v) (zeta : ℝ) :
      ∑ t ∈ s.powersetCard v, exp (zeta * dev s c v t) ≤
        s.card.choose v * exp ((zeta * R) ^ 2 / 8 * revealCost u v) := by
    have h := sum_exp_le s (fun i ↦ c i - a) u v pos eq (sub_pos.mpr ab) shifted zeta
    change ∑ t ∈ s.powersetCard v, exp (zeta * dev s (fun i ↦ c i - a) v t) ≤ _ at h
    rwa [sum_congr rfl (fun t ht ↦ congrArg (fun d ↦ exp (zeta * d))
      (dev_shift (by omega) (mem_powersetCard.mp ht).2 c a))] at h
  have ch : (0 : ℝ) < s.card.choose n := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_iff₀ ch, mul_comm (exp _)]; change ∑ t ∈ s.powersetCard n, exp (θ * dev s c n t) ≤ _
  rcases le_total (revealCost m n) (revealCost n m) with h | h
  · rw [min_eq_left h]; exact direct hm size θ
  · rw [min_eq_right h]
    have eq (t) (ht : t ∈ s.powersetCard n) : exp (θ * dev s c n t) =
        exp ((-θ) * dev s c m (s \ t)) := by
      rw [neg_dev size hm (mem_powersetCard.mp ht).1 c]; ring_nf
    rw [sum_congr rfl eq, sum_complement size (fun t ↦ exp ((-θ) * dev s c m t))]
    have ch' : s.card.choose m = s.card.choose n := by
      have e := Nat.choose_symm (n := s.card) (k := n) (by omega)
      rwa [show s.card - n = m by omega] at e
    have rev := direct hn (show s.card = n + m by omega) (-θ)
    simpa only [ch', neg_mul, neg_sq, R] using rev

/-- **Finite-population correction for the sample mean.** For $1\le n\le N/2$ use
$1-(n-1)/N$; for $N/2<n\le N$ use $(1-n/N)(1+1/n)$, which vanishes at the census.

Source: Bardenet and Maillard,
[Corollary 2.5, (14), p. 10](https://arxiv.org/pdf/1309.4029v2#page=10). -/
@[expose] public def correction (N n : ℕ) : ℝ :=
  if 2 * n ≤ N then 1 - ((n - 1 : ℕ) : ℝ) / N else (1 - (n : ℝ) / N) * (1 + 1 / (n : ℝ))

private lemma scaled_correction {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (n : ℝ) * correction (m + n) n =
      min (n * ((m : ℝ) + 1) / (m + n : ℕ)) (m * ((n : ℝ) + 1) / (m + n : ℕ)) := by
  have pos : (0 : ℝ) < (m + n : ℕ) := Nat.cast_pos.mpr (by omega)
  have one : 1 ≤ n := hn
  have eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub one, Nat.cast_one]
  unfold correction; split_ifs with le
  · have h : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
    rw [min_eq_left ((div_le_div_iff_of_pos_right pos).mpr (by linarith)), eq]
    field_simp; push_cast; ring
  · have h : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    rw [min_eq_right ((div_le_div_iff_of_pos_right pos).mpr (by linarith))]
    field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']; push_cast; ring

private lemma corr_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : 0 < correction (m + n) n := by
  have eq := scaled_correction hm hn
  have pos : (0 : ℝ) < min (n * ((m : ℝ) + 1) / (m + n : ℕ)) (m * ((n : ℝ) + 1) / (m + n : ℕ)) :=
    lt_min (by positivity) (by positivity)
  rw [← eq] at pos; exact (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hn)).mp pos

private lemma relaxed (s : Finset ι) (c : ι → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (size : s.card = m + n)
    {a b : ℝ} (ab : a < b) (hc : ∀ i ∈ s, c i ∈ Set.Icc a b) (θ : ℝ) :
    (∑ t ∈ s.powersetCard n, exp (θ * dev s c n t)) / s.card.choose n ≤
      exp ((θ * (b - a)) ^ 2 / 8 * (n * correction (m + n) n)) := by
  refine (mgf_min s c hm hn size ab hc θ).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [scaled_correction hm hn]; exact min_le_min (revealCost_le m n hm)
    (by simpa only [Nat.add_comm n m] using revealCost_le n m hn)

private lemma exp_count {α : Type*} (S : Finset α) (g : α → ℝ) (v θ : ℝ) (hθ : 0 ≤ θ) :
    ((S.filter (fun x ↦ v ≤ g x)).card : ℝ) * exp (θ * v) ≤ ∑ x ∈ S, exp (θ * g x) := by
  classical
  rw [← nsmul_eq_mul, ← sum_const]
  calc _ ≤ ∑ x ∈ S.filter (fun x ↦ v ≤ g x), exp (θ * g x) :=
         sum_le_sum fun x hx ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 hθ)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ ↦ (exp_pos _).le

private lemma fixed_upper (s : Finset ι) (c : ι → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (size : s.card = m + n) {a b ε : ℝ} (ab : a < b)
    (hc : ∀ i ∈ s, c i ∈ Set.Icc a b) (he : 0 < ε) :
    (((s.powersetCard n).filter (fun t ↦ n * ε ≤ dev s c n t)).card : ℝ) / s.card.choose n ≤
      exp (-2 * n * ε ^ 2 / (correction s.card n * (b - a) ^ 2)) := by
  let R := b - a; let ρ := correction (m + n) n
  have Rpos : 0 < R := sub_pos.mpr ab
  have ρpos : 0 < ρ := corr_pos hm hn
  have bins : (0 : ℝ) < s.card.choose n := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let θ := 4 * ε / (ρ * R ^ 2)
  have pos : 0 < θ := by dsimp [θ]; positivity
  let v : ℝ := n * ε
  let num := (((s.powersetCard n).filter (fun t ↦ v ≤ dev s c n t)).card : ℝ)
  have compare : (num / s.card.choose n) * exp (θ * v) ≤ exp ((θ * R) ^ 2 / 8 * (n * ρ)) := by
    apply le_trans _ (relaxed s c hm hn size ab hc θ); rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ bins.le
    exact exp_count _ _ _ θ pos.le
  have key := (le_div_iff₀ (exp_pos (θ * v))).mpr compare
  rw [← exp_sub] at key
  change num / s.card.choose n ≤ _
  refine key.trans_eq (congrArg exp ?_)
  change (θ * R) ^ 2 / 8 * (n * ρ) - θ * v = -2 * n * ε ^ 2 / (correction s.card n * R ^ 2)
  rw [size]; change _ = -2 * n * ε ^ 2 / (ρ * R ^ 2); unfold θ v; field_simp; ring

private lemma census_zero (s : Finset ι) (c : ι → ℝ) (n : ℕ) (size : s.card = n) (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) : ((s.powersetCard n).filter (fun t ↦ n * ε ≤ dev s c n t)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro t ht; obtain ⟨inS, tail⟩ := mem_filter.mp ht
  obtain ⟨sub, card⟩ := mem_powersetCard.mp inS
  have eq := eq_of_subset_of_card_le sub (by omega); subst t
  have z : dev s c n s = 0 := by
    unfold dev avg; rw [size]; field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']; ring
  rw [z] at tail; exact (not_lt_of_ge tail) (mul_pos (Nat.cast_pos.mpr hn) he)

/-- **Fixed-size Hoeffding–Serfling upper tail.** Take a uniform $n$-subset of $N$ labels,
$1\le n\le N$, with all population values in $[a,b]$ and $a<b$. For $n<N$, the probability
that the sample mean exceeds the population mean by at least $\varepsilon>0$ is at most
$\exp(-2n\varepsilon^2/(\rho_n(b-a)^2))$. The event is written for sums to avoid a second
division by $n$. At $n=N$ its probability is exactly zero.

Source: Bardenet and Maillard,
[§2, Theorem 2.4 and Corollary 2.5, pp. 9–10](https://arxiv.org/pdf/1309.4029v2#page=10);
R. J. Serfling, *Probability inequalities for the sum in sampling without replacement*,
Ann. Statist. 2 (1974), 39–48. This is the fixed-size consequence, not the maximal inequality. -/
public theorem upper_tail (s : Finset ι) (c : ι → ℝ) {n : ℕ} (hn : 0 < n) (feasible : n ≤ s.card)
    {a b ε : ℝ} (ab : a < b) (hc : ∀ i ∈ s, c i ∈ Set.Icc a b) (he : 0 < ε) :
    (((s.powersetCard n).filter (fun t ↦ n * ε ≤ (∑ i ∈ t, c i) -
      n * ((∑ i ∈ s, c i) / s.card))).card : ℝ) / s.card.choose n ≤
      if n = s.card then 0 else exp (-2 * n * ε ^ 2 / (correction s.card n * (b - a) ^ 2)) := by
  split_ifs with all
  · change (((s.powersetCard n).filter (fun t ↦ n * ε ≤ dev s c n t)).card : ℝ) / _ ≤ 0
    rw [census_zero s c n all.symm hn he]; simp
  · exact fixed_upper s c (m := s.card - n) (by omega) hn (by omega) ab hc he

/-- **Two-sided fixed-size Serfling bound.** For a uniform $n$-subset of $N$ labels with
$1\le n\le N$, all population values in $[a,b]$, $a<b$, and $\varepsilon>0$, the same
finite-population factor controls absolute sample-mean error at least $\varepsilon$, with
a factor two outside the exponential. Both deviation events are empty at the census,
so this case is stated without division by zero.

Source: Bardenet and Maillard,
[§2, Theorem 2.4 and (14), pp. 9–10](https://arxiv.org/pdf/1309.4029v2#page=10),
applying the one-sided fixed-size inequality also to the negated population. -/
public theorem two_sided_tail (s : Finset ι) (c : ι → ℝ) {n : ℕ} (hn : 0 < n)
    (feasible : n ≤ s.card)
    {a b ε : ℝ} (ab : a < b) (hc : ∀ i ∈ s, c i ∈ Set.Icc a b) (he : 0 < ε) :
    (((s.powersetCard n).filter (fun t ↦ n * ε ≤ |(∑ i ∈ t, c i) -
      n * ((∑ i ∈ s, c i) / s.card)|)).card : ℝ) / s.card.choose n ≤
      if n = s.card then 0 else 2 * exp (-2 * n * ε ^ 2 / (correction s.card n * (b - a) ^ 2)) := by
  classical
  let U := s.powersetCard n
  let high := U.filter (fun t ↦ n * ε ≤ dev s c n t)
  let low := U.filter (fun t ↦ n * ε ≤ dev s (fun i ↦ -c i) n t)
  have neg t : dev s (fun i ↦ -c i) n t = -dev s c n t := by
    unfold dev avg; simp only [sum_neg_distrib, neg_div]; ring
  have sub : U.filter (fun t ↦ n * ε ≤ |dev s c n t|) ⊆ high ∪ low := by
    intro t ht; obtain ⟨tU, h⟩ := mem_filter.mp ht; rw [mem_union]; rcases le_abs.mp h with h | h
    · exact Or.inl (mem_filter.mpr ⟨tU, h⟩)
    · exact Or.inr (mem_filter.mpr ⟨tU, by rw [neg]; linarith⟩)
  have right := upper_tail s c hn feasible ab hc he
  have left := upper_tail s (fun i ↦ -c i) hn feasible (neg_lt_neg ab)
    (fun i hi ↦ ⟨neg_le_neg (hc i hi).2, neg_le_neg (hc i hi).1⟩) he
  rw [show -a- -b = b - a by ring] at left
  have total : (((U.filter (fun t ↦ n * ε ≤ |dev s c n t|)).card) : ℝ) / s.card.choose n ≤
      (high.card : ℝ) / s.card.choose n + (low.card : ℝ) / s.card.choose n := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (card_le_card sub).trans (card_union_le ..)
  refine total.trans ((add_le_add right left).trans_eq ?_); split_ifs <;> ring

open MeasureTheory ProbabilityTheory

private lemma uniform_event {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (uniformOn (S:Set α)).real {x | p x} = ((S.filter p).card : ℝ) / S.card := by
  have e : (S:Set α) ∩ {x | p x} = (S.filter p:Set α) := by ext; simp
  rw [measureReal_def, uniformOn, cond_apply S.measurableSet, e,
    Measure.count_apply_finset, Measure.count_apply_finset,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; ring

/-- **Confidence radius for the actual uniform-subset law.** At confidence level $1-\delta$,
the probability that the sample mean exceeds the population mean by more than
$(b-a)\sqrt{\rho_n\log(1/\delta)/(2n)}$ is at most $\delta$. The radius vanishes when
all labels are sampled. Here $0<\delta<1$, $1\le n\le N$, and all population values lie
in $[a,b]$ with $a\le b$. Repeated values and a constant population are both allowed.

Source: Bardenet and Maillard,
[§2, Corollary 2.5 and (14), p. 10](https://arxiv.org/pdf/1309.4029v2#page=10),
for the fixed-size sample; Serfling (1974), Ann. Statist. 2, 39–48. -/
public theorem confidence [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (s : Finset ι) (c : ι → ℝ) {n : ℕ} (hn : 0 < n) (feasible : n ≤ s.card)
    {a b δ : ℝ} (ab : a ≤ b) (hc : ∀ i ∈ s, c i ∈ Set.Icc a b) (hδ : 0 < δ) (δ1 : δ < 1) :
    let radius := (b - a) * sqrt (correction s.card n * log (1 / δ) / (2 * n))
    (uniformOn (s.powersetCard n : Set (Finset ι))).real
      {t | radius < (∑ i ∈ t, c i) / (n : ℝ) - (∑ i ∈ s, c i) / s.card} ≤ δ := by
  classical
  let ρ := correction s.card n; let L := log (1 / δ); let ε := (b - a) * sqrt (ρ * L / (2 * n))
  let U := s.powersetCard n; let p (t : Finset ι) := ε < (∑ i ∈ t, c i) / (n : ℝ) - avg s c
  change (uniformOn (U:Set (Finset ι))).real {t | p t} ≤ δ
  rw [uniform_event, show U.card = s.card.choose n from card_powersetCard ..]
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have N : (0 : ℝ) < s.card := Nat.cast_pos.mpr (hn.trans_le feasible)
  have lpos : 0 < L := Real.log_pos ((one_lt_div hδ).mpr δ1)
  have impossible (none : ∀ t ∈ U, ¬p t) : ((U.filter p).card : ℝ) / s.card.choose n ≤ δ := by
    rw [filter_false_of_mem none]; simpa using hδ.le
  rcases ab.lt_or_eq with gap | rfl
  · by_cases all : n = s.card
    · apply impossible; intro t ht
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp ht
      have eq := eq_of_subset_of_card_le sub (by omega); subst t
      have ep : 0 ≤ ε := mul_nonneg (sub_nonneg.mpr gap.le) (sqrt_nonneg _)
      unfold p; rw [all]; exact not_lt.mpr (by simpa [avg] using ep)
    · have ρpos : 0 < ρ := by
        have h := corr_pos (m := s.card - n) (by omega) hn
        rwa [show s.card - n + n = s.card by omega] at h
      have ep : 0 < ε := mul_pos (sub_pos.mpr gap) (sqrt_pos.mpr (by positivity))
      have sub : U.filter p ⊆ U.filter (fun t ↦ n * ε ≤ dev s c n t) := by
        intro t ht; obtain ⟨ok, h⟩ := mem_filter.mp ht; apply mem_filter.mpr; refine ⟨ok, ?_⟩
        change ε < _ / (n : ℝ) - avg s c at h
        have g := (lt_div_iff₀ pos).mp ((lt_sub_iff_add_lt).mp h)
        unfold dev; linarith
      have h := upper_tail s c hn feasible gap hc ep; rw [ite_eq_right all] at h
      refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)).trans
        (h.trans_eq ?_)
      have sq := sq_sqrt (show 0 ≤ ρ * L / (2 * n) by positivity)
      have eq : -2 * n * ε ^ 2 / (ρ * (b - a) ^ 2) = -L := by
        unfold ε; rw [mul_pow, sq]; field_simp [(sub_pos.mpr gap).ne']
      change exp (-2 * n * ε ^ 2 / (ρ * (b - a) ^ 2)) = δ
      rw [eq, show -L = log δ by simp [L, one_div], exp_log hδ]
  · apply impossible; intro t ht; obtain ⟨sub, sz⟩ := mem_powersetCard.mp ht
    have values i (hi : i ∈ s) : c i = a := le_antisymm (hc i hi).2 (hc i hi).1
    have et : ∑ i ∈ t, c i = n * a := by
      rw [sum_congr rfl (fun i hi ↦ values i (sub hi)), sum_const, nsmul_eq_mul, sz]
    have es : ∑ i ∈ s, c i = s.card * a := by rw [sum_congr rfl values, sum_const, nsmul_eq_mul]
    unfold p ε avg; rw [et, es]; field_simp; simp

end Finset.Serfling
