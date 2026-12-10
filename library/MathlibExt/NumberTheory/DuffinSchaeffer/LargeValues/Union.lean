/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.ApproxSet
public import MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues.PairCount
public import MathlibExt.NumberTheory.DuffinSchaeffer.UnionBound

/-!
# Unions of the sets $\mathcal{A}_q$ with large values

A second-moment lower bound for $\lambda(\bigcup_{q \in F} \mathcal{A}_q(k))$ when
$1/2 \le k(q) \le q$ on $F$ and $\sum_{q \in F} k(q)\varphi(q)/q \ge 1$, the main step of the
large-values case of the Duffin–Schaeffer conjecture (D. Koukoulopoulos and J. Maynard, *On the
Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020), Lemma 5.2, after A. D. Pollington and
R. C. Vaughan, *The $k$-dimensional Duffin and Schaeffer conjecture*, Mathematika 37 (1990)).

## Main results

* `exists_volume_biUnion_approxSet_ge`: the uniform lower bound.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues

open MeasureTheory Set

/-- A closed ball of radius `ρ ≤ 1` centred in `[0, 1]` meets `[0, 1]` in measure at least `ρ`. -/
private lemma ofReal_le_volume_closedBall_inter_Icc {c ρ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) : ENNReal.ofReal ρ ≤ volume (Metric.closedBall c ρ ∩ Icc 0 1) := by
  rw [Real.closedBall_eq_Icc]
  by_cases h1 : c + ρ ≤ 1
  · calc ENNReal.ofReal ρ = volume (Icc c (c + ρ)) := by rw [Real.volume_Icc]; ring_nf
      _ ≤ _ := measure_mono (by
          intro x hx
          simp only [Set.mem_inter_iff, Set.mem_Icc] at hx ⊢
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hc.1, hc.2])
  · by_cases h2 : 0 ≤ c - ρ
    · calc ENNReal.ofReal ρ = volume (Icc (c - ρ) c) := by rw [Real.volume_Icc]; ring_nf
        _ ≤ _ := measure_mono (by
          intro x hx
          simp only [Set.mem_inter_iff, Set.mem_Icc] at hx ⊢
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hc.1, hc.2])
    · calc ENNReal.ofReal ρ ≤ volume (Icc (0 : ℝ) 1) := by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ _ := measure_mono (by
          intro x hx
          simp only [Set.mem_inter_iff, Set.mem_Icc] at hx ⊢
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hc.1, hc.2])

/-- Two closed balls meet in measure at most twice the smaller radius, and not at all when their
centres are farther apart than the sum of the radii. -/
private lemma volume_closedBall_inter_le {c c' ρ ρ' : ℝ} (s : Set ℝ) :
    volume (Metric.closedBall c ρ ∩ s ∩ (Metric.closedBall c' ρ' ∩ s)) ≤
      if |c - c'| ≤ ρ + ρ' then ENNReal.ofReal (2 * min ρ ρ') else 0 := by
  split_ifs with h
  · rcases le_total ρ ρ' with hle | hle
    · rw [min_eq_left hle]
      calc _ ≤ volume (Metric.closedBall c ρ) :=
            measure_mono (Set.inter_subset_left.trans Set.inter_subset_left)
        _ = _ := by rw [Real.volume_closedBall]
    · rw [min_eq_right hle]
      calc _ ≤ volume (Metric.closedBall c' ρ') :=
            measure_mono (Set.inter_subset_right.trans Set.inter_subset_left)
        _ = _ := by rw [Real.volume_closedBall]
  · push Not at h
    rw [nonpos_iff_eq_zero, ← measure_empty (μ := (volume : Measure ℝ))]
    congr 1
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx, -⟩, hx', -⟩
    rw [Metric.mem_closedBall, Real.dist_eq] at hx hx'
    have := abs_sub_le c x c'
    rw [abs_sub_comm c x] at this
    linarith

/-- **A uniform lower bound for unions of the sets $\mathcal{A}_q$ with large values.** There is
an absolute constant $c > 0$ such that for every $k : \mathbb{N} \to \mathbb{R}$ and every finite
set $F$ of integers $q \ge 2$ with $1/2 \le k(q) \le q$ and $\sum_{q \in F} k(q)\varphi(q)/q \ge 1$,
$\lambda(\bigcup_{q \in F} \mathcal{A}_q(k)) \ge c$. The proof applies the Chung–Erdős
inequality (`sq_sum_measure_le`) to the intervals of the sets $\mathcal{A}_q(k)$, bounding their
pairwise overlaps by `card_pairs_le`. -/
theorem exists_volume_biUnion_approxSet_ge : ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ → ℝ) (F : Finset ℕ),
    (∀ q ∈ F, 2 ≤ q ∧ 1 / 2 ≤ k q ∧ k q ≤ q) → 1 ≤ ∑ q ∈ F, k q * Nat.totient q / q →
      ENNReal.ofReal c ≤ volume (⋃ q ∈ F, approxSet k q) := by
  classical
  obtain ⟨C, hC0, hC⟩ := card_pairs_le
  refine ⟨1 / (2 + 4 * C), by positivity, ?_⟩
  intro k F hF hS
  set w : ℕ → ℝ := fun q ↦ k q * Nat.totient q / q with hw
  set S := ∑ q ∈ F, w q with hSdef
  set Cq : ℕ → Finset ℕ := fun q ↦ (Finset.range (q + 1)).filter (fun a ↦ Nat.Coprime a q)
    with hCq
  set I := F.sigma Cq with hI
  set E : (Σ _ : ℕ, ℕ) → Set ℝ := fun i ↦
    Metric.closedBall ((i.2 : ℝ) / i.1) (k i.1 / i.1) ∩ Icc 0 1 with hE
  have hEm : ∀ i, MeasurableSet (E i) := fun i ↦ measurableSet_closedBall.inter measurableSet_Icc
  have hq0 : ∀ q ∈ F, (0 : ℝ) < q := fun q hq ↦ by
    have := (hF q hq).1; exact_mod_cast (by omega : 0 < q)
  have hk0 : ∀ q ∈ F, 0 ≤ k q := fun q hq ↦ by linarith [(hF q hq).2.1]
  have hw0 : ∀ q ∈ F, 0 ≤ w q := fun q hq ↦ by
    have := hq0 q hq; have := hk0 q hq; simp only [hw]; positivity
  have hmemCq : ∀ q ∈ F, ∀ a ∈ Cq q, 1 ≤ a ∧ a < q := by
    intro q hq a ha
    have hq2 := (hF q hq).1
    simp only [hCq, Finset.mem_filter, Finset.mem_range] at ha
    refine ⟨Nat.one_le_iff_ne_zero.2 ?_, ?_⟩
    · rintro rfl; simp [Nat.coprime_zero_left] at ha; omega
    · rcases Nat.lt_or_ge a q with h | h
      · exact h
      · obtain rfl : a = q := by omega
        simp [Nat.coprime_self] at ha; omega
  have hcard : ∀ q ∈ F, (Cq q).card = Nat.totient q := by
    intro q hq
    have hq2 := (hF q hq).1
    rw [Nat.totient_eq_card_coprime]
    simp only [hCq]
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [show ¬ q.Coprime q by rw [Nat.coprime_self]; omega, ↓reduceIte]
    exact congrArg Finset.card (Finset.filter_congr fun a _ ↦ Nat.coprime_comm)
  -- (1) the balls lie in the union of the sets `𝒜_q`
  have hsub : (⋃ i ∈ I, E i) ⊆ ⋃ q ∈ F, approxSet k q := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨⟨q, a⟩, hi, hx⟩ := hx
    rw [hI, Finset.mem_sigma] at hi
    refine mem_biUnion hi.1 ⟨hx.2, ?_⟩
    simp only [mem_iUnion, exists_prop]
    exact ⟨a, hi.2, hx.1⟩
  -- (2) the first moment
  have hfirst : ENNReal.ofReal S ≤ ∑ i ∈ I, volume (E i) := by
    rw [hI, Finset.sum_sigma, hSdef, ENNReal.ofReal_sum_of_nonneg hw0]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq' := hq0 q hq
    calc ENNReal.ofReal (w q) = ∑ a ∈ Cq q, ENNReal.ofReal (k q / q) := by
          rw [Finset.sum_const, hcard q hq, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; simp only [hw]; ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          obtain ⟨ha1, ha2⟩ := hmemCq q hq a ha
          refine ofReal_le_volume_closedBall_inter_Icc ⟨by positivity, ?_⟩
            (div_nonneg (hk0 q hq) hq'.le) ?_
          · rw [div_le_one hq']; exact_mod_cast ha2.le
          · rw [div_le_one hq']; exact (hF q hq).2.2
  -- (3) the second moment
  have hsecond : ∑ i ∈ I, ∑ j ∈ I, volume (E i ∩ E j) ≤
      ENNReal.ofReal (2 * S + 4 * C * S ^ 2) := by
    set t : ℕ → ℕ → ℝ := fun q r ↦ (if q = r then 2 * w q else 0) + 4 * C * w q * w r with ht
    have ht0 : ∀ q ∈ F, ∀ r ∈ F, 0 ≤ t q r := fun q hq r hr ↦ by
      have := hw0 q hq; have := hw0 r hr; simp only [ht]; split_ifs <;> positivity
    have hpair : ∀ q ∈ F, ∀ r ∈ F, ∑ a ∈ Cq q, ∑ b ∈ Cq r, volume (E ⟨q, a⟩ ∩ E ⟨r, b⟩) ≤
        ENNReal.ofReal (t q r) := by
      intro q hq r hr
      have hq' := hq0 q hq
      have hr' := hq0 r hr
      set m := min (k q / q) (k r / r) with hm
      set P := ((Cq q) ×ˢ (Cq r)).filter
        (fun ab ↦ |(ab.1 : ℝ) / q - ab.2 / r| ≤ k q / q + k r / r) with hP
      calc ∑ a ∈ Cq q, ∑ b ∈ Cq r, volume (E ⟨q, a⟩ ∩ E ⟨r, b⟩)
          ≤ ∑ a ∈ Cq q, ∑ b ∈ Cq r, (if |(a : ℝ) / q - b / r| ≤ k q / q + k r / r then
              ENNReal.ofReal (2 * m) else 0) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
              volume_closedBall_inter_le (Set.Icc 0 1)
        _ = P.card * ENNReal.ofReal (2 * m) := by
            rw [← Finset.sum_product' (f := fun (a b : ℕ) ↦
              if |(a : ℝ) / q - b / r| ≤ k q / q + k r / r then ENNReal.ofReal (2 * m) else 0),
              ← Finset.sum_filter, Finset.sum_const,
              nsmul_eq_mul]
        _ = ENNReal.ofReal (P.card * (2 * m)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (t q r) := by
            apply ENNReal.ofReal_le_ofReal
            have hPsub : P ⊆ {ab ∈ Finset.range q ×ˢ Finset.range r | ab.1.Coprime q ∧
                ab.2.Coprime r ∧ |(ab.1 : ℝ) * r - ab.2 * q| ≤ k q * r + k r * q} := by
              intro ab hab
              simp only [hP, Finset.mem_filter, Finset.mem_product] at hab
              obtain ⟨⟨ha, hb⟩, hab⟩ := hab
              have ha' := hmemCq q hq _ ha
              have hb' := hmemCq r hr _ hb
              simp only [hCq, Finset.mem_filter] at ha hb
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              refine ⟨⟨ha'.2, hb'.2⟩, ha.2, hb.2, ?_⟩
              have e1 : (ab.1 : ℝ) * r - ab.2 * q = (ab.1 / q - ab.2 / r) * (q * r) := by
                field_simp
              have e2 : k q * r + k r * q = (k q / q + k r / r) * (q * r) := by field_simp
              rw [e1, e2, abs_mul, abs_of_pos (mul_pos hq' hr')]
              exact mul_le_mul_of_nonneg_right hab (mul_pos hq' hr').le
            have hcnt := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hPsub)
            have hmain := hC q r (by exact_mod_cast hq') (by exact_mod_cast hr') (k q) (k r)
              (hF q hq).2.1 (hF r hr).2.1
            have hm0 : 0 ≤ m := le_min (div_nonneg (hk0 q hq) hq'.le) (div_nonneg (hk0 r hr) hr'.le)
            have hm1 : m ≤ k q / q := min_le_left _ _
            have hm2 : m ≤ k r / r := min_le_right _ _
            have hYm : (k q * r + k r * q) * m ≤ 2 * (k q * k r) := by
              have h1 : k q * r * m ≤ k q * r * (k r / r) :=
                mul_le_mul_of_nonneg_left hm2 (by have := hk0 q hq; positivity)
              have h2 : k r * q * m ≤ k r * q * (k q / q) :=
                mul_le_mul_of_nonneg_left hm1 (by have := hk0 r hr; positivity)
              have e1 : k q * r * (k r / r) = k q * k r := by field_simp
              have e2 : k r * q * (k q / q) = k q * k r := by field_simp
              nlinarith
            have hφq : (0 : ℝ) ≤ Nat.totient q / q := by positivity
            have hφr : (0 : ℝ) ≤ Nat.totient r / r := by positivity
            calc (P.card : ℝ) * (2 * m)
                ≤ ((if q = r then (Nat.totient q : ℝ) else 0) + C * (k q * r + k r * q) *
                    (Nat.totient q / q) * (Nat.totient r / r)) * (2 * m) := by
                  gcongr; exact hcnt.trans hmain
              _ = (if q = r then (Nat.totient q : ℝ) else 0) * (2 * m) +
                    2 * C * (Nat.totient q / q) * (Nat.totient r / r) *
                      ((k q * r + k r * q) * m) := by ring
              _ ≤ (if q = r then 2 * w q else 0) +
                    2 * C * (Nat.totient q / q) * (Nat.totient r / r) * (2 * (k q * k r)) := by
                  gcongr
                  split_ifs
                  · simp only [hw]
                    have : (Nat.totient q : ℝ) * (2 * m) ≤ Nat.totient q * (2 * (k q / q)) := by
                      gcongr
                    calc (Nat.totient q : ℝ) * (2 * m) ≤ Nat.totient q * (2 * (k q / q)) := this
                      _ = 2 * (k q * Nat.totient q / q) := by ring
                  · simp
              _ = t q r := by simp only [ht, hw]; ring
    calc ∑ i ∈ I, ∑ j ∈ I, volume (E i ∩ E j)
        = ∑ q ∈ F, ∑ r ∈ F, ∑ a ∈ Cq q, ∑ b ∈ Cq r, volume (E ⟨q, a⟩ ∩ E ⟨r, b⟩) := by
          rw [hI, Finset.sum_sigma]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp_rw [Finset.sum_sigma]
          exact Finset.sum_comm
      _ ≤ ∑ q ∈ F, ∑ r ∈ F, ENNReal.ofReal (t q r) :=
          Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦ hpair q hq r hr
      _ = ENNReal.ofReal (∑ q ∈ F, ∑ r ∈ F, t q r) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun q hq ↦ Finset.sum_nonneg fun r hr ↦ ht0 q hq r hr]
          exact Finset.sum_congr rfl fun q hq ↦
            (ENNReal.ofReal_sum_of_nonneg fun r hr ↦ ht0 q hq r hr).symm
      _ = ENNReal.ofReal (2 * S + 4 * C * S ^ 2) := by
          have hdiag : ∑ q ∈ F, ∑ r ∈ F, (if q = r then 2 * w q else 0) = 2 * S := by
            rw [hSdef, Finset.mul_sum]
            exact Finset.sum_congr rfl fun q hq ↦ by rw [Finset.sum_ite_eq]; simp [hq]
          have hoff : ∑ q ∈ F, ∑ r ∈ F, 4 * C * w q * w r = 4 * C * S ^ 2 := by
            rw [hSdef, sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
          congr 1
          simp only [ht, Finset.sum_add_distrib]
          rw [hdiag, hoff]
  -- (4) Chung–Erdős
  have hCE := sq_sum_measure_le volume I E hEm
  have hB : (0 : ℝ) < 2 * S + 4 * C * S ^ 2 := by nlinarith
  have hc : 1 / (2 + 4 * C) * (2 * S + 4 * C * S ^ 2) ≤ S ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have key : ENNReal.ofReal (1 / (2 + 4 * C)) * ENNReal.ofReal (2 * S + 4 * C * S ^ 2) ≤
      volume (⋃ q ∈ F, approxSet k q) * ENNReal.ofReal (2 * S + 4 * C * S ^ 2) := by
    calc _ = ENNReal.ofReal (1 / (2 + 4 * C) * (2 * S + 4 * C * S ^ 2)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (S ^ 2) := ENNReal.ofReal_le_ofReal hc
      _ = ENNReal.ofReal S ^ 2 := by rw [ENNReal.ofReal_pow (by linarith)]
      _ ≤ (∑ i ∈ I, volume (E i)) ^ 2 := by gcongr
      _ ≤ volume (⋃ i ∈ I, E i) * ∑ i ∈ I, ∑ j ∈ I, volume (E i ∩ E j) := hCE
      _ ≤ _ := by gcongr
  exact (ENNReal.mul_le_mul_iff_left (by simpa using hB) ENNReal.ofReal_ne_top).1 key

end MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues
