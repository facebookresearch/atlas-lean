/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Algebra.Order.Floor.Semifield
import MathlibExt.NumberTheory.ArithmeticFunction.MultiplicativeSummable
import MathlibExt.NumberTheory.ArithmeticFunction.WintnerMeanValue
import MathlibExt.NumberTheory.PrimeCounting.PrimePrimeRatio

/-!
# Mean values of multiplicative sign functions (Erdős Problem 239)

Erdős Problem 239: let `f : ℕ → {-1, 1}` be multiplicative. Does `lim_{N → ∞} (1/N) ∑_{n ≤ N} f(n)`
always exist? `multiplicativeSignMeanConverges_holds` proves that it does.

Source: T. F. Bloom, Erdős Problems, Problem #239, https://www.erdosproblems.com/239 (status PROVED
(LEAN)). UnsolvedMath record UM-30006787 (`EP-239`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Multiplicative means `f(1) = 1` and `f(mn) = f(m) f(n)` for coprime `m, n`; the values on `n ≥ 1`
are `±1` and `f(0)` is unused. Compared with the formal-conjectures statement
`ErdosProblems/239.lean` (equivalent; no code imported).

Proof: if the means do not tend to `0`, an ultrafilter limit along a subsequence where they stay
away from `0` and a Bessel-type inequality show that the prime cost `∑_p (1 - f(p)) / p` is
finite; Wintner's mean value theorem applied to `μ * f` then gives convergence.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MultiplicativeSignMeanValueErdosProblem239Wanted

open Filter Topology

/-- Erdős Problem 239: for every multiplicative `f : ℕ → {-1, 1}` the mean
`(1/N) ∑_{n ≤ N} f(n)` converges as `N → ∞`. -/
def multiplicativeSignMeanConverges : Prop :=
  ∀ f : ℕ → ℝ, f 1 = 1 → (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
    (∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1) →
    ∃ L : ℝ, Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f n) / N) atTop (𝓝 L)

section Helpers

open Finset MetaMathlibExt
noncomputable section

private def avg (g : ℕ → ℝ) (N : ℕ) := (∑ n ∈ Icc 1 N, g n) / N

private lemma avg_bound {g : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n, 1 ≤ n → |g n| ≤ C) (N : ℕ) : |avg g N| ≤ C := by
  by_cases hn : N = 0
  · simpa [avg, hn]
  rw [avg, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n hn' =>
    h n (mem_Icc.mp hn').1).trans (by simp [Nat.card_Icc, mul_comm]))

private lemma bounded_limit (u : Ultrafilter ℕ) {g : ℕ → ℝ} {C : ℝ}
    (h : ∀ n, |g n| ≤ C) : Tendsto g u (𝓝 (limUnder u g)) := by
  have hm : map g (u : Filter ℕ) ≤ 𝓟 (Set.Icc (-C) C) :=
    le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n => abs_le.mp (h n)))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_mapClusterPt hm
  have hcl : ClusterPt x (map g (u : Filter ℕ)) := hx
  rw [← Ultrafilter.coe_map] at hcl
  have ht := Ultrafilter.clusterPt_iff.mp hcl
  rw [Ultrafilter.coe_map] at ht
  exact tendsto_nhds_limUnder ⟨x, ht⟩

private def ind (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private lemma multiples (g : ℕ → ℝ) {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ind p n * g n) = ∑ m ∈ Icc 1 (N / p), g (p * m) := by
  simp only [ind, ite_mul, one_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij' (fun m _ => p * m) (fun n _ => n / p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨h, h'⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp h'⟩, dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨h, hd⟩ := mem_filter.mp hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hp, Nat.div_le_div_right h₂⟩
  · exact fun m _ => Nat.mul_div_cancel_left m hp
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2

private lemma ratio (p : ℕ) :
    Tendsto (fun N : ℕ => ((N / p : ℕ) : ℝ) / N) atTop (𝓝 (1 / (p : ℝ))) := by
  simpa only [Function.comp_def, one_div_mul_eq_div, Nat.floor_div_eq_div] using
    (tendsto_nat_floor_mul_div_atTop (a := 1 / (p : ℝ)) (by positivity)).comp
      tendsto_natCast_atTop_atTop

private lemma density {p : ℕ} (hp : 0 < p) :
    Tendsto (avg (ind p)) atTop (𝓝 (1 / (p : ℝ))) := by
  refine (ratio p).congr fun N => ?_
  simpa [avg, Nat.card_Icc] using congrArg (fun x : ℝ => x / N)
    (multiples (fun _ => 1) hp N).symm

private def X (p n : ℕ) : ℝ := p * ind p n - 1

private lemma orth {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Tendsto (avg fun n => X p n * X q n) atTop
      (𝓝 (if p = q then (p : ℝ) - 1 else 0)) := by
  let r := if p = q then p else p * q
  have hr : 0 < r := by unfold r; split <;> first | exact hp.pos | exact Nat.mul_pos hp.pos hq.pos
  have hi (n : ℕ) : ind p n * ind q n = ind r n := by
    by_cases he : p = q
    · subst q; simp [ind, r]
    have hc := hp.coprime_iff_not_dvd.mpr (fun h => he ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
    have e : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [ind, r, ite_eq_right he, e]
    by_cases a : p ∣ n <;> by_cases b : q ∣ n <;> simp [a, b]
  have ht := ((((density hr).const_mul ((p : ℝ) * q)).sub
    ((density hp.pos).const_mul (p : ℝ))).sub ((density hq.pos).const_mul (q : ℝ))).add
      (density Nat.one_pos)
  have h₁ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h₂ : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  convert ht using 1
  · funext N
    simp only [avg, ← mul_div_assoc, ← sub_div, ← add_div, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [← hi, show ind 1 n = 1 by simp [ind]]
    unfold X
    ring
  · by_cases he : p = q
    · subst q; simp [r, h₁]
    · simp [r, he, h₁, h₂]; field_simp; ring

variable {f : ℕ → ℝ} (hs : ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1)
  (hm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)

include hs in
private lemma unit_abs (n : ℕ) (hn : 1 ≤ n) : |f n| = 1 := by
  rcases hs n hn with h | h <;> simp [h]

private def corr (u : Ultrafilter ℕ) (f : ℕ → ℝ) (p : ℕ) :=
  limUnder u (avg fun n => f n * X p n)

include hs in
private lemma corr_limit (u : Ultrafilter ℕ) (p : ℕ) :
    Tendsto (avg fun n => f n * X p n) u (𝓝 (corr u f p)) := by
  apply bounded_limit u (C := (p : ℝ) + 1)
  apply avg_bound (by positivity)
  intro n hn
  rw [abs_mul, unit_abs hs n hn, one_mul]
  unfold X ind
  split
  · rw [mul_one, abs_le]; constructor <;> linarith
  · simp

private lemma avg_lin (s : Finset ℕ) (a : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ p ∈ s, a p * avg (g p) N) = avg (fun n => ∑ p ∈ s, a p * g p n) N := by
  simp only [avg, ← mul_div_assoc, mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

include hs in
private lemma bessel (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Prime p) :
    ∑ p ∈ s, corr u f p ^ 2 / p ≤ 1 := by
  let a (p : ℕ) := corr u f p / p
  let Y (n : ℕ) := ∑ p ∈ s, a p * X p n
  have h₁ : Tendsto (avg fun n => f n * Y n) u (𝓝 (∑ p ∈ s, a p * corr u f p)) := by
    refine (tendsto_finsetSum s (fun p _ => (corr_limit hs u p).const_mul (a p))).congr
      fun N => ?_
    rw [avg_lin]
    simp only [Y, mul_sum, mul_left_comm]
  have h₂ : Tendsto (avg fun n => Y n * Y n) u
      (𝓝 (∑ p ∈ s, a p * (a p * (p - 1 : ℝ)))) := by
    have ht := tendsto_finsetSum s (fun p hp =>
      (tendsto_finsetSum s (fun q hq =>
        ((orth (h p hp) (h q hq)).mono_left hu).const_mul (a q))).const_mul (a p))
    simp only [mul_ite, mul_zero, sum_ite_eq] at ht
    convert ht using 2
    · simp_rw [avg_lin]
      simp only [Y, mul_sum, mul_assoc, mul_left_comm, mul_comm]
    · apply sum_congr rfl
      intro p hp
      simp [hp]
  have hi := le_of_tendsto_of_tendsto ((h₁.const_mul 2).sub h₂)
    ((density Nat.one_pos).mono_left hu) (Eventually.of_forall fun N => by
      simp only [avg, ← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro n hn
      rw [show ind 1 n = 1 by simp [ind]]
      rcases hs n (mem_Icc.mp hn).1 with e | e <;> rw [e] <;> nlinarith [sq_nonneg (Y n - 1),
        sq_nonneg (Y n + 1)])
  rw [Nat.cast_one, div_one, mul_sum, ← sum_sub_distrib] at hi
  refine le_trans (sum_le_sum fun p hp => ?_) hi
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (h p hp).pos
  dsimp [a]
  field_simp
  nlinarith [sq_nonneg (corr u f p)]

private abbrev P := Nat.nth Nat.Prime

private lemma pinj : Function.Injective P :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

private lemma ptop : Tendsto P atTop atTop :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

private lemma scale {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => (P (k * n) : ℝ) / (k * (P n : ℝ))) atTop (𝓝 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht : Tendsto (fun n => k * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have hlog : Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log ↑(k * n))
      (fun n : ℕ => Real.log n) := by
    have h := (Asymptotics.isLittleO_const_left.mpr
      (Or.inr (tendsto_norm_atTop_atTop.comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))) :
        Real.log k = 0 ∨ _))
    refine (Asymptotics.IsEquivalent.refl.add_isLittleO h).congr_left ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, Pi.add_apply, Nat.cast_mul,
      Real.log_mul hk'.ne' (by positivity : (n : ℝ) ≠ 0),
      add_comm]
  have he : Asymptotics.IsEquivalent atTop (fun n => (P (k * n) : ℝ))
      (fun n => (k : ℝ) * P n) := by
    refine (nth_prime_isEquivalent_mul_log.comp_tendsto ht).trans ?_
    have h := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (k : ℝ) * n)).mul hlog
    refine (h.congr_left ?_).trans ?_
    · filter_upwards with n
      simp
    · simpa only [Pi.mul_def, mul_assoc] using
        (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ => (k : ℝ))).mul
          nth_prime_isEquivalent_mul_log.symm
  exact (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n =>
    mul_ne_zero hk'.ne' (Nat.cast_ne_zero.mpr (Nat.prime_nth_prime n).ne_zero))).mp he

-- Ignore sets of indices whose primes have summable reciprocals.
private def large : Filter ℕ where
  sets := {s | ∃ g : ℕ → ℝ, Summable g ∧ (∀ n, 0 ≤ g n) ∧
    ∀ᶠ n in atTop, n ∉ s → 1 / (P n : ℝ) ≤ g n}
  univ_sets := ⟨fun _ => 0, summable_zero, fun _ => le_rfl, by simp⟩
  sets_of_superset := by
    rintro s t ⟨g, hg, h, he⟩ hst
    exact ⟨g, hg, h, he.mono fun _ hn ht => hn (mt (@hst _) ht)⟩
  inter_sets := by
    rintro s t ⟨g, hg, h, he⟩ ⟨j, hj, hj', he'⟩
    refine ⟨_, hg.add hj, fun n => add_nonneg (h n) (hj' n), ?_⟩
    filter_upwards [he, he'] with n hn hn' hnt
    by_cases hs : n ∈ s
    · exact le_add_of_nonneg_of_le (h n) (hn' fun ht => hnt ⟨hs, ht⟩)
    · exact le_add_of_le_of_nonneg (hn hs) (hj' n)

private lemma large_top : large ≤ atTop := by
  intro s hs
  exact ⟨fun _ => 0, summable_zero, fun _ => le_rfl,
    (show ∀ᶠ n in atTop, n ∈ s from hs).mono fun _ h hn => (hn h).elim⟩

private lemma large_ne : large.NeBot := by
  refine neBot_iff.mpr fun he => ?_
  have h : ∅ ∈ large := by rw [he]; simp
  obtain ⟨g, hg, _, hle⟩ := h
  have hsum : Summable fun n => 1 / (P n : ℝ) :=
    hg.of_norm_bounded_eventually_nat (by
      filter_upwards [hle] with n h
      simpa using h (Set.notMem_empty _))
  apply Nat.Primes.not_summable_one_div
  let e : ℕ ≃ Nat.Primes := Equiv.ofBijective (fun n => ⟨P n, Nat.prime_nth_prime n⟩)
    ⟨fun _ _ h => pinj (congrArg Subtype.val h),
      fun p => ⟨Nat.count Nat.Prime p, Subtype.ext (Nat.nth_count p.property)⟩⟩
  exact e.summable_iff.mp hsum

include hs in
private lemma corr_zero (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => corr u f (P (k * n))) large (𝓝 0) := by
  let q (n : ℕ) := P (k * n)
  have hq : Function.Injective q := pinj.comp (mul_right_injective₀ hk.ne')
  have hsum : Summable fun n => corr u f (q n) ^ 2 / q n := by
    apply summable_of_sum_le (fun _ => by positivity) (c := 1)
    intro s
    have h := bessel hs u hu (s.image q) (by
      intro p hp
      obtain ⟨n, _, rfl⟩ := mem_image.mp hp
      exact Nat.prime_nth_prime _)
    rwa [sum_image hq.injOn] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine ⟨_, hsum.mul_left (2 * k / ε ^ 2 : ℝ), fun n => by positivity, ?_⟩
  filter_upwards [(scale hk).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with n hn hbad
  change ¬dist (corr u f (q n)) 0 < ε at hbad
  rw [Real.dist_eq, sub_zero, not_lt] at hbad
  have hp : (0 : ℝ) < P n := Nat.cast_pos.mpr (Nat.prime_nth_prime n).pos
  have hq' : (0 : ℝ) < q n := Nat.cast_pos.mpr (Nat.prime_nth_prime _).pos
  have hl : (q n : ℝ) < 2 * (k * (P n : ℝ)) := (div_lt_iff₀ (by positivity)).mp hn
  have he := pow_le_pow_left₀ hε.le hbad 2
  rw [sq_abs] at he
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * (k * (P n : ℝ))),
    mul_le_mul_of_nonneg_right hl.le (sq_nonneg ε)]

private def M (u : Ultrafilter ℕ) (f : ℕ → ℝ) (d : ℕ) :=
  limUnder u (fun n => avg f (n / d))


include hs in
private lemma Mlim (u : Ultrafilter ℕ) (d : ℕ) : Tendsto (fun n => avg f (n / d)) u (𝓝 (M u f d)) :=
  bounded_limit u fun _ => avg_bound zero_le_one (fun n hn => (unit_abs hs n hn).le) _

include hs in
private lemma partial_lim (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N => (∑ n ∈ Icc 1 (N / d), f n) / (N : ℝ)) u (𝓝 (M u f d / d)) := by
  have ht := (Mlim hs u d).mul ((ratio d).mono_left hu)
  rw [mul_one_div] at ht
  refine ht.congr' ?_
  filter_upwards [hu (eventually_ge_atTop d)] with N hN
  have hn : (0 : ℝ) < ↑(N / d) := Nat.cast_pos.mpr (Nat.div_pos hN hd)
  rw [avg, ← mul_div_assoc, div_mul_cancel₀ _ hn.ne']

include hs in
private lemma sum_diff (m n : ℕ) :
    |(∑ i ∈ Icc 1 m, f i) - ∑ i ∈ Icc 1 n, f i| ≤ |(m : ℝ) - n| := by
  wlog h : n ≤ m generalizing m n
  · rw [abs_sub_comm, abs_sub_comm (m : ℝ)]
    exact this n m (le_of_not_ge h)
  have hsub : Icc 1 n ⊆ Icc 1 m := Icc_subset_Icc_right h
  rw [← sum_sdiff_eq_sub hsub, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_congr rfl (fun i hi => unit_abs hs i (mem_Icc.mp (mem_sdiff.mp hi).1).1)]
  simp [card_sdiff_of_subset hsub, Nat.card_Icc, Nat.cast_sub h]

include hs in
private lemma close_M (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    |M u f d - M u f e| ≤ 2 * |(d : ℝ) / e - 1| := by
  have hh := le_of_tendsto_of_tendsto
    (((partial_lim hs u hu hd).sub (partial_lim hs u hu he)).abs)
    ((((ratio d).sub (ratio e)).abs).mono_left hu) (Eventually.of_forall fun N => by
      dsimp only
      rw [← sub_div, ← sub_div, abs_div, abs_div]
      exact div_le_div_of_nonneg_right (sum_diff hs _ _) (abs_nonneg _))
  have hb : |M u f e| ≤ 1 := le_of_tendsto' (Mlim hs u e).abs
    fun _ => avg_bound zero_le_one (fun n hn => (unit_abs hs n hn).le) _
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d)
  rw [← Nat.abs_cast d, ← abs_mul, ← abs_mul, Nat.abs_cast, mul_sub, mul_sub,
    mul_div_cancel₀ _ hd', mul_one_div, div_self hd', mul_one_div, abs_sub_comm (1 : ℝ)] at h
  calc
    _ = |(M u f d - d * (M u f e / e)) + ((d : ℝ) / e - 1) * M u f e| := by
      congr 1; ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, two_mul]
      exact add_le_add h (mul_le_of_le_one_right (abs_nonneg _) hb)

private def down (u : Ultrafilter ℕ) (d : ℕ) := u.map fun n => n / d

private lemma down_top (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {d : ℕ} (hd : 0 < d) : (down u d : Filter ℕ) ≤ atTop := by
  rw [down, Ultrafilter.coe_map]
  exact (Nat.tendsto_div_const_atTop hd.ne').mono_left hu

include hs hm in
private lemma corr_approx (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {d p : ℕ} (hd : 0 < d) (hp : p.Prime) :
    |corr (down u d) f p + M u f d - f p * M u f (d * p)| ≤ 2 / (p : ℝ) := by
  have ht : Tendsto (fun N => avg (fun n => f n * X p n) (N / d)) u
      (𝓝 (corr (down u d) f p)) := by
    have h := corr_limit hs (down u d) p
    rw [down, Ultrafilter.coe_map, tendsto_map'_iff] at h
    exact h
  have hr := (ratio p).comp (show Tendsto (fun N => N / d) u atTop from down_top u hu hd)
  have hpp := hp.pos
  have hden := hr.mul (Mlim hs u (d * p))
  have hlim := ((ht.add (Mlim hs u d)).sub (hden.const_mul ((p : ℝ) * f p))).abs
  have hb := ((density hp.pos).comp (show Tendsto (fun N => N / (d * p)) u atTop from
    down_top u hu (Nat.mul_pos hd hpp))).mul hr
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [show (p : ℝ) * f p * (1 / p * M u f (d * p)) = f p * M u f (d * p) by field_simp]
    at hlim
  have hb' := hb.const_mul (2 * (p : ℝ))
  rw [show 2 * (p : ℝ) * (1 / p * (1 / p)) = 2 / p by field_simp] at hb'
  refine le_of_tendsto_of_tendsto hlim hb' ?_
  filter_upwards [hu (eventually_ge_atTop (d * p))] with N hN
  let m := N / d
  have hm' : (0 : ℝ) < ↑(m / p) := Nat.cast_pos.mpr (by
    unfold m; rw [Nat.div_div_eq_div_mul]; exact Nat.div_pos hN (by positivity))
  simp only [Function.comp_apply, ← Nat.div_div_eq_div_mul, avg]
  rw [show N / d = m from rfl]
  have e (a : ℝ) : ↑(m / p) / (m : ℝ) * (a / ↑(m / p)) = a / m := by field_simp
  rw [e, mul_comm _ (↑(m / p) / (m : ℝ)), e]
  simp only [X, mul_sub, mul_one, sum_sub_distrib, sub_div, sub_add_cancel,
    show ∀ n, f n * (p * ind p n) = (p : ℝ) * (ind p n * f n) from fun n => by ring,
    ← mul_sum, multiples f hp.pos]
  simp only [← mul_div_assoc, ← sub_div, mul_assoc, mul_sum, ← sum_sub_distrib,
    abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' := (mem_Icc.mp hi).1
  by_cases h : p ∣ i
  · simp only [ind, ite_eq_left h, mul_one]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, Nat.abs_cast, unit_abs hs _ (Nat.mul_pos hp.pos hi'),
      unit_abs hs _ hp.one_le, unit_abs hs _ hi']
    linarith
  · simp [ind, h, hm p i (hp.coprime_iff_not_dvd.mpr h)]

include hs hm in
private lemma dilate (u v : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (hv : (v : Filter ℕ) ≤ large) {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {a : ℝ} (ha : Tendsto (fun n => f (P (k * n))) v (𝓝 a)) :
    Tendsto (fun n => M u f (d * P (k * n))) v (𝓝 (a * M u f d)) := by
  let q (n : ℕ) := P (k * n)
  have ht : Tendsto q v atTop := (ptop.comp (tendsto_atTop_mono
    (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id)).mono_left (hv.trans large_top)
  have hc := (corr_zero hs (down u d) (down_top u hu hd) hk).mono_left hv
  have he : Tendsto (fun n => corr (down u d) f (q n) + M u f d -
      f (q n) * M u f (d * q n)) v (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      corr_approx hs hm u hu hd (Nat.prime_nth_prime (k * n)))
      ((tendsto_natCast_atTop_atTop.comp ht).const_div_atTop 2)
  have h := ha.mul ((hc.add_const (M u f d)).sub he)
  rw [zero_add, sub_zero] at h
  refine h.congr fun n => ?_
  change f (q n) * (_ - (_ - f (q n) * _)) = _
  rw [sub_sub_cancel]
  rcases hs (q n) (Nat.prime_nth_prime _).one_le with h | h <;> simp [h, q]

include hs hm in
private lemma scale_sign (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {k : ℕ} (hk : 0 < k) :
    ∃ a b : ℝ, |a| = 1 ∧ |b| = 1 ∧
      ∀ d : ℕ, 0 < d → a * M u f d = b * M u f (d * k) := by
  have := large_ne
  let v := Ultrafilter.of large
  have hv : (v : Filter ℕ) ≤ large := Ultrafilter.of_le _
  have h (j : ℕ) : ∃ a : ℝ, |a| = 1 ∧ Tendsto (fun n => f (P (j * n))) v (𝓝 a) := by
    have ht := bounded_limit v (g := fun n => f (P (j * n))) (C := 1)
      (fun n => (unit_abs hs _ (Nat.prime_nth_prime _).one_le).le)
    exact ⟨_, tendsto_nhds_unique ht.abs (tendsto_const_nhds.congr fun n =>
      (unit_abs hs _ (Nat.prime_nth_prime _).one_le).symm), ht⟩
  obtain ⟨a, ha, hat⟩ := h k
  obtain ⟨b, hb, hbt⟩ := h 1
  refine ⟨a, b, ha, hb, fun d hd => ?_⟩
  have ht := (dilate hs hm u v hu hv hd hk hat).sub
    (dilate hs hm u v hu hv (Nat.mul_pos hd hk) Nat.one_pos hbt)
  have hz := (((scale hk).mono_left (hv.trans large_top)).sub_const 1).abs.const_mul 2
  rw [sub_self, abs_zero, mul_zero] at hz
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ht ((tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hz))
  simp only [Function.comp_apply, one_mul]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  simpa only [Nat.cast_mul, mul_assoc, mul_div_mul_left _ _ hd'] using
    close_M hs u hu (Nat.mul_pos hd (Nat.prime_nth_prime (k * n)).pos)
      (Nat.mul_pos (Nat.mul_pos hd hk) (Nat.prime_nth_prime n).pos)

include hs hm in
private lemma constant_M (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (hn : M u f 1 ≠ 0) {k : ℕ} (hk : 0 < k) : M u f k = M u f 1 := by
  have habs (j : ℕ) (hj : 0 < j) : |M u f j| = |M u f 1| := by
    obtain ⟨a, b, ha, hb, h⟩ := scale_sign hs hm u hu hj
    simpa [abs_mul, ha, hb] using congrArg abs (h 1 Nat.one_pos).symm
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / |M u f 1|)
  have hd' : 0 < d := Nat.cast_pos.mp (lt_trans (by positivity) hd)
  have he (j : ℕ) (hj : d ≤ j) : M u f j = M u f d := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [← ih]
      have hj' := hd'.trans_le hj
      rcases abs_eq_abs.mp ((habs _ (Nat.succ_pos j)).trans
        (habs j hj').symm) with h | h
      · exact h
      have hc := close_M hs u hu (Nat.succ_pos j) hj'
      have hjr : (0 : ℝ) < j := by positivity
      rw [h, show -M u f j - M u f j = -(2 * M u f j) by ring, abs_neg,
        abs_mul, habs _ hj', Nat.cast_succ, add_div, div_self hjr.ne', add_sub_cancel_left,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / j)] at hc
      have hl := (div_lt_iff₀ (abs_pos.mpr hn)).mp (hd.trans_le (Nat.cast_le.mpr hj))
      have hl' := (div_lt_iff₀ hjr).mpr (by rwa [mul_comm] : (1 : ℝ) < |M u f 1| * j)
      norm_num at hc hl'
      linarith
  obtain ⟨a, b, ha, _, h⟩ := scale_sign hs hm u hu hk
  have heq := h d hd'
  rw [he _ (Nat.le_mul_of_pos_right d hk)] at heq
  have hne : M u f d ≠ 0 := abs_pos.mp (by rw [habs d hd']; exact abs_pos.mpr hn)
  have hab := mul_right_cancel₀ hne heq
  have h1 := h 1 Nat.one_pos
  rw [one_mul, ← hab] at h1
  exact (mul_left_cancel₀ (abs_pos.mp (by rw [ha]; norm_num)) h1).symm

private def cost (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p.Prime then |f p - 1| / p else 0

include hs hm in
private lemma cost_sum (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (hn : M u f 1 ≠ 0) : Summable (cost f) := by
  let c := corr (down u 1) f
  have hsum : Summable (fun p : ℕ => if p.Prime then c p ^ 2 / p else (0 : ℝ)) := by
    apply summable_of_sum_le (fun p => by split <;> positivity) (c := 1)
    intro s
    rw [← sum_filter]
    exact bessel hs _ (down_top u hu Nat.one_pos) _ fun _ hp => (mem_filter.mp hp).2
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 2).eventually
    (gt_mem_nhds (abs_pos.mpr hn))
  apply (hsum.mul_left (2 / M u f 1 ^ 2)).of_norm_bounded_eventually_nat
  filter_upwards [ht] with p hp
  unfold cost
  rw [Real.norm_eq_abs]
  by_cases h : p.Prime
  · rw [ite_eq_left h, ite_eq_left h, abs_of_nonneg (by positivity)]
    rcases hs p h.one_le with he | he
    · rw [he, sub_self, abs_zero, zero_div]; positivity
    have hh := corr_approx hs hm u hu Nat.one_pos h
    rw [one_mul, constant_M hs hm u hu hn h.pos, he, neg_one_mul, sub_neg_eq_add] at hh
    have hb : |M u f 1| ≤ |c p| := by
      change 2 / (p : ℝ) < |M u f 1| at hp
      change |c p + _ + _| ≤ _ at hh
      have htri := abs_sub (c p + M u f 1 + M u f 1) (c p)
      rw [show c p + M u f 1 + M u f 1 - c p = 2 * M u f 1 by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have hp' := h.pos
    have hsq := sq_le_sq.mpr hb
    rw [he, show |(-1 : ℝ) - 1| = 2 by norm_num]
    field_simp
    exact (one_le_div (by positivity)).mpr hsq
  · simp [h]

include hs hm in
private lemma cost_of_failure (ht : ¬ Tendsto (avg f) atTop (𝓝 0)) :
    Summable (cost f) := by
  rw [Metric.tendsto_nhds] at ht
  push Not at ht
  obtain ⟨ε, hε, he⟩ := ht
  let l := atTop ⊓ 𝓟 {n | ε ≤ dist (avg f n) 0}
  have hl : l.NeBot := frequently_iff_neBot.mp he
  let u := Ultrafilter.of l
  have hu : (u : Filter ℕ) ≤ l := Ultrafilter.of_le _
  refine cost_sum hs hm u (hu.trans inf_le_left) ?_
  have hb : ε ≤ |M u f 1| := ge_of_tendsto (Mlim hs u 1).abs (by
    filter_upwards [show {n | ε ≤ dist (avg f n) 0} ∈ (u : Filter ℕ) from
      le_principal_iff.mp (hu.trans inf_le_right)] with n hn
    simpa [Real.dist_eq] using hn)
  exact abs_pos.mp (hε.trans_le hb)

open ArithmeticFunction

private lemma diff_pow (F : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((↑moebius : ArithmeticFunction ℂ) * F) (p ^ (k + 1)) =
      F (p ^ (k + 1)) - F (p ^ k) := by
  let G := (↑moebius : ArithmeticFunction ℂ) * F
  have h (j : ℕ) : F (p ^ j) = ∑ i ∈ range (j + 1), G (p ^ i) := by
    have hz : (↑zeta : ArithmeticFunction ℂ) * G = F := by
      rw [show G = _ * F from rfl, ← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
    have he : ((↑zeta : ArithmeticFunction ℂ) * G) (p ^ j) = F (p ^ j) := by rw [hz]
    rw [coe_zeta_mul_apply, Nat.divisors_prime_pow hp, sum_map] at he
    exact he.symm
  rw [h (k + 1), h k, sum_range_succ, add_sub_cancel_left]

private lemma weight_sum (G : ArithmeticFunction ℂ) (hg : G.IsMultiplicative)
    (hc : Summable (cost f))
    (hp : ∀ p : ℕ, p.Prime → ‖G p‖ = |f p - 1|)
    (hb : ∀ p k : ℕ, Nat.Prime p → ‖G (p ^ (k + 1))‖ ≤ 2) :
    Summable (fun n : ℕ => ‖G n‖ / (n : ℝ)) := by
  let H : ArithmeticFunction ℂ := ⟨fun n => G n / (n : ℂ), by simp⟩
  have hH : H.IsMultiplicative := by
    refine ⟨by simp [H, hg.1], fun {m n} h => ?_⟩
    simp [H, hg.2 h, mul_div_mul_comm]
  have hnorm (n : ℕ) : ‖H n‖ = ‖G n‖ / (n : ℝ) := by
    simp [H]
  have h := summable_of_prime_power_bound hH
    (hc.add ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 4))
    summable_geometric_two (fun n => by unfold cost; split <;> positivity)
    (fun n => by positivity)
  refine (h ?_).congr hnorm
  intro p k hprime
  rw [hnorm, Nat.cast_pow, cost, ite_eq_left hprime]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  cases k with
  | zero =>
    rw [pow_one, pow_one, hp p hprime, pow_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ k =>
    have hpk : (p : ℝ) ^ 2 * 2 ^ k ≤ (p : ℝ) ^ (k + 1 + 1) := by
      rw [show k + 1 + 1 = 2 + k by omega, pow_add]
      gcongr
    calc
      _ ≤ 2 / ((p : ℝ) ^ 2 * 2 ^ k) :=
        div_le_div₀ (by norm_num) (hb p (k + 1) hprime) (by positivity) hpk
      _ = 4 * (1 / (p : ℝ) ^ 2) * (1 / 2) ^ (k + 1) := by
        rw [div_pow (1 : ℝ) 2 (k + 1), one_pow, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (by positivity)

include hs hm in
private lemma converges (h1 : f 1 = 1) (hc : Summable (cost f)) :
    ∃ L : ℝ, Tendsto (avg f) atTop (𝓝 L) := by
  let F : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else (f n : ℂ), rfl⟩
  have hF (n : ℕ) (hn : n ≠ 0) : F n = (f n : ℂ) := by simp [F, hn]
  have hmul : F.IsMultiplicative := by
    refine ⟨by simp [hF, h1], fun {m n} h => ?_⟩
    by_cases hm' : m = 0
    · simp [hm']
    by_cases hn : n = 0
    · simp [hn]
    rw [hF _ (mul_ne_zero hm' hn), hF _ hm', hF _ hn, hm m n h, Complex.ofReal_mul]
  let G := (↑moebius : ArithmeticFunction ℂ) * F
  have hG : G.IsMultiplicative := isMultiplicative_moebius.intCast.mul hmul
  have hsum : Summable (fun n : ℕ => ‖G n‖ / (n : ℝ)) := by
    apply weight_sum G hG hc
    · intro p hp
      have he := diff_pow F hp 0
      simp only [zero_add, pow_one, pow_zero, hmul.1, hF p hp.ne_zero] at he
      rw [show G p = _ from he, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    · intro p k hp
      rw [show G (p ^ (k + 1)) = _ from diff_pow F hp k]
      refine (norm_sub_le _ _).trans ?_
      have hn (j : ℕ) : ‖F (p ^ j)‖ = 1 := by
        rw [hF _ (pow_ne_zero _ hp.ne_zero), Complex.norm_real, Real.norm_eq_abs,
          unit_abs hs _ (Nat.pow_pos hp.pos)]
      rw [hn, hn]; norm_num
  have ht := (Complex.continuous_re.tendsto _).comp (wintner_mean_value F hsum)
  refine ⟨_, ht.congr fun N => ?_⟩
  have he : (∑ n ∈ Icc 1 N, F n) = ((∑ n ∈ Icc 1 N, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun n hn => hF n (Nat.ne_of_gt (mem_Icc.mp hn).1)
  simp only [Function.comp_apply, he, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re, avg, div_eq_inv_mul]

end

end Helpers

/--
Resolved true: Wirsing proved that every multiplicative `f : ℕ → {-1, 1}` has a mean value, and
Halász generalized this; erdosproblems.com/239 lists the problem as proved. Wirsing's theorem
covers every real-valued multiplicative function with `|f| ≤ 1` (not proved here). Source:
T. F. Bloom, Erdős Problems, Problem #239, https://www.erdosproblems.com/239 (status PROVED (LEAN));
resolution: E. Wirsing, Das asymptotische Verhalten von Summen über multiplikative Funktionen. II,
Acta Math. Acad. Sci. Hungar. 18 (1967), 411-467, erdosproblems.com/239: proved by Wirsing [Wi67],
generalized by Halász (1968), https://doi.org/10.1007/BF02280301.
-/
public theorem multiplicativeSignMeanConverges_holds : multiplicativeSignMeanConverges
    := by
  intro f h1 hm hs
  by_cases ht : Tendsto (avg f) atTop (𝓝 0)
  · exact ⟨0, ht⟩
  exact converges hs hm h1 (cost_of_failure hs hm ht)

end MathlibExt.NumberTheory.MultiplicativeSignMeanValueErdosProblem239Wanted
