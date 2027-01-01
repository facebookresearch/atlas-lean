/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Which weights preserve summability of decreasing series?

Short initial segments test the optimal comparison constant. If these tests have no uniform
bound, a summable superposition of initial segments produces one divergent weighted series.
-/

public section

open Finset

namespace Real

private abbrev pref (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, a i

private theorem prefix_comparison {a b f : ℕ → ℝ} (hab : ∀ n, pref a n ≤ pref b n)
    (hf : Antitone f) (hp : ∀ n, 0 ≤ f n) (N : ℕ) :
    pref (fun i ↦ a i * f i) N ≤ pref (fun i ↦ b i * f i) N := by
  have rem (n : ℕ) : pref (fun i ↦ a i * f i) n + (pref b n - pref a n) * f n ≤
      pref (fun i ↦ b i * f i) n := by
    induction n with
    | zero => simp [pref]
    | succ n ih =>
      have hstep := mul_le_mul_of_nonneg_left (hf (Nat.le_succ n)) (sub_nonneg.mpr (hab (n+1)))
      simp only [pref, sum_range_succ] at hstep ⊢
      dsimp only [pref] at ih
      linarith only [hstep, ih]
  linarith only [rem N, mul_nonneg (sub_nonneg.mpr (hab N)) (hp N)]

private def plateau (N : ℕ) (c : ℝ) (i : ℕ) : ℝ := if i < N then c else 0

private lemma plateau_anti (N : ℕ) {c : ℝ} (hc : 0 ≤ c) : Antitone (plateau N c) := by
  intro i j hij
  by_cases hj : j < N
  · simp [plateau, hj, hij.trans_lt hj]
  · by_cases hi : i < N <;> simp [plateau, hj, hi, hc]

private lemma plateau_sum (N : ℕ) (c : ℝ) : HasSum (plateau N c) ((N : ℝ) * c) := by
  have h : HasSum (plateau N c) (∑ i ∈ range N, plateau N c i) :=
    hasSum_sum_of_ne_finset_zero (fun i hi ↦ ite_eq_right (mt mem_range.mpr hi))
  have hs : (∑ i ∈ range N, plateau N c i) = ∑ _i ∈ range N, c :=
    sum_congr rfl (fun i hi ↦ ite_eq_left (mem_range.mp hi))
  simpa only [hs, sum_const, card_range, nsmul_eq_mul] using h

/-- **Sharp prefix test for a uniform bound on weighted decreasing series.**
For nonnegative weights $a_i$ and $C\ge0$, the following are equivalent:
* Every nonnegative nonincreasing summable real sequence $f$ gives a convergent weighted
  series satisfying $\sum_i a_i f_i\le C\sum_i f_i$.
* For every $n\ge0$, the first $n$ weights have sum at most $Cn$ (indices start at zero).

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.15, p. 99,
https://www.jirka.org/ra/, asks for the dyadic condensation test. It does not pose this
sharp comparison for arbitrary nonnegative weights. -/
theorem antitone_weight_bound_iff_prefix {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {C : ℝ} (hC : 0 ≤ C) :
    (∀ f : ℕ → ℝ, Antitone f → (∀ i, 0 ≤ f i) → Summable f →
      Summable (fun i ↦ a i * f i) ∧ (∑' i, a i * f i) ≤ C * ∑' i, f i) ↔
      ∀ n : ℕ, (∑ i ∈ range n, a i) ≤ C * n := by
  constructor
  · intro h n
    have ht := plateau_sum n 1
    obtain ⟨_, hb⟩ := h _ (plateau_anti n zero_le_one)
      (by intro i; simp [plateau]; split <;> norm_num) ht.summable
    have hfin : (∑' i, a i * plateau n 1 i) = pref a n := by
      rw [tsum_eq_sum (s := range n) (fun i hi ↦ by simp [plateau, mt mem_range.mpr hi])]
      exact sum_congr rfl (fun i hi ↦ by simp [plateau, mem_range.mp hi])
    simpa only [hfin, ht.tsum_eq, mul_one] using hb
  · intro hb f hf hp hs
    have hn (i : ℕ) := mul_nonneg (ha i) (hp i)
    have hb' (n : ℕ) : pref a n ≤ pref (fun _ ↦ C) n := by
      simpa [pref, mul_comm C] using hb n
    have hpartial (n : ℕ) : pref (fun i ↦ a i * f i) n ≤ C * ∑' i, f i := by
      have h := prefix_comparison hb' hf hp n
      simp only [pref, ← mul_sum] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ ↦ hp i)) hC)
    have hsum := summable_of_sum_range_le hn hpartial
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

/-- **Unbounded prefix averages admit a strictly decreasing summable counterexample.**
Suppose $a_i\ge0$ and for each $C\ge0$ some initial segment has weight sum greater than $Cn$,
where $n$ is its length. Then there is a strictly decreasing, everywhere positive summable
real sequence $g$ for which $\sum_i a_i g_i$ fails to converge.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.15, p. 99,
https://www.jirka.org/ra/, treats dyadic condensation, not the construction of a test sequence
for an arbitrary weight with unbounded prefix averages. -/
theorem exists_strictAnti_not_summable_weight_of_unbounded_prefix {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hu : ∀ C : ℝ, 0 ≤ C → ∃ n : ℕ, C * n < ∑ i ∈ range n, a i) :
    ∃ g : ℕ → ℝ, StrictAnti g ∧ (∀ i, 0 < g i) ∧ Summable g ∧ ¬ Summable (fun i ↦ a i * g i) := by
  let q (j : ℕ) := (1 / 2 : ℝ) ^ j
  have hq (j : ℕ) : 0 < q j := by dsimp [q]; positivity
  have hgeom : Summable q := summable_geometric_of_norm_lt_one (by norm_num)
  have hex (j : ℕ) := hu (((j : ℝ) + 1) / q j) (by positivity)
  choose N hN using hex
  have hpos (j : ℕ) : 0 < (N j : ℝ) := by
    have hn := hN j
    by_contra! h
    obtain hz : N j = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    simp [hz] at hn
  let row (j : ℕ) := plateau (N j) (q j / N j)
  have hrow (j n : ℕ) : 0 ≤ row j n := by
    dsimp [row, plateau]; split <;> positivity
  have hsum (j : ℕ) : HasSum (row j) (q j) := by
    convert plateau_sum (N j) (q j / N j) using 1
    field_simp [(hpos j).ne']
  have hprod : Summable (fun p : ℕ × ℕ ↦ row p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p ↦ hrow p.1 p.2)).mpr
    exact ⟨fun j ↦ (hsum j).summable, by simpa only [fun j ↦ (hsum j).tsum_eq] using hgeom⟩
  let f (n : ℕ) := ∑' j, row j n
  have hcol (n : ℕ) : Summable (fun j ↦ row j n) := hprod.prod_symm.prod_factor n
  have hf : Summable f := hprod.prod_symm.prod
  have hdec : Antitone f := fun _ _ hij ↦ (hcol _).tsum_le_tsum (fun j ↦
    plateau_anti (N j) (div_nonneg (hq j).le (hpos j).le) hij) (hcol _)
  have hqdec : StrictAnti q := pow_right_strictAnti₀ (by norm_num) (by norm_num)
  let g (n : ℕ) := f n + q n
  have hnon (n : ℕ) : 0 < g n := add_pos_of_nonneg_of_pos (tsum_nonneg (fun j ↦ hrow j n)) (hq n)
  refine ⟨g, fun i j hij ↦ add_lt_add_of_le_of_lt (hdec hij.le) (hqdec hij), hnon, hf.add hgeom, ?_⟩
  intro hg
  obtain ⟨j, hj⟩ := exists_nat_gt (∑' n, a n * g n)
  have hlarge := (hN j)
  have hbad : (j : ℝ) + 1 < pref a (N j) * (q j / N j) := by
    rw [← mul_div_assoc, lt_div_iff₀ (hpos j)]
    have h := mul_lt_mul_of_pos_right hlarge (hq j)
    calc ((j : ℝ) + 1) * N j = (((j : ℝ) + 1) / q j * N j) * q j := by field_simp [(hq j).ne']
      _ < _ := h
  have hterm (i : ℕ) (hi : i < N j) : q j / N j ≤ g i := by
    have h := (hcol i).le_tsum j (fun k _ ↦ hrow k i)
    change row j i ≤ f i at h
    exact (by simpa only [row, plateau, ite_eq_left hi] using h : q j / N j ≤ f i).trans
      (le_add_of_nonneg_right (hq i).le)
  have hupper : pref a (N j) * (q j / N j) ≤ ∑' n, a n * g n := by
    rw [pref, sum_mul]
    exact (sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hterm i (mem_range.mp hi))
      (ha i))).trans (hg.sum_le_tsum _ (fun i _ ↦ mul_nonneg (ha i) (hnon i).le))
  linarith

/-- **Which nonnegative weights preserve all decreasing summable series.**
A nonnegative sequence $a$ preserves summability under termwise multiplication for every
nonnegative nonincreasing summable real sequence precisely when all its prefix sums are
bounded by one common constant times the prefix length.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.15, p. 99,
https://www.jirka.org/ra/, asks for equivalence of convergence in the dyadic test, not a
classification of all summability-preserving weights on decreasing inputs. -/
theorem preserves_summable_antitone_iff_bounded_prefix {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∀ f : ℕ → ℝ, Antitone f → (∀ i, 0 ≤ f i) → Summable f → Summable (fun i ↦ a i * f i)) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (∑ i ∈ range n, a i) ≤ C * n := by
  constructor
  · intro hall
    by_contra! h
    obtain ⟨g, hdec, hp, hs, hbad⟩ := exists_strictAnti_not_summable_weight_of_unbounded_prefix ha h
    exact hbad (hall g hdec.antitone (fun i ↦ (hp i).le) hs)
  · rintro ⟨C, hC, hb⟩ f hf hp hs
    exact ((antitone_weight_bound_iff_prefix ha hC).mpr hb f hf hp hs).1

/-- **Exact endpoint-growth criterion for condensation on an irregular grid.**
Let $u_0=0$ and let the natural indices $u_k$ increase strictly. For every nonnegative
nonincreasing real sequence $f$, its series and the series with terms
$(u_{k+1}-u_k)f(u_k)$ converge together if and only if a single $C\ge0$ satisfies
$u_{k+1}\le C(u_k+1)$ for every $k$. The equivalence of convergence on the left is
required for all such $f$ simultaneously.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.15, p. 99,
https://www.jirka.org/ra/, poses dyadic condensation. The characterization of irregular
grids uses their endpoints, not a bound on ratios of consecutive gap lengths. -/
theorem universal_condensation_iff_endpoint_bound (u : ℕ → ℕ) (h₀ : u 0 = 0) (hu : StrictMono u) :
    (∀ f : ℕ → ℝ, Antitone f → (∀ i, 0 ≤ f i) →
      (Summable (fun k ↦ ((u (k + 1) : ℝ) - u k) * f (u k)) ↔ Summable f)) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, (u (k + 1) : ℝ) ≤ C * ((u k : ℝ) + 1) := by
  have hex (n : ℕ) : ∃ k, n ≤ u k := ⟨n, hu.id_le n⟩
  let t (n : ℕ) := Nat.find (hex n)
  have covers (n : ℕ) : n ≤ u (t n) := Nat.find_spec (hex n)
  have tm : Monotone t := fun _ _ h ↦ Nat.find_min' (hex _) (h.trans (covers _))
  have hit (k : ℕ) : t (u k) = k := (Nat.find_min' (hex _) le_rfl).antisymm
    (hu.le_iff_le.mp (covers (u k)))
  have next (k : ℕ) : t (u k + 1) = k + 1 := by
    apply (Nat.find_min' (hex _) (hu (Nat.lt_succ_self k))).antisymm
    exact hu.lt_iff_lt.mp (covers (u k + 1))
  let a (n : ℕ) : ℝ := (u (t (n + 1)) : ℝ) - u (t n)
  have ha (n : ℕ) : 0 ≤ a n := sub_nonneg.mpr (by exact_mod_cast hu.monotone (tm (Nat.le_succ n)))
  have p (n : ℕ) : pref a n = u (t n) := by
    have hz : t 0 = 0 := by simpa only [h₀] using hit 0
    simp only [a, pref, sum_range_sub (fun n ↦ (u (t n) : ℝ)), hz, h₀, Nat.cast_zero, sub_zero]
  have off (n : ℕ) (hn : n ∉ Set.range u) : a n = 0 := by
    have hh : n < u (t n) := (covers n).lt_of_ne (fun he ↦ hn ⟨_, he.symm⟩)
    have eq := (Nat.find_min' (hex (n+1)) hh).antisymm (tm (Nat.le_succ n))
    simp [a, show t (n+1) = t n from eq]
  have sampling (f : ℕ → ℝ) : Summable (fun k ↦ ((u (k + 1) : ℝ) - u k) * f (u k)) ↔
      Summable (fun n ↦ a n * f n) := by
    simpa only [Function.comp_def, a, hit, next] using
      (hu.injective.summable_iff (f := fun n ↦ a n * f n) (fun n hn ↦ by rw [off n hn, zero_mul]))
  constructor
  · intro hall
    have hp := (preserves_summable_antitone_iff_bounded_prefix ha).mp (fun f hf hn hs ↦
      (sampling f).mp ((hall f hf hn).mpr hs))
    obtain ⟨C, hC, h⟩ := hp
    refine ⟨C, hC, fun k ↦ ?_⟩
    have h' : pref a (u k + 1) ≤ _ := h (u k + 1)
    simpa only [p, next, Nat.cast_add, Nat.cast_one] using h'
  · rintro ⟨C, hC, hg⟩ f hf hn
    rw [sampling]
    constructor
    · intro hs
      apply summable_of_sum_range_le hn (c := ∑' i, a i * f i)
      intro n
      have lo (m : ℕ) : pref (fun _ ↦ (1 : ℝ)) m ≤ pref a m := by
        rw [p]; simpa [pref] using (show (m : ℝ) ≤ u (t m) by exact_mod_cast covers m)
      have hcomp : pref f n ≤ pref (fun i ↦ a i * f i) n := by
        simpa only [one_mul] using prefix_comparison lo hf hn n
      exact hcomp.trans (hs.sum_le_tsum _ (fun i _ ↦ mul_nonneg (ha i) (hn i)))
    · intro hs
      apply ((antitone_weight_bound_iff_prefix ha hC).mpr ?_ f hf hn hs).1
      intro n
      change pref a n ≤ C * n
      rw [p]
      rcases eq_or_ne (t n) 0 with hz | hz
      · simpa [hz, h₀] using mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
        have hlt : u k < n := lt_of_not_ge (Nat.find_min (hex n) (show k < t n by omega))
        rw [hk]
        have hkn : (u k : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        exact (hg k).trans (mul_le_mul_of_nonneg_left hkn hC)

end Real
