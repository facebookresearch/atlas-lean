/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathlibExt.NumberTheory.PisotNumberLowerBound
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Inner
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Close pairs of subset sums of powers

If positive-base subset sums were uniformly separated, only finitely many negative-base
sums could lie in a bounded interval. We use a bounded orbit to get integrality, then
three-digit extensions of the bounded sums to constrain the conjugates.
-/

namespace MetaMathlibExt

open Finset Polynomial

private lemma neg_base_diff (r : ℝ) (S T : Finset ℕ) :
    ∃ U V : Finset ℕ, (∑ i ∈ S, (-r) ^ i) - (∑ i ∈ T, (-r) ^ i) =
      (∑ i ∈ U, r ^ i) - ∑ i ∈ V, r ^ i := by
  have h (s : Finset ℕ) : (∑ i ∈ s, (-r) ^ i) =
      (∑ i ∈ s with Even i, r ^ i) - ∑ i ∈ s with ¬Even i, r ^ i := by
    rw [← sum_filter_add_sum_filter_not s Even, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun i hi => (mem_filter.mp hi).2.neg_pow r
    · exact sum_congr rfl fun i hi => ((Nat.even_or_odd i).resolve_left
        (mem_filter.mp hi).2).neg_pow r
  have hd (s t : Finset ℕ) : Disjoint (s.filter Even) (t.filter fun i => ¬Even i) :=
    disjoint_left.mpr fun _ hs ht => (mem_filter.mp ht).2 (mem_filter.mp hs).2
  refine ⟨S.filter Even ∪ T.filter (fun i => ¬Even i),
    T.filter Even ∪ S.filter (fun i => ¬Even i), ?_⟩
  rw [h S, h T, sum_union (hd S T), sum_union (hd T S)]
  ring

private lemma bounded_sums_finite {r δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ U V : Finset ℕ, (∑ i ∈ U, r ^ i) < ∑ i ∈ V, r ^ i →
      δ ≤ (∑ i ∈ V, r ^ i) - ∑ i ∈ U, r ^ i) :
    {x : ℝ | |x| ≤ 5 ∧ ∃ S : Finset ℕ, (∑ i ∈ S, (-r) ^ i) = x}.Finite := by
  apply Set.Finite.of_finite_image (f := fun x : ℝ => ⌊x / δ⌋)
  · apply (Set.finite_Icc ⌊-5 / δ⌋ ⌊5 / δ⌋).subset
    rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hx).1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hx).2 hδ.le)⟩
  · rintro x ⟨_, S, rfl⟩ y ⟨_, T, rfl⟩ he
    obtain ⟨U, V, huv⟩ := neg_base_diff r S T
    have aux (x y : ℝ) (h : ⌊x / δ⌋ = ⌊y / δ⌋) : x - y < δ := by
      rw [← div_lt_one hδ, sub_div]
      have ha := Int.lt_floor_add_one (x / δ)
      rw [h] at ha
      linarith [Int.floor_le (y / δ)]
    have h1 := aux _ _ he
    have h2 := aux _ _ he.symm
    rcases lt_trichotomy (∑ i ∈ U, r ^ i) (∑ i ∈ V, r ^ i) with h | h | h
    · linarith [hsep U V h]
    · linarith
    · linarith [hsep V U h]

private def extend (S : Finset ℕ) (d : ℤ) : Finset ℕ :=
  if d = 0 then S.image Nat.succ else insert 0 (S.image Nat.succ)

private lemma append_digit {K : Type*} [Field K] (r : K) (S : Finset ℕ) (d : ℤ)
    (hd : d = 0 ∨ d = 1) :
    (∑ i ∈ extend S d, (-r) ^ i) = -r * (∑ i ∈ S, (-r) ^ i) + d := by
  have h : (∑ i ∈ S.image Nat.succ, (-r) ^ i) = -r * (∑ i ∈ S, (-r) ^ i) := by
    rw [sum_image Nat.succ_injective.injOn, mul_sum]
    exact sum_congr rfl fun i _ => pow_succ' _ i
  rcases hd with rfl | rfl
  · simpa only [extend, ite_true, Int.cast_zero, add_zero] using h
  · rw [extend, ite_eq_right_iff.mpr (by simp), sum_insert (by simp), h, pow_zero,
      Int.cast_one, add_comm]

private lemma integral_of_bounded_sums {r : ℝ} (hr : 1 < r) (hr' : r < 101 / 100)
    (hfin : {x : ℝ | |x| ≤ 5 ∧ ∃ S : Finset ℕ, (∑ i ∈ S, (-r) ^ i) = x}.Finite) :
    IsIntegral ℤ r := by
  have h (n : ℕ) : ∃ p : ℤ[X], p.Monic ∧ p.natDegree = n ∧
      -3 / 2 ≤ aeval (-r) p ∧ aeval (-r) p ≤ 2 ∧
      ∃ S : Finset ℕ, (∑ i ∈ S, (-r) ^ i) = aeval (-r) p := by
    induction n with
    | zero => exact ⟨1, monic_one, by simp, by norm_num, by norm_num, {0}, by simp⟩
    | succ n ih =>
      obtain ⟨p, hm, hn, hl, hu, S, hS⟩ := ih
      obtain ⟨d, hd, hl', hu'⟩ : ∃ d : ℤ, (d = 0 ∨ d = 1) ∧
          -3 / 2 ≤ -r * aeval (-r) p + d ∧ -r * aeval (-r) p + d ≤ 2 := by
        by_cases ht : aeval (-r) p ≤ 0
        · exact ⟨0, Or.inl rfl, by push_cast; nlinarith, by push_cast; nlinarith⟩
        · exact ⟨1, Or.inr rfl, by push_cast; nlinarith, by push_cast; nlinarith⟩
      have hdeg : (C d).natDegree < (X * p).natDegree := by
        rw [natDegree_X_mul hm.ne_zero, natDegree_C]; omega
      have hT := append_digit r S d hd
      refine ⟨X * p + C d, (monic_X.mul hm).add_of_left (degree_lt_degree hdeg), ?_, ?_⟩
      · rw [natDegree_add_eq_left_of_natDegree_lt hdeg, natDegree_X_mul hm.ne_zero, hn]
      · rw [hS] at hT
        simpa using And.intro hl' (And.intro hu' (show ∃ U : Finset ℕ,
          (∑ i ∈ U, (-r) ^ i) = -r * aeval (-r) p + d from ⟨extend S d, hT⟩))
  choose p hm hn hl hu hs using h
  have hni : ¬Function.Injective (fun n => aeval (-r) (p n)) := by
    intro hinj
    apply hfin.not_infinite
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n, rfl⟩
    exact ⟨abs_le.mpr ⟨by linarith [hl n], by linarith [hu n]⟩, hs n⟩
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hni
  have aux (m n : ℕ) (hlt : m < n) (heq : aeval (-r) (p m) = aeval (-r) (p n)) :
      IsIntegral ℤ (-r) :=
    ⟨p n - p m, (hm n).sub_of_left (degree_lt_degree (by rwa [hn, hn])),
      by rw [← aeval_def, map_sub, heq, sub_self]⟩
  have hi := hne.lt_or_gt.elim (fun h => aux _ _ h he) (fun h => aux _ _ h he.symm)
  simpa using hi.neg

-- A displacement from a boundary point into the closed disk has strictly negative
-- radial projection, unless it is zero.
private lemma radial (v k x : ℂ) (t : ℝ) (h : ‖v + (x - t • k)‖ ≤ ‖v‖) :
    inner ℝ v x ≤ t * inner ℝ v k ∧ (inner ℝ v x = t * inner ℝ v k → x = t • k) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_add_sq_real, inner_sub_right, real_inner_smul_right] at hsq
  refine ⟨by linarith [sq_nonneg ‖x - t • k‖], fun he => ?_⟩
  by_contra hne
  linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

-- The three permutations of (+,+,-) contribute x, y, z; (+,+,+) contributes k.
-- The required mean t*k is a mixture of their average k/3 with either -k/3 or k.
private lemma balance {v x y z k : ℂ} {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hk : x + y + z = k)
    (hx : ‖v + (x - t • k)‖ ≤ ‖v‖) (hy : ‖v + (y - t • k)‖ ≤ ‖v‖)
    (hz : ‖v + (z - t • k)‖ ≤ ‖v‖)
    (hsmall : 3 * t ≤ 1 → ‖v + (-x - t • k)‖ ≤ ‖v‖ ∧
      ‖v + (-y - t • k)‖ ≤ ‖v‖ ∧ ‖v + (-z - t • k)‖ ≤ ‖v‖)
    (hlarge : 1 ≤ 3 * t → ‖v + (k - t • k)‖ ≤ ‖v‖) : x = y ∧ x = z := by
  have hsum : inner ℝ v x + inner ℝ v y + inner ℝ v z = inner ℝ v k := by
    rw [← inner_add_right, ← inner_add_right, hk]
  have hle : 3 * t * inner ℝ v k ≤ inner ℝ v k := by
    rcases le_total (3 * t) 1 with h | h
    · obtain ⟨h1, h2, h3⟩ := hsmall h
      have ha := (radial _ _ _ _ h1).1
      have hb := (radial _ _ _ _ h2).1
      have hc := (radial _ _ _ _ h3).1
      rw [inner_neg_right] at ha hb hc
      have hn : 0 ≤ inner ℝ v k := by
        by_contra! hneg
        linarith [mul_nonpos_of_nonneg_of_nonpos ht hneg.le]
      exact mul_le_of_le_one_left hn h
    · have ha := (radial _ _ _ _ (hlarge h)).1
      have hn : inner ℝ v k ≤ 0 := by
        by_contra! hpos
        linarith [mul_lt_of_lt_one_left hpos ht']
      simpa using mul_le_mul_of_nonpos_right h hn
  obtain ⟨h1, e1⟩ := radial _ _ _ _ hx
  obtain ⟨h2, e2⟩ := radial _ _ _ _ hy
  obtain ⟨h3, e3⟩ := radial _ _ _ _ hz
  have he := e1 (by linarith)
  exact ⟨he.trans (e2 (by linarith)).symm, he.trans (e3 (by linarith)).symm⟩

-- Three signs can be chosen with mean s/6 in each position while keeping the new
-- real state in [-4,4]. Thus at a maximum the three complex coefficients coincide.
private lemma block_rigidity {r : ℝ} (hr : 1 < r) (hr' : r < 101 / 100)
    (s : ℝ) (hs : |s| ≤ 4) (v A B C : ℂ)
    (h : ∀ a b c : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      |-(r ^ 3) * s + (a + b * r + c * r ^ 2)| ≤ 4 →
      ‖v + (a * A + b * B + c * C - (s / 6) • (A + B + C))‖ ≤ ‖v‖) :
    A = B ∧ A = C := by
  wlog hs0 : 0 ≤ s generalizing s v
  · apply this (-s) (by simpa using hs) (-v) _ (by linarith)
    intro a b c ha hb hc he
    have h' := h (-a) (-b) (-c) (by omega) (by omega) (by omega) (by
      rw [← abs_neg] at he
      push_cast
      convert he using 2
      ring)
    rw [← norm_neg] at h'
    rw [norm_neg v]
    push_cast at h'
    simp only [Complex.real_smul] at h' ⊢
    push_cast at h' ⊢
    convert h' using 2
    ring
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr.le
  have hr2' : r ^ 2 ≤ 11 / 10 := by nlinarith
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr.le
  have hr3' : r ^ 3 ≤ 11 / 10 := by nlinarith [pow_le_pow_left₀ (by linarith) hr'.le 3]
  have hs' := (abs_le.mp hs).2
  have hm := mul_le_mul_of_nonneg_right hr3' hs0
  have hn := mul_le_mul_of_nonneg_right hr3 hs0
  have hab := balance (v := v) (t := s / 6) (x := -A + B + C) (y := A - B + C)
      (z := A + B - C) (k := A + B + C) (by linarith) (by linarith) (by ring)
      (by
        simpa using h (-1) 1 1 (by decide) (by decide) (by decide)
          (by norm_num; rw [abs_le]; constructor <;> linarith))
      (by
        simpa [sub_eq_add_neg] using h 1 (-1) 1 (by decide) (by decide) (by decide)
          (by norm_num; rw [abs_le]; constructor <;> linarith))
      (by
        simpa [sub_eq_add_neg] using h 1 1 (-1) (by decide) (by decide) (by decide)
          (by norm_num; rw [abs_le]; constructor <;> linarith)) (by
        intro ht
        refine ⟨?_, ?_, ?_⟩
        · rw [show -(-A + B + C) = A + -B + -C by ring]
          simpa using h 1 (-1) (-1) (by decide) (by decide) (by decide)
            (by norm_num; rw [abs_le]; constructor <;> linarith)
        · rw [show -(A - B + C) = -A + B + -C by ring]
          simpa using h (-1) 1 (-1) (by decide) (by decide) (by decide)
            (by norm_num; rw [abs_le]; constructor <;> linarith)
        · rw [show -(A + B - C) = -A + -B + C by ring]
          simpa using h (-1) (-1) 1 (by decide) (by decide) (by decide)
            (by norm_num; rw [abs_le]; constructor <;> linarith)) (by
        intro ht
        simpa using h 1 1 1 (by decide) (by decide) (by decide)
          (by norm_num; rw [abs_le]; constructor <;> linarith))
  constructor
  · linear_combination -hab.1 / 2
  · linear_combination -hab.2 / 2

private noncomputable def state {K : Type*} [Field K] (r : K) (S : Finset ℕ) : K :=
  2 * (∑ i ∈ S, (-r) ^ i) - 1 / (1 + r)

private lemma state_extend {K : Type*} [Field K] [CharZero K] (r : K) (hr : 1 + r ≠ 0)
    (S : Finset ℕ) (a : ℤ) (ha : a = 1 ∨ a = -1) :
    state r (extend S ((a + 1) / 2)) = -r * state r S + a := by
  unfold state
  rw [append_digit _ _ _ (by omega)]
  rcases ha with rfl | rfl <;> norm_num <;> field_simp <;> ring

private def block (S : Finset ℕ) (a b c : ℤ) : Finset ℕ :=
  extend (extend (extend S ((c + 1) / 2)) ((-b + 1) / 2)) ((a + 1) / 2)

private lemma state_block {K : Type*} [Field K] [CharZero K] (r : K) (hr : 1 + r ≠ 0)
    (S : Finset ℕ) {a b c : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : state r (block S a b c) =
      -(r ^ 3) * state r S + (a + b * r + c * r ^ 2) := by
  rw [block, state_extend r hr _ a ha, state_extend r hr _ (-b) (by omega),
    state_extend r hr _ c hc, Int.cast_neg]
  ring

private lemma state_eq_of_conjugate {r : ℝ} (hi : IsIntegral ℤ r) {z : ℂ}
    (hz : aeval z (minpoly ℤ r) = 0) (S T : Finset ℕ)
    (h : state r S = state r T) : state z S = state z T := by
  let p : ℤ[X] := (∑ i ∈ S, (-X) ^ i) - ∑ i ∈ T, (-X) ^ i
  have hp : aeval r p = 0 := by
    simp only [p, map_sub, map_sum, map_pow, map_neg, aeval_X]
    unfold state at h
    linarith
  have hq := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd hi hp) hz
  simp only [p, map_sub, map_sum, map_pow, map_neg, aeval_X, sub_eq_zero] at hq
  rw [state, state, hq]

private lemma exists_max_state {r : ℝ} (hr : 1 < r) (hi : IsIntegral ℤ r) {z : ℂ}
    (hz : aeval z (minpoly ℤ r) = 0)
    (hfin : {x : ℝ | |x| ≤ 5 ∧ ∃ S : Finset ℕ, (∑ i ∈ S, (-r) ^ i) = x}.Finite)
    (A B : ℂ) : ∃ S : Finset ℕ, |state r S| ≤ 4 ∧ ∀ T : Finset ℕ, |state r T| ≤ 4 →
      ‖A * state z T - B * state r T‖ ≤ ‖A * state z S - B * state r S‖ := by
  classical
  let K := {p : ℝ × ℂ | |p.1| ≤ 4 ∧ ∃ S : Finset ℕ, (state r S, state z S) = p}
  have h0 : 0 < 1 / (1 + r) := one_div_pos.mpr (by linarith)
  have h1 : 1 / (1 + r) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hf : K.Finite := by
    apply Set.Finite.of_finite_image (f := fun p : ℝ × ℂ => (p.1 + 1 / (1 + r)) / 2)
    · apply hfin.subset
      rintro _ ⟨p, ⟨hp, S, rfl⟩, rfl⟩
      change |state r S| ≤ 4 at hp
      rw [abs_le] at hp
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, S, ?_⟩
      · dsimp; linarith
      · dsimp; linarith
      · dsimp [state]; ring
    · rintro _ ⟨_, S, rfl⟩ _ ⟨_, T, rfl⟩ he
      have hst : state r S = state r T := by dsimp at he; linarith
      exact Prod.ext hst (state_eq_of_conjugate hi hz S T hst)
  have hne : K.Nonempty := by
    refine ⟨_, ?_, ∅, rfl⟩
    change |state r ∅| ≤ 4
    rw [state, sum_empty, mul_zero, zero_sub, abs_neg, abs_of_pos h0]
    linarith
  obtain ⟨p, hp, hmax⟩ := hf.toFinset.exists_max_image (fun p => ‖A * p.2 - B * p.1‖)
    (hf.toFinset_nonempty.mpr hne)
  obtain ⟨hp', S, rfl⟩ := hf.mem_toFinset.mp hp
  exact ⟨S, hp', fun T hT => hmax _ (hf.mem_toFinset.mpr ⟨hT, T, rfl⟩)⟩

private lemma conjugate_ne_int {r : ℝ} (hi : IsIntegral ℤ r) {z : ℂ}
    (hz : aeval z (minpoly ℤ r) = 0) (m : ℤ) (hm : (m : ℝ) ≠ r) : z ≠ m := by
  rintro rfl
  have hq : IsIntegral ℚ r := hi.tower_top
  have hroot : (minpoly ℚ r).IsRoot (m : ℚ) := by
    apply (algebraMap ℚ ℂ).injective
    have he : minpoly ℚ r = (minpoly ℤ r).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℝ hi
    rw [map_zero, ← eval₂_at_apply, ← aeval_def, he, aeval_map_algebraMap]
    simpa using hz
  exact hm (by simpa using minpoly.root hq hroot)

private lemma small_conjugates {r : ℝ} (hr : 1 < r) (hr' : r < 101 / 100)
    (hi : IsIntegral ℤ r)
    (hf : {x : ℝ | |x| ≤ 5 ∧ ∃ S : Finset ℕ, (∑ i ∈ S, (-r) ^ i) = x}.Finite)
    (z : ℂ) (hz : aeval z (minpoly ℤ r) = 0) (hne : z ≠ r) : ‖z‖ < 1 := by
  by_contra! hz'
  have hz1 : z ≠ 1 := by simpa using conjugate_ne_int hi hz 1 (by simpa using hr.ne)
  have hzn : 1 + z ≠ 0 := by
    have h : z ≠ -1 := by simpa using conjugate_ne_int hi hz (-1) (by norm_num; linarith)
    exact fun he => h (by linear_combination he)
  -- Subtract a multiple of the real coordinate so that the mean displacement vanishes.
  let A : ℂ := 6 * (z ^ 3 - r ^ 3) + (1 + r + (r : ℂ) ^ 2)
  let B := 1 + z + z ^ 2
  obtain ⟨S, hS, hmax⟩ := exists_max_state hr hi hz hf A B
  let v := -(z ^ 3) * (A * state z S - B * state r S)
  have hv : ‖A * state z S - B * state r S‖ ≤ ‖v‖ := by
    rw [show v = _ from rfl, norm_mul, norm_neg, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz')
  have h := block_rigidity hr hr' (state r S) hS v (A - B) (A * z - B * r)
    (A * z ^ 2 - B * (r : ℂ) ^ 2) (by
      intro a b c ha hb hc hbound
      have hs := state_block r (by linarith) S ha hb hc
      have ht := (hmax (block S a b c) (by rwa [hs])).trans hv
      rw [state_block z hzn S ha hb hc, hs] at ht
      rw [Complex.real_smul]
      push_cast at ht ⊢
      convert ht using 2
      dsimp only [v, A, B]
      ring)
  have hA : A = 0 := by
    have he : A * (z - 1) * (z - r) = 0 := by
      linear_combination ((r : ℂ) + 1) * h.1 - h.2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne))).resolve_right
      (sub_ne_zero.mpr hz1)
  have hB : B = 0 := by
    have he : B * ((r : ℂ) - 1) = 0 := by linear_combination h.1 + (z - 1) * hA
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (by exact_mod_cast hr.ne'))
  have hz3 : z ^ 3 = 1 := by unfold B at hB; linear_combination (z - 1) * hB
  unfold A at hA
  rw [hz3] at hA
  have he : 6 * (1 - r ^ 3) + (1 + r + r ^ 2) = 0 := by exact_mod_cast hA
  nlinarith [pow_le_pow_left₀ (by linarith) hr'.le 3]

/-- If `1 < r < 101 / 100`, there are distinct finite subset sums of powers of `r`
arbitrarily close together. -/
public theorem exists_close_power_sums {r : ℝ} (hr : 1 < r) (hr' : r < 101 / 100)
    {δ : ℝ} (hδ : 0 < δ) : ∃ U V : Finset ℕ, (∑ i ∈ U, r ^ i) < ∑ i ∈ V, r ^ i ∧
      (∑ i ∈ V, r ^ i) - (∑ i ∈ U, r ^ i) < δ := by
  by_contra! hsep
  have hf := bounded_sums_finite hδ hsep
  have hi := integral_of_bounded_sums hr hr' hf
  have hp : IsPisotNumber r := by
    refine ⟨hi, hr, fun z hz => small_conjugates hr hr' hi hf z ?_⟩
    rw [← eval_map_algebraMap]
    exact (mem_roots ((minpoly.monic hi).map _).ne_zero).mp hz
  linarith [hp.lower_bound]

end MetaMathlibExt
