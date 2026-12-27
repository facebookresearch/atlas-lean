/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.NumberTheory.ContinuedFractions.CommonPrefix

import MathlibExt.NumberTheory.Real.IrrationalOfIntLinearForms
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Closedness of the n-Lagrange spectrum

`MetaMathlibExt.isClosed_nLagrangeSpectrum` proves that the spectrum is closed for positive
`n`. We join integer bases at good approximations with matching denominator residues.
The normalized errors determine nested intervals whose common point realizes the limit.
-/

namespace MetaMathlibExt

open Filter Topology

noncomputable section

-- The columns (p, q) and (r, s) form an oriented integer basis. The first column
-- represents p/q, and we can choose the second so that the ratio s/q lies in [0, 1).
private structure BasisPair where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  det : p * s - q * r = 1

private abbrev ht (A : BasisPair) : ℝ := A.q

private def err (A : BasisPair) (x : ℝ) : ℝ := ht A * (ht A * x - A.p)

private def slope (A : BasisPair) : ℝ := A.s / ht A

private def wt (n : ℕ) (A : BasisPair) : ℝ := Int.gcd A.q n

private def rat (A : BasisPair) : ℚ := Rat.divInt A.p A.q

private def score (n : ℕ) (x : ℝ) (t : ℚ) : ℝ :=
  (t.den.gcd n : ℝ) / ((t.den : ℝ) ^ 2 * |(t : ℝ) - x|)

private abbrev near (x : ℝ) := comap ((↑) : ℚ → ℝ) (𝓝[≠] x)

private lemma makePair (t : ℚ) : ∃ A : BasisPair, A.p = t.num ∧ A.q = t.den ∧
    0 ≤ A.s ∧ A.s < A.q := by
  obtain ⟨s, r, h⟩ := t.isCoprime_num_den
  have hp : (0 : ℤ) < t.den := by exact_mod_cast t.pos
  refine ⟨⟨t.num, t.den, -r - t.num * (s / t.den), s % t.den, ?_⟩,
    rfl, rfl, Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  linear_combination h + t.num * (Int.emod_add_mul_ediv s t.den)

private lemma rat_den (A : BasisPair) (h : 0 < ht A) : ((rat A).den : ℤ) = A.q := by
  have hp : 0 < A.q := by simpa [ht] using h
  have hc : IsCoprime A.q A.p := ⟨-A.r, A.s, by linear_combination A.det⟩
  rw [rat, Rat.den_divInt, ite_eq_right hp.ne', Int.isCoprime_iff_gcd_eq_one.mp hc,
    Nat.div_one, Int.natCast_natAbs, abs_of_pos hp]

private lemma wt_eq (n : ℕ) (A : BasisPair) (h : 0 < ht A) :
    wt n A = ((rat A).den.gcd n : ℝ) := by
  unfold wt
  rw [← rat_den A h, Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]

private lemma wt_le (n : ℕ) (hn : 1 ≤ n) (A : BasisPair) (h : 0 < ht A) :
    wt n A ≤ (n : ℝ) := by
  rw [wt_eq n A h]
  exact_mod_cast Nat.gcd_le_right _ hn

private lemma err_eq (A : BasisPair) (h : 0 < ht A) (x : ℝ) :
    err A x = ht A ^ 2 * (x - rat A) := by
  rw [err, rat, Rat.cast_divInt]
  change _ = _ * (x - (A.p : ℝ) / ht A)
  field_simp

private lemma score_eq (n : ℕ) (A : BasisPair) (h : 0 < ht A) (x : ℝ) :
    score n x (rat A) = wt n A / |err A x| := by
  have hd : ((rat A).den : ℝ) = ht A := by
    rw [← Int.cast_natCast, rat_den A h]
  rw [score, wt_eq n A h, hd, err_eq A h, abs_mul, abs_of_nonneg (sq_nonneg (ht A)),
    abs_sub_comm x]

private lemma rat_make {A : BasisPair} {t : ℚ} (hp : A.p = t.num) (hq : A.q = t.den) :
    rat A = t := by
  apply (Rat.cast_injective (α := ℝ))
  rw [rat, Rat.cast_divInt, hp, hq, Int.cast_natCast]
  exact_mod_cast t.num_div_den

private lemma tendsto_rat {x : ℝ} (hx : Irrational x) {t : ℕ → ℚ}
    (h : Tendsto (fun i => (t i : ℝ)) atTop (𝓝 x)) : Tendsto t atTop (near x) :=
  tendsto_comap_iff.mpr (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
    (.of_forall fun i => (hx.ne_rat (t i)).symm))

private lemma den_large {x : ℝ} (hx : Irrational x) :
    Tendsto (fun t : ℚ => (t.den : ℝ)) (near x) atTop := by
  have H : Tendsto (fun t : ℚ => (t : ℝ)) (near x) (𝓝 x) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt b
  have avoid : ∀ᶠ t : ℚ in near x, ∀ d ∈ Finset.Icc 1 m,
      (t : ℝ) * d ∉ Set.range ((↑) : ℤ → ℝ) := by
    refine (eventually_all_finset _).2 fun d hd => ?_
    refine (H.mul_const (d : ℝ)).eventually (p := fun y => y ∉ Set.range ((↑) : ℤ → ℝ)) ?_
    apply Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds
    rintro ⟨k, hk⟩
    have hd' := (Finset.mem_Icc.mp hd).1
    apply hx
    refine ⟨(k : ℚ) / d, ?_⟩
    push_cast
    exact (div_eq_iff (by positivity)).mpr hk
  filter_upwards [avoid] with t ht'
  by_contra! h
  have hle : t.den ≤ m := by exact_mod_cast (h.trans hm).le
  exact ht' t.den (Finset.mem_Icc.mpr ⟨t.pos, hle⟩)
    ⟨t.num, by exact_mod_cast t.mul_den_eq_num.symm⟩

private lemma dirichlet {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ᶠ t in near x, 1 ≤ score n x t := by
  choose t ht hd using fun i : ℕ =>
    Real.exists_rat_abs_sub_le_and_den_le x (Nat.succ_pos i)
  have hp (i : ℕ) : 1 ≤ ((t i).den : ℝ) := by exact_mod_cast (t i).pos
  have hc : Tendsto (fun i => (t i : ℝ)) atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hl : Tendsto (fun i : ℕ => 1 / (((i + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    filter_upwards [hl.eventually_lt_const he] with i hi
    rw [Real.dist_eq, abs_sub_comm]
    apply (ht i).trans_lt
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hi
    exact le_mul_of_one_le_right (by positivity) (hp i)
  apply (tendsto_rat hx hc).frequently (p := fun t => 1 ≤ score n x t)
  apply Eventually.frequently
  refine .of_forall fun i => ?_
  have he := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat (t i)))
  rw [score, abs_sub_comm, le_div_iff₀ (by positivity), one_mul]
  have hg : (1 : ℝ) ≤ (t i).den.gcd n := by
    exact_mod_cast Nat.gcd_pos_of_pos_left n (t i).pos
  refine le_trans ?_ hg
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  refine (ht i).trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (hd i)).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

private def tag (n : ℕ) (A : BasisPair) : ℤ × ℤ := (A.q % n, A.s % n)

private def weight (n : ℕ) (r : ℤ × ℤ) : ℝ := r.1.toNat.gcd n

private lemma weight_tag (n : ℕ) (A : BasisPair) (h : 0 < ht A) :
    weight n (tag n A) = wt n A := by
  rw [wt_eq n A h]
  unfold weight tag
  dsimp
  rw [← rat_den A h, ← Int.natCast_emod, Int.toNat_natCast, ← Nat.gcd_rec, Nat.gcd_comm]

-- Record q(qx - p), s/q and the residues of both denominators modulo n.
-- The last two coordinates stabilize on any convergent subsequence.
private abbrev DataPt := ℝ × ℝ × ℤ × ℤ

private def box (n : ℕ) : Set DataPt :=
  Set.Icc (-(2 * (n : ℝ)), 0, 0, 0) (2 * (n : ℝ), 1, n, n)

private lemma box_compact (n : ℕ) : IsCompact (box n) := isCompact_Icc

private def peaks (n : ℕ) (x : ℝ) (z : DataPt) : Prop :=
  ∃ C : ℕ → BasisPair, Tendsto (fun i => ht (C i)) atTop atTop ∧
    Tendsto (fun i => err (C i) x) atTop (𝓝 z.1) ∧
    Tendsto (fun i => slope (C i)) atTop (𝓝 z.2.1) ∧
    ∀ᶠ i in atTop, tag n (C i) = z.2.2

private lemma extract_peaks {n : ℕ} (hn : 1 ≤ n) {a x : ℝ} (hx : Irrational x)
    (ha : nLagrangeApproximability n x = a) :
    1 ≤ a ∧ ∃ z ∈ box n, peaks n x z ∧ a * |z.1| = weight n z.2.2 := by
  have hd := dirichlet hx n
  have : (near x).NeBot := ⟨fun h => hd (by rw [h]; simp)⟩
  change limsup (fun t => (score n x t : EReal)) (near x) = _ at ha
  have h1 : 1 ≤ a := EReal.coe_le_coe_iff.mp (ha ▸
    le_limsup_of_frequently_le (hd.mono fun _ h => EReal.coe_le_coe_iff.mpr h) :
      (↑(1 : ℝ) : EReal) ≤ (a : EReal))
  refine ⟨h1, ?_⟩
  obtain ⟨t, hsc, htend⟩ := exists_seq_tendsto_limsup
    (u := fun t => (score n x t : EReal)) (f := near x)
  rw [ha] at hsc
  have hs : Tendsto (fun i => score n x (t i)) atTop (𝓝 a) := EReal.tendsto_coe.mp hsc
  choose C hp hq hlo hhi using fun i => makePair (t i)
  have he (i) : ht (C i) = (t i).den := by simp [ht, hq]
  have hc (i) : 0 < ht (C i) := by rw [he]; positivity
  have hq' : Tendsto (fun i => ht (C i)) atTop atTop := by
    simp_rw [he]
    exact (den_large hx).comp htend
  let f (i : ℕ) : DataPt := (err (C i) x, slope (C i), tag n (C i))
  have eq (i) : score n x (t i) * |err (C i) x| = wt n (C i) := by
    have hne : err (C i) x ≠ 0 := by
      rw [err_eq _ (hc i)]
      exact mul_ne_zero (pow_ne_zero _ (hc i).ne') (sub_ne_zero.mpr (hx.ne_rat _))
    have hm := score_eq n (C i) (hc i) x
    rw [rat_make (hp i) (hq i)] at hm
    rw [hm, div_mul_cancel₀ _ (abs_ne_zero.mpr hne)]
  have hb : ∀ᶠ i in atTop, f i ∈ box n := by
    filter_upwards [hs.eventually_const_lt (show (1 : ℝ) / 2 < a by linarith)] with i hi
    have hu : |err (C i) x| ≤ 2 * n := by
      nlinarith [wt_le n hn _ (hc i), eq i, abs_nonneg (err (C i) x)]
    have hv : slope (C i) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by exact_mod_cast hlo i) (hc i).le,
        (div_le_one (hc i)).mpr (by unfold ht; exact_mod_cast (hhi i).le)⟩
    have hn' : 0 < (n : ℤ) := by omega
    exact ⟨⟨(abs_le.mp hu).1, hv.1, Int.emod_nonneg _ hn'.ne', Int.emod_nonneg _ hn'.ne'⟩,
      ⟨(abs_le.mp hu).2, hv.2, (Int.emod_lt_of_pos _ hn').le, (Int.emod_lt_of_pos _ hn').le⟩⟩
  obtain ⟨z, hz, φ, hφ, hlim⟩ := (box_compact n).tendsto_subseq' hb.frequently
  have hr : ∀ᶠ i in atTop, tag n (C (φ i)) = z.2.2 :=
    ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim))
      |>.eventually (p := fun r => r = z.2.2) (by rw [nhds_discrete]; simp)
  refine ⟨z, hz, ⟨C ∘ φ, hq'.comp hφ.tendsto_atTop, (continuous_fst.tendsto _).comp hlim,
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hlim), hr⟩, ?_⟩
  apply tendsto_nhds_unique
    ((hs.comp hφ.tendsto_atTop).mul ((continuous_fst.tendsto _).comp hlim).abs)
  apply tendsto_const_nhds.congr'
  filter_upwards [hr] with i hi
  exact (congrArg (weight n) hi.symm).trans ((weight_tag n _ (hc _)).trans (eq _).symm)

private lemma upper_tail {n : ℕ} (hn : 1 ≤ n) {x c : ℝ} (hx : Irrational x)
    (hc : 1 ≤ c) (hl : nLagrangeApproximability n x < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ A, M ≤ ht A → wt n A ≤ c * |err A x| := by
  change limsup (fun t => (score n x t : EReal)) (near x) < _ at hl
  have ev : ∀ᶠ t in near x, score n x t < c :=
    (eventually_lt_of_limsup_lt hl).mono fun _ h => EReal.coe_lt_coe_iff.mp h
  obtain ⟨s, hs, hsub⟩ := ev
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp hs
  obtain ⟨M, hM, hm⟩ : ∃ M : ℝ, 0 < M ∧ (n : ℝ) < M ^ 2 * δ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const hδ
        |>.eventually (eventually_gt_atTop (n : ℝ)))).exists
  refine ⟨M, hM, fun A h => ?_⟩
  have hp := hM.trans_le h
  have hne := sub_ne_zero.mpr (hx.ne_rat (rat A))
  by_cases he : |x - rat A| < δ
  · have hh : score n x (rat A) < c := hsub (a := rat A)
      (hd ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact he, (hx.ne_rat _).symm⟩)
    rw [score_eq n A hp] at hh
    exact ((div_lt_iff₀ (abs_pos.mpr (by rw [err_eq A hp]; positivity))).mp hh).le
  rw [err_eq A hp, abs_mul, abs_of_nonneg (sq_nonneg (ht A))]
  refine (wt_le n hn A hp).trans (hm.le.trans ?_)
  conv_lhs => rw [← one_mul (M ^ 2 * δ)]
  have := le_of_not_gt he
  gcongr

-- At every precision we need an irrational with a controlled limsup and arbitrarily
-- large bases whose approximation data approach a point close to z.
private def Reservoir (n : ℕ) (a : ℝ) (z : DataPt) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ x : ℝ, Irrational x ∧ nLagrangeApproximability n x < ↑(a + δ) ∧
    ∃ w : DataPt, peaks n x w ∧ |w.1 - z.1| < δ ∧ |w.2.1 - z.2.1| < δ ∧ w.2.2 = z.2.2

private lemma reservoir {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ closure (nLagrangeSpectrum n)) :
    1 ≤ a ∧ ∃ z : DataPt, Reservoir n a z ∧ a * |z.1| = weight n z.2.2 := by
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.mp ha
  choose x hx he using fun i => (mem_nLagrangeSpectrum n _).mp (hb i)
  have H := fun i => extract_peaks hn (hx i) (he i)
  refine ⟨ge_of_tendsto hlim (.of_forall fun i => (H i).1), ?_⟩
  choose z hz hp hw using fun i => (H i).2
  obtain ⟨w, -, φ, hφ, h⟩ := (box_compact n).tendsto_subseq hz
  have hu : Tendsto (fun i => (z (φ i)).1) atTop (𝓝 w.1) := (continuous_fst.tendsto _).comp h
  have hv : Tendsto (fun i => (z (φ i)).2.1) atTop (𝓝 w.2.1) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp h)
  have hr : ∀ᶠ i in atTop, (z (φ i)).2.2 = w.2.2 :=
    ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp h)).eventually
      (p := fun r => r = w.2.2)
      (by rw [nhds_discrete]; simp)
  have h' := hlim.comp hφ.tendsto_atTop
  refine ⟨w, ?_, tendsto_nhds_unique (h'.mul hu.abs) (tendsto_const_nhds.congr' ?_)⟩
  · intro δ hδ
    obtain ⟨i, hi, hiu, hiv, hir⟩ := ((h'.eventually_lt_const (lt_add_of_pos_right a hδ)).and
      ((Metric.tendsto_nhds.mp hu δ hδ).and ((Metric.tendsto_nhds.mp hv δ hδ).and hr))).exists
    refine ⟨_, hx (φ i), ?_, _, hp (φ i),
      by rwa [Real.dist_eq] at hiu, by rwa [Real.dist_eq] at hiv, hir⟩
    rw [he]
    exact EReal.coe_lt_coe_iff.mpr hi
  · filter_upwards [hr] with i hi
    exact (congrArg (weight n) hi.symm).trans (hw _).symm

-- The matrix A B⁻¹ sends the columns of B to those of A.
private def move (A B : BasisPair) : BasisPair where
  p := A.p * B.s - A.r * B.q
  q := A.q * B.s - A.s * B.q
  r := A.r * B.p - A.p * B.r
  s := A.s * B.p - A.q * B.r
  det := by
    linear_combination (B.p * B.s - B.q * B.r) * A.det + B.det

private def act (M C : BasisPair) : BasisPair where
  p := M.p * C.p + M.r * C.q
  q := M.q * C.p + M.s * C.q
  r := M.p * C.r + M.r * C.s
  s := M.q * C.r + M.s * C.s
  det := by
    linear_combination (M.p * M.s - M.q * M.r) * C.det + M.det

private lemma move_act (A B : BasisPair) : act (move A B) B = A := by
  obtain ⟨p, q, r, s, h⟩ := A
  dsimp [act, move]
  congr 1
  · linear_combination p * B.det
  · linear_combination q * B.det
  · linear_combination r * B.det
  · linear_combination s * B.det

private lemma act_surj (M D : BasisPair) : ∃ C, act M C = D := by
  let N : BasisPair := ⟨M.s, -M.q, -M.r, M.p, by linear_combination M.det⟩
  refine ⟨act N D, ?_⟩
  obtain ⟨p, q, r, s, h⟩ := D
  unfold act
  dsimp [N]
  congr 1
  · linear_combination p * M.det
  · linear_combination q * M.det
  · linear_combination r * M.det
  · linear_combination s * M.det

private lemma tag_act {n : ℕ} {A B : BasisPair} (hab : tag n A = tag n B) (C : BasisPair) :
    tag n (act (move A B) C) = tag n C := by
  have hq : A.q ≡ B.q [ZMOD n] := congrArg Prod.fst hab
  have hs : A.s ≡ B.s [ZMOD n] := congrArg Prod.snd hab
  have hc : (move A B).q ≡ 0 [ZMOD n] := by
    refine ((hq.mul_right B.s).sub (hs.mul_right B.q)).trans ?_
    rw [mul_comm, sub_self]
  have hd : (move A B).s ≡ 1 [ZMOD n] := by
    refine ((hs.mul_right B.p).sub (hq.mul_right B.r)).trans ?_
    rw [mul_comm, B.det]
  have aux (p q : ℤ) : (move A B).q * p + (move A B).s * q ≡ q [ZMOD n] := by
    simpa using (hc.mul_right p).add (hd.mul_right q)
  exact Prod.ext (aux C.p C.q) (aux C.r C.s)

private def scale (M : BasisPair) (x : ℝ) : ℝ := ht M * x + M.s

private def imagePt (M : BasisPair) (x : ℝ) : ℝ :=
  (M.p * x + M.r) / scale M x

private lemma height_act (M C : BasisPair) (x : ℝ) :
    ht (act M C) = scale M x * ht C - ht M * (ht C * x - C.p) := by
  simp only [act, scale, ht, Int.cast_add, Int.cast_mul]
  ring

private lemma linear_act (M C : BasisPair) {x : ℝ} (h : 0 < scale M x) :
    scale M x * (ht (act M C) * imagePt M x - (act M C).p) = ht C * x - C.p := by
  have hd : (M.p : ℝ) * M.s - ht M * M.r = 1 := by
    unfold ht
    exact_mod_cast M.det
  rw [imagePt, mul_sub, mul_left_comm, mul_div_cancel₀ _ h.ne']
  simp only [scale, act, ht, Int.cast_add, Int.cast_mul] at hd ⊢
  linear_combination ((C.q : ℝ) * x - C.p) * hd

private lemma err_act (M C : BasisPair) {x : ℝ} (h : 0 < scale M x) :
    err (act M C) (imagePt M x) =
      err C x - ht M / scale M x * (ht C * x - C.p) ^ 2 := by
  have e := linear_act M C h
  rw [err, (eq_div_iff h.ne').mpr ((mul_comm _ _).trans e), height_act M C x, err]
  field_simp

private lemma slope_act (M C : BasisPair) (hc : 0 < ht C) (hd : 0 < ht (act M C)) :
    slope (act M C) = slope C - ht M / ht C / ht (act M C) := by
  have he : (C.p : ℝ) * C.s - ht C * C.r = 1 := by
    unfold ht
    exact_mod_cast C.det
  unfold slope
  field_simp
  simp only [act, ht, Int.cast_add, Int.cast_mul] at he ⊢
  linear_combination -(M.q : ℝ) * he

private lemma move_scale {A B : BasisPair} (ha : 0 < ht A) (hb : 0 < ht B) (x : ℝ) :
    scale (move A B) x = ht A / ht B * (1 + (slope B - slope A) * err B x) := by
  have hd : (B.p : ℝ) * B.s - (B.q : ℝ) * B.r = 1 := by exact_mod_cast B.det
  unfold slope err
  field_simp
  simp only [scale, ht, move, Int.cast_mul, Int.cast_sub]
  linear_combination (A.q : ℝ) * hd

private lemma move_q {A B : BasisPair} (ha : 0 < ht A) (hb : 0 < ht B) :
    ht (move A B) = ht A * ht B * (slope B - slope A) := by
  unfold slope
  field_simp
  simp only [ht, move, Int.cast_sub, Int.cast_mul]
  ring

private lemma move_err {A B : BasisPair} (ha : 0 < ht A) (hb : 0 < ht B) {x : ℝ}
    (h : 0 < scale (move A B) x) :
    err A (imagePt (move A B) x) = err B x / (1 + (slope B - slope A) * err B x) := by
  have e := linear_act (move A B) B h
  rw [move_act, move_scale ha hb] at e
  have hk : 0 < 1 + (slope B - slope A) * err B x := by
    rw [move_scale ha hb] at h
    exact pos_of_mul_pos_right h (by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hb.ne'] at e
  rw [eq_div_iff hk.ne', err, err]
  unfold err at e
  linear_combination e

private lemma linear_error_tendsto {A : ℕ → BasisPair} {x u : ℝ}
    (hq : Tendsto (fun i => ht (A i)) atTop atTop)
    (herr : Tendsto (fun i => err (A i) x) atTop (𝓝 u)) :
    Tendsto (fun i => ht (A i) * x - (A i).p) atTop (𝓝 0) := by
  apply (herr.div_atTop hq).congr'
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  rw [err, mul_div_cancel_left₀ _ hi.ne']

private lemma transport {n : ℕ} {x : ℝ} {z : DataPt} (hp : peaks n x z)
    {A B : BasisPair} (hab : tag n A = tag n B) (h : 0 < scale (move A B) x) :
    peaks n (imagePt (move A B) x) z := by
  obtain ⟨C, hc, hu, hv, hr⟩ := hp
  let M := move A B
  have he := linear_error_tendsto hc hu
  have hd : Tendsto (fun i => ht (act M (C i))) atTop atTop := by
    simp_rw [height_act M _ x]
    exact (hc.const_mul_atTop h).atTop_add ((he.const_mul (ht M)).neg) |>.congr
      fun _ => (sub_eq_add_neg _ _).symm
  refine ⟨fun i => act M (C i), hd, ?_, ?_, ?_⟩
  · change Tendsto (fun i => err (act M (C i)) (imagePt M x)) _ _
    simp_rw [err_act M _ h]
    simpa using hu.sub ((he.pow 2).const_mul (ht M / scale M x))
  · have ht' := (tendsto_const_nhds (x := ht M) |>.div_atTop hc).div_atTop hd
    apply (show Tendsto _ _ (𝓝 z.2.1) by simpa using hv.sub ht').congr'
    filter_upwards [hc.eventually (eventually_gt_atTop 0),
      hd.eventually (eventually_gt_atTop 0)] with i hi hj
    exact (slope_act M (C i) hi hj).symm
  · filter_upwards [hr] with i hi
    exact (tag_act hab _).trans hi

-- A small mismatch between slopes produces a uniformly small relative error
-- for every good approximation above the joining height.
private lemma tolerances (n : ℕ) (a u ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d t : ℝ, |d| < 2 * δ → |t - u| < δ →
      let k := 1 + d * t
      0 < k ∧ k < 2 ∧ |t / k - u| < ε / 2 ∧ |d * k| * n < 1 / 2 ∧
        (a + δ) * (1 + |d * k| * n) < a + ε := by
  let f : ℝ × ℝ × ℝ → ℝ := fun p => 1 + p.1 * p.2.1
  let p : ℝ × ℝ × ℝ := (0, u, 0)
  have hf : ContinuousAt f p := by unfold f; fun_prop
  have hfp : f p = 1 := by simp [f, p]
  have hv : ContinuousAt (fun q => |q.2.1 / f q - u|) p := by
    have hn : f p ≠ 0 := by rw [hfp]; norm_num
    fun_prop
  have hb : ContinuousAt (fun q => |q.1 * f q| * (n : ℝ)) p := by fun_prop
  have hc : ContinuousAt (fun q => (a + q.2.2) * (1 + |q.1 * f q| * (n : ℝ))) p := by
    fun_prop
  have ev := (hf.eventually_const_lt (show 0 < f p by rw [hfp]; norm_num)).and
    ((hf.eventually_lt_const (show f p < 2 by rw [hfp]; norm_num)).and
      ((hv.eventually_lt_const (show |p.2.1 / f p - u| < ε / 2 by
        rw [hfp]; simp [p, he])).and
        ((hb.eventually_lt_const (show |p.1 * f p| * (n : ℝ) < 1 / 2 by simp [p])).and
          (hc.eventually_lt_const
            (show (a + p.2.2) * (1 + |p.1 * f p| * (n : ℝ)) < a + ε by simp [p, he])))))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨r / 3, by positivity, fun d t hd ht => h (y := (d, t, r / 3)) ?_⟩
  simp only [p, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
  exact ⟨by linarith, by linarith, by rw [abs_of_pos (by positivity)]; linarith⟩

private lemma relative {A B C : BasisPair} {x : ℝ} (ha : 0 < ht A) (hb : 0 < ht B)
    (hs : 0 < scale (move A B) x) (hD : ht A ≤ ht (act (move A B) C)) :
    let M := move A B
    let D := act M C
    let y := imagePt M x
    let k := 1 + (slope B - slope A) * err B x
    let R := 1 + (slope B - slope A) * k * ((ht A / ht D) ^ 2 * err D y)
    ht C * scale M x = ht D * R ∧ err C x = R * err D y := by
  intro M D y k R
  have hd : 0 < ht D := ha.trans_le hD
  have h1 : ht M * scale M x = ht A ^ 2 * (slope B - slope A) * k := by
    dsimp [M, k]
    rw [move_scale ha hb, move_q ha hb]
    field_simp
  have h2 : ht C * scale M x = ht D * R := by
    have he : ht D = scale M x * ht C - ht M * (scale M x * (ht D * y - D.p)) := by
      rw [linear_act M C hs]
      exact height_act M C x
    dsimp only [R]
    rw [err]
    rw [← mul_assoc (ht M)] at he
    rw [h1] at he
    field_simp
    linear_combination -he
  refine ⟨h2, ?_⟩
  have he : scale M x * (ht D * y - D.p) = ht C * x - C.p := linear_act M C hs
  rw [err, err, ← he, ← mul_assoc, h2]
  ring

private lemma transfer {n : ℕ} (hn : 1 ≤ n) {a δ ε : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ)
    (he : 0 < ε) {A B : BasisPair} (hA : 0 < ht A) (hB : 0 < ht B)
    (hab : tag n A = tag n B) {x : ℝ}
    (bound : ∀ C, ht B / 4 ≤ ht C → wt n C ≤ (a + δ) * |err C x|)
    (small : let d := slope B - slope A
             let k := 1 + d * err B x
             0 < k ∧ k < 2 ∧ |d * k| * n < 1 / 2 ∧ (a + δ) * (1 + |d * k| * n) < a + ε)
    (D : BasisPair) (hd : ht A ≤ ht D) :
    wt n D ≤ (a + ε) * |err D (imagePt (move A B) x)| := by
  obtain ⟨C, rfl⟩ := act_surj (move A B) D
  let M := move A B
  let y := imagePt M x
  let D := act M C
  let d := slope B - slope A
  let k := 1 + d * err B x
  have hk : 0 < k := small.1
  have hs : 0 < scale M x := by rw [move_scale hA hB]; exact mul_pos (by positivity) hk
  have hp : 0 < ht D := hA.trans_le hd
  by_cases hbad : (n : ℝ) ≤ |err D y|
  · exact (wt_le n hn D hp).trans (hbad.trans (le_mul_of_one_le_left
      (abs_nonneg _) (by linarith)))
  let R := 1 + d * k * ((ht A / ht D) ^ 2 * err D y)
  have hr : |R - 1| ≤ |d * k| * n := by
    dsimp only [R]
    rw [add_sub_cancel_left, abs_mul, abs_mul ((ht A / ht D) ^ 2),
      abs_of_nonneg (sq_nonneg (ht A / ht D))]
    have hle : ht A / ht D ≤ 1 := (div_le_one hp).mpr hd
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (by positivity) hle)).trans (le_of_not_ge hbad)) (abs_nonneg _)
  have hR : 1 / 2 < R := by linarith [(abs_lt.mp (hr.trans_lt small.2.2.1)).1]
  obtain ⟨hq, hu⟩ := relative (C := C) hA hB hs hd
  change ht C * scale M x = ht D * R at hq
  have hc : ht B / 4 ≤ ht C := by
    rw [← mul_le_mul_iff_left₀ hs, hq, move_scale hA hB]
    calc
      _ = ht A * k / 4 := by dsimp [k, d]; field_simp
      _ ≤ ht A * (1 / 2) := by nlinarith [show k < 2 from small.2.1]
      _ ≤ ht D * R := mul_le_mul hd hR.le (by norm_num) hp.le
  have hw : wt n D = wt n C := by
    rw [← weight_tag n D hp, ← weight_tag n C (by linarith), tag_act hab]
  rw [hw]
  refine (bound C hc).trans ?_
  change err C x = R * err D y at hu
  rw [hu, abs_mul, abs_of_pos (show 0 < R by linarith), ← mul_assoc]
  have hle : R ≤ 1 + |d * k| * n := by linarith [(abs_le.mp hr).2]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hle
    (show 0 ≤ a + δ by linarith)).trans small.2.2.2.le) (abs_nonneg _)

private lemma sample {n : ℕ} {x : ℝ} {w z : DataPt} (hp : peaks n x w)
    {ε δ : ℝ} (hu : |w.1 - z.1| < ε) (hv : |w.2.1 - z.2.1| < δ)
    (hr : w.2.2 = z.2.2) (m : ℝ) :
    ∃ A, m < ht A ∧ tag n A = z.2.2 ∧ |err A x - z.1| < ε ∧ |slope A - z.2.1| < δ := by
  obtain ⟨C, hc, he, hs, ht⟩ := hp
  obtain ⟨i, hi, hi', hiu, hiv⟩ := ((hc.eventually (eventually_gt_atTop m)).and
    (ht.and (((he.sub_const z.1).abs.eventually_lt_const hu).and
      ((hs.sub_const z.2.1).abs.eventually_lt_const hv)))).exists
  exact ⟨C i, hi, hi'.trans hr, hiu, hiv⟩

private def band (A : BasisPair) (u ε : ℝ) : Set ℝ :=
  {x | |err A x - u| ≤ ε}

private lemma vary {A D : BasisPair} {x y u ε : ℝ} (hx : x ∈ band D u ε)
    (hy : y ∈ band D u ε) {b : ℝ} (hb : 0 ≤ b)
    (hd : ht A ^ 2 ≤ b * ht D ^ 2) :
    |err A x - err A y| ≤ b * (2 * ε) := by
  have he (C : BasisPair) : |err C x - err C y| = ht C ^ 2 * |x - y| := by
    rw [show err C x - err C y = ht C ^ 2 * (x - y) by unfold err; ring,
      abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h : |err D x - err D y| ≤ 2 * ε :=
    (abs_sub_le _ u _).trans (by rw [abs_sub_comm u, two_mul]; exact add_le_add hx hy)
  rw [he D] at h
  rw [he A]
  exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hb)

private def ready (n : ℕ) (z : DataPt) (δ : ℝ) (A : BasisPair) : Prop :=
  1 ≤ ht A ∧ tag n A = z.2.2 ∧ |slope A - z.2.1| < δ

-- Nest the next interval inside the current one and control every intermediate
-- denominator throughout the smaller interval. This keeps the final limsup at most a.
private def link (n : ℕ) (a u ε η : ℝ) (A D : BasisPair) : Prop :=
  2 * ht A ≤ ht D ∧ band D u η ⊆ band A u ε ∧
    ∀ x ∈ band D u η, ∀ C, ht A ≤ ht C → ht C ≤ ht D →
      wt n C ≤ (a + ε) * (|err C x| + 2 * ε)

private lemma join_bands {n : ℕ} {a u ε η y : ℝ} {A D : BasisPair} (ha : 1 ≤ a)
    (he : 0 < ε) (hl : η ≤ ε) (hp : 0 < ht A) (hd : 2 * ht A ≤ ht D)
    (hy : |err A y - u| < ε / 2) (hy' : y ∈ band D u η)
    (bound : ∀ C, ht A ≤ ht C → wt n C ≤ (a + ε) * |err C y|) :
    link n a u ε η A D := by
  refine ⟨hd, ?_, ?_⟩
  · intro x hx
    have h := vary (A := A) hx hy' (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ht A) hd 2])
    exact (abs_sub_le (err A x) (err A y) u).trans (by linarith)
  · intro x hx C hc hc'
    have h := vary (A := C) hy' hx zero_le_one
      (by rw [one_mul]; exact pow_le_pow_left₀ (hp.le.trans hc) hc' _)
    refine (bound C hc).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h' := abs_sub_le (err C y) (err C x) 0
    rw [sub_zero, sub_zero] at h'
    linarith

private lemma next_basis {n : ℕ} {a : ℝ} {z : DataPt} (hn : 1 ≤ n) (ha : 1 ≤ a)
    (hz : Reservoir n a z) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A, ready n z δ A → ∀ η ρ : ℝ, 0 < η → η ≤ ε → 0 < ρ →
      ∃ D, ready n z ρ D ∧ link n a z.1 ε η A D := by
  obtain ⟨δ, hδ, htol⟩ := tolerances n a z.1 ε he
  refine ⟨δ, hδ, fun A hA η ρ hη hle hρ => ?_⟩
  let r := min δ (min η ρ)
  obtain ⟨x, hx, hl, w, hw, hu, hv, hr⟩ := hz r (by dsimp [r]; positivity)
  have hrδ : r ≤ δ := min_le_left _ _
  have hrη : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m, hm, bound⟩ := upper_tail hn hx (show 1 ≤ a + δ by linarith)
    (hl.trans_le (EReal.coe_le_coe_iff.mpr (by linarith)))
  obtain ⟨B, hB, hb, hbu, hbv⟩ := sample hw hu hv hr (4 * m)
  have hap : 0 < ht A := zero_lt_one.trans_le hA.1
  have hbp : 0 < ht B := by linarith
  have hab := hA.2.1.trans hb.symm
  have hd : |slope B - slope A| < 2 * δ := by
    refine (abs_sub_le _ z.2.1 _).trans_lt ?_
    rw [abs_sub_comm z.2.1]
    linarith [hA.2.2]
  obtain ⟨hk, hk', hjoin, hsmall⟩ := htol _ _ hd (hbu.trans_le hrδ)
  have hs : 0 < scale (move A B) x := by
    rw [move_scale hap hbp]
    exact mul_pos (by positivity) hk
  have hp := transport hw hab hs
  obtain ⟨D, hD, hd', hdu, hdv⟩ := sample hp (hu.trans_le hrη) (hv.trans_le hrρ) hr (2 * ht A)
  refine ⟨D, ⟨by linarith [hA.1], hd', hdv⟩,
    join_bands ha he hle hap hD.le ?_ (show imagePt (move A B) x ∈ band D z.1 η from hdu.le)
      (transfer hn ha hδ he hap hbp hab (fun C hc => bound C (by linarith))
        ⟨hk, hk', hsmall⟩)⟩
  rwa [move_err hap hbp hs]

private lemma chain {n : ℕ} {a : ℝ} {z : DataPt} (hn : 1 ≤ n) (ha : 1 ≤ a)
    (hz : Reservoir n a z) (e : ℕ → ℝ) (he : ∀ i, 0 < e i) (hm : Antitone e) :
    ∃ A : ℕ → BasisPair, (∀ i, 1 ≤ ht (A i) ∧ tag n (A i) = z.2.2) ∧
      ∀ i, link n a z.1 (e i) (e (i + 1)) (A i) (A (i + 1)) := by
  choose δ hδ hs using fun i => next_basis hn ha hz (e i) (he i)
  obtain ⟨x, -, -, w, hw, hu, hv, hr⟩ := hz (δ 0) (hδ 0)
  obtain ⟨A, hA, ht, -, hv'⟩ := sample hw hu hv hr 1
  let S (i : ℕ) := {B // ready n z (δ i) B}
  have step (i : ℕ) (B : S i) : ∃ D : S (i + 1),
      link n a z.1 (e i) (e (i + 1)) B.val D.val := by
    obtain ⟨D, hd, hl⟩ := hs i _ B.property _ _ (he (i + 1)) (hm (Nat.le_succ i)) (hδ (i + 1))
    exact ⟨⟨D, hd⟩, hl⟩
  choose f hf using step
  let b : ∀ i, S i := Nat.rec (motive := S) ⟨A, hA.le, ht, hv'⟩ f
  exact ⟨fun i => (b i).val, fun i => ⟨(b i).property.1, (b i).property.2.1⟩,
    fun i => hf i (b i)⟩

private lemma band_interval {A : BasisPair} (hp : 0 < ht A) (u ε : ℝ) :
    band A u ε = Set.Icc ((u - ε) / ht A ^ 2 + rat A) ((u + ε) / ht A ^ 2 + rat A) := by
  ext x
  rw [band, Set.mem_ofPred_eq, err_eq A hp, abs_le, Set.mem_Icc, ← le_sub_iff_add_le,
    ← sub_le_iff_le_add, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> constructor <;> linarith

private lemma common_point {A : ℕ → BasisPair} {u : ℝ} {e : ℕ → ℝ}
    (hp : ∀ i, 0 < ht (A i)) (he : ∀ i, 0 < e i)
    (hs : ∀ i, band (A (i + 1)) u (e (i + 1)) ⊆ band (A i) u (e i)) :
    ∃ x, ∀ i, x ∈ band (A i) u (e i) := by
  have hc (i) : IsCompact (band (A i) u (e i)) := by
    rw [band_interval (hp i)]
    exact isCompact_Icc
  have hn (i) : (band (A i) u (e i)).Nonempty := by
    rw [band_interval (hp i)]
    apply Set.nonempty_Icc.mpr
    gcongr
    linarith [he i]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => band (A i) u (e i)) hs hn (hc 0) (fun i => (hc i).isClosed)
  exact ⟨x, Set.mem_iInter.mp hx⟩

private lemma heights_diverge {A : ℕ → BasisPair} (hp : ∀ i, 1 ≤ ht (A i))
    (hg : ∀ i, 2 * ht (A i) ≤ ht (A (i + 1))) :
    Tendsto (fun i => ht (A i)) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro i
  induction i with
  | zero => simp only [Nat.cast_zero]; linarith [hp 0]
  | succ i ih => rw [Nat.cast_succ]; linarith [hp i, hg i]

private lemma irrational_limit {A : ℕ → BasisPair} {x u : ℝ} (hu : u ≠ 0)
    (hq : Tendsto (fun i => ht (A i)) atTop atTop)
    (herr : Tendsto (fun i => err (A i) x) atTop (𝓝 u)) : Irrational x := by
  have hl := linear_error_tendsto hq herr
  obtain ⟨k, hk⟩ := eventually_atTop.mp (herr.eventually_ne hu)
  apply irrational_of_tendsto_int_linear_forms (q := fun i => (A (i + k)).q)
    (p := fun i => (A (i + k)).p)
  · simpa only [abs_zero, Function.comp_apply, ht] using (hl.comp (tendsto_add_atTop_nat k)).abs
  · intro i hi
    apply hk (i + k) (Nat.le_add_left _ _)
    exact mul_eq_zero_of_right _ hi

-- Along the chosen bases the rational scores tend to a, since the residue pair is fixed.
private lemma lower_bound {n : ℕ} {a u x : ℝ} {r : ℤ × ℤ} {A : ℕ → BasisPair}
    (hx : Irrational x) (hu : u ≠ 0) (hw : a * |u| = weight n r)
    (hp : ∀ i, 0 < ht (A i)) (hr : ∀ i, tag n (A i) = r)
    (hq : Tendsto (fun i => ht (A i)) atTop atTop)
    (herr : Tendsto (fun i => err (A i) x) atTop (𝓝 u)) :
    (a : EReal) ≤ nLagrangeApproximability n x := by
  have htend : Tendsto (fun i => (rat (A i) : ℝ)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h := ((herr.div_atTop hq).div_atTop hq).abs
    rw [abs_zero] at h
    apply h.congr
    intro i
    rw [err_eq _ (hp i), Real.dist_eq, abs_sub_comm _ x]
    congr 1
    have := hp i
    field_simp
  have hs : Tendsto (fun i => score n x (rat (A i))) atTop (𝓝 a) := by
    rw [← mul_div_cancel_right₀ a (abs_ne_zero.mpr hu), hw]
    apply (tendsto_const_nhds.div herr.abs (abs_ne_zero.mpr hu)).congr
    intro i
    rw [Pi.div_apply, score_eq n _ (hp i), ← weight_tag n _ (hp i), hr]
  exact (EReal.tendsto_coe.mpr hs).limsup_eq.ge.trans
    ((tendsto_rat hx htend).limsup_comp_le_limsup (u := fun t => (score n x t : EReal)))

private lemma bracket_height {A : ℕ → BasisPair} (hq : Tendsto (fun i => ht (A i)) atTop atTop)
    {i : ℕ} {b : ℝ} (hb : ht (A i) ≤ b) :
    ∃ j, i ≤ j ∧ ht (A j) ≤ b ∧ b ≤ ht (A (j + 1)) := by
  by_contra! h
  have hl (j) (hj : i ≤ j) : ht (A j) ≤ b := by
    induction j, hj using Nat.le_induction with
    | base => exact hb
    | succ j hj ih => exact (h j hj ih).le
  obtain ⟨j, hj, hj'⟩ := ((eventually_ge_atTop i).and
    (hq.eventually (eventually_gt_atTop b))).exists
  exact (hl j hj).not_gt hj'

-- The weight is at least one, so an additive error can be absorbed in the score bound.
private lemma absorb_error {w b c ε t : ℝ} (hw : 1 ≤ w) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < ε) (hs : b * (1 + c * ε) < c) (h : w ≤ b * (t + ε)) :
    w ≤ c * t := by
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [mul_le_mul_of_nonneg_right hs.le (zero_le_one.trans hw),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ b * c * ε by positivity),
    mul_le_mul_of_nonneg_left h hc.le]

private lemma upper_bound {n : ℕ} {a x u : ℝ} {A : ℕ → BasisPair} {e : ℕ → ℝ}
    (ha : 1 ≤ a) (hx : Irrational x) (he : ∀ i, 0 < e i) (hl : Tendsto e atTop (𝓝 0))
    (hq : Tendsto (fun i => ht (A i)) atTop atTop)
    (hs : ∀ i, link n a u (e i) (e (i + 1)) (A i) (A (i + 1)))
    (hx' : ∀ i, x ∈ band (A i) u (e i)) :
    nLagrangeApproximability n x ≤ a := by
  change limsup (fun t => (score n x t : EReal)) (near x) ≤ _
  refine (limsup_le_iff).mpr fun b hb => ?_
  obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real hb
  have hac := EReal.coe_lt_coe_iff.mp hc
  have hc' : 0 < c := by linarith
  have hlim : Tendsto (fun i => (a + e i) * (1 + c * (2 * e i))) atTop (𝓝 a) := by
    simpa using (hl.const_add a).mul (((hl.const_mul 2).const_mul c).const_add 1)
  obtain ⟨i, hi⟩ := eventually_atTop.mp (hlim.eventually_lt_const hac)
  filter_upwards [(den_large hx).eventually (eventually_ge_atTop (ht (A i)))] with t ht'
  obtain ⟨C, hp, hq', -, -⟩ := makePair t
  have hd : ht C = (t.den : ℝ) := by simp [ht, hq']
  have hC : 0 < ht C := by rw [hd]; positivity
  obtain ⟨j, hj, hj₁, hj₂⟩ := bracket_height hq (i := i) (b := ht C) (by rwa [hd])
  have hw : 1 ≤ wt n C := by
    rw [wt_eq n C hC]
    exact_mod_cast Nat.gcd_pos_of_pos_left n (rat C).pos
  have h := (hs j).2.2 x (hx' _) C hj₁ hj₂
  refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) hcb
  rw [← rat_make hp hq', score_eq n C hC, div_le_iff₀]
  · exact absorb_error hw (by linarith [he j]) hc' (by have := he j; positivity) (hi j hj) h
  · rw [err_eq C hC]
    exact abs_pos.mpr (mul_ne_zero (pow_ne_zero _ hC.ne') (sub_ne_zero.mpr (hx.ne_rat _)))

end

@[expose] public section

/-- **The $n$-Lagrange spectrum is closed.** For every integer $n \ge 1$, the $n$-Lagrange spectrum
$L_n$ is a closed subset of $\mathbb{R}$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 19 (`integers-2025-A47-prop-19`). -/
public theorem isClosed_nLagrangeSpectrum (n : ℕ) (hn : 1 ≤ n) :
    IsClosed (nLagrangeSpectrum n)
    := by
  apply isClosed_of_closure_subset
  intro a h
  obtain ⟨ha, z, hz, hw⟩ := reservoir hn h
  have hu : z.1 ≠ 0 := by
    have hp : 0 < weight n z.2.2 := by
      unfold weight
      exact_mod_cast Nat.gcd_pos_of_pos_right _ hn
    intro h0
    rw [← hw, h0, abs_zero, mul_zero] at hp
    exact lt_irrefl _ hp
  let e (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have he (i) : 0 < e i := by unfold e; positivity
  have hm : Antitone e := by
    intro i j hij
    unfold e
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hl : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨A, hA, hs⟩ := chain hn ha hz e he hm
  have hp (i) : 0 < ht (A i) := zero_lt_one.trans_le (hA i).1
  have hq := heights_diverge (A := A) (fun i => (hA i).1) (fun i => (hs i).1)
  obtain ⟨x, hx⟩ := common_point (u := z.1) hp he (fun i => (hs i).2.1)
  have herr : Tendsto (fun i => err (A i) x) atTop (𝓝 z.1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hl.eventually_lt_const hε] with i hi
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hx i) hi
  have hirr := irrational_limit hu hq herr
  exact (mem_nLagrangeSpectrum n a).mpr ⟨x, hirr, le_antisymm
    (upper_bound ha hirr he hl hq hs hx)
    (lower_bound hirr hu hw hp (fun i => (hA i).2) hq herr)⟩

end

end MetaMathlibExt
