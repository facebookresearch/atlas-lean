/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sign changes of real functions that are polynomial along coordinate lines
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoSign

open Polynomial Set

/-- For a real polynomial `P` with `a < b`, `P(a) > 0` and `P(b) < 0`, some point of `[a,b]` has
both positive and negative values of `P` arbitrarily close to it in the interval. -/
private lemma sign_change_local (P : ℝ[X]) {a b : ℝ} (hab : a < b) (ha : 0 < P.eval a)
    (hb : P.eval b < 0) :
    ∃ t₀ ∈ Icc a b, ∀ δ > 0, ∃ ta ∈ Icc a b, ∃ tb ∈ Icc a b,
      |ta - t₀| < δ ∧ |tb - t₀| < δ ∧ 0 < P.eval ta ∧ P.eval tb < 0 := by
  set S := {t ∈ Icc a b | 0 < P.eval t} with hS
  have haS : a ∈ S := ⟨⟨le_rfl, hab.le⟩, ha⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hSbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  set t₀ := sSup S
  have ht₀a : a ≤ t₀ := le_csSup hSbdd haS
  have ht₀b : t₀ ≤ b := csSup_le hSne fun t ht => ht.1.2
  have hcont : Continuous fun t => P.eval t := P.continuous
  have h0 : 0 ≤ P.eval t₀ := by
    have hmem : t₀ ∈ closure S := csSup_mem_closure hSne hSbdd
    have hcl : closure S ⊆ {t | 0 ≤ P.eval t} :=
      closure_minimal (fun t ht => ht.2.le) (isClosed_le continuous_const hcont)
    exact hcl hmem
  have hle : ∀ t ∈ Ioc t₀ b, P.eval t ≤ 0 := by
    intro t ht
    by_contra h
    push Not at h
    have : t ≤ t₀ := le_csSup hSbdd ⟨⟨by linarith [ht.1], ht.2⟩, h⟩
    linarith [ht.1]
  have htb : t₀ < b := by
    rcases eq_or_lt_of_le ht₀b with h | h
    · rw [h] at h0; linarith
    · exact h
  refine ⟨t₀, ⟨ht₀a, ht₀b⟩, fun δ hδ => ?_⟩
  obtain ⟨ta, hta, hta'⟩ := exists_lt_of_lt_csSup hSne (show t₀ - δ < t₀ by linarith)
  have htat : ta ≤ t₀ := le_csSup hSbdd hta
  have hneg : ∃ tb ∈ Ioo t₀ (min (t₀ + δ) b), P.eval tb < 0 := by
    by_contra hcon
    push Not at hcon
    have hzero : Ioo t₀ (min (t₀ + δ) b) ⊆ {t | P.IsRoot t} := by
      intro t ht
      have h1 := hle t ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩
      exact le_antisymm h1 (hcon t ht)
    have hinf : (Ioo t₀ (min (t₀ + δ) b)).Infinite :=
      Ioo_infinite (lt_min (by linarith) htb)
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono hzero)
    rw [hP0, eval_zero] at ha
    exact lt_irrefl _ ha
  obtain ⟨tb, htb', htbneg⟩ := hneg
  have h2 := min_le_left (t₀ + δ) b
  have h3 := min_le_right (t₀ + δ) b
  refine ⟨ta, hta.1, tb, ⟨by linarith [htb'.1], by linarith [htb'.2]⟩, ?_, ?_, hta.2, htbneg⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith [htb'.1, htb'.2]

/-- Functions that are polynomial along every coordinate line. -/
def LinePoly {m : ℕ} (g : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ (y : Fin m → ℝ) (i : Fin m), ∃ P : ℝ[X], ∀ t, g (Function.update y i t) = P.eval t

/-- First `k` coordinates from `z`, the others from `x`. -/
private def walk {m : ℕ} (x z : Fin m → ℝ) (k : ℕ) : Fin m → ℝ :=
  fun l => if (l : ℕ) < k then z l else x l

private lemma walk_zero {m : ℕ} (x z : Fin m → ℝ) : walk x z 0 = x := by
  funext l; simp [walk]

private lemma walk_full {m : ℕ} (x z : Fin m → ℝ) : walk x z m = z := by
  funext l; simp [walk, l.2]

private lemma walk_succ {m : ℕ} (x z : Fin m → ℝ) (k : ℕ) (hk : k < m) :
    walk x z (k + 1) = Function.update (walk x z k) ⟨k, hk⟩ (z ⟨k, hk⟩) := by
  funext l
  by_cases h : (l : ℕ) = k
  · have hl : l = ⟨k, hk⟩ := Fin.ext h
    subst hl
    simp [walk]
  · have hl : l ≠ ⟨k, hk⟩ := fun e => h (by rw [e])
    rw [Function.update_of_ne hl]
    simp only [walk]
    by_cases h' : (l : ℕ) < k
    · rw [ite_eq_left h', ite_eq_left (by omega)]
    · rw [ite_eq_right h', ite_eq_right (by omega)]

private lemma avoid (P : ℝ[X]) (hP : P ≠ 0) (c r : ℝ) (hr : 0 < r) :
    ∃ t, |t - c| < r ∧ t ≠ 0 ∧ P.eval t ≠ 0 := by
  have hQ : P * X ≠ 0 := mul_ne_zero hP X_ne_zero
  have hfin := Polynomial.finite_setOfPred_isRoot hQ
  have hinf : (Ioo (c - r) (c + r)).Infinite := Ioo_infinite (by linarith)
  obtain ⟨t, ht, htn⟩ := (hinf.sdiff hfin).nonempty
  have htn' : ¬ (P.eval t * t = 0) := by simpa [IsRoot] using htn
  refine ⟨t, ?_, fun h => htn' (by rw [h, mul_zero]), fun h => htn' (by rw [h, zero_mul])⟩
  rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]

private lemma walk_exists {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : LinePoly g) (x y : Fin m → ℝ) {r : ℝ}
    (hr : 0 < r) (hx : g x ≠ 0) (k : ℕ) (hk : k ≤ m) :
    ∃ z : Fin m → ℝ, (∀ l, |z l - y l| < r) ∧ (∀ l, z l ≠ 0) ∧
      ∀ k' ≤ k, g (walk x z k') ≠ 0 := by
  induction k with
  | zero =>
    have h1 : ∀ l, ∃ t, |t - y l| < r ∧ t ≠ 0 ∧ (1 : ℝ[X]).eval t ≠ 0 :=
      fun l => avoid 1 one_ne_zero (y l) r hr
    choose z hz1 hz2 _ using h1
    refine ⟨z, hz1, hz2, fun k' hk' => ?_⟩
    rw [Nat.le_zero.mp hk', walk_zero]; exact hx
  | succ k ih =>
    obtain ⟨z, hz1, hz2, hz3⟩ := ih (by omega)
    set i : Fin m := ⟨k, by omega⟩
    obtain ⟨P, hP⟩ := hg (walk x z k) i
    have hP0 : P ≠ 0 := by
      intro h
      have := hP (walk x z k i)
      rw [Function.update_eq_self, h, eval_zero] at this
      exact hz3 k le_rfl this
    obtain ⟨t, ht1, ht2, ht3⟩ := avoid P hP0 (y i) r hr
    refine ⟨Function.update z i t, fun l => ?_, fun l => ?_, fun k' hk' => ?_⟩
    · by_cases hl : l = i
      · subst hl; simpa using ht1
      · rw [Function.update_of_ne hl]; exact hz1 l
    · by_cases hl : l = i
      · subst hl; simpa using ht2
      · rw [Function.update_of_ne hl]; exact hz2 l
    · have hsame : ∀ k'' ≤ k, walk x (Function.update z i t) k'' = walk x z k'' := by
        intro k'' hk''
        funext l
        simp only [walk]
        by_cases h : (l : ℕ) < k''
        · have hl : l ≠ i := fun e => by rw [e] at h; simp [i] at h; omega
          rw [ite_eq_left h, ite_eq_left h, Function.update_of_ne hl]
        · rw [ite_eq_right h, ite_eq_right h]
      rcases Nat.lt_or_ge k' (k + 1) with h | h
      · rw [hsame k' (by omega)]; exact hz3 k' (by omega)
      · have hk'' : k' = k + 1 := by omega
        subst hk''
        rw [walk_succ _ _ k (by omega), hsame k le_rfl]
        have e : (Function.update z i t) ⟨k, by omega⟩ = t := Function.update_self i t z
        rw [e]
        rw [← hP t] at ht3
        exact ht3

/-- For `m ≥ 1`, if `g` is polynomial along coordinate lines, positive at a point with all
coordinates nonzero and negative throughout an open coordinate box of positive radius, there is a
coordinate segment with nonzero endpoint coordinates and opposite strict signs. -/
private lemma sign_walk {m : ℕ} (hm : 1 ≤ m) {g : (Fin m → ℝ) → ℝ} (hg : LinePoly g)
    {x y : Fin m → ℝ} (hx : 0 < g x) (hxc : ∀ l, x l ≠ 0) {r : ℝ} (hr : 0 < r)
    (hy : ∀ z : Fin m → ℝ, (∀ l, |z l - y l| < r) → g z < 0) :
    ∃ v : Fin m → ℝ, ∃ i : Fin m, ∃ t₁ : ℝ, (∀ l, v l ≠ 0) ∧ t₁ ≠ 0 ∧ 0 < g v ∧
      g (Function.update v i t₁) < 0 := by
  classical
  obtain ⟨z, hz1, hz2, hz3⟩ := walk_exists hg x y hr hx.ne' m le_rfl
  have hzneg : g z < 0 := hy z hz1
  have hex : ∃ k, k < m ∧ g (walk x z (k + 1)) < 0 :=
    ⟨m - 1, by omega, by rw [Nat.sub_add_cancel hm, walk_full]; exact hzneg⟩
  have hk₀ := Nat.find_spec hex
  have hpos : 0 < g (walk x z (Nat.find hex)) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, walk_zero]; exact hx
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at hmin
      have h1 := hmin (by omega)
      rw [Nat.sub_add_cancel h] at h1
      exact lt_of_le_of_ne h1 (Ne.symm (hz3 _ (by omega)))
  refine ⟨walk x z (Nat.find hex), ⟨Nat.find hex, hk₀.1⟩, z ⟨Nat.find hex, hk₀.1⟩,
    fun l => ?_, hz2 _, hpos, ?_⟩
  · simp only [walk]
    split_ifs
    · exact hz2 l
    · exact hxc l
  · rw [← walk_succ]; exact hk₀.2

/-- Euclidean length of a real point. -/
noncomputable def en {m : ℕ} (y : Fin m → ℝ) : ℝ := ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖

/-- The Euclidean length of a real vector is the square root of its sum of squares. -/
lemma en_eq {m : ℕ} (y : Fin m → ℝ) : en y = √(∑ l, y l ^ 2) := by
  rw [en, EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [Real.norm_eq_abs, sq_abs]

/-- Scaling a real vector by `c ≥ 0` scales its Euclidean length by `c`. -/
lemma en_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (y : Fin m → ℝ) : en (c • y) = c * en y := by
  rw [en, en, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc]

/-- The absolute value of a real coordinate is at most the vector's Euclidean length. -/
lemma abs_le_en {m : ℕ} (y : Fin m → ℝ) (l : Fin m) : |y l| ≤ en y := by
  simpa only [en, PiLp.toLp_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (WithLp.toLp 2 y) l

private lemma en_update_sub {m : ℕ} (y : Fin m → ℝ) (i : Fin m) (t t' : ℝ) :
    |en (Function.update y i t) - en (Function.update y i t')| ≤ |t - t'| := by
  have h : (WithLp.toLp 2 (Function.update y i t) : EuclideanSpace ℝ (Fin m)) -
      WithLp.toLp 2 (Function.update y i t') = WithLp.toLp 2 (Pi.single i (t - t')) := by
    rw [← WithLp.toLp_sub]
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [Function.update_of_ne hl, Pi.single_eq_of_ne hl]
  have h2 : ‖(WithLp.toLp 2 (Pi.single i (t - t') : Fin m → ℝ) : EuclideanSpace ℝ (Fin m))‖ =
      |t - t'| := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i (fun l _ hl => by
      simp [Pi.single_eq_of_ne hl]) (by simp)]
    simp [Real.sqrt_sq_eq_abs]
  calc _ ≤ ‖(WithLp.toLp 2 (Function.update y i t) : EuclideanSpace ℝ (Fin m)) -
        WithLp.toLp 2 (Function.update y i t')‖ := abs_norm_sub_norm_le _ _
    _ = |t - t'| := by rw [h, h2]

private lemma update_smul {m : ℕ} (c : ℝ) (y : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    Function.update (c • y) i (c * t) = c • Function.update y i t := by
  funext l
  by_cases hl : l = i
  · subst hl; simp
  · simp [Function.update_of_ne hl]

/-- If `g` is continuous and `s g(x) > 0`, this strict inequality holds on some open coordinate box
of positive radius centred at `x`. -/
lemma ball_of_cont {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hc : Continuous g) {x : Fin m → ℝ}
    {s : ℝ} (hs : 0 < s * g x) : ∃ r > 0, ∀ z : Fin m → ℝ, (∀ l, |z l - x l| < r) →
      0 < s * g z := by
  have hev : ∀ᶠ z in nhds x, 0 < s * g z :=
    (continuous_const.mul hc).continuousAt.eventually (lt_mem_nhds hs)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, hr, fun z hz => h ?_⟩
  rw [dist_pi_lt_iff hr]
  intro l
  rw [Real.dist_eq]; exact hz l

/-- For `m ≥ 2`, a continuous function polynomial along coordinate lines, homogeneous of degree `d`
under positive scaling and taking both signs has a coordinate segment with opposite strict endpoint
signs lying in `7/10 ≤ |y| ≤ 8/10`. -/
lemma robust_segment {m d : ℕ} (hm : 2 ≤ m) {g : (Fin m → ℝ) → ℝ} (hg : LinePoly g)
    (hc : Continuous g) (hhom : ∀ c : ℝ, 0 < c → ∀ y, g (c • y) = c ^ d * g y)
    {xp xm : Fin m → ℝ} (hxp : 0 < g xp) (hxm : g xm < 0) :
    ∃ v : Fin m → ℝ, ∃ i : Fin m, ∃ ta tb : ℝ, ta < tb ∧
      (0 < g (Function.update v i ta) ∧ g (Function.update v i tb) < 0 ∨
        g (Function.update v i ta) < 0 ∧ 0 < g (Function.update v i tb)) ∧
      ∀ t ∈ Icc ta tb, 7 / 10 ≤ en (Function.update v i t) ∧
        en (Function.update v i t) ≤ 8 / 10 := by
  classical
  obtain ⟨rp, hrp, hbp⟩ := ball_of_cont hc (show 0 < 1 * g xp by linarith)
  obtain ⟨rm, hrm, hbm⟩ := ball_of_cont hc (show 0 < (-1) * g xm by linarith)
  have hz : ∀ l, ∃ t, |t - xp l| < rp ∧ t ≠ 0 ∧ (1 : ℝ[X]).eval t ≠ 0 :=
    fun l => avoid 1 one_ne_zero (xp l) rp hrp
  choose z hz1 hz2 _ using hz
  have hgz : 0 < g z := by simpa using hbp z hz1
  obtain ⟨v, i, t₁, hv, -, hgv, hgt⟩ := sign_walk (by omega) hg hgz hz2 hrm
    (fun w hw => by have := hbm w hw; linarith)
  obtain ⟨P, hP⟩ := hg v i
  have hPv : P.eval (v i) = g v := by rw [← hP, Function.update_eq_self]
  -- a sign change of `P` localised at some `t₀`
  have hloc : ∃ t₀ : ℝ, ∀ δ > 0, ∃ p₁ p₂ : ℝ, |p₁ - t₀| < δ ∧ |p₂ - t₀| < δ ∧
      0 < P.eval p₁ ∧ P.eval p₂ < 0 := by
    rcases lt_or_gt_of_ne (show v i ≠ t₁ by
      intro h; rw [← h, Function.update_eq_self] at hgt; linarith) with h | h
    · obtain ⟨t₀, -, ht₀⟩ := sign_change_local P h (by rw [hPv]; exact hgv)
        (by rw [← hP]; exact hgt)
      exact ⟨t₀, fun δ hδ => by
        obtain ⟨ta, -, tb, -, h1, h2, h3, h4⟩ := ht₀ δ hδ
        exact ⟨ta, tb, h1, h2, h3, h4⟩⟩
    · obtain ⟨t₀, -, ht₀⟩ := sign_change_local (-P) h (by rw [eval_neg, ← hP]; linarith)
        (by rw [eval_neg, hPv]; linarith)
      exact ⟨t₀, fun δ hδ => by
        obtain ⟨ta, -, tb, -, h1, h2, h3, h4⟩ := ht₀ δ hδ
        rw [eval_neg] at h3 h4
        exact ⟨tb, ta, h2, h1, by linarith, by linarith⟩⟩
  obtain ⟨t₀, ht₀⟩ := hloc
  obtain ⟨l, hl⟩ : ∃ l : Fin m, l ≠ i := by
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun e => h e.symm⟩
  set e₀ := en (Function.update v i t₀)
  have he₀ : 0 < e₀ := by
    have := abs_le_en (Function.update v i t₀) l
    rw [Function.update_of_ne hl] at this
    exact lt_of_lt_of_le (abs_pos.mpr (hv l)) this
  set c := (3 / 4) / e₀ with hcdef
  have hc0 : 0 < c := by positivity
  obtain ⟨p₁, p₂, hp₁, hp₂, hP₁, hP₂⟩ := ht₀ ((1 / 20) / c) (by positivity)
  have hp12 : p₁ ≠ p₂ := by intro h; rw [h] at hP₁; linarith
  have hval : ∀ p, g (Function.update (c • v) i (c * p)) = c ^ d * P.eval p := by
    intro p; rw [update_smul, hhom c hc0, hP]
  have hcd : 0 < c ^ d := by positivity
  have hnorm : ∀ t, min p₁ p₂ ≤ t → t ≤ max p₁ p₂ →
      7 / 10 ≤ en (Function.update (c • v) i (c * t)) ∧
        en (Function.update (c • v) i (c * t)) ≤ 8 / 10 := by
    intro t ht1 ht2
    rw [update_smul, en_smul hc0.le]
    have hd1 : |t - t₀| < (1 / 20) / c := by
      rw [abs_lt]
      rw [abs_lt] at hp₁ hp₂
      constructor
      · rcases min_choice p₁ p₂ with h | h <;> rw [h] at ht1 <;> linarith
      · rcases max_choice p₁ p₂ with h | h <;> rw [h] at ht2 <;> linarith
    have hd2 := (en_update_sub v i t t₀).trans hd1.le
    rw [abs_le] at hd2
    have hce : c * e₀ = 3 / 4 := by rw [hcdef]; field_simp
    have hcd' : c * ((1 / 20) / c) = 1 / 20 := by field_simp
    constructor <;> nlinarith
  refine ⟨c • v, i, c * min p₁ p₂, c * max p₁ p₂, ?_, ?_, fun t ht => ?_⟩
  · exact mul_lt_mul_of_pos_left (min_lt_max.mpr hp12) hc0
  · rcases lt_or_gt_of_ne hp12 with h | h
    · left
      rw [min_eq_left h.le, max_eq_right h.le, hval, hval]
      exact ⟨mul_pos hcd hP₁, mul_neg_of_pos_of_neg hcd hP₂⟩
    · right
      rw [min_eq_right h.le, max_eq_left h.le, hval, hval]
      exact ⟨mul_neg_of_pos_of_neg hcd hP₂, mul_pos hcd hP₁⟩
  · have h1 : t = c * (t / c) := by field_simp
    rw [h1]
    refine hnorm (t / c) ?_ ?_
    · rw [le_div_iff₀ hc0]; linarith [ht.1, mul_comm c (min p₁ p₂)]
    · rw [div_le_iff₀ hc0]; linarith [ht.2, mul_comm c (max p₁ p₂)]

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoSign
