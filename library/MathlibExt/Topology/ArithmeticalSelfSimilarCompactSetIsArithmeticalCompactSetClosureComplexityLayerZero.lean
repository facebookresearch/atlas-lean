/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetDerived
public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetLayerEnumTendsto
public import
  MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetIsArithmeticalCompactSetDerivedSetIterate
public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetUnionLayers
public import
  MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetIsSelfSimilarCompactSetEnumeration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# The closure of the zeroth complexity layer

`MetaMathlibExt.isArithmeticalCompactSet_closure_complexityLayerZero` proves that the closure
of the zeroth complexity layer is arithmetical with module and ratio three. Its stability
gauge agrees with stable complexity on positive integers.
-/

namespace MetaMathlibExt

open Filter Topology Set IntegerComplexity
open MathlibExt.NumberTheory.IntegerComplexityWanted
open scoped Pointwise

noncomputable section

private def Fits (c : ℤ) (x : ℝ) : Prop :=
  ∃ (e : Expr) (k : ℤ), (e.count : ℤ) = c + 3 * k ∧ x = e.eval / (3 : ℝ) ^ k

private def PureThree (a : Expr) : Prop :=
  ∃ n : ℕ, a.count = 3 * n ∧ a.eval = 3 ^ n

private def Gap (a : Expr) : Prop := 9 * a.eval ^ 3 ≤ 8 * 3 ^ a.count

private lemma add_gap (a b : Expr) (h : a.eval ≤ b.eval)
    (hb : b.eval ^ 3 ≤ 3 ^ b.count) : PureThree (.add a b) ∨ Gap (.add a b) := by
  have ha := a.eval_pos
  have hca := a.count_pos
  have hcb := b.count_pos
  have aux (e : Expr) (he : 2 ≤ e.eval) : 2 ≤ e.count := by
    cases e with
    | one => simp at he
    | add l r | mul l r =>
      simp only [Expr.count_add, Expr.count_mul]
      have := l.count_pos
      have := r.count_pos
      omega
  by_cases h1 : a.eval = 1
  · by_cases h2 : b.eval = 2
    · have hc := aux b h2.ge
      by_cases he : a.count + b.count = 3
      · exact .inl ⟨1, he, by simp [h1, h2]⟩
      right
      have hp : 3 ^ 4 ≤ 3 ^ (a.count + b.count) := Nat.pow_le_pow_right (by decide) (by omega)
      unfold Gap
      simp only [Expr.eval_add, Expr.count_add, h1, h2]
      omega
    right
    unfold Gap
    simp only [Expr.eval_add, Expr.count_add, h1]
    by_cases h3 : b.eval = 1
    · have hp : 3 ^ 2 ≤ 3 ^ (a.count + b.count) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [h3]
      omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 1 + b.count ≤ a.count + b.count by omega)
    rw [pow_add] at hp
    have hh := Nat.pow_le_pow_left (show 3 * (1 + b.eval) ≤ 4 * b.eval by omega) 3
    rw [mul_pow, mul_pow] at hh
    omega
  right
  have hc := aux a (by omega)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3)
    (show 2 + b.count ≤ a.count + b.count by omega)
  rw [pow_add] at hp
  have hh := Nat.pow_le_pow_left (show a.eval + b.eval ≤ 2 * b.eval by omega) 3
  rw [mul_pow] at hh
  unfold Gap
  simp only [Expr.eval_add, Expr.count_add]
  omega

private lemma dichotomy (e : Expr) :
    (PureThree e ∨ Gap e) ∧ e.eval ^ 3 ≤ 3 ^ e.count := by
  induction e with
  | one => exact ⟨.inr (by unfold Gap; decide), by decide⟩
  | add a b ha hb =>
    have hd : PureThree (.add a b) ∨ Gap (.add a b) := by
      rcases le_total a.eval b.eval with h | h
      · exact add_gap a b h hb.2
      simpa only [PureThree, Gap, Expr.eval_add, Expr.count_add, Nat.add_comm] using
        add_gap b a h ha.2
    refine ⟨hd, ?_⟩
    rcases hd with ⟨n, hn, he⟩ | hg
    · rw [he, hn, ← pow_mul, Nat.mul_comm n]
    · unfold Gap at hg
      omega
  | mul a b ha hb =>
    simp only [PureThree, Gap, Expr.eval_mul, Expr.count_mul, mul_pow, pow_add]
    refine ⟨?_, Nat.mul_le_mul ha.2 hb.2⟩
    rcases ha.1 with ⟨i, hi, ei⟩ | ga
    · rcases hb.1 with ⟨j, hj, ej⟩ | gb
      · exact .inl ⟨i + j, by rw [hi, hj, Nat.mul_add], by rw [ei, ej, pow_add]⟩
      · right
        unfold Gap at gb
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul ha.2 gb
    · right
      unfold Gap at ga
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul ga hb.2

private lemma scaled (a : Expr) (k c : ℤ) (h : (a.count : ℤ) = c + 3 * k) :
    (3 : ℝ) ^ (a.count : ℤ) = 3 ^ c * (3 ^ k) ^ 3 := by
  rw [h, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm 3, zpow_mul]
  norm_num

private lemma Fits.bound {c : ℤ} {x : ℝ} (h : Fits c x) : 0 < x ∧ x ^ 3 ≤ 3 ^ c := by
  obtain ⟨a, k, hk, rfl⟩ := h
  have := a.eval_pos
  have hp : 0 < (3 : ℝ) ^ k := zpow_pos (by norm_num) _
  refine ⟨by positivity, ?_⟩
  rw [div_pow, div_le_iff₀ (by positivity), ← scaled a k c hk, zpow_natCast]
  exact_mod_cast (dichotomy a).2

private lemma Fits.mul {c d : ℤ} {x y : ℝ} (h : Fits c x) (g : Fits d y) :
    Fits (c + d) (x * y) := by
  obtain ⟨a, k, hk, rfl⟩ := h
  obtain ⟨b, l, hl, rfl⟩ := g
  refine ⟨.mul a b, k + l, by simp only [Expr.count_mul, Nat.cast_add]; omega, ?_⟩
  rw [div_mul_div_comm, Expr.eval_mul, Nat.cast_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]

private lemma Fits.shift {c : ℤ} {x : ℝ} (h : Fits c x) (r : ℤ) :
    Fits (c - 3 * r) (x / 3 ^ r) := by
  obtain ⟨a, k, hk, rfl⟩ := h
  exact ⟨a, k + r, by omega, by rw [div_div, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]⟩

private lemma Fits.weaken {c d : ℤ} {x : ℝ} (h : Fits c x) (le : c ≤ d) : Fits d x := by
  obtain ⟨n, rfl⟩ := Int.le.dest le
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨a, k, hk, he⟩ := ih (by omega)
    exact ⟨.mul a .one, k, by simp; omega, by simpa using he⟩

private lemma gap_bound {a : Expr} (h : Gap a) (k d : ℤ)
    (he : (a.count : ℤ) = d + 3 * k) :
    (9 / 8 : ℝ) * (a.eval / (3 : ℝ) ^ k) ^ 3 ≤ 3 ^ d := by
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (zpow_pos (by norm_num) _) _),
    ← scaled a k d he, zpow_natCast]
  unfold Gap at h
  have h' : 9 * (a.eval : ℝ) ^ 3 ≤ 8 * 3 ^ a.count := by exact_mod_cast h
  linarith

private def SumForm (c : ℤ) (x : ℝ) : Prop :=
  ∃ (a b : Expr) (k : ℤ), a.eval ≤ b.eval ∧
    (a.count : ℤ) + b.count = c + 3 * k ∧ x = (a.eval + b.eval : ℝ) / 3 ^ k

private def ProdForm (c : ℤ) (x : ℝ) : Prop :=
  ∃ d ∈ Icc (0 : ℤ) 2, ∃ y z : ℝ, Fits d y ∧ Fits (c - d) z ∧
    9 / 8 * y ^ 3 ≤ 3 ^ d ∧ 9 / 8 * z ^ 3 ≤ 3 ^ (c - d) ∧ x = y * z

-- Absorb every factor built at the exact extremal rate into the denominator.
private lemma split_expr (e : Expr) (k c : ℤ) (hc : (e.count : ℤ) = c + 3 * k) :
    (∃ l : ℤ, c + 3 * l = 1 ∧ (e.eval : ℝ) / 3 ^ k = 1 / 3 ^ l) ∨
    SumForm c (e.eval / (3 : ℝ) ^ k) ∨ ProdForm c (e.eval / (3 : ℝ) ^ k) := by
  induction e generalizing k with
  | one => exact .inl ⟨k, hc.symm, by simp⟩
  | add a b =>
    simp only [Expr.count_add, Nat.cast_add] at hc
    right
    left
    rcases le_total a.eval b.eval with h | h
    · exact ⟨a, b, k, h, hc, by simp⟩
    exact ⟨b, a, k, h, by omega, by simp [add_comm]⟩
  | mul a b ia ib =>
    simp only [Expr.count_mul, Nat.cast_add] at hc
    simp only [Expr.eval_mul, Nat.cast_mul]
    rcases (dichotomy a).1 with ⟨n, hn, he⟩ | ga
    · rw [hn] at hc
      push_cast at hc
      rw [he, Nat.cast_pow, Nat.cast_ofNat, mul_comm,
        ← div_div_eq_mul_div, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
      exact ib _ (by omega)
    rcases (dichotomy b).1 with ⟨n, hn, he⟩ | gb
    · rw [hn] at hc
      push_cast at hc
      rw [he, Nat.cast_pow, Nat.cast_ofNat, ← div_div_eq_mul_div,
        ← zpow_natCast, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
      exact ia _ (by omega)
    let d : ℤ := a.count % (3 : ℤ)
    let i : ℤ := a.count / (3 : ℤ)
    have ha : (a.count : ℤ) = d + 3 * i := by unfold d i; omega
    have hb : (b.count : ℤ) = c - d + 3 * (k - i) := by omega
    refine .inr (.inr ⟨d, by rw [mem_Icc]; unfold d; omega, _, _,
      ⟨a, i, ha, rfl⟩, ⟨b, k - i, hb, rfl⟩, gap_bound ga i d ha,
      gap_bound gb _ _ hb, ?_⟩)
    rw [div_mul_div_comm, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), show i + (k - i) = k by omega]

variable {ι : Type} {U : Ultrafilter ι} {f g : ι → ℝ} {x y : ℝ} {c d : ℤ}

private def Tail (U : Ultrafilter ι) (f : ι → ℝ) (c : ℤ) (x : ℝ) : Prop :=
  ∃ (a b : ℝ) (i : ℤ), Fits i a ∧ Fits (c - 1 - i) b ∧ x = a * b ∧
    ∀ᶠ j in U, ∃ k : ℤ, f j = x + b / 3 ^ k

private def Drift (U : Ultrafilter ι) (f : ι → ℝ) (c : ℤ) (x : ℝ) : Prop :=
  (∀ᶠ j in U, x < f j) ∧ Fits (c - 1) x ∧ (Fits (c - 2) x ∨ Tail U f c x)

private lemma Drift.mul_const (h : Drift U f c x) (hy : Fits d y)
    (hg : ∀ᶠ j in U, g j = f j * y) : Drift U g (c + d) (x * y) := by
  refine ⟨?_, (h.2.1.mul hy).weaken (by omega), ?_⟩
  · filter_upwards [h.1, hg] with j hj ej
    rw [ej]
    exact mul_lt_mul_of_pos_right hj hy.bound.1
  rcases h.2.2 with h | ⟨a, b, i, ha, hb, rfl, ht⟩
  · exact .inl ((h.mul hy).weaken (by omega))
  refine .inr ⟨a, b * y, i, ha, (hb.mul hy).weaken (by omega), mul_assoc _ _ _, ?_⟩
  filter_upwards [ht, hg] with j hj ej
  obtain ⟨k, hk⟩ := hj
  exact ⟨k, by rw [ej, hk, add_mul, div_mul_eq_mul_div]⟩

private lemma fixed {α : Type} {s : Set α} (hs : s.Finite) (a : ι → α)
    (h : ∀ᶠ j in U, a j ∈ s) : ∃ v, ∀ᶠ j in U, a j = v := by
  have hh : ∃ᶠ j in U, ∃ v ∈ s, a j = v :=
    (h.mono fun _ hj => ⟨_, hj, rfl⟩).frequently
  obtain ⟨v, -, hv⟩ := hs.frequently_exists.mp hh
  exact ⟨v, Ultrafilter.frequently_iff_eventually.mp hv⟩

private lemma fixed_eval (a : ι → Expr) (m : ℕ)
    (h : ∀ᶠ j in U, (a j).count ≤ m) : ∃ v, ∀ᶠ j in U, (a j).eval = v := by
  apply fixed (finite_Iic (3 ^ m))
  filter_upwards [h] with j hj
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    ((dichotomy (a j)).2.trans (Nat.pow_le_pow_right (by decide) hj))

private lemma powers : Tendsto (fun n : ℕ => (3 : ℝ) ^ n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private lemma zpowers {k : ι → ℤ} (h : Tendsto k U atTop) :
    Tendsto (fun j => (3 : ℝ) ^ k j) U atTop := by
  apply tendsto_atTop.2
  intro v
  obtain ⟨n, hn⟩ := (powers.eventually (eventually_ge_atTop v)).exists
  filter_upwards [h.eventually (eventually_ge_atTop (n : ℤ))] with j hj
  exact hn.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hj)

private lemma one_fits : Fits 0 1 := by
  refine ⟨.add .one (.add .one .one), 1, by decide, ?_⟩
  norm_num [Expr.eval]

private def Regular (U : Ultrafilter ι) (f : ι → ℝ) (c : ℤ) (x : ℝ) : Prop :=
  ((∀ᶠ j in U, f j = x) ∧ Fits c x) ∨ Drift U f c x

private def Step (U : Ultrafilter ι) (n : ℕ) : Prop :=
  ∀ {f : ι → ℝ} {c : ℤ} {x : ℝ}, Tendsto f U (𝓝 x) → 0 < x →
    (∀ᶠ j in U, Fits c (f j)) → 3 ^ c < (9 / 8 : ℝ) ^ n * x ^ 3 → Regular U f c x

private lemma sum_step {n : ℕ} (ih : Step U n)
    (hf : Tendsto f U (𝓝 x)) (hx : 0 < x) (hne : ∀ᶠ j in U, f j ≠ x)
    (hs : ∀ᶠ j in U, SumForm c (f j)) (hn : 3 ^ c < (9 / 8 : ℝ) ^ (n + 1) * x ^ 3) :
    Drift U f c x := by
  let instExpr : Nonempty Expr := ⟨.one⟩
  unfold SumForm at hs
  obtain ⟨a, ha⟩ := skolem.mp hs
  obtain ⟨b, hb⟩ := skolem.mp ha
  obtain ⟨k, hk⟩ := skolem.mp hb
  have htop : Tendsto k U atTop := by
    apply tendsto_atTop.2
    intro l
    by_contra h
    have hl := Ultrafilter.eventually_not.mpr h
    have hbd : ∀ᶠ j in U, (a j).count + (b j).count ≤ (c + 3 * l).toNat := by
      filter_upwards [hk, hl] with j hj hlj
      have := hj.2.1
      change ¬ l ≤ k j at hlj
      omega
    obtain ⟨v, hv⟩ := fixed_eval (U := U) (fun j => .add (a j) (b j)) _ hbd
    obtain ⟨w, hw⟩ := fixed (finite_Icc (-|c|) l) k (U := U) (by
      filter_upwards [hk, hl] with j hj hlj
      have := hj.2.1
      have := le_abs_self c
      have := abs_nonneg c
      change ¬ l ≤ k j at hlj
      rw [mem_Icc]
      omega)
    have he : ∀ᶠ j in U, f j = v / (3 : ℝ) ^ w := by
      filter_upwards [hv, hw, hk] with j hj ej hkj
      rw [hkj.2.2, ej, ← hj, Expr.eval_add, Nat.cast_add]
    have heq := tendsto_nhds_unique hf (tendsto_const_nhds.congr' (EventuallyEq.symm he))
    obtain ⟨j, hj, hnj⟩ := (he.and hne).exists
    exact hnj (hj.trans heq.symm)
  let g (j : ι) := (b j).eval / (3 : ℝ) ^ k j
  have hg : ∀ᶠ j in U, Fits (c - (a j).count) (g j) :=
    hk.mono fun j hj => ⟨b j, k j, by have := hj.2.1; omega, rfl⟩
  have hp : 0 < (x / 4) ^ 3 := by positivity
  obtain ⟨m, hm⟩ := (powers.eventually (eventually_gt_atTop (3 ^ c / (x / 4) ^ 3))).exists
  have hsmall : ∀ᶠ j in U, (a j).count ≤ m := by
    filter_upwards [hk, hg, hf.eventually (lt_mem_nhds (show x / 2 < x by linarith))]
      with j hj gj fj
    have hle : x / 4 ≤ g j := by
      have ht : (a j).eval / (3 : ℝ) ^ k j ≤ g j :=
        div_le_div_of_nonneg_right (by exact_mod_cast hj.1) (zpow_pos (by norm_num) _).le
      rw [hj.2.2, add_div] at fj
      unfold g at *
      linarith
    have hpow := (pow_le_pow_left₀ (by linarith : 0 ≤ x / 4) hle 3).trans gj.bound.2
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast,
      le_div_iff₀ (by positivity), mul_comm] at hpow
    by_contra! h
    exact (not_lt_of_ge ((le_div_iff₀ hp).mpr hpow))
      (hm.trans_le (pow_le_pow_right₀ (by norm_num) h.le))
  obtain ⟨s, hs⟩ := fixed (finite_Iic m) (fun j => (a j).count) (U := U) hsmall
  obtain ⟨v, hv⟩ := fixed_eval a m hsmall
  have hspos : 0 < s := by
    obtain ⟨j, hj⟩ := hs.exists
    exact hj ▸ (a j).count_pos
  have hvpos : 0 < v := by
    obtain ⟨j, hj⟩ := hv.exists
    exact hj ▸ (a j).eval_pos
  have he : ∀ᶠ j in U, f j = g j + v / (3 : ℝ) ^ k j := by
    filter_upwards [hk, hv] with j hj vj
    rw [hj.2.2, vj, add_div, add_comm]
  have hg' : Tendsto g U (𝓝 x) := by
    have h := hf.sub ((zpowers htop).const_div_atTop v)
    rw [sub_zero] at h
    exact h.congr' (he.mono fun j hj => by simp [hj])
  have hh : ∀ᶠ j in U, Fits (c - s) (g j) := by
    filter_upwards [hg, hs] with j gj sj
    rwa [← sj]
  have hn' : (3 : ℝ) ^ (c - s) < (9 / 8) ^ n * x ^ 3 := by
    refine lt_of_le_of_lt (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (show c - (s : ℤ) ≤ c - 1 by omega)) ?_
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    rw [pow_succ] at hn
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) c]
  have hreg := ih hg' hx hh hn'
  constructor
  · have hge : ∀ᶠ j in U, x ≤ g j := hreg.elim
      (fun h => h.1.mono fun _ e => e.ge) (fun h => h.1.mono fun _ e => e.le)
    filter_upwards [hge, he] with j hj ej
    rw [ej]
    exact hj.trans_lt (lt_add_of_pos_right _ (div_pos (by positivity) (zpow_pos (by norm_num) _)))
  rcases hreg with ⟨hconst, hxg⟩ | hd
  · refine ⟨hxg.weaken (by omega), ?_⟩
    by_cases h1 : s = 1
    · have hv1 : v = 1 := by
        obtain ⟨j, sj, vj⟩ := (hs.and hv).exists
        have h := (dichotomy (a j)).2
        rw [sj, h1, vj] at h
        by_contra! hne'
        have := Nat.pow_le_pow_left (show 2 ≤ v by omega) 3
        omega
      refine .inr ⟨x, 1, c - 1, hxg.weaken (by omega), one_fits.weaken (by omega),
        (mul_one _).symm, ?_⟩
      filter_upwards [hconst, he] with j hj ej
      exact ⟨k j, by rw [ej, hj, hv1, Nat.cast_one]⟩
    exact .inl (hxg.weaken (by omega))
  exact ⟨hd.2.1.weaken (by omega), .inl (hd.2.1.weaken (by omega))⟩

private lemma factor_limit (h : ∀ᶠ j in U, Fits c (f j) ∧ 9 / 8 * f j ^ 3 ≤ 3 ^ c) :
    ∃ x : ℝ, Tendsto f U (𝓝 x) ∧ 0 ≤ x ∧ 9 / 8 * x ^ 3 ≤ 3 ^ c := by
  have hb : ∀ᶠ j in U, f j ∈ Icc 0 (1 + 3 ^ c) := by
    filter_upwards [h] with j hj
    refine ⟨hj.1.bound.1.le, ?_⟩
    have hp : 0 < (3 : ℝ) ^ c := zpow_pos (by norm_num) _
    rcases le_total (f j) 1 with hl | hl
    · linarith
    have := pow_le_pow_right₀ hl (show 1 ≤ 3 by decide)
    rw [pow_one] at this
    linarith [hj.1.bound.2]
  obtain ⟨v, hv, ht⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1 + 3 ^ c)).ultrafilter_le_nhds (U.map f)
      (le_principal_iff.mpr hb)
  have hlim : Tendsto f U (𝓝 v) := ht
  exact ⟨v, hlim, hv.1, le_of_tendsto (tendsto_const_nhds.mul (hlim.pow 3))
    (h.mono fun _ hj => hj.2)⟩

private lemma prod_estimate {n : ℕ} (hy : 0 < y)
    (h : 3 ^ c < (9 / 8 : ℝ) ^ (n + 1) * (x * y) ^ 3)
    (hb : 9 / 8 * y ^ 3 ≤ 3 ^ (c - d)) :
    3 ^ d < (9 / 8 : ℝ) ^ n * x ^ 3 := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 9 / 8 * y ^ 3 by positivity)
  calc
    _ ≤ (3 : ℝ) ^ d * 3 ^ (c - d) :=
      mul_le_mul_of_nonneg_left hb (zpow_pos (by norm_num) _).le
    _ = 3 ^ c := by rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), show d + (c - d) = c by omega]
    _ < _ := by rw [pow_succ, mul_pow] at h; linarith

private lemma prod_step {n : ℕ} (ih : Step U n)
    (hf : Tendsto f U (𝓝 x)) (hx : 0 < x) (hne : ∀ᶠ j in U, f j ≠ x)
    (hs : ∀ᶠ j in U, ProdForm c (f j)) (hn : 3 ^ c < (9 / 8 : ℝ) ^ (n + 1) * x ^ 3) :
    Drift U f c x := by
  unfold ProdForm at hs
  obtain ⟨d, -, hd⟩ := (finite_Icc _ _).frequently_exists.mp hs.frequently
  obtain ⟨g, hg⟩ := skolem.mp (Ultrafilter.frequently_iff_eventually.mp hd)
  obtain ⟨l, hl⟩ := skolem.mp hg
  obtain ⟨y, hy, hy0, hyb⟩ := factor_limit (f := g) (c := d)
    (hl.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  obtain ⟨z, hz, hz0, hzb⟩ := factor_limit (f := l) (c := c - d)
    (hl.mono fun _ h => ⟨h.2.1, h.2.2.2.1⟩)
  have he : ∀ᶠ j in U, f j = g j * l j := hl.mono fun _ h => h.2.2.2.2
  have hxy := tendsto_nhds_unique (hf.congr' he) (hy.mul hz)
  subst x
  have hyp := pos_of_mul_pos_left hx hz0
  have hzp := pos_of_mul_pos_right hx hy0
  have gy := ih hy hyp (hl.mono fun _ h => h.1) (prod_estimate hzp hn hzb)
  rw [mul_comm y] at hn
  have lz := ih hz hzp (hl.mono fun _ h => h.2.1)
    (prod_estimate hyp hn (by simpa using hyb))
  rcases gy with ⟨ey, fy⟩ | dy <;> rcases lz with ⟨ez, fz⟩ | dz
  · obtain ⟨j, hj, ej, yj, zj⟩ := (hne.and (he.and (ey.and ez))).exists
    exact (hj (by rw [ej, yj, zj])).elim
  · rw [mul_comm y, ← sub_add_cancel c d] -- restore the total cost after multiplication
    apply dz.mul_const fy
    filter_upwards [ey, he] with j hj ej
    rw [ej, hj, mul_comm]
  · have h := dy.mul_const (g := f) fz (by
      filter_upwards [ez, he] with j hj ej
      rw [ej, hj])
    rwa [show d + (c - d) = c by omega] at h
  have h := dy.2.1.mul dz.2.1
  refine ⟨?_, h.weaken (by omega), .inl (h.weaken (by omega))⟩
  filter_upwards [dy.1, dz.1, he] with j hj kj ej
  rw [ej]
  exact (mul_lt_mul_of_pos_right hj hzp).trans (mul_lt_mul_of_pos_left kj (hyp.trans hj))

-- Induct on an upper bound for the ratio of the budget to the cubed value.
private lemma regular_step (U : Ultrafilter ι) (n : ℕ) : Step U n := by
  induction n with
  | zero =>
    intro f c x hf _ h hn
    rw [pow_zero, one_mul] at hn
    exact (hn.not_ge (le_of_tendsto (hf.pow 3) (h.mono fun _ hj => hj.bound.2))).elim
  | succ n ih =>
    intro f c x hf hx h hn
    by_cases he : ∀ᶠ j in U, f j = x
    · obtain ⟨j, hj, ej⟩ := (h.and he).exists
      exact .inl ⟨he, ej ▸ hj⟩
    have hne := Ultrafilter.eventually_not.mpr he
    have hd : ∀ᶠ j in U, (∃ l : ℤ, c + 3 * l = 1 ∧ f j = 1 / 3 ^ l) ∨
        SumForm c (f j) ∨ ProdForm c (f j) := by
      filter_upwards [h] with j hj
      obtain ⟨a, k, hk, ej⟩ := hj
      rw [ej]
      exact split_expr a k c hk
    right
    rcases Ultrafilter.eventually_or.mp hd with h1 | h2
    · obtain ⟨j, l, hl, -⟩ := h1.exists
      have hh : ∀ᶠ i in U, f i = 1 / 3 ^ l := by
        filter_upwards [h1] with i hi
        obtain ⟨k, hk, ek⟩ := hi
        rwa [show l = k by omega]
      have heq := tendsto_nhds_unique hf (tendsto_const_nhds.congr' (EventuallyEq.symm hh))
      exact (he (by rwa [heq])).elim
    rcases Ultrafilter.eventually_or.mp h2 with hs | hp
    · exact sum_step ih hf hx hne hs hn
    exact prod_step ih hf hx hne hp hn

private lemma drift (hf : Tendsto f U (𝓝 x)) (hx : 0 < x)
    (h : ∀ᶠ j in U, Fits c (f j)) (hne : ∀ᶠ j in U, f j ≠ x) :
    Drift U f c x := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 ^ c / x ^ 3)
    (by norm_num : (1 : ℝ) < 9 / 8)
  rcases regular_step U n hf hx h ((div_lt_iff₀ (by positivity)).mp hn) with he | hd
  · exact (Ultrafilter.eventually_not.mp hne he.1).elim
  exact hd

private lemma expand (a : Expr) (r : ℕ) :
    ∃ b : Expr, b.count = a.count + 3 * r ∧ b.eval = 3 ^ r * a.eval := by
  induction r with
  | zero => exact ⟨a, by simp⟩
  | succ r ih =>
    obtain ⟨b, hb, he⟩ := ih
    refine ⟨.mul (.add .one (.add .one .one)) b, ?_, ?_⟩
    · simp only [Expr.count_mul, Expr.count_add, Expr.count_one, hb]
      omega
    · simp [he, pow_succ']
      ring

private lemma Fits.realize (h : Fits c x) :
    ∀ᶠ t : ℕ in atTop, ∃ a : Expr, (a.count : ℤ) = c + 3 * t ∧
      (a.eval : ℝ) = 3 ^ t * x := by
  obtain ⟨e, k, hk, rfl⟩ := h
  filter_upwards [eventually_ge_atTop k.toNat] with t ht
  obtain ⟨r, hr⟩ := Int.le.dest (show k ≤ (t : ℤ) by omega)
  obtain ⟨a, ha, he⟩ := expand e r
  refine ⟨a, by rw [ha]; push_cast; omega, ?_⟩
  rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (3 : ℝ) t, ← hr,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
  have hp : 0 < (3 : ℝ) ^ k := zpow_pos (by norm_num) _
  field_simp

private lemma Fits.bump (h : Fits c x) :
    ∀ᶠ t : ℕ in atTop, Fits (c + 1) (x + 1 / 3 ^ t) := by
  filter_upwards [h.realize] with t ht
  obtain ⟨a, ha, he⟩ := ht
  refine ⟨.add a .one, t, by simp; omega, ?_⟩
  rw [Expr.eval_add, Expr.eval_one, Nat.cast_add, Nat.cast_one, he, zpow_natCast, add_div,
    mul_div_cancel_left₀ _ (by positivity)]

private lemma fits_div (k : ℤ) : Fits c (x / 3 ^ k) ↔ Fits (c + 3 * k) x := by
  refine ⟨fun h => ?_, fun h => by simpa using h.shift k⟩
  simpa [div_mul_cancel₀ _ (show (3 : ℝ) ^ k ≠ 0 from (zpow_pos (by norm_num) _).ne')]
    using h.shift (-k)

private lemma fits_frac {n k : ℕ} :
    Fits c (n / (3 : ℝ) ^ k) ↔ Fits (c + 3 * k) n := by
  rw [← zpow_natCast, fits_div]

private lemma fits_nat {n : ℕ} (hn : 0 < n) : Fits (cx n) n := by
  obtain ⟨e, he, hc⟩ := exists_optimal ⟨n, hn⟩
  change e.eval = n at he
  exact ⟨e, 0, by simp [cx, hn, hc], by simp [he]⟩

private def ExactCost (c : ℤ) (x : ℝ) : Prop := Fits c x ∧ ¬Fits (c - 1) x

private lemma least_cost (h : Fits c x) : ∃ i, i ≤ c ∧ ExactCost i x := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / x ^ 3) (by norm_num : (1 : ℝ) < 3)
  have hx := h.bound.1
  have hb : ∀ i, Fits i x → -(m : ℤ) ≤ i := by
    intro i hi
    by_contra! hh
    have ht := hi.bound.2.trans (zpow_le_zpow_right₀ (by norm_num) hh.le)
    rw [zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ (by positivity)] at ht
    exact (not_lt_of_ge ((le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm]))) hm
  obtain ⟨i, hi, hmin⟩ := Int.exists_least_of_bdd ⟨_, hb⟩ ⟨_, h⟩
  exact ⟨i, hmin c h, hi, fun he => by have := hmin _ he; omega⟩

private lemma ExactCost.unique (h : ExactCost c x) (g : ExactCost d x) : c = d :=
  le_antisymm (le_of_not_gt fun hl => h.2 (g.1.weaken (by omega)))
    (le_of_not_gt fun hl => g.2 (h.1.weaken (by omega)))

private lemma expr_le (a : Expr) : cx a.eval ≤ a.count := by
  rw [cx, dite_eq_left a.eval_pos]
  exact complexity_le_count _ a rfl

private lemma ExactCost.stable (h : ExactCost c x) (a : Expr) (t : ℕ)
    (ha : (a.count : ℤ) = c + 3 * t) (he : (a.eval : ℝ) = 3 ^ t * x) :
    IsComplexityStable a.eval ∧ cx a.eval = a.count := by
  have aux (r : ℕ) : cx (3 ^ r * a.eval) = a.count + 3 * r := by
    obtain ⟨b, hb, eb⟩ := expand a r
    rw [← eb, ← hb]
    refine le_antisymm (expr_le b) (le_of_not_gt fun hlt => h.2 ?_)
    have hf := (fits_nat b.eval_pos).shift (↑(r + t : ℕ))
    rw [eb, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he, ← mul_assoc, ← pow_add,
      zpow_natCast, mul_div_cancel_left₀ _ (by positivity : (3 : ℝ) ^ (r + t) ≠ 0)] at hf
    rw [eb] at hlt
    exact hf.weaken (by omega)
  have h0 : cx a.eval = a.count := by simpa using aux 0
  exact ⟨⟨a.eval_pos, fun r => by rw [aux, h0]⟩, h0⟩

private lemma stable_exact {n : ℕ} (hn : IsComplexityStable n) : ExactCost (cx n) n := by
  refine ⟨fits_nat hn.1, fun h => ?_⟩
  obtain ⟨t, a, ha, he⟩ := h.realize.exists
  have he' : a.eval = 3 ^ t * n := by exact_mod_cast he
  have hle := expr_le a
  rw [he', hn.2] at hle
  omega

private lemma stable_cost {n : ℕ} (hn : 0 < n) : ExactCost (stableComplexity n) n := by
  obtain ⟨i, -, hi⟩ := least_cost (fits_nat hn)
  obtain ⟨t, a, ha, he⟩ := hi.1.realize.exists
  have hst := (hi.stable a t ha he).1
  have he' : a.eval = 3 ^ t * n := by exact_mod_cast he
  rw [he'] at hst
  let s := {k : ℕ | IsComplexityStable (3 ^ k * n)}
  have hs : IsComplexityStable (3 ^ sInf s * n) := Nat.sInf_mem (s := s) ⟨t, hst⟩
  have h := stable_exact hs
  let r := sInf s
  have hh : (↑(3 ^ r * n : ℕ) : ℝ) / 3 ^ r = n := by
    push_cast
    exact mul_div_cancel_left₀ _ (by positivity)
  refine ⟨?_, fun hbad => h.2 ?_⟩
  · have h1 := h.1.shift r
    rw [zpow_natCast, hh] at h1
    exact h1
  · have hf : Fits (stableComplexity n - 1) (↑(3 ^ r * n : ℕ) / (3 : ℝ) ^ r) := by
      rwa [hh]
    apply (fits_frac.mp hf).weaken
    change (cx (3 ^ r * n) : ℤ) - 3 * r - 1 + 3 * r ≤ (cx (3 ^ r * n) : ℤ) - 1
    omega

private lemma fits_iff {n k : ℕ} (hn : 0 < n) :
    Fits c (n / (3 : ℝ) ^ k) ↔ stableComplexity n ≤ c + 3 * k := by
  rw [fits_frac]
  exact ⟨fun h => le_of_not_gt fun ht => (stable_cost hn).2 (h.weaken (by omega)),
    (stable_cost hn).1.weaken⟩

private def level (c : ℤ) : Set ℝ := {x | x = 0 ∨ Fits c x}

private lemma level_bounds (h : x ∈ level c) : 0 ≤ x ∧ x ^ 3 ≤ 3 ^ c := by
  rcases h with rfl | h
  · exact ⟨le_rfl, by simpa using (zpow_pos (by norm_num : (0 : ℝ) < 3) c).le⟩
  exact ⟨h.bound.1.le, h.bound.2⟩

private lemma refine_frequently {p : ι → Prop} {l : Filter ι} (h : ∃ᶠ i in l, p i) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧ ∀ᶠ i in U, p i := by
  have hbot := frequently_iff_neBot.mp h
  have hu := Ultrafilter.of_le (l ⊓ 𝓟 {i | p i})
  exact ⟨_, hu.trans inf_le_left, le_principal_iff.mp (hu.trans inf_le_right)⟩

private lemma upward (c : ℤ) (x : ℝ) : ∀ᶠ y in 𝓝 x, y ∈ level c → x ≤ y := by
  by_contra h
  have hh : ∃ᶠ y in 𝓝 x, y ∈ level c ∧ y < x := fun he => h (by simpa using he)
  obtain ⟨U, hU, he⟩ := refine_frequently hh
  have ht : Tendsto id U (𝓝 x) := tendsto_id.mono_left hU
  obtain ⟨y, hy, yx⟩ := he.exists
  have hx := (level_bounds hy).1.trans_lt yx
  have hf : ∀ᶠ y in U, Fits c y := by
    filter_upwards [he, ht.eventually (lt_mem_nhds hx)] with y hj hpos
    exact Or.resolve_left hj.1 (ne_of_gt hpos)
  have hd := drift ht hx hf (he.mono fun _ hj => hj.2.ne)
  obtain ⟨z, hz, -, hz'⟩ := (hd.1.and he).exists
  exact hz.not_gt hz'

private lemma isolated (h : ExactCost c x) : ∀ᶠ y in 𝓝 x, y ≠ x → ¬ Fits c y := by
  by_contra hn
  have hh : ∃ᶠ y in 𝓝 x, y ≠ x ∧ Fits c y := fun he => hn (by simpa using he)
  obtain ⟨U, hU, he⟩ := refine_frequently hh
  exact h.2 (drift (tendsto_id.mono_left hU) h.1.bound.1
    (he.mono fun _ hj => hj.2) (he.mono fun _ hj => hj.1)).2.1

private lemma bump_limit (x b : ℝ) :
    Tendsto (fun t : ℕ => x + b / 3 ^ t) atTop (𝓝 x) := by
  simpa using (powers.const_div_atTop b).const_add x

private lemma to_zero (c : ℤ) : ∀ᶠ t : ℕ in atTop, Fits c (1 / (3 : ℝ) ^ t) := by
  filter_upwards [eventually_ge_atTop (-c).toNat] with t ht
  have h := one_fits.shift t
  rw [zpow_natCast] at h
  exact h.weaken (by omega)

private lemma derived_level (c : ℤ) : derivedSet (level c) = level (c - 1) := by
  ext x
  rw [mem_derivedSet, accPt_iff_frequently]
  constructor
  · intro h
    by_cases hx : x = 0
    · exact .inl hx
    right
    obtain ⟨U, hU, he⟩ := refine_frequently h
    have ht : Tendsto id U (𝓝 x) := tendsto_id.mono_left hU
    have hp := lt_of_le_of_ne
      (ge_of_tendsto ht (he.mono fun _ hy => (level_bounds hy.2).1)) (Ne.symm hx)
    have hf : ∀ᶠ y in U, Fits c y := by
      filter_upwards [he, ht.eventually (lt_mem_nhds hp)] with y hj hpos
      exact Or.resolve_left hj.2 (ne_of_gt hpos)
    exact (drift ht hp hf (he.mono fun _ hj => hj.1)).2.1
  rintro (rfl | h) hn
  · obtain ⟨t, ht, ht'⟩ := ((to_zero c).and ((powers.const_div_atTop 1).eventually hn)).exists
    exact ht' ⟨by positivity, .inr ht⟩
  obtain ⟨t, ht, ht'⟩ := (h.bump.and ((bump_limit x 1).eventually hn)).exists
  exact ht' ⟨ne_of_gt (lt_add_of_pos_right _ (by positivity)), .inr (by simpa using ht)⟩

private lemma level_closed (c : ℤ) : IsClosed (level c) := by
  rw [isClosed_iff_derivedSet_subset, derived_level]
  exact fun _ h => Or.imp_right (fun hx => hx.weaken (by omega)) h

private lemma exact_dense (c : ℤ) : closure {x | ExactCost c x} = level c := by
  refine subset_antisymm (closure_minimal (fun _ h => Or.inr h.1) (level_closed c)) ?_
  have aux (y : ℝ) (hy : Fits c y) : y ∈ closure {x | ExactCost c x} := by
    obtain ⟨i, hi, he⟩ := least_cost hy
    obtain ⟨n, hn⟩ := Int.le.dest hi
    clear hy hi
    induction n generalizing i y with
    | zero =>
      simp only [Nat.cast_zero, add_zero] at hn
      exact subset_closure (show ExactCost c y from hn ▸ he)
    | succ n ih =>
      apply isClosed_closure.mem_of_tendsto (bump_limit y 1)
      filter_upwards [he.1.bump, (bump_limit y 1).eventually (isolated he)] with t ht hit
      refine ih _ (i + 1) ⟨ht, ?_⟩ (by omega)
      rw [add_sub_cancel_right]
      exact hit (ne_of_gt (lt_add_of_pos_right _ (by positivity)))
  rintro y (rfl | hy)
  · exact isClosed_closure.mem_of_tendsto (powers.const_div_atTop 1)
      ((to_zero c).mono fun _ ht => aux _ ht)
  exact aux y hy

private lemma closure_level : closure complexityLayerZero = level 2 := by
  rw [← exact_dense]
  congr 1
  ext x
  constructor
  · rintro ⟨n, k, hn, hk, rfl⟩
    have hs := stableComplexity_of_isComplexityStable hn
    change ExactCost 2 _
    rw [ExactCost, fits_iff hn.1, fits_iff hn.1]
    omega
  intro h
  change ExactCost 2 x at h
  obtain ⟨t, a, ha, he⟩ := h.1.realize.exists
  obtain ⟨hs, hc⟩ := h.stable a t ha he
  exact ⟨a.eval, t, hs, by omega, by rw [he, mul_div_cancel_left₀ _ (by positivity)]⟩

-- Cancel all factors of three, allowing a negative exponent in the denominator.
private lemma reduced (h : Fits c x) :
    ∃ (n : ℕ) (i : ℤ), ¬3 ∣ n ∧ x = n / (3 : ℝ) ^ i := by
  have aux (m : ℕ) (hm : 0 < m) : ∃ n j : ℕ, ¬3 ∣ n ∧ m = n * 3 ^ j := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hd : 3 ∣ m
      · obtain ⟨l, rfl⟩ := hd
        obtain ⟨n, j, hn, rfl⟩ := ih l (by omega) (by omega)
        exact ⟨n, j + 1, hn, by rw [pow_succ]; ring⟩
      exact ⟨m, 0, hd, by simp⟩
  obtain ⟨a, k, -, rfl⟩ := h
  obtain ⟨n, j, hn, he⟩ := aux a.eval a.eval_pos
  refine ⟨n, k - j, hn, ?_⟩
  rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
    zpow_natCast, div_div_eq_mul_div]

private lemma pos_of_reduced {n : ℕ} (hn : ¬3 ∣ n) : 0 < n :=
  Nat.pos_of_ne_zero fun he => hn (he ▸ dvd_zero _)

private lemma reduced_unique {n m : ℕ} {i j : ℤ} (hn : ¬3 ∣ n) (hm : ¬3 ∣ m)
    (h : (n : ℝ) / 3 ^ i = m / 3 ^ j) : n = m ∧ i = j := by
  have aux {a b : ℕ} {s t : ℤ} (hb : ¬3 ∣ b)
      (he : (a : ℝ) / 3 ^ s = b / 3 ^ t) : t ≤ s := by
    by_contra! hlt
    obtain ⟨d, hd⟩ := Int.le.dest (show s + 1 ≤ t by omega)
    have hp : 0 < (3 : ℝ) ^ s := zpow_pos (by norm_num) _
    rw [← hd, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at he
    have e : (b : ℝ) = 3 * (a * 3 ^ d) := by
      field_simp at he
      linarith
    exact hb ⟨a * 3 ^ d, by exact_mod_cast e⟩
  have hij := le_antisymm (aux hn h.symm) (aux hm h)
  subst j
  have hp : 0 < (3 : ℝ) ^ i := zpow_pos (by norm_num) _
  field_simp at h
  exact ⟨by exact_mod_cast h, rfl⟩

private lemma iter_level (u : ℕ) : derivedSet^[u] (level 2) = level (2 - u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply', ih, derived_level, Nat.cast_succ, ← sub_sub]

private lemma layer_iff {u : ℕ} :
    x ∈ selfSimilarLayer (level 2) u ↔ ExactCost (2 - u) x := by
  rw [selfSimilarLayer, iter_level, iter_level, Nat.cast_succ, ← sub_sub]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨h.resolve_left (fun he => hn (.inl he)), fun h' => hn (.inr h')⟩
  rintro ⟨h, hn⟩
  exact ⟨.inr h, fun h' => hn (h'.resolve_left h.bound.1.ne')⟩

private lemma level_lt_three (hx : x ∈ level 2) : x < 3 := by
  by_contra! h
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h 3
  have hb := (level_bounds hx).2
  norm_num at hb hp
  linarith

private lemma level_wf : (level 2).WellFoundedOn (· > ·) := by
  rw [wellFoundedOn_iff_no_descending_seq]
  intro f hf
  have hm : StrictMono f := fun _ _ h => f.map_rel_iff.mpr h
  have hb : BddAbove (range f) := ⟨3, by
    rintro _ ⟨n, rfl⟩
    exact (level_lt_three (hf n)).le⟩
  have ht := tendsto_atTop_ciSup hm.monotone hb
  obtain ⟨n, hn⟩ := (ht.eventually (upward 2 _)).exists
  exact (hm (Nat.lt_succ_self n)).not_ge ((le_ciSup hb _).trans (hn (hf n)))

private lemma level_self : IsSelfSimilarCompactSet (level 2) 3 3 := by
  have hsub : level 2 ⊆ Icc (0 : ℝ) 3 :=
    fun _ hx => ⟨(level_bounds hx).1, (level_lt_three hx).le⟩
  refine ⟨by norm_num, ⟨0, .inl rfl⟩, isCompact_Icc.of_isClosed_subset (level_closed 2) hsub,
    fun _ hx => (level_bounds hx).1, level_wf, ?_⟩
  rw [iter_level]
  have hdiv (z : ℝ) : z / 3 ∈ level (2 - (↑(3 : ℕ) : ℤ)) ↔ z ∈ level 2 := by
    have h := fits_div (c := -1) (x := z) 1
    norm_num at h
    simp [level, h]
  ext z
  rw [mem_smul_set, ← hdiv]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [smul_eq_mul] using hw
  exact fun hz => ⟨_, hz, by rw [smul_eq_mul, mul_div_cancel₀ _ (by norm_num)]⟩

private lemma level_quasi : IsQuasiArithmeticalCompactSet (level 2) 3 3 := by
  refine ⟨by decide, by simpa using level_self, fun n => (stableComplexity n).toNat / 3, ?_⟩
  push_cast
  ext z
  constructor
  · rintro ⟨hz, hne⟩
    have hf : Fits 2 z := hz.resolve_left hne
    obtain ⟨n, i, hn, he⟩ := reduced hf
    have hp := pos_of_reduced hn
    have hi : 0 ≤ i := by
      by_contra! hi
      have hu := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show i ≤ -1 by omega)
      have hl := level_lt_three hz
      rw [he, div_lt_iff₀ (zpow_pos (by norm_num) _)] at hl
      norm_num at hu
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hp]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [zpow_natCast] at he
    rw [he, fits_iff hp] at hf
    exact ⟨n, k, hn, by omega, he⟩
  rintro ⟨n, k, hn, hk, rfl⟩
  have hp := pos_of_reduced hn
  exact ⟨.inr ((fits_iff hp).mpr (by omega)), ne_of_gt (by positivity)⟩

private lemma fraction_layer {n k u : ℕ} (hn : 0 < n) :
    (n : ℝ) / 3 ^ k ∈ selfSimilarLayer (level 2) u ↔
      stableComplexity n = 2 - (u : ℤ) + 3 * k := by
  rw [layer_iff, ExactCost, fits_iff hn, fits_iff hn]
  omega

private lemma gauge_index {n : ℕ} (hn : 0 < n) :
    stabilityGaugeIndex (level 2) 3 3 n = stableComplexity n - 2 := by
  let p (k u : ℕ) := (n : ℝ) / 3 ^ k ∈ selfSimilarLayer (level 2) u
  let s := {k | ∃ u, p k u}
  have hs : s.Nonempty := by
    let k := (stableComplexity n).toNat
    refine ⟨k, (2 + 3 * (k : ℤ) - stableComplexity n).toNat, (fraction_layer hn).mpr ?_⟩
    unfold k
    omega
  have ht : {u | p (sInf s) u}.Nonempty := Nat.sInf_mem hs
  have he := (fraction_layer hn).mp (Nat.sInf_mem ht)
  unfold stabilityGaugeIndex
  push_cast
  change (↑(sInf s) : ℤ) * 3 - (sInf {u | p (sInf s) u} : ℕ) = _
  omega

private lemma gauge_eq {n : ℕ} (hn : 0 < n) :
    stabilityGauge (level 2) 3 3 n = stableComplexity n := by
  have h1 : ExactCost 0 1 := by
    refine ⟨one_fits, fun h => ?_⟩
    have := h.bound.2
    norm_num at this
  have he : stableComplexity 1 = 0 := (stable_cost (by decide : 0 < 1)).unique (by simpa using h1)
  rw [stabilityGauge, gauge_index hn, gauge_index (by decide), he]
  omega

private def candidates (n k : ℕ) : Set ℝ :=
  {y | ∃ a b r : ℕ, n = a * b ∧ stableComplexity n = stableComplexity a + stableComplexity b ∧
    y = b * (a * (3 : ℝ) ^ r + 1) / (3 : ℝ) ^ (r + k)}

private lemma term_eq {n a b : ℕ} (hab : n = a * b) (k r : ℕ) :
    b * (a * (3 : ℝ) ^ r + 1) / (3 : ℝ) ^ (r + k) =
      (n : ℝ) / 3 ^ k + (b / (3 : ℝ) ^ k) / 3 ^ r := by
  rw [hab, Nat.cast_mul, pow_add]
  field_simp

private lemma fits_reduced {n : ℕ} {i : ℤ} (hn : 0 < n)
    (h : Fits c (n / (3 : ℝ) ^ i)) : stableComplexity n ≤ c + 3 * i :=
  le_of_not_gt fun ht => (stable_cost hn).2 (((fits_div i).mp h).weaken (by omega))

-- At a limit of exact cost c - 1 the tail factorization uses the full budget.
private lemma tail_candidates {n k : ℕ} (hn : ¬3 ∣ n) (hx : x = n / (3 : ℝ) ^ k)
    (hc : ExactCost (c - 1) x) (ht : Tendsto f U (𝓝 x)) (h : Tail U f c x) :
    ∀ᶠ l in U, f l ∈ candidates n k := by
  obtain ⟨v, w, d, hv, hw, hvw, he⟩ := h
  obtain ⟨a, i, ha, va⟩ := reduced hv
  obtain ⟨b, j, hb, wb⟩ := reduced hw
  have hap := pos_of_reduced ha
  have hbp := pos_of_reduced hb
  have hnp := pos_of_reduced hn
  obtain ⟨hab, hij⟩ := reduced_unique (i := k) (j := i + j) hn
      (Nat.prime_three.not_dvd_mul ha hb) (by
    rw [zpow_natCast, ← hx, hvw, va, wb, div_mul_div_comm, Nat.cast_mul,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)])
  have hadd : stableComplexity n = stableComplexity a + stableComplexity b := by
    have hm := (stable_cost hap).1.mul (stable_cost hbp).1
    rw [← Nat.cast_mul, ← hab] at hm
    refine le_antisymm (le_of_not_gt fun ht => (stable_cost hnp).2 (hm.weaken (by omega))) ?_
    rw [va] at hv
    rw [wb] at hw
    have h1 := fits_reduced hap hv
    have h2 := fits_reduced hbp hw
    rw [hx, ExactCost, fits_iff hnp, fits_iff hnp] at hc
    omega
  have hp : 0 < w / 3 ^ ((k : ℤ) - j) := div_pos hw.bound.1 (zpow_pos (by norm_num) _)
  filter_upwards [he, ht.eventually (gt_mem_nhds (lt_add_of_pos_right x hp))] with l hl hlt
  obtain ⟨s, hs⟩ := hl
  have hle : (k : ℤ) - j ≤ s := by
    by_contra! hbad
    have hge := div_le_div_of_nonneg_left hw.bound.1.le (zpow_pos (by norm_num : (0 : ℝ) < 3) s)
      (zpow_le_zpow_right₀ (by norm_num) hbad.le)
    rw [hs] at hlt
    exact (not_lt_of_ge hge) (lt_of_add_lt_add_left hlt)
  obtain ⟨r, hr⟩ := Int.le.dest hle
  refine ⟨a, b, r, hab, hadd, ?_⟩
  rw [hs, wb, term_eq hab, hx, div_div, div_div,
    ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), show j + s = (k : ℤ) + r by omega,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]

private lemma eventually_candidates {n k : ℕ} {s : ℕ → ℝ}
    (hn : ¬3 ∣ n) (hx : x = n / (3 : ℝ) ^ k) (hc : ExactCost (c - 1) x)
    (ht : Tendsto s atTop (𝓝 x)) (hs : ∀ r, ExactCost c (s r)) :
    ∀ᶠ r in atTop, s r ∈ candidates n k := by
  by_contra h
  obtain ⟨V, hV, he⟩ := refine_frequently (not_eventually.mp h)
  have ht' := ht.mono_left hV
  have hd := drift ht' hc.1.bound.1 (Eventually.of_forall fun r => (hs r).1)
    (Eventually.of_forall fun r e => (hs r).2 (e.symm ▸ hc.1))
  have htail := hd.2.2.resolve_left (fun h' => hc.2 (h'.weaken (by omega)))
  obtain ⟨r, hr, hr'⟩ := (he.and (tail_candidates hn hx hc ht' htail)).exists
  exact hr hr'

private lemma finite_exceptions {s : ℕ → ℝ} {S : Set ℝ} (h : ∀ᶠ r in atTop, s r ∈ S) :
    (range s \ S).Finite := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  apply (h.image s).subset
  rintro _ ⟨⟨r, rfl⟩, hr⟩
  exact ⟨r, hr, rfl⟩

open Ordinal

private lemma block_indices {α : Ordinal.{0}} (hα : α < ω ^ ω) :
    ∀ r : ℕ, ω * α + r ∈ Iio (ω ^ ω) := by
  have h := mul_le_mul_right (Order.add_one_le_iff.mpr hα) ω
  have he : ω * ω ^ (ω : Ordinal.{0}) = ω ^ ω := by
    simpa only [one_add_omega0, opow_one] using (opow_add (ω : Ordinal.{0}) 1 ω).symm
  rw [he, mul_add_one] at h
  intro r
  apply lt_of_lt_of_le _ h
  rw [add_lt_add_iff_left]
  exact natCast_lt_omega0 r

-- A point of the layer strictly between the limit and the head belongs to this block.
private lemma between_mem_block {t : Ordinal.{0} → ℝ} {α : Ordinal.{0}} {S : Set ℝ}
    (hα : α < ω ^ ω) (ht : StrictAntiOn t (Iio (ω ^ ω))) (him : t '' Iio (ω ^ ω) = S)
    (hlim : Tendsto (fun r : ℕ => t (ω * α + r)) atTop (𝓝 x))
    (hy : y ∈ S) (hl : x < y) (hu : y < t (ω * α + (↑(0 : ℕ) : Ordinal))) :
    y ∈ range (fun r : ℕ => t (ω * α + r)) := by
  rw [← him] at hy
  obtain ⟨β, hβ, rfl⟩ := hy
  obtain ⟨r, hr⟩ := (hlim.eventually (gt_mem_nhds hl)).exists
  have hlo := (ht.lt_iff_gt hβ (block_indices hα 0)).mp hu
  have hhi := (ht.lt_iff_gt (block_indices hα r) hβ).mp hr
  have hle : ω * α ≤ β := by simpa using hlo.le
  have hlt : β - ω * α < ω := by
    apply lt_of_lt_of_le _ (natCast_lt_omega0 r).le
    have h' : ω * α + (β - ω * α) < ω * α + r := by
      rwa [Ordinal.add_sub_cancel_of_le hle]
    rwa [add_lt_add_iff_left] at h'
  obtain ⟨j, hj⟩ := lt_omega0.mp hlt
  exact ⟨j, by simp only [← hj, Ordinal.add_sub_cancel_of_le hle]⟩

private lemma candidate_eventually {n a b k : ℕ} {S : Set ℝ}
    (hn : 0 < n) (hx : x = n / (3 : ℝ) ^ k) (hc : ExactCost (c - 1) x)
    (hab : n = a * b) (hadd : stableComplexity n = stableComplexity a + stableComplexity b)
    (hy : x < y) (hS : ∀ z, ExactCost c z → x < z → z < y → z ∈ S) :
    ∀ᶠ r : ℕ in atTop, b * (a * (3 : ℝ) ^ r + 1) / (3 : ℝ) ^ (r + k) ∈ S := by
  have hp : 0 < a * b := hab ▸ hn
  have ha := pos_of_mul_pos_left hp (Nat.zero_le b)
  have hb := pos_of_mul_pos_right hp (Nat.zero_le a)
  have hcost : stableComplexity n = c - 1 + 3 * k := by
    rw [hx, ExactCost, fits_iff hn, fits_iff hn] at hc
    omega
  have hfit := (stable_cost hb).1.shift k
  rw [zpow_natCast] at hfit
  have ht := bump_limit x (b / (3 : ℝ) ^ k)
  filter_upwards [(stable_cost ha).1.bump, ht.eventually (isolated hc),
    ht.eventually (gt_mem_nhds hy)] with r hr hi hu
  rw [term_eq hab, ← hx]
  have hl : x < x + (b / (3 : ℝ) ^ k) / 3 ^ r := lt_add_of_pos_right _ (by positivity)
  refine hS _ ⟨?_, hi hl.ne'⟩ hl hu
  have hmul := hr.mul hfit
  have he : (a + 1 / (3 : ℝ) ^ r) * (b / (3 : ℝ) ^ k) = x + (b / (3 : ℝ) ^ k) / 3 ^ r := by
    rw [hx, hab, Nat.cast_mul]
    ring
  rw [he] at hmul
  exact hmul.weaken (by omega)

private lemma candidates_finite {n k : ℕ} {S : Set ℝ}
    (hn : 0 < n) (hx : x = n / (3 : ℝ) ^ k) (hc : ExactCost (c - 1) x)
    (hy : x < y) (hS : ∀ z, ExactCost c z → x < z → z < y → z ∈ S) :
    (candidates n k \ S).Finite := by
  let pairs := {p : ℕ × ℕ | n = p.1 * p.2 ∧
    stableComplexity n = stableComplexity p.1 + stableComplexity p.2}
  have hp : pairs.Finite := by
    apply ((finite_Iic n).prod (finite_Iic n)).subset
    rintro ⟨a, b⟩ ⟨hab, -⟩
    change n = a * b at hab
    exact ⟨Nat.le_of_dvd hn ⟨b, hab⟩, Nat.le_of_dvd hn ⟨a, hab.trans (mul_comm a b)⟩⟩
  let seq (p : ℕ × ℕ) (r : ℕ) := p.2 * (p.1 * (3 : ℝ) ^ r + 1) / (3 : ℝ) ^ (r + k)
  have hf : (⋃ p ∈ pairs, range (seq p) \ S).Finite :=
    hp.biUnion fun p h => finite_exceptions (candidate_eventually hn hx hc h.1 h.2 hy hS)
  apply hf.subset
  rintro z ⟨⟨a, b, r, hab, hadd, he⟩, hz⟩
  exact mem_iUnion₂.mpr ⟨(a, b), ⟨hab, hadd⟩, ⟨r, he.symm⟩, hz⟩

private lemma candidates_gauge {n k : ℕ} (hn : 0 < n) :
    {z : ℝ | ∃ a b r : ℕ, n = a * b ∧
        stabilityGauge (level 2) 3 3 n =
          stabilityGauge (level 2) 3 3 a + stabilityGauge (level 2) 3 3 b ∧
        z = b * (a * (3 : ℝ) ^ r + 1) / (3 : ℝ) ^ (r + k)} = candidates n k := by
  ext z
  simp only [mem_ofPred_eq, candidates]
  refine exists_congr fun a => exists_congr fun b => exists_congr fun r => ?_
  by_cases he : n = a * b
  · have hp : 0 < a * b := he ▸ hn
    have ha := pos_of_mul_pos_left hp (Nat.zero_le b)
    have hb := pos_of_mul_pos_right hp (Nat.zero_le a)
    rw [gauge_eq hn, gauge_eq ha, gauge_eq hb]
  simp [he]

private lemma level_arithmetical : IsArithmeticalCompactSet (level 2) 3 3 := by
  refine ⟨level_quasi, ?_⟩
  intro t ht him u α hα n k hn he
  push_cast at he ⊢
  have hnp := pos_of_reduced hn
  rw [candidates_gauge hnp, symmDiff_def]
  let s (r : ℕ) := t u (ω * α + r)
  have hlim : Tendsto s atTop (𝓝 (t (u + 1) α)) :=
    isSelfSimilarCompactSet_layer_enum_tendsto level_self ht him u hα
  have hc : ExactCost (2 - (u : ℤ) - 1) (t (u + 1) α) := by
    rw [_root_.sub_sub, ← Nat.cast_succ, ← layer_iff, ← him]
    exact mem_image_of_mem _ hα
  have hs (r : ℕ) : ExactCost (2 - u) (s r) := by
    rw [← layer_iff, ← him]
    exact mem_image_of_mem _ (block_indices hα r)
  have hhead : t (u + 1) α < s 0 := by
    have hle : t (u + 1) α ≤ s 0 := by
      apply le_of_tendsto hlim
      exact Eventually.of_forall fun r =>
        (ht u).antitoneOn (block_indices hα 0) (block_indices hα r)
          (by simp)
    exact lt_of_le_of_ne hle (fun e => (hs 0).2 (e ▸ hc.1))
  refine (finite_exceptions (eventually_candidates hn he hc hlim hs)).union
    (candidates_finite hnp he hc hhead ?_)
  intro z hz hl hu
  exact between_mem_block hα (ht u) (him u) hlim (layer_iff.mpr hz) hl hu

end

@[expose] public section

/-- **The closure of $T_0$ is an arithmetical compact set (Theorem 2).** Let $T_0$ be the set of
reals $n / 3^k$, where $n$ and $k$ are natural numbers, $n$ is stable and
$\lVert n \rVert = 3k + 2$ (with $\lVert n \rVert$ the integer complexity of $n$), and let $K$ be
the closure of $T_0$ in $\mathbb{R}$. Then $K$ is an arithmetical compact set of module $3$ and
ratio $3$, and for every natural number $n \ge 1$ the stability gauge $\lVert n \rVert_K$ of $K$
with module $3$ and ratio $3$ equals the stable complexity $\lVert n \rVert_{\mathrm{st}}$.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Theorem 2. -/
public theorem isArithmeticalCompactSet_closure_complexityLayerZero :
    IsArithmeticalCompactSet (closure complexityLayerZero) 3 3 ∧
      ∀ n : ℕ, 0 < n → stabilityGauge (closure complexityLayerZero) 3 3 n = stableComplexity n
    := by
  rw [closure_level]
  exact ⟨level_arithmetical, fun _ hn => gauge_eq hn⟩

end

end MetaMathlibExt
