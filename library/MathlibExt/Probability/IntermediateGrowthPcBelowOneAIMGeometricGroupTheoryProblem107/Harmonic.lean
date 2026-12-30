/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Bonds
public import MathlibExt.Geometry.Euclidean.DiscreteIsometryGroups.NormalAbelian
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Harmonic coordinates along a sequence of polynomially bounded radii

Small entropy increments replace a doubling estimate at all scales. The normalized random
walk moments have an invariant limit and the gradient estimate bounds its dimension.
-/

open Finset Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace MathlibExt.Probability.CayleyBonds

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι)

private def step (u : G → ℝ) (x : G) : ℝ :=
  (∑ s ∈ ball P 1, u (x * s)) / (ball P 1).card

private def walk (n : ℕ) (u : G → ℝ) := (step P)^[n] u

private def Harm (u : G → ℝ) : Prop := step P u = u

private def Slope (u : G → ℝ) (L : ℝ) : Prop :=
  ∀ x : G, ∀ s ∈ ball P 1, |u (x * s) - u x| ≤ L

private lemma step_pos : 0 < ((ball P 1).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨1, by simp⟩

private lemma step_const (c : ℝ) (x : G) : step P (fun _ => c) x = c := by
  simp only [step, sum_const, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (step_pos P).ne']

private lemma step_mono {u v : G → ℝ} {x : G}
    (h : ∀ s ∈ ball P 1, u (x * s) ≤ v (x * s)) : step P u x ≤ step P v x :=
  div_le_div_of_nonneg_right (sum_le_sum h) (step_pos P).le

private lemma step_shift (u : G → ℝ) (a x : G) :
    step P (fun y => u (a * y)) x = step P u (a * x) := by simp [step, mul_assoc]

private lemma step_add (u v : G → ℝ) (x : G) :
    step P (fun y => u y + v y) x = step P u x + step P v x := by
  simp only [step, sum_add_distrib, add_div]

private lemma step_sub (u v : G → ℝ) (x : G) :
    step P (fun y => u y - v y) x = step P u x - step P v x := by
  simp only [step, sum_sub_distrib, sub_div]

private lemma step_mul (u : G → ℝ) (c : ℝ) (x : G) :
    step P (fun y => c * u y) x = c * step P u x := by
  simp only [step, ← mul_sum, mul_div_assoc]

private lemma step_sum {α : Type} (S : Finset α) (u : α → G → ℝ) (x : G) :
    step P (fun y => ∑ i ∈ S, u i y) x = ∑ i ∈ S, step P (u i) x := by
  simp only [step, ← sum_div]
  rw [sum_comm]

private lemma walk_succ (n : ℕ) (u : G → ℝ) : walk P (n + 1) u = step P (walk P n u) :=
  Function.iterate_succ_apply' ..

private lemma walk_right (n : ℕ) (u : G → ℝ) : walk P (n + 1) u = walk P n (step P u) :=
  Function.iterate_succ_apply ..

private lemma walk_mono (n : ℕ) {u v : G → ℝ} (h : ∀ x, u x ≤ v x) (x : G) :
    walk P n u x ≤ walk P n v x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => rw [walk_succ, walk_succ]; exact step_mono P fun s _ => ih _

private lemma walk_const (n : ℕ) (c : ℝ) (x : G) : walk P n (fun _ => c) x = c := by
  rw [walk, Function.iterate_fixed (funext (step_const P c))]

private lemma walk_shift (n : ℕ) (u : G → ℝ) (a x : G) :
    walk P n (fun y => u (a * y)) x = walk P n u (a * x) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [walk_right, walk_right, funext (step_shift P u a), ih]

private lemma walk_sub (n : ℕ) (u v : G → ℝ) (x : G) :
    walk P n (fun y => u y - v y) x = walk P n u x - walk P n v x := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [walk_right, walk_right, walk_right, funext (step_sub P u v), ih]

private lemma walk_mul (n : ℕ) (u : G → ℝ) (c : ℝ) (x : G) :
    walk P n (fun y => c * u y) x = c * walk P n u x := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [walk_right, walk_right, funext (step_mul P u c), ih]

private lemma walk_sum {α : Type} (n : ℕ) (S : Finset α) (u : α → G → ℝ) (x : G) :
    walk P n (fun y => ∑ i ∈ S, u i y) x = ∑ i ∈ S, walk P n (u i) x := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp_rw [walk_right, funext (step_sum P S u), ih]

private lemma walk_fixed {u : G → ℝ} (hu : Harm P u) (n : ℕ) : walk P n u = u :=
  Function.iterate_fixed hu n

private lemma walk_abs (n : ℕ) {u v : G → ℝ} (h : ∀ x, |u x| ≤ v x) (x : G) :
    |walk P n u x| ≤ walk P n v x := by
  refine abs_le.mpr ⟨?_, walk_mono P n (fun y => (abs_le.mp (h y)).2) x⟩
  have h' := walk_mono P n (u := fun y => -1 * v y) (v := u)
    (fun y => by simpa using (abs_le.mp (h y)).1) x
  rw [walk_mul] at h'
  simpa using h'

private lemma slope_bound {u : G → ℝ} {L : ℝ} (h : Slope P u L) (x y : G) :
    |u (x * y) - u x| ≤ P.wordLength y * L := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic y
  rw [hl.eq]
  clear hl
  induction l generalizing x with
  | nil => simp
  | cons s l ih =>
    have hs := h x (P.wordProd [s]) (mem_ball P |>.mpr (P.wordLength_wordProd_le [s]))
    rw [show s :: l = [s] ++ l from rfl, P.wordProd_append, ← mul_assoc]
    refine (abs_sub_le _ (u (x * P.wordProd [s])) _).trans ?_
    simpa [add_mul] using add_le_add (ih (x * P.wordProd [s])) hs

private lemma propagate {u : G → ℝ} (hu : Harm P u) (hm : ∀ x, u x ≤ u 1) :
    ∀ x, u x = u 1 := by
  have extend (x : G) (hx : u x = u 1) (s : G) (hs : s ∈ ball P 1) : u (x * s) = u 1 := by
    have he : step P u x = step P (fun _ => u 1) x := by rw [step_const, hu, hx]
    unfold step at he
    exact (sum_eq_sum_iff_of_le (s := ball P 1) (f := fun t => u (x * t))
      (g := fun _ => u 1) (fun t _ => hm _)).mp ((div_left_inj₀ (step_pos P).ne').mp he) s hs
  intro x
  obtain ⟨l, rfl⟩ := P.wordProd_surjective x
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l s ih =>
    rw [P.wordProd_append]
    exact extend _ ih _ ((mem_ball P).mpr (P.wordLength_wordProd_le [s]))

/-! ### A nonzero harmonic coordinate -/

private lemma bounded_limit (F : Ultrafilter ℕ) (a : ℕ → ℝ) (M : ℝ)
    (ha : ∀ n, |a n| ≤ M) : ∃ l, Tendsto a (F : Filter ℕ) (𝓝 l) := by
  obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc (-M) M) (F.map a)
    (le_principal_iff.mpr (show ∀ᶠ n in (F : Filter ℕ), a n ∈ Set.Icc (-M) M from
      Eventually.of_forall fun n => abs_le.mp (ha n)))
  exact ⟨l, hl⟩

private lemma step_limit {F : Filter ℕ} {u : ℕ → G → ℝ} {v : G → ℝ}
    (h : ∀ x, Tendsto (fun n => u n x) F (𝓝 (v x))) (x : G) :
    Tendsto (fun n => step P (u n) x) F (𝓝 (step P v x)) :=
  (tendsto_finsetSum _ fun s _ => h (x * s)).div_const _

private def lengthFn (x : G) : ℝ := P.wordLength x

omit [Finite ι] in
private lemma length_diff (x y : G) :
    |lengthFn P (x * y) - lengthFn P x| ≤ lengthFn P y := by
  have h := P.wordLength_mul_le (x * y) y⁻¹
  rw [mul_inv_cancel_right, P.wordLength_inv] at h
  unfold lengthFn
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add']
  · exact_mod_cast P.wordLength_mul_le x y
  · exact_mod_cast h

private def potential (n : ℕ) (u : G → ℝ) (x : G) := ∑ j ∈ range n, walk P j u x

private lemma defect (n : ℕ) (u : G → ℝ) (x : G) :
    step P (potential P n u) x - potential P n u x = walk P n u x - u x := by
  unfold potential
  rw [step_sum P (range n) (fun j => walk P j u), ← sum_sub_distrib]
  simp_rw [← walk_succ]
  exact sum_range_sub (fun j => walk P j u x) n

private lemma walk_dist (n : ℕ) (x : G) :
    |walk P n (lengthFn P) x - lengthFn P x| ≤ walk P n (lengthFn P) 1 := by
  have h := walk_abs P n (u := fun z => lengthFn P (x * z) - lengthFn P x) (length_diff P x) 1
  rwa [walk_sub, walk_shift, mul_one, walk_const] at h

-- A uniform gradient estimate by the Laplacian would bound the expected displacement.
private lemma bounded_drift (C : ℝ) (hC : ∀ (f : G → ℝ) (L : ℝ), Slope P f L →
    ∀ b : ℝ, (∀ x, |step P f x - f x| ≤ b) → Slope P f (C * b)) (n : ℕ) :
    walk P n (lengthFn P) 1 ≤ 2 * C := by
  let d := lengthFn P
  let u := potential P n d
  have hd (s : G) (hs : s ∈ ball P 1) (x : G) : |d (s * x) - d x| ≤ 1 := by
    have h := length_diff P x⁻¹ s⁻¹
    rw [← mul_inv_rev] at h
    simp only [lengthFn, P.wordLength_inv] at h
    exact h.trans (by exact_mod_cast (mem_ball P).mp hs)
  have aux (s : G) (hs : s ∈ ball P 1) : u s - u 1 - (u 1 - u s⁻¹) ≤ C * 2 := by
    let f := fun x => d (s * x) - d x
    have hw (j : ℕ) (x : G) : |walk P j f x| ≤ 1 := by
      simpa only [walk_const] using walk_abs P j (u := f) (v := fun _ => 1) (hd s hs) x
    have hp (x : G) : |potential P n f x| ≤ n := by
      apply (abs_sum_le_sum_abs (fun j => walk P j f x) (range n)).trans
      simpa using sum_le_card_nsmul (range n) (fun j => |walk P j f x|) 1 (fun j _ => hw j x)
    have hb : Slope P (potential P n f) (n + (n : ℝ)) := fun x t _ =>
      (abs_sub _ _).trans (add_le_add (hp _) (hp _))
    have he (x : G) : potential P n f x = u (s * x) - u x := by
      simp only [potential, f, u, walk_sub, walk_shift, sum_sub_distrib]
    have h := hC _ _ hb 2 (fun x => by
      rw [defect]
      exact (abs_sub _ _).trans ((add_le_add (hw n x) (hd s hs x)).trans (by norm_num))) s⁻¹ s hs
    rw [he, he, inv_mul_cancel, mul_one, mul_inv_cancel] at h
    exact (le_abs_self _).trans h
  have hinv : ∑ s ∈ ball P 1, u s⁻¹ = ∑ s ∈ ball P 1, u s :=
    sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  have ha := sum_le_card_nsmul _ _ _ aux
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hinv] at ha
  have hz := defect P n d 1
  change step P u 1 - u 1 = walk P n d 1 - d 1 at hz
  have hd1 : d 1 = 0 := by simp [d, lengthFn]
  rw [hd1, sub_zero] at hz
  change walk P n d 1 ≤ _
  rw [← hz, step, sub_le_iff_le_add, div_le_iff₀ (step_pos P)]
  simp only [one_mul]
  have hc := hC (fun _ => 0) 0 (by intro x s _; simp) 1
    (by intro x; rw [step_const]; norm_num) 1 1 (by simp)
  simp only [sub_self, abs_zero, mul_one] at hc
  nlinarith [mul_nonneg (step_pos P).le hc]

private lemma approximate [Infinite G] (ε : ℝ) (hε : 0 < ε) :
    ∃ u : G → ℝ, u 1 = 0 ∧ Slope P u 1 ∧ (∃ s ∈ ball P 1, 1 / 2 ≤ |u s|) ∧
      ∀ x, |step P u x - u x| ≤ ε := by
  classical
  by_contra! hn
  let C := 1 / ε
  have hC0 : 0 < C := by unfold C; positivity
  have hC (f : G → ℝ) (L : ℝ) (hf : Slope P f L) (b : ℝ)
      (hb : ∀ x, |step P f x - f x| ≤ b) : Slope P f (C * b) := by
    let S := {r : ℝ | ∃ x : G, ∃ s ∈ ball P 1, r = |f (x * s) - f x|}
    let M := sSup S
    have hM : Slope P f M := by
      intro x s hs
      exact le_csSup (show BddAbove S from ⟨L, by rintro _ ⟨z, t, ht, rfl⟩; exact hf z t ht⟩)
        ⟨x, s, hs, rfl⟩
    intro x s hs
    apply (hM x s hs).trans
    by_contra! h
    have hb0 := (abs_nonneg _).trans (hb 1)
    have hm : 0 < M := (mul_nonneg hC0.le hb0).trans_lt h
    obtain ⟨_, ⟨z, t, ht, rfl⟩, hz⟩ := exists_lt_of_lt_csSup
      (show S.Nonempty from ⟨_, x, s, hs, rfl⟩) (show M / 2 < M by linarith)
    let u := fun y => M⁻¹ * (f (z * y) - f z)
    have h1 : u 1 = 0 := by simp [u]
    have h2 : Slope P u 1 := by
      intro y a ha
      simp only [u, ← mul_sub, sub_sub_sub_cancel_right, ← mul_assoc z, abs_mul, abs_inv,
        abs_of_pos hm]
      exact (inv_mul_le_iff₀ hm).2 (by simpa using hM (z * y) a ha)
    have h3 : 1 / 2 ≤ |u t| := by
      rw [show u t = _ from rfl, abs_mul, abs_inv, abs_of_pos hm, le_inv_mul_iff₀ hm]
      linarith
    obtain ⟨y, hy⟩ := hn u h1 h2 ⟨t, ht, h3⟩
    unfold u at hy
    rw [step_mul, step_sub, step_shift, step_const, ← mul_sub, sub_sub_sub_cancel_right,
      abs_mul, abs_inv, abs_of_pos hm, lt_inv_mul_iff₀ hm] at hy
    have : b < M * ε := (div_lt_iff₀ hε).mp (by simpa [C, div_eq_mul_inv, mul_comm] using h)
    linarith [hb (z * y)]
  have hw := bounded_drift P C hC
  obtain ⟨n, hn'⟩ := exists_nat_gt (C * (2 * C) + 1)
  let d := lengthFn P
  let u := potential P n d
  have hu (x : G) : |u x - n * d x| ≤ n * (2 * C) := by
    have h := abs_sum_le_sum_abs (fun j => walk P j d x - d x) (range n)
    have h' := h.trans (sum_le_card_nsmul _ _ (2 * C) fun j _ => (walk_dist P j x).trans (hw j))
    simpa [sum_sub_distrib, u, potential] using h'
  have hs : Slope P u (n * (2 * C) + n * (2 * C) + n) := by
    intro x s h
    have ht : |d (x * s) - d x| ≤ 1 :=
      (length_diff P x s).trans (by unfold lengthFn; exact_mod_cast (mem_ball P).mp h)
    rw [abs_le]
    constructor <;> nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2,
      (abs_le.mp (hu x)).1, (abs_le.mp (hu x)).2, (abs_le.mp (hu (x*s))).1,
      (abs_le.mp (hu (x*s))).2]
  have hbound := hC u _ hs (2 * C) fun x => by
    rw [show u = potential P n d by rfl, defect]; exact (walk_dist P n x).trans (hw n)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (n * (2 * C)))
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (ball P k)
  have hdx : (k : ℝ) < d x := by
    unfold d lengthFn
    exact_mod_cast lt_of_not_ge (mt (mem_ball P).mpr hx)
  have h1 : d 1 = 0 := by simp [d, lengthFn]
  have hl := slope_bound P hbound 1 x
  rw [one_mul] at hl
  change |u x - u 1| ≤ d x * _ at hl
  have hu1 := hu 1
  rw [h1] at hu1
  nlinarith [(abs_le.mp hl).2, (abs_le.mp hu1).2, (abs_le.mp (hu x)).1,
    mul_lt_mul_of_pos_right hn' (show 0 < d x by exact lt_of_le_of_lt (Nat.cast_nonneg k) hdx)]

private def coords : Submodule ℝ (G → ℝ) where
  carrier := {u | u 1 = 0 ∧ Harm P u ∧ ∃ L, Slope P u L}
  zero_mem' := by
    refine ⟨rfl, funext (step_const P 0), 0, ?_⟩
    intro x s _; simp
  add_mem' := by
    rintro u v ⟨hu, hu', L, hL⟩ ⟨hv, hv', M, hM⟩
    refine ⟨by simp [hu, hv], ?_, L + M, ?_⟩
    · funext x
      change step P (fun y => u y + v y) x = u x + v x
      rw [step_add, hu', hv']
    · intro x s hs
      simp only [Pi.add_apply, add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add (hL x s hs) (hM x s hs))
  smul_mem' := by
    rintro c u ⟨hu, hu', L, hL⟩
    refine ⟨by simp [hu], ?_, |c| * L, ?_⟩
    · funext x
      change step P (fun y => c * u y) x = c * u x
      rw [step_mul, hu']
    · intro x s hs
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hL x s hs) (abs_nonneg _)

private lemma nontrivial_coords [Infinite G] : Nontrivial (coords P) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  choose u h1 h2 h3 h4 using fun n : ℕ => approximate P (1 / (n + 1 : ℝ)) (by positivity)
  choose v hv using fun x => bounded_limit F (fun n => u n x) (P.wordLength x) fun n => by
    simpa [h1] using slope_bound P (h2 n) 1 x
  have hv1 : v 1 = 0 := tendsto_nhds_unique (hv 1) (by simp only [h1]; exact tendsto_const_nhds)
  have hv2 : Harm P v := by
    funext x
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.mono_left
      (Ultrafilter.of_le (atTop : Filter ℕ))
    have h := le_of_tendsto_of_tendsto' ((step_limit P hv x).sub (hv x)).abs hz (fun n => h4 n x)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have hv3 : Slope P v 1 := fun x s hs => le_of_tendsto ((hv (x * s)).sub (hv x)).abs
    (Eventually.of_forall fun n => h2 n x s hs)
  obtain ⟨s, _, hs⟩ := (ball P 1).frequently_exists.mp
    ((Eventually.of_forall (f := (F : Filter ℕ)) h3).frequently)
  have hvs := ge_of_tendsto (hv s).abs (Ultrafilter.frequently_iff_eventually.mp hs)
  refine ⟨⟨⟨v, hv1, hv2, 1, hv3⟩, 0, fun he => ?_⟩⟩
  have he' : v s = 0 := congrFun (congrArg Subtype.val he) s
  norm_num [he'] at hvs

private def shift (g : G) (u : coords P) : coords P :=
  ⟨fun x => u.val (g * x) - u.val g, by
    obtain ⟨L, hL⟩ := u.property.2.2
    refine ⟨by simp, ?_, L, ?_⟩
    · funext x
      rw [step_sub, step_shift, step_const, u.property.2.1]
    · intro x s hs
      rw [sub_sub_sub_cancel_right, ← mul_assoc]
      exact hL _ s hs⟩

/-! ### Entropy and the invariant energy form -/

private def prob (n : ℕ) (x y : G) : ℝ := by
  classical
  exact walk P n (fun z => if z = y then 1 else 0) x

private lemma walk_local (n : ℕ) {u v : G → ℝ} (x : G)
    (h : ∀ y, P.wordLength y ≤ P.wordLength x + n → u y = v y) :
    walk P n u x = walk P n v x := by
  induction n generalizing x with
  | zero => exact h x le_rfl
  | succ n ih =>
    rw [walk_succ, walk_succ, step, step]
    congr 1
    refine sum_congr rfl fun s hs => ih _ fun y hy => h _ ?_
    have := (mem_ball P).mp hs
    have := P.wordLength_mul_le x s
    omega

private lemma distribution (n m : ℕ) (x : G) (h : P.wordLength x + n ≤ m) (u : G → ℝ) :
    ∑ y ∈ ball P m, prob P n x y * u y = walk P n u x := by
  classical
  have he := walk_sum P n (ball P m) (fun y z => u y * if z = y then 1 else 0) x
  simp only [walk_mul] at he
  simp only [prob, mul_comm _ (u _)]
  rw [← he]
  refine walk_local P n x fun y hy => ?_
  simp [show y ∈ ball P m from (mem_ball P).mpr (hy.trans h)]

private lemma prob_sum (n m : ℕ) (x : G) (h : P.wordLength x + n ≤ m) :
    ∑ y ∈ ball P m, prob P n x y = 1 := by
  simpa only [mul_one, walk_const] using distribution P n m x h (fun _ => 1)

private lemma prob_nonneg (n : ℕ) (x y : G) : 0 ≤ prob P n x y := by
  classical
  rw [← walk_const P n 0 x, prob]
  exact walk_mono P n (fun z => by split <;> norm_num) x

private lemma prob_shift (n : ℕ) (x y : G) : prob P n x (x * y) = prob P n 1 y := by
  classical
  have h := walk_shift P n (fun z => if z = x * y then (1 : ℝ) else 0) x 1
  simp only [mul_right_inj, mul_one] at h
  exact h.symm

private def entropy (n : ℕ) : ℝ := walk P n (fun y => -Real.log (prob P n 1 y)) 1

private lemma entropy_shift (n : ℕ) (x : G) :
    walk P n (fun y => -Real.log (prob P n x y)) x = entropy P n := by
  have h := walk_shift P n (fun y => -Real.log (prob P n x y)) x 1
  simp only [prob_shift, mul_one] at h
  exact h.symm

private lemma entropy_bound (n : ℕ) : entropy P n ≤ Real.log (P.growth n) := by
  let N : ℝ := P.growth n
  have hN : 0 < N := by unfold N; exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le n
  have hs := prob_sum P n n 1 (by simp)
  rw [entropy, ← distribution P n n 1 (by simp)]
  calc
    _ ≤ ∑ y ∈ ball P n, ((1 : ℝ) / N - prob P n 1 y + prob P n 1 y * Real.log N) := by
      refine sum_le_sum fun y _ => ?_
      rcases (prob_nonneg P n 1 y).eq_or_lt with he | hp
      · rw [← he]; simpa using (show 0 ≤ 1 / N by positivity)
      have ht := Real.log_le_sub_one_of_pos (show 0 < (1 / N) / prob P n 1 y by positivity)
      rw [Real.log_div (by positivity) hp.ne', Real.log_div one_ne_zero hN.ne', Real.log_one] at ht
      have hu := mul_le_mul_of_nonneg_right ht hp.le
      rw [sub_mul _ 1, div_mul_cancel₀ _ hp.ne'] at hu
      linarith
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hs, sum_const, nsmul_eq_mul, card_ball]
      change N * (1 / N) - 1 + 1 * Real.log N = Real.log N
      field_simp
      ring

-- We only bound entropy at the radii in the hypothesis. If every sufficiently late
-- increment were large, summing would give a strictly larger lower growth exponent.
private lemma good_times (h : sparse P) :
    ∃ F : Ultrafilter ℕ, (F : Filter ℕ) ≤ atTop ∧
      ∀ᶠ n : ℕ in (F : Filter ℕ), (n + 1 : ℝ) * (entropy P (n + 1) - entropy P n) ≤ 32 := by
  suffices hf : ∃ᶠ n : ℕ in atTop, (n + 1 : ℝ) * (entropy P (n + 1) - entropy P n) ≤ 32 by
    obtain ⟨r, hr, hr'⟩ := exists_seq_forall_of_frequently hf
    exact ⟨(Ultrafilter.of atTop).map r, hr.mono_left (Ultrafilter.of_le atTop),
      Eventually.of_forall (f := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)) hr'⟩
  by_contra hf
  obtain ⟨m, hm⟩ := eventually_atTop.1 (not_frequently.mp hf)
  have hb (n : ℕ) (hn : m ≤ n) : entropy P m - 32 * Real.log (m + 1) ≤
      entropy P n - 32 * Real.log (n + 1) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hp : 0 < (n + 1 : ℝ) := by positivity
      have hg := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1 + 1) / (n + 1) by positivity)
      rw [Real.log_div (by positivity) hp.ne', add_div, div_self hp.ne', add_sub_cancel_left] at hg
      have hh := (div_lt_iff₀' hp).mpr (lt_of_not_ge (hm n hn))
      rw [div_eq_mul_inv] at hh hg
      push_cast
      linarith
  have ht : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨n, hg, hn, hl⟩ := (h.and_eventually ((eventually_ge_atTop m).and
    (ht.eventually (eventually_gt_atTop ((32 * Real.log (m + 1) - entropy P m) / 16))))).exists
  have hv : (P.growth n : ℝ) ≤ ((n : ℝ) + 1) ^ 16 := by
    exact_mod_cast hg.trans (Nat.pow_le_pow_left (Nat.le_succ n) 16)
  have he := (entropy_bound P n).trans (Real.log_le_log
    (by exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le n) hv)
  rw [Real.log_pow] at he
  norm_num at he
  linarith [hb n hn]

private lemma sqrt_log_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    (√a - √b) ^ 2 ≤ b - a + a * (-Real.log b) - a * (-Real.log a) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, Real.sq_sqrt hb]
  have h' := hab h
  have ht := Real.log_le_sub_one_of_pos (show 0 < √b / √a by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hb, Real.log_sqrt ha] at ht
  have hu := mul_le_mul_of_nonneg_right ht ha
  have hdiv : √b / √a * a = √a * √b := by
    calc
      _ = √b / √a * (√a * √a) := by rw [Real.mul_self_sqrt ha]
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm]
  rw [sub_mul _ 1, hdiv] at hu
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma walk_nonneg (n : ℕ) {u : G → ℝ} (hu : ∀ x, 0 ≤ u x) (x : G) :
    0 ≤ walk P n u x := by
  simpa only [walk_const] using walk_mono P n (u := fun _ => 0) hu x

private lemma walk_neighbor (n : ℕ) (u : G → ℝ) (hu : ∀ x, 0 ≤ u x) (s : G)
    (hs : s ∈ ball P 1) :
    walk P n u s ≤ walk P (n + 1) u 1 * (ball P 1).card := by
  rw [walk_succ, step, div_mul_cancel₀ _ (step_pos P).ne']
  simp only [one_mul]
  exact single_le_sum (fun y _ => walk_nonneg P n hu y) hs

private lemma hellinger (n : ℕ) (s : G) (hs : s ∈ ball P 1) :
    ∑ y ∈ ball P (n + 1), (√(prob P n s y) - √(prob P (n + 1) 1 y)) ^ 2 ≤
      (entropy P (n + 1) - entropy P n) * (ball P 1).card := by
  let q := prob P (n + 1) 1
  let u := fun y => -Real.log (q y)
  let D := fun x => walk P n u x - entropy P n
  have h (x : G) (hx : x ∈ ball P 1) :
      ∑ y ∈ ball P (n + 1), (√(prob P n x y) - √(q y)) ^ 2 ≤ D x := by
    have ht : P.wordLength x + n ≤ n + 1 := by have := (mem_ball P).mp hx; omega
    have ht' : P.wordLength 1 + (n + 1) ≤ n + 1 := by simp
    have hq (y : G) : 0 < prob P n x y → 0 < q y := by
      classical
      intro hpos
      have hu := walk_neighbor P n (fun z => if z = y then 1 else 0)
        (by intro z; split <;> simp) x hx
      have hp : 0 < q y * (ball P 1).card := hpos.trans_le hu
      exact pos_of_mul_pos_left hp (step_pos P).le
    apply (sum_le_sum (s := ball P (n + 1)) (fun y _ => sqrt_log_bound
      (prob_nonneg P n x y) (prob_nonneg P (n + 1) 1 y) (hq y))).trans
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, prob_sum P _ _ _ ht',
      prob_sum P _ _ _ ht, distribution P _ _ _ ht u,
      distribution P _ _ _ ht (fun y => -Real.log (prob P n x y)), entropy_shift,
      sub_self, zero_add]
  apply (h s hs).trans
  have hD (x : G) (hx : x ∈ ball P 1) : 0 ≤ D x :=
    (sum_nonneg fun _ _ => sq_nonneg _).trans (h x hx)
  apply (single_le_sum hD hs).trans
  change ∑ x ∈ ball P 1, (walk P n u x - entropy P n) ≤
    (walk P (n + 1) u 1 - entropy P n) * _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, walk_succ, step, sub_mul,
    div_mul_cancel₀ _ (step_pos P).ne']
  simp only [one_mul, mul_comm (entropy P n), le_refl]

-- A small entropy increment bounds the change of expectation across any one edge.
-- Cauchy–Schwarz pairs the difference of the square roots of the two laws with
-- their sum times the harmonic function.
private lemma gradient_estimate (n : ℕ) (u : G → ℝ) (hu : Harm P u) (x s : G)
    (hs : s ∈ ball P 1) :
    (u (x * s) - u x) ^ 2 ≤ 4 * ((ball P 1).card : ℝ) ^ 2 *
      (entropy P (n + 1) - entropy P n) * walk P (n + 1) (fun z => u z ^ 2) x := by
  let v := fun y => u (x * y)
  let p := prob P n s
  let q := prob P (n + 1) 1
  let S := ball P (n + 1)
  let A := fun y => √(p y) - √(q y)
  let B := fun y => (√(p y) + √(q y)) * v y
  let k : ℝ := (ball P 1).card
  let V := walk P (n + 1) (fun z => v z ^ 2) 1
  have ht : P.wordLength s + n ≤ n + 1 := by have := (mem_ball P).mp hs; omega
  have ht' : P.wordLength 1 + (n + 1) ≤ n + 1 := by simp
  have hV : 0 ≤ V := walk_nonneg P _ (fun _ => sq_nonneg _) _
  have hk : 1 ≤ k := by
    unfold k
    exact_mod_cast (show 1 ≤ (ball P 1).card from card_pos.mpr ⟨1, by simp⟩)
  have hv : Harm P v := by funext y; rw [show v = _ from rfl, step_shift, hu]
  have he : ∑ y ∈ S, A y * B y = u (x * s) - u x := by
    have h (y : G) : A y * B y = p y * v y - q y * v y := by
      unfold A B
      rw [← mul_assoc, mul_comm (_ - _) (_ + _), ← sq_sub_sq, Real.sq_sqrt (prob_nonneg P n s y),
        Real.sq_sqrt (prob_nonneg P (n + 1) 1 y), sub_mul]
    simp_rw [h]
    rw [sum_sub_distrib, distribution P _ _ _ ht v, distribution P _ _ _ ht' v,
      walk_fixed P hv, walk_fixed P hv]
    simp [v]
  have hB : ∑ y ∈ S, B y ^ 2 ≤ 4 * k * V := by
    have h (y : G) : B y ^ 2 ≤ 2 * (p y * v y ^ 2 + q y * v y ^ 2) := by
      unfold B
      rw [mul_pow, ← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        nlinarith [sq_nonneg (√(p y) - √(q y)), show √(p y) ^ 2 = p y from
          Real.sq_sqrt (prob_nonneg P n s y), show √(q y) ^ 2 = q y from
          Real.sq_sqrt (prob_nonneg P (n + 1) 1 y)]) (sq_nonneg _)
    apply (sum_le_sum (s := S) fun y _ => h y).trans
    rw [← mul_sum, sum_add_distrib, distribution P _ _ _ ht (fun z => v z ^ 2),
      distribution P _ _ _ ht' (fun z => v z ^ 2)]
    have hw : walk P n (fun z => v z ^ 2) s ≤ V * k :=
      walk_neighbor P _ _ (fun _ => sq_nonneg _) _ hs
    change 2 * (_ + V) ≤ _
    nlinarith
  have hv' : V = walk P (n + 1) (fun z => u z ^ 2) x := by
    simpa only [mul_one] using walk_shift P (n + 1) (fun z => u z ^ 2) x 1
  rw [← he, ← hv']
  apply (sum_mul_sq_le_sq_mul_sq S A B).trans
  apply (mul_le_mul (hellinger P n s hs) hB (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans (hellinger P n s hs))).trans
  unfold k
  exact le_of_eq (by ring)

private lemma walk_add (n : ℕ) (u v : G → ℝ) (x : G) :
    walk P n (fun y => u y + v y) x = walk P n u x + walk P n v x := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [walk_right, walk_right, walk_right, funext (step_add P u v), ih]

private lemma sq_step {u : G → ℝ} (hu : Harm P u) (x : G) :
    step P (fun y => u y ^ 2) x - u x ^ 2 = step P (fun y => (u y - u x) ^ 2) x := by
  simp only [sub_sq, show ∀ y, 2 * u y * u x = (2 * u x) * u y by intro; ring]
  rw [step_add, step_sub, step_mul, step_const, hu]
  ring

private lemma growth_of_step (u : G → ℝ) (K : ℝ) (h : ∀ y, step P u y - u y ≤ K)
    (x : G) (n : ℕ) : walk P n u x ≤ u x + n * K := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have hw := walk_mono P n (u := fun y => step P u y - u y) (v := fun _ => K) h x
    rw [walk_sub, walk_const, ← walk_right] at hw
    push_cast
    linarith

private lemma sq_defect {u : G → ℝ} (hu : Harm P u) {L : ℝ} (hL : Slope P u L)
    (x : G) : |step P (fun z => u z ^ 2) x - u x ^ 2| ≤ L ^ 2 := by
  rw [sq_step P hu, abs_of_nonneg (show 0 ≤ step P (fun y => (u y - u x) ^ 2) x from
    walk_nonneg P 1 (u := fun y => (u y - u x) ^ 2) (fun _ => sq_nonneg _) x)]
  apply le_trans _ (step_const P (L ^ 2) x).le
  exact step_mono P fun s hs => sq_le_sq.mpr ((hL x s hs).trans (le_abs_self _))

private lemma variance_bound {u : G → ℝ} (hu : Harm P u) {L : ℝ} (hL : Slope P u L)
    (x : G) (n : ℕ) : walk P n (fun z => u z ^ 2) x ≤ u x ^ 2 + n * L ^ 2 :=
  growth_of_step P (fun z => u z ^ 2) (L ^ 2)
    (fun y => (le_abs_self _).trans (sq_defect P hu hL y)) x n

private def moment (u v : coords P) (n : ℕ) (x : G) :=
  walk P (n + 1) (fun z => u.val z * v.val z) x / (n + 1 : ℝ)

private def energy (u : G → ℝ) (n : ℕ) (x : G) :=
  walk P (n + 1) (fun y => u y ^ 2) x / (n + 1 : ℝ)

private lemma energy_shift (g : G) (u : coords P) (n : ℕ) :
    energy P (shift P g u).val n 1 = energy P u.val n g - (u.val g) ^ 2 / (n + 1 : ℝ) := by
  unfold energy
  rw [← sub_div]
  congr 1
  change walk P _ (fun z => (u.val (g * z) - u.val g) ^ 2) 1 = _
  rw [show (fun z => (u.val (g * z) - u.val g) ^ 2) =
      (fun z => (u.val z - u.val g) ^ 2) ∘ (g * ·) from rfl, Function.comp_def,
      walk_shift P _ (fun z => (u.val z - u.val g) ^ 2), mul_one]
  simp only [sub_sq, show ∀ y, 2 * u.val y * u.val g = (2 * u.val g) * u.val y by intro; ring]
  rw [walk_add, walk_sub, walk_mul, walk_const, walk_fixed P u.property.2.1]
  ring

-- The normalized second moments have a common limit at all starting points.
-- Indeed, the limit as a function of the starting point is bounded and harmonic.
-- Applying the gradient estimate to the limit itself forces it to be constant.
private lemma energy_limit (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (ht : ∀ᶠ n : ℕ in (F : Filter ℕ), (n + 1 : ℝ) * (entropy P (n + 1) - entropy P n) ≤ 32)
    (u : coords P) :
    ∃ q : ℝ, (∀ x, Tendsto (fun n => energy P u.val n x) (F : Filter ℕ) (𝓝 q)) ∧
      0 ≤ q ∧ ∀ x, ∀ s ∈ ball P 1,
        (u.val (x * s) - u.val x) ^ 2 ≤ (128 * ((ball P 1).card : ℝ) ^ 2) * q := by
  let K := 128 * ((ball P 1).card : ℝ) ^ 2
  have zero (a : ℝ) : Tendsto (fun n : ℕ => a / (n + 1 : ℝ)) (F : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop).mono_left hF)
  have grad (v : G → ℝ) (hv : Harm P v) (x s : G) (hs : s ∈ ball P 1) :
      ∀ᶠ n in (F : Filter ℕ), (v (x * s) - v x) ^ 2 ≤ K * energy P v n x := by
    filter_upwards [ht] with n hn
    apply (gradient_estimate P n v hv x s hs).trans
    have hw := walk_nonneg P (n + 1) (u := fun z => v z ^ 2) (fun z => sq_nonneg _) x
    have hd := (le_div_iff₀' (show 0 < (n + 1 : ℝ) by positivity)).mpr hn
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 4 * ((ball P 1).card : ℝ) ^ 2 by positivity)) hw).trans
    unfold K energy
    exact le_of_eq (by ring)
  obtain ⟨L, hL⟩ := u.property.2.2
  have hu := u.property.2.1
  have bound (n : ℕ) (x : G) : |energy P u.val n x| ≤ (u.val x)^2 / (n + 1 : ℝ) + L^2 := by
    have hw := walk_nonneg P (n + 1) (u := fun z => u.val z ^ 2) (fun _ => sq_nonneg _) x
    rw [energy, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), add_mul,
      div_mul_cancel₀ _ (by positivity), mul_comm (L^2)]
    exact_mod_cast variance_bound P hu hL x (n + 1)
  choose Q hQ using fun x => bounded_limit F (fun n => energy P u.val n x) ((u.val x)^2 + L^2)
    fun n => (bound n x).trans (add_le_add (div_le_self (sq_nonneg _) (by simp)) le_rfl)
  have hmax (x : G) : |Q x| ≤ L^2 := by
    have hl := le_of_tendsto_of_tendsto' (hQ x).abs
      ((zero ((u.val x)^2)).add tendsto_const_nhds) (fun n => bound n x)
    rwa [zero_add] at hl
  have harmonic : Harm P Q := by
    funext x
    have he := (step_limit P (u := fun n => energy P u.val n) hQ x).sub (hQ x)
    suffices hh : |step P Q x - Q x| ≤ 0 from sub_eq_zero.mp (abs_nonpos_iff.mp hh)
    apply le_of_tendsto_of_tendsto' he.abs (zero (L^2))
    intro n
    have hw := walk_abs P (n + 1) (u := fun y => step P (fun z => u.val z ^ 2) y - u.val y ^ 2)
      (v := fun _ => L^2) (sq_defect P hu hL) x
    rw [walk_sub, walk_const, ← walk_right, walk_succ P (n + 1)] at hw
    have hdiv (v : G → ℝ) (a : ℝ) : step P (fun y => v y / a) x = step P v x / a := by
      simp only [step, ← sum_div]; rw [div_right_comm]
    unfold energy
    rw [hdiv, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n + 1 : ℝ))]
    exact div_le_div_of_nonneg_right hw (by positivity)
  have hc : Slope P Q 0 := by
    intro x s hs
    have he : (Q (x * s) - Q x) ^ 2 ≤ K * 0 := by
      apply ge_of_tendsto (tendsto_const_nhds.mul (zero ((L^2)^2)))
      filter_upwards [grad Q harmonic x s hs] with n hn
      refine hn.trans (mul_le_mul_of_nonneg_left ?_ (by unfold K; positivity))
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← walk_const P (n + 1) ((L^2)^2) x]
      exact walk_mono P _ (fun y => sq_le_sq.mpr ((hmax y).trans (le_abs_self _))) x
    rw [mul_zero] at he
    exact abs_nonpos_iff.mpr (by nlinarith)
  have hconst (x : G) : Q x = Q 1 := by
    have hh := slope_bound P hc 1 x
    rw [one_mul, mul_zero] at hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  refine ⟨Q 1, fun x => hconst x ▸ hQ x, ?_, fun x s hs => ?_⟩
  · apply ge_of_tendsto (hQ 1)
    exact Eventually.of_forall fun n => div_nonneg (walk_nonneg P _ (fun z => sq_nonneg _) _)
      (by positivity)
  · rw [← hconst x]
    exact ge_of_tendsto (tendsto_const_nhds.mul (hQ x)) (grad u.val hu x s hs)

private lemma invariant_form (h : sparse P) :
    ∃ (B : InnerProductSpace.Core ℝ (coords P)) (F : Filter ℕ) (K : ℝ),
      F.NeBot ∧ 0 ≤ K ∧
      (∀ u v, Tendsto (fun n => moment P u v n 1) F (𝓝 (B.inner u v))) ∧
      (∀ g u, B.inner (shift P g u) (shift P g u) = B.inner u u) ∧
      ∀ (u : coords P) x, ∀ s ∈ ball P 1, (u.val (x * s) - u.val x) ^ 2 ≤ K * B.inner u u := by
  obtain ⟨F, hF, ht⟩ := good_times P h
  choose Q hQ hpos hgrad using energy_limit P F hF ht
  let B := fun u v => (Q (u + v) - Q u - Q v) / 2
  have hl (u v : coords P) : Tendsto (fun n => moment P u v n 1) (F : Filter ℕ) (𝓝 (B u v)) := by
    have he := (((hQ (u+v) 1).sub (hQ u 1)).sub (hQ v 1)).div_const 2
    refine he.congr' (Eventually.of_forall fun n => ?_)
    unfold moment energy
    simp only [Submodule.coe_add, Pi.add_apply,
      show ∀ a b : ℝ, (a + b)^2 = a^2 + b^2 + 2 * (a*b) by intros; ring]
    rw [walk_add, walk_add, walk_mul]
    ring
  have diag (u : coords P) : B u u = Q u := by
    apply tendsto_nhds_unique (hl u u)
    simpa only [energy, moment, sq] using hQ u 1
  let b : InnerProductSpace.Core ℝ (coords P) := {
    inner := B
    conj_inner_symm := by
      intro u v
      change starRingEnd ℝ (B v u) = B u v
      simp only [RCLike.conj_to_real, B, add_comm v u]; ring
    re_inner_nonneg := by
      intro u
      simpa [diag] using hpos u
    add_left := by
      intro u v w
      apply tendsto_nhds_unique (hl (u+v) w)
      refine ((hl u w).add (hl v w)).congr' (Eventually.of_forall fun n => ?_)
      simp only [moment, Submodule.coe_add, Pi.add_apply, add_mul, walk_add, add_div]
    smul_left := by
      intro u v r
      change B (r • u) v = starRingEnd ℝ r * B u v
      rw [RCLike.conj_to_real]
      apply tendsto_nhds_unique (hl (r • u) v)
      refine (tendsto_const_nhds.mul (hl u v)).congr' (Eventually.of_forall fun n => ?_)
      simp only [moment, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_assoc,
        walk_mul, mul_div_assoc]
    definite := by
      intro u he
      change B u u = 0 at he
      rw [diag] at he
      have hs : Slope P u.val 0 := by
        intro x s hmem
        have hh := hgrad u x s hmem
        rw [he] at hh
        exact abs_nonpos_iff.mpr (by nlinarith)
      apply Subtype.ext
      funext x
      have hh := slope_bound P hs 1 x
      simpa [u.property.1] using hh }
  refine ⟨b, F, 128 * ((ball P 1).card : ℝ) ^ 2, inferInstance, by positivity, hl, ?_, ?_⟩
  · intro g u
    change B (shift P g u) (shift P g u) = B u u
    rw [diag, diag]
    apply tendsto_nhds_unique (hQ (shift P g u) 1)
    have hz : Tendsto (fun n : ℕ => (u.val g)^2 / (n + 1 : ℝ)) (F : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop).mono_left hF)
    simpa only [energy_shift, sub_zero] using (hQ u g).sub hz
  · intro u x s hs
    change _ ≤ _ * B u u
    rw [diag]
    exact hgrad u x s hs

-- For an orthonormal family, sum the squared gradients by testing against their
-- own linear combination. Each coordinate contributes one to the limiting trace.
private lemma trace_bound (B : InnerProductSpace.Core ℝ (coords P)) (F : Filter ℕ)
    [F.NeBot] (K : ℝ) (h0 : 0 ≤ K)
    (hlim : ∀ u v, Tendsto (fun n => moment P u v n 1) F (𝓝 (B.inner u v)))
    (hK : ∀ (u : coords P) x, ∀ s ∈ ball P 1,
      (u.val (x * s) - u.val x) ^ 2 ≤ K * B.inner u u) :
    FiniteDimensional ℝ (coords P) := by
  classical
  let : InnerProductSpace.Core ℝ (coords P) := B
  let : NormedAddCommGroup (coords P) := B.toNormedAddCommGroup
  let : InnerProductSpace ℝ (coords P) := InnerProductSpace.ofCore B.toCore
  have hb {m : ℕ} (u : Fin m → coords P) (hu : Orthonormal ℝ u) : (m : ℝ) ≤ K := by
    let f := fun x => ∑ i, ((u i).val x)^2
    have hd (x : G) (s : G) (hs : s ∈ ball P 1) :
        ∑ i, ((u i).val (x * s) - (u i).val x)^2 ≤ K := by
      let c := fun i => (u i).val (x * s) - (u i).val x
      let w := ∑ i, c i • u i
      have hw : w.val (x*s) - w.val x = ∑ i, (c i)^2 := by
        simp only [w, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib, ← mul_sub, c, sq]
      have hw' : B.inner w w = ∑ i, (c i)^2 := by
        change ⟪w, w⟫ = _
        simp only [w, sum_inner, real_inner_smul_left, inner_sum, real_inner_smul_right,
          orthonormal_iff_ite.mp hu, sq]
        simp
      have h := hK w x s hs
      rw [hw, hw'] at h
      change ∑ i, (c i)^2 ≤ K
      by_cases hpos : 0 < ∑ i, (c i)^2
      · rw [sq] at h
        exact le_of_mul_le_mul_right h hpos
      · exact (not_lt.mp hpos).trans h0
    have hd' (x : G) : step P f x - f x ≤ K := by
      change step P (fun z => ∑ i, ((u i).val z)^2) x - (∑ i, ((u i).val x)^2) ≤ K
      rw [step_sum P univ (fun i z => (u i).val z ^ 2), ← sum_sub_distrib]
      simp_rw [fun i => sq_step P (u i).property.2.1 x]
      rw [← step_sum P univ (fun i z => ((u i).val z - (u i).val x)^2)]
      exact (step_mono P (v := fun _ => K) (hd x)).trans (step_const P K x).le
    have hlim' (i : Fin m) : Tendsto (fun n => moment P (u i) (u i) n 1) F (𝓝 1) := by
      have he : B.inner (u i) (u i) = 1 := by
        change ⟪u i, u i⟫ = _
        simp only [orthonormal_iff_ite.mp hu, ↓reduceIte]
      rw [← he]
      exact hlim _ _
    have h := tendsto_finsetSum univ (fun i _ => hlim' i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    apply le_of_tendsto h
    apply Eventually.of_forall
    intro n
    have h0 : f 1 = 0 := by simp [f, fun i => (u i).property.1]
    have hh := growth_of_step P f K hd' 1 (n + 1)
    rw [h0, zero_add, Nat.cast_add, Nat.cast_one, mul_comm _ K] at hh
    simp only [moment, ← sum_div, ← walk_sum P _ univ (fun i z => (u i).val z * (u i).val z)]
    rw [div_le_iff₀ (by positivity)]
    simpa only [f, sq] using hh
  let b := Module.Basis.ofVectorSpace ℝ (coords P)
  rcases finite_or_infinite (Module.Basis.ofVectorSpaceIndex ℝ (coords P)) with hf | hi
  · exact Module.Finite.of_basis b
  obtain ⟨n, hn⟩ := exists_nat_gt K
  let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ (coords P))
  let v := fun i : Fin n => b (e i)
  have hv : LinearIndependent ℝ v := b.linearIndependent.comp _ (e.injective.comp Fin.val_injective)
  let V := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let a := stdOrthonormalBasis ℝ V
  have hu := hb _ (V.subtypeₗᵢ.orthonormal_comp_iff.mpr a.orthonormal)
  have hdim : Module.finrank ℝ V = n := by rw [finrank_span_eq_card hv, Fintype.card_fin]
  rw [hdim] at hu
  exact (hn.not_ge hu).elim

/-! ### The evaluation action -/
/-! ### The evaluation action -/

private lemma represent_eval {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] ℝ) : ∃ x : E, ∀ u, ⟪x, u⟫ = l u := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap l), fun u => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

public theorem evaluation_action [Infinite G] (h : sparse P) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (ρ : G →* (E ≃ᵃⁱ[ℝ] E)), Infinite ρ.range := by
  obtain ⟨B, F, K, hne, h0, hlim, hinv, hK⟩ := invariant_form P h
  have := trace_bound P B F K h0 hlim hK
  have := nontrivial_coords P
  let : InnerProductSpace.Core ℝ (coords P) := B
  let : NormedAddCommGroup (coords P) := B.toNormedAddCommGroup
  let : InnerProductSpace ℝ (coords P) := InnerProductSpace.ofCore B.toCore
  let V := coords P
  have hmul (g h : G) (u : V) : shift P h (shift P g u) = shift P (g*h) u := by
    ext x
    simp [shift, mul_assoc]
  have hone (u : V) : shift P 1 u = u := by
    ext x
    simp [shift, u.property.1]
  let A (g : G) : V ≃ₗᵢ[ℝ] V := {
    toFun := shift P g
    invFun := shift P g⁻¹
    left_inv := fun u => by rw [hmul, mul_inv_cancel, hone]
    right_inv := fun u => by rw [hmul, inv_mul_cancel, hone]
    map_add' := by intro u v; ext x; simp [shift]; ring
    map_smul' := by intro r u; ext x; simp [shift, mul_sub]
    norm_map' := by
      intro u
      have he : ⟪shift P g u, shift P g u⟫ = ⟪u, u⟫ := hinv g u
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he }
  let ev (g : G) : V →ₗ[ℝ] ℝ := (LinearMap.proj g).comp V.subtype
  choose w hw using fun g => represent_eval (ev g)
  change ∀ (g : G) (u : V), ⟪w g, u⟫ = u.val g at hw
  let T := fun g => (A g).symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ V (w g))
  have ht (g : G) (v u : V) : ⟪T g v, u⟫ = u.val g + ⟪v, shift P g u⟫ := by
    change ⟪w g + (A g).symm v, u⟫ = _
    rw [inner_add_left, hw, LinearIsometryEquiv.inner_map_eq_flip]
    rfl
  let ρ : G →* (V ≃ᵃⁱ[ℝ] V) := {
    toFun := T
    map_one' := by
      apply AffineIsometryEquiv.ext
      intro x
      change T 1 x = x
      exact ext_inner_right ℝ fun u => by rw [ht, hone, u.property.1, zero_add]
    map_mul' := by
      intro g h
      apply AffineIsometryEquiv.ext
      intro x
      change T (g*h) x = T g (T h x)
      apply ext_inner_right ℝ
      intro u
      rw [ht, ht, ht, hmul]
      change _ = u.val g + (u.val (g*h) - u.val g + _)
      ring }
  refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, ⟨fun hf => ?_⟩⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let := Fintype.ofFinite ρ.range
  obtain ⟨a, ha, hmax⟩ := univ.exists_max_image (fun g : ρ.range => ⟪g.val 0, u⟫) univ_nonempty
  obtain ⟨g, hg⟩ := a.property
  have he (x : G) : ⟪ρ x 0, u⟫ = u.val x := by
    change ⟪T x 0, u⟫ = _
    rw [ht, inner_zero_left, add_zero]
  have hle (x : G) : u.val x ≤ u.val g := by
    rw [← he, ← he, hg]
    exact hmax (ρ.rangeRestrict x) (mem_univ _)
  have hc : Harm P (fun x => u.val (g * x)) := by
    funext x
    rw [step_shift, u.property.2.1]
  have hall := propagate P hc (fun x => by simpa only [mul_one] using hle (g * x))
  have hx (x : G) : u.val x = u.val g := by simpa using hall (g⁻¹ * x)
  exact hu (Subtype.ext (funext fun x => (hx x).trans ((hx 1).symm.trans u.property.1)))

end MathlibExt.Probability.CayleyBonds
