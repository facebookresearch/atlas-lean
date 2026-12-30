/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import MathlibExt.GroupTheory.GroupGrowth
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.GroupGrowthFreeAndSubgroups
import MathlibExt.GroupTheory.GroupGrowthGenerators
import MathlibExt.Geometry.Euclidean.DiscreteIsometryGroups.NormalAbelian

/-!
# Groups of quadratic growth are almost abelian (Kourovka Notebook Problem 7.4)

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 7.4 (V. V.
Belyaev) (not read; unverified). UnsolvedMath record UM-00700410 (`KOU-7.4`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The proof builds a nonconstant Lipschitz harmonic function from finite random-walk averages.
At times of small entropy increment, normalized second moments define an invariant inner
product on the anchored harmonic Lipschitz functions. A trace estimate bounds the dimension,
so evaluation gives an affine action on a nonzero Euclidean space. In dimension at least two,
a planar grid forces discreteness by counting words. In every dimension the infinite image
is virtually abelian. Passing to finite index gives a map onto the integers whose kernel has
linear growth. Applying the same construction to an infinite kernel yields a cyclic subgroup
of finite index there, and a power of a lift of the generator centralizes a cyclic subgroup
of finite index in the kernel.
-/

namespace MathlibExt.GroupTheory.QuadraticGrowthVirtuallyAbelianKourovka7Problem4Wanted

/-- Kourovka 7.4 (V. V. Belyaev): a finitely generated group of quadratic growth (its growth
function with respect to a finite generating family is at most `C (n + 1) ^ 2`) has an abelian
subgroup of finite index. -/
@[expose] public def quadraticGrowthVirtuallyAbelian : Prop :=
  ∀ (G : Type) [Group G] (ι : Type) [Finite ι] (P : Group.Generators G ι),
    (∃ C : ℕ, ∀ n : ℕ, P.growth n ≤ C * (n + 1) ^ 2) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x

noncomputable section

open Finset Filter Topology
open scoped RealInnerProductSpace

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι)

private def Quad : Prop := ∃ C : ℕ, ∀ n : ℕ, P.growth n ≤ C * (n + 1) ^ 2

private def balls (n : ℕ) : Finset G :=
  (@Set.finite_coe_iff _ {g : G | P.wordLength g ≤ n}).mp (P.finite_wordLength_le n) |>.toFinset

@[simp] private lemma mem_balls {n : ℕ} {x : G} : x ∈ balls P n ↔ P.wordLength x ≤ n := by
  simp [balls]

private lemma card_balls (n : ℕ) : (balls P n).card = P.growth n := by
  rw [balls, ← Set.ncard_eq_toFinset_card _ (Set.finite_coe_iff.mp (P.finite_wordLength_le n))]
  exact (Nat.card_coe_set_eq _).symm

private def step (u : G → ℝ) (x : G) : ℝ :=
  (∑ s ∈ balls P 1, u (x * s)) / (balls P 1).card

private def walk (n : ℕ) (u : G → ℝ) := (step P)^[n] u

private def Harm (u : G → ℝ) : Prop := step P u = u

private def Slope (u : G → ℝ) (L : ℝ) : Prop :=
  ∀ x : G, ∀ s ∈ balls P 1, |u (x * s) - u x| ≤ L

private lemma step_pos : 0 < ((balls P 1).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨1, by simp⟩

private lemma step_const (c : ℝ) (x : G) : step P (fun _ => c) x = c := by
  simp only [step, sum_const, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (step_pos P).ne']

private lemma step_mono {u v : G → ℝ} {x : G}
    (h : ∀ s ∈ balls P 1, u (x * s) ≤ v (x * s)) : step P u x ≤ step P v x :=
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
    have hs := h x (P.wordProd [s]) (mem_balls P |>.mpr (P.wordLength_wordProd_le [s]))
    rw [show s :: l = [s] ++ l from rfl, P.wordProd_append, ← mul_assoc]
    refine (abs_sub_le _ (u (x * P.wordProd [s])) _).trans ?_
    simpa [add_mul] using add_le_add (ih (x * P.wordProd [s])) hs

private lemma propagate {u : G → ℝ} (hu : Harm P u) (hm : ∀ x, u x ≤ u 1) :
    ∀ x, u x = u 1 := by
  have extend (x : G) (hx : u x = u 1) (s : G) (hs : s ∈ balls P 1) : u (x * s) = u 1 := by
    have he : step P u x = step P (fun _ => u 1) x := by rw [step_const, hu, hx]
    unfold step at he
    exact (sum_eq_sum_iff_of_le (s := balls P 1) (f := fun t => u (x * t))
      (g := fun _ => u 1) (fun t _ => hm _)).mp ((div_left_inj₀ (step_pos P).ne').mp he) s hs
  intro x
  obtain ⟨l, rfl⟩ := P.wordProd_surjective x
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l s ih =>
    rw [P.wordProd_append]
    exact extend _ ih _ ((mem_balls P).mpr (P.wordLength_wordProd_le [s]))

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
  have hd (s : G) (hs : s ∈ balls P 1) (x : G) : |d (s * x) - d x| ≤ 1 := by
    have h := length_diff P x⁻¹ s⁻¹
    rw [← mul_inv_rev] at h
    simp only [lengthFn, P.wordLength_inv] at h
    exact h.trans (by exact_mod_cast (mem_balls P).mp hs)
  have aux (s : G) (hs : s ∈ balls P 1) : u s - u 1 - (u 1 - u s⁻¹) ≤ C * 2 := by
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
  have hinv : ∑ s ∈ balls P 1, u s⁻¹ = ∑ s ∈ balls P 1, u s :=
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
    ∃ u : G → ℝ, u 1 = 0 ∧ Slope P u 1 ∧ (∃ s ∈ balls P 1, 1 / 2 ≤ |u s|) ∧
      ∀ x, |step P u x - u x| ≤ ε := by
  classical
  by_contra! hn
  let C := 1 / ε
  have hC0 : 0 < C := by unfold C; positivity
  have hC (f : G → ℝ) (L : ℝ) (hf : Slope P f L) (b : ℝ)
      (hb : ∀ x, |step P f x - f x| ≤ b) : Slope P f (C * b) := by
    let S := {r : ℝ | ∃ x : G, ∃ s ∈ balls P 1, r = |f (x * s) - f x|}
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
      (length_diff P x s).trans (by unfold lengthFn; exact_mod_cast (mem_balls P).mp h)
    rw [abs_le]
    constructor <;> nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2,
      (abs_le.mp (hu x)).1, (abs_le.mp (hu x)).2, (abs_le.mp (hu (x*s))).1,
      (abs_le.mp (hu (x*s))).2]
  have hbound := hC u _ hs (2 * C) fun x => by
    rw [show u = potential P n d by rfl, defect]; exact (walk_dist P n x).trans (hw n)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (n * (2 * C)))
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (balls P k)
  have hdx : (k : ℝ) < d x := by
    unfold d lengthFn
    exact_mod_cast lt_of_not_ge (mt (mem_balls P).mpr hx)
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
  obtain ⟨s, _, hs⟩ := (balls P 1).frequently_exists.mp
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
    have := (mem_balls P).mp hs
    have := P.wordLength_mul_le x s
    omega

private lemma distribution (n m : ℕ) (x : G) (h : P.wordLength x + n ≤ m) (u : G → ℝ) :
    ∑ y ∈ balls P m, prob P n x y * u y = walk P n u x := by
  classical
  have he := walk_sum P n (balls P m) (fun y z => u y * if z = y then 1 else 0) x
  simp only [walk_mul] at he
  simp only [prob, mul_comm _ (u _)]
  rw [← he]
  refine walk_local P n x fun y hy => ?_
  simp [show y ∈ balls P m from (mem_balls P).mpr (hy.trans h)]

private lemma prob_sum (n m : ℕ) (x : G) (h : P.wordLength x + n ≤ m) :
    ∑ y ∈ balls P m, prob P n x y = 1 := by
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
    _ ≤ ∑ y ∈ balls P n, ((1 : ℝ) / N - prob P n 1 y + prob P n 1 y * Real.log N) := by
      refine sum_le_sum fun y _ => ?_
      rcases (prob_nonneg P n 1 y).eq_or_lt with he | hp
      · rw [← he]; simpa using (show 0 ≤ 1 / N by positivity)
      have ht := Real.log_le_sub_one_of_pos (show 0 < (1 / N) / prob P n 1 y by positivity)
      rw [Real.log_div (by positivity) hp.ne', Real.log_div one_ne_zero hN.ne', Real.log_one] at ht
      have hu := mul_le_mul_of_nonneg_right ht hp.le
      rw [sub_mul _ 1, div_mul_cancel₀ _ hp.ne'] at hu
      linarith
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hs, sum_const, nsmul_eq_mul, card_balls]
      change N * (1 / N) - 1 + 1 * Real.log N = Real.log N
      field_simp
      ring

private lemma good_times (h : Quad P) :
    ∃ F : Ultrafilter ℕ, (F : Filter ℕ) ≤ atTop ∧
      ∀ᶠ n : ℕ in (F : Filter ℕ), (n + 1 : ℝ) * (entropy P (n + 1) - entropy P n) ≤ 8 := by
  suffices hf : ∃ᶠ n : ℕ in atTop, (n + 1 : ℝ) * (entropy P (n + 1) - entropy P n) ≤ 8 by
    obtain ⟨r, hr, hr'⟩ := exists_seq_forall_of_frequently hf
    exact ⟨(Ultrafilter.of atTop).map r, (hr.mono_left (Ultrafilter.of_le atTop)),
      Eventually.of_forall (f := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)) hr'⟩
  obtain ⟨C, hC⟩ := h
  have hc : 0 < (C : ℝ) := by
    exact_mod_cast (show 0 < C by simpa [P.growth_zero, Nat.lt_iff_add_one_le] using hC 0)
  by_contra hf
  obtain ⟨m, hm⟩ := eventually_atTop.1 (not_frequently.mp hf)
  have hb (n : ℕ) (hn : m ≤ n) : entropy P m - 8 * Real.log (m + 1) ≤
      entropy P n - 8 * Real.log (n + 1) := by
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
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop m).and
    (ht.eventually (eventually_gt_atTop
      ((Real.log C - entropy P m + 8 * Real.log (m + 1)) / 6)))).exists
  have he := (entropy_bound P n).trans (Real.log_le_log
    (by exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le n)
    (show (P.growth n : ℝ) ≤ C * ((n : ℝ) + 1) ^ 2 by exact_mod_cast hC n))
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at he
  norm_num at he
  linarith [hb n hn]

-- A squared Hellinger distance is at most the relative entropy.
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
    (hs : s ∈ balls P 1) :
    walk P n u s ≤ walk P (n + 1) u 1 * (balls P 1).card := by
  rw [walk_succ, step, div_mul_cancel₀ _ (step_pos P).ne']
  simp only [one_mul]
  exact single_le_sum (fun y _ => walk_nonneg P n hu y) hs

private lemma hellinger (n : ℕ) (s : G) (hs : s ∈ balls P 1) :
    ∑ y ∈ balls P (n + 1), (√(prob P n s y) - √(prob P (n + 1) 1 y)) ^ 2 ≤
      (entropy P (n + 1) - entropy P n) * (balls P 1).card := by
  let q := prob P (n + 1) 1
  let u := fun y => -Real.log (q y)
  let D := fun x => walk P n u x - entropy P n
  have h (x : G) (hx : x ∈ balls P 1) :
      ∑ y ∈ balls P (n + 1), (√(prob P n x y) - √(q y)) ^ 2 ≤ D x := by
    have ht : P.wordLength x + n ≤ n + 1 := by have := (mem_balls P).mp hx; omega
    have ht' : P.wordLength 1 + (n + 1) ≤ n + 1 := by simp
    have hq (y : G) : 0 < prob P n x y → 0 < q y := by
      classical
      intro hpos
      have hu := walk_neighbor P n (fun z => if z = y then 1 else 0)
        (by intro z; split <;> simp) x hx
      have hp : 0 < q y * (balls P 1).card := hpos.trans_le hu
      exact pos_of_mul_pos_left hp (step_pos P).le
    apply (sum_le_sum (s := balls P (n + 1)) (fun y _ => sqrt_log_bound
      (prob_nonneg P n x y) (prob_nonneg P (n + 1) 1 y) (hq y))).trans
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, prob_sum P _ _ _ ht',
      prob_sum P _ _ _ ht, distribution P _ _ _ ht u,
      distribution P _ _ _ ht (fun y => -Real.log (prob P n x y)), entropy_shift,
      sub_self, zero_add]
  apply (h s hs).trans
  have hD (x : G) (hx : x ∈ balls P 1) : 0 ≤ D x :=
    (sum_nonneg fun _ _ => sq_nonneg _).trans (h x hx)
  apply (single_le_sum hD hs).trans
  change ∑ x ∈ balls P 1, (walk P n u x - entropy P n) ≤
    (walk P (n + 1) u 1 - entropy P n) * _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, walk_succ, step, sub_mul,
    div_mul_cancel₀ _ (step_pos P).ne']
  simp only [one_mul, mul_comm (entropy P n), le_refl]

-- A small entropy increment bounds the change of expectation across any one edge.
-- Cauchy–Schwarz pairs the difference of the square roots of the two laws with
-- their sum times the harmonic function.
private lemma gradient_estimate (n : ℕ) (u : G → ℝ) (hu : Harm P u) (x s : G)
    (hs : s ∈ balls P 1) :
    (u (x * s) - u x) ^ 2 ≤ 4 * ((balls P 1).card : ℝ) ^ 2 *
      (entropy P (n + 1) - entropy P n) * walk P (n + 1) (fun z => u z ^ 2) x := by
  let v := fun y => u (x * y)
  let p := prob P n s
  let q := prob P (n + 1) 1
  let S := balls P (n + 1)
  let A := fun y => √(p y) - √(q y)
  let B := fun y => (√(p y) + √(q y)) * v y
  let k : ℝ := (balls P 1).card
  let V := walk P (n + 1) (fun z => v z ^ 2) 1
  have ht : P.wordLength s + n ≤ n + 1 := by have := (mem_balls P).mp hs; omega
  have ht' : P.wordLength 1 + (n + 1) ≤ n + 1 := by simp
  have hV : 0 ≤ V := walk_nonneg P _ (fun _ => sq_nonneg _) _
  have hk : 1 ≤ k := by
    unfold k
    exact_mod_cast (show 1 ≤ (balls P 1).card from card_pos.mpr ⟨1, by simp⟩)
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
    (ht : ∀ᶠ n : ℕ in (F : Filter ℕ), (n + 1 : ℝ) * (entropy P (n + 1) - entropy P n) ≤ 8)
    (u : coords P) :
    ∃ q : ℝ, (∀ x, Tendsto (fun n => energy P u.val n x) (F : Filter ℕ) (𝓝 q)) ∧
      0 ≤ q ∧ ∀ x, ∀ s ∈ balls P 1,
        (u.val (x * s) - u.val x) ^ 2 ≤ (32 * ((balls P 1).card : ℝ) ^ 2) * q := by
  let K := 32 * ((balls P 1).card : ℝ) ^ 2
  have zero (a : ℝ) : Tendsto (fun n : ℕ => a / (n + 1 : ℝ)) (F : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop).mono_left hF)
  have grad (v : G → ℝ) (hv : Harm P v) (x s : G) (hs : s ∈ balls P 1) :
      ∀ᶠ n in (F : Filter ℕ), (v (x * s) - v x) ^ 2 ≤ K * energy P v n x := by
    filter_upwards [ht] with n hn
    apply (gradient_estimate P n v hv x s hs).trans
    have hw := walk_nonneg P (n + 1) (u := fun z => v z ^ 2) (fun z => sq_nonneg _) x
    have hd := (le_div_iff₀' (show 0 < (n + 1 : ℝ) by positivity)).mpr hn
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 4 * ((balls P 1).card : ℝ) ^ 2 by positivity)) hw).trans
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

private lemma invariant_form (h : Quad P) :
    ∃ (B : InnerProductSpace.Core ℝ (coords P)) (F : Filter ℕ) (K : ℝ),
      F.NeBot ∧ 0 ≤ K ∧
      (∀ u v, Tendsto (fun n => moment P u v n 1) F (𝓝 (B.inner u v))) ∧
      (∀ g u, B.inner (shift P g u) (shift P g u) = B.inner u u) ∧
      ∀ (u : coords P) x, ∀ s ∈ balls P 1, (u.val (x * s) - u.val x) ^ 2 ≤ K * B.inner u u := by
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
  refine ⟨b, F, 32 * ((balls P 1).card : ℝ) ^ 2, inferInstance, by positivity, hl, ?_, ?_⟩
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
    (hK : ∀ (u : coords P) x, ∀ s ∈ balls P 1,
      (u.val (x * s) - u.val x) ^ 2 ≤ K * B.inner u u) :
    FiniteDimensional ℝ (coords P) := by
  classical
  let : InnerProductSpace.Core ℝ (coords P) := B
  let : NormedAddCommGroup (coords P) := B.toNormedAddCommGroup
  let : InnerProductSpace ℝ (coords P) := InnerProductSpace.ofCore B.toCore
  have hb {m : ℕ} (u : Fin m → coords P) (hu : Orthonormal ℝ u) : (m : ℝ) ≤ K := by
    let f := fun x => ∑ i, ((u i).val x)^2
    have hd (x : G) (s : G) (hs : s ∈ balls P 1) :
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

private def Directions {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) : Prop := ∀ v : E, v ≠ 0 → ∃ g : G, 0 < ⟪v, ρ g 0⟫

private lemma represent_eval {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] ℝ) : ∃ x : E, ∀ u, ⟪x, u⟫ = l u := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap l), fun u => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

private lemma evaluation_action [Infinite G] (h : Quad P) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : Nontrivial E) (ρ : G →* (E ≃ᵃⁱ[ℝ] E)), Directions ρ := by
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
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, ρ, ?_⟩
  intro u hu
  by_contra! hle
  apply hu
  apply Subtype.ext
  funext g
  have hm (x : G) : u.val x ≤ u.val 1 := by
    have hx := hle x
    change ⟪u, T x 0⟫ ≤ 0 at hx
    rw [real_inner_comm, ht, inner_zero_left, add_zero] at hx
    rwa [u.property.1]
  exact (propagate P u.property.2.1 hm g).trans u.property.1

section Geometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (ρ : G →* (E ≃ᵃⁱ[ℝ] E))

private lemma forward_steps (h : Directions ρ) :
    ∃ (S : Finset G) (δ : ℝ), 0 < δ ∧ ∀ v : E, ∃ s ∈ S, δ * ‖v‖ ≤ ⟪v, ρ s 0⟫ := by
  classical
  let U := fun p : G × {r : ℝ // 0 < r} => {v : E | p.2.val < ⟪v, ρ p.1 0⟫}
  have cover : Metric.sphere (0 : E) 1 ⊆ ⋃ p, U p := by
    intro v hv
    have hv' : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
    obtain ⟨g, hg⟩ := h v (by intro he; simp [he] at hv')
    exact Set.mem_iUnion.mpr ⟨(g, ⟨⟪v, ρ g 0⟫ / 2, half_pos hg⟩), half_lt_self hg⟩
  obtain ⟨T, hT⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U
    (fun _ => isOpen_lt continuous_const (continuous_id.inner continuous_const)) cover
  have hn : T.Nonempty := by
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr (by norm_num : (0:ℝ) ≤ 1)
    obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (hT hv)
    exact ⟨p, hp⟩
  obtain ⟨p, _, hp⟩ := T.exists_min_image (fun p => p.2.val) hn
  refine ⟨insert 1 (T.image Prod.fst), p.2.val, p.2.property, fun v => ?_⟩
  by_cases hv : v = 0
  · exact ⟨1, mem_insert_self .., by simp [hv]⟩
  have hv' : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) hv
  obtain ⟨q, hq, he⟩ := Set.mem_iUnion₂.mp (hT hv')
  refine ⟨q.1, mem_insert_of_mem (mem_image_of_mem _ hq), ?_⟩
  change q.2.val < ⟪‖v‖⁻¹ • v, ρ q.1 0⟫ at he
  rw [real_inner_smul_left, lt_inv_mul_iff₀ (norm_pos_iff.mpr hv)] at he
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (hp q hq) (norm_nonneg v)).trans he.le

private lemma orbit_net (h : Directions ρ) :
    ∃ (L : ℕ) (D : ℝ), 0 < D ∧ ∀ n : ℕ, ∀ v : E, ‖v‖ ≤ n →
      ∃ g ∈ balls P (L * n), dist v (ρ g 0) ≤ D := by
  obtain ⟨S, δ, hδ, hS⟩ := forward_steps ρ h
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image (fun s => ‖ρ s 0‖ ^ 2)
    (by obtain ⟨s, hs, _⟩ := hS 0; exact ⟨s, hs⟩)
  let D := δ + ‖ρ a 0‖ ^ 2 / δ
  have hd : δ ≤ D := le_add_of_nonneg_right (by positivity)
  have advance (v : E) (hv : D < ‖v‖) : ∃ s ∈ S, ‖(ρ s).symm v‖ ≤ ‖v‖ - δ / 2 := by
    obtain ⟨s, hs, hinner⟩ := hS v
    have hsq : ‖ρ a 0‖ ^ 2 ≤ ‖v‖ * δ := (div_le_iff₀ hδ).mp
      ((le_add_of_nonneg_left hδ.le).trans hv.le)
    refine ⟨s, hs, ?_⟩
    rw [← dist_zero_right, ← (ρ s).dist_map, AffineIsometryEquiv.apply_symm_apply,
      dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by linarith), norm_sub_sq_real]
    nlinarith [hmax s hs]
  let L := S.sup P.wordLength
  have reach (m : ℕ) (v : E) (hv : ‖v‖ ≤ D + m * (δ / 2)) :
      ∃ g ∈ balls P (L * m), dist v (ρ g 0) ≤ D := by
    induction m generalizing v with
    | zero => exact ⟨1, by simp, by simpa using hv⟩
    | succ m ih =>
      by_cases hd' : ‖v‖ ≤ D
      · exact ⟨1, by simp, by simpa using hd'⟩
      obtain ⟨s, hs, hs'⟩ := advance v (lt_of_not_ge hd')
      obtain ⟨g, hg, hg'⟩ := ih ((ρ s).symm v) (by push_cast at hv; linarith)
      refine ⟨s * g, (mem_balls P).mpr ?_, ?_⟩
      · have hl : P.wordLength s ≤ L := le_sup (f := P.wordLength) hs
        have hg'' := (mem_balls P).mp hg
        rw [Nat.mul_succ]
        exact (P.wordLength_mul_le _ _).trans (by omega)
      · rw [map_mul]
        change dist v (ρ s (ρ g 0)) ≤ _
        simpa using ((ρ s).dist_map ((ρ s).symm v) (ρ g 0)).le.trans hg'
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  rw [div_lt_iff₀ hδ] at hk
  refine ⟨L * k, D, hδ.trans_le hd, fun n v hv => ?_⟩
  rw [mul_assoc]
  apply reach
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α := ℝ) n)]

omit [Nontrivial E] in
private lemma grid (hdim : 2 ≤ Module.finrank ℝ E) (m n : ℕ) :
    ∃ v : Fin (n + 1) × Fin (n + 1) → E, (∀ i, ‖v i‖ ≤ ((2 * m * n : ℕ) : ℝ)) ∧
      ∀ i j, dist (v i) (v j) < m → i = j := by
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let c : Fin (n + 1) → ℝ := fun i => (i.val : ℝ) * m
  let v : Fin (n + 1) × Fin (n + 1) → E := fun i => c i.1 • b i₀ + c i.2 • b i₁
  have hb (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E)) : ‖c i • b k‖ ≤ (n : ℝ) * m := by
    rw [norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by unfold c; positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (by positivity)
  refine ⟨v, fun i => (norm_add_le _ _).trans ?_, fun i j hij => ?_⟩
  · push_cast
    nlinarith [hb i.1 i₀, hb i.2 i₁]
  have hp (k : Fin (Module.finrank ℝ E)) : |⟪v i, b k⟫ - ⟪v j, b k⟫| < m := by
    rw [← inner_sub_left]
    apply (abs_real_inner_le_norm _ _).trans_lt
    rwa [b.orthonormal.1, mul_one, ← dist_eq_norm]
  have he (p q : Fin (n + 1)) (hlt : |c p - c q| < m) : p = q := by
    apply Fin.ext
    have := abs_lt.mp hlt
    unfold c at this
    rcases lt_trichotomy p.val q.val with h | h | h
    · have ht : (p.val : ℝ) + 1 ≤ q.val := by exact_mod_cast h
      nlinarith [this.1]
    · exact h
    · have ht : (q.val : ℝ) + 1 ≤ p.val := by exact_mod_cast h
      nlinarith [this.2]
  refine Prod.ext (he _ _ ?_) (he _ _ ?_)
  · simpa only [v, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal,
      hne.symm, ↓reduceIte, mul_one, mul_zero, add_zero] using hp i₀
  · simpa only [v, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal,
      hne, ↓reduceIte, mul_one, mul_zero, zero_add] using hp i₁

-- Multiply the lifts of a separated grid by any finite family moving the origin
-- at most R. The resulting products are distinct, so quadratic growth bounds
-- the size of that family independently of the word lengths of its members.
private lemma bounded_preimage (h : Quad P) (hd : Directions ρ) (hdim : 2 ≤ Module.finrank ℝ E)
    (R : ℝ) : {g : G | ‖ρ g 0‖ ≤ R}.Finite := by
  classical
  obtain ⟨C, hC⟩ := h
  obtain ⟨L, D, _, hnet⟩ := orbit_net P ρ hd
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (D + R))
  let K := L * (2 * m)
  by_contra hinf
  let S := {g : G | ‖ρ g 0‖ ≤ R}
  have : Infinite S := Set.infinite_coe_iff.mpr hinf
  let N := C * (K + 1)^2 + 1
  let t : Fin N → G := fun i => (Infinite.natEmbedding S i).val
  have ht : Function.Injective t := Subtype.val_injective.comp
    ((Infinite.natEmbedding S).injective.comp Fin.val_injective)
  let n := univ.sup (fun i => P.wordLength (t i))
  obtain ⟨v, hv, hsep⟩ := grid (E := E) hdim m n
  choose a ha ha' using fun i => hnet _ _ (hv i)
  have close (i j) : dist (v i) (ρ (a i * t j) 0) ≤ D + R := by
    rw [map_mul]
    apply (dist_triangle _ (ρ (a i) 0) _).trans
    apply add_le_add (ha' i)
    change dist (ρ (a i) 0) (ρ (a i) (ρ (t j) 0)) ≤ _
    rw [AffineIsometryEquiv.dist_map, dist_zero_left]
    exact (Infinite.natEmbedding S j).property
  let F : (Fin (n + 1) × Fin (n + 1)) × Fin N → {g : G // P.wordLength g ≤ K*n + n} :=
    fun p => ⟨a p.1 * t p.2, by
      apply (P.wordLength_mul_le _ _).trans
      apply Nat.add_le_add _ (le_sup (f := fun j => P.wordLength (t j)) (mem_univ p.2))
      simpa only [K, mul_assoc] using (mem_balls P).mp (ha p.1)⟩
  have hi : Function.Injective F := by
    rintro ⟨i, k⟩ ⟨j, l⟩ he
    have he' : a i * t k = a j * t l := congrArg Subtype.val he
    have hij : i = j := by
      apply hsep
      apply (dist_triangle _ (ρ (a i * t k) 0) _).trans_lt
      have hh := close i k
      rw [he'] at hh ⊢
      linarith [close j l, dist_comm (v j) (ρ (a j * t l) 0)]
    subst j
    exact Prod.ext rfl (ht (mul_left_cancel he'))
  have := P.finite_wordLength_le (K*n+n)
  have hc := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin] at hc
  have ht' : K*n+n + 1 ≤ (K+1)*(n + 1) := by nlinarith
  have hh := hc.trans ((hC _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left ht' 2)))
  rw [mul_pow] at hh
  unfold N at hh
  nlinarith

private lemma discrete_image (h : Quad P) (hd : Directions ρ) (hdim : 2 ≤ Module.finrank ℝ E) :
    DiscreteTopology ρ.range := by
  rw [AffineIsometryEquiv.discreteTopology_iff_finite_dist_le]
  intro x r
  apply ((bounded_preimage P ρ h hd hdim (‖x‖ + r + ‖x‖)).image ρ).subset
  rintro _ ⟨⟨g, rfl⟩, hg⟩
  refine ⟨g, ?_, rfl⟩
  have hh := dist_triangle4 (ρ g 0) (ρ g x) x 0
  rw [dist_zero_right, AffineIsometryEquiv.dist_map, dist_zero_left, dist_zero_right] at hh
  exact hh.trans (add_le_add (add_le_add le_rfl hg) le_rfl)

private def VirtAb (A : Type) [Group A] : Prop :=
  ∃ H : Subgroup A, H.FiniteIndex ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x

private lemma line_image (hdim : Module.finrank ℝ E < 2) : VirtAb ρ.range := by
  classical
  have hd : Module.finrank ℝ E = 1 := by have := Module.finrank_pos (R := ℝ) (M := E); omega
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hd
  have hfin : Finite (E ≃ₗᵢ[ℝ] E) := by
    have hh (A : E ≃ₗᵢ[ℝ] E) : A v ∈ ({v, -v} : Set E) := by
      obtain ⟨c, hc⟩ := hspan (A v)
      have he := congrArg norm hc
      rw [norm_smul, Real.norm_eq_abs, A.norm_map] at he
      have h1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (he.trans (one_mul ‖v‖).symm)
      rw [← hc]
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h1 with rfl | rfl <;> simp
    have : Finite (↥({v, -v} : Set E)) := (Set.toFinite _).to_subtype
    apply Finite.of_injective (fun A => (⟨A v, hh A⟩ : ↥({v, -v} : Set E)))
    intro A B he
    have he' : A v = B v := congrArg Subtype.val he
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨c, rfl⟩ := hspan x
    rw [map_smul, map_smul, he']
  let φ := (AffineIsometryEquiv.linearIsometryEquivHom E).comp ρ.range.subtype
  refine ⟨φ.ker, inferInstance, fun x hx y hy => ?_⟩
  have htranslation (a : ρ.range) (ha : a ∈ φ.ker) (z : E) : a.val z = a.val 0 + z := by
    have he : a.val.linearIsometryEquiv = 1 := ha
    rw [AffineIsometryEquiv.apply_eq_add a.val z, he]; rfl
  apply Subtype.ext
  apply AffineIsometryEquiv.ext
  intro z
  change x.val (y.val z) = y.val (x.val z)
  rw [htranslation x hx, htranslation y hy z, htranslation y hy (x.val z), htranslation x hx z,
    add_left_comm]

private lemma image_virtAb (h : Quad P) (hd : Directions ρ) : VirtAb ρ.range := by
  by_cases hdim : 2 ≤ Module.finrank ℝ E
  · have := discrete_image P ρ h hd hdim
    obtain ⟨_, hK⟩ := AffineIsometryEquiv.exists_abelian_normal_finiteIndex (E := E)
    obtain ⟨N, _, _, hc, _, hi, _⟩ := hK ρ.range
    exact ⟨N.subgroupOf ρ.range, hi, fun x hx y hy => Subtype.ext (hc x hx y hy)⟩
  · exact line_image ρ (not_le.mp hdim)

end Geometry

/-! ### An infinite cyclic quotient and its kernel -/

private def VirtualZ (A : Type) [Group A] : Prop :=
  ∃ H : Subgroup A, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f

private lemma virtualZ_of_quotient {A : Type} [Group A] [Infinite A] [Group.FG G]
    (φ : G →* A) (hs : Function.Surjective φ) (h : VirtAb A) : VirtualZ G := by
  classical
  obtain ⟨H, hH, hc⟩ := h
  have : Group.FG A := Group.fg_of_surjective hs
  have : Infinite H := ⟨fun hf => by
    have := (H.finite_iff_finite_and_finiteIndex).mpr ⟨hf, hH⟩
    exact not_finite A⟩
  let : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun x y => Subtype.ext (hc x x.property y y.property) }
  obtain ⟨I, J, _, _, p, hp, e, ⟨b⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  have hJ : Nonempty J := by
    by_contra! hn
    have hp' (i : I) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have := Finite.of_injective b b.injective
    exact not_finite H
  obtain ⟨j⟩ := hJ
  let ψ : H →* Multiplicative ℤ :=
    (Pi.evalMonoidHom (fun _ : J => Multiplicative ℤ) j).comp
      ((MonoidHom.fst _ _).comp b.toMonoidHom)
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨x, hx⟩ := b.surjective (fun _ => z, 1)
    exact ⟨x, by change (b x).1 j = z; rw [hx]⟩
  exact ⟨H.comap φ, inferInstance, ψ.comp (φ.subgroupComap H),
    hψ.comp (φ.subgroupComap_surjective H hs)⟩

private lemma virtualZ [Infinite G] (h : Quad P) : VirtualZ G := by
  obtain ⟨E, _, _, _, _, ρ, hd⟩ := evaluation_action P h
  have : Group.FG G := P.fg
  have : Infinite ρ.range := by
    classical
    refine ⟨fun hfin => ?_⟩
    let := Fintype.ofFinite ρ.range
    obtain ⟨a, _, ha⟩ := univ.exists_max_image (fun g : ρ.range => ‖g.val 0‖) univ_nonempty
    obtain ⟨L, D, _, hnet⟩ := orbit_net P ρ hd
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr (by norm_num : (0:ℝ) ≤ 1)
    rw [Metric.mem_sphere, dist_zero_right] at hv
    obtain ⟨n, hn⟩ := exists_nat_gt (D + ‖a.val 0‖)
    have he : ‖(n : ℝ) • v‖ = n := by simp [norm_smul, hv]
    obtain ⟨g, _, hg⟩ := hnet n _ he.le
    have htriangle := dist_triangle ((n : ℝ) • v) (ρ g 0) 0
    rw [dist_zero_right, he, dist_zero_right] at htriangle
    have hg' : ‖ρ g 0‖ ≤ ‖a.val 0‖ := ha (ρ.rangeRestrict g) (mem_univ _)
    linarith
  exact virtualZ_of_quotient ρ.rangeRestrict ρ.rangeRestrict_surjective (image_virtAb P ρ h hd)

omit [Finite ι] in
private lemma length_pow (a : G) (n : ℕ) : P.wordLength (a^n) ≤ P.wordLength a * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add_right ih _)

private lemma count_in_ball {α : Type} (r : ℕ) (v : α → G) (hv : Function.Injective v)
    (h : ∀ x, P.wordLength (v x) ≤ r) : Nat.card α ≤ P.growth r := by
  have := P.finite_wordLength_le r
  exact Nat.card_le_card_of_injective (fun x => ⟨v x, h x⟩)
    (fun _ _ he => hv (congrArg Subtype.val he))

open Multiplicative Subgroup

private lemma generator_powers : Function.Injective (fun n : ℕ => (ofAdd (1 : ℤ))^n) := by
  intro m n he
  simpa [toAdd_pow] using congrArg toAdd he

variable (f : G →* Multiplicative ℤ)

private def shortKernel (r : ℕ) : Set G := {g : G | g ∈ f.ker ∧ P.wordLength g ≤ r}

-- If the subgroup generated by short kernel elements grows strictly at every
-- second radius, adjoining a new translate doubles a set of words at each step.
private lemma stable_radius (h : Quad P) (b : ℕ) : ∃ r ≥ b,
    closure (shortKernel P f (r+2)) ≤ closure (shortKernel P f r) := by
  classical
  by_contra! hn
  let H := fun r => closure (shortKernel P f r)
  have next (r : ℕ) (hr : b ≤ r) : ∃ x ∈ shortKernel P f (r+2), x ∉ H r := by
    by_contra! hx
    exact hn r hr ((closure_le _).mpr fun x hx' => hx x hx')
  have grow (n : ℕ) : ∃ S : Finset G, S.card = 2^n ∧ ∀ x ∈ S,
      x ∈ H (b + 2*n) ∧ P.wordLength x ≤ n * (b + 2*n) := by
    induction n with
    | zero => exact ⟨{1}, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨S, hS, hmem⟩ := ih
      let r := b + 2*n
      obtain ⟨a, ha, ha'⟩ := next r (by unfold r; omega)
      have hsub : H r ≤ H (r+2) := closure_mono (fun _ hx =>
        ⟨hx.1, hx.2.trans (Nat.le_add_right _ _)⟩)
      have hd : Disjoint S (S.image (a * ·)) := by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
        exact ha' (by simpa using (H r).mul_mem (hmem _ hx).1 ((H r).inv_mem (hmem y hy).1))
      refine ⟨S ∪ S.image (a * ·), ?_, ?_⟩
      · rw [card_union_of_disjoint hd, card_image_of_injective _ (mul_right_injective a), hS,
          pow_succ, mul_two]
      · rw [show b + 2*(n + 1) = r+2 by unfold r; omega]
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact ⟨hsub (hmem x hx).1, (hmem x hx).2.trans (by unfold r; nlinarith)⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
          exact ⟨(H (r+2)).mul_mem (subset_closure ha) (hsub (hmem y hy).1),
            (P.wordLength_mul_le a y).trans ((Nat.add_le_add ha.2 (hmem y hy).2).trans
              (by unfold r; nlinarith))⟩
  obtain ⟨C, hC⟩ := h
  have bound (n : ℕ) (hn : 1 ≤ n) : 2^n ≤ C * (b+3)^2 * n^4 := by
    obtain ⟨S, hS, hmem⟩ := grow n
    have hsub : S ⊆ balls P (n * (b + 2*n)) :=
      fun x hx => (mem_balls P).mpr (hmem x hx).2
    have hh := card_le_card hsub
    rw [hS, card_balls] at hh
    apply (hh.trans (hC _)).trans
    have hb : n * (b + 2*n) + 1 ≤ (b+3)*n^2 := by
      nlinarith [Nat.mul_le_mul_left b (show n ≤ n^2 by nlinarith)]
    apply (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb 2)).trans
    exact le_of_eq (by ring)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)).const_mul
    ((C * (b+3)^2 : ℕ) : ℝ)
  rw [mul_zero] at ht
  obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hlt
  exact (not_lt_of_ge (show (2 : ℝ)^n ≤ ((C * (b+3)^2 : ℕ) : ℝ) * (n : ℝ)^4 by
    exact_mod_cast bound n hn)) hlt

private lemma kernel_fg (h : Quad P) (hs : Function.Surjective f) : Group.FG f.ker := by
  classical
  obtain ⟨t, ht⟩ := hs (ofAdd 1)
  let k := fun x => x * (t ^ (f x).toAdd)⁻¹
  have hk (x : G) : k x ∈ f.ker := by
    rw [MonoidHom.mem_ker, show k x = _ from rfl, map_mul, map_inv, map_zpow, ht,
      ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd, mul_inv_cancel]
  obtain ⟨r, hr, hstab⟩ := stable_radius P f h ((balls P 1).sup (fun s => P.wordLength (k s)))
  let H := closure (shortKernel P f r)
  have conj (s : G) (hs : s ∈ balls P 1) (x : G) (hx : x ∈ H) : s * x * s⁻¹ ∈ H := by
    have hmap : H.map (MulAut.conj s).toMonoidHom ≤ H := by
      unfold H
      rw [MonoidHom.map_closure]
      apply le_trans _ hstab
      apply Subgroup.closure_mono
      rintro _ ⟨y, hy, rfl⟩
      change s * y * s⁻¹ ∈ shortKernel P f (r+2)
      refine ⟨Subgroup.Normal.conj_mem (H := f.ker) y hy.1 s, ?_⟩
      have h1 := (mem_balls P).mp hs
      have h2 := hy.2
      have h3 := P.wordLength_mul_le s y
      have h4 := P.wordLength_mul_le (s*y) s⁻¹
      rw [P.wordLength_inv] at h4
      omega
    exact hmap ⟨x, hx, rfl⟩
  have hmem (x : G) : k x ∈ H := by
    obtain ⟨l, rfl⟩ := P.wordProd_surjective x
    induction l with
    | nil => simp [k]
    | cons a l ih =>
      let s := P.wordProd [a]
      have ha : s ∈ balls P 1 := (mem_balls P).mpr (P.wordLength_wordProd_le [a])
      have ha' : k s ∈ H := subset_closure (show k s ∈ shortKernel P f r from
        ⟨hk s, (le_sup (f := fun z => P.wordLength (k z)) ha).trans hr⟩)
      have he (y : G) : k (s * y) = s * k y * s⁻¹ * k s := by
        unfold k
        rw [map_mul, toAdd_mul, zpow_add, mul_inv_rev]
        group
      rw [show a :: l = [a] ++ l from rfl, P.wordProd_append, he]
      exact H.mul_mem (conj s ha _ ih) ha'
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
  refine ⟨shortKernel P f r, le_antisymm ((closure_le _).mpr (fun _ hx => hx.1)) ?_, ?_⟩
  · intro x hx
    have he : f x = 1 := hx
    simpa [k, he] using hmem x
  · exact (balls P r).finite_toSet.subset (fun x hx => (mem_balls P).mpr hx.2)

private lemma kernel_linear (h : Quad P) (hs : Function.Surjective f) {κ : Type} [Finite κ]
    (Q : Group.Generators f.ker κ) : ∃ C : ℕ, ∀ n, Q.growth n ≤ C * (n + 1) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨t, ht⟩ := hs (ofAdd 1)
  obtain ⟨L, hL⟩ := P.exists_wordLength_le_mul_of_monoidHom Q f.ker.subtype
  let K := P.wordLength t + L
  refine ⟨C * (K + 1)^2, fun n => ?_⟩
  let F : Fin (n + 1) × {x : f.ker // Q.wordLength x ≤ n} → G :=
    fun p => t ^ p.1.val * p.2.val.val
  have hi : Function.Injective F := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    change t ^ i.val * x.val.val = t ^ j.val * y.val.val at he
    have hij : i = j := by
      apply Fin.ext
      apply generator_powers
      simpa only [map_mul, map_pow, ht, show f x.val.val = 1 from x.val.property,
        show f y.val.val = 1 from y.val.property, mul_one] using congrArg f he
    subst j
    exact Prod.ext rfl (Subtype.ext (Subtype.ext (mul_left_cancel he)))
  have hb (p) : P.wordLength (F p) ≤ K * n := by
    unfold K F
    rw [add_mul]
    apply (P.wordLength_mul_le _ _).trans
    exact Nat.add_le_add ((length_pow P _ _).trans (Nat.mul_le_mul_left _
      (Nat.le_of_lt_succ p.1.isLt))) ((hL p.2.val).trans (Nat.mul_le_mul_left _ p.2.property))
  have hh := (count_in_ball P _ F hi hb).trans (hC _)
  rw [Nat.card_prod, Nat.card_fin] at hh
  apply le_of_mul_le_mul_left _ (show 0 < n + 1 by omega)
  apply hh.trans
  calc
    _ ≤ C * ((K+1)*(n + 1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = _ := by ring

private lemma cyclic_finite_index (h : ∃ C : ℕ, ∀ n, P.growth n ≤ C * (n + 1))
    (a : G) (ha : Function.Injective (fun n : ℕ => a ^ n)) :
    (Subgroup.zpowers a).FiniteIndex := by
  classical
  obtain ⟨C, hC⟩ := h
  rw [finiteIndex_iff_finite_quotient]
  by_contra! hi
  let H := zpowers a
  let N := C * (P.wordLength a + 1) + 1
  let e := Infinite.natEmbedding (G ⧸ H)
  let v : Fin N → G := fun i => (e i).out
  let n := univ.sup (fun i => P.wordLength (v i))
  let F : Fin N × Fin (n + 1) → G := fun p => v p.1 * a ^ p.2.val
  have hinj : Function.Injective F := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    change v i * a ^ x.val = v j * a ^ y.val at he
    have hh : (v i : G ⧸ H) = (v j : G ⧸ H) := by
      apply QuotientGroup.eq.mpr
      have hmem : a ^ x.val * (a ^ y.val)⁻¹ ∈ H := H.mul_mem
        (H.pow_mem (mem_zpowers a) _) (H.inv_mem (H.pow_mem (mem_zpowers a) _))
      rwa [show (v i)⁻¹ * v j = a ^ x.val * (a ^ y.val)⁻¹ from by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]]
    have hij : i = j := Fin.ext (e.injective (by simpa [v] using hh))
    subst j
    exact Prod.ext rfl (Fin.ext (ha (mul_left_cancel he)))
  have hb (p) : P.wordLength (F p) ≤ n + P.wordLength a * n := by
    apply (P.wordLength_mul_le _ _).trans
    exact Nat.add_le_add (le_sup (f := fun i => P.wordLength (v i)) (mem_univ p.1))
      ((length_pow P a _).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ p.2.isLt)))
  have hh := (count_in_ball P _ F hinj hb).trans (hC _)
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at hh
  unfold N at hh
  nlinarith

private lemma linear_cyclic (h : ∃ C : ℕ, ∀ n, P.growth n ≤ C * (n + 1)) :
    Group.IsVirtuallyCyclic G := by
  rcases finite_or_infinite G with hf | hi
  · infer_instance
  have hq : Quad P := by
    obtain ⟨C, hC⟩ := h
    exact ⟨C, fun n => (hC n).trans (Nat.mul_le_mul_left _ (by nlinarith))⟩
  obtain ⟨H, _, p, hp⟩ := virtualZ P hq
  obtain ⟨a, ha⟩ := hp (Multiplicative.ofAdd 1)
  refine ⟨Subgroup.zpowers (a : G), inferInstance, cyclic_finite_index P h a ?_⟩
  intro i j he
  have h' : a^i = a^j := Subtype.ext he
  apply generator_powers
  simpa only [map_pow, ha] using congrArg p h'

-- The subgroup generated by factorial powers is cyclic and invariant under all automorphisms.
private lemma cyclic_core (A : Type) [Group A] [Group.IsVirtuallyCyclic A] :
    ∃ W : Subgroup A, IsCyclic W ∧ W.FiniteIndex ∧ W.Characteristic := by
  obtain ⟨J, hJ, hi⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex A
  let d := J.index.factorial
  let W := Subgroup.closure (Set.range fun x : A => x^d)
  have hw (x : A) : x^d ∈ W := subset_closure (Set.mem_range_self x)
  have hle : W ≤ J := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact pow_mem_of_index_ne_zero_of_dvd hi.1 x fun _ h h' => Nat.dvd_factorial h h'
  refine ⟨W, isCyclic_of_le hle, ?_, characteristic_iff_map_le.mpr ?_⟩
  · obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hJ
    have hfi : (zpowers (a ^ (d : ℤ))).FiniteIndex := by
      rw [finiteIndex_iff, index_zpowers_zpow ha]
      exact (Int.gcd_pos_of_ne_zero_left _ (by unfold d; positivity)).ne'
    have hi' : ((zpowers (a ^ (d : ℤ))).map J.subtype).FiniteIndex := by
      rw [finiteIndex_iff, index_map_subtype]
      exact mul_ne_zero hfi.1 hi.1
    apply finiteIndex_of_le (H := (zpowers (a ^ (d : ℤ))).map J.subtype)
    rw [MonoidHom.map_zpowers, map_zpow, zpow_natCast, zpowers_le]
    exact hw _
  · intro e
    unfold W
    rw [MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [map_pow]
    exact hw _

private lemma finite_index_lifts {W : Subgroup f.ker} (hW : W.FiniteIndex) (H : Subgroup G)
    (hw : ∀ x : f.ker, x ∈ W → x.val ∈ H) (t : G) (ht : f t = ofAdd 1)
    (n : ℕ) (hn : 0 < n) (htn : t^n ∈ H) : H.FiniteIndex := by
  classical
  let F : Fin n × (f.ker ⧸ W) → G ⧸ H := fun p => ↑(t^p.1.val * p.2.out.val)
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective F
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  let z := (f g).toAdd
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have h0 := Int.emod_nonneg z hn'.ne'
  let i : Fin n := ⟨(z % n).toNat, (Int.toNat_lt h0).mpr (Int.emod_lt_of_pos z hn')⟩
  let b := (t^n) ^ (z / (n : ℤ))
  have hb : b ∈ H := H.zpow_mem htn _
  have hy : (t ^ i.val)⁻¹ * g * b⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    simp only [b, map_mul, map_inv, map_zpow, map_pow, ht]
    apply toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul,
      zsmul_eq_mul, mul_one, i, Int.toNat_of_nonneg h0]
    change -(z % n) + z = (z / n) * n
    linarith [Int.emod_add_mul_ediv z n]
  let y : f.ker := ⟨_, hy⟩
  let p : f.ker ⧸ W := ↑y
  refine ⟨(i, p), ?_⟩
  change (↑(t ^ i.val * p.out.val) : G ⧸ H) = ↑g
  have hp : p.out⁻¹ * y ∈ W := QuotientGroup.eq.mp p.out_eq
  have he : (↑(t ^ i.val * p.out.val) : G ⧸ H) = ↑(t ^ i.val * y.val) := by
    rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact hw _ hp
  rw [he]
  change (↑(t ^ i.val * ((t ^ i.val)⁻¹ * g * b⁻¹)) : G ⧸ H) = ↑g
  rw [← mul_assoc, mul_inv_cancel_left, QuotientGroup.mk_mul_of_mem _ (H.inv_mem hb)]

private lemma extension_virtAb (hs : Function.Surjective f) [Group.IsVirtuallyCyclic f.ker] :
    VirtAb G := by
  obtain ⟨t, ht⟩ := hs (ofAdd 1)
  obtain ⟨W, hc, hi, hchar⟩ := cyclic_core f.ker
  let U := W.map f.ker.subtype
  have hU : U.Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    let e : MulAut f.ker := MulAut.conjNormal g
    exact ⟨e x, (characteristic_iff_map_le.mp hchar e) ⟨x, hx, rfl⟩, rfl⟩
  have hcyc : IsCyclic U := isCyclic_of_surjective _ (f.ker.subtype.subgroupMap_surjective W)
  have : Finite (MulAut U) := Finite.of_injective (IsCyclic.mulAutMulEquiv U)
    (IsCyclic.mulAutMulEquiv U).injective
  let φ : G →* MulAut U := MulAut.conjNormal
  have hp : φ.ker.FiniteIndex := inferInstance
  obtain ⟨n, hn, _, htn⟩ := exists_pow_mem_of_index_ne_zero hp.1 t
  have hcomm (x : G) (hx : x ∈ U) : Commute (t^n) x := by
    have he : φ (t^n) = 1 := htn
    have he' : t^n * x * (t^n)⁻¹ = x := congrArg Subtype.val
      (congrArg (fun e : MulAut U => e (⟨x, hx⟩ : U)) he)
    exact mul_inv_eq_iff_eq_mul.mp he'
  let S := insert (t^n) (U : Set G)
  have hpair : S.Pairwise Commute := by
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hcomm _ hy
    · exact (hcomm _ hx).symm
    · let : CommGroup U := IsCyclic.commGroup
      exact congrArg U.subtype (mul_comm (⟨x, hx⟩ : U) (⟨y, hy⟩ : U))
  let H := Subgroup.closure S
  have hH : IsMulCommutative H := isMulCommutative_closure hpair
  refine ⟨H, finite_index_lifts f hi H (fun x hx => ?_) t ht n hn ?_, fun x hx y hy => ?_⟩
  · exact subset_closure (Set.mem_insert_of_mem _ (show x.val ∈ U from ⟨x, hx, rfl⟩))
  · exact subset_closure (Set.mem_insert _ _)
  · exact congrArg H.subtype (isMulCommutative_iff.mp hH ⟨x, hx⟩ ⟨y, hy⟩)

private lemma lift_virtAb (H : Subgroup G) (hH : H.FiniteIndex) (h : VirtAb H) : VirtAb G := by
  obtain ⟨K, hK, hc⟩ := h
  refine ⟨K.map H.subtype, ⟨by rw [index_map_subtype]; exact mul_ne_zero hK.1 hH.1⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact congrArg H.subtype (hc x hx y hy)

end

/--
Resolved true: Gromov (1981), by whom a
finitely generated group of polynomial growth is virtually nilpotent, and Wolf (1968) on the growth
of nilpotent and soluble groups. Gromov's theorem is still open in this library, as
`MathlibExt.GroupTheory.PolynomialGrowthWanted.virtuallyNilpotent_of_hasPolynomialGrowth`.
Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 7.4 (V. V. Belyaev);
resolution: M. Gromov, Groups of polynomial growth and expanding maps, Publ. Math. IHÉS 53 (1981),
53-73; J. A. Wolf, Growth of finitely generated solvable groups and curvature of Riemannian
manifolds, J. Differential Geom. 2 (1968), 421-446, Kourovka Archive, Problem 7.4
(Gromov; Wolf); Gromov, Main theorem (p. 53): polynomial growth implies a nilpotent subgroup of
finite index; Wolf, Theorem 3.2: growth degree of a virtually nilpotent group,
https://arxiv.org/abs/1401.0300v49 (not read; unverified).
-/
public theorem quadraticGrowthVirtuallyAbelian_holds : quadraticGrowthVirtuallyAbelian := by
  intro G _ ι _ P h
  rcases finite_or_infinite G with hfin | hinf
  · exact ⟨⊥, Subgroup.finiteIndex_bot_iff.mpr hfin, by simp⟩
  obtain ⟨H, hH, f, hf⟩ := virtualZ P h
  apply lift_virtAb H hH
  have : Group.FG G := P.fg
  obtain ⟨κ, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG H)
  obtain ⟨C, hC⟩ := h
  have hQ := P.exists_growth_le_of_injective Q H.subtype_injective P.finite_wordLength_le hC
  have := kernel_fg Q f hQ hf
  obtain ⟨τ, ⟨T⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG f.ker)
  have := linear_cyclic T (kernel_linear Q f hQ hf T)
  exact extension_virtAb f hf

end MathlibExt.GroupTheory.QuadraticGrowthVirtuallyAbelianKourovka7Problem4Wanted
