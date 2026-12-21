/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set

namespace MetaMathlibExt

/-!
# Ekeland variational principle and Caristi fixed-point theorem
-/

/--
**Ekeland variational principle without a nonemptiness assumption.** Let $(X, d)$ be a complete
metric space, let $f : X \to \mathbb{R}$ be lower semicontinuous and bounded below, and let
$\varepsilon > 0$. If $x_0 \in X$ satisfies $f(x_0) \le f(x) + \varepsilon$ for every $x \in X$,
then there is $x_\varepsilon \in X$ with $f(x_\varepsilon) \le f(x_0)$,
$d(x_\varepsilon, x_0) \le 1$, and $f(x_\varepsilon) < f(y) + \varepsilon\, d(x_\varepsilon, y)$
for every $y \ne x_\varepsilon$.

The space $X$ is not separately assumed nonempty, since the point $x_0$ already lies in it.
-/
theorem ekeland_variational_principle_general
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : BddBelow (range f))
    {ε : ℝ} (hε : 0 < ε)
    {x₀ : X} (hx₀ : ∀ x, f x₀ ≤ f x + ε) :
    ∃ xε : X, f xε ≤ f x₀ ∧ dist xε x₀ ≤ 1 ∧
      ∀ y, y ≠ xε → f xε < f y + ε * dist xε y := by
  have hεnn : (0 : ℝ) ≤ ε := le_of_lt hε
  -- Slice sets `S x = {y | f y + ε * dist y x ≤ f x}`.
  set S : X → Set X := fun x => { y | f y + ε * dist y x ≤ f x } with hSdef
  have hcont : ∀ x : X, Continuous fun y : X => ε * dist y x := fun x =>
    continuous_const.mul (continuous_id.dist continuous_const)
  have hSclosed : ∀ x : X, IsClosed (S x) := fun x =>
    (hf_lsc.add (hcont x).lowerSemicontinuous).isClosed_preimage _
  have hmem_self : ∀ x : X, x ∈ S x := by
    intro x
    change f x + ε * dist x x ≤ f x
    rw [dist_self, mul_zero, add_zero]
  have htrans : ∀ x y z : X, y ∈ S x → z ∈ S y → z ∈ S x := by
    intro x y z hy hz
    have hy' : f y + ε * dist y x ≤ f x := hy
    have hz' : f z + ε * dist z y ≤ f y := hz
    change f z + ε * dist z x ≤ f x
    have htri : dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
    have hmul : ε * dist z x ≤ ε * dist z y + ε * dist y x := by
      have h := mul_le_mul_of_nonneg_left htri hεnn
      rwa [mul_add] at h
    linarith
  have himg_bdd : ∀ x : X, BddBelow (f '' S x) := by
    intro x
    obtain ⟨b, hb⟩ := hf_bdd
    exact ⟨b, by rintro _ ⟨y, _, rfl⟩; exact hb (Set.mem_range_self y)⟩
  have himg_ne : ∀ x : X, (f '' S x).Nonempty := fun x => ⟨f x, x, hmem_self x, rfl⟩
  -- Near-minimizer inside each slice, with error scaled by `ε`.
  have key : ∀ n : ℕ, ∀ x : X,
      ∃ y : X, y ∈ S x ∧ f y < sInf (f '' S x) + (1 / 2 : ℝ) ^ n * ε := by
    intro n x
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n * ε :=
      mul_pos (pow_pos (by norm_num) _) hε
    have hlt : sInf (f '' S x) < sInf (f '' S x) + (1 / 2 : ℝ) ^ n * ε := by
      linarith
    rw [csInf_lt_iff (himg_bdd x) (himg_ne x)] at hlt
    obtain ⟨b, ⟨y, hy, rfl⟩, hb⟩ := hlt
    exact ⟨y, hy, hb⟩
  choose g hgS hgf using key
  -- The Ekeland approximating sequence.
  set seq : ℕ → X :=
    fun n => Nat.rec (motive := fun _ => X) x₀ (fun n prev => g (n + 1) prev) n with hseqdef
  have hseq0 : seq 0 = x₀ := rfl
  have hseqS : ∀ n : ℕ, seq (n + 1) = g (n + 1) (seq n) := fun n => rfl
  have hseq_mem : ∀ n : ℕ, seq (n + 1) ∈ S (seq n) := by
    intro n
    rw [hseqS n]
    exact hgS (n + 1) (seq n)
  have hseq_f : ∀ n : ℕ,
      f (seq (n + 1)) < sInf (f '' S (seq n)) + (1 / 2 : ℝ) ^ (n + 1) * ε := by
    intro n
    rw [hseqS n]
    exact hgf (n + 1) (seq n)
  -- Later points lie in earlier slices.
  have hnest : ∀ n m : ℕ, n ≤ m → seq m ∈ S (seq n) := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    clear hnm
    induction k with
    | zero => exact hmem_self _
    | succ k ih =>
      have e : n + (k + 1) = (n + k) + 1 := by omega
      rw [e]
      exact htrans _ _ _ ih (hseq_mem _)
  have hsub : ∀ n : ℕ, S (seq (n + 1)) ⊆ S (seq n) := by
    intro n y hy
    exact htrans _ _ _ (hseq_mem n) hy
  have hmono : ∀ n : ℕ, sInf (f '' S (seq n)) ≤ sInf (f '' S (seq (n + 1))) := by
    intro n
    apply csInf_le_csInf (himg_bdd (seq n)) (himg_ne (seq (n + 1)))
    intro _ hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hsub n hy, rfl⟩
  -- Diameter bound: points of later slices are exponentially close to the center.
  have hbound : ∀ n : ℕ, 1 ≤ n → ∀ y : X,
      y ∈ S (seq n) → dist y (seq n) ≤ (1 / 2 : ℝ) ^ n := by
    intro n hn y hy
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hy' : f y + ε * dist y (seq (m + 1)) ≤ f (seq (m + 1)) := hy
    have hlow : sInf (f '' S (seq (m + 1))) ≤ f y :=
      csInf_le (himg_bdd _) ⟨y, hy, rfl⟩
    have hup : f (seq (m + 1)) < sInf (f '' S (seq m)) + (1 / 2 : ℝ) ^ (m + 1) * ε :=
      hseq_f m
    have hle : sInf (f '' S (seq m)) ≤ sInf (f '' S (seq (m + 1))) := hmono m
    have h1 : ε * dist y (seq (m + 1)) ≤ (1 / 2 : ℝ) ^ (m + 1) * ε := by linarith
    rw [mul_comm ((1 / 2 : ℝ) ^ (m + 1)) ε] at h1
    exact le_of_mul_le_mul_left h1 hε
  -- The geometric majorant tends to zero.
  have htend : Filter.Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 := h0.const_mul 2
    simpa using h1
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 * (1 / 2 : ℝ) ^ n < η :=
      htend (Iio_mem_nhds hη)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨max N 1, fun m hm n hn => ?_⟩
    have h1 : dist (seq m) (seq (max N 1)) ≤ (1 / 2 : ℝ) ^ (max N 1) :=
      hbound _ (le_max_right _ _) _ (hnest _ _ hm)
    have h2 : dist (seq n) (seq (max N 1)) ≤ (1 / 2 : ℝ) ^ (max N 1) :=
      hbound _ (le_max_right _ _) _ (hnest _ _ hn)
    have htri : dist (seq m) (seq n)
        ≤ dist (seq m) (seq (max N 1)) + dist (seq (max N 1)) (seq n) :=
      dist_triangle _ _ _
    rw [dist_comm (seq (max N 1)) (seq n)] at htri
    have h4 : 2 * (1 / 2 : ℝ) ^ (max N 1) < η := hN _ (le_max_left _ _)
    linarith
  obtain ⟨xε, hxε⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- The limit lies in every slice, by closedness.
  have hlim_mem : ∀ n : ℕ, xε ∈ S (seq n) := by
    intro n
    apply (hSclosed (seq n)).mem_of_tendsto hxε
    rw [Filter.eventually_atTop]
    exact ⟨n, fun m hm => hnest n m hm⟩
  have hmem0 : xε ∈ S x₀ := by
    have h := hlim_mem 0
    rwa [hseq0] at h
  have hmem0' : f xε + ε * dist xε x₀ ≤ f x₀ := hmem0
  have hf_le : f xε ≤ f x₀ := by
    have hnn : (0 : ℝ) ≤ ε * dist xε x₀ := mul_nonneg hεnn dist_nonneg
    linarith
  have hdist1 : dist xε x₀ ≤ 1 := by
    have hle : ε * dist xε x₀ ≤ ε * 1 := by
      have hx := hx₀ xε
      rw [mul_one]
      linarith
    exact le_of_mul_le_mul_left hle hε
  -- The limit slice is a singleton, since slice diameters go to zero.
  have hsing : ∀ y : X, y ∈ S xε → y = xε := by
    intro y hy
    have hyn : ∀ n : ℕ, y ∈ S (seq n) := fun n => htrans _ _ _ (hlim_mem n) hy
    have hle : ∀ n : ℕ, dist y xε ≤ 2 * (1 / 2 : ℝ) ^ n := by
      intro n
      have h1 : dist y (seq (max n 1)) ≤ (1 / 2 : ℝ) ^ (max n 1) :=
        hbound _ (le_max_right _ _) _ (hyn _)
      have h2 : dist xε (seq (max n 1)) ≤ (1 / 2 : ℝ) ^ (max n 1) :=
        hbound _ (le_max_right _ _) _ (hlim_mem _)
      have htri : dist y xε ≤ dist y (seq (max n 1)) + dist (seq (max n 1)) xε :=
        dist_triangle _ _ _
      rw [dist_comm (seq (max n 1)) xε] at htri
      have hpow : (1 / 2 : ℝ) ^ (max n 1) ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
      linarith
    have h0 : dist y xε ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle
    have h00 : dist y xε = 0 := le_antisymm h0 dist_nonneg
    exact dist_eq_zero.mp h00
  refine ⟨xε, hf_le, hdist1, fun y hyne => ?_⟩
  have hyout : y ∉ S xε := fun hy => hyne (hsing y hy)
  have hlt : f xε < f y + ε * dist y xε := lt_of_not_ge hyout
  rw [dist_comm]
  exact hlt

/--
**Ekeland variational principle.** Let $(X, d)$ be a nonempty complete metric space, let
$f : X \to \mathbb{R}$ be lower semicontinuous and bounded below, and let $\varepsilon > 0$. If
$x_0 \in X$ satisfies $f(x_0) \le f(x) + \varepsilon$ for every $x \in X$, then there is
$x_\varepsilon \in X$ with $f(x_\varepsilon) \le f(x_0)$, $d(x_\varepsilon, x_0) \le 1$, and
$f(x_\varepsilon) < f(y) + \varepsilon\, d(x_\varepsilon, y)$ for every $y \ne x_\varepsilon$.

Source: I. Ekeland, J. Math. Anal. Appl. 47 (1974), 324-353, DOI 10.1016/0022-247X(74)90025-0.
It follows from `ekeland_variational_principle_general`; the instance `[Nonempty X]` is unused and
keeps the source's shape.
Proves `Wanted` entry `ekeland_variational_principle`.
-/
theorem ekeland_variational_principle
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : BddBelow (range f))
    {ε : ℝ} (hε : 0 < ε)
    {x₀ : X} (hx₀ : ∀ x, f x₀ ≤ f x + ε) :
    ∃ xε : X, f xε ≤ f x₀ ∧ dist xε x₀ ≤ 1 ∧
      ∀ y, y ≠ xε → f xε < f y + ε * dist xε y :=
  ekeland_variational_principle_general hf_lsc hf_bdd hε hx₀

/--
**Caristi fixed-point theorem.** Let $(X, d)$ be a nonempty complete metric space and let
$\varphi : X \to \mathbb{R}$ be lower semicontinuous and bounded below. If a map $T : X \to X$
satisfies $d(x, T x) \le \varphi(x) - \varphi(T x)$ for every $x \in X$, then $T$ has a fixed
point: there is $x \in X$ with $T x = x$.

Source: J. Caristi, Trans. Amer. Math. Soc. 215 (1976), 241-251, DOI
10.1090/S0002-9947-1976-0394329-4.
Proves `Wanted` entry `caristi_fixedPoint`.
-/
theorem caristi_fixedPoint
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {φ : X → ℝ} (hφ_lsc : LowerSemicontinuous φ)
    (hφ_bdd : BddBelow (range φ))
    {T : X → X} (hT : ∀ x, dist x (T x) ≤ φ x - φ (T x)) :
    ∃ x, T x = x := by
  -- Pick `x₀` whose value is within `1` of the infimum of `φ`.
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀_lt⟩ :=
    exists_lt_of_csInf_lt (range_nonempty φ) (lt_add_one (sInf (range φ)))
  have hx₀ : ∀ x, φ x₀ ≤ φ x + 1 := by
    intro x
    have hinf : sInf (range φ) ≤ φ x := csInf_le hφ_bdd (mem_range_self x)
    linarith
  -- Ekeland's principle with `ε = 1` gives a point that no other point improves on.
  obtain ⟨xε, -, -, hxε⟩ := ekeland_variational_principle_general hφ_lsc hφ_bdd one_pos hx₀
  refine ⟨xε, ?_⟩
  -- If `T xε ≠ xε`, Caristi's inequality at `xε` contradicts this property.
  by_contra hne
  have hEk : φ xε < φ (T xε) + 1 * dist xε (T xε) := hxε (T xε) hne
  have hCa : dist xε (T xε) ≤ φ xε - φ (T xε) := hT xε
  linarith

end MetaMathlibExt
