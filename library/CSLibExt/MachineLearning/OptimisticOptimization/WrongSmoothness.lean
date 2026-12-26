/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OptimisticOptimization.HierarchicalPartition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# What an overestimated smoothness rate costs

Optimistic optimization of a function `f` on a hierarchical partition with branching factor `K`
(every cell of depth `h` is the disjoint union of its `K` children, cells of depth `h + 1`) uses a
rate `ρ`: near the maximum, the cells of depth `h` are explored at the scale `ν ρ^h`. For `ε ≥ 0`
let `N_h(ε)` be the number of cells of depth `h` that contain a point `x` with `f x ≥ f* - ε`,
where `f* = ⨆ y, f y` (`0` by convention when `f` is not bounded above). The near-optimality
condition with rate `ρ`, exponent `d` and constant `C` asks `N_h(2 ν ρ^h) ≤ C ρ^{-d h}` for every
depth `h`. A rate `ρ*` for which the condition holds is usually not known. With a larger rate `ρ`
the condition still holds, with the constant `K C` and a larger exponent; the question is how much
larger. With `ν ≥ 0`:

* for `0 < ρ* ≤ ρ < 1`, every depth `h` and `h' = ⌊h log ρ / log ρ*⌋`, `h' ≤ h` and
  `N_h(2 ν ρ^h) ≤ K^{h - h'} N_{h'}(2 ν ρ*^{h'})`;
* if `0 < ρ* < 1`, `d ≥ 0` and `N_h(2 ν ρ*^h) ≤ C ρ*^{-d h}` for every `h`, then for every `ρ` with
  `ρ* ≤ ρ < 1`, `N_h(2 ν ρ^h) ≤ K C ρ^{-d' h}` for every `h`, with
  `d' = d + log K (1 / log(1/ρ) - 1 / log(1/ρ*))`: this is at most `log K` times the difference of
  the values of `1 / log(1/ρ)` more than `d`;
* under the same conditions, for every `m ≥ 1` and every `D ≥ 1 / log(1/ρ*)`, one of the `m`
  rates `ρ_i = exp(-m / (i D))`, `1 ≤ i ≤ m`, equally spaced in `1 / log(1/ρ)`, satisfies
  `ρ* ≤ ρ_i < 1` and `N_h(2 ν ρ_i^h) ≤ K C ρ_i^{-(d + D log K / m) h}` for every `h`.

## Statements

* `nearOptimalCount_le_pow_mul`: the comparison of depths.
* `nearOptimalCount_le_of_larger_rate`: the price in the exponent and the grid of rates.

## References

* J.-B. Grill, M. Valko and R. Munos, *Black-box Optimization of Noisy Functions with Unknown
  Smoothness*, Advances in Neural Information Processing Systems 28, 2015 (not read; unverified).
-/

@[expose] public section

open Set

namespace Cslib.MachineLearning.OptimisticOptimization

namespace HierarchicalPartition

variable {X : Type*} {K : ℕ}

-- The number of cells of depth `h` that contain a point where `f` is within `ε` of its supremum
-- `f* = ⨆ y, f y`.
@[nolint docBlame]
noncomputable def nearOptimalCount (P : HierarchicalPartition X K) (f : X → ℝ) (ε : ℝ) (h : ℕ) :
    ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (K ^ h) ↦ ∃ x ∈ P.cell h i, (⨆ y, f y) - ε ≤ f x).card

/-! ### Ancestors and counting -/

-- The cell of an index of depth `h' + n` lies in the cell of depth `h'` of the index divided by
-- `K ^ n`, its ancestor.
private theorem cell_subset_ancestor (P : HierarchicalPartition X K) (h' : ℕ) :
    ∀ (n : ℕ) (i : Fin (K ^ (h' + n))),
      P.cell (h' + n) i ⊆ P.cell h' ⟨i / K ^ n, by
        rw [Nat.div_lt_iff_lt_mul (pow_pos P.branching_pos n), ← pow_add]
        exact i.2⟩ := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [pow_zero, Nat.div_one]
    exact subset_rfl
  | succ n ih =>
    intro j
    have hK := P.branching_pos
    have hjK : (j : ℕ) / K < K ^ (h' + n) := by
      rw [Nat.div_lt_iff_lt_mul hK, ← pow_succ]
      exact j.2
    have hj : (⟨K * ((j : ℕ) / K) + (j : ℕ) % K, child_lt (⟨(j : ℕ) / K, hjK⟩ : Fin _)
        ⟨(j : ℕ) % K, Nat.mod_lt _ hK⟩⟩ : Fin (K ^ (h' + n + 1))) = j :=
      Fin.ext (Nat.div_add_mod j K)
    have h1 := P.child_subset (h' + n) ⟨(j : ℕ) / K, hjK⟩ ⟨(j : ℕ) % K, Nat.mod_lt _ hK⟩
    rw [hj] at h1
    refine h1.trans ((ih ⟨(j : ℕ) / K, hjK⟩).trans (subset_of_eq ?_))
    congr 2
    simp only [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

-- The number of indices of depth `h' + n` with a given ancestor at depth `h'` is at most `K ^ n`.
private theorem card_fiber_le (h' n : ℕ) (s : Finset (Fin (K ^ (h' + n)))) (j : ℕ) :
    (s.filter fun i : Fin (K ^ (h' + n)) ↦ (i : ℕ) / K ^ n = j).card ≤ K ^ n := by
  have hinj : Set.InjOn (fun i : Fin (K ^ (h' + n)) ↦ (i : ℕ) % K ^ n)
      (s.filter fun i : Fin (K ^ (h' + n)) ↦ (i : ℕ) / K ^ n = j) := fun a ha b hb hab ↦ by
    have ha2 := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
    have hb2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    refine Fin.ext ?_
    rw [← Nat.div_add_mod (a : ℕ) (K ^ n), ← Nat.div_add_mod (b : ℕ) (K ^ n), ha2, hb2]
    simp only at hab
    rw [hab]
  calc (s.filter fun i : Fin (K ^ (h' + n)) ↦ (i : ℕ) / K ^ n = j).card
      ≤ (Finset.range (K ^ n)).card := by
        refine Finset.card_le_card_of_injOn _ (fun i _ ↦ ?_) hinj
        rcases Nat.eq_zero_or_pos (K ^ n) with h0 | hpos
        · have h2 : (i : ℕ) < K ^ h' * K ^ n := (pow_add K h' n) ▸ i.2
          rw [h0, mul_zero] at h2
          exact absurd h2 (Nat.not_lt_zero _)
        · simpa using Nat.mod_lt _ hpos
    _ = K ^ n := Finset.card_range _

-- The number of near-optimal cells at depth `h' + n` and scale `ε` is at most `K ^ n` times the
-- number of near-optimal cells at depth `h'` and any scale `ε' ≥ ε`.
private theorem nearOptimalCount_add_le (P : HierarchicalPartition X K) (f : X → ℝ) {ε ε' : ℝ}
    (hε : ε ≤ ε') (h' n : ℕ) :
    P.nearOptimalCount f ε (h' + n) ≤ K ^ n * P.nearOptimalCount f ε' h' := by
  classical
  unfold nearOptimalCount
  set A := Finset.univ.filter fun i : Fin (K ^ (h' + n)) ↦
    ∃ x ∈ P.cell (h' + n) i, (⨆ y, f y) - ε ≤ f x with hA
  set B := Finset.univ.filter fun j : Fin (K ^ h') ↦
    ∃ x ∈ P.cell h' j, (⨆ y, f y) - ε' ≤ f x with hB
  have hpos : 0 < K ^ n := pow_pos P.branching_pos n
  have hlt : ∀ i : Fin (K ^ (h' + n)), (i : ℕ) / K ^ n < K ^ h' := fun i ↦ by
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact i.2
  set φ : Fin (K ^ (h' + n)) → Fin (K ^ h') := fun i ↦ ⟨(i : ℕ) / K ^ n, hlt i⟩ with hφ
  have himg : A.image φ ⊆ B := fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨x, hx, hfx⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, cell_subset_ancestor P h' n i hx,
      by linarith⟩
  have hfib : ∀ j ∈ A.image φ, (A.filter fun i ↦ φ i = j).card ≤ K ^ n := fun j _ ↦ by
    have : (A.filter fun i ↦ φ i = j) =
        A.filter fun i : Fin (K ^ (h' + n)) ↦ (i : ℕ) / K ^ n = j := by
      ext i
      simp only [Finset.mem_filter, hφ, Fin.ext_iff]
    rw [this]
    exact card_fiber_le h' n A j
  calc A.card ≤ K ^ n * (A.image φ).card := Finset.card_le_mul_card_image A _ hfib
    _ ≤ K ^ n * B.card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-- **Comparison of the numbers of near-optimal cells for two rates.** Let $X$ carry a hierarchical
partition with branching factor $K$: the only cell of depth $0$ is $X$, and every cell of depth $h$
is the disjoint union of its $K$ children, which are cells of depth $h + 1$, so that there are
$K^h$ cells of depth $h$. Let $f : X \to \mathbb{R}$, $f^* = \sup_y f(y)$ (taken to be $0$ when $f$
is not bounded above), and for $\varepsilon \in \mathbb{R}$ let $N_h(\varepsilon)$ be the number of
cells of depth $h$ that contain a point $x$ with $f(x) \ge f^* - \varepsilon$. Let $\nu \ge 0$,
$0 < \rho^* \le \rho < 1$, $h$ a depth and $h' = \lfloor h \log \rho / \log \rho^* \rfloor$. Then:

1. $h' \le h$;
2. $N_h(2 \nu \rho^h) \le K^{h - h'} N_{h'}(2 \nu (\rho^*)^{h'})$.

Source: derived here. Background: J.-B. Grill, M. Valko and R. Munos, *Black-box Optimization of
Noisy Functions with Unknown Smoothness*, Advances in Neural Information Processing Systems 28,
2015 (not read; unverified). -/
theorem nearOptimalCount_le_pow_mul (P : HierarchicalPartition X K) (f : X → ℝ) {ν ρs ρ : ℝ}
    (hν : 0 ≤ ν) (hρs : 0 < ρs) (hρsρ : ρs ≤ ρ) (hρ : ρ < 1) (h : ℕ) :
    ⌊h * Real.log ρ / Real.log ρs⌋₊ ≤ h ∧
      P.nearOptimalCount f (2 * ν * ρ ^ h) h ≤ K ^ (h - ⌊h * Real.log ρ / Real.log ρs⌋₊) *
        P.nearOptimalCount f (2 * ν * ρs ^ ⌊h * Real.log ρ / Real.log ρs⌋₊)
          ⌊h * Real.log ρ / Real.log ρs⌋₊ := by
  set h' := ⌊h * Real.log ρ / Real.log ρs⌋₊ with hh'
  have hρ0 : 0 < ρ := hρs.trans_le hρsρ
  have hls : Real.log ρs < 0 := Real.log_neg hρs (hρsρ.trans_lt hρ)
  have hl : Real.log ρ < 0 := Real.log_neg hρ0 hρ
  have hlsl : Real.log ρs ≤ Real.log ρ := Real.log_le_log hρs hρsρ
  have hr0 : 0 ≤ (h : ℝ) * Real.log ρ / Real.log ρs :=
    div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg h) hl.le) hls.le
  have hfl : (h' : ℝ) ≤ h * Real.log ρ / Real.log ρs := Nat.floor_le hr0
  have hle : h' ≤ h := by
    have : (h : ℝ) * Real.log ρ / Real.log ρs ≤ h := by
      rw [div_le_iff_of_neg hls]
      nlinarith [Nat.cast_nonneg (α := ℝ) h]
    exact_mod_cast hfl.trans this
  -- `ρ ^ h ≤ ρs ^ h'`, by comparing logarithms.
  have hpow : ρ ^ h ≤ ρs ^ h' := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hρ0,
      Real.rpow_def_of_pos hρs]
    refine Real.exp_le_exp.2 ?_
    have : (h' : ℝ) * Real.log ρs ≥ h * Real.log ρ := by
      have := mul_le_mul_of_nonpos_right hfl hls.le
      rwa [div_mul_cancel₀ _ hls.ne] at this
    linarith
  have hε : 2 * ν * ρ ^ h ≤ 2 * ν * ρs ^ h' :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  refine ⟨hle, ?_⟩
  have key := nearOptimalCount_add_le P f hε h' (h - h')
  rwa [Nat.add_sub_cancel' hle] at key

/-- **An overestimated rate $\rho$ raises the near-optimality exponent by at most
$\log K \, (1 / \log(1/\rho) - 1 / \log(1/\rho^*))$.** Let $X$ carry a hierarchical partition with
branching factor $K$: the only cell of depth $0$ is $X$, and every cell of depth $h$ is the
disjoint union of its $K$ children, which are cells of depth $h + 1$, so that there are $K^h$ cells
of depth $h$. Let $f : X \to \mathbb{R}$, $f^* = \sup_y f(y)$ (taken to be $0$ when $f$ is not
bounded above), and for $\varepsilon \in \mathbb{R}$ let $N_h(\varepsilon)$ be the number of cells
of depth $h$ that contain a point $x$ with $f(x) \ge f^* - \varepsilon$. Let $\nu \ge 0$,
$0 < \rho^* < 1$, $d \ge 0$ and $C$ be such that $N_h(2 \nu (\rho^*)^h) \le C (\rho^*)^{-d h}$ for
every depth $h$. Then:

1. for every $\rho$ with $\rho^* \le \rho < 1$ and every depth $h$,
   $N_h(2 \nu \rho^h) \le K C \rho^{-d' h}$, where
   $d' = d + \log K \, (1 / \log(1/\rho) - 1 / \log(1/\rho^*))$;
2. for every integer $m \ge 1$ and every $D \ge 1 / \log(1/\rho^*)$, there is an integer $i$ with
   $1 \le i \le m$ such that $\rho_i = \exp(-m / (i D))$ satisfies $\rho^* \le \rho_i < 1$ and
   $N_h(2 \nu \rho_i^h) \le K C \rho_i^{-(d + D \log K / m) h}$ for every depth $h$.

Source: derived here. Background: J.-B. Grill, M. Valko and R. Munos, *Black-box Optimization of
Noisy Functions with Unknown Smoothness*, Advances in Neural Information Processing Systems 28,
2015 (not read; unverified). -/
theorem nearOptimalCount_le_of_larger_rate (P : HierarchicalPartition X K) (f : X → ℝ)
    {ν ρs d C : ℝ} (hν : 0 ≤ ν) (hρs : 0 < ρs) (hρs1 : ρs < 1) (hd : 0 ≤ d)
    (hN : ∀ h : ℕ, (P.nearOptimalCount f (2 * ν * ρs ^ h) h : ℝ) ≤ C * ρs ^ (-(d * h))) :
    (∀ ρ, ρs ≤ ρ → ρ < 1 → ∀ h : ℕ, (P.nearOptimalCount f (2 * ν * ρ ^ h) h : ℝ) ≤
      K * C * ρ ^ (-((d + Real.log K * (1 / Real.log (1 / ρ) - 1 / Real.log (1 / ρs))) * h))) ∧
    ∀ (m : ℕ) (D : ℝ), 1 ≤ m → 1 / Real.log (1 / ρs) ≤ D → ∃ i ∈ Finset.Icc 1 m,
      ρs ≤ Real.exp (-(m / (i * D))) ∧ Real.exp (-(m / (i * D))) < 1 ∧
      ∀ h : ℕ, (P.nearOptimalCount f (2 * ν * Real.exp (-(m / (i * D))) ^ h) h : ℝ) ≤
        K * C * Real.exp (-(m / (i * D))) ^ (-((d + D * Real.log K / m) * h)) := by
  have hC : 0 ≤ C := by
    have := hN 0
    simp only [pow_zero, mul_one, CharP.cast_eq_zero, mul_zero, neg_zero,
      Real.rpow_zero] at this
    exact le_trans (Nat.cast_nonneg _) this
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast P.branching_pos
  have hK0 : (0 : ℝ) < K := by linarith
  have hL : 0 ≤ Real.log K := Real.log_nonneg hK1
  have has : 0 < Real.log (1 / ρs) := by
    rw [one_div, Real.log_inv]; linarith [Real.log_neg hρs hρs1]
  -- The bound for one rate `ρ` with `ρs ≤ ρ < 1`.
  have hmain : ∀ ρ, ρs ≤ ρ → ρ < 1 → ∀ h : ℕ, (P.nearOptimalCount f (2 * ν * ρ ^ h) h : ℝ) ≤
      K * C * ρ ^ (-((d + Real.log K * (1 / Real.log (1 / ρ) - 1 / Real.log (1 / ρs))) * h)) := by
    intro ρ hρsρ hρ h
    have hρ0 : 0 < ρ := hρs.trans_le hρsρ
    obtain ⟨hle, hcount⟩ := nearOptimalCount_le_pow_mul P f hν hρs hρsρ hρ h
    set h' := ⌊h * Real.log ρ / Real.log ρs⌋₊ with hh'
    set a := Real.log (1 / ρ) with ha
    set as := Real.log (1 / ρs) with has'
    have ha' : Real.log ρ = -a := by rw [ha, one_div, Real.log_inv, neg_neg]
    have has'' : Real.log ρs = -as := by rw [has', one_div, Real.log_inv, neg_neg]
    have ha0 : 0 < a := by rw [ha, one_div, Real.log_inv]; linarith [Real.log_neg hρ0 hρ]
    have haas : a ≤ as := by
      rw [ha, has', one_div, one_div, Real.log_inv, Real.log_inv]
      linarith [Real.log_le_log hρs hρsρ]
    have hratio : (h : ℝ) * Real.log ρ / Real.log ρs = h * a / as := by
      rw [ha', has'']; field_simp
    have hr0 : 0 ≤ (h : ℝ) * Real.log ρ / Real.log ρs := by
      rw [hratio]; positivity
    have hfl : (h' : ℝ) ≤ h * a / as := hratio ▸ Nat.floor_le hr0
    have hfl2 : (h : ℝ) * a / as < h' + 1 := hratio ▸ Nat.lt_floor_add_one _
    -- The count at depth `h'` and the true rate.
    have h1 : (P.nearOptimalCount f (2 * ν * ρ ^ h) h : ℝ) ≤
        (K : ℝ) ^ (h - h') * (C * ρs ^ (-(d * h'))) := by
      calc (P.nearOptimalCount f (2 * ν * ρ ^ h) h : ℝ)
          ≤ ((K ^ (h - h') * P.nearOptimalCount f (2 * ν * ρs ^ h') h' : ℕ) : ℝ) := by
            exact_mod_cast hcount
        _ = (K : ℝ) ^ (h - h') * (P.nearOptimalCount f (2 * ν * ρs ^ h') h' : ℝ) := by
            push_cast; ring
        _ ≤ (K : ℝ) ^ (h - h') * (C * ρs ^ (-(d * h'))) :=
            mul_le_mul_of_nonneg_left (hN h') (by positivity)
    -- Comparison of the exponents.
    have h2 : (K : ℝ) ^ (h - h') * ρs ^ (-(d * h')) ≤
        K * ρ ^ (-((d + Real.log K * (1 / a - 1 / as)) * h)) := by
      set L := Real.log K with hLdef
      have hl1 : (K : ℝ) ^ (h - h') * ρs ^ (-(d * h')) =
          Real.exp (L * ((h : ℝ) - h') + -as * -(d * h')) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hK0, Real.rpow_def_of_pos hρs,
          ← Real.exp_add, has'', Nat.cast_sub hle]
      have hl2 : (K : ℝ) * ρ ^ (-((d + L * (1 / a - 1 / as)) * h)) =
          Real.exp (L + -a * -((d + L * (1 / a - 1 / as)) * h)) := by
        rw [Real.rpow_def_of_pos hρ0, Real.exp_add, Real.exp_log hK0, ha']
      rw [hl1, hl2]
      refine Real.exp_le_exp.2 ?_
      have hkey1 : -((h' : ℝ) * L) ≤ L - h * a / as * L := by
        have := mul_le_mul_of_nonneg_right hfl2.le hL
        nlinarith
      have hkey2 : d * h' * as ≤ d * (h * a / as) * as :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfl hd) (by linarith)
      have e : d * (h * a / as) * as = d * h * a := by field_simp
      have eR : -a * -((d + L * (1 / a - 1 / as)) * h) = d * h * a + h * L - h * a / as * L := by
        field_simp; ring
      have eL : L * ((h : ℝ) - h') + -as * -(d * h') = L * h - h' * L + d * h' * as := by ring
      rw [eL, eR]
      linarith
    calc (P.nearOptimalCount f (2 * ν * ρ ^ h) h : ℝ)
        ≤ (K : ℝ) ^ (h - h') * (C * ρs ^ (-(d * h'))) := h1
      _ = C * ((K : ℝ) ^ (h - h') * ρs ^ (-(d * h'))) := by ring
      _ ≤ C * (K * ρ ^ (-((d + Real.log K * (1 / a - 1 / as)) * h))) :=
          mul_le_mul_of_nonneg_left h2 hC
      _ = K * C * ρ ^ (-((d + Real.log K * (1 / a - 1 / as)) * h)) := by ring
  refine ⟨hmain, fun m D hm hD ↦ ?_⟩
  -- The grid point: `i = ⌈m / (D log (1 / ρs))⌉`.
  set as := Real.log (1 / ρs) with has'
  have hD0 : 0 < D := lt_of_lt_of_le (one_div_pos.2 has) hD
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set i := ⌈(m : ℝ) / (D * as)⌉₊ with hi
  have hx0 : 0 < (m : ℝ) / (D * as) := by positivity
  have hxm : (m : ℝ) / (D * as) ≤ m := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ D * as := by rwa [div_le_iff₀ has] at hD
    nlinarith
  have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have := Nat.ceil_eq_zero.1 h0; linarith
  have him : i ≤ m := Nat.ceil_le.2 (by exact_mod_cast hxm)
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
  have hile : (m : ℝ) / (D * as) ≤ i := Nat.le_ceil _
  have hilt : (i : ℝ) < m / (D * as) + 1 := Nat.ceil_lt_add_one hx0.le
  set ρi := Real.exp (-(m / (i * D))) with hρi
  have hρi0 : 0 < ρi := Real.exp_pos _
  have hρsi : ρs ≤ ρi := by
    rw [hρi, ← Real.exp_log hρs]
    refine Real.exp_le_exp.2 ?_
    have hlog : Real.log ρs = -as := by rw [has', one_div, Real.log_inv, neg_neg]
    rw [hlog, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hile
    linarith
  have hρi1 : ρi < 1 := by
    rw [hρi, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (by positivity))
  refine ⟨i, Finset.mem_Icc.2 ⟨hi1, him⟩, hρsi, hρi1, fun h ↦ ?_⟩
  refine (hmain ρi hρsi hρi1 h).trans ?_
  have hlogi : Real.log (1 / ρi) = m / (i * D) := by
    rw [hρi, one_div, Real.log_inv, Real.log_exp, neg_neg]
  -- The exponent grows by at most `D log K / m`.
  have hgap : 1 / Real.log (1 / ρi) - 1 / as ≤ D / m := by
    rw [hlogi, one_div_div]
    have hiD : (i : ℝ) * D < m / as + D := by
      have h1 := mul_lt_mul_of_pos_right hilt hD0
      have e : ((m : ℝ) / (D * as) + 1) * D = m / as + D := by field_simp
      linarith
    have h2 : (i : ℝ) * D / m ≤ (m / as + D) / m := div_le_div_of_nonneg_right hiD.le hm0.le
    have e2 : ((m : ℝ) / as + D) / m = 1 / as + D / m := by field_simp
    linarith
  have hexp : d + Real.log K * (1 / Real.log (1 / ρi) - 1 / as) ≤ d + D * Real.log K / m := by
    have := mul_le_mul_of_nonneg_left hgap hL
    rw [mul_div_assoc', mul_comm (Real.log K) D] at this
    linarith
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hρi0 hρi1.le ?_)
    (by positivity)
  exact neg_le_neg (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg h))

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
