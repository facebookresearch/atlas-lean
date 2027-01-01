/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Resident
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An input with `n (n + 1)` kinks

This module proves Proposition 3.1 of Friedl, Nemkin and Tóbiás with the input of its proof: for
`n ≥ 1`, the birth times `t_k = 1 - 1/k + (k - 1)/n²` and the initial slopes `a_k = k`, `1 ≤ k ≤ n`.
All births happen before time `1`, while the line `ℓ_0 ≡ 1` is on top, so
`ℓ_k(s) = k s - k + 1 - k (k - 1)/n²` for every `k ≤ n`, and `ℓ_k - ℓ_j = (k - j)(s - c_{jk})` with
`c_{jk} = 1 + (j + k - 1)/n²`. Hence two lines are on the envelope at the same time only if they are
consecutive and the time is `σ_k = 1 + 2 (k - 1)/n²`, `1 ≤ k ≤ n`: these are the resident change
times, `ϱ(σ_k) = k`, and `ℓ_i(σ_k) - ℓ_k(σ_k) = -(i - k)(i - k + 1)/n² > -1` shows that all `n + 1`
trajectories are at a positive height at each of them, so `k_n = n (n + 1)`
(`kinkCount_eq_quadratic`). The input is also non-degenerate: at most two lines are on the envelope
at a time, every extinction time comes after `σ_n`, and every birth before `σ_1 = 1`.

## References

* K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*, Random Structures & Algorithms 69 (2026),
  e70087, https://doi.org/10.1002/rsa.70087; numbering of arXiv:2502.11561v4 (the version read).
-/

@[expose] public section

open Set Finset

namespace Domains.Biology.PopulationGenetics.InteractingTrajectories

/-- **Birth times of the quadratic-kinks input.** For $n \ge 1$, the input of size $n$ has the
birth times $t_k = 1 - 1/k + (k - 1)/n^2$.

In the definition below $n$ and $k$ are natural numbers read as real numbers, and division by $0$
gives $0$. Allowing any $n$ and $k$ is introduced here; the page's setting, $n \ge 1$ and an input
of size $n$, so $1 \le k \le n$, is the intended one.

Source: as defined on the repository page `kink-count-eq-quadratic.md` in the folder
`haploid-selection-and-multiplicative-fitnesses/` of `graph/roadmap/Biology/population-genetics/`,
which credits [K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and
other algorithmic aspects of interacting trajectories*][friedlNemkinTobias2026TrajectoriesV4]
(Proposition 3.1, whose proof gives $k_n = n (n + 1)$ for this input; numbering of
arXiv:2502.11561v4 (the version read)) (not read; unverified). -/
noncomputable def exampleT (n k : ℕ) : ℝ := 1 - 1 / (k : ℝ) + ((k : ℝ) - 1) / (n : ℝ) ^ 2

/-- **Initial slopes of the quadratic-kinks input.** The input of size $n$ has the initial slopes
$a_k = k$.

In the definition below $k$ is a natural number read as a real number. Allowing any $k$ is
introduced here; the page's setting $1 \le k \le n$ is the intended one.

Source: as defined on the repository page `kink-count-eq-quadratic.md` in the folder
`haploid-selection-and-multiplicative-fitnesses/` of `graph/roadmap/Biology/population-genetics/`,
which credits [K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and
other algorithmic aspects of interacting trajectories*][friedlNemkinTobias2026TrajectoriesV4]
(Proposition 3.1, whose proof gives $k_n = n (n + 1)$ for this input; numbering of
arXiv:2502.11561v4 (the version read)) (not read; unverified). -/
noncomputable def exampleA (k : ℕ) : ℝ := k

-- The resident change times `σ_k = 1 + 2 (k - 1)/n²` of the quadratic-kinks input.
noncomputable def exampleSwitch (n k : ℕ) : ℝ := 1 + 2 * ((k : ℝ) - 1) / (n : ℝ) ^ 2

variable {n : ℕ}

/-! ### Generic envelope facts -/

private theorem env_eq_of_max (ℓ : ℕ → Line) {k r : ℕ} (hr : r ≤ k) {s c : ℝ}
    (hle : ∀ j ≤ k, (ℓ j).eval s ≤ c) (he : (ℓ r).eval s = c) : env ℓ k s = c :=
  le_antisymm (env_le_of_forall ℓ hle) (he ▸ eval_le_env ℓ hr s)

private theorem tops_eq_singleton (ℓ : ℕ → Line) {k r : ℕ} (hr : r ≤ k) {s : ℝ}
    (hlt : ∀ j ≤ k, j ≠ r → (ℓ j).eval s < (ℓ r).eval s) : tops ℓ k s = {r} := by
  have hE : env ℓ k s = (ℓ r).eval s := env_eq_of_max ℓ hr
    (fun j hj => by rcases eq_or_ne j r with rfl | h; exacts [le_rfl, (hlt j hj h).le]) rfl
  ext j
  simp only [mem_tops, hE, Finset.mem_singleton]
  constructor
  · rintro ⟨hj, he⟩
    by_contra h
    exact (hlt j hj h).ne he
  · rintro rfl; exact ⟨hr, rfl⟩

/-! ### The input is ordered -/

private theorem exampleT_one : exampleT n 1 = 0 := by simp [exampleT]

private theorem exampleT_lt_one {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : exampleT n k < 1 := by
  unfold exampleT
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := by linarith
  have h : ((k : ℝ) - 1) / (n : ℝ) ^ 2 < 1 / (k : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private theorem exampleT_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ exampleT n k := by
  unfold exampleT
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk'
  have h2 : 0 ≤ ((k : ℝ) - 1) / (n : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
  linarith

-- The quadratic-kinks input is ordered.
theorem isOrderedInput_example : IsOrderedInput n (exampleT n) exampleA := by
  refine ⟨fun _ => exampleT_one.ge, fun i j hi hij hjn => ?_, fun i hi _ => ?_⟩
  · unfold exampleT
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    have hn : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have h1 : 1 / (j : ℝ) < 1 / (i : ℝ) := one_div_lt_one_div_of_lt (by linarith) hij'
    have h2 : ((i : ℝ) - 1) / (n : ℝ) ^ 2 < ((j : ℝ) - 1) / (n : ℝ) ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (pow_pos (by linarith) 2)
    linarith
  · unfold exampleA
    exact_mod_cast hi

/-! ### The lines -/

-- The closed form `k s - k + 1 - k (k - 1)/n²` of the line `ℓ_k`.
private noncomputable def exampleLine (n k : ℕ) (s : ℝ) : ℝ :=
  (k : ℝ) * s - k + 1 - (k : ℝ) * ((k : ℝ) - 1) / (n : ℝ) ^ 2

private theorem exampleLine_sub (j k : ℕ) (s : ℝ) :
    exampleLine n k s - exampleLine n j s =
      ((k : ℝ) - j) * (s - 1 - ((j : ℝ) + k - 1) / (n : ℝ) ^ 2) := by
  unfold exampleLine
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · rw [h]; simp; ring
  · field_simp; ring

private theorem exampleLine_lt_one {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : s < 1) :
    exampleLine n j s < 1 := by
  have := exampleLine_sub (n := n) 0 j s
  have h0 : exampleLine n 0 s = 1 := by simp [exampleLine]
  rw [h0] at this
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hq : 0 ≤ ((0 : ℕ) + (j : ℝ) - 1) / (n : ℝ) ^ 2 := by
    push_cast; exact div_nonneg (by linarith) (by positivity)
  nlinarith

private theorem line_example {k : ℕ} (hk : k ≤ n) :
    (line (exampleT n) exampleA k).b = k ∧
      ∀ s, (line (exampleT n) exampleA k).eval s = exampleLine n k s := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => exact ⟨by simp [line_zero], fun s => by simp [line_zero, Line.eval, exampleLine]⟩
    | succ k =>
      have hlt := exampleT_lt_one (n := n) (k := k + 1) (by omega) hk
      have hval : ∀ j ≤ k, (line (exampleT n) exampleA j).eval (exampleT n (k + 1)) =
          exampleLine n j (exampleT n (k + 1)) := fun j hj => (ih j (by omega) (by omega)).2 _
      have hlt' : ∀ j ≤ k, j ≠ 0 → (line (exampleT n) exampleA j).eval (exampleT n (k + 1)) <
          (line (exampleT n) exampleA 0).eval (exampleT n (k + 1)) := by
        intro j hj h0
        rw [hval j hj, hval 0 (Nat.zero_le _)]
        have : exampleLine n 0 (exampleT n (k + 1)) = 1 := by simp [exampleLine]
        rw [this]
        exact exampleLine_lt_one (by omega) hlt
      have hT := tops_eq_singleton (line (exampleT n) exampleA) (Nat.zero_le k) hlt'
      have hE : env (line (exampleT n) exampleA) k (exampleT n (k + 1)) = 1 := by
        rw [env_eq_of_max (line (exampleT n) exampleA) (Nat.zero_le k)
          (c := (line (exampleT n) exampleA 0).eval (exampleT n (k + 1)))
          (fun j hj => by rcases eq_or_ne j 0 with rfl | h; exacts [le_rfl, (hlt' j hj h).le]) rfl]
        simp [line_zero, Line.eval]
      have hS : envSlope (line (exampleT n) exampleA) k (exampleT n (k + 1)) = 0 := by
        rw [envSlope_of_tops_singleton _ hT]; simp [line_zero]
      rw [line_succ, hE, hS]
      refine ⟨by simp [exampleA], fun s => ?_⟩
      simp only [Line.eval, exampleA, exampleLine, exampleT]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      field_simp
      ring

/-! ### The tops -/

section Tops

variable (n) in
-- Shorthand for the lines of the example.
private noncomputable abbrev exL : ℕ → Line := line (exampleT n) exampleA

private theorem exL_eval {k : ℕ} (hk : k ≤ n) (s : ℝ) : (exL n k).eval s = exampleLine n k s :=
  (line_example hk).2 s

private theorem exL_b {k : ℕ} (hk : k ≤ n) : (exL n k).b = k := (line_example hk).1

private theorem exampleLine_switch (i k : ℕ) :
    exampleLine n i (exampleSwitch n k) - exampleLine n k (exampleSwitch n k) =
      -(((i : ℝ) - k) * ((i : ℝ) - k + 1)) / (n : ℝ) ^ 2 := by
  unfold exampleLine exampleSwitch
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · rw [h]; simp
  · field_simp; ring

private theorem prod_nonneg_nat (i k : ℕ) : 0 ≤ ((i : ℝ) - k) * ((i : ℝ) - k + 1) := by
  rcases Nat.lt_or_ge i k with h | h
  · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith
  · have : (k : ℝ) ≤ i := by exact_mod_cast h
    nlinarith

private theorem prod_eq_zero_nat {i k : ℕ} (h : ((i : ℝ) - k) * ((i : ℝ) - k + 1) = 0) :
    i = k ∨ i + 1 = k := by
  rcases mul_eq_zero.1 h with h | h
  · left; exact_mod_cast (sub_eq_zero.1 h)
  · right; have : (i : ℝ) + 1 = k := by linarith
    exact_mod_cast this

private theorem prod_lt_sq {i k : ℕ} (hi : i ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ((i : ℝ) - k) * ((i : ℝ) - k + 1) < (n : ℝ) ^ 2 := by
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hi0 : (0 : ℝ) ≤ i := by positivity
  rcases Nat.lt_or_ge i k with h | h
  · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith
  · have : (k : ℝ) ≤ i := by exact_mod_cast h
    nlinarith

-- At `σ_k`, the envelope is `ℓ_k`, and its lines are `ℓ_{k-1}` and `ℓ_k`.
private theorem env_switch {k : ℕ} (hk : k ≤ n) :
    env (exL n) n (exampleSwitch n k) = exampleLine n k (exampleSwitch n k) := by
  refine env_eq_of_max (exL n) hk (fun i hi => ?_) (exL_eval hk _)
  rw [exL_eval hi]
  have h1 := exampleLine_switch (n := n) i k
  have h2 : 0 ≤ (((i : ℝ) - k) * ((i : ℝ) - k + 1)) / (n : ℝ) ^ 2 :=
    div_nonneg (prod_nonneg_nat i k) (by positivity)
  rw [neg_div] at h1
  linarith

private theorem mem_tops_switch {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {i : ℕ} :
    i ∈ tops (exL n) n (exampleSwitch n k) ↔ i = k ∨ i + 1 = k := by
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hk1.trans hk
    positivity
  rw [mem_tops, env_switch hk]
  constructor
  · rintro ⟨hi, he⟩
    rw [exL_eval hi] at he
    have h1 := exampleLine_switch (n := n) i k
    rw [he, sub_self, eq_comm, neg_div, neg_eq_zero, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact prod_eq_zero_nat h1
    · exact absurd h1 hn.ne'
  · intro h
    have hi : i ≤ n := by omega
    refine ⟨hi, ?_⟩
    rw [exL_eval hi]
    have h1 := exampleLine_switch (n := n) i k
    have h0 : ((i : ℝ) - k) * ((i : ℝ) - k + 1) = 0 := by
      rcases h with rfl | h
      · ring
      · have : (i : ℝ) + 1 = k := by exact_mod_cast h
        rw [← this]; ring
    rw [h0] at h1
    simpa using (sub_eq_zero.1 (by simpa using h1))

-- Two lines on the envelope at the same time are consecutive and meet at a switch time.
private theorem tops_two {s : ℝ} {j m : ℕ} (hj : j ∈ tops (exL n) n s) (hm : m ∈ tops (exL n) n s)
    (hjm : j < m) : m = j + 1 ∧ s = exampleSwitch n (j + 1) := by
  obtain ⟨hjn, hje⟩ := mem_tops.1 hj
  obtain ⟨hmn, hme⟩ := mem_tops.1 hm
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    positivity
  have heq : exampleLine n m s - exampleLine n j s = 0 := by
    rw [← exL_eval hmn, ← exL_eval hjn, hme, hje, sub_self]
  rw [exampleLine_sub] at heq
  have hjm' : (j : ℝ) < m := by exact_mod_cast hjm
  have hs : s = 1 + ((j : ℝ) + m - 1) / (n : ℝ) ^ 2 := by
    rcases mul_eq_zero.1 heq with h | h
    · linarith
    · linarith
  have hm1 : m = j + 1 := by
    by_contra hne
    have hj1 : j + 1 ≤ n := by omega
    have := eval_le_env (exL n) hj1 s
    rw [← hje, exL_eval hj1, exL_eval hjn] at this
    have hsub := exampleLine_sub (n := n) j (j + 1) s
    have hgt : (0 : ℝ) < ((m : ℝ) - j - 1) / (n : ℝ) ^ 2 := by
      have : (j : ℝ) + 2 ≤ m := by exact_mod_cast (show j + 2 ≤ m by omega)
      exact div_pos (by linarith) hn
    rw [hs] at hsub this
    push_cast at hsub
    have : exampleLine n (j + 1) (1 + ((j : ℝ) + m - 1) / (n : ℝ) ^ 2) -
        exampleLine n j (1 + ((j : ℝ) + m - 1) / (n : ℝ) ^ 2) =
          ((m : ℝ) - j - 1) / (n : ℝ) ^ 2 := by
      rw [hsub]; field_simp; ring
    linarith
  refine ⟨hm1, ?_⟩
  rw [hs, exampleSwitch, hm1]
  push_cast
  ring

end Tops

/-! ### Resident change times, kinks and the resident type -/

section Results

private theorem exampleSwitch_ge_one {k : ℕ} (hk1 : 1 ≤ k) : 1 ≤ exampleSwitch n k := by
  unfold exampleSwitch
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have : 0 ≤ 2 * ((k : ℝ) - 1) / (n : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
  linarith

-- The times `σ_k`, `k ≥ 1`, are positive.
theorem exampleSwitch_pos {k : ℕ} (hk1 : 1 ≤ k) : 0 < exampleSwitch n k :=
  zero_lt_one.trans_le (exampleSwitch_ge_one hk1)

private theorem exampleSwitch_le {k : ℕ} (hkn : k ≤ n) : exampleSwitch n k ≤ exampleSwitch n n := by
  unfold exampleSwitch
  have : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have : 2 * ((k : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

private theorem exampleSwitch_inj (hn : 1 ≤ n) {k m : ℕ}
    (h : exampleSwitch n k = exampleSwitch n m) :
    k = m := by
  unfold exampleSwitch at h
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have : (k : ℝ) = m := by
    have h2 : 2 * ((k : ℝ) - 1) / (n : ℝ) ^ 2 = 2 * ((m : ℝ) - 1) / (n : ℝ) ^ 2 := by linarith
    rw [div_left_inj₀ hn'.ne'] at h2
    linarith
  exact_mod_cast this

private theorem isResidentChangeTime_example (s : ℝ) :
    IsResidentChangeTime n (exampleT n) exampleA s ↔
      ∃ k ∈ Finset.Icc 1 n, s = exampleSwitch n k := by
  rw [(continuedLines_representation isOrderedInput_example).2.1 s]
  constructor
  · rintro ⟨-, hlt⟩
    by_contra hno
    push Not at hno
    have hsub : ∀ j ∈ tops (exL n) n s, ∀ m ∈ tops (exL n) n s, j = m := by
      intro j hj m hm
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · obtain ⟨h1, h2⟩ := tops_two hj hm h
        exact hno (j + 1) (Finset.mem_Icc.2 ⟨by omega, by have := (mem_tops.1 hm).1; omega⟩) h2
      · obtain ⟨h1, h2⟩ := tops_two hm hj h
        exact hno (m + 1) (Finset.mem_Icc.2 ⟨by omega, by have := (mem_tops.1 hj).1; omega⟩) h2
    obtain ⟨r, hr⟩ := tops_nonempty (exL n) n s
    have hT : tops (exL n) n s = {r} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hr, fun j hj => hsub j hj r hr⟩
    rw [envLeftSlope_of_tops_singleton _ hT, envSlope_of_tops_singleton _ hT] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
    refine ⟨exampleSwitch_pos hk1, ?_⟩
    have h1 : k - 1 ∈ tops (exL n) n (exampleSwitch n k) :=
      (mem_tops_switch hk1 hkn).2 (Or.inr (by omega))
    have h2 : k ∈ tops (exL n) n (exampleSwitch n k) := (mem_tops_switch hk1 hkn).2 (Or.inl rfl)
    have e1 := exL_b (n := n) (k := k - 1) (by omega)
    have e2 := exL_b (n := n) hkn
    have hlt : ((k - 1 : ℕ) : ℝ) < k := by exact_mod_cast (by omega : k - 1 < k)
    calc envLeftSlope (exL n) n (exampleSwitch n k) ≤ (exL n (k - 1)).b := envLeftSlope_le h1
      _ < (exL n k).b := by rw [e1, e2]; exact hlt
      _ ≤ envSlope (exL n) n (exampleSwitch n k) := le_envSlope h2

private theorem birth_example_lt_one {i : ℕ} (hi : i ≤ n) : birth (exampleT n) i < 1 := by
  unfold birth
  split_ifs with h0
  · norm_num
  · exact exampleT_lt_one (by omega) hi

private theorem quantity_switch_pos {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {i : ℕ} (hi : i ≤ n) :
    0 < (exL n i).eval (exampleSwitch n k) - env (exL n) n (exampleSwitch n k) + 1 := by
  rw [env_switch hkn, exL_eval hi]
  have h1 := exampleLine_switch (n := n) i k
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hk1.trans hkn
    positivity
  have : (((i : ℝ) - k) * ((i : ℝ) - k + 1)) / (n : ℝ) ^ 2 < 1 :=
    (div_lt_one hn).2 (prod_lt_sq hi hk1 hkn)
  rw [neg_div] at h1
  linarith

private theorem height_switch_pos {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {i : ℕ} (hi : i ≤ n) :
    0 < height n (exampleT n) exampleA i (exampleSwitch n k) := by
  rw [height_eq_clHeight isOrderedInput_example hi (exampleSwitch_pos hk1).le, clHeight,
    ite_eq_right (not_lt.2 ((birth_example_lt_one hi).le.trans (exampleSwitch_ge_one hk1)))]
  exact lt_max_of_lt_right (quantity_switch_pos hk1 hkn hi)

-- **The example has `n (n + 1)` kinks.**
private theorem kinkCount_example (hn : 1 ≤ n) :
    kinkCount n (exampleT n) exampleA = n * (n + 1) := by
  rw [kinkCount_eq isOrderedInput_example]
  have hset : {s | IsResidentChangeTime n (exampleT n) exampleA s} =
      ↑((Finset.Icc 1 n).image (exampleSwitch n)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      isResidentChangeTime_example]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  have e : (∑ᶠ (s : ℝ) (_ : IsResidentChangeTime n (exampleT n) exampleA s),
      ((range (n + 1)).filter fun i => 0 < height n (exampleT n) exampleA i s).card) =
      ∑ᶠ s ∈ {s | IsResidentChangeTime n (exampleT n) exampleA s},
        ((range (n + 1)).filter fun i => 0 < height n (exampleT n) exampleA i s).card := rfl
  rw [e, hset, finsum_mem_coe_finset,
    Finset.sum_image fun k _ m _ h => exampleSwitch_inj hn h]
  have hc : ∀ k ∈ Finset.Icc 1 n,
      ((range (n + 1)).filter fun i =>
        0 < height n (exampleT n) exampleA i (exampleSwitch n k)).card
        = n + 1 := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
    rw [Finset.filter_true_of_mem fun i hi =>
      height_switch_pos hk1 hkn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), Finset.card_range]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]

-- The resident type of the quadratic-kinks input at `σ_k` is `k`.
theorem residentType_switch {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    residentType n (exampleT n) exampleA (exampleSwitch n k) = k := by
  rw [residentType_eq_topIndex isOrderedInput_example (exampleSwitch_pos hk1), topIndex]
  have hk : k ∈ tops (exL n) n (exampleSwitch n k) := (mem_tops_switch hk1 hkn).2 (Or.inl rfl)
  have hS : envSlope (exL n) n (exampleSwitch n k) = k := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j hj => ?_
      rcases (mem_tops_switch hk1 hkn).1 hj with rfl | h
      · exact (exL_b hkn).le
      · rw [exL_b (by omega)]; exact_mod_cast (by omega : j ≤ k)
    · rw [← exL_b hkn]; exact le_envSlope hk
  have hF : ((tops (exL n) n (exampleSwitch n k)).filter fun j =>
      (exL n j).b = envSlope (exL n) n (exampleSwitch n k)) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton, hS]
    constructor
    · rintro ⟨hj, hb⟩
      rcases (mem_tops_switch hk1 hkn).1 hj with h | h
      · exact h
      · rw [exL_b (by omega)] at hb
        have : j = k := by exact_mod_cast hb
        exact this
    · rintro rfl; exact ⟨hk, exL_b hkn⟩
  simp only [hF, Finset.min'_singleton]

-- The quadratic-kinks input is non-degenerate.
theorem not_isDegenerate_example (hn : 1 ≤ n) : ¬IsDegenerate n (exampleT n) exampleA := by
  have ht := isOrderedInput_example (n := n)
  rintro (⟨s, hs, i, j, k, hi, hj, hk, hij, hjk, hik, h1, h2, h3⟩ | ⟨j, hj, e, he, hcase⟩ |
    ⟨i, hi1, hin, hc⟩)
  · have hA := atOne_eq_tops ht hs.le
    have mem : ∀ x ≤ n, height n (exampleT n) exampleA x s = 1 → x ∈ tops (exL n) n s :=
      fun x hx h => by rw [← hA]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩
    have adj : ∀ x y, x ∈ tops (exL n) n s → y ∈ tops (exL n) n s → x ≠ y →
        x = y + 1 ∨ y = x + 1 := by
      intro x y hx hy hxy
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · exact Or.inr (tops_two hx hy h).1
      · exact Or.inl (tops_two hy hx h).1
    have a1 := adj i j (mem i hi h1) (mem j hj h2) hij
    have a2 := adj j k (mem j hj h2) (mem k hk h3) hjk
    have a3 := adj i k (mem i hi h1) (mem k hk h3) hik
    omega
  · obtain ⟨hbe, he0, -⟩ := he
    have hbe' : birth (exampleT n) j < e := hbe
    have hσ : exampleSwitch n n < e := by
      by_contra hle
      push Not at hle
      have hpos := quantity_pos_between (t := exampleT n) (a := exampleA) j
        (quantity_birth_nonneg ht hj) (quantity_switch_pos hn le_rfl hj) hbe' hle
      have hb0 : 0 ≤ birth (exampleT n) j := by
        unfold birth
        split_ifs with h
        · norm_num
        · exact exampleT_nonneg (by omega)
      have he0' : 0 ≤ e := hb0.trans hbe'.le
      rw [height_eq_clHeight ht hj he0', clHeight, ite_eq_right (not_lt.2 hbe'.le)] at he0
      exact absurd he0 (lt_max_of_lt_right hpos).ne'
    rcases hcase with hc | ⟨i, hi1, hin, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := (isResidentChangeTime_example _).1 hc
      exact absurd (exampleSwitch_le (Finset.mem_Icc.1 hk).2) (not_le.2 hσ)
    · have := exampleT_lt_one hi1 hin
      have := exampleSwitch_ge_one (n := n) hn
      linarith
  · obtain ⟨k, hk, he⟩ := (isResidentChangeTime_example _).1 hc
    have := exampleT_lt_one hi1 hin
    have := exampleSwitch_ge_one (n := n) (Finset.mem_Icc.1 hk).1
    linarith

/-- **Interacting trajectories with $n (n + 1)$ kinks.** For every $n \ge 1$, the input of size $n$
with the birth times $t_k = 1 - 1/k + (k - 1)/n^2$ and the initial slopes $a_k = k$ is ordered and
non-degenerate, and its number of kinks at resident change times is $k_n = n (n + 1)$.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Proposition 3.1, whose proof gives $k_n = n (n + 1)$ for this
input; numbering of arXiv:2502.11561v4 (the version read). -/
theorem kinkCount_eq_quadratic (hn : 1 ≤ n) :
    IsOrderedInput n (exampleT n) exampleA ∧ ¬IsDegenerate n (exampleT n) exampleA ∧
      kinkCount n (exampleT n) exampleA = n * (n + 1) :=
  ⟨isOrderedInput_example, not_isDegenerate_example hn, kinkCount_example hn⟩

end Results

end Domains.Biology.PopulationGenetics.InteractingTrajectories
