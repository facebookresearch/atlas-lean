/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrackDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# SAT reduces to CLIQUE on unit 3-circular track graphs

This module proves that SAT has a polynomial-time many-one reduction to CLIQUE on unit 3-circular
track graphs (`satDec_polyManyOneRed_cliqueUnitThreeCircularTrack`). The reduction and the proof
are derived here.

The reduction starts from Karp's CLIQUE instance `(k, G)` produced from the formula. Let `F` be
the complement of `G` with one isolated vertex added: it has `ν = n + 1` vertices, and its `m`
edges `(t, h)`, listed by `edgesOfBits`, are the non-edges of `G`. With `s = ν²`, every edge
`(t, h)` of `F` is replaced by a path `t, w₁, …, w_{2s}, h` through `2s` new vertices; call the
resulting graph `H`. The output is the complement of `H` on `ν + 2sm` vertices with the threshold
`k + 1 + sm`. The original vertices are `0, …, ν - 1`, and `w_i` on the path of the edge at index
`j` of the list is `ν + (i - 1) m + j`.

The complement of `H` is represented on three circles. An original vertex lies on layer `0`, and
`w_i` lies on layer `i`. With `M = 24ν⁵ + 1`, circle `c` has length `(2s + 1 + E_c / M) / s`, and
the unit arc of a vertex `v` on layer `λ` starts at `λ + κ_c(v) / M`. With `a = 2ν + 2ν² - 1`, the
offsets `κ_c` of `w_λ` on the path of `(t, h)` are `νt + h + λ`,
`-((a - λ + 1) t + (2ν + λ - 1) h - ν (λ - 1))` and `νh + t + λ`, those of an original vertex `x`
are `νx`, `-a (x + 1)` and `νx + ν - 1 - ν²`, and the shifts `E_c` are `3ν²`,
`a + ν (2ν² - 1) + 1` and `3ν² + 1`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack

open MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack
  (CliqueUnitThreeTrackInstance Graph CliqueUnitThreeTrackFeasible)

/-! ### Arcs on a circle -/

private theorem arcs_meet_iff (c x y : ℝ) :
    (((↑) : ℝ → AddCircle c) '' Set.Icc x (x + 1) ∩
      ((↑) : ℝ → AddCircle c) '' Set.Icc y (y + 1)).Nonempty ↔
      ∃ m : ℤ, |x - y - m * c| ≤ 1 := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hab)
    refine ⟨k, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      · simp only [zsmul_eq_mul] at hk
        linarith [ha.1, ha.2, hb.1, hb.2]
  · rintro ⟨m, hm⟩
    obtain ⟨h1, h2⟩ := abs_le.mp hm
    rcases le_total 0 (x - y - m * c) with h | h
    · refine ⟨((x : ℝ) : AddCircle c), ⟨x, ⟨le_rfl, by linarith⟩, rfl⟩,
        ⟨x - m * c, ⟨by linarith, by linarith⟩, ?_⟩⟩
      refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨m, ?_⟩)
      simp only [zsmul_eq_mul]
      ring
    · refine ⟨((y + m * c : ℝ) : AddCircle c), ⟨y + m * c, ⟨by linarith, by linarith⟩, rfl⟩,
        ⟨y, ⟨le_rfl, by linarith⟩, ?_⟩⟩
      refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨m, ?_⟩)
      simp only [zsmul_eq_mul]
      ring

/-- Arcs at `P / D` and `Q / D` on the circle of length `C / D`. -/
private theorem arcs_meet_iff_int (C D P Q : ℤ) (hD : 0 < D) :
    (((↑) : ℝ → AddCircle ((C : ℝ) / D)) '' Set.Icc ((P : ℝ) / D) ((P : ℝ) / D + 1) ∩
      ((↑) : ℝ → AddCircle ((C : ℝ) / D)) '' Set.Icc ((Q : ℝ) / D) ((Q : ℝ) / D + 1)).Nonempty ↔
      ∃ m : ℤ, |P - Q - m * C| ≤ D := by
  rw [arcs_meet_iff]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine exists_congr fun m => ?_
  rw [show (P : ℝ) / D - Q / D - m * (C / D) = ((P - Q - m * C : ℤ) : ℝ) / D by
    push_cast; field_simp]
  rw [abs_div, abs_of_pos hD', div_le_one hD']
  exact_mod_cast Iff.rfl

private theorem near_iff {C D M y : ℤ} (hM : 0 < M) (hMD : M ≤ D) (hC : 2 * D + M ≤ C)
    (hy : |y| < M) : (∃ m : ℤ, |D + y - m * C| ≤ D) ↔ y ≤ 0 := by
  obtain ⟨hy1, hy2⟩ := abs_lt.mp hy
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨h1, h2⟩ := abs_le.mp hm
    by_contra hpos
    replace hpos := not_le.mp hpos
    rcases lt_trichotomy m 0 with h | rfl | h
    · nlinarith
    · linarith
    · nlinarith
  · intro hy0
    exact ⟨0, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem near_neg {C D X : ℤ} : (∃ m : ℤ, |-X - m * C| ≤ D) ↔ ∃ m : ℤ, |X - m * C| ≤ D :=
  ⟨fun ⟨m, h⟩ => ⟨-m, by rw [← abs_neg]; convert h using 2; ring⟩,
    fun ⟨m, h⟩ => ⟨-m, by rw [← abs_neg]; convert h using 2; ring⟩⟩

private theorem near_shift {C D X : ℤ} (k : ℤ) :
    (∃ m : ℤ, |X - k * C - m * C| ≤ D) ↔ ∃ m : ℤ, |X - m * C| ≤ D :=
  ⟨fun ⟨m, h⟩ => ⟨m + k, by convert h using 2; ring⟩,
    fun ⟨m, h⟩ => ⟨m - k, by convert h using 2; ring⟩⟩

/-! ### The offsets on consecutive layers -/

/-- The `Y` slope `a = 2N + 2N² - 1`. -/
private abbrev sa (N : ℤ) : ℤ := 2 * N + 2 * (N * N) - 1

/-- The `Y` coordinate of a path vertex of edge `(t, h)` at layer `l ≥ 1`. -/
private abbrev yPath (N l t h : ℤ) : ℤ :=
  -((sa N - (l - 1)) * t + (2 * N + (l - 1)) * h - N * (l - 1))

private theorem domA {N v t h : ℤ} (hN : 1 ≤ N) (hvN : v < N) (ht : 0 ≤ t) (htN : t < N)
    (hh : 0 ≤ h) (hhN : h < N) :
    (N * v < N * t + h + 1 ∧ -(sa N * (v + 1)) < yPath N 1 t h ∧
      N * v + N - 1 - N * N < N * h + t + 1) ↔ v = t := by
  constructor
  · rintro ⟨hX, hY, -⟩
    have h1 : v ≤ t := by
      by_contra hc
      have : t + 1 ≤ v := by omega
      nlinarith
    have h2 : t ≤ v := by
      by_contra hc
      have : v + 1 ≤ t := by omega
      simp only [yPath, sa] at hY
      nlinarith
    omega
  · rintro rfl
    refine ⟨by nlinarith, ?_, by nlinarith⟩
    simp only [yPath, sa]
    nlinarith

private theorem domB {N l t₁ h₁ t₂ h₂ : ℤ} (hN : 1 ≤ N) (hl : 1 ≤ l) (hlN : l + 1 ≤ 2 * (N * N))
    (ht₁ : 0 ≤ t₁) (ht₁N : t₁ < N) (hh₁ : 0 ≤ h₁) (hh₁N : h₁ < N)
    (ht₂ : 0 ≤ t₂) (ht₂N : t₂ < N) (hh₂ : 0 ≤ h₂) (hh₂N : h₂ < N) :
    (N * t₁ + h₁ + l < N * t₂ + h₂ + (l + 1) ∧ yPath N l t₁ h₁ < yPath N (l + 1) t₂ h₂ ∧
      N * h₁ + t₁ + l < N * h₂ + t₂ + (l + 1)) ↔ t₁ = t₂ ∧ h₁ = h₂ := by
  constructor
  · rintro ⟨hX, hY, hZ⟩
    have ht : t₁ ≤ t₂ := by
      by_contra hc
      have : t₂ + 1 ≤ t₁ := by omega
      nlinarith
    have hh : h₁ ≤ h₂ := by
      by_contra hc
      have : h₂ + 1 ≤ h₁ := by omega
      nlinarith
    by_contra hne
    simp only [yPath, sa] at hY
    rcases lt_or_eq_of_le ht with ht' | ht'
    · have : t₁ + 1 ≤ t₂ := by omega
      nlinarith
    · subst ht'
      have : h₁ + 1 ≤ h₂ := by omega
      nlinarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨by omega, ?_, by omega⟩
    simp only [yPath, sa]
    nlinarith

private theorem domC {N v t h : ℤ} (hN : 1 ≤ N) (hv : 0 ≤ v) (hvN : v < N) (ht : 0 ≤ t)
    (htN : t < N)
    (hh : 0 ≤ h) (hhN : h < N) :
    (N * t + h + 2 * (N * N) < N * v + (N * N + 2 * (N * N)) ∧
      yPath N (2 * (N * N)) t h < -(sa N * (v + 1)) + (sa N + N * (2 * (N * N) - 1) + 1) ∧
      N * h + t + 2 * (N * N) < N * v + N - 1 - N * N + (N * N + 2 * (N * N) + 1)) ↔
      v = h := by
  constructor
  · rintro ⟨-, hY, hZ⟩
    have h1 : h ≤ v := by
      by_contra hc
      have : v + 1 ≤ h := by omega
      nlinarith
    have h2 : v ≤ h := by
      by_contra hc
      have : h + 1 ≤ v := by omega
      simp only [yPath, sa] at hY
      nlinarith
    omega
  · rintro rfl
    refine ⟨by nlinarith, ?_, by nlinarith⟩
    simp only [yPath, sa]
    nlinarith

/-- Every coordinate is bounded by `8 N³`. -/
private theorem bound_path {N l t h : ℤ} (hN : 1 ≤ N) (hl : 1 ≤ l) (hlN : l ≤ 2 * (N * N))
    (ht : 0 ≤ t) (htN : t < N) (hh : 0 ≤ h) (hhN : h < N) :
    |N * t + h + l| ≤ 8 * (N * N * N) ∧ |yPath N l t h| ≤ 8 * (N * N * N) ∧
      |N * h + t + l| ≤ 8 * (N * N * N) := by
  have hN3 : N * N ≤ N * N * N := by nlinarith
  refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨?_, ?_⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩ <;> simp only [yPath, sa]
  · have h1 : 0 ≤ (2 * N + 2 * (N * N) - 1 - (l - 1)) * t := by nlinarith
    have h2 : (2 * N + 2 * (N * N) - 1 - (l - 1)) * t ≤ (2 * N + 2 * (N * N)) * N := by nlinarith
    have h3 : (2 * N + (l - 1)) * h ≤ (2 * N + 2 * (N * N)) * N := by nlinarith
    nlinarith
  · have h1 : 0 ≤ (2 * N + 2 * (N * N) - 1 - (l - 1)) * t := by nlinarith
    have h3 : 0 ≤ (2 * N + (l - 1)) * h := by nlinarith
    nlinarith

private theorem bound_orig {N v : ℤ} (hN : 1 ≤ N) (hv : 0 ≤ v) (hvN : v < N) :
    |N * v| ≤ 8 * (N * N * N) ∧ |-(sa N * (v + 1))| ≤ 8 * (N * N * N) ∧
      |N * v + N - 1 - N * N| ≤ 8 * (N * N * N) := by
  have hN3 : N * N ≤ N * N * N := by nlinarith
  refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨?_, ?_⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩ <;> simp only [sa] <;> nlinarith

private theorem bound_shift {N : ℤ} (hN : 1 ≤ N) :
    0 ≤ N * N + 2 * (N * N) ∧ N * N + 2 * (N * N) ≤ 8 * (N * N * N) ∧
    0 ≤ sa N + N * (2 * (N * N) - 1) + 1 ∧ sa N + N * (2 * (N * N) - 1) + 1 ≤ 8 * (N * N * N) ∧
    0 ≤ N * N + 2 * (N * N) + 1 ∧ N * N + 2 * (N * N) + 1 ≤ 8 * (N * N * N) := by
  have hN3 : N * N ≤ N * N * N := by nlinarith
  simp only [sa]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### The subdivision -/

section Layout
variable (n : ℕ) (es : List (ℕ × ℕ))

/-- The layer of vertex `u`: `0` for an original vertex, `i` for the `i`-th vertex of a path. -/
private def lay (u : ℕ) : ℕ := if u < n then 0 else (u - n) / es.length + 1
/-- The index of the edge whose path contains vertex `u`. -/
private def edg (u : ℕ) : ℕ := (u - n) % es.length
/-- The first end of the edge whose path contains vertex `u`. -/
private def tl (u : ℕ) : ℕ := (es.getD (edg n es u) (0, 0)).1
/-- The second end of the edge whose path contains vertex `u`. -/
private def hd (u : ℕ) : ℕ := (es.getD (edg n es u) (0, 0)).2

/-- Adjacency in the subdivision, for `v < u`. -/
private def hadj (u v : ℕ) : Prop :=
  (v < n ∧ n ≤ u ∧ u < n + es.length ∧ v = (es.getD (u - n) (0, 0)).1) ∨
  (v < n ∧ n + (2 * (n * n) - 1) * es.length ≤ u ∧
    v = (es.getD (u - (n + (2 * (n * n) - 1) * es.length)) (0, 0)).2) ∨
  (n ≤ v ∧ u = v + es.length)

variable {n es}

private theorem lay_orig {u : ℕ} (hu : u < n) : lay n es u = 0 := by simp [lay, hu]

private theorem lay_path {u : ℕ} (hu : n ≤ u) (huN : u < n + 2 * (n * n) * es.length) :
    1 ≤ lay n es u ∧ lay n es u ≤ 2 * (n * n) ∧ edg n es u < es.length := by
  have hm : 0 < es.length := by
    rcases Nat.eq_zero_or_pos es.length with h | h
    · rw [h] at huN; omega
    · exact h
  have hq : (u - n) / es.length < 2 * (n * n) :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  simp only [lay, edg, show ¬ u < n by omega, ite_false]
  exact ⟨Nat.le_add_left _ _, hq, Nat.mod_lt _ hm⟩

private theorem lay_mono {u v : ℕ} (h : v ≤ u) : lay n es v ≤ lay n es u := by
  unfold lay
  split_ifs <;> first | omega | exact Nat.zero_le _ |
    exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

private theorem getD_mem {j : ℕ} (hj : j < es.length) : es.getD j (0, 0) ∈ es := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

private theorem hadj_iff {u v : ℕ} (hvu : v < u) (huN : u < n + 2 * (n * n) * es.length) :
    hadj n es u v ↔ (lay n es v = 0 ∧ lay n es u = 1 ∧ v = tl n es u) ∨
      (lay n es v = 0 ∧ lay n es u = 2 * (n * n) ∧ v = hd n es u) ∨
      (1 ≤ lay n es v ∧ lay n es u = lay n es v + 1 ∧ edg n es u = edg n es v) := by
  by_cases hu : u < n
  · have hv : v < n := by omega
    have hs : 0 < n * n := Nat.mul_pos (by omega) (by omega)
    simp only [hadj, lay, edg, tl, hd, hu, hv, ite_true]
    omega
  have hm : 0 < es.length := by
    rcases Nat.eq_zero_or_pos es.length with h | h
    · rw [h] at huN; omega
    · exact h
  have hq : (u - n) / es.length < 2 * (n * n) :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hdu := Nat.div_add_mod (u - n) es.length
  have key := Nat.le_div_iff_mul_le hm (x := 2 * (n * n) - 1) (y := u - n)
  have key0 : (u - n) / es.length = 0 ↔ u - n < es.length := Nat.div_eq_zero_iff_lt hm
  simp only [lay, edg, tl, hd, hu, ite_false]
  by_cases hv : v < n
  · simp only [hv, ite_true, true_and]
    generalize (u - n) / es.length = q at *
    generalize (u - n) % es.length = r at *
    have F1 : u < n + es.length ↔ q + 1 = 1 := by omega
    have F2 : n + (2 * (n * n) - 1) * es.length ≤ u ↔ q + 1 = 2 * (n * n) := by
      constructor
      · intro h; have := key.mpr (by omega); omega
      · intro h; have := key.mp (by omega); omega
    have R1 (h : q + 1 = 1) : u - n = r := by
      obtain rfl : q = 0 := by omega
      simpa using hdu.symm
    have R2 (h : q + 1 = 2 * (n * n)) : u - (n + (2 * (n * n) - 1) * es.length) = r := by
      obtain rfl : q = 2 * (n * n) - 1 := by omega
      rw [Nat.mul_comm] at hdu
      omega
    constructor
    · rintro (⟨-, -, hlt, rfl⟩ | ⟨-, hge, rfl⟩ | ⟨hnv, -⟩)
      · exact Or.inl ⟨F1.mp hlt, by rw [R1 (F1.mp hlt)]⟩
      · exact Or.inr (Or.inl ⟨F2.mp hge, by rw [R2 (F2.mp hge)]⟩)
      · omega
    · rintro (⟨hl, rfl⟩ | ⟨hl, rfl⟩ | ⟨h0, -⟩)
      · exact Or.inl ⟨hv, by omega, F1.mpr hl, by rw [R1 hl]⟩
      · exact Or.inr (Or.inl ⟨hv, F2.mpr hl, by rw [R2 hl]⟩)
      · omega
  · simp only [hv, ite_false]
    have hdv := Nat.div_add_mod (v - n) es.length
    constructor
    · rintro (⟨hv', -⟩ | ⟨hv', -⟩ | ⟨-, rfl⟩)
      · exact absurd hv' hv
      · exact absurd hv' hv
      · refine Or.inr (Or.inr ⟨Nat.le_add_left _ _, ?_, ?_⟩)
        · rw [show v + es.length - n = (v - n) + es.length by omega, Nat.add_div_right _ hm]
        · rw [show v + es.length - n = (v - n) + es.length by omega, Nat.add_mod_right]
    · rintro (⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, hl, he⟩)
      · exact absurd h0 (Nat.succ_ne_zero _)
      · exact absurd h0 (Nat.succ_ne_zero _)
      · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
        have hq' : (u - n) / es.length = (v - n) / es.length + 1 := by omega
        rw [hq', he, Nat.mul_add, Nat.mul_one] at hdu
        generalize (v - n) / es.length = q' at hdu hdv
        generalize (v - n) % es.length = r' at hdu hdv
        omega

end Layout

private instance instDecHadj (n : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    Decidable (hadj n es u v) := by
  unfold hadj; infer_instance

section Realize
variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem tl_hd_lt (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u : ℕ} (hu : n ≤ u)
    (huN : u < n + 2 * (n * n) * es.length) : tl n es u < n ∧ hd n es u < n :=
  hes _ (getD_mem (lay_path hu huN).2.2)

private theorem edg_eq_iff (hnd : es.Nodup) {u v : ℕ} (hu : edg n es u < es.length)
    (hv : edg n es v < es.length) :
    (tl n es u = tl n es v ∧ hd n es u = hd n es v) ↔ edg n es u = edg n es v := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [tl, hd, List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] at h1 h2
    exact (hnd.getElem_inj_iff).mp (Prod.ext h1 h2)
  · intro h
    simp [tl, hd, h]

private theorem forall_fin3 {p : Fin 3 → Prop} : (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j => by fin_cases j <;> assumption⟩

variable (n es) in
/-- The three coordinates of vertex `u`. -/
private def coord (u : ℕ) : Fin 3 → ℤ :=
  if u < n then ![(n : ℤ) * u, -(sa n * (u + 1)), (n : ℤ) * u + n - 1 - n * n]
  else ![(n : ℤ) * tl n es u + hd n es u + lay n es u,
    yPath n (lay n es u) (tl n es u) (hd n es u), (n : ℤ) * hd n es u + tl n es u + lay n es u]

variable (n) in
/-- The shift of each circle. -/
private def shiftE : Fin 3 → ℤ :=
  ![(n : ℤ) * n + 2 * (n * n), sa n + n * (2 * (n * n) - 1) + 1, (n : ℤ) * n + 2 * (n * n) + 1]

private theorem coord_orig {u : ℕ} (hu : u < n) :
    coord n es u 0 = (n : ℤ) * u ∧ coord n es u 1 = -(sa n * (u + 1)) ∧
      coord n es u 2 = (n : ℤ) * u + n - 1 - n * n := by
  simp [coord, hu]

private theorem coord_path {u : ℕ} (hu : ¬ u < n) :
    coord n es u 0 = (n : ℤ) * tl n es u + hd n es u + lay n es u ∧
      coord n es u 1 = yPath n (lay n es u) (tl n es u) (hd n es u) ∧
      coord n es u 2 = (n : ℤ) * hd n es u + tl n es u + lay n es u := by
  simp [coord, hu]

private theorem coord_bound (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u : ℕ}
    (huN : u < n + 2 * (n * n) * es.length) (j : Fin 3) :
    |coord n es u j| ≤ 8 * ((n : ℤ) * n * n) := by
  have hN : (1 : ℤ) ≤ n := by exact_mod_cast hn
  revert j
  rw [forall_fin3]
  by_cases hu : u < n
  · have h := bound_orig hN (Int.natCast_nonneg u) (by exact_mod_cast hu)
    obtain ⟨e0, e1, e2⟩ := coord_orig (es := es) hu
    rw [e0, e1, e2]
    exact h
  · have hl := lay_path (not_lt.mp hu) huN
    have ht := tl_hd_lt hes (not_lt.mp hu) huN
    have h := bound_path hN (l := lay n es u) (t := tl n es u) (h := hd n es u)
      (by exact_mod_cast hl.1) (by exact_mod_cast hl.2.1) (Int.natCast_nonneg _)
      (by exact_mod_cast ht.1) (Int.natCast_nonneg _) (by exact_mod_cast ht.2)
    obtain ⟨e0, e1, e2⟩ := coord_path (es := es) hu
    rw [e0, e1, e2]
    exact h

private theorem shift_bound (hn : 1 ≤ n) (j : Fin 3) :
    0 ≤ shiftE n j ∧ shiftE n j ≤ 8 * ((n : ℤ) * n * n) := by
  have h := bound_shift (N := n) (by exact_mod_cast hn)
  revert j
  rw [forall_fin3]
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

end Realize

/-! ### The three circles -/

section Geometry
variable {n : ℕ} {es : List (ℕ × ℕ)}

variable (n) in
/-- The bound on the coordinates. -/
private abbrev bK : ℤ := 8 * ((n : ℤ) * n * n)
variable (n) in
private abbrev bM : ℤ := 3 * ((n : ℤ) * n) * bK n + 1
variable (n) in
private abbrev bD : ℤ := (n : ℤ) * n * bM n
variable (n) in
/-- The length of circle `j`, times `bD n`. -/
private def bC (j : Fin 3) : ℤ := (2 * ((n : ℤ) * n) + 1) * bM n + shiftE n j
variable (n es) in
/-- The start of the arc of vertex `u` on circle `j`, times `bD n`. -/
private def bP (j : Fin 3) (u : ℕ) : ℤ := bD n * lay n es u + (n : ℤ) * n * coord n es u j

private theorem consts (hn : 1 ≤ n) (j : Fin 3) :
    1 ≤ (n : ℤ) * n ∧ 0 ≤ bK n ∧ 0 < bM n ∧ bM n ≤ bD n ∧ 2 * bD n + bM n ≤ bC n j := by
  have hN : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ (n : ℤ) * n := by nlinarith
  have hK : 0 ≤ bK n := by unfold bK; positivity
  have hE := (shift_bound hn j).1
  have hM : 0 < bM n := by unfold bM; positivity
  refine ⟨hs, hK, hM, ?_, ?_⟩
  · unfold bD; nlinarith
  · unfold bC bD; nlinarith

/-- Arcs of vertices on the same layer meet. -/
private theorem near_same (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : ℕ}
    (huN : u < n + 2 * (n * n) * es.length) (hvN : v < n + 2 * (n * n) * es.length)
    (hl : lay n es u = lay n es v) (j : Fin 3) :
    ∃ m : ℤ, |bP n es j u - bP n es j v - m * bC n j| ≤ bD n := by
  obtain ⟨hs, hK, hM, -, -⟩ := consts hn j
  have hu := abs_le.mp (coord_bound hn hes huN j)
  have hv := abs_le.mp (coord_bound hn hes hvN j)
  refine ⟨0, abs_le.mpr ⟨?_, ?_⟩⟩ <;> simp only [bP, hl, bD, bM] <;> nlinarith

/-- For `u` on the layer after that of `v`, the arcs of `u` and `v` on circle `j` meet exactly when
the offset of `u` is at most that of `v`. -/
private theorem near_next (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : ℕ}
    (huN : u < n + 2 * (n * n) * es.length) (hvN : v < n + 2 * (n * n) * es.length)
    (hl : lay n es u = lay n es v + 1) (j : Fin 3) :
    (∃ m : ℤ, |bP n es j u - bP n es j v - m * bC n j| ≤ bD n) ↔
      coord n es u j ≤ coord n es v j := by
  obtain ⟨hs, hK, hM, hMD, hC⟩ := consts hn j
  have hu := abs_le.mp (coord_bound hn hes huN j)
  have hv := abs_le.mp (coord_bound hn hes hvN j)
  have hX : bP n es j u - bP n es j v =
      bD n + (n : ℤ) * n * (coord n es u j - coord n es v j) := by
    simp only [bP, hl]; push_cast; ring
  simp only [hX]
  rw [near_iff hM hMD hC (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩)]
  constructor <;> intro h <;> nlinarith

/-- For `u` on the last layer and `v` original, the arcs of `u` and `v` on circle `j` meet exactly
when the offset of `u` is at least that of `v` plus the shift of the circle. -/
private theorem near_wrap (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : ℕ}
    (huN : u < n + 2 * (n * n) * es.length) (hvN : v < n + 2 * (n * n) * es.length)
    (hlu : lay n es u = 2 * (n * n)) (hlv : lay n es v = 0) (j : Fin 3) :
    (∃ m : ℤ, |bP n es j u - bP n es j v - m * bC n j| ≤ bD n) ↔
      coord n es v j + shiftE n j ≤ coord n es u j := by
  obtain ⟨hs, hK, hM, hMD, hC⟩ := consts hn j
  have hu := abs_le.mp (coord_bound hn hes huN j)
  have hv := abs_le.mp (coord_bound hn hes hvN j)
  have hE := shift_bound hn j
  have hX : bP n es j u - bP n es j v - (n : ℤ) * n * bC n j =
      -(bD n + (n : ℤ) * n * (coord n es v j + shiftE n j - coord n es u j)) := by
    simp only [bP, bC, bD, hlu, hlv]; push_cast; ring
  rw [← near_shift ((n : ℤ) * n), hX, near_neg,
    near_iff hM hMD hC (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩)]
  constructor <;> intro h <;> nlinarith

/-- Arcs of vertices on distinct layers that are not neighbours in the cycle `0, 1, …, 2s, 0`
meet. -/
private theorem near_far (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : ℕ}
    (huN : u < n + 2 * (n * n) * es.length) (hvN : v < n + 2 * (n * n) * es.length)
    (h2 : lay n es v + 2 ≤ lay n es u) (hd : lay n es u + 1 ≤ lay n es v + 2 * (n * n))
    (j : Fin 3) : ∃ m : ℤ, |bP n es j u - bP n es j v - m * bC n j| ≤ bD n := by
  obtain ⟨hs, hK, hM, hMD, hC⟩ := consts hn j
  have hu := abs_le.mp (coord_bound hn hes huN j)
  have hv := abs_le.mp (coord_bound hn hes hvN j)
  have hE := shift_bound hn j
  obtain ⟨q, hq⟩ : ∃ q, lay n es u = lay n es v + 2 * q ∨ lay n es u = lay n es v + 2 * q + 1 :=
    ⟨(lay n es u - lay n es v) / 2, by omega⟩
  have hq1 : 1 ≤ q := by omega
  have hqs : 2 * q + 2 ≤ 2 * (n * n) := by omega
  have hq1' : (1 : ℤ) ≤ q := by exact_mod_cast hq1
  have hqs' : (q : ℤ) + 1 ≤ (n : ℤ) * n := by
    have : ((2 * q + 2 : ℕ) : ℤ) ≤ ((2 * (n * n) : ℕ) : ℤ) := by exact_mod_cast hqs
    push_cast at this; linarith
  refine ⟨q, ?_⟩
  rcases hq with hq | hq
  · have hX : bP n es j u - bP n es j v - q * bC n j =
        (n : ℤ) * n * (coord n es u j - coord n es v j) - q * (bM n + shiftE n j) := by
      simp only [bP, bC, bD, hq]; push_cast; ring
    rw [hX, abs_le]
    unfold bD
    constructor <;> nlinarith
  · have hX : bP n es j u - bP n es j v - q * bC n j =
        ((n : ℤ) * n - q) * bM n + (n : ℤ) * n * (coord n es u j - coord n es v j) -
          q * shiftE n j := by
      simp only [bP, bC, bD, hq]; push_cast; ring
    rw [hX, abs_le]
    unfold bD
    constructor <;> nlinarith

end Geometry

section Key
variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem dom_first (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : ℕ}
    (huN : u < n + 2 * (n * n) * es.length) (hv : v < n) (hu : n ≤ u) (hl : lay n es u = 1) :
    (∀ j, coord n es v j < coord n es u j) ↔ v = tl n es u := by
  have ht := tl_hd_lt hes hu huN
  obtain ⟨a0, a1, a2⟩ := coord_orig (es := es) hv
  obtain ⟨b0, b1, b2⟩ := coord_path (es := es) (not_lt.mpr hu)
  rw [forall_fin3, a0, a1, a2, b0, b1, b2, hl, Nat.cast_one,
    domA (by exact_mod_cast hn) (by exact_mod_cast hv) (Int.natCast_nonneg _)
      (by exact_mod_cast ht.1) (Int.natCast_nonneg _) (by exact_mod_cast ht.2)]
  exact Nat.cast_inj

private theorem dom_mid (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hnd : es.Nodup) {u v : ℕ}
    (huN : u < n + 2 * (n * n) * es.length) (hvN : v < n + 2 * (n * n) * es.length)
    (hv : n ≤ v) (hvu : v < u) (hl : lay n es u = lay n es v + 1) :
    (∀ j, coord n es v j < coord n es u j) ↔ edg n es u = edg n es v := by
  have hu : n ≤ u := by omega
  have ht := tl_hd_lt hes hu huN
  have ht' := tl_hd_lt hes hv hvN
  have hlu := lay_path hu huN
  have hlv := lay_path hv hvN
  obtain ⟨a0, a1, a2⟩ := coord_path (es := es) (not_lt.mpr hv)
  obtain ⟨b0, b1, b2⟩ := coord_path (es := es) (not_lt.mpr hu)
  have hl' : (lay n es u : ℤ) = lay n es v + 1 := by exact_mod_cast hl
  rw [forall_fin3, a0, a1, a2, b0, b1, b2, hl',
    domB (by exact_mod_cast hn) (by exact_mod_cast hlv.1)
      (by have := hlu.2.1; rw [hl] at this; exact_mod_cast this)
      (Int.natCast_nonneg _) (by exact_mod_cast ht'.1) (Int.natCast_nonneg _)
      (by exact_mod_cast ht'.2) (Int.natCast_nonneg _) (by exact_mod_cast ht.1)
      (Int.natCast_nonneg _) (by exact_mod_cast ht.2),
    Nat.cast_inj, Nat.cast_inj, eq_comm (a := edg n es u)]
  exact edg_eq_iff hnd hlv.2.2 hlu.2.2

private theorem dom_last (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : ℕ}
    (huN : u < n + 2 * (n * n) * es.length) (hv : v < n) (hu : n ≤ u)
    (hl : lay n es u = 2 * (n * n)) :
    (∀ j, coord n es u j < coord n es v j + shiftE n j) ↔ v = hd n es u := by
  have ht := tl_hd_lt hes hu huN
  obtain ⟨a0, a1, a2⟩ := coord_orig (es := es) hv
  obtain ⟨b0, b1, b2⟩ := coord_path (es := es) (not_lt.mpr hu)
  have hl' : (lay n es u : ℤ) = 2 * ((n : ℤ) * n) := by exact_mod_cast hl
  rw [forall_fin3, a0, a1, a2, b0, b1, b2, hl']
  simp only [shiftE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [domC (by exact_mod_cast hn) (Int.natCast_nonneg _) (by exact_mod_cast hv)
    (Int.natCast_nonneg _) (by exact_mod_cast ht.1) (Int.natCast_nonneg _)
    (by exact_mod_cast ht.2)]
  exact Nat.cast_inj

/-- Adjacency in the subdivision is disjointness on all three circles. -/
private theorem key (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hnd : es.Nodup) {u v : ℕ}
    (hvu : v < u) (huN : u < n + 2 * (n * n) * es.length) :
    hadj n es u v ↔
      ∀ j, ¬ ∃ m : ℤ, |bP n es j u - bP n es j v - m * bC n j| ≤ bD n := by
  have hvN : v < n + 2 * (n * n) * es.length := by omega
  have hs : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmono := lay_mono (n := n) (es := es) hvu.le
  have hlu : lay n es u ≤ 2 * (n * n) := by
    by_cases hu : u < n
    · rw [lay_orig hu]; omega
    · exact (lay_path (not_lt.mp hu) huN).2.1
  rw [hadj_iff hvu huN]
  by_cases hv : v < n
  · rw [lay_orig hv]
    by_cases hu : u < n
    · rw [lay_orig hu]
      simp only [true_and, Nat.zero_ne_one, false_and, false_or, Nat.le_zero, one_ne_zero,
        and_false, or_false]
      refine ⟨fun h => by omega, fun h => ?_⟩
      exact absurd (near_same hn hes huN hvN (by rw [lay_orig hu, lay_orig hv]) 0) (h 0)
    have hu' : n ≤ u := not_lt.mp hu
    have hl1 := (lay_path hu' huN).1
    rcases Nat.lt_or_ge (lay n es u) 2 with h1 | h1
    · have hl : lay n es u = 1 := by omega
      simp only [true_and, hl, show (1 : ℕ) ≠ 2 * (n * n) by omega, false_and,
        Nat.le_zero, one_ne_zero, and_false, or_false]
      rw [← dom_first hn hes huN hv hu' hl]
      refine forall_congr' fun j => ?_
      rw [near_next hn hes huN hvN (by rw [hl, lay_orig hv]) j, not_le]
    by_cases h2 : lay n es u = 2 * (n * n)
    · simp only [true_and, h2, show 2 * (n * n) ≠ 1 by omega, false_and, false_or,
        Nat.le_zero, one_ne_zero, and_false, or_false]
      rw [← dom_last hn hes huN hv hu' h2]
      refine forall_congr' fun j => ?_
      rw [near_wrap hn hes huN hvN h2 (lay_orig hv) j, not_le]
    · simp only [h2, show lay n es u ≠ 1 by omega, false_and, Nat.le_zero, one_ne_zero,
        and_false, or_false]
      refine ⟨fun h => h.elim, fun h => ?_⟩
      exact absurd (near_far hn hes huN hvN (by rw [lay_orig hv]; omega)
        (by rw [lay_orig hv]; omega) 0) (h 0)
  · have hv' : n ≤ v := not_lt.mp hv
    have hl1 := (lay_path hv' hvN).1
    simp only [show lay n es v ≠ 0 by omega, false_and, false_or, hl1, true_and]
    by_cases he : lay n es u = lay n es v
    · simp only [he, show lay n es v ≠ lay n es v + 1 by omega, false_and]
      refine ⟨fun h => h.elim, fun h => ?_⟩
      exact absurd (near_same hn hes huN hvN he 0) (h 0)
    by_cases hn1 : lay n es u = lay n es v + 1
    · simp only [hn1, true_and]
      rw [← dom_mid hn hes hnd huN hvN hv' hvu hn1]
      refine forall_congr' fun j => ?_
      rw [near_next hn hes huN hvN hn1 j, not_le]
    · simp only [hn1, false_and]
      refine ⟨fun h => h.elim, fun h => ?_⟩
      exact absurd (near_far hn hes huN hvN (by omega) (by omega) 0) (h 0)

end Key

private theorem realize {n : ℕ} {es : List (ℕ × ℕ)} (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hnd : es.Nodup) (G : SimpleGraph (Fin (n + 2 * (n * n) * es.length)))
    (hG : ∀ u v : Fin (n + 2 * (n * n) * es.length), v < u → (G.Adj u v ↔ ¬ hadj n es u v)) :
    IsUnitCircularTrackGraph 3 G := by
  have hD : 0 < bD n := lt_of_lt_of_le (consts hn 0).2.2.1 (consts hn 0).2.2.2.1
  have hC (j : Fin 3) : 0 < bC n j := by have := consts hn j; linarith
  refine ⟨fun j => (bC n j : ℝ) / bD n, fun u j => (bP n es j u : ℝ) / bD n,
    fun j => div_pos (by exact_mod_cast hC j) (by exact_mod_cast hD), fun u v huv => ?_⟩
  simp only [arcs_meet_iff_int _ _ _ _ hD]
  rcases lt_or_gt_of_ne huv with h | h
  · rw [G.adj_comm, hG v u h, key hn hes hnd h v.isLt, not_forall_not]
    refine exists_congr fun j => ⟨fun ⟨m, hm⟩ => ⟨-m, ?_⟩, fun ⟨m, hm⟩ => ⟨-m, ?_⟩⟩ <;>
      rw [← abs_neg] <;> convert hm using 2 <;> ring
  · rw [hG u v h, key hn hes hnd h u.isLt, not_forall_not]

/-! ### Independent sets of the subdivision -/

section Count
variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem lay_mk {i j : ℕ} (hj : j < es.length) :
    lay n es (n + i * es.length + j) = i + 1 := by
  have hm : 0 < es.length := by omega
  simp only [lay, show ¬ (n + i * es.length + j < n) by omega, ite_false]
  rw [show n + i * es.length + j - n = j + es.length * i by rw [Nat.mul_comm]; omega,
    Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add]

private theorem edg_mk {i j : ℕ} (hj : j < es.length) : edg n es (n + i * es.length + j) = j := by
  simp only [edg]
  rw [show n + i * es.length + j - n = j + es.length * i by rw [Nat.mul_comm]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private theorem eq_mk {u : ℕ} (hu : n ≤ u) : n + (lay n es u - 1) * es.length + edg n es u = u := by
  have h := Nat.div_add_mod (u - n) es.length
  simp only [lay, edg, show ¬ u < n by omega, ite_false, Nat.add_sub_cancel]
  rw [Nat.mul_comm]
  omega

private theorem mk_lt {i j : ℕ} (hi : i < 2 * (n * n)) (hj : j < es.length) :
    n + i * es.length + j < n + 2 * (n * n) * es.length := by
  nlinarith [Nat.mul_le_mul_right es.length hi]

private theorem getD_eq {j : ℕ} (hj : j < es.length) : es.getD j (0, 0) = es[j] :=
  List.getD_eq_getElem _ _ hj

/-- The parity used on the path of edge `j`: odd layers when its first end is chosen. -/
private def par (T : Finset ℕ) (es : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  if (es.getD j (0, 0)).1 ∈ T then 1 else 0

private theorem indep_lift (hn : 1 ≤ n) {T : Finset ℕ}
    (hT : ∀ x ∈ T, x < n) (hind : ∀ x ∈ T, ∀ y ∈ T, (x, y) ∉ es) :
    ∃ S : Finset ℕ, (∀ u ∈ S, u < n + 2 * (n * n) * es.length) ∧
      S.card = T.card + n * n * es.length ∧ ∀ u ∈ S, ∀ v ∈ S, v < u → ¬ hadj n es u v := by
  have hs : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  let φ : ℕ × ℕ → ℕ := fun p => n + (2 * p.2 + par T es p.1) * es.length + p.1
  have hpar (j : ℕ) : par T es j ≤ 1 := by unfold par; split_ifs <;> omega
  have hi {p : ℕ × ℕ} (hp : p ∈ Finset.range es.length ×ˢ Finset.range (n * n)) :
      2 * p.2 + par T es p.1 < 2 * (n * n) ∧ p.1 < es.length := by
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have := hpar p.1
    omega
  have hlay {p : ℕ × ℕ} (hp : p ∈ Finset.range es.length ×ˢ Finset.range (n * n)) :
      lay n es (φ p) = 2 * p.2 + par T es p.1 + 1 ∧ edg n es (φ p) = p.1 :=
    ⟨lay_mk (hi hp).2, edg_mk (hi hp).2⟩
  have hinj : Set.InjOn φ ↑(Finset.range es.length ×ˢ Finset.range (n * n)) := by
    intro p hp p' hp' he
    have h1 := hlay hp
    have h2 := hlay hp'
    have hj : p.1 = p'.1 := by rw [← h1.2, ← h2.2, he]
    have hl : 2 * p.2 + par T es p.1 = 2 * p'.2 + par T es p'.1 := by
      have := h1.1; rw [he, h2.1] at this; omega
    rw [hj] at hl
    exact Prod.ext hj (by omega)
  let P := (Finset.range es.length ×ˢ Finset.range (n * n)).image φ
  have hP {u : ℕ} (hu : u ∈ P) : ∃ p ∈ Finset.range es.length ×ˢ Finset.range (n * n),
      φ p = u := Finset.mem_image.mp hu
  have hPge {u : ℕ} (hu : u ∈ P) : n ≤ u := by
    obtain ⟨p, -, rfl⟩ := hP hu
    simp only [φ]; omega
  have hdisj : Disjoint T P := Finset.disjoint_left.mpr fun x hx hxP =>
    absurd (hT x hx) (not_lt.mpr (hPge hxP))
  refine ⟨T ∪ P, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · have := hT u h; omega
    · obtain ⟨p, hp, rfl⟩ := hP h
      exact mk_lt (hi hp).1 (hi hp).2
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
      Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm]
  · intro u hu v hv hvu hadj'
    have huN : u < n + 2 * (n * n) * es.length := by
      rcases Finset.mem_union.mp hu with h | h
      · have := hT u h; omega
      · obtain ⟨p, hp, rfl⟩ := hP h
        exact mk_lt (hi hp).1 (hi hp).2
    -- the original vertices of `T ∪ P` are those of `T`
    have orig {w : ℕ} (hw : w ∈ T ∪ P) (h0 : lay n es w = 0) : w ∈ T := by
      rcases Finset.mem_union.mp hw with h | h
      · exact h
      · obtain ⟨p, hp, rfl⟩ := hP h
        rw [(hlay hp).1] at h0; omega
    have path {w : ℕ} (hw : w ∈ T ∪ P) (h1 : 1 ≤ lay n es w) :
        ∃ p ∈ Finset.range es.length ×ˢ Finset.range (n * n), φ p = w := by
      rcases Finset.mem_union.mp hw with h | h
      · rw [lay_orig (hT w h)] at h1; omega
      · exact hP h
    rcases (hadj_iff hvu huN).mp hadj' with ⟨h0, h1, ht⟩ | ⟨h0, h1, hh⟩ | ⟨h0, h1, he⟩
    · obtain ⟨p, hp, rfl⟩ := path hu (by omega)
      rw [(hlay hp).1] at h1
      have hvT := orig hv h0
      have htl : tl n es (φ p) = (es.getD p.1 (0, 0)).1 := by unfold tl; rw [(hlay hp).2]
      rw [ht, htl] at hvT
      have : par T es p.1 = 1 := by simp only [par, hvT, ite_true]
      omega
    · obtain ⟨p, hp, rfl⟩ := path hu (by omega)
      rw [(hlay hp).1] at h1
      have hp1 : par T es p.1 = 1 := by have := hpar p.1; omega
      have hvT := orig hv h0
      have hhd : hd n es (φ p) = (es.getD p.1 (0, 0)).2 := by unfold hd; rw [(hlay hp).2]
      have htT : (es.getD p.1 (0, 0)).1 ∈ T := by
        by_contra hc
        have : par T es p.1 = 0 := by simp only [par, hc, ite_false]
        omega
      rw [hh, hhd] at hvT
      exact hind _ htT _ hvT (by rw [getD_eq (hi hp).2]; exact List.getElem_mem _)
    · obtain ⟨p, hp, rfl⟩ := path hu (by omega)
      obtain ⟨p', hp', rfl⟩ := path hv h0
      rw [(hlay hp).1, (hlay hp').1] at h1
      rw [(hlay hp).2, (hlay hp').2] at he
      rw [he] at h1
      omega

private theorem lay_lt_of {u u' : ℕ} (hu : n ≤ u) (hu' : n ≤ u') (he : edg n es u = edg n es u')
    (hl : lay n es u < lay n es u') : u < u' := by
  have h1 := eq_mk (es := es) hu
  have h2 := eq_mk (es := es) hu'
  rcases Nat.eq_zero_or_pos es.length with hm | hm
  · simp only [lay, hm, Nat.div_zero, show ¬ u < n by omega, show ¬ u' < n by omega,
      ite_false] at hl
    omega
  have h0 : 1 ≤ lay n es u := by
    simp only [lay, show ¬ u < n by omega, ite_false]; exact Nat.le_add_left _ _
  have : (lay n es u - 1) * es.length < (lay n es u' - 1) * es.length :=
    Nat.mul_lt_mul_of_pos_right (by omega) hm
  omega

private theorem indep_drop (hn : 1 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {S : Finset ℕ}
    (hS : ∀ u ∈ S, u < n + 2 * (n * n) * es.length)
    (hind : ∀ u ∈ S, ∀ v ∈ S, v < u → ¬ hadj n es u v) :
    ∃ T : Finset ℕ, (∀ x ∈ T, x < n) ∧ (∀ x ∈ T, ∀ y ∈ T, (x, y) ∉ es) ∧
      S.card ≤ T.card + n * n * es.length := by
  have hs : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hes_lt {j : ℕ} (hj : j < es.length) :
      (es.getD j (0, 0)).1 < n ∧ (es.getD j (0, 0)).2 < n := hes _ (getD_mem hj)
  let O := S.filter (· < n)
  let Pt := S.filter (fun u => ¬ u < n)
  let B := (Finset.range es.length).filter
    (fun j => (es.getD j (0, 0)).1 ∈ S ∧ (es.getD j (0, 0)).2 ∈ S)
  let R := B.image (fun j => (es.getD j (0, 0)).1)
  refine ⟨O \ R, ?_, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  · intro x hx y hy hxy
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hxy
    have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
    have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1
    have hjB : j ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hj, by rw [getD_eq hj, hje]; exact ⟨hxS, hyS⟩⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨j, hjB, by rw [getD_eq hj, hje]⟩)
  · have h1 : O.card + Pt.card = S.card := Finset.card_filter_add_card_filter_not _
    have h2 : O.card ≤ (O \ R).card + R.card := by
      refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
      by_cases h : x ∈ R
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have h3 : R.card ≤ B.card := Finset.card_image_le
    -- the path vertices of `S` inject into the slots that a bad edge leaves free
    let slot (u : ℕ) : ℕ :=
      if edg n es u ∈ B then (lay n es u - 2) / 2 else (lay n es u - 1) / 2
    have hPt {u : ℕ} (hu : u ∈ Pt) : u ∈ S ∧ n ≤ u ∧ 1 ≤ lay n es u ∧
        lay n es u ≤ 2 * (n * n) ∧ edg n es u < es.length := by
      obtain ⟨huS, hun⟩ := Finset.mem_filter.mp hu
      exact ⟨huS, not_lt.mp hun, lay_path (not_lt.mp hun) (hS u huS)⟩
    have hbad {u : ℕ} (hu : u ∈ Pt) (hB : edg n es u ∈ B) :
        2 ≤ lay n es u ∧ lay n es u + 1 ≤ 2 * (n * n) := by
      obtain ⟨huS, hun, hl1, hl2, hj⟩ := hPt hu
      obtain ⟨-, htS, hhS⟩ := Finset.mem_filter.mp hB
      have hlt := hes_lt hj
      constructor
      · by_contra hc
        refine hind u huS _ htS (by have := hlt.1; omega) ((hadj_iff (by have := hlt.1; omega)
          (hS u huS)).mpr (Or.inl ⟨lay_orig hlt.1, by omega, rfl⟩))
      · by_contra hc
        refine hind u huS _ hhS (by have := hlt.2; omega) ((hadj_iff (by have := hlt.2; omega)
          (hS u huS)).mpr (Or.inr (Or.inl ⟨lay_orig hlt.2, by omega, rfl⟩)))
    have h4 : Pt.card ≤ ((Finset.range es.length ×ˢ Finset.range (n * n)) \
        (B ×ˢ {n * n - 1})).card := by
      refine Finset.card_le_card_of_injOn (fun u => (edg n es u, slot u)) ?_ ?_
      · intro u hu
        obtain ⟨-, -, hl1, hl2, hj⟩ := hPt hu
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_product,
          Finset.mem_range, Finset.mem_singleton]
        by_cases hB : edg n es u ∈ B
        · have := hbad hu hB
          simp only [slot, hB, ite_true]
          omega
        · simp only [slot, hB, ite_false, false_and, not_false_eq_true, and_true]
          omega
      · intro u hu u' hu' he
        simp only [Prod.mk.injEq] at he
        obtain ⟨he1, he2⟩ := he
        obtain ⟨huS, hun, hl1, hl2, hj⟩ := hPt hu
        obtain ⟨huS', hun', hl1', hl2', hj'⟩ := hPt hu'
        have hl : lay n es u = lay n es u' := by
          by_contra hne
          have hstep (a b : ℕ) (ha : a ∈ Pt) (hb : b ∈ Pt) (hea : edg n es a = edg n es b)
              (hsl : slot a = slot b) (hlt : lay n es a < lay n es b) : False := by
            have hab := lay_lt_of (hPt ha).2.1 (hPt hb).2.1 hea hlt
            have hnext : lay n es b = lay n es a + 1 := by
              by_cases hB : edg n es a ∈ B
              · have := hbad ha hB
                have := hbad hb (hea ▸ hB)
                simp only [slot, hB, hea ▸ hB, ite_true] at hsl
                omega
              · have hB' : edg n es b ∉ B := hea ▸ hB
                simp only [slot, hB, hB', ite_false] at hsl
                have := (hPt ha).2.2.1
                omega
            exact hind b (hPt hb).1 a (hPt ha).1 hab ((hadj_iff hab (hS b (hPt hb).1)).mpr
              (Or.inr (Or.inr ⟨(hPt ha).2.2.1, hnext, hea.symm⟩)))
          rcases lt_or_gt_of_ne hne with h | h
          · exact hstep u u' hu hu' he1 he2 h
          · exact hstep u' u hu' hu he1.symm he2.symm h
        rw [← eq_mk (es := es) hun, ← eq_mk (es := es) hun', hl, he1]
    have h5 : (B ×ˢ ({n * n - 1} : Finset ℕ)) ⊆ Finset.range es.length ×ˢ Finset.range (n * n) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hp ⊢
      exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hp.1).1, by omega⟩
    rw [Finset.card_sdiff_of_subset h5, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range, Finset.card_singleton, Nat.mul_one] at h4
    have h6 := Finset.card_le_card h5
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_singleton, Nat.mul_one] at h6
    rw [Nat.mul_comm (n * n)]
    omega

end Count

/-! ### The reduction in polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyScan)
open Cslib.Complexity.PolynomialEncoding.FrameMap (marksStep frameMarks frameMarks_frames)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- A natural number computed from a bit string in binary in polynomial time. -/
private def PolyNat (f : List Bool → ℕ) : Prop := IsPolyTime fun s => encodeNat (f s)

private theorem PolyNat.add {f g : List Bool → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun s => f s + g s := by
  simpa [PolyNat, decode_encodeNat] using polyEncodeAdd hf hg

private theorem PolyNat.mul {f g : List Bool → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun s => f s * g s := by
  simpa [PolyNat, decode_encodeNat] using polyEncodeMul hf hg

private theorem PolyNat.const (c : ℕ) : PolyNat fun _ => c := polyConst _

private theorem PolyNat.comp {f : List Bool → ℕ} {g : List Bool → List Bool} (hg : IsPolyTime g)
    (hf : PolyNat f) : PolyNat fun s => f (g s) := hg.comp hf

private theorem PolyNat.ofCount {f : List Bool → ℕ} (hf : PolyCount f) : PolyNat f := by
  simpa [PolyNat] using hf.binary

private theorem PolyNat.decode {a : List Bool → List Bool} (ha : IsPolyTime a) :
    PolyNat fun s => decodeNat (a s) :=
  polyEncodeAdd ha (polyConst [])

private theorem PolyNat.sub {f g : List Bool → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun s => f s - g s := by
  obtain ⟨F, hF, hFe⟩ := BinaryNatArith.natSub_raw
  have h := (polyPack hf hg).comp hF
  have he : (fun s => encodeNat (f s - g s)) =
      F ∘ fun s => delimit (encodeNat (f s)) ++ encodeNat (g s) :=
    funext fun s => (hFe (f s, g s)).symm
  unfold PolyNat
  rw [he]
  exact h

private theorem PolyNat.lt {f g : List Bool → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    IsPolyTime fun s => decide (f s < g s) := by
  simpa [decode_encodeNat] using polyNatLt hf hg

private theorem PolyNat.eq {f g : List Bool → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    IsPolyTime fun s => decide (f s = g s) := by
  simpa [decode_encodeNat] using polyNatEq hf hg

private theorem PolyNat.le {f g : List Bool → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    IsPolyTime fun s => decide (f s ≤ g s) := by
  have he : (fun s => decide (f s ≤ g s)) = fun s => !decide (g s < f s) := by
    funext s
    rw [← decide_not]
    exact decide_eq_decide.mpr not_lt.symm
  rw [he]
  exact polyNotB (PolyNat.lt hg hf)

/-- The edge-list form of the complemented CLIQUE instance. -/
private def wOf (y : List Bool) : List Bool := cliqueToDensest (flipKG y)
/-- The encoded edge list of the complement. -/
private def eOf (y : List Bool) : List Bool := firstFrame (afterFrame (wOf y))
/-- The vertex count `ν`, with the added isolated vertex. -/
private def nuOf (y : List Bool) : ℕ := decodeNat (firstFrame (wOf y)) + 1
/-- The number `m` of edges of the complement. -/
private def mOf (y : List Bool) : ℕ := (frameMarks (eOf y)).length
/-- The clique size `k`. -/
private def kOf (y : List Bool) : ℕ := decodeNat (firstFrame (afterFrame (afterFrame (wOf y))))
/-- The vertex count `ν + 2sm` of the output. -/
private def NOf (y : List Bool) : ℕ := nuOf y + 2 * (nuOf y * nuOf y) * mOf y
/-- The first vertex `ν + (2s - 1) m` of the last layer. -/
private def BOf (y : List Bool) : ℕ := nuOf y + (2 * (nuOf y * nuOf y) - 1) * mOf y
/-- The threshold `k + 1 + sm` of the output. -/
private def KOf (y : List Bool) : ℕ := kOf y + 1 + nuOf y * nuOf y * mOf y
/-- A bound on the vertex count, in unary. -/
private def LOf (y : List Bool) : ℕ := 3 * (y.length * y.length * y.length)

/-- Whether the pair `v < u` is an edge of the output. -/
private def keepB (y : List Bool) (u v : ℕ) : Bool :=
  decide (u < NOf y) &&
    !((decide (v < nuOf y) && decide (nuOf y ≤ u) && decide (u < nuOf y + mOf y) &&
        decide (v = decodeNat (firstFrame (frameAt (encodeNat (u - nuOf y)) (eOf y))))) ||
      (decide (v < nuOf y) && decide (BOf y ≤ u) &&
        decide (v = decodeNat (afterFrame (frameAt (encodeNat (u - BOf y)) (eOf y))))) ||
      (decide (nuOf y ≤ v) && decide (u = v + mOf y)))

/-- The encoded edge `(u, v)` if it is kept, and nothing otherwise. -/
private def pairOut (y : List Bool) (u v : ℕ) : List Bool :=
  if keepB y u v then delimit (delimit (encodeNat u) ++ encodeNat v) else []

/-- The encoded edge list of the output. -/
private def edgesOut (y : List Bool) : List Bool :=
  (List.range (LOf y)).flatMap fun u => (List.range u).flatMap (pairOut y u)

/-- The reduction from Karp's CLIQUE instances. -/
private def reduce (y : List Bool) : List Bool :=
  if (wOf y).isEmpty then [] else
    delimit (encodeNat (NOf y)) ++ (delimit (edgesOut y) ++ encodeNat (KOf y))

private theorem polyW : IsPolyTime wOf := isPolyTime_flipKG.comp isPolyTime_cliqueToDensest
private theorem polyE : IsPolyTime eOf := (polyW.comp polyAfterFrame).comp polyFirstFrame
private theorem polyNu : PolyNat nuOf :=
  (PolyNat.decode (polyW.comp polyFirstFrame)).add (PolyNat.const 1)
private theorem polyM : PolyNat mOf :=
  PolyNat.ofCount (PolyCount.length (polyE.comp (polyScan marksStep (fun _ => []) false)))
private theorem polyK : PolyNat kOf :=
  PolyNat.decode (((polyW.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)
private theorem polyNN : PolyNat NOf :=
  polyNu.add (((PolyNat.const 2).mul (polyNu.mul polyNu)).mul polyM)
private theorem polyBB : PolyNat BOf :=
  polyNu.add ((((PolyNat.const 2).mul (polyNu.mul polyNu)).sub (PolyNat.const 1)).mul polyM)
private theorem polyKK : PolyNat KOf :=
  (polyK.add (PolyNat.const 1)).add ((polyNu.mul polyNu).mul polyM)

private theorem polyPair : IsPolyTime fun t =>
    pairOut (afterFrame (afterFrame t)) (firstFrame (afterFrame t)).length
      (firstFrame t).length := by
  have hY : IsPolyTime fun t : List Bool => afterFrame (afterFrame t) :=
    polyAfterFrame.comp polyAfterFrame
  have hU : PolyNat fun t => (firstFrame (afterFrame t)).length :=
    PolyNat.ofCount (PolyCount.length (polyAfterFrame.comp polyFirstFrame))
  have hV : PolyNat fun t => (firstFrame t).length :=
    PolyNat.ofCount (PolyCount.length polyFirstFrame)
  have hnu := polyNu.comp hY
  have hm := polyM.comp hY
  have hN := polyNN.comp hY
  have hB := polyBB.comp hY
  have hE := hY.comp polyE
  have hA := PolyNat.decode ((polyFrameAt (hU.sub hnu) hE).comp polyFirstFrame)
  have hC := PolyNat.decode ((polyFrameAt (hU.sub hB) hE).comp polyAfterFrame)
  have hkeep : IsPolyTime fun t => keepB (afterFrame (afterFrame t))
      (firstFrame (afterFrame t)).length (firstFrame t).length :=
    combine Bool.and (hU.lt hN) (polyNotB (combine Bool.or (combine Bool.or
      (combine Bool.and (combine Bool.and (combine Bool.and (hV.lt hnu) (hnu.le hU))
        (hU.lt (hnu.add hm))) (hV.eq hA))
      (combine Bool.and (combine Bool.and (hV.lt hnu) (hB.le hU)) (hV.eq hC)))
      (combine Bool.and (hnu.le hV) (hU.eq (hV.add hm)))))
  exact polyIte hkeep ((polyPack hU hV).comp polyDelimit) (polyConst [])

private theorem polyEdgesOut : IsPolyTime edgesOut := by
  have hid : IsPolyTime (fun s : List Bool => s) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  have hl : PolyCount fun y : List Bool => y.length := PolyCount.length hid
  have hL : PolyCount LOf := (PolyCount.const 3).mul ((hl.mul hl).mul hl)
  have hin := polyFlatMapRange (n := fun s => (firstFrame s).length)
    (f := fun s v => pairOut (afterFrame s) (firstFrame s).length v)
    (PolyCount.length polyFirstFrame) polyPair
  exact polyFlatMapRange hL hin

private theorem polyReduce : IsPolyTime reduce :=
  polyIte (polyW.comp polyIsEmpty) (polyConst []) (polyPack polyNN (polyPack polyEdgesOut polyKK))

/-! ### Correctness -/

/-- The complemented edge list of a pair-bit graph. -/
private abbrev cE (n : ℕ) (b : List Bool) : List (ℕ × ℕ) := edgesOfBits n (b.map not)

private theorem wOf_valid {k n : ℕ} {b : List Bool} (hb : b.length = (pairs n).length) :
    wOf (encodeKG k n b) = bitEncode (n, cE n b, k, k.choose 2) := by
  simp [wOf, flipKG, cliqueToDensest, hb]

private theorem fields_valid {k n : ℕ} {b : List Bool} (hb : b.length = (pairs n).length) :
    eOf (encodeKG k n b) = bitEncode (cE n b) ∧ nuOf (encodeKG k n b) = n + 1 ∧
      mOf (encodeKG k n b) = (cE n b).length ∧ kOf (encodeKG k n b) = k := by
  have hw := wOf_valid (k := k) hb
  have he : eOf (encodeKG k n b) = bitEncode (cE n b) := by
    rw [eOf, hw]
    change firstFrame (afterFrame (delimit (encodeNat n) ++ (delimit (bitEncode (cE n b)) ++
      (delimit (encodeNat k) ++ encodeNat (k.choose 2))))) = _
    simp
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [nuOf, hw]
    change decodeNat (firstFrame (delimit (encodeNat n) ++ _)) + 1 = _
    simp
  · rw [mOf, he]
    change (frameMarks (((cE n b).map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  · rw [kOf, hw]
    change decodeNat (firstFrame (afterFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode (cE n b)) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))))))) = _
    simp

private theorem frameAt_encode (j : ℕ) (l : List (ℕ × ℕ)) :
    decodeNat (firstFrame (frameAt (encodeNat j) (bitEncode l))) = (l.getD j (0, 0)).1 ∧
      decodeNat (afterFrame (frameAt (encodeNat j) (bitEncode l))) = (l.getD j (0, 0)).2 := by
  have h : frameAt (encodeNat j) (bitEncode l) = (l.map bitEncode).getD j [] := by
    change frameAt (encodeNat j) ((l.map bitEncode).map delimit).flatten = _
    simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [h]
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
      List.getElem_map]
    change decodeNat (firstFrame (delimit (encodeNat _) ++ encodeNat _)) = _ ∧
      decodeNat (afterFrame (delimit (encodeNat _) ++ encodeNat _)) = _
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl⟩

private theorem keepB_valid {k n : ℕ} {b : List Bool} (hb : b.length = (pairs n).length) (u v : ℕ) :
    keepB (encodeKG k n b) u v = decide (u < (n + 1) + 2 * ((n + 1) * (n + 1)) * (cE n b).length ∧
      ¬ hadj (n + 1) (cE n b) u v) := by
  obtain ⟨he, hnu, hm, -⟩ := fields_valid (k := k) hb
  rw [Bool.eq_iff_iff]
  simp only [keepB, NOf, BOf, he, hnu, hm, (frameAt_encode _ _).1, (frameAt_encode _ _).2, hadj,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not, not_or, not_and, Bool.and_eq_false_iff]
  tauto

/-- The edges of the complement of the subdivision, larger endpoint first. -/
private def instEdges (ν : ℕ) (es : List (ℕ × ℕ)) (L : ℕ) : List (ℕ × ℕ) :=
  ((List.range L).flatMap fun u => (List.range u).map (Prod.mk u)).filter
    fun e => decide (e.1 < ν + 2 * (ν * ν) * es.length ∧ ¬ hadj ν es e.1 e.2)

private theorem flatMap_filter_map (l : List ℕ) (g : ℕ → ℕ × ℕ) (p : ℕ × ℕ → Bool)
    (F : ℕ × ℕ → List Bool) :
    ((l.map g).filter p).flatMap F = l.flatMap fun v => if p (g v) then F (g v) else [] := by
  induction l <;> grind

private theorem mem_instEdges {ν : ℕ} {es : List (ℕ × ℕ)} {L : ℕ}
    (hL : ν + 2 * (ν * ν) * es.length ≤ L) {a b : ℕ} :
    (a, b) ∈ instEdges ν es L ↔
      b < a ∧ a < ν + 2 * (ν * ν) * es.length ∧ ¬ hadj ν es a b := by
  simp only [instEdges, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, -, v, hv, rfl, rfl⟩, h1, h2⟩
    exact ⟨hv, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨a, by omega, b, h0, rfl, rfl⟩, h1, h2⟩

private theorem nodup_instEdges (ν : ℕ) (es : List (ℕ × ℕ)) (L : ℕ) : (instEdges ν es L).Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun u _ =>
    List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2, ?_⟩)
  refine (List.pairwise_lt_range (n := L)).imp fun {a c} hac => List.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨_, _, he⟩ := List.mem_map.mp hq
  exact absurd (congrArg Prod.fst he) (Nat.ne_of_gt hac)

/-- The list that `edgesOut` encodes. -/
private def edgesList (y : List Bool) : List (ℕ × ℕ) :=
  ((List.range (LOf y)).flatMap fun u => (List.range u).map (Prod.mk u)).filter
    fun e => keepB y e.1 e.2

private theorem edgesOut_eq (y : List Bool) : edgesOut y = bitEncode (edgesList y) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, edgesList, List.filter_flatMap,
    List.flatMap_assoc]
  unfold edgesOut
  refine List.flatMap_congr fun u _ => ?_
  rw [flatMap_filter_map]
  rfl

private theorem reduce_eq {y : List Bool} (hw : (wOf y).isEmpty = false) :
    reduce y = bitEncode (NOf y, edgesList y, KOf y) := by
  rw [reduce, hw, edgesOut_eq]
  rfl

private theorem wOf_ne {k n : ℕ} {b : List Bool} (hb : b.length = (pairs n).length) :
    (wOf (encodeKG k n b)).isEmpty = false := by
  rw [wOf_valid hb]
  change (delimit (encodeNat n) ++ _).isEmpty = false
  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_append, length_delimit]
  omega

private theorem edgesList_valid {k n : ℕ} {b : List Bool} (hb : b.length = (pairs n).length) :
    edgesList (encodeKG k n b) = instEdges (n + 1) (cE n b) (LOf (encodeKG k n b)) := by
  unfold edgesList instEdges
  exact List.filter_congr fun e _ => keepB_valid hb e.1 e.2

private theorem reduce_valid {k n : ℕ} {b : List Bool} (hb : b.length = (pairs n).length) :
    reduce (encodeKG k n b) = bitEncode ((n + 1) + 2 * ((n + 1) * (n + 1)) * (cE n b).length,
      instEdges (n + 1) (cE n b) (LOf (encodeKG k n b)),
      k + 1 + (n + 1) * (n + 1) * (cE n b).length) := by
  obtain ⟨-, hnu, hm, hk⟩ := fields_valid (k := k) hb
  rw [reduce_eq (wOf_ne hb), edgesList_valid hb]
  simp only [NOf, KOf, hnu, hm, hk]

private theorem mem_cE_iff {n : ℕ} {b : List Bool} (hb : b.length = (pairs n).length) {u v : ℕ}
    (huv : u < v) (hv : v < n) : (u, v) ∈ cE n b ↔ adjBits n b u v = false := by
  rw [mem_edges (by simpa using hb) huv hv, adjBits_map_not hb huv.ne (by omega) hv]
  simp

private theorem clique_iff {N : ℕ} {G : SimpleGraph (Fin N)} {P : ℕ → ℕ → Prop}
    (hG : ∀ u v : Fin N, v < u → (G.Adj u v ↔ ¬ P u v)) (K : ℕ) :
    (∃ S : Finset (Fin N), K ≤ S.card ∧ G.IsClique (S : Set (Fin N))) ↔
      ∃ S : Finset ℕ, (∀ u ∈ S, u < N) ∧ K ≤ S.card ∧ ∀ u ∈ S, ∀ v ∈ S, v < u → ¬ P u v := by
  constructor
  · rintro ⟨S, hK, hS⟩
    refine ⟨S.map Fin.valEmbedding, fun u hu => ?_, by rwa [Finset.card_map], ?_⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
      exact a.isLt
    · intro u hu v hv hvu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hv
      exact (hG a c hvu).mp (hS ha hc (Fin.ne_of_gt hvu))
  · rintro ⟨S, hS, hK, hP⟩
    refine ⟨S.attach.map ⟨fun x => ⟨x.1, hS x.1 x.2⟩, fun x x' h => Subtype.ext
      (congrArg Fin.val h)⟩, by rwa [Finset.card_map, Finset.card_attach], ?_⟩
    intro a ha c hc hne
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and] at ha hc
    obtain ⟨⟨u, hu⟩, rfl⟩ := ha
    obtain ⟨⟨v, hv⟩, rfl⟩ := hc
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((hG _ _ h).mpr (hP v hv u hu h)).symm
    · exact (hG _ _ h).mpr (hP u hu v hv h)

private theorem main_valid {k n : ℕ} {b : List Bool} (hb : b.length = (pairs n).length) :
    cliqueDec (encodeKG k n b) = cliqueUnitThreeCircularTrackDec (reduce (encodeKG k n b)) := by
  have hEinc : ∀ e ∈ cE n b, e.1 < e.2 ∧ e.2 < n := fun e he => edge_increasing he
  have hes : ∀ e ∈ cE n b, e.1 < n + 1 ∧ e.2 < n + 1 := fun e he => by
    have := hEinc e he; omega
  have hnd : (cE n b).Nodup := (pairs_nodup n).sublist (edges_sublist n _)
  have hm : (cE n b).length ≤ b.length := by
    rw [hb]; exact (edges_sublist n _).length_le
  have hL : (n + 1) + 2 * ((n + 1) * (n + 1)) * (cE n b).length ≤ LOf (encodeKG k n b) := by
    have hy : n + 1 ≤ (encodeKG k n b).length ∧ b.length ≤ (encodeKG k n b).length := by
      simp only [encodeKG, List.length_append, List.length_replicate, List.length_cons]; omega
    simp only [LOf]
    generalize (encodeKG k n b).length = Y at hy ⊢
    have h1 : (n + 1) * (n + 1) ≤ Y * Y := Nat.mul_le_mul hy.1 hy.1
    have h2 : (n + 1) * (n + 1) * (cE n b).length ≤ Y * Y * Y :=
      Nat.mul_le_mul h1 (hm.trans hy.2)
    have h3 : Y ≤ Y * Y * Y := by
      rcases Nat.eq_zero_or_pos Y with h | h
      · rw [h]
      · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos h h)
    rw [Nat.mul_assoc 2]
    omega
  have hmem {a c : ℕ} : (a, c) ∈ instEdges (n + 1) (cE n b) (LOf (encodeKG k n b)) ↔
      c < a ∧ a < (n + 1) + 2 * ((n + 1) * (n + 1)) * (cE n b).length ∧
        ¬ hadj (n + 1) (cE n b) a c := mem_instEdges hL
  have hadjG : ∀ u v : Fin ((n + 1) + 2 * ((n + 1) * (n + 1)) * (cE n b).length), v < u →
      ((edgeGraph _ (instEdges (n + 1) (cE n b) (LOf (encodeKG k n b)))).Adj u v ↔
        ¬ hadj (n + 1) (cE n b) u v) := by
    intro u v hvu
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact (hmem.mp h).2.2
      · exact absurd (hmem.mp h).1 (not_lt.mpr (le_of_lt hvu))
    · intro h
      exact ⟨Fin.ne_of_gt hvu, Or.inl (hmem.mpr ⟨hvu, u.isLt, h⟩)⟩
  rw [reduce_valid hb]
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [cliqueUnitThreeCircularTrackDec, bitDecode_bitEncode, decide_eq_true_eq]
  simp only [WellFormed, CliqueUnitThreeTrackFeasible, Graph]
  rw [clique_iff hadjG, exists_natClique_iff]
  have hwf : (instEdges (n + 1) (cE n b) (LOf (encodeKG k n b))).Nodup ∧
      ∀ e ∈ instEdges (n + 1) (cE n b) (LOf (encodeKG k n b)),
        e.1 < (n + 1) + 2 * ((n + 1) * (n + 1)) * (cE n b).length ∧
        e.2 < (n + 1) + 2 * ((n + 1) * (n + 1)) * (cE n b).length ∧ e.1 ≠ e.2 ∧
        (e.2, e.1) ∉ instEdges (n + 1) (cE n b) (LOf (encodeKG k n b)) := by
    refine ⟨nodup_instEdges _ _ _, fun ⟨a, c⟩ he => ?_⟩
    obtain ⟨h1, h2, -⟩ := hmem.mp he
    exact ⟨h2, by omega, by omega, fun h => by have := (hmem.mp h).1; omega⟩
  have hreal := realize (n := n + 1) (es := cE n b) (by omega) hes hnd _ hadjG
  constructor
  · rintro ⟨S, hSn, hSk, hS⟩
    have hT : ∀ x ∈ insert n S, x < n + 1 := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · have := hSn x hx; omega
    have hind : ∀ x ∈ insert n S, ∀ y ∈ insert n S, (x, y) ∉ cE n b := by
      intro x hx y hy hxy
      obtain ⟨hlt, hyn⟩ := hEinc _ hxy
      have hx' : x ∈ S := (Finset.mem_insert.mp hx).resolve_left (by omega)
      have hy' : y ∈ S := (Finset.mem_insert.mp hy).resolve_left (by omega)
      have := (mem_cE_iff hb hlt hyn).mp hxy
      rw [hS x hx' y hy' hlt] at this
      exact Bool.noConfusion this
    obtain ⟨S', hS'N, hS'c, hS'i⟩ := indep_lift (by omega) hT hind
    have hkn : k ≤ n := by
      rw [← hSk]
      exact (Finset.card_le_card (fun x hx => Finset.mem_range.mpr (hSn x hx))).trans
        (Finset.card_range n).le
    refine ⟨⟨hwf, hreal, by omega, ?_⟩, S', hS'N, ?_, hS'i⟩
    · rw [Nat.mul_assoc 2]; omega
    · rw [hS'c, Finset.card_insert_of_notMem (fun h => by have := hSn n h; omega), hSk]
  · rintro ⟨-, S, hSN, hSK, hSi⟩
    obtain ⟨T, hTn, hTi, hTc⟩ := indep_drop (by omega) hes hSN hSi
    have hT' : k ≤ (T.erase n).card := by
      have := Finset.pred_card_le_card_erase (s := T) (a := n)
      omega
    obtain ⟨T'', hT''s, hT''c⟩ := Finset.exists_subset_card_eq hT'
    refine ⟨T'', fun x hx => ?_, hT''c, fun u hu v hv huv => ?_⟩
    · have hx' := Finset.mem_erase.mp (hT''s hx)
      have := hTn x hx'.2
      omega
    · have hu' := Finset.mem_erase.mp (hT''s hu)
      have hv' := Finset.mem_erase.mp (hT''s hv)
      have hvn : v < n := by have := hTn v hv'.2; omega
      by_contra hc
      have hf : adjBits n b u v = false := by simpa using hc
      exact hTi u hu'.2 v hv'.2 ((mem_cE_iff hb huv hvn).mpr hf)

private theorem reduce_correct (y : List Bool) :
    cliqueDec y = cliqueUnitThreeCircularTrackDec (reduce y) := by
  cases hy : decodeKG y with
  | none =>
    rw [cliqueDec, kgDec_of_decodeKG_eq_none hy]
    have h0 : ([] : List Bool).length = (pairs 0).length := rfl
    have hw : wOf y = wOf (encodeKG 1 0 []) := by
      simp only [wOf, flipKG, hy, decodeKG_encodeKG, List.map_nil, noKG]
    obtain ⟨-, hnu, hm, hk⟩ := fields_valid (k := 1) h0
    have hnu' : nuOf y = 1 := by rw [nuOf, hw, ← nuOf, hnu]
    have hm' : mOf y = 0 := by
      rw [mOf, eOf, hw, ← eOf, ← mOf, hm]
      rfl
    have hk' : kOf y = 1 := by rw [kOf, hw, ← kOf, hk]
    have hne : (wOf y).isEmpty = false := by rw [hw]; exact wOf_ne h0
    rw [reduce_eq hne]
    simp only [cliqueUnitThreeCircularTrackDec, bitDecode_bitEncode, NOf, KOf, hnu', hm', hk']
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨⟨-, -, -, h⟩, -⟩
    simp at h
  | some t =>
    obtain ⟨k, n, b⟩ := t
    obtain rfl := decodeKG_eq_some_iff.mp hy
    by_cases hb : b.length = (pairs n).length
    · exact main_valid hb
    · have hw : wOf (encodeKG k n b) = [] := by
        simp [wOf, flipKG, cliqueToDensest, hb]
      have h1 : cliqueDec (encodeKG k n b) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [cliqueDec, kgDec_encodeKG_eq_true] at h
        exact hb h.1
      rw [h1, reduce, hw]
      rfl

/-- **SAT reduces to CLIQUE on unit 3-circular track graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: ISGCI, class gc_1089; Francis, Gonçalves and Ochem (2015),
Theorem 10; Garey and Johnson (1979), [GT19]. -/
public theorem satDec_polyManyOneRed_cliqueUnitThreeCircularTrack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueUnitThreeCircularTrackDec :=
  ⟨reduce ∘ reduceClique, isPolyTime_reduceClique.comp polyReduce, fun x => by
    rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduce_correct]⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack
