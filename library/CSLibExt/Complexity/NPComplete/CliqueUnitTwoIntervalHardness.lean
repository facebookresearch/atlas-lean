/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueUnitTwoIntervalDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Tactic

/-!
# SAT reduces to CLIQUE on unit 2-interval graphs

`satDec_polyManyOneRed_cliqueUnitTwoInterval` composes Karp's reductions from SAT to CLIQUE and
from CLIQUE to INDEPENDENT SET with a polynomial-time reduction from INDEPENDENT SET to CLIQUE on
unit 2-interval graphs. An instance `(G, k)` with `m` edges goes to the complement of the graph
obtained from `G` by replacing each edge `(u, w)`, `u < w`, with a path `u, a, c, d, b, w` through
four new vertices, with bound `k + 2 m`: a set is a clique of the complement exactly when it is
independent in the subdivided graph, and the four new vertices of each path raise the
independence number by exactly two.

The complement is a unit 2-interval graph by an explicit layout, derived here. Each vertex gets two
closed unit intervals whose left endpoints are `z + v / (n + 3)`, with an integer zone `z` and a
value `v ∈ [0, n + 2]`. Two such left endpoints are at distance at most one exactly when they
share a zone, or their zones are adjacent and the value of the right one is at most the value of
the left one. The zones are `(-2, 0)` for the original vertices and `(-1, 2)`, `(-2, 1)`, `(0, 2)`,
`(-1, 1)` for `a`, `c`, `d`, `b`; the values order the edges lexicographically.

Source for the underlying NP-hardness result:
M. C. Francis, D. Gonçalves and P. Ochem, "The maximum clique problem in multiple interval
graphs", Algorithmica 71 (2015), 812-836, doi:10.1007/s00453-013-9828-6, Section 5 (Theorem 10
of arXiv:1201.0043v2: MAXIMUM CLIQUE is NP-complete for unit 2-interval graphs);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval

open MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition
  (IsUnitTwoIntervalGraph)

/-! ### Closed unit intervals -/

private theorem icc_inter_nonempty_iff (a b : ℝ) :
    (Set.Icc a (a + 1) ∩ Set.Icc b (b + 1)).Nonempty ↔ |a - b| ≤ 1 := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rw [abs_le]; constructor <;> linarith
  · intro h
    rw [abs_le] at h
    rcases le_total a b with hab | hab
    · exact ⟨b, ⟨hab, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    · exact ⟨a, ⟨le_rfl, by linarith⟩, ⟨hab, by linarith⟩⟩

private theorem union_inter_nonempty_iff (l l' : Fin 2 → ℝ) :
    ((⋃ j, Set.Icc (l j) (l j + 1)) ∩ (⋃ j, Set.Icc (l' j) (l' j + 1))).Nonempty ↔
      ∃ i j, |l i - l' j| ≤ 1 := by
  simp only [Set.iUnion_inter, Set.inter_iUnion, Set.nonempty_iUnion, icc_inter_nonempty_iff]
  exact exists_comm

/-- Points `z + S * v` with integer zones `z` and values `v ∈ [0, V]`, `S * V < 1`: two such
points are at distance at most one exactly when they share a zone, or their zones are adjacent
and the value of the right one is at most the value of the left one. -/
private theorem zone_meet {S V v v' : ℝ} {z z' : ℤ} (hS : 0 < S) (hSV : S * V < 1)
    (hv : 0 ≤ v) (hvV : v ≤ V) (hv' : 0 ≤ v') (hv'V : v' ≤ V) :
    |((z : ℝ) + S * v) - ((z' : ℝ) + S * v')| ≤ 1 ↔
      z = z' ∨ (z' = z + 1 ∧ v' ≤ v) ∨ (z = z' + 1 ∧ v ≤ v') := by
  have h1 : S * v ≤ S * V := mul_le_mul_of_nonneg_left hvV hS.le
  have h2 : S * v' ≤ S * V := mul_le_mul_of_nonneg_left hv'V hS.le
  have h3 : 0 ≤ S * v := mul_nonneg hS.le hv
  have h4 : 0 ≤ S * v' := mul_nonneg hS.le hv'
  rw [abs_le]
  constructor
  · rintro ⟨hl, hr⟩
    rcases lt_trichotomy z z' with h | h | h
    · have hz : z' = z + 1 := by
        have : ((z' - z : ℤ) : ℝ) < 2 := by push_cast; linarith
        have : z' - z < 2 := by exact_mod_cast this
        omega
      have hz' : (z' : ℝ) = z + 1 := by exact_mod_cast hz
      exact Or.inr (Or.inl ⟨hz, le_of_mul_le_mul_left (by linarith) hS⟩)
    · exact Or.inl h
    · have hz : z = z' + 1 := by
        have : ((z - z' : ℤ) : ℝ) < 2 := by push_cast; linarith
        have : z - z' < 2 := by exact_mod_cast this
        omega
      have hz' : (z : ℝ) = z' + 1 := by exact_mod_cast hz
      exact Or.inr (Or.inr ⟨hz, le_of_mul_le_mul_left (by linarith) hS⟩)
  · rintro (h | ⟨h, hvv⟩ | ⟨h, hvv⟩)
    · subst h; constructor <;> linarith
    · have hz' : (z' : ℝ) = z + 1 := by exact_mod_cast h
      have : S * v' ≤ S * v := mul_le_mul_of_nonneg_left hvv hS.le
      constructor <;> linarith
    · have hz' : (z : ℝ) = z' + 1 := by exact_mod_cast h
      have : S * v ≤ S * v' := mul_le_mul_of_nonneg_left hvv hS.le
      constructor <;> linarith

/-! ### Values of the points -/

section Values

variable (n : ℕ)

/-- The rank of an edge `(u, w)`, used to order the edges lexicographically. -/
private def rank (e : ℕ × ℕ) : ℕ := e.1 * n + e.2

/-- The values (before scaling) of the two points of each vertex kind. -/
private noncomputable def valA1 (e : ℕ × ℕ) : ℝ := e.1 + 1 / 4 + e.2 / (8 * n)
private noncomputable def valA2 (e : ℕ × ℕ) : ℝ := n + 2 - rank n e / (n : ℝ) ^ 2
private noncomputable def valC1 (e : ℕ × ℕ) : ℝ := valA1 n e - 1 / (16 * n)
private noncomputable def valC2 (e : ℕ × ℕ) : ℝ := valA2 n e - 1 / (2 * (n : ℝ) ^ 2)
private noncomputable def valD1 (e : ℕ × ℕ) : ℝ := valC2 n e - 1 / (4 * (n : ℝ) ^ 2)
private noncomputable def valD2 (e : ℕ × ℕ) : ℝ := valC2 n e + 1 / (4 * (n : ℝ) ^ 2)
private noncomputable def valB1 (e : ℕ × ℕ) : ℝ := e.2 + 1 / 4
private noncomputable def valB2 (e : ℕ × ℕ) : ℝ := valC2 n e + 1 / (8 * (n : ℝ) ^ 2)

variable {n}

private theorem rank_lt {e : ℕ × ℕ} (h1 : e.1 < n) (h2 : e.2 < n) : rank n e < n ^ 2 := by
  unfold rank; nlinarith

private theorem rank_lt_iff {e f : ℕ × ℕ} (he : e.2 < n) (hf : f.2 < n) :
    rank n e < rank n f ↔ e.1 < f.1 ∨ (e.1 = f.1 ∧ e.2 < f.2) := by
  unfold rank
  constructor
  · intro h
    rcases lt_trichotomy e.1 f.1 with h' | h' | h'
    · exact Or.inl h'
    · rw [h'] at h; exact Or.inr ⟨h', by omega⟩
    · exfalso
      have : f.1 * n + n ≤ e.1 * n := by nlinarith
      omega
  · rintro (h | ⟨h, h'⟩)
    · have : e.1 * n + n ≤ f.1 * n := by nlinarith
      omega
    · rw [h]; omega

private theorem rank_inj {e f : ℕ × ℕ} (he : e.2 < n) (hf : f.2 < n) (h : rank n e = rank n f) :
    e = f := by
  have h3 : e.1 = f.1 := by
    rcases lt_trichotomy e.1 f.1 with h' | h' | h'
    · have := (rank_lt_iff he hf).mpr (Or.inl h'); omega
    · exact h'
    · have := (rank_lt_iff hf he).mpr (Or.inl h'); omega
  have h4 : e.2 = f.2 := by
    rcases lt_trichotomy e.2 f.2 with h' | h' | h'
    · have := (rank_lt_iff he hf).mpr (Or.inr ⟨h3, h'⟩); omega
    · exact h'
    · have := (rank_lt_iff hf he).mpr (Or.inr ⟨h3.symm, h'⟩); omega
  exact Prod.ext h3 h4

private theorem frac_w {w : ℕ} (hn : 0 < n) (hw : w < n) :
    0 ≤ (w : ℝ) / (8 * n) ∧ (w : ℝ) / (8 * n) < 1 / 8 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw' : (w : ℝ) < n := by exact_mod_cast hw
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private theorem frac_rank {e : ℕ × ℕ} (hn : 0 < n) (h1 : e.1 < n) (h2 : e.2 < n) :
    0 ≤ (rank n e : ℝ) / (n : ℝ) ^ 2 ∧ (rank n e : ℝ) / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : ((rank n e : ℕ) : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
    have := rank_lt h1 h2; exact_mod_cast this
  refine ⟨by positivity, ?_⟩
  rw [← add_div, div_le_one (by positivity)]
  exact hr

/-- Comparing two scaled ranks: `(rank e + a) / n² ≤ (rank f + b) / n²` for offsets in
`[0, 1)`. -/
private theorem rank_div_le_iff {e f : ℕ × ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hb1 : b < 1) :
    ((rank n e : ℝ) + a) / (n : ℝ) ^ 2 ≤ ((rank n f : ℝ) + b) / (n : ℝ) ^ 2 ↔
      rank n e < rank n f ∨ (rank n e = rank n f ∧ a ≤ b) := by
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hn']
  constructor
  · intro h
    rcases lt_trichotomy (rank n e) (rank n f) with h' | h' | h'
    · exact Or.inl h'
    · refine Or.inr ⟨h', ?_⟩
      have : (rank n e : ℝ) = rank n f := by exact_mod_cast h'
      linarith
    · exfalso
      have : (rank n f : ℝ) + 1 ≤ rank n e := by exact_mod_cast h'
      linarith
  · rintro (h | ⟨h, hab⟩)
    · have : (rank n e : ℝ) + 1 ≤ rank n f := by exact_mod_cast h
      linarith
    · have : (rank n e : ℝ) = rank n f := by exact_mod_cast h
      linarith

end Values

/-! ### Comparisons of values -/

section Compare

variable {n : ℕ}

private theorem valA2_eq (e : ℕ × ℕ) : valA2 n e = n + 2 - ((rank n e : ℝ) + 0) / (n : ℝ) ^ 2 := by
  simp [valA2]

private theorem valC2_eq (hn : 0 < n) (e : ℕ × ℕ) :
    valC2 n e = n + 2 - ((rank n e : ℝ) + 1 / 2) / (n : ℝ) ^ 2 := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold valC2 valA2; field_simp; ring

private theorem valD1_eq (hn : 0 < n) (e : ℕ × ℕ) :
    valD1 n e = n + 2 - ((rank n e : ℝ) + 3 / 4) / (n : ℝ) ^ 2 := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold valD1 valC2 valA2; field_simp; ring

private theorem valD2_eq (hn : 0 < n) (e : ℕ × ℕ) :
    valD2 n e = n + 2 - ((rank n e : ℝ) + 1 / 4) / (n : ℝ) ^ 2 := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold valD2 valC2 valA2; field_simp; ring

private theorem valB2_eq (hn : 0 < n) (e : ℕ × ℕ) :
    valB2 n e = n + 2 - ((rank n e : ℝ) + 3 / 8) / (n : ℝ) ^ 2 := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold valB2 valC2 valA2; field_simp; ring

/-- Comparison of two values of the form `n + 2 - (rank + offset) / n²`. -/
private theorem high_le_iff (hn : 0 < n) {e f : ℕ × ℕ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hb1 : b < 1) (hab : ¬ b ≤ a) :
    (n : ℝ) + 2 - ((rank n e : ℝ) + a) / (n : ℝ) ^ 2 ≤
        n + 2 - ((rank n f : ℝ) + b) / (n : ℝ) ^ 2 ↔ rank n f < rank n e := by
  rw [sub_le_sub_iff_left, rank_div_le_iff hn hb hb1 ha ha1]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · exact absurd h hab
  · exact Or.inl

private theorem valA2_le_valC2 (hn : 0 < n) (e f : ℕ × ℕ) :
    valA2 n e ≤ valC2 n f ↔ rank n f < rank n e := by
  rw [valA2_eq, valC2_eq hn]; exact high_le_iff hn (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem valC2_le_valD1 (hn : 0 < n) (e f : ℕ × ℕ) :
    valC2 n e ≤ valD1 n f ↔ rank n f < rank n e := by
  rw [valC2_eq hn, valD1_eq hn]; exact high_le_iff hn (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem valD2_le_valC2 (hn : 0 < n) (e f : ℕ × ℕ) :
    valD2 n f ≤ valC2 n e ↔ rank n e < rank n f := by
  rw [valD2_eq hn, valC2_eq hn]; exact high_le_iff hn (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem valB2_le_valD1 (hn : 0 < n) (e f : ℕ × ℕ) :
    valB2 n f ≤ valD1 n e ↔ rank n e < rank n f := by
  rw [valB2_eq hn, valD1_eq hn]; exact high_le_iff hn (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem valD2_le_valB2 (hn : 0 < n) (e f : ℕ × ℕ) :
    valD2 n e ≤ valB2 n f ↔ rank n f < rank n e := by
  rw [valD2_eq hn, valB2_eq hn]; exact high_le_iff hn (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem valA1_le_valC1 (hn : 0 < n) {e f : ℕ × ℕ} (he : e.2 < n) (hf : f.2 < n) :
    valA1 n e ≤ valC1 n f ↔ rank n e < rank n f := by
  rw [rank_lt_iff he hf]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h8 : (0 : ℝ) < 8 * n := by positivity
  have key : valA1 n e ≤ valC1 n f ↔
      8 * (n : ℝ) * e.1 + e.2 + 1 / 2 ≤ 8 * n * f.1 + f.2 := by
    have hd : valC1 n f - valA1 n e =
        ((8 * n * f.1 + f.2) - (8 * (n : ℝ) * e.1 + e.2 + 1 / 2)) / (8 * n) := by
      unfold valC1 valA1; field_simp; ring
    rw [← sub_nonneg, hd, div_nonneg_iff, sub_nonneg]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h
      · exact absurd h (not_le.mpr h8)
    · intro h; exact Or.inl ⟨h, h8.le⟩
  rw [key]
  have he' : (e.2 : ℝ) < n := by exact_mod_cast he
  have hf' : (f.2 : ℝ) < n := by exact_mod_cast hf
  have he0 : (0 : ℝ) ≤ e.2 := by positivity
  have hf0 : (0 : ℝ) ≤ f.2 := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro h
    rcases lt_trichotomy e.1 f.1 with h' | h' | h'
    · exact Or.inl h'
    · refine Or.inr ⟨h', ?_⟩
      have h1 : (e.1 : ℝ) = f.1 := by exact_mod_cast h'
      rw [h1] at h
      have : (e.2 : ℝ) < f.2 := by linarith
      exact_mod_cast this
    · exfalso
      have h1 : (f.1 : ℝ) + 1 ≤ e.1 := by exact_mod_cast h'
      have := mul_le_mul_of_nonneg_left h1 h8.le
      linarith
  · rintro (h | ⟨h, h'⟩)
    · have h1 : (e.1 : ℝ) + 1 ≤ f.1 := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left h1 h8.le
      linarith
    · have h1 : (e.1 : ℝ) = f.1 := by exact_mod_cast h
      have h2 : (e.2 : ℝ) + 1 ≤ f.2 := by exact_mod_cast h'
      rw [h1]; linarith

private theorem valA1_le_iff (hn : 0 < n) {e : ℕ × ℕ} (he : e.2 < n) (r : ℕ) :
    valA1 n e ≤ r ↔ e.1 < r := by
  obtain ⟨h0, h1⟩ := frac_w hn he
  unfold valA1
  constructor
  · intro h
    by_contra h'
    have : (r : ℝ) ≤ e.1 := by exact_mod_cast not_lt.mp h'
    linarith
  · intro h
    have : (e.1 : ℝ) + 1 ≤ r := by exact_mod_cast h
    linarith

private theorem le_valA1_iff (hn : 0 < n) {e : ℕ × ℕ} (he : e.2 < n) (r : ℕ) :
    (r : ℝ) + 1 / 2 ≤ valA1 n e ↔ r < e.1 := by
  obtain ⟨h0, h1⟩ := frac_w hn he
  unfold valA1
  constructor
  · intro h
    by_contra h'
    have : (e.1 : ℝ) ≤ r := by exact_mod_cast not_lt.mp h'
    linarith
  · intro h
    have : (r : ℝ) + 1 ≤ e.1 := by exact_mod_cast h
    linarith

private theorem valB1_le_iff (e : ℕ × ℕ) (r : ℕ) : valB1 e ≤ r ↔ e.2 < r := by
  unfold valB1
  constructor
  · intro h
    by_contra h'
    have : (r : ℝ) ≤ e.2 := by exact_mod_cast not_lt.mp h'
    linarith
  · intro h
    have : (e.2 : ℝ) + 1 ≤ r := by exact_mod_cast h
    linarith

private theorem le_valB1_iff (e : ℕ × ℕ) (r : ℕ) : (r : ℝ) + 1 / 2 ≤ valB1 e ↔ r < e.2 := by
  unfold valB1
  constructor
  · intro h
    by_contra h'
    have : (e.2 : ℝ) ≤ r := by exact_mod_cast not_lt.mp h'
    linarith
  · intro h
    have : (r : ℝ) + 1 ≤ e.2 := by exact_mod_cast h
    linarith

/-- The high values lie in `[n + 1, n + 2]`. -/
private theorem high_bounds (hn : 0 < n) {e : ℕ × ℕ} (h1 : e.1 < n) (h2 : e.2 < n) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) :
    (n : ℝ) + 1 ≤ n + 2 - ((rank n e : ℝ) + a) / (n : ℝ) ^ 2 ∧
      (n : ℝ) + 2 - ((rank n e : ℝ) + a) / (n : ℝ) ^ 2 ≤ n + 2 := by
  obtain ⟨h0, h1'⟩ := frac_rank hn h1 h2
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hsplit : ((rank n e : ℝ) + a) / (n : ℝ) ^ 2 =
      (rank n e : ℝ) / (n : ℝ) ^ 2 + a / (n : ℝ) ^ 2 := add_div _ _ _
  have ha2 : a / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right ha1.le hn2.le
  have ha3 : 0 ≤ a / (n : ℝ) ^ 2 := by positivity
  constructor <;> linarith

private theorem not_valB2_le (hn : 0 < n) {e : ℕ × ℕ} (h1 : e.1 < n) (h2 : e.2 < n) {r : ℕ}
    (hr : r < n) : ¬ valB2 n e ≤ (r : ℝ) + 1 / 2 := by
  rw [valB2_eq hn]
  have := (high_bounds hn h1 h2 (a := 3 / 8) (by norm_num) (by norm_num)).1
  have : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  intro h; linarith

private theorem not_valD1_le (hn : 0 < n) {e f : ℕ × ℕ} (h1 : e.1 < n) (h2 : e.2 < n)
    (hf : f.2 < n) : ¬ valD1 n e ≤ valB1 f := by
  rw [valD1_eq hn]
  have := (high_bounds hn h1 h2 (a := 3 / 4) (by norm_num) (by norm_num)).1
  have : (f.2 : ℝ) + 1 ≤ n := by exact_mod_cast hf
  unfold valB1; intro h; linarith

end Compare

/-! ### The layout -/

section Layout

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- The `j`-th edge of the list (`(0, 0)` past its end). -/
private def edgeOf (j : ℕ) : ℕ × ℕ := es.getD j (0, 0)

/-- Zone and value of point `i` of vertex `x`: vertices below `n` are the original ones, and
vertex `n + 4 j + s` is the `s`-th inner vertex of the path replacing the `j`-th edge. -/
private noncomputable def pt (x : ℕ) (i : Fin 2) : ℤ × ℝ :=
  if x < n then (if i = 0 then (-2, (x : ℝ)) else (0, (x : ℝ) + 1 / 2)) else
  if (x - n) % 4 = 0 then
    (if i = 0 then (-1, valA1 n (edgeOf es ((x - n) / 4)))
      else (2, valA2 n (edgeOf es ((x - n) / 4))))
  else if (x - n) % 4 = 1 then
    (if i = 0 then (-2, valC1 n (edgeOf es ((x - n) / 4)))
      else (1, valC2 n (edgeOf es ((x - n) / 4))))
  else if (x - n) % 4 = 2 then
    (if i = 0 then (0, valD1 n (edgeOf es ((x - n) / 4)))
      else (2, valD2 n (edgeOf es ((x - n) / 4))))
  else
    (if i = 0 then (-1, valB1 (edgeOf es ((x - n) / 4)))
      else (1, valB2 n (edgeOf es ((x - n) / 4))))

/-- Left endpoint of the `i`-th unit interval of vertex `x`. -/
private noncomputable def lpos (x : ℕ) (i : Fin 2) : ℝ :=
  ((pt n es x i).1 : ℝ) + 1 / ((n : ℝ) + 3) * (pt n es x i).2

/-- Adjacency in the graph where the `j`-th edge `(u, w)` becomes the path
`u, n + 4 j, n + 4 j + 1, n + 4 j + 2, n + 4 j + 3, w`. -/
private def sadj (x y : ℕ) : Prop :=
  (x < n ∧ n ≤ y ∧ (((y - n) % 4 = 0 ∧ (edgeOf es ((y - n) / 4)).1 = x) ∨
    ((y - n) % 4 = 3 ∧ (edgeOf es ((y - n) / 4)).2 = x))) ∨
  (y < n ∧ n ≤ x ∧ (((x - n) % 4 = 0 ∧ (edgeOf es ((x - n) / 4)).1 = y) ∨
    ((x - n) % 4 = 3 ∧ (edgeOf es ((x - n) / 4)).2 = y))) ∨
  (n ≤ x ∧ n ≤ y ∧ (x - n) / 4 = (y - n) / 4 ∧
    ((x - n) % 4 + 1 = (y - n) % 4 ∨ (y - n) % 4 + 1 = (x - n) % 4))

/-- The relation of two points that share a zone or sit in adjacent zones with the value of the
right one at most the value of the left one. -/
private def zrel (p q : ℤ × ℝ) : Prop :=
  p.1 = q.1 ∨ (q.1 = p.1 + 1 ∧ q.2 ≤ p.2) ∨ (p.1 = q.1 + 1 ∧ p.2 ≤ q.2)

variable {n es}

private theorem edgeOf_mem {j : ℕ} (hj : j < es.length) : edgeOf es j ∈ es := by
  unfold edgeOf; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

private theorem edgeOf_inj (hnd : es.Nodup) {j j' : ℕ} (hj : j < es.length) (hj' : j' < es.length)
    (h : edgeOf es j = edgeOf es j') : j = j' := by
  unfold edgeOf at h
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
  exact (hnd.getElem_inj_iff).mp h

private theorem gad_index {x : ℕ} (hx : x < n + 4 * es.length) (h : ¬ x < n) :
    (x - n) / 4 < es.length := by omega

private theorem pt_bounds (hn : 0 < n) (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {x : ℕ}
    (hx : x < n + 4 * es.length) (i : Fin 2) :
    0 ≤ (pt n es x i).2 ∧ (pt n es x i).2 ≤ n + 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold pt
  by_cases h : x < n
  · have : (x : ℝ) + 1 ≤ n := by exact_mod_cast h
    have : (0 : ℝ) ≤ x := by positivity
    rw [ite_eq_left h]; split_ifs <;> constructor <;> simp only <;> linarith
  rw [ite_eq_right h]
  set e := edgeOf es ((x - n) / 4) with he
  have hmem := hes e (edgeOf_mem (gad_index hx h))
  have h1 : e.1 < n := by omega
  have h2 : e.2 < n := hmem.2
  have h1' : (e.1 : ℝ) + 1 ≤ n := by exact_mod_cast h1
  have h2' : (e.2 : ℝ) + 1 ≤ n := by exact_mod_cast h2
  have he1 : (0 : ℝ) ≤ e.1 := by positivity
  have he2 : (0 : ℝ) ≤ e.2 := by positivity
  obtain ⟨f0, f1⟩ := frac_w hn h2
  have hA2 := high_bounds hn h1 h2 (a := 0) (by norm_num) (by norm_num)
  have hC2 := high_bounds hn h1 h2 (a := 1 / 2) (by norm_num) (by norm_num)
  have hD1 := high_bounds hn h1 h2 (a := 3 / 4) (by norm_num) (by norm_num)
  have hD2 := high_bounds hn h1 h2 (a := 1 / 4) (by norm_num) (by norm_num)
  have hB2 := high_bounds hn h1 h2 (a := 3 / 8) (by norm_num) (by norm_num)
  rw [← valA2_eq] at hA2
  rw [← valC2_eq hn] at hC2
  rw [← valD1_eq hn] at hD1
  rw [← valD2_eq hn] at hD2
  rw [← valB2_eq hn] at hB2
  have h16 : 1 / (16 * (n : ℝ)) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h16' : 0 ≤ 1 / (16 * (n : ℝ)) := by positivity
  split_ifs <;> simp only [valA1, valC1, valB1] at * <;> constructor <;> linarith

private theorem lpos_meet (hn : 0 < n) (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {x y : ℕ}
    (hx : x < n + 4 * es.length) (hy : y < n + 4 * es.length) (i j : Fin 2) :
    |lpos n es x i - lpos n es y j| ≤ 1 ↔ zrel (pt n es x i) (pt n es y j) := by
  obtain ⟨a0, a1⟩ := pt_bounds hn hes hx i
  obtain ⟨b0, b1⟩ := pt_bounds hn hes hy j
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact zone_meet (V := (n : ℝ) + 2) (by positivity)
    (by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith) a0 a1 b0 b1

end Layout

section Meet

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem pt_orig {x : ℕ} (h : x < n) :
    pt n es x 0 = (-2, (x : ℝ)) ∧ pt n es x 1 = (0, (x : ℝ) + 1 / 2) := by
  simp [pt, h]

private theorem pt_gad {x : ℕ} (h : ¬ x < n) :
    ((x - n) % 4 = 0 → pt n es x 0 = (-1, valA1 n (edgeOf es ((x - n) / 4))) ∧
      pt n es x 1 = (2, valA2 n (edgeOf es ((x - n) / 4)))) ∧
    ((x - n) % 4 = 1 → pt n es x 0 = (-2, valC1 n (edgeOf es ((x - n) / 4))) ∧
      pt n es x 1 = (1, valC2 n (edgeOf es ((x - n) / 4)))) ∧
    ((x - n) % 4 = 2 → pt n es x 0 = (0, valD1 n (edgeOf es ((x - n) / 4))) ∧
      pt n es x 1 = (2, valD2 n (edgeOf es ((x - n) / 4)))) ∧
    ((x - n) % 4 = 3 → pt n es x 0 = (-1, valB1 (edgeOf es ((x - n) / 4))) ∧
      pt n es x 1 = (1, valB2 n (edgeOf es ((x - n) / 4)))) := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_⟩ <;> simp [pt, h, hs]

/-- **The layout.** For distinct vertices, some interval of one meets some interval of the
other exactly when the two vertices are not adjacent in the subdivided graph. -/
private theorem meet_iff (hn : 0 < n) (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hnd : es.Nodup)
    {x y : ℕ} (hx : x < n + 4 * es.length) (hy : y < n + 4 * es.length) (hxy : x ≠ y) :
    (∃ i j, |lpos n es x i - lpos n es y j| ≤ 1) ↔ ¬ sadj n es x y := by
  simp only [lpos_meet hn hes hx hy, Fin.exists_fin_two]
  by_cases hxn : x < n <;> by_cases hyn : y < n
  · obtain ⟨hx0, hx1⟩ := pt_orig (es := es) hxn
    obtain ⟨hy0, hy1⟩ := pt_orig (es := es) hyn
    rw [hx0, hx1, hy0, hy1]
    simp only [zrel, sadj]
    norm_num
    omega
  · obtain ⟨hx0, hx1⟩ := pt_orig (es := es) hxn
    obtain ⟨g0, g1, g2, g3⟩ := pt_gad (es := es) hyn
    set f := edgeOf es ((y - n) / 4) with hf
    have hfm := hes f (edgeOf_mem (gad_index hy hyn))
    have hf2 : f.2 < n := hfm.2
    have hf1 : f.1 < n := by omega
    have c1 := valA1_le_iff hn hf2 x
    have c2 := le_valA1_iff hn hf2 x
    have c3 := valB1_le_iff f x
    have c4 := le_valB1_iff f x
    have c5 := not_valB2_le hn hf1 hf2 hxn
    rw [hx0, hx1]
    unfold sadj
    rw [← hf]
    obtain h | h | h | h : (y - n) % 4 = 0 ∨ (y - n) % 4 = 1 ∨ (y - n) % 4 = 2 ∨
        (y - n) % 4 = 3 := by omega
    · obtain ⟨h0, h1⟩ := g0 h; rw [h0, h1]; simp only [zrel]; norm_num [c1, c2]; omega
    · obtain ⟨h0, h1⟩ := g1 h; rw [h0, h1]; simp only [zrel]; norm_num; omega
    · obtain ⟨h0, h1⟩ := g2 h; rw [h0, h1]; simp only [zrel]; norm_num; omega
    · obtain ⟨h0, h1⟩ := g3 h; rw [h0, h1]; simp only [zrel]; norm_num [c3, c4, c5]; omega
  · obtain ⟨hy0, hy1⟩ := pt_orig (es := es) hyn
    obtain ⟨g0, g1, g2, g3⟩ := pt_gad (es := es) hxn
    set f := edgeOf es ((x - n) / 4) with hf
    have hfm := hes f (edgeOf_mem (gad_index hx hxn))
    have hf2 : f.2 < n := hfm.2
    have hf1 : f.1 < n := by omega
    have c1 := valA1_le_iff hn hf2 y
    have c2 := le_valA1_iff hn hf2 y
    have c3 := valB1_le_iff f y
    have c4 := le_valB1_iff f y
    have c5 := not_valB2_le hn hf1 hf2 hyn
    rw [hy0, hy1]
    unfold sadj
    rw [← hf]
    obtain h | h | h | h : (x - n) % 4 = 0 ∨ (x - n) % 4 = 1 ∨ (x - n) % 4 = 2 ∨
        (x - n) % 4 = 3 := by omega
    · obtain ⟨h0, h1⟩ := g0 h; rw [h0, h1]; simp only [zrel]; norm_num [c1, c2]; omega
    · obtain ⟨h0, h1⟩ := g1 h; rw [h0, h1]; simp only [zrel]; norm_num; omega
    · obtain ⟨h0, h1⟩ := g2 h; rw [h0, h1]; simp only [zrel]; norm_num; omega
    · obtain ⟨h0, h1⟩ := g3 h; rw [h0, h1]; simp only [zrel]; norm_num [c3, c4, c5]; omega
  · have hjx := gad_index hx hxn
    have hjy := gad_index hy hyn
    have hem := hes _ (edgeOf_mem hjx)
    have hfm := hes _ (edgeOf_mem hjy)
    have hr : (x - n) / 4 = (y - n) / 4 ↔
        rank n (edgeOf es ((x - n) / 4)) = rank n (edgeOf es ((y - n) / 4)) := by
      constructor
      · intro h; rw [h]
      · intro h; exact edgeOf_inj hnd hjx hjy (rank_inj hem.2 hfm.2 h)
    unfold sadj
    rw [hr]
    have hxy' : x ≠ y := hxy
    rcases (show (x - n) % 4 = 0 ∨ (x - n) % 4 = 1 ∨ (x - n) % 4 = 2 ∨
        (x - n) % 4 = 3 by omega) with h | h | h | h <;>
    rcases (show (y - n) % 4 = 0 ∨ (y - n) % 4 = 1 ∨ (y - n) % 4 = 2 ∨
        (y - n) % 4 = 3 by omega) with h' | h' | h' | h' <;>
    simp only [pt, ite_eq_right hxn, ite_eq_right hyn, h, h', zrel] <;> norm_num <;>
    generalize edgeOf es ((x - n) / 4) = e at hem hr ⊢ <;>
    generalize edgeOf es ((y - n) / 4) = f at hfm hr ⊢ <;>
    · have he2 : e.2 < n := hem.2
      have he1 : e.1 < n := by omega
      have hf2 : f.2 < n := hfm.2
      have hf1 : f.1 < n := by omega
      norm_num [valA1_le_valC1 hn he2 hf2, valA1_le_valC1 hn hf2 he2, valA2_le_valC2 hn e f,
        valA2_le_valC2 hn f e, valC2_le_valD1 hn e f, valC2_le_valD1 hn f e,
        valD2_le_valC2 hn e f, valD2_le_valC2 hn f e, valB2_le_valD1 hn e f,
        valB2_le_valD1 hn f e, valD2_le_valB2 hn e f, valD2_le_valB2 hn f e,
        not_valD1_le hn he1 he2 hf2, not_valD1_le hn hf1 hf2 he2]
      omega

end Meet

section Package

open MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition
  (IsUnitTwoIntervalGraph)

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem pt_own (n : ℕ) (es : List (ℕ × ℕ)) (x : ℕ) :
    ¬ zrel (pt n es x 0) (pt n es x 1) := by
  by_cases hx : x < n
  · obtain ⟨h0, h1⟩ := pt_orig (es := es) hx
    rw [h0, h1]; simp only [zrel]; norm_num
  · obtain ⟨g0, g1, g2, g3⟩ := pt_gad (es := es) hx
    rcases (show (x - n) % 4 = 0 ∨ (x - n) % 4 = 1 ∨ (x - n) % 4 = 2 ∨ (x - n) % 4 = 3 by
      omega) with h | h | h | h
    · obtain ⟨h0, h1⟩ := g0 h; rw [h0, h1]; simp only [zrel]; norm_num
    · obtain ⟨h0, h1⟩ := g1 h; rw [h0, h1]; simp only [zrel]; norm_num
    · obtain ⟨h0, h1⟩ := g2 h; rw [h0, h1]; simp only [zrel]; norm_num
    · obtain ⟨h0, h1⟩ := g3 h; rw [h0, h1]; simp only [zrel]; norm_num

/-- A graph on the vertices of the subdivided graph whose adjacency is non-adjacency in the
subdivided graph is a unit 2-interval graph. -/
private theorem isUnitTwoIntervalGraph_of (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hnd : es.Nodup)
    (H : SimpleGraph (Fin (n + 4 * es.length)))
    (hH : ∀ x y : Fin (n + 4 * es.length), x ≠ y → (H.Adj x y ↔ ¬ sadj n es x y)) :
    IsUnitTwoIntervalGraph H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : es = [] := by
      cases es with
      | nil => rfl
      | cons e es => exact absurd (hes e (by simp)).2 (by omega)
    subst hnil
    exact ⟨fun _ _ => 0, fun v => absurd v.isLt (by simp), fun u => absurd u.isLt (by simp)⟩
  refine ⟨fun x i => lpos n es x i, fun v => ?_, fun u v huv => ?_⟩
  · rw [← Set.not_nonempty_iff_eq_empty, icc_inter_nonempty_iff,
      lpos_meet hn hes v.isLt v.isLt]
    exact pt_own n es v
  · rw [hH u v huv, union_inter_nonempty_iff,
      meet_iff hn hes hnd u.isLt v.isLt (fun h => huv (Fin.ext h))]

end Package

/-! ### The subdivided graph and its complement -/

section Graphs

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- The path replacing the `j`-th edge `e`: `e.1, n + 4 j, …, n + 4 j + 3, e.2`. -/
private def gadgetEdges (j : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(e.1, n + 4 * j), (n + 4 * j, n + 4 * j + 1), (n + 4 * j + 1, n + 4 * j + 2),
    (n + 4 * j + 2, n + 4 * j + 3), (e.2, n + 4 * j + 3)]

/-- The edges of the subdivided graph. -/
private def sEdges : List (ℕ × ℕ) :=
  (List.range es.length).flatMap fun j => gadgetEdges n j (edgeOf es j)

/-- The edges of the complement of the subdivided graph, in lexicographic order. -/
private def coList : List (ℕ × ℕ) :=
  (List.range (n + 4 * es.length)).flatMap fun x =>
    (List.range (n + 4 * es.length)).flatMap fun y =>
      if x < y ∧ (x, y) ∉ sEdges n es ∧ (y, x) ∉ sEdges n es then [(x, y)] else []

variable {n es}

private theorem mem_sEdges {p : ℕ × ℕ} :
    p ∈ sEdges n es ↔ ∃ j < es.length, p ∈ gadgetEdges n j (edgeOf es j) := by
  simp [sEdges]

private theorem sadj_iff (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {x y : ℕ}
    (hx : x < n + 4 * es.length) (hy : y < n + 4 * es.length) :
    ((x, y) ∈ sEdges n es ∨ (y, x) ∈ sEdges n es) ↔ sadj n es x y := by
  have hq0 (j : ℕ) : (n + 4 * j - n) / 4 = j := by omega
  have hq3 (j : ℕ) : (n + 4 * j + 3 - n) / 4 = j := by omega
  have fwd (a b : ℕ) (h : (a, b) ∈ sEdges n es) : sadj n es a b ∧ sadj n es b a := by
    obtain ⟨j, hj, hm⟩ := mem_sEdges.mp h
    have he := hes _ (edgeOf_mem hj)
    simp only [gadgetEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    unfold sadj
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl ⟨by omega, by omega, Or.inl ⟨by omega, by rw [hq0]⟩⟩,
        Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨by omega, by rw [hq0]⟩⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega, Or.inl (by omega)⟩),
        Or.inr (Or.inr ⟨by omega, by omega, by omega, Or.inr (by omega)⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega, Or.inl (by omega)⟩),
        Or.inr (Or.inr ⟨by omega, by omega, by omega, Or.inr (by omega)⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega, Or.inl (by omega)⟩),
        Or.inr (Or.inr ⟨by omega, by omega, by omega, Or.inr (by omega)⟩)⟩
    · exact ⟨Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, by rw [hq3]⟩⟩,
        Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, by rw [hq3]⟩⟩)⟩
  constructor
  · rintro (h | h)
    · exact (fwd x y h).1
    · exact (fwd y x h).2
  · intro h
    unfold sadj at h
    rcases h with ⟨hxn, hny, h⟩ | ⟨hyn, hnx, h⟩ | ⟨hnx, hny, hj, h⟩
    · have hj : (y - n) / 4 < es.length := by omega
      left
      refine mem_sEdges.mpr ⟨(y - n) / 4, hj, ?_⟩
      simp only [gadgetEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h2.symm, by omega⟩
      · right; right; right; right; exact ⟨h2.symm, by omega⟩
    · have hj : (x - n) / 4 < es.length := by omega
      right
      refine mem_sEdges.mpr ⟨(x - n) / 4, hj, ?_⟩
      simp only [gadgetEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h2.symm, by omega⟩
      · right; right; right; right; exact ⟨h2.symm, by omega⟩
    · have hjx : (x - n) / 4 < es.length := by omega
      rcases h with h | h
      · left
        refine mem_sEdges.mpr ⟨(x - n) / 4, hjx, ?_⟩
        simp only [gadgetEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        omega
      · right
        refine mem_sEdges.mpr ⟨(x - n) / 4, hjx, ?_⟩
        simp only [gadgetEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        omega

private theorem mem_coList {x y : ℕ} :
    (x, y) ∈ coList n es ↔ x < n + 4 * es.length ∧ y < n + 4 * es.length ∧ x < y ∧
      (x, y) ∉ sEdges n es ∧ (y, x) ∉ sEdges n es := by
  simp only [coList, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hm⟩
    split_ifs at hm with hc
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨ha, hb, hc⟩
    · simp at hm
  · rintro ⟨hx, hy, hc⟩
    exact ⟨x, hx, y, hy, by simp [hc]⟩

private theorem coList_nodup : (coList n es).Nodup := by
  unfold coList
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun y _ => by split_ifs <;> simp, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro a b _ _ hab
    dsimp only [Function.onFun]
    rw [List.disjoint_iff_ne]
    intro p hp q hq
    split_ifs at hp hq <;> simp_all
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro a b _ _ hab
    dsimp only [Function.onFun]
    rw [List.disjoint_iff_ne]
    intro p hp q hq hpq
    simp only [List.mem_flatMap] at hp hq
    obtain ⟨c, _, hp⟩ := hp
    obtain ⟨d, _, hq⟩ := hq
    split_ifs at hp hq <;> simp_all

end Graphs

/-! ### The target instance -/

section Target

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The instance built from the graph `(n, es)` and the bound `k`. -/
private def target (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : CliqueUnitTwoIntervalInstance :=
  (n + 4 * es.length, coList n es, k + 2 * es.length)

private theorem target_adj (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (k : ℕ)
    (u v : Fin (n + 4 * es.length)) :
    (Graph (target n es k)).Adj u v ↔ u ≠ v ∧ ¬ sadj n es u v := by
  change (Cslib.Complexity.Karp.edgeGraph (n + 4 * es.length) (coList n es)).Adj u v ↔ _
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  rw [← sadj_iff hes u.isLt v.isLt]
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨-, -, -, h1, h2⟩ := mem_coList.mp h
      exact ⟨hne, by tauto⟩
    · obtain ⟨-, -, -, h1, h2⟩ := mem_coList.mp h
      exact ⟨hne, by tauto⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hlt
    · exact Or.inl (mem_coList.mpr ⟨u.isLt, v.isLt, hlt, fun h' => h (Or.inl h'),
        fun h' => h (Or.inr h')⟩)
    · exact Or.inr (mem_coList.mpr ⟨v.isLt, u.isLt, hlt, fun h' => h (Or.inr h'),
        fun h' => h (Or.inl h')⟩)

private theorem target_wellFormed (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hnd : es.Nodup) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) : WellFormed (target n es k) := by
  refine ⟨⟨coList_nodup, fun e he => ?_⟩, by simp [target]; omega,
    by simp [target]; omega, ?_⟩
  · obtain ⟨x, y⟩ := e
    obtain ⟨hx, hy, hxy, -, -⟩ := mem_coList.mp he
    refine ⟨hx, hy, hxy.ne, fun h => ?_⟩
    have := (mem_coList.mp h).2.2.1
    omega
  · exact isUnitTwoIntervalGraph_of hes hnd _ fun x y hxy => by
      rw [target_adj hes k]; exact ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩

/-- Independence in the subdivided graph, for a set of natural numbers. -/
private def SIndep (n : ℕ) (es : List (ℕ × ℕ)) (T : Finset ℕ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ sadj n es x y

private theorem target_feasible_iff_nat (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (k : ℕ) :
    CliqueUnitTwoIntervalFeasible (target n es k) ↔
      ∃ T : Finset ℕ, (∀ x ∈ T, x < n + 4 * es.length) ∧ k + 2 * es.length ≤ T.card ∧
        SIndep n es T := by
  constructor
  · rintro ⟨C, hC, hcl⟩
    refine ⟨C.map Fin.valEmbedding, fun x hx => ?_,
      by rw [Finset.card_map]; simpa [target] using hC,
      fun x hx y hy hxy => ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
      exact u.isLt
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      have huv : u ≠ v := fun h => hxy (by rw [h])
      exact ((target_adj hes k u v).mp (hcl hu hv huv)).2
  · rintro ⟨T, hT, hc, hi⟩
    let f : {x // x ∈ T} ↪ Fin (n + 4 * es.length) :=
      ⟨fun x => ⟨x.1, hT x.1 x.2⟩, fun a b h => Subtype.ext (congrArg Fin.val h)⟩
    refine ⟨T.attach.map f, by simpa [target] using hc, ?_⟩
    intro u hu v hv huv
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv
    refine (target_adj hes k (f a) (f b)).mpr ⟨huv, hi a.1 a.2 b.1 b.2 fun h => huv ?_⟩
    exact Fin.ext h

end Target

/-! ### Subdividing every edge four times raises the independence number by twice the number
of edges -/

section Shift

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem sadj_gadget {x y : ℕ} (hnx : n ≤ x) (hny : n ≤ y) (hj : (x - n) / 4 = (y - n) / 4)
    (hc : (x - n) % 4 + 1 = (y - n) % 4) : sadj n es x y :=
  Or.inr (Or.inr ⟨hnx, hny, hj, Or.inl hc⟩)

private theorem sum_bound (V : Finset ℕ) (m : ℕ) (hV : V ⊆ Finset.range m) :
    (∑ j ∈ Finset.range m, if j ∈ V then 1 else 2) + V.card = 2 * m := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  have h1 : (Finset.range m).filter (· ∈ V) = V := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hV h), h⟩⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range m) (· ∈ V)
  rw [h1, Finset.card_range] at h2
  rw [h1]
  omega

private theorem shift_iff (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (k : ℕ) :
    (∃ T : Finset ℕ, (∀ x ∈ T, x < n + 4 * es.length) ∧ k + 2 * es.length ≤ T.card ∧
        SIndep n es T) ↔
      ∃ X : Finset ℕ, (∀ x ∈ X, x < n) ∧ k ≤ X.card ∧ ∀ e ∈ es, ¬ (e.1 ∈ X ∧ e.2 ∈ X) := by
  constructor
  · rintro ⟨T, hT, hk, hi⟩
    set m := es.length with hm
    set X := T.filter (· < n) with hXd
    set R := T.filter (fun x => ¬ x < n) with hRd
    set V := (Finset.range m).filter (fun j => (edgeOf es j).1 ∈ X ∧ (edgeOf es j).2 ∈ X)
      with hVd
    set W := V.image (fun j => (edgeOf es j).2) with hWd
    have memX (x : ℕ) : x ∈ X ↔ x ∈ T ∧ x < n := by rw [hXd, Finset.mem_filter]
    have memR (x : ℕ) : x ∈ R ↔ x ∈ T ∧ ¬ x < n := by rw [hRd, Finset.mem_filter]
    have hTXR : X.card + R.card = T.card := Finset.card_filter_add_card_filter_not _
    -- each gadget holds at most two vertices of `T`, and at most one when both ends are in `X`
    have hfib (j : ℕ) (hj : j ∈ Finset.range m) :
        (R.filter fun x => (x - n) / 4 = j).card ≤ if j ∈ V then 1 else 2 := by
      have hjm : j < m := Finset.mem_range.mp hj
      have mem (x : ℕ) : x ∈ R.filter (fun x => (x - n) / 4 = j) ↔
          x ∈ T ∧ ¬ x < n ∧ (x - n) / 4 = j := by
        rw [Finset.mem_filter, memR, and_assoc]
      have pair (a b : ℕ) (hab : a + 1 = b) (ha : n ≤ a) (h4 : (a - n) % 4 < 3)
          (hA : a ∈ T) (hB : b ∈ T) : False :=
        hi a hA b hB (by omega) (sadj_gadget ha (by omega) (by omega) (by omega))
      split_ifs with hV
      · rw [hVd, Finset.mem_filter] at hV
        obtain ⟨-, h1, h2⟩ := hV
        have he1 := (memX _).mp h1
        have he2 := (memX _).mp h2
        -- the first and last inner vertices are adjacent to the ends
        have ha : n + 4 * j ∉ T := fun h => hi _ he1.1 _ h (by omega)
          (Or.inl ⟨he1.2, by omega, Or.inl ⟨by omega, by
            rw [show (n + 4 * j - n) / 4 = j by omega]⟩⟩)
        have hb : n + 4 * j + 3 ∉ T := fun h => hi _ he2.1 _ h (by omega)
          (Or.inl ⟨he2.2, by omega, Or.inr ⟨by omega, by
            rw [show (n + 4 * j + 3 - n) / 4 = j by omega]⟩⟩)
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        rw [mem] at hx hy
        by_contra hxy
        rcases lt_or_gt_of_ne hxy with h | h
        · exact pair x y (by
            have : x ≠ n + 4 * j := fun e => ha (e ▸ hx.1)
            have : y ≠ n + 4 * j + 3 := fun e => hb (e ▸ hy.1)
            omega) (by omega) (by
            have : x ≠ n + 4 * j := fun e => ha (e ▸ hx.1)
            have : y ≠ n + 4 * j + 3 := fun e => hb (e ▸ hy.1)
            omega) hx.1 (by
            have : x ≠ n + 4 * j := fun e => ha (e ▸ hx.1)
            have : y ≠ n + 4 * j + 3 := fun e => hb (e ▸ hy.1)
            have : y = x + 1 := by omega
            exact this ▸ hy.1)
        · exact pair y x (by
            have : y ≠ n + 4 * j := fun e => ha (e ▸ hy.1)
            have : x ≠ n + 4 * j + 3 := fun e => hb (e ▸ hx.1)
            omega) (by omega) (by
            have : y ≠ n + 4 * j := fun e => ha (e ▸ hy.1)
            have : x ≠ n + 4 * j + 3 := fun e => hb (e ▸ hx.1)
            omega) hy.1 (by
            have : y ≠ n + 4 * j := fun e => ha (e ▸ hy.1)
            have : x ≠ n + 4 * j + 3 := fun e => hb (e ▸ hx.1)
            have : x = y + 1 := by omega
            exact this ▸ hx.1)
      · -- split the gadget into its first two and its last two inner vertices
        have hsub : R.filter (fun x => (x - n) / 4 = j) ⊆
            (R.filter fun x => (x - n) / 4 = j ∧ (x - n) % 4 < 2) ∪
              (R.filter fun x => (x - n) / 4 = j ∧ 2 ≤ (x - n) % 4) := by
          intro x hx
          rw [Finset.mem_filter] at hx
          by_cases h : (x - n) % 4 < 2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, hx.2, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx.1, hx.2, by omega⟩)
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        have c1 : (R.filter fun x => (x - n) / 4 = j ∧ (x - n) % 4 < 2).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun x hx y hy => ?_
          rw [Finset.mem_filter, memR] at hx hy
          by_contra hxy
          rcases lt_or_gt_of_ne hxy with h | h
          · exact pair x y (by omega) (by omega) (by omega) hx.1.1 hy.1.1
          · exact pair y x (by omega) (by omega) (by omega) hy.1.1 hx.1.1
        have c2 : (R.filter fun x => (x - n) / 4 = j ∧ 2 ≤ (x - n) % 4).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun x hx y hy => ?_
          rw [Finset.mem_filter, memR] at hx hy
          by_contra hxy
          rcases lt_or_gt_of_ne hxy with h | h
          · exact pair x y (by omega) (by omega) (by omega) hx.1.1 hy.1.1
          · exact pair y x (by omega) (by omega) (by omega) hy.1.1 hx.1.1
        omega
    have hR : R.card ≤ ∑ j ∈ Finset.range m, if j ∈ V then 1 else 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (x - n) / 4) (t := Finset.range m)]
      · exact Finset.sum_le_sum hfib
      · intro x hx
        have hx := (memR x).mp (Finset.mem_coe.mp hx)
        have := hT x hx.1
        simp only [Finset.coe_range, Set.mem_Iio]
        omega
    have hVs : V ⊆ Finset.range m := Finset.filter_subset _ _
    have hsum := sum_bound V m hVs
    have hW : W.card ≤ V.card := Finset.card_image_le
    have hXW : X.card ≤ (X \ W).card + W.card := by
      have := Finset.card_sdiff_add_card_inter X W
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := X) (s₂ := W))
      omega
    refine ⟨X \ W, fun x hx => ((memX x).mp (Finset.mem_sdiff.mp hx).1).2, by omega, ?_⟩
    rintro e he ⟨h1, h2⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hje : edgeOf es j = es[j] := by unfold edgeOf; exact List.getD_eq_getElem _ _ hj
    rw [← hje] at h1 h2
    have hjV : j ∈ V := by
      rw [hVd, Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr hj, (Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1⟩
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_image.mpr ⟨j, hjV, rfl⟩)
  · rintro ⟨X, hX, hk, hi⟩
    set m := es.length with hm
    let blk : ℕ → Finset ℕ := fun j =>
      if (edgeOf es j).1 ∈ X then {n + 4 * j + 1, n + 4 * j + 3} else {n + 4 * j, n + 4 * j + 2}
    have mem_blk {x j : ℕ} : x ∈ blk j ↔ ((edgeOf es j).1 ∈ X ∧
        (x = n + 4 * j + 1 ∨ x = n + 4 * j + 3)) ∨
        ((edgeOf es j).1 ∉ X ∧ (x = n + 4 * j ∨ x = n + 4 * j + 2)) := by
      simp only [blk]
      split_ifs with h <;> simp [h]
    let P := (Finset.range m).biUnion blk
    have mem_P {x : ℕ} : x ∈ P ↔ ∃ j < m, x ∈ blk j := by simp [P]
    have hblk2 (j : ℕ) : (blk j).card = 2 := by
      simp only [blk]; split_ifs <;> rw [Finset.card_pair (by omega)]
    have hPc : P.card = 2 * m := by
      rw [Finset.card_biUnion]
      · simp [hblk2, mul_comm]
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro x hxi hxj
        rw [mem_blk] at hxi hxj
        omega
    have hdisj : Disjoint X P := by
      rw [Finset.disjoint_left]
      intro x hxX hxP
      obtain ⟨j, -, hj⟩ := mem_P.mp hxP
      have := hX x hxX
      rw [mem_blk] at hj
      omega
    refine ⟨X ∪ P, fun x hx => ?_, ?_, ?_⟩
    · rcases Finset.mem_union.mp hx with h | h
      · have := hX x h; omega
      · obtain ⟨j, hj, h⟩ := mem_P.mp h
        rw [mem_blk] at h; omega
    · rw [Finset.card_union_of_disjoint hdisj, hPc]; omega
    · intro x hx y hy hxy hs
      -- locate both vertices
      have loc (z : ℕ) (hz : z ∈ X ∪ P) : (z ∈ X ∧ z < n) ∨
          (n ≤ z ∧ (z - n) / 4 < m ∧ z ∈ blk ((z - n) / 4)) := by
        rcases Finset.mem_union.mp hz with h | h
        · exact Or.inl ⟨h, hX z h⟩
        · obtain ⟨j, hj, h⟩ := mem_P.mp h
          have h' := h
          rw [mem_blk] at h'
          have hjz : (z - n) / 4 = j := by omega
          exact Or.inr ⟨by omega, by omega, hjz ▸ h⟩
      have hend (z : ℕ) (hz : n ≤ z) (hzm : (z - n) / 4 < m) :
          (edgeOf es ((z - n) / 4)).1 < (edgeOf es ((z - n) / 4)).2 ∧
            (edgeOf es ((z - n) / 4)).2 < n := hes _ (edgeOf_mem hzm)
      have hedge (j : ℕ) (hj : j < m) : ¬ ((edgeOf es j).1 ∈ X ∧ (edgeOf es j).2 ∈ X) :=
        hi _ (edgeOf_mem hj)
      unfold sadj at hs
      rcases loc x hx with ⟨hxX, hxn⟩ | ⟨hnx, hxm, hxb⟩ <;>
        rcases loc y hy with ⟨hyX, hyn⟩ | ⟨hny, hym, hyb⟩
      · omega
      · rw [mem_blk] at hyb
        have := hedge _ hym
        rcases hs with ⟨-, -, (⟨h4, he⟩ | ⟨h4, he⟩)⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rcases hyb with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · exact h1 (he ▸ hxX)
        · rcases hyb with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact this ⟨h1, he ▸ hxX⟩
          · omega
        · omega
        · omega
      · rw [mem_blk] at hxb
        have := hedge _ hxm
        rcases hs with ⟨h, -⟩ | ⟨-, -, (⟨h4, he⟩ | ⟨h4, he⟩)⟩ | ⟨-, h, -⟩
        · omega
        · rcases hxb with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · exact h1 (he ▸ hyX)
        · rcases hxb with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact this ⟨h1, he ▸ hyX⟩
          · omega
        · omega
      · rw [mem_blk] at hxb hyb
        rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hj, hc⟩
        · omega
        · omega
        · rw [hj] at hxb
          rcases hxb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hyb with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
            first | exact h3 h1 | exact h1 h3 | omega

end Shift

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Computability (encodeNat decodeNat)

/-! ### Raw maps on bit strings -/

section Raw

/-- The fields of a state `delimit d ++ x`, where `d` encodes `(n, es, k, _)`. -/
private def stN (s : List Bool) : List Bool := firstFrame (firstFrame s)
private def stEs (s : List Bool) : List Bool := firstFrame (afterFrame (firstFrame s))
private def stK (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (firstFrame s)))
/-- The number of edges, read as the number of frames of the edge list. -/
private def stM (s : List Bool) : ℕ := (marks [false] (stEs s)).length

/-- The code of vertex `n + (4 j + c)`. -/
private def vtxCode (s : List Bool) (j c : ℕ) : List Bool :=
  encodeNat (decodeNat (stN s) + (4 * j + c))

/-- The encoded five edges of the path replacing the `j`-th edge. -/
private def gadgetBits (s : List Bool) (j : ℕ) : List Bool :=
  delimit (delimit (firstFrame (frameAt (encodeNat j) (stEs s))) ++ vtxCode s j 0) ++
    (delimit (delimit (vtxCode s j 0) ++ vtxCode s j 1) ++
    (delimit (delimit (vtxCode s j 1) ++ vtxCode s j 2) ++
    (delimit (delimit (vtxCode s j 2) ++ vtxCode s j 3) ++
    delimit (delimit (afterFrame (frameAt (encodeNat j) (stEs s))) ++ vtxCode s j 3))))

/-- The encoded edge list of the subdivided graph. -/
private def sBits (s : List Bool) : List Bool := (List.range (stM s)).flatMap (gadgetBits s)

/-- Whether a frame encodes the same pair of numbers as `c`. -/
private def samePair (c f : List Bool) : Bool :=
  decide (decodeNat (firstFrame f) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame f) = decodeNat (afterFrame c))

/-- Whether `(x, y)` is an edge of the subdivided graph. -/
private def inS (s : List Bool) (x y : ℕ) : Bool :=
  anyF samePair (delimit (encodeNat x) ++ encodeNat y) (sBits s)

/-- The vertex count `n + 4 m` of the output. -/
private def stNN (s : List Bool) : ℕ := decodeNat (stN s) + 4 * stM s

/-- The encoded pair `(x, y)` when it is an edge of the output graph. -/
private def pairBits (s : List Bool) (x y : ℕ) : List Bool :=
  if decide (x < y) && decide (y < stNN s) && !inS s x y && !inS s y x then
    delimit (delimit (encodeNat x) ++ encodeNat y) else []

/-- A bound on the vertex count, from the length of the state. -/
private def bnd (s : List Bool) : ℕ := 5 * s.length + 2

/-- The encoded edge list of the output graph. -/
private def outEdges (s : List Bool) : List Bool :=
  (List.range (bnd s)).flatMap fun x => (List.range (bnd s)).flatMap fun y => pairBits s x y

/-- The encoded output instance. -/
private def outBits (s : List Bool) : List Bool :=
  delimit (encodeNat (stNN s)) ++
    (delimit (outEdges s) ++ encodeNat (decodeNat (stK s) + 2 * stM s))

end Raw

/-! ### Polynomial time -/

section Poly

private theorem countComp {a : List Bool → ℕ} (ha : PolyCount a) {S : List Bool → List Bool}
    (hS : IsPolyTime S) : PolyCount fun t => a (S t) := hS.comp ha

private theorem polyIdent : IsPolyTime fun x : List Bool => x :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyStN : IsPolyTime stN := polyFirstFrame.comp polyFirstFrame
private theorem polyStEs : IsPolyTime stEs :=
  (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
private theorem polyStK : IsPolyTime stK :=
  ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
private theorem countStM : PolyCount stM := PolyCount.length (polyStEs.comp (polyBlocks _ _ _))

private theorem polyCode {a : List Bool → ℕ} (ha : PolyCount a) :
    IsPolyTime fun s => encodeNat (a s) := by
  simpa [BinaryNatEncoding.bitEncode_nat] using ha.binary

private theorem countIndex : PolyCount fun t : List Bool => (firstFrame t).length :=
  PolyCount.length polyFirstFrame

private theorem polyVtxCode {S : List Bool → List Bool} {J : List Bool → ℕ} (hS : IsPolyTime S)
    (hJ : PolyCount J) (c : ℕ) : IsPolyTime fun t => vtxCode (S t) (J t) c := by
  have h := polyEncodeAdd (hS.comp polyStN)
    (polyEncodeAdd (polyEncodeMul (polyConst (encodeNat 4)) (polyCode hJ))
      (polyConst (encodeNat c)))
  convert h using 2 with t
  simp [vtxCode, Computability.decode_encodeNat]

private theorem polyGadgetBits :
    IsPolyTime fun t => gadgetBits (afterFrame t) (firstFrame t).length := by
  have hS := polyAfterFrame
  have hJ := countIndex
  have hv (c : ℕ) := polyVtxCode hS hJ c
  have he := polyFrameAt (polyCode hJ) (hS.comp polyStEs)
  have hu := he.comp polyFirstFrame
  have hw := he.comp polyAfterFrame
  unfold gadgetBits
  exact polyAppend ((polyPack hu (hv 0)).comp polyDelimit)
    (polyAppend ((polyPack (hv 0) (hv 1)).comp polyDelimit)
    (polyAppend ((polyPack (hv 1) (hv 2)).comp polyDelimit)
    (polyAppend ((polyPack (hv 2) (hv 3)).comp polyDelimit)
      ((polyPack hw (hv 3)).comp polyDelimit))))

private theorem polySBits : IsPolyTime sBits := polyFlatMapRange countStM polyGadgetBits

private theorem polyConstB (b : Bool) : IsPolyTime fun _ : List Bool => b := by
  simpa using polyHead (polyConst [b])

private theorem polySamePair : IsPolyTime fun s => samePair (firstFrame s) (afterFrame s) := by
  have h1 := polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame)
  have h2 := polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame)
  have h := polyIteB h1 h2 (polyConstB false)
  convert h using 2 with s
  simp only [samePair, Function.comp_apply]
  cases decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (firstFrame (firstFrame s))) <;>
    rfl

private theorem polyInS {S : List Bool → List Bool} {X Y : List Bool → ℕ} (hS : IsPolyTime S)
    (hX : PolyCount X) (hY : PolyCount Y) : IsPolyTime fun t => inS (S t) (X t) (Y t) :=
  polyAnyF polySamePair (polyPack (polyCode hX) (polyCode hY)) (hS.comp polySBits)

private theorem polyAndB {a b : List Bool → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun t => a t && b t := by
  have h := polyIteB ha hb (polyConstB false)
  convert h using 2 with t
  cases a t <;> rfl

private theorem polyNN {S : List Bool → List Bool} (hS : IsPolyTime S) :
    IsPolyTime fun t => encodeNat (stNN (S t)) := by
  have h := polyEncodeAdd (hS.comp polyStN)
    (polyEncodeMul (polyConst (encodeNat 4)) (polyCode (countComp countStM hS)))
  convert h using 2 with t
  simp [stNN, Computability.decode_encodeNat]

private theorem polyPairBits : IsPolyTime fun u =>
    pairBits (afterFrame (afterFrame u)) (firstFrame (afterFrame u)).length
      (firstFrame u).length := by
  have hS : IsPolyTime fun u : List Bool => afterFrame (afterFrame u) :=
    polyAfterFrame.comp polyAfterFrame
  have hX : PolyCount fun u : List Bool => (firstFrame (afterFrame u)).length :=
    PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hY : PolyCount fun u : List Bool => (firstFrame u).length := countIndex
  have hlt : IsPolyTime fun u : List Bool =>
      decide ((firstFrame (afterFrame u)).length < (firstFrame u).length) := by
    have h := PolyCount.le (hX.add (PolyCount.const 1)) hY
    convert h using 2 with u
  have hN : IsPolyTime fun u : List Bool =>
      decide ((firstFrame u).length < stNN (afterFrame (afterFrame u))) := by
    have h := polyNatLt (polyCode hY) (polyNN hS)
    convert h using 2 with u
    simp [Computability.decode_encodeNat]
  have hc := polyAndB (polyAndB (polyAndB hlt hN) (polyNotB (polyInS hS hX hY)))
    (polyNotB (polyInS hS hY hX))
  have he := (polyPack (polyCode hX) (polyCode hY)).comp polyDelimit
  have h := polyIte hc he (polyConst [])
  convert h using 2 with u
  simp only [pairBits, Function.comp_apply]

private theorem countBnd : PolyCount bnd := by
  have h := polySize (Polynomial.C 5 * Polynomial.X + 2)
  unfold PolyCount
  convert h using 2 with s
  simp [bnd]

private theorem polyOutEdges : IsPolyTime outEdges := by
  have hinner : IsPolyTime fun t => (List.range (bnd (afterFrame t))).flatMap fun y =>
      pairBits (afterFrame t) (firstFrame t).length y :=
    polyFlatMapRange (countComp countBnd polyAfterFrame) polyPairBits
  exact polyFlatMapRange countBnd hinner

private theorem polyOutBits : IsPolyTime outBits := by
  have hK : IsPolyTime fun s => encodeNat (decodeNat (stK s) + 2 * stM s) := by
    have h := polyEncodeAdd polyStK (polyEncodeMul (polyConst (encodeNat 2)) (polyCode countStM))
    convert h using 2 with s
    simp [Computability.decode_encodeNat]
  exact polyPack (polyNN polyIdent) (polyPack polyOutEdges hK)

end Poly

/-! ### What the raw maps compute -/

section Semantics

private theorem bitEncode_pair (a b : ℕ) :
    bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl

private theorem bitEncode_pairs (l : List (ℕ × ℕ)) :
    bitEncode l = l.flatMap fun p => delimit (delimit (encodeNat p.1) ++ encodeNat p.2) := by
  have h : bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl
  rw [h, List.map_map, List.flatMap_def]
  rfl

private theorem bitEncode_inst (n k j : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (n, es, k, j) =
      delimit (encodeNat n) ++ (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat j)) :=
  rfl

variable {n k i : ℕ} {es : List (ℕ × ℕ)} {x : List Bool}

private theorem st_fields :
    stN (delimit (bitEncode (n, es, k, i)) ++ x) = encodeNat n ∧
      stEs (delimit (bitEncode (n, es, k, i)) ++ x) = bitEncode es ∧
      stK (delimit (bitEncode (n, es, k, i)) ++ x) = encodeNat k ∧
      stM (delimit (bitEncode (n, es, k, i)) ++ x) = es.length := by
  simp only [stN, stEs, stK, stM, firstFrame_delimit, afterFrame_delimit, bitEncode_inst,
    true_and]
  have h : bitEncode es = ((es.map bitEncode).map delimit).flatten := rfl
  rw [h, marks_frames]
  simp

private theorem frameAt_edges {j : ℕ} (hj : j < es.length) :
    frameAt (encodeNat j) (bitEncode es) = bitEncode (edgeOf es j) := by
  have h : bitEncode es = ((es.map bitEncode).map delimit).flatten := rfl
  rw [h, frameAt, undelimitBlocks_flatten_delimit]
  simp [Computability.decode_encodeNat, edgeOf, hj]

private theorem gadgetBits_eq {j : ℕ} (hj : j < es.length) :
    gadgetBits (delimit (bitEncode (n, es, k, i)) ++ x) j =
      bitEncode (gadgetEdges n j (edgeOf es j)) := by
  obtain ⟨h1, h2, -, -⟩ := st_fields (n := n) (k := k) (i := i) (es := es) (x := x)
  unfold gadgetBits vtxCode
  rw [h1, h2, frameAt_edges hj, bitEncode_pair, bitEncode_pairs]
  simp [gadgetEdges, Computability.decode_encodeNat, Nat.add_assoc]

private theorem sBits_eq :
    sBits (delimit (bitEncode (n, es, k, i)) ++ x) = bitEncode (sEdges n es) := by
  obtain ⟨-, -, -, h4⟩ := st_fields (n := n) (k := k) (i := i) (es := es) (x := x)
  unfold sBits sEdges
  rw [h4, bitEncode_pairs, List.flatMap_assoc]
  refine List.flatMap_congr fun j hj => ?_
  rw [gadgetBits_eq (List.mem_range.mp hj), bitEncode_pairs]

private theorem inS_eq (a b : ℕ) :
    inS (delimit (bitEncode (n, es, k, i)) ++ x) a b = decide ((a, b) ∈ sEdges n es) := by
  unfold inS
  rw [sBits_eq]
  have h : bitEncode (sEdges n es) = (((sEdges n es).map bitEncode).map delimit).flatten := rfl
  rw [h, anyF, undelimitBlocks_flatten_delimit]
  dsimp only
  rw [List.any_map, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨p1, p2⟩, hp, hs⟩
    simp only [Function.comp_apply, samePair, bitEncode_pair, firstFrame_delimit,
      afterFrame_delimit, Computability.decode_encodeNat, Bool.and_eq_true,
      decide_eq_true_eq] at hs
    rw [hs.1, hs.2] at hp
    exact hp
  · intro hp
    refine ⟨(a, b), hp, ?_⟩
    simp [samePair, bitEncode_pair, Computability.decode_encodeNat]

private theorem pairBits_eq (a b : ℕ) :
    pairBits (delimit (bitEncode (n, es, k, i)) ++ x) a b =
      if a < b ∧ b < n + 4 * es.length ∧ (a, b) ∉ sEdges n es ∧ (b, a) ∉ sEdges n es then
        delimit (delimit (encodeNat a) ++ encodeNat b) else [] := by
  obtain ⟨h1, -, -, h4⟩ := st_fields (n := n) (k := k) (i := i) (es := es) (x := x)
  unfold pairBits
  rw [inS_eq, inS_eq, stNN, h1, h4, Computability.decode_encodeNat]
  by_cases hc : a < b ∧ b < n + 4 * es.length ∧ (a, b) ∉ sEdges n es ∧ (b, a) ∉ sEdges n es
  · rw [ite_eq_left hc, ite_eq_left]
    simp [hc]
  · rw [ite_eq_right hc, ite_eq_right]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    tauto

private theorem flatMap_range_trunc {N B : ℕ} (hNB : N ≤ B) (g : ℕ → List Bool)
    (hg : ∀ y, N ≤ y → g y = []) :
    (List.range B).flatMap g = (List.range N).flatMap g := by
  induction B with
  | zero => rw [Nat.le_zero.mp hNB]
  | succ B ih =>
    rcases Nat.lt_or_ge N (B + 1) with h | h
    · rw [List.range_succ, List.flatMap_append, ih (by omega)]
      simp [hg B (by omega)]
    · rw [show N = B + 1 by omega]

private theorem outEdges_eq
    (hb : n + 4 * es.length ≤ bnd (delimit (bitEncode (n, es, k, i)) ++ x)) :
    outEdges (delimit (bitEncode (n, es, k, i)) ++ x) = bitEncode (coList n es) := by
  unfold outEdges
  simp only [pairBits_eq]
  rw [flatMap_range_trunc hb]
  · rw [bitEncode_pairs]
    unfold coList
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun a ha => ?_
    rw [flatMap_range_trunc hb, List.flatMap_assoc]
    · refine List.flatMap_congr fun b hb' => ?_
      have hb2 : b < n + 4 * es.length := List.mem_range.mp hb'
      by_cases hc : a < b ∧ (a, b) ∉ sEdges n es ∧ (b, a) ∉ sEdges n es
      · rw [ite_eq_left ⟨hc.1, hb2, hc.2⟩, ite_eq_left hc]; simp
      · rw [ite_eq_right (by tauto), ite_eq_right hc]; simp
    · intro y hy
      rw [ite_eq_right (by omega)]
  · intro a ha
    refine List.flatMap_eq_nil_iff.mpr fun b _ => ?_
    rw [ite_eq_right (by omega)]

private theorem outBits_eq (hb : n + 4 * es.length ≤ bnd (delimit (bitEncode (n, es, k, i)) ++ x)) :
    outBits (delimit (bitEncode (n, es, k, i)) ++ x) = bitEncode (target n es k) := by
  obtain ⟨h1, -, h3, h4⟩ := st_fields (n := n) (k := k) (i := i) (es := es) (x := x)
  unfold outBits
  rw [outEdges_eq hb, stNN, h1, h3, h4, Computability.decode_encodeNat,
    Computability.decode_encodeNat]
  rfl

end Semantics

/-! ### The reduction -/

section Reduction

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

/-- The map: decode Karp's graph encoding, reject malformed or impossible bounds, accept the
bound zero, and otherwise write out the complement of the subdivided graph. -/
private def reduction (x : List Bool) : List Bool :=
  if (cliqueToDensest x).isEmpty then [] else
    if (firstFrame (afterFrame (afterFrame (cliqueToDensest x)))).isEmpty then
      bitEncode (target 1 [] 1)
    else if decide (decodeNat (firstFrame (cliqueToDensest x)) <
        decodeNat (firstFrame (afterFrame (afterFrame (cliqueToDensest x))))) then []
    else outBits (delimit (cliqueToDensest x) ++ x)

private theorem polyReduction : IsPolyTime reduction := by
  have hd := isPolyTime_cliqueToDensest
  have hk := ((hd.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (hd.comp polyIsEmpty) (polyConst [])
    (polyIte (hk.comp polyIsEmpty) (polyConst _)
      (polyIte (polyNatLt (hd.comp polyFirstFrame) hk) (polyConst [])
        ((polyPack hd polyIdent).comp polyOutBits)))

private theorem indep_iff {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) (k : ℕ) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      ∃ X : Finset ℕ, (∀ x ∈ X, x < n) ∧ k ≤ X.card ∧
        ∀ e ∈ edgesOfBits n bits, ¬ (e.1 ∈ X ∧ e.2 ∈ X) := by
  constructor
  · rintro ⟨S, hS⟩
    rw [SimpleGraph.isNIndepSet_iff] at hS
    refine ⟨S.map Fin.valEmbedding, fun x hx => ?_, by rw [Finset.card_map, hS.2], ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
      exact u.isLt
    · rintro ⟨a, b⟩ he ⟨ha, hb'⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb'
      have hinc := edge_increasing he
      have hadj := (mem_edges hb hinc.1 hinc.2).mp he
      have huv : u ≠ v := fun h => by simp [h] at hinc
      exact hS.1 hu hv huv ⟨huv, hadj⟩
  · rintro ⟨X, hX, hk, hi⟩
    obtain ⟨Y, hYX, hY⟩ := Finset.exists_subset_card_eq hk
    let f : {x // x ∈ Y} ↪ Fin n :=
      ⟨fun x => ⟨x.1, hX x.1 (hYX x.2)⟩, fun a b h => Subtype.ext (congrArg Fin.val h)⟩
    refine ⟨Y.attach.map f, ?_⟩
    rw [SimpleGraph.isNIndepSet_iff]
    refine ⟨?_, by simp [hY]⟩
    intro u hu v hv huv hadj
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv
    have hab : a.1 ≠ b.1 := fun h => huv (by rw [Subtype.ext h])
    have hadj' := hadj.2
    simp only [f] at hadj'
    rcases lt_or_gt_of_ne hab with h | h
    · have he := (mem_edges hb h (hX b.1 (hYX b.2))).mpr hadj'
      exact hi _ he ⟨hYX a.2, hYX b.2⟩
    · rw [adjBits_comm] at hadj'
      have he := (mem_edges hb h (hX a.1 (hYX a.2))).mpr hadj'
      exact hi _ he ⟨hYX b.2, hYX a.2⟩

private theorem yes_target : cliqueUnitTwoIntervalDec (bitEncode (target 1 [] 1)) = true := by
  have hes : ∀ e ∈ ([] : List (ℕ × ℕ)), e.1 < e.2 ∧ e.2 < 1 := by simp
  unfold cliqueUnitTwoIntervalDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  refine ⟨target_wellFormed hes List.nodup_nil (by norm_num) le_rfl, ?_⟩
  rw [target_feasible_iff_nat hes, shift_iff hes]
  exact ⟨{0}, by simp, by simp, by simp⟩

private theorem reduction_correct (x : List Bool) :
    indSetDec x = cliqueUnitTwoIntervalDec (reduction x) := by
  have reject (h : cliqueToDensest x = []) :
      cliqueUnitTwoIntervalDec (reduction x) = false := by
    simp only [reduction, h, List.isEmpty_nil, ↓reduceIte]
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, hx]), indSetDec, kgDec_of_decodeKG_eq_none hx]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hxe := decodeKG_eq_some_iff.mp hx
    by_cases hl : bits.length = (pairs n).length
    · subst hxe
      set es := edgesOfBits n bits with hes_def
      have hd : cliqueToDensest (encodeKG k n bits) = bitEncode (n, es, k, k.choose 2) := by
        simp [cliqueToDensest, decodeKG_encodeKG, hl, hes_def]
      have hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun e he => edge_increasing he
      have hnd : es.Nodup := (wellFormed_edges n k bits).1
      have hne : (bitEncode (n, es, k, k.choose 2)).isEmpty = false := by
        rw [bitEncode_inst]; cases encodeNat n <;> rfl
      have hfk : firstFrame (afterFrame (afterFrame (bitEncode (n, es, k, k.choose 2)))) =
          encodeNat k := by rw [bitEncode_inst]; simp
      have hfn : firstFrame (bitEncode (n, es, k, k.choose 2)) = encodeNat n := by
        rw [bitEncode_inst]; simp
      have hz : (encodeNat k).isEmpty = true ↔ k = 0 := by
        rw [List.isEmpty_iff, ← decodeNat_eq_zero_iff, Computability.decode_encodeNat]
      have hsrc : indSetDec (encodeKG k n bits) = true ↔
          ∃ s, (toGraph n bits).IsNIndepSet k s := by
        rw [indSetDec, kgDec_encodeKG_eq_true, and_iff_right hl]
      apply Bool.eq_iff_iff.mpr
      rw [hsrc]
      simp only [reduction, hd, hne, hfk, hfn, Bool.false_eq_true, ↓reduceIte,
        Computability.decode_encodeNat]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [show (encodeNat 0).isEmpty = true from hz.mpr rfl, ↓reduceIte, yes_target,
          iff_true]
        exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
      · rw [ite_eq_right (by rw [hz]; exact hk0)]
        by_cases hkn : n < k
        · rw [ite_eq_left (by simpa using hkn)]
          change (∃ s, (toGraph n bits).IsNIndepSet k s) ↔ false = true
          simp only [Bool.false_eq_true, iff_false]
          rintro ⟨s, hs⟩
          have h1 := hs.2
          have h2 := Finset.card_le_univ s
          simp only [Fintype.card_fin] at h2
          omega
        · rw [ite_eq_right (by simpa using hkn)]
          have hbound : n + 4 * es.length ≤
              bnd (delimit (bitEncode (n, es, k, k.choose 2)) ++ encodeKG k n bits) := by
            have hle : es.length ≤ (pairs n).length := (edges_sublist n bits).length_le
            simp only [bnd, List.length_append, length_delimit, encodeKG, List.length_cons,
              List.length_replicate]
            omega
          rw [outBits_eq hbound]
          unfold cliqueUnitTwoIntervalDec
          rw [bitDecode_bitEncode]
          simp only [decide_eq_true_eq]
          rw [and_iff_right (target_wellFormed hes hnd (Nat.pos_of_ne_zero hk0) (by omega)),
            target_feasible_iff_nat hes, shift_iff hes, indep_iff hl]
    · rw [reject (by simp [cliqueToDensest, hx, hl])]
      subst hxe
      rw [indSetDec, Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
      exact fun h => hl h.1

/-- **SAT reduces to CLIQUE on unit 2-interval graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Francis, Gonçalves and Ochem (2015), Section 5; Garey and
Johnson (1979), [GT19]. -/
public theorem satDec_polyManyOneRed_cliqueUnitTwoInterval :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueUnitTwoIntervalDec :=
  (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    ⟨reduction, polyReduction, reduction_correct⟩

end Reduction

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval
