/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.List.GetD
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to filling two processors with chains of unit jobs

Given are a number `L`, `2 L` unit jobs, each with one of two processors, and arcs `(i, i + 1)`,
each asking that job `i + 1` starts no earlier than job `i` ends. The question is whether the jobs
can fill both processors from time `0` to time `L`.

`satDec_unitChainFilling` maps bit strings to such data in polynomial time, so that the answer is
yes exactly for the bit strings accepted by SAT (`Cslib.CookLevin.satDec`). It serves the scheduling
problems with chains of unit jobs on two processors: filling them means a makespan of at most `L`.

Source: for the underlying scheduling result, the NP-hardness of `P2|chains;p_i=1;fix_i|C_max`, see
J. A. Hoogeveen, S. L. van de Velde and B. Veltman (Discrete Applied Mathematics 55 (1994),
Theorem 2.7), following J. Błażewicz, J. K. Lenstra and A. H. G. Rinnooy Kan (Discrete Applied
Mathematics 5 (1983)). The reduction here, to this filling problem, was built independently, from
the reduction of SAT to EXACT COVER BY 3-SETS
(`ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainFilling

open Finset
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp.EmitClique (map_getD_range)
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec
  satDec_polyManyOneRed_exactCoverBy3Sets)

-- Take `m` triples of elements below `3 q`, with `q ≤ m`. Every triple gives a row of four labels:
-- its elements in increasing order, then an end label. The target list has two passes through the
-- labels: the first takes once every element that occurs, and the end label `q` times; the second
-- takes what is left of the rows. The rows can be merged into the target list exactly when there is
-- an exact cover, made of the triples whose end label goes to the first pass. The labels are then
-- written in two letters, up and down, which become unit jobs on the two processors. One long chain
-- occupies, at every time, the processor that the target list does not use.

-- `2 L` unit jobs on two processors: job `i` runs on the processor `p[i]`, and an arc `(i, j)` asks
-- that job `j` starts no earlier than job `i` ends. The data is `(L, p, arcs)`.
private abbrev Chains := ℕ × List ℕ × List (ℕ × ℕ)

-- There are `2 L` jobs, on the processors `1` and `2`, and distinct arcs `(i, i + 1)`.
private def Shaped (d : Chains) : Prop :=
  d.2.1.length = 2 * d.1 ∧ (∀ p ∈ d.2.1, p = 1 ∨ p = 2) ∧ d.2.2.Nodup ∧
    ∀ e ∈ d.2.2, e.2 = e.1 + 1 ∧ e.2 < 2 * d.1

-- The jobs can fill both processors from time `0` to time `L`.
private def Fills (d : Chains) : Prop :=
  ∃ s : ℕ → ℕ, (∀ i < 2 * d.1, s i < d.1) ∧
    (∀ i < 2 * d.1, ∀ j < 2 * d.1, d.2.1.getD i 0 = d.2.1.getD j 0 → s i = s j → i = j) ∧
    ∀ e ∈ d.2.2, s e.1 < s e.2

/-! ### Increasing functions -/

-- A function on `0, …, L - 1` with values below `L` that increases at every step is the identity.
private theorem eq_self_of_step {L : ℕ} {s : ℕ → ℕ} (hs : ∀ i < L, s i < L)
    (hi : ∀ i, i + 1 < L → s i < s (i + 1)) : ∀ i < L, s i = i := by
  intro i h
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hmono : StrictMono fun j : Fin (n + 1) => (⟨s j, hs j j.isLt⟩ : Fin (n + 1)) :=
    Fin.strictMono_iff_lt_succ.mpr fun j => hi j (Nat.succ_lt_succ j.isLt)
  exact congrArg Fin.val (congrFun hmono.eq_id ⟨i, h⟩)

-- The values of an increasing function below `t` are taken on an initial segment.
private theorem exists_cut (t : ℕ) : ∀ (W : ℕ) (h : ℕ → ℕ), (∀ r, r + 1 < W → h r < h (r + 1)) →
    ∃ c ≤ W, ∀ r < W, h r < t ↔ r < c
  | 0, _, _ => ⟨0, le_rfl, by simp⟩
  | W + 1, h, hi => by
    by_cases h0 : h 0 < t
    · obtain ⟨c, hc, hcut⟩ := exists_cut t W (fun r => h (r + 1)) fun r hr => hi _ (by omega)
      refine ⟨c + 1, by omega, fun r hr => ?_⟩
      cases r with
      | zero => exact iff_of_true h0 (by omega)
      | succ r => exact (hcut r (by omega)).trans (by omega)
    · refine ⟨0, Nat.zero_le _, fun r hr => iff_of_false ?_ (by omega)⟩
      induction r with
      | zero => exact h0
      | succ r ih =>
        have := hi r hr
        have := ih (by omega)
        omega

/-! ### Code words -/

-- The code word of the label `c ≤ D` has `2 D + 4` letters, half of them up and half down. All
-- letters `r ≤ D + 2` but `c + 2` are up.
private def up (D c r : ℕ) : Bool := decide (r ≤ D + 2 ∧ r ≠ c + 2)

-- The number of up letters minus the number of down letters among the first `n` ones.
private def height (D c n : ℕ) : ℤ := ∑ r ∈ range n, if up D c r then 1 else -1

private theorem height_eq {D c n : ℕ} (hc : c ≤ D) (hn : n ≤ 2 * D + 4) :
    height D c n =
      if n ≤ c + 2 then (n : ℤ) else if n ≤ D + 3 then (n : ℤ) - 2 else 2 * D + 4 - n := by
  induction n with
  | zero => simp [height]
  | succ n ih =>
    have := ih (by omega)
    unfold height at this ⊢
    rw [sum_range_succ, this]
    simp only [up, decide_eq_true_eq]
    split_ifs <;> push_cast <;> omega

private theorem height_nonneg {D c n : ℕ} (hc : c ≤ D) (hn : n ≤ 2 * D + 4) :
    0 ≤ height D c n ∧ (height D c n = 0 → n = 0 ∨ n = 2 * D + 4) := by
  rw [height_eq hc hn]
  split_ifs <;> omega

private theorem height_full {D c : ℕ} (hc : c ≤ D) : height D c (2 * D + 4) = 0 := by
  rw [height_eq hc le_rfl]
  split_ifs <;> push_cast <;> omega

private theorem up_inj {D c c' : ℕ} (hc : c ≤ D)
    (h : ∀ r < 2 * D + 4, up D c r = up D c' r) : c = c' := by
  have := h (c + 2) (by omega)
  simp only [up, decide_eq_decide] at this
  omega

/-! ### Blocks are not split -/

private theorem sum_blocks (G : ℕ → ℤ) (W T : ℕ) :
    ∑ x ∈ range (W * T), G x = ∑ a ∈ range T, ∑ r ∈ range W, G (W * a + r) :=
  T.rec (by simp) fun T ih => by rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private theorem block_div {W a r : ℕ} (hr : r < W) : (W * a + r) / W = a := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem block_mod {W a r : ℕ} (hr : r < W) : (W * a + r) % W = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem block_lt {W T a r : ℕ} (ha : a < T) (hr : r < W) : W * a + r < W * T := by
  have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt ha)
  rw [Nat.mul_succ] at this
  omega

-- Let the letters of the code words of `v 0, …, v (T - 1)` be placed one to one on equal letters of
-- the code words of `u 0, …, u (T - 1)`, in order within each code word. Then every code word
-- goes to one code word, of the same label, without gaps.
private theorem blocks_align {D W T : ℕ} (hW : W = 2 * D + 4) {u v f : ℕ → ℕ}
    (hu : ∀ a < T, u a ≤ D) (hv : ∀ a < T, v a ≤ D) (hf : ∀ x < W * T, f x < W * T)
    (hinj : ∀ x < W * T, ∀ y < W * T, f x = f y → x = y)
    (hup : ∀ x < W * T, up D (v (x / W)) (x % W) = up D (u (f x / W)) (f x % W))
    (hinc : ∀ a < T, ∀ r, r + 1 < W → f (W * a + r) < f (W * a + (r + 1))) :
    ∀ a < T, v a = u (f (W * a) / W) ∧ ∀ r < W, f (W * a + r) = W * (f (W * a) / W) + r := by
  have hW0 : 0 < W := by omega
  let χ (w : ℕ → ℕ) (x : ℕ) : ℤ := if up D (w (x / W)) (x % W) then 1 else -1
  have hχ (w : ℕ → ℕ) (a r : ℕ) (hr : r < W) :
      χ w (W * a + r) = if up D (w a) r then 1 else -1 := by
    simp only [χ, block_div hr, block_mod hr]
  have himg : (range (W * T)).image f = range (W * T) := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => ?_) (le_of_eq ?_)
    · exact mem_range.mpr (hf x (mem_range.mp hx))
    · rw [card_image_of_injOn fun x hx y hy h => ?_]
      exact hinj x (by simpa using hx) y (by simpa using hy) h
  -- The first `p` code words of `u` are balanced.
  have hzero (p : ℕ) (hp : p ≤ T) :
      ∑ x ∈ range (W * T), (if f x < W * p then χ v x else 0) = 0 := by
    calc
      _ = ∑ x ∈ range (W * T), if f x < W * p then χ u (f x) else 0 := by
        refine sum_congr rfl fun x hx => ?_
        simp only [χ, hup x (mem_range.mp hx)]
      _ = ∑ t ∈ (range (W * T)).image f, if t < W * p then χ u t else 0 := by
        rw [sum_image fun x hx y hy h => ?_]
        exact hinj x (by simpa using hx) y (by simpa using hy) h
      _ = ∑ t ∈ range (W * p), χ u t := by
        rw [himg, ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext t
        have := Nat.mul_le_mul_left W hp
        simp only [mem_filter, mem_range]
        omega
      _ = ∑ q ∈ range p, height D (u q) W := by
        rw [sum_blocks]
        refine sum_congr rfl fun q _ => sum_congr rfl fun r hr => ?_
        exact hχ u q r (mem_range.mp hr)
      _ = 0 := by
        refine sum_eq_zero fun q hq => ?_
        rw [hW]
        exact height_full (hu q (by have := mem_range.mp hq; omega))
  -- So every code word of `v` lies entirely before or entirely after them.
  have hside (p : ℕ) (hp : p ≤ T) (a : ℕ) (ha : a < T) :
      (∀ r < W, f (W * a + r) < W * p) ∨ ∀ r < W, W * p ≤ f (W * a + r) := by
    have hcut (a : ℕ) (ha : a < T) := exists_cut (W * p) W (fun r => f (W * a + r)) (hinc a ha)
    choose! c hc hcut using hcut
    have hsum : ∑ a ∈ range T, height D (v a) (c a) = 0 := by
      rw [← hzero p hp, sum_blocks]
      refine sum_congr rfl fun a ha => ?_
      have ha := mem_range.mp ha
      rw [← sum_filter, height]
      refine sum_congr ?_ fun r hr => (hχ v a r ?_).symm
      · ext r
        have := hc a ha
        have := hcut a ha r
        simp only [mem_filter, mem_range]
        omega
      · exact mem_range.mp (mem_filter.mp hr).1
    have hle (a : ℕ) (ha : a < T) := height_nonneg (hv a ha) ((hc a ha).trans_eq hW)
    rw [sum_eq_zero_iff_of_nonneg fun a ha => (hle a (mem_range.mp ha)).1] at hsum
    have h := (hle a ha).2 (hsum a (mem_range.mpr ha))
    rw [← hW] at h
    rcases h with h | h
    · exact .inr fun r hr => not_lt.mp fun hlt => by have := (hcut a ha r hr).mp hlt; omega
    · exact .inl fun r hr => (hcut a ha r hr).mpr (by omega)
  intro a ha
  have hdiv := Nat.div_add_mod (f (W * a)) W
  have hmod := Nat.mod_lt (f (W * a)) hW0
  have hq : f (W * a) / W < T := Nat.div_lt_of_lt_mul (hf _ (by simpa using block_lt ha hW0))
  obtain ⟨q, hqe⟩ : ∃ q, q = f (W * a) / W := ⟨_, rfl⟩
  rw [← hqe] at hdiv hq ⊢
  have hlow : ∀ r < W, W * q ≤ f (W * a + r) := by
    refine (hside q hq.le a ha).resolve_left fun h => ?_
    have : f (W * a) < W * q := h 0 hW0
    omega
  have hhigh : ∀ r < W, f (W * a + r) < W * (q + 1) := by
    refine (hside (q + 1) hq a ha).resolve_right fun h => ?_
    have : W * (q + 1) ≤ f (W * a) := h 0 hW0
    rw [Nat.mul_succ] at this
    omega
  have hgap : ∀ r < W, f (W * a + r) = W * q + r := by
    intro r hr
    have := eq_self_of_step (L := W) (s := fun r => f (W * a + r) - W * q) (fun r hr => by
      have := hlow r hr
      have := hhigh r hr
      rw [Nat.mul_succ] at this
      omega) (fun r hr => by
      have := hinc a ha r hr
      have := hlow r (by omega)
      omega) r hr
    have := hlow r hr
    omega
  refine ⟨up_inj (hv a ha) fun r hr => ?_, hgap⟩
  rw [← hW] at hr
  have := hup (W * a + r) (block_lt ha hr)
  rwa [hgap r hr, block_div hr, block_mod hr, block_div hr, block_mod hr] at this

/-! ### The chains of two lists of labels -/

-- The length of a code word.
private def width (D : ℕ) : ℕ := 2 * D + 4

-- The number of letters of `4 m` code words.
private def horizon (D m : ℕ) : ℕ := width D * (4 * m)

-- The jobs before `horizon D m` stand for the letters of the code words of `u`, the later ones for
-- those of the code words of `v`. An up letter of `v` runs on processor `1`, a down letter on
-- processor `2`. The letters of `u` run on the opposite processors.
private def proc (D m : ℕ) (u v : List ℕ) (i : ℕ) : ℕ :=
  if up D ((u ++ v).getD (i / width D) 0) (i % width D) = decide (i < horizon D m) then 2 else 1

-- One chain for `u`, and one chain for every four consecutive labels of `v`.
private def links (D m : ℕ) : List (ℕ × ℕ) :=
  ((List.range (2 * horizon D m)).filter fun i =>
    decide (i + 1 < horizon D m) || !decide ((i + 1) % (width D * 4) = 0)).map fun i => (i, i + 1)

private def chains (D m : ℕ) (u v : List ℕ) : Chains :=
  (horizon D m, (List.range (2 * horizon D m)).map (proc D m u v), links D m)

-- `π` places the `4 m` labels of `v` one to one on equal labels of `u`, in increasing order within
-- every four consecutive labels.
private def Places (m : ℕ) (u v : List ℕ) (π : ℕ → ℕ) : Prop :=
  (∀ a < 4 * m, π a < 4 * m ∧ v.getD a 0 = u.getD (π a) 0) ∧
    (∀ a < 4 * m, ∀ b < 4 * m, π a = π b → a = b) ∧
    ∀ a < 4 * m, a % 4 ≠ 3 → π a < π (a + 1)

section chains

variable {D m : ℕ} {u v : List ℕ}

private theorem width_pos : 0 < width D := Nat.succ_pos _

private theorem proc_or (i : ℕ) : proc D m u v i = 1 ∨ proc D m u v i = 2 := by
  unfold proc
  split
  · exact .inr rfl
  · exact .inl rfl

private theorem chains_getD {i : ℕ} (hi : i < 2 * horizon D m) :
    (chains D m u v).2.1.getD i 0 = proc D m u v i := by
  simp [chains, List.getD_eq_getElem?_getD, hi]

private theorem mem_links {i j : ℕ} : (i, j) ∈ links D m ↔ j = i + 1 ∧ i < 2 * horizon D m ∧
    (i + 1 < horizon D m ∨ (i + 1) % (width D * 4) ≠ 0) := by
  simp only [links, List.mem_map, List.mem_filter, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, rfl, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨i, h, rfl, rfl⟩

private theorem mod_row (a : ℕ) :
    (horizon D m + width D * a) % (width D * 4) = width D * (a % 4) := by
  rw [horizon, ← Nat.mul_add, Nat.mul_mod_mul_left, Nat.mul_add_mod]

private theorem links_lt {e : ℕ × ℕ} (he : e ∈ links D m) :
    e.2 = e.1 + 1 ∧ e.2 < 2 * horizon D m := by
  obtain ⟨i, j⟩ := e
  obtain ⟨rfl, hi, h⟩ := mem_links.mp he
  refine ⟨rfl, lt_of_le_of_ne hi fun hne => ?_⟩
  change i + 1 = 2 * horizon D m at hne
  rcases h with h | h
  · omega
  · apply h
    have := mod_row (D := D) (m := m) (4 * m)
    rw [← horizon, ← two_mul, ← hne] at this
    rw [this]
    simp

private theorem links_nodup : (links D m).Nodup :=
  (List.nodup_range.filter _).map fun _ _ h => congrArg Prod.fst h

private theorem link_in_block {a r : ℕ} (ha : a < 4 * m) (hr : r + 1 < width D) :
    (horizon D m + (width D * a + r), horizon D m + (width D * a + (r + 1))) ∈ links D m := by
  have : width D * a + r < horizon D m := block_lt ha (Nat.lt_of_succ_lt hr)
  refine mem_links.mpr ⟨rfl, by omega, .inr fun h => ?_⟩
  have := Nat.mod_mul_right_mod (horizon D m + (width D * a + r) + 1) (width D) 4
  rw [h, horizon, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc, ← Nat.mul_add,
    block_mod hr] at this
  simp at this

private theorem link_blocks {a : ℕ} (ha : a < 4 * m) (h4 : a % 4 ≠ 3) :
    (horizon D m + (width D * a + (width D - 1)), horizon D m + width D * (a + 1)) ∈
      links D m := by
  have hW : 0 < width D := width_pos
  have : width D * a + (width D - 1) < horizon D m := block_lt ha (Nat.sub_lt hW Nat.one_pos)
  have he : horizon D m + width D * (a + 1) = horizon D m + (width D * a + (width D - 1)) + 1 := by
    rw [Nat.mul_succ]
    omega
  refine mem_links.mpr ⟨he, by omega, .inr ?_⟩
  rw [← he, mod_row]
  exact Nat.mul_ne_zero hW.ne' (by omega)

private theorem row_cases {i : ℕ} (hL : horizon D m ≤ i) (hi : i < 2 * horizon D m) :
    ∃ a < 4 * m, ∃ r < width D, i = horizon D m + (width D * a + r) := by
  refine ⟨(i - horizon D m) / width D, Nat.div_lt_of_lt_mul (?_ : _ < horizon D m),
    (i - horizon D m) % width D, Nat.mod_lt _ width_pos, ?_⟩
  · omega
  · rw [Nat.div_add_mod]
    omega

private theorem links_cases {i j : ℕ} (h : (i, j) ∈ links D m) : j = i + 1 ∧ (j < horizon D m ∨
    ∃ a < 4 * m, ∃ r < width D, i = horizon D m + (width D * a + r) ∧
      (r + 1 = width D → a % 4 ≠ 3)) := by
  obtain ⟨rfl, hi, h⟩ := mem_links.mp h
  refine ⟨rfl, or_iff_not_imp_left.mpr fun hlt => ?_⟩
  replace h := h.resolve_left hlt
  have hne : i + 1 ≠ horizon D m := by
    intro he
    apply h
    have := mod_row (D := D) (m := m) 0
    rwa [Nat.mul_zero, Nat.add_zero, ← he] at this
  obtain ⟨a, ha, r, hr, rfl⟩ := row_cases (by omega) hi
  refine ⟨a, ha, r, hr, rfl, fun hW h4 => h ?_⟩
  rw [Nat.add_assoc, Nat.add_assoc, hW, ← Nat.mul_succ, mod_row, show a.succ % 4 = 0 by omega,
    Nat.mul_zero]

private theorem proc_clock {a r : ℕ} (hu : u.length = 4 * m) (ha : a < 4 * m) (hr : r < width D) :
    proc D m u v (width D * a + r) = if up D (u.getD a 0) r then 2 else 1 := by
  have : width D * a + r < horizon D m := block_lt ha hr
  rw [proc, block_div hr, block_mod hr, List.getD_append _ _ _ _ (by omega)]
  simp [this]

private theorem proc_row {a r : ℕ} (hu : u.length = 4 * m) (hr : r < width D) :
    proc D m u v (horizon D m + (width D * a + r)) = if up D (v.getD a 0) r then 1 else 2 := by
  rw [proc, horizon, ← Nat.add_assoc, ← Nat.mul_add, block_div hr, block_mod hr,
    List.getD_append_right _ _ _ _ (by omega), hu, Nat.add_sub_cancel_left]
  have : ¬ width D * (4 * m + a) + r < width D * (4 * m) := by
    rw [Nat.mul_add]
    omega
  cases up D (v.getD a 0) r <;> simp [this]

private theorem places_of_fills (hu : u.length = 4 * m) (huD : ∀ a, u.getD a 0 ≤ D)
    (hvD : ∀ a, v.getD a 0 ≤ D) (h : Fills (chains D m u v)) : ∃ π, Places m u v π := by
  obtain ⟨s, hlt, hs, harc⟩ := h
  change ∀ i < 2 * horizon D m, s i < horizon D m at hlt
  replace hs : ∀ i < 2 * horizon D m, ∀ j < 2 * horizon D m,
      proc D m u v i = proc D m u v j → s i = s j → i = j := fun i hi j hj h =>
    hs i hi j hj (by rw [chains_getD hi, chains_getD hj, h])
  have hW : 0 < width D := width_pos
  have hclock : ∀ i < horizon D m, s i = i :=
    eq_self_of_step (fun i hi => hlt i (by omega)) fun i hi =>
      harc (i, i + 1) (mem_links.mpr ⟨rfl, by omega, .inl hi⟩)
  have hf : ∀ x < horizon D m, s (horizon D m + x) < horizon D m := fun x _ => hlt _ (by omega)
  have hrow (x : ℕ) := proc_row (v := v) (a := x / width D) hu (Nat.mod_lt x hW)
  simp only [Nat.div_add_mod] at hrow
  have hup : ∀ x < horizon D m, up D (v.getD (x / width D) 0) (x % width D) =
      up D (u.getD (s (horizon D m + x) / width D) 0) (s (horizon D m + x) % width D) := by
    intro x hx
    by_contra hne
    have h := proc_clock (v := v) hu (Nat.div_lt_of_lt_mul (hf x hx))
      (Nat.mod_lt (s (horizon D m + x)) hW)
    rw [Nat.div_add_mod] at h
    have := hs _ (by have := hf x hx; omega) (horizon D m + x) (by omega) (by
      rw [h, hrow]
      revert hne
      cases up D (v.getD (x / width D) 0) (x % width D) <;>
        cases up D (u.getD (s (horizon D m + x) / width D) 0) (s (horizon D m + x) % width D) <;>
          simp) (hclock _ (hf x hx))
    have := hf x hx
    omega
  have hinj : ∀ x < horizon D m, ∀ y < horizon D m,
      s (horizon D m + x) = s (horizon D m + y) → x = y := by
    intro x hx y hy h
    have := hs (horizon D m + x) (by omega) (horizon D m + y) (by omega) (by
      rw [hrow, hrow, hup x hx, hup y hy, h]) h
    omega
  have key := blocks_align (W := width D) (T := 4 * m) (u := fun a => u.getD a 0)
    (v := fun a => v.getD a 0) (f := fun x => s (horizon D m + x)) rfl (fun a _ => huD a)
    (fun a _ => hvD a) hf hinj hup fun a ha r hr => harc _ (link_in_block ha hr)
  refine ⟨fun a => s (horizon D m + width D * a) / width D, fun a ha =>
    ⟨Nat.div_lt_of_lt_mul (hf _ (block_lt (r := 0) ha hW)), (key a ha).1⟩,
    fun a ha b hb h => ?_, fun a ha h4 => ?_⟩
  · have h₁ := (key a ha).2 0 hW
    have h₂ := (key b hb).2 0 hW
    dsimp only at h h₁ h₂
    rw [h, ← h₂] at h₁
    exact Nat.eq_of_mul_eq_mul_left hW (hinj _ (block_lt ha hW) _ (block_lt hb hW) h₁)
  · have h₁ := (key a ha).2 (width D - 1) (by omega)
    have h₂ := (key (a + 1) (by omega)).2 0 hW
    have h₃ := harc _ (link_blocks ha h4)
    dsimp only at h₁ h₂ h₃ ⊢
    rw [Nat.add_zero, Nat.add_zero] at h₂
    rw [h₁, h₂] at h₃
    exact lt_of_mul_lt_mul_left (Nat.lt_of_add_right_lt h₃) (Nat.zero_le _)

private theorem fills_of_places (hu : u.length = 4 * m) {π : ℕ → ℕ} (hπ : Places m u v π) :
    Fills (chains D m u v) := by
  obtain ⟨hlab, hinj, hstep⟩ := hπ
  have hW : 0 < width D := width_pos
  let s (i : ℕ) : ℕ := if i < horizon D m then i else
    width D * π ((i - horizon D m) / width D) + (i - horizon D m) % width D
  have s_clock {i : ℕ} (hi : i < horizon D m) : s i = i := by simp [s, hi]
  have s_row {a r : ℕ} (hr : r < width D) :
      s (horizon D m + (width D * a + r)) = width D * π a + r := by
    simp only [s, Nat.add_sub_cancel_left, block_div hr, block_mod hr]
    rw [ite_eq_right (by omega)]
  have clash {i a r : ℕ} (hr : r < width D) (ha : a < 4 * m) (hi : i < horizon D m)
      (hp : proc D m u v i = proc D m u v (horizon D m + (width D * a + r)))
      (h : s i = s (horizon D m + (width D * a + r))) : False := by
    rw [s_clock hi, s_row hr] at h
    rw [h, proc_clock hu (hlab a ha).1 hr, proc_row hu hr, (hlab a ha).2] at hp
    split at hp <;> omega
  refine ⟨s, fun i hi => ?_, fun i hi j hj hp h => ?_, ?_⟩
  · change i < 2 * horizon D m at hi
    change s i < horizon D m
    rcases lt_or_ge i (horizon D m) with h | h
    · rwa [s_clock h]
    · obtain ⟨a, ha, r, hr, rfl⟩ := row_cases h hi
      rw [s_row hr]
      exact block_lt (hlab a ha).1 hr
  · rw [chains_getD hi, chains_getD hj] at hp
    rcases lt_or_ge i (horizon D m) with h₁ | h₁ <;> rcases lt_or_ge j (horizon D m) with h₂ | h₂
    · rwa [s_clock h₁, s_clock h₂] at h
    · obtain ⟨a, ha, r, hr, rfl⟩ := row_cases h₂ hj
      exact (clash hr ha h₁ hp h).elim
    · obtain ⟨a, ha, r, hr, rfl⟩ := row_cases h₁ hi
      exact (clash hr ha h₂ hp.symm h.symm).elim
    · obtain ⟨a, ha, r, hr, rfl⟩ := row_cases h₁ hi
      obtain ⟨b, hb, t, ht, rfl⟩ := row_cases h₂ hj
      rw [s_row hr, s_row ht] at h
      have hab := congrArg (· / width D) h
      have hrt := congrArg (· % width D) h
      simp only [block_div, block_mod, hr, ht] at hab hrt
      rw [hinj a ha b hb hab, hrt]
  · rintro ⟨i, j⟩ he
    obtain ⟨rfl, h | ⟨a, ha, r, hr, rfl, h4⟩⟩ := links_cases he <;> dsimp only
    · rw [s_clock h, s_clock (by omega)]
      exact Nat.lt_succ_self i
    · rw [s_row hr]
      rcases Nat.lt_or_eq_of_le hr with hr' | hr'
      · rw [Nat.add_assoc, Nat.add_assoc, s_row hr']
        exact Nat.lt_succ_self _
      · have he : horizon D m + (width D * a + r) + 1 =
            horizon D m + (width D * (a + 1) + 0) := by
          rw [Nat.mul_succ]
          omega
        rw [he, s_row hW]
        exact block_lt (hstep a ha (h4 hr')) hr

end chains

/-! ### Entries of lists -/

private theorem card_getD {α : Type} (l : List α) (d : α) (p : α → Bool) :
    #{i ∈ range l.length | p (l.getD i d)} = (l.filter p).length := by
  conv_rhs => rw [← map_getD_range l d, List.filter_map, List.length_map]
  rfl

private theorem count_getD {α : Type} [DecidableEq α] (l : List α) (d c : α) :
    #{i ∈ range l.length | l.getD i d = c} = l.count c := by
  rw [List.count_eq_length_filter, ← card_getD l d]
  simp

private theorem card_le_count {l : List ℕ} {c : ℕ} {A : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b)
    (h : ∀ a ∈ A, f a < l.length ∧ l.getD (f a) 0 = c) : #A ≤ l.count c := by
  rw [← count_getD l 0]
  refine card_le_card_of_injOn f (fun a ha => ?_) hf
  have := h a ha
  simp_all

-- The list with `n c` copies of every entry `c` of `l`.
private def runs (l : List ℕ) (n : ℕ → ℕ) : List ℕ := l.flatMap fun c => List.replicate (n c) c

private theorem count_runs {l : List ℕ} (hl : l.Nodup) (n : ℕ → ℕ) (c : ℕ) :
    (runs l n).count c = if c ∈ l then n c else 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    have := ih hl.2
    rw [runs] at this ⊢
    rw [List.flatMap_cons, List.count_append, this, List.count_replicate]
    by_cases hx : x = c
    · subst hx
      simp [hl.1]
    · simp [hx, Ne.symm hx]

private theorem runs_sorted {l : List ℕ} (hl : l.Pairwise (· < ·)) (n : ℕ → ℕ) :
    (runs l n).Pairwise (· ≤ ·) := by
  rw [runs, List.pairwise_flatMap]
  refine ⟨fun a _ => List.pairwise_replicate.mpr (.inr le_rfl), hl.imp fun h x hx y hy => ?_⟩
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  exact h.le

/-! ### The labels of a system of triples -/

-- For `m` triples of elements below `3 q`: the elements, and the end label `3 m`.
private def labels (q m : ℕ) : List ℕ :=
  (List.range (3 * m + 1)).filter fun c => decide (c < 3 * q) || decide (c = 3 * m)

private def inRow (m : ℕ) (s : List ℕ) (c : ℕ) : Bool := decide (c = 3 * m) || decide (c ∈ s)

-- The elements of the triple `s` in increasing order, then the end label.
private def row (q m : ℕ) (s : List ℕ) : List ℕ := (labels q m).filter (inRow m s)

-- The rows of all the triples, one after the other.
private def rows (q : ℕ) (C : List (List ℕ)) : List ℕ :=
  (List.range (4 * C.length)).map fun a =>
    (row q C.length (C.getD (a / 4) [])).getD (a % 4) 0

-- The number of rows with the label `c`.
private def occ (C : List (List ℕ)) (c : ℕ) : ℕ := (C.filter fun s => inRow C.length s c).length

-- The first pass takes the label `c` this many times, or as often as it occurs if that is less.
private def quota (q m c : ℕ) : ℕ := if c = 3 * m then q else 1

-- The two passes of the target list.
private def pass₁ (q : ℕ) (C : List (List ℕ)) : List ℕ :=
  runs (labels q C.length) fun c => min (occ C c) (quota q C.length c)

private def pass₂ (q : ℕ) (C : List (List ℕ)) : List ℕ :=
  runs (labels q C.length) fun c => occ C c - quota q C.length c

private def target (q : ℕ) (C : List (List ℕ)) : List ℕ := pass₁ q C ++ pass₂ q C

-- Well-formed with at least `q` triples: the reduction sends the other instances to a fixed
-- no-instance.
private def good (q : ℕ) (C : List (List ℕ)) : Bool :=
  decide (q ≤ C.length) &&
    decide ((C.filter fun s => !(decide (s.length = 3) &&
      decide ((row q C.length s).length = 4))).length = 0)

private theorem mem_labels {q m c : ℕ} (hq : q ≤ m) :
    c ∈ labels q m ↔ c < 3 * q ∨ c = 3 * m := by
  simp only [labels, List.mem_filter, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem labels_sorted (q m : ℕ) : (labels q m).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem mem_row {q m c : ℕ} {s : List ℕ} (hq : q ≤ m) :
    c ∈ row q m s ↔ c = 3 * m ∨ c < 3 * q ∧ c ∈ s := by
  simp only [row, inRow, List.mem_filter, mem_labels hq, Bool.or_eq_true, decide_eq_true_eq]
  tauto

private theorem row_sorted (q m : ℕ) (s : List ℕ) : (row q m s).Pairwise (· < ·) :=
  (labels_sorted q m).filter _

private theorem labels_nodup (q m : ℕ) : (labels q m).Nodup :=
  (labels_sorted q m).imp Nat.ne_of_lt

private theorem row_nodup (q m : ℕ) (s : List ℕ) : (row q m s).Nodup :=
  (labels_nodup q m).filter _

private theorem row_length {q m : ℕ} (hq : q ≤ m) (s : List ℕ) :
    (row q m s).length = #{c ∈ s.toFinset | c < 3 * q} + 1 := by
  rw [← List.toFinset_card_of_nodup (row_nodup q m s),
    ← card_insert_of_notMem (a := 3 * m) (by simp; omega)]
  congr 1
  ext c
  simp only [List.mem_toFinset, mem_row hq, mem_insert, mem_filter]
  tauto

private theorem good_iff (q : ℕ) (C : List (List ℕ)) :
    good q C = true ↔ q ≤ C.length ∧ ExactCoverBy3Sets.WellFormed (q, C) := by
  have h (s : List ℕ) (hq : q ≤ C.length) :
      (s.length = 3 ∧ (row q C.length s).length = 4) ↔
        s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < 3 * q := by
    refine and_congr_right fun hs => ?_
    rw [row_length hq]
    constructor
    · intro h
      have h₁ := card_filter_le s.toFinset (· < 3 * q)
      have h₂ := s.toFinset_card_le
      refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp (?_ : #s.toFinset = s.length), ?_⟩
      · omega
      · have := card_filter_eq_iff.mp (show #{c ∈ s.toFinset | c < 3 * q} = #s.toFinset by omega)
        exact fun x hx => this x (List.mem_toFinset.mpr hx)
    · rintro ⟨h₁, h₂⟩
      rw [filter_true_of_mem fun x hx => h₂ x (List.mem_toFinset.mp hx),
        List.toFinset_card_of_nodup h₁, hs]
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff,
    List.filter_eq_nil_iff, Bool.not_eq_true, Bool.not_eq_false', ExactCoverBy3Sets.WellFormed]
  exact and_congr_right fun hq => forall₂_congr fun s _ => h s hq

section cover

variable {q : ℕ} {C : List (List ℕ)}

private theorem wf_getD (h : ExactCoverBy3Sets.WellFormed (q, C)) {j : ℕ} (hj : j < C.length) :
    #(C.getD j []).toFinset = 3 ∧ ∀ x ∈ C.getD j [], x < 3 * q := by
  obtain ⟨h₁, h₂, h₃⟩ := h (C.getD j []) (by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj)
  exact ⟨by rw [List.toFinset_card_of_nodup h₂, h₁], h₃⟩

private theorem good_facts (h : good q C = true) :
    q ≤ C.length ∧ ∀ j < C.length, (row q C.length (C.getD j [])).length = 4 := by
  obtain ⟨hq, hw⟩ := (good_iff q C).mp h
  refine ⟨hq, fun j hj => ?_⟩
  obtain ⟨h₁, h₂⟩ := wf_getD hw hj
  rw [row_length hq, filter_true_of_mem fun x hx => h₂ x (List.mem_toFinset.mp hx), h₁]

private theorem rows_length : (rows q C).length = 4 * C.length := by simp [rows]

private theorem rows_getD {j k : ℕ} (hj : j < C.length) (hk : k < 4) :
    (rows q C).getD (4 * j + k) 0 = (row q C.length (C.getD j [])).getD k 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [rows_length]; omega)]
  simp only [rows, List.getElem_map, List.getElem_range]
  rw [show (4 * j + k) / 4 = j by omega, show (4 * j + k) % 4 = k by omega]

private theorem rows_lt (h : good q C = true) {a : ℕ} (ha : a < 4 * C.length) (h4 : a % 4 ≠ 3) :
    (rows q C).getD a 0 < (rows q C).getD (a + 1) 0 := by
  have hl := (good_facts h).2 (a / 4) (by omega)
  have h₁ := rows_getD (q := q) (C := C) (j := a / 4) (k := a % 4) (by omega) (by omega)
  have h₂ := rows_getD (q := q) (C := C) (j := a / 4) (k := a % 4 + 1) (by omega) (by omega)
  rw [Nat.div_add_mod] at h₁
  rw [← Nat.add_assoc, Nat.div_add_mod] at h₂
  have hk : a % 4 + 1 < (row q C.length (C.getD (a / 4) [])).length := by omega
  rw [h₁, h₂, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk)]
  exact List.pairwise_iff_getElem.mp (row_sorted _ _ _) _ _ _ _ (Nat.lt_succ_self _)

-- A row has a label at most once, so the places of `c` in `rows` correspond to the rows with `c`.
private theorem card_cells (h : good q C = true) (c : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #{a ∈ range (4 * C.length) | (rows q C).getD a 0 = c ∧ P (a / 4)} =
      #{j ∈ range C.length | c ∈ row q C.length (C.getD j []) ∧ P j} := by
  obtain ⟨hq, hw⟩ := good_facts h
  have hcell {a : ℕ} (ha : a < 4 * C.length) : (rows q C).getD a 0 =
      (row q C.length (C.getD (a / 4) []))[a % 4]'(by
        rw [hw _ (by omega)]
        exact Nat.mod_lt _ (by decide)) := by
    have := rows_getD (q := q) (C := C) (j := a / 4) (k := a % 4) (by omega) (by omega)
    rw [Nat.div_add_mod] at this
    rw [this, List.getD_eq_getElem]
  refine card_bij (fun a _ => a / 4) (fun a ha => ?_) (fun a ha b hb hab => ?_) fun j hj => ?_
  · simp only [mem_filter, mem_range] at ha ⊢
    refine ⟨by omega, ?_, ha.2.2⟩
    rw [← ha.2.1, hcell ha.1]
    exact List.getElem_mem _
  · simp only [mem_filter, mem_range] at ha hb
    have he := (hcell ha.1).symm.trans (ha.2.1.trans (hb.2.1.symm.trans (hcell hb.1)))
    simp only [hab] at he
    rw [(row_nodup _ _ _).getElem_inj_iff] at he
    omega
  · simp only [mem_filter, mem_range] at hj
    obtain ⟨hj, hc, hP⟩ := hj
    obtain ⟨k, hk', hck⟩ := List.getElem_of_mem hc
    have hk : k < 4 := hk'.trans_eq (hw j hj)
    refine ⟨4 * j + k, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_, by rwa [show (4 * j + k) / 4 = j by omega]⟩
    rw [rows_getD hj hk, List.getD_eq_getElem _ _ hk', hck]

private theorem occ_eq {c : ℕ} (hc : c ∈ labels q C.length) :
    occ C c = #{j ∈ range C.length | c ∈ row q C.length (C.getD j [])} := by
  rw [occ, ← card_getD C []]
  refine congrArg card (filter_congr fun j _ => ?_)
  rw [row, List.mem_filter, and_iff_right hc]

private theorem count_target (h : good q C = true) (c : ℕ) :
    (target q C).count c = (rows q C).count c := by
  have hnd := labels_nodup q C.length
  have hcells := card_cells h c fun _ => True
  simp only [and_true] at hcells
  rw [← count_getD (rows q C) 0, rows_length, hcells, target, List.count_append, pass₁, pass₂,
    count_runs hnd, count_runs hnd]
  split
  · rename_i hc
    rw [← occ_eq hc]
    omega
  · rename_i hc
    rw [Nat.add_zero, eq_comm, card_eq_zero, filter_eq_empty_iff]
    exact fun j _ hj => hc (List.mem_filter.mp hj).1

private theorem target_perm (h : good q C = true) : (rows q C).Perm (target q C) :=
  List.perm_iff_count.mpr fun c => (count_target h c).symm

private theorem target_length (h : good q C = true) : (target q C).length = 4 * C.length := by
  rw [← (target_perm h).length_eq, rows_length]

-- Counting the pairs of an element and a triple of `S` that contains it.
private theorem sum_card_cover (h : ExactCoverBy3Sets.WellFormed (q, C)) {S : Finset ℕ}
    (hS : S ⊆ range C.length) :
    ∑ x ∈ range (3 * q), #{j ∈ S | x ∈ C.getD j []} = 3 * #S := by
  refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun x j => x ∈ C.getD j []).trans
    ((sum_const_nat fun j hj => ?_).trans (Nat.mul_comm _ _))
  obtain ⟨h₁, h₂⟩ := wf_getD h (mem_range.mp (hS hj))
  refine (congrArg card ?_).trans h₁
  ext x
  simp only [mem_bipartiteBelow, mem_range, List.mem_toFinset, and_iff_right_iff_imp]
  exact h₂ x

private theorem card_cover (h : ExactCoverBy3Sets.WellFormed (q, C)) {S : Finset ℕ}
    (hS : S ⊆ range C.length) (hx : ∀ x < 3 * q, #{j ∈ S | x ∈ C.getD j []} = 1) : #S = q := by
  have := sum_card_cover h hS
  rw [sum_congr rfl fun x hx' => hx x (mem_range.mp hx'), sum_const, card_range, smul_eq_mul,
    Nat.mul_one] at this
  omega

private theorem row_last (h : good q C = true) {j : ℕ} (hj : j < C.length) :
    (rows q C).getD (4 * j + 3) 0 = 3 * C.length := by
  obtain ⟨hq, hw⟩ := good_facts h
  have hl := hw j hj
  rw [rows_getD hj (by decide), List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem ((mem_row hq (s := C.getD j [])).mpr (.inl rfl))
  have hle := (mem_row hq).mp (List.getElem_mem (show 3 < (row q C.length (C.getD j [])).length by
    omega))
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · have := List.pairwise_iff_getElem.mp (row_sorted q C.length (C.getD j [])) k 3 hk (by omega) h3
    omega
  · obtain rfl : k = 3 := by omega
    exact he

-- The triples whose end label is taken in the first pass form an exact cover.
private theorem cover_of_places (h : good q C = true) {π : ℕ → ℕ}
    (hπ : Places C.length (target q C) (rows q C) π) :
    ∃ S ⊆ range C.length, ∀ x < 3 * q, #{j ∈ S | x ∈ C.getD j []} = 1 := by
  obtain ⟨hq, hw⟩ := good_facts h
  obtain ⟨hlab, hinj, hstep⟩ := hπ
  have hT := target_length h
  have hnd := labels_nodup q C.length
  rw [target, List.length_append] at hT
  have hle {j k : ℕ} (hj : j < C.length) (hk : k < 4) : π (4 * j + k) ≤ π (4 * j + 3) := by
    have h₀ : π (4 * j + 0) < π (4 * j + 1) := hstep (4 * j) (by omega) (by omega)
    have h₁ : π (4 * j + 1) < π (4 * j + 2) := hstep (4 * j + 1) (by omega) (by omega)
    have h₂ : π (4 * j + 2) < π (4 * j + 3) := hstep (4 * j + 2) (by omega) (by omega)
    interval_cases k <;> omega
  refine ⟨{j ∈ range C.length | π (4 * j + 3) < (pass₁ q C).length}, filter_subset _ _, ?_⟩
  have hsize : q ≤ #{j ∈ range C.length | π (4 * j + 3) < (pass₁ q C).length} := by
    have h₁ := card_filter_add_card_filter_not (s := range C.length)
      (fun j => π (4 * j + 3) < (pass₁ q C).length)
    have h₂ := card_le_count (l := pass₂ q C) (c := 3 * C.length)
      (A := {j ∈ range C.length | ¬ π (4 * j + 3) < (pass₁ q C).length})
      (f := fun j => π (4 * j + 3) - (pass₁ q C).length) (fun a ha b hb hab => ?_) fun a ha => ?_
    · rw [pass₂, count_runs hnd, ite_eq_left ((mem_labels hq).mpr (.inr rfl)), quota,
        ite_eq_left rfl] at h₂
      have : occ C (3 * C.length) ≤ C.length := List.length_filter_le _ _
      rw [card_range] at h₁
      omega
    · simp only [mem_filter, mem_range] at ha hb
      have := hinj (4 * a + 3) (by omega) (4 * b + 3) (by omega) (by omega)
      omega
    · simp only [mem_filter, mem_range] at ha
      obtain ⟨h₁, h₂⟩ := hlab (4 * a + 3) (by omega)
      refine ⟨by omega, ?_⟩
      rw [← row_last h ha.1, h₂, target, List.getD_append_right _ _ _ _ (by omega)]
  have hone : ∀ x ∈ range (3 * q), #{j ∈ {j ∈ range C.length |
      π (4 * j + 3) < (pass₁ q C).length} | x ∈ C.getD j []} ≤ 1 := by
    intro x hx
    have hx := mem_range.mp hx
    have hcount : (pass₁ q C).count x ≤ 1 := by
      rw [pass₁, count_runs hnd, quota, ite_eq_right (show x ≠ 3 * C.length by omega)]
      split <;> omega
    refine le_trans (card_le_count (f := fun j =>
      π (4 * j + (row q C.length (C.getD j [])).idxOf x)) (fun a ha b hb hab => ?_)
        fun a ha => ?_) hcount
    all_goals
      simp only [mem_filter, mem_range] at ha
      have hxa' := List.idxOf_lt_length_of_mem ((mem_row hq (s := C.getD a [])).mpr
        (.inr ⟨hx, ha.2⟩))
      have hxa := hxa'.trans_eq (hw a ha.1.1)
    · simp only [mem_filter, mem_range] at hb
      have hxb := List.idxOf_lt_length_of_mem ((mem_row hq (s := C.getD b [])).mpr
        (.inr ⟨hx, hb.2⟩))
      rw [hw b hb.1.1] at hxb
      have := hinj _ (by omega) _ (by omega) hab
      omega
    · have hlt := (hle ha.1.1 hxa).trans_lt ha.1.2
      refine ⟨hlt, ?_⟩
      have := (hlab (4 * a + (row q C.length (C.getD a [])).idxOf x) (by omega)).2
      rw [rows_getD ha.1.1 hxa, target, List.getD_append _ _ _ _ hlt] at this
      rw [← this, List.getD_eq_getElem _ _ hxa', List.getElem_idxOf]
  have hsum := sum_card_cover ((good_iff q C).mp h).2
    (filter_subset (fun j => π (4 * j + 3) < (pass₁ q C).length) _)
  have hall := (sum_eq_sum_iff_of_le hone).mp (le_antisymm (sum_le_sum hone) (by
    rw [hsum, sum_const, card_range, smul_eq_mul]
    omega))
  exact fun x hx => hall x (mem_range.mpr hx)

private theorem places_of_cover (h : good q C = true) {S : Finset ℕ} (hS : S ⊆ range C.length)
    (hx : ∀ x < 3 * q, #{j ∈ S | x ∈ C.getD j []} = 1) :
    ∃ π, Places C.length (target q C) (rows q C) π := by
  obtain ⟨hq, hw⟩ := good_facts h
  have hnd := labels_nodup q C.length
  have hsize : #S = q := card_cover ((good_iff q C).mp h).2 hS hx
  -- In the rows of `S` every label occurs as often as in the first pass.
  have hfirst (c : ℕ) (hc : c ∈ labels q C.length) :
      #{j ∈ range C.length | c ∈ row q C.length (C.getD j []) ∧ j ∈ S} = quota q C.length c := by
    have he : {j ∈ range C.length | c ∈ row q C.length (C.getD j []) ∧ j ∈ S} =
        {j ∈ S | c = 3 * C.length ∨ c < 3 * q ∧ c ∈ C.getD j []} := by
      ext j
      have := @hS j
      simp only [mem_filter, mem_row hq]
      tauto
    rw [he, quota]
    rcases (mem_labels hq).mp hc with hc | rfl
    · rw [ite_eq_right (by omega), ← hx c hc]
      refine congrArg card (filter_congr fun j _ => ?_)
      have : c ≠ 3 * C.length := by omega
      tauto
    · simp [hsize]
  let key (a : ℕ) : ℕ × Bool := ((rows q C).getD a 0, decide (a / 4 ∈ S))
  let κ := (List.range (4 * C.length)).map key
  let τ := (pass₁ q C).map (·, true) ++ (pass₂ q C).map (·, false)
  have hκ {a : ℕ} (ha : a < κ.length) : κ[a] = key a := by simp [κ]
  have hκl : κ.length = 4 * C.length := by simp [κ]
  have hτ : τ.map Prod.fst = target q C := by
    simp [τ, target, List.map_map, Function.comp_def]
  have hperm : κ.Perm τ := by
    rw [List.perm_iff_count]
    rintro ⟨c, b⟩
    have hcount : κ.count (c, b) =
        #{j ∈ range C.length | c ∈ row q C.length (C.getD j []) ∧ decide (j ∈ S) = b} := by
      rw [← card_cells h c fun j => decide (j ∈ S) = b, ← count_getD κ (0, false), hκl]
      refine congrArg card (filter_congr fun a ha => ?_)
      rw [List.getD_eq_getElem _ _ (hκl.symm ▸ mem_range.mp ha), hκ, Prod.mk.injEq]
    have hsplit := card_filter_add_card_filter_not
      (s := {j ∈ range C.length | c ∈ row q C.length (C.getD j [])}) (· ∈ S)
    rw [filter_filter, filter_filter] at hsplit
    have h₁ : (pass₁ q C).count c = if c ∈ labels q C.length then
        min (occ C c) (quota q C.length c) else 0 := count_runs hnd _ _
    have h₂ : (pass₂ q C).count c = if c ∈ labels q C.length then
        occ C c - quota q C.length c else 0 := count_runs hnd _ _
    have inj (b : Bool) : Function.Injective fun c : ℕ => (c, b) := fun _ _ h =>
      congrArg Prod.fst h
    rw [hcount, List.count_append]
    by_cases hc : c ∈ labels q C.length
    · rw [ite_eq_left hc] at h₁ h₂
      rw [← occ_eq hc, hfirst c hc] at hsplit
      cases b
      · rw [List.count_eq_zero.mpr (by simp), Nat.zero_add,
          List.count_map_of_injective _ _ (inj false), h₂]
        simp only [decide_eq_false_iff_not]
        omega
      · rw [List.count_eq_zero (l := (pass₂ q C).map _) |>.mpr (by simp), Nat.add_zero,
          List.count_map_of_injective _ _ (inj true), h₁]
        simp only [decide_eq_true_eq]
        rw [hfirst c hc]
        omega
    · rw [ite_eq_right hc, List.count_eq_zero] at h₁ h₂
      rw [List.count_eq_zero.mpr (by simp [h₁]), List.count_eq_zero.mpr (by simp [h₂]),
        card_eq_zero, filter_eq_empty_iff]
      exact fun j _ hj => hc (List.mem_filter.mp hj.1).1
  have hsort : τ.Pairwise fun x y => x.2 = y.2 → x.1 ≤ y.1 := by
    have h₁ : (pass₁ q C).Pairwise (· ≤ ·) := runs_sorted (labels_sorted q C.length) _
    have h₂ : (pass₂ q C).Pairwise (· ≤ ·) := runs_sorted (labels_sorted q C.length) _
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (h₁.imp ?_),
      List.pairwise_map.mpr (h₂.imp ?_), by simp⟩ <;> exact fun h _ => h
  have hτl : τ.length = 4 * C.length := by rw [← hperm.length_eq, hκl]
  let π (a : ℕ) : ℕ := if ha : a < κ.length then hperm.idxBij ⟨a, ha⟩ else 0
  have hπ {a : ℕ} (ha : a < κ.length) : π a = hperm.idxBij ⟨a, ha⟩ := dite_eq_left ha
  have hget {a : ℕ} (ha : a < 4 * C.length) : ∃ hb : π a < τ.length, τ[π a] = key a := by
    have ha := ha.trans_eq hκl.symm
    simp only [hπ ha]
    exact ⟨(hperm.idxBij _).isLt, (hperm.getElem_idxBij_eq_getElem _).trans (hκ ha)⟩
  have hinj : ∀ a < 4 * C.length, ∀ b < 4 * C.length, π a = π b → a = b := by
    intro a ha b hb hab
    rw [hπ (ha.trans_eq hκl.symm), hπ (hb.trans_eq hκl.symm)] at hab
    exact congrArg Fin.val (hperm.idxBij_injective (Fin.ext hab))
  refine ⟨π, fun a ha => ?_, hinj, fun a ha h4 => ?_⟩
  · obtain ⟨hb, he⟩ := hget ha
    have hfst : (target q C).getD (π a) 0 = τ[π a].1 := by
      rw [← hτ, List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map]
    exact ⟨hb.trans_eq hτl, by rw [hfst, he]⟩
  · obtain ⟨hb, he⟩ := hget ha
    obtain ⟨hb', he'⟩ := hget (a := a + 1) (by omega)
    by_contra hlt
    have hne : π a ≠ π (a + 1) := fun h => by
      have := hinj a ha (a + 1) (by omega) h
      omega
    have hle := List.pairwise_iff_getElem.mp hsort _ _ hb' hb (by omega)
    rw [he, he'] at hle
    exact absurd (hle (by simp only [key, show (a + 1) / 4 = a / 4 by omega]))
      (not_le_of_gt (rows_lt h ha h4))

-- The definition of feasibility, with the chosen triples given by their positions.
private theorem feasible_iff_positions : ExactCoverBy3SetsFeasible (q, C) ↔
    ∃ S ⊆ range C.length, ∀ x < 3 * q, #{j ∈ S | x ∈ C.getD j []} = 1 := by
  constructor
  · rintro ⟨sub, hsub, h⟩
    refine ⟨{j ∈ range C.length | C.getD j [] ∈ sub ∧ C.idxOf (C.getD j []) = j},
      filter_subset _ _, fun x hx => ?_⟩
    obtain ⟨s, ⟨hs, hxs⟩, huniq⟩ := h x hx
    have hlt := List.idxOf_lt_length_of_mem (hsub.subset hs)
    have hget : C.getD (C.idxOf s) [] = s := by
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
    refine card_eq_one.mpr ⟨C.idxOf s, ?_⟩
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨⟨-, hj, hidx⟩, hxj⟩
      rw [← hidx, huniq _ ⟨hj, hxj⟩]
    · rintro rfl
      rw [hget]
      exact ⟨⟨hlt, hs, rfl⟩, hxs⟩
  · rintro ⟨S, hS, h⟩
    refine ⟨((List.range C.length).filter (· ∈ S)).map fun j => C.getD j [], ?_, fun x hx => ?_⟩
    · conv_rhs => rw [← map_getD_range C []]
      exact List.filter_sublist.map _
    · obtain ⟨j, hj⟩ := card_eq_one.mp (h x hx)
      have hmem (i : ℕ) : i ∈ S ∧ x ∈ C.getD i [] ↔ i = j := by
        simpa using Finset.ext_iff.mp hj i
      obtain ⟨hjS, hxj⟩ := (hmem j).mpr rfl
      refine ⟨C.getD j [], ⟨List.mem_map.mpr ⟨j, ?_, rfl⟩, hxj⟩, ?_⟩
      · simpa [hjS] using hS hjS
      · rintro s ⟨hs, hxs⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        rw [(hmem i).mp ⟨by simpa using (List.mem_filter.mp hi).2, hxs⟩]

private theorem places_iff (h : good q C = true) :
    (∃ π, Places C.length (target q C) (rows q C) π) ↔ ExactCoverBy3SetsFeasible (q, C) := by
  rw [feasible_iff_positions]
  exact ⟨fun ⟨_, hπ⟩ => cover_of_places h hπ, fun ⟨_, hS, hx⟩ => places_of_cover h hS hx⟩

end cover

/-! ### The reduction -/

-- Instances that are malformed or have fewer than `q` triples go to two jobs on one processor,
-- which do not fit before time `1`.
private def reduce (i : ExactCoverBy3SetsInstance) : Chains :=
  if good i.1 i.2 then chains (3 * i.2.length) i.2.length (target i.1 i.2) (rows i.1 i.2)
  else (1, [1, 1], [])

private theorem shaped_bad : Shaped (1, [1, 1], []) := ⟨rfl, by simp, by simp, by simp⟩

private theorem shaped_reduce (i : ExactCoverBy3SetsInstance) : Shaped (reduce i) := by
  unfold reduce
  split
  · refine ⟨by simp [chains], fun p hp => ?_, links_nodup, fun _ => links_lt⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact proc_or i
  · exact shaped_bad

private theorem not_fills : ¬ Fills (1, [1, 1], []) := by
  rintro ⟨s, h₁, h₂, -⟩
  have h₃ : s 0 < 1 := h₁ 0 (by decide)
  have h₄ : s 1 < 1 := h₁ 1 (by decide)
  exact absurd (h₂ 0 (by decide) 1 (by decide) rfl (by omega)) (by decide)

private theorem getD_le {l : List ℕ} {D : ℕ} (h : ∀ c ∈ l, c ≤ D) (a : ℕ) : l.getD a 0 ≤ D := by
  rcases lt_or_ge a l.length with ha | ha
  · rw [List.getD_eq_getElem _ _ ha]
    exact h _ (List.getElem_mem ha)
  · rw [List.getD_eq_default _ _ ha]
    exact Nat.zero_le _

private theorem target_le {q : ℕ} {C : List (List ℕ)} : ∀ c ∈ target q C, c ≤ 3 * C.length := by
  have h {n : ℕ → ℕ} {c : ℕ} (hc : c ∈ runs (labels q C.length) n) : c ≤ 3 * C.length := by
    obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
    rw [List.eq_of_mem_replicate hc]
    exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hx).1)
  exact fun c hc => (List.mem_append.mp hc).elim h h

private theorem reduce_iff (i : ExactCoverBy3SetsInstance) :
    ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i ↔ Fills (reduce i) := by
  obtain ⟨q, C⟩ := i
  by_cases h : good q C = true
  · rw [reduce, ite_eq_left h, ← places_iff h, and_iff_right ((good_iff q C).mp h).2]
    have hu := target_length h
    exact ⟨fun ⟨_, hπ⟩ => fills_of_places hu hπ, places_of_fills hu (getD_le target_le)
      (getD_le fun c hc => target_le c ((target_perm h).mem_iff.mp hc))⟩
  · rw [reduce, ite_eq_right h]
    refine iff_of_false (fun ⟨hw, hf⟩ => h ((good_iff q C).mpr ⟨?_, hw⟩)) not_fills
    obtain ⟨S, hS, hx⟩ := feasible_iff_positions.mp hf
    have := card_le_card hS
    rwa [card_cover hw hS hx, card_range] at this

/-! ### Polynomial time -/

section polyTime

variable {α β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]

private theorem raw_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp .natLt

private theorem raw_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp .natEq

private theorem raw_mod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem raw_filter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun a => (l a).filter (p a) :=
  (PolyRaw.listFlatMap (f := fun a x => if p a x then [x] else []) hl
    (hp.ite (.singleton .snd) .nil)).congr fun a => by
      rw [← List.filterMap_eq_filter, List.filterMap_eq_flatMap_toList]
      refine List.flatMap_congr fun x _ => ?_
      cases h : p a x <;> simp [Option.guard, h]

private theorem raw_mem {c : α → ℕ} {s : α → List ℕ} (hc : PolyRaw c) (hs : PolyRaw s) :
    PolyRaw fun a => decide (c a ∈ s a) :=
  (raw_lt (.const 0) ((raw_filter (p := fun a x => decide (c a = x)) hs
    (raw_eq (.comp .fst hc) .snd)).comp .length)).congr fun a => by
      simp [List.length_pos_iff_exists_mem]

-- An entry of a list, where the default value is encoded by the empty bit string.
private theorem raw_getD {l : α → List β} {n : α → ℕ} {d : β} (hd : bitEncode d = [])
    (hl : PolyRaw l) (hn : PolyRaw n) : PolyRaw fun a => (l a).getD (n a) d := by
  refine (hl.pair hn).comp (g := fun z => z.1.getD z.2 d) ⟨fun x => frameAt (afterFrame x)
    (firstFrame x), polyFrameAt polyAfterFrame polyFirstFrame, fun z => ?_⟩
  dsimp only
  rw [PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit, frameAt, PolyRaw.encode_list,
    undelimitBlocks_flatten_delimit, PolyRaw.encode_nat, Computability.decode_encodeNat, ← hd]
  exact List.getD_map z.1 d bitEncode

private theorem raw_runs {l : α → List ℕ} {n : α → ℕ → ℕ} (hl : PolyRaw l)
    (hn : PolyRaw fun z : α × ℕ => n z.1 z.2) (hle : ∀ a c, n a c ≤ (bitEncode a).length) :
    PolyRaw fun a => runs (l a) (n a) := by
  refine .listFlatMap hl (((PolyRaw.range hn .X fun z => ?_).listMap (f := fun z _ => z.2)
    (.comp .fst .snd)).congr fun z => ?_)
  · rw [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
    have := hle z.1 z.2
    omega
  · rw [List.map_const', List.length_range]

private abbrev Inst := ExactCoverBy3SetsInstance

private theorem raw_size {i : α → Inst} (hi : PolyRaw i) : PolyRaw fun a => (i a).2.length :=
  (hi.comp .snd).comp .length

private theorem size_le (i : Inst) : i.2.length ≤ (bitEncode i).length := by
  have := PolyRaw.length_le_encode_list i.2
  rw [PolyRaw.encode_prod, List.length_append]
  omega

private theorem raw_labels : PolyRaw fun i : Inst => labels i.1 i.2.length := by
  refine raw_filter (p := fun i c => decide (c < 3 * i.1) || decide (c = 3 * i.2.length))
    (PolyRaw.range (.natAdd (.natMul (.const 3) (raw_size .id)) (.const 1)) (.C 3 * .X + .C 1)
      fun i => ?_) (.boolOp Bool.or (raw_lt .snd (.natMul (.const 3) (.comp .fst .fst)))
        (raw_eq .snd (.natMul (.const 3) (raw_size .fst))))
  have := size_le i
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private theorem raw_inRow {m c : α → ℕ} {s : α → List ℕ} (hm : PolyRaw m) (hs : PolyRaw s)
    (hc : PolyRaw c) : PolyRaw fun a => inRow (m a) (s a) (c a) :=
  .boolOp Bool.or (raw_eq hc (.natMul (.const 3) hm)) (raw_mem hc hs)

private theorem raw_row {i : α → Inst} {s : α → List ℕ} (hi : PolyRaw i) (hs : PolyRaw s) :
    PolyRaw fun a => row (i a).1 (i a).2.length (s a) :=
  raw_filter (p := fun a c => inRow (i a).2.length (s a) c) (hi.comp raw_labels)
    (raw_inRow (raw_size (.comp .fst hi)) (.comp .fst hs) .snd)

private theorem raw_rows : PolyRaw fun i : Inst => rows i.1 i.2 := by
  refine .listMap (f := fun i a => (row i.1 i.2.length (i.2.getD (a / 4) [])).getD (a % 4) 0)
    (PolyRaw.range (.natMul (.const 4) (raw_size .id)) (.C 4 * .X) fun i => ?_)
    (raw_getD rfl (raw_row .fst (raw_getD rfl (.comp .fst .snd) (.natDiv .snd (.const 4))))
      (raw_mod .snd (.const 4)))
  have := size_le i
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private theorem raw_occ : PolyRaw fun z : Inst × ℕ => occ z.1.2 z.2 :=
  (raw_filter (p := fun z s => inRow z.1.2.length s z.2) (.comp .fst .snd)
    (raw_inRow (raw_size (.comp .fst .fst)) .snd (.comp .fst .snd))).comp .length

private theorem raw_quota : PolyRaw fun z : Inst × ℕ => quota z.1.1 z.1.2.length z.2 :=
  (PolyRaw.ite (raw_eq .snd (.natMul (.const 3) (raw_size .fst))) (.comp .fst .fst)
    (.const 1)).congr fun z => by simp [quota]

private theorem occ_le (i : Inst) (c : ℕ) : occ i.2 c ≤ (bitEncode i).length :=
  (List.length_filter_le _ _).trans (size_le i)

private theorem raw_target : PolyRaw fun i : Inst => target i.1 i.2 := by
  refine .append (raw_runs raw_labels ?_ fun i c => ?_)
    (raw_runs raw_labels (.natSub raw_occ raw_quota) fun i c => ?_)
  · exact (PolyRaw.natSub raw_occ (.natSub raw_occ raw_quota)).congr fun z =>
      Nat.sub_sub_eq_min _ _
  · exact (Nat.min_le_left _ _).trans (occ_le i c)
  · exact (Nat.sub_le _ _).trans (occ_le i c)

private theorem raw_good : PolyRaw fun i : Inst => good i.1 i.2 :=
  (PolyRaw.boolOp (fun x y => !x && y) (raw_lt (raw_size .id) .fst) (raw_eq ((raw_filter
    (p := fun i s => !(decide (s.length = 3) && decide ((row i.1 i.2.length s).length = 4))) .snd
      (.boolOp (fun x y => !(x && y)) (raw_eq (.comp .snd .length) (.const 3))
        (raw_eq ((raw_row .fst .snd).comp .length) (.const 4)))).comp .length)
          (.const 0))).congr fun i => by
      rw [good, ← decide_not, decide_eq_decide.mpr Nat.not_lt]

private theorem raw_up {D c r : α → ℕ} (hD : PolyRaw D) (hc : PolyRaw c) (hr : PolyRaw r) :
    PolyRaw fun a => up (D a) (c a) (r a) :=
  (PolyRaw.boolOp (fun x y => x && !y) (raw_lt hr (.natAdd hD (.const 3)))
    (raw_eq hr (.natAdd hc (.const 2)))).congr fun a => by
      simp [up, Nat.lt_succ_iff]

section chains

variable {D m : α → ℕ} {u v : α → List ℕ}

private theorem raw_width (hD : PolyRaw D) : PolyRaw fun a => width (D a) :=
  .natAdd (.natMul (.const 2) hD) (.const 4)

private theorem raw_horizon (hD : PolyRaw D) (hm : PolyRaw m) :
    PolyRaw fun a => horizon (D a) (m a) := .natMul (raw_width hD) (.natMul (.const 4) hm)

private theorem raw_proc (hD : PolyRaw D) (hm : PolyRaw m) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun z : α × ℕ => proc (D z.1) (m z.1) (u z.1) (v z.1) z.2 := by
  have hW := raw_width (D := fun z : α × ℕ => D z.1) (.comp .fst hD)
  have hc := raw_getD (l := fun z : α × ℕ => u z.1 ++ v z.1) (d := 0) rfl
    (.append (.comp .fst hu) (.comp .fst hv)) (.natDiv .snd hW)
  have hb := PolyRaw.boolOp (· == ·) (raw_up (.comp .fst hD) hc (raw_mod .snd hW))
    (raw_lt .snd (.comp .fst (raw_horizon hD hm)))
  exact (hb.ite (.const 2) (.const 1)).congr fun z => by simp only [proc, beq_iff_eq]

private theorem raw_links (hD : PolyRaw D) (hm : PolyRaw m)
    (hr : PolyRaw fun a => List.range (2 * horizon (D a) (m a))) :
    PolyRaw fun a => links (D a) (m a) := by
  have hs : PolyRaw fun z : α × ℕ => z.2 + 1 := .natAdd .snd (.const 1)
  have hW := raw_width (D := fun z : α × ℕ => D z.1) (.comp .fst hD)
  have hf := raw_filter (p := fun a k => decide (k + 1 < horizon (D a) (m a)) ||
    !decide ((k + 1) % (width (D a) * 4) = 0)) hr (.boolOp (fun x y => x || !y)
      (raw_lt hs (.comp .fst (raw_horizon hD hm)))
        (raw_eq (raw_mod hs (.natMul hW (.const 4))) (.const 0)))
  exact hf.listMap (f := fun _ k => (k, k + 1)) (.pair .snd hs)

private theorem raw_chains (hD : PolyRaw D) (hm : PolyRaw m) (hu : PolyRaw u) (hv : PolyRaw v)
    (hr : PolyRaw fun a => List.range (2 * horizon (D a) (m a))) :
    PolyRaw fun a => chains (D a) (m a) (u a) (v a) :=
  .pair (raw_horizon hD hm) (.pair (hr.listMap (f := fun a k => proc (D a) (m a) (u a) (v a) k)
    (raw_proc hD hm hu hv)) (raw_links hD hm hr))

end chains

private theorem raw_reduce : PolyRaw reduce := by
  have hm := raw_size (i := fun i : Inst => i) .id
  have hr : PolyRaw fun i : Inst => List.range (2 * horizon (3 * i.2.length) i.2.length) := by
    refine .range (.natMul (.const 2) (raw_horizon (.natMul (.const 3) hm) hm))
      (.C 2 * ((.C 2 * (.C 3 * .X) + .C 4) * (.C 4 * .X))) fun i => ?_
    have := size_le i
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      horizon, width]
    gcongr
  exact raw_good.ite (raw_chains (.natMul (.const 3) hm) hm raw_target raw_rows hr) (.const _)

end polyTime

/-- **SAT reduces to filling two processors with chains of unit jobs.** SAT reduces in polynomial
time to the following problem. The data $(L, p, E)$ consists of a natural number $L$, a list
$p = (p_0, \dots, p_{2L - 1})$ of numbers that are each $1$ or $2$, and a list $E$ of arcs
$(i, i + 1)$ with $i + 1 < 2L$, listed without repetition. It stands for $2L$ unit jobs, job $i$ on
the processor $p_i$, and an arc $(i, i + 1)$ asks that job $i + 1$ starts no earlier than job $i$
ends. The question is whether the jobs can fill both processors from time $0$ to time $L$, that is,
whether there are natural numbers $s_i < L$, one start time for each job $i$, such that different
jobs on one processor start at different times and $s_i < s_{i + 1}$ for every arc $(i, i + 1)$ in
$E$. For $L = 0$ there are no jobs, and the answer is yes.

Precisely, there is a map $f$ from bit strings to such data, polynomial-time computable for the
canonical bitstring encodings, such that for every bit string $x$, SAT accepts $x$ (that is, $x$
encodes a satisfiable CNF formula) if and only if the answer for $f(x)$ is yes.

Source: for the underlying scheduling result, see J. A. Hoogeveen, S. L. van de Velde and
B. Veltman (1994), following J. Błażewicz, J. K. Lenstra and A. H. G. Rinnooy Kan (1983); the
reduction here was built independently. -/
public theorem satDec_unitChainFilling :
    ∃ f : List Bool → ℕ × List ℕ × List (ℕ × ℕ), MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      ∀ x, (f x).2.1.length = 2 * (f x).1 ∧ (∀ p ∈ (f x).2.1, p = 1 ∨ p = 2) ∧
        (f x).2.2.Nodup ∧ (∀ e ∈ (f x).2.2, e.2 = e.1 + 1 ∧ e.2 < 2 * (f x).1) ∧
        (Cslib.CookLevin.satDec x = true ↔ ∃ s : ℕ → ℕ, (∀ i < 2 * (f x).1, s i < (f x).1) ∧
          (∀ i < 2 * (f x).1, ∀ j < 2 * (f x).1,
            (f x).2.1.getD i 0 = (f x).2.1.getD j 0 → s i = s j → i = j) ∧
          ∀ e ∈ (f x).2.2, s e.1 < s e.2) := by
  obtain ⟨g, hg, hsat⟩ := satDec_polyManyOneRed_exactCoverBy3Sets
  have hL := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hL' := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  let out (x : List Bool) : Chains :=
    (bitDecode (α := ExactCoverBy3SetsInstance) (g x)).elim (1, [1, 1], []) reduce
  have h (x : List Bool) : Shaped (out x) ∧
      (Cslib.CookLevin.satDec x = true ↔ Fills (out x)) := by
    rw [hsat, exactCoverBy3SetsDec]
    simp only [out]
    cases bitDecode (α := ExactCoverBy3SetsInstance) (g x) with
    | none => exact ⟨shaped_bad, iff_of_false Bool.false_ne_true not_fills⟩
    | some i =>
      refine ⟨shaped_reduce i, ?_⟩
      simp only [decide_eq_true_eq]
      exact reduce_iff i
  exact ⟨out, hg.comp (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat hL)
    (polyDecodable_prod polyDecodable_nat hL') raw_reduce _), fun x =>
      ⟨(h x).1.1, (h x).1.2.1, (h x).1.2.2.1, (h x).1.2.2.2, (h x).2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainFilling
