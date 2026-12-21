/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.CleanLatticeParallelogram
import all MathlibExt.Combinatorics.CleanLatticeParallelogram
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clean interior hulls and Fibonacci numbers

Subtracting the smaller of `n - a` and `a` from the larger expresses the interior
lattice points as two translates of a smaller digital segment. Thus their hull is a
sum of primitive segments. Repeating a direction gives a nonvertex boundary lattice
point; avoiding repetitions is exactly alternation in the subtractive Euclidean algorithm.
-/

namespace MetaMathlibExt

open Set
open scoped Pointwise

private abbrev Plane := ℝ × ℝ

private def digital (m k : ℕ) (i j : ℤ) : Prop :=
  0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < k ∧ (m : ℤ) * j < k * (i + 1) ∧ k * i < m * (j + 1 : ℤ)

private theorem digital_swap (m k : ℕ) (i j : ℤ) : digital m k i j ↔ digital k m j i := by
  unfold digital
  tauto

-- Each old horizontal row is sheared by its height and gains one lattice site.
private theorem digital_left {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (i j : ℤ) :
    digital (m + k) k i j ↔ digital m k (i - j) j ∨ digital m k (i - j - 1) j := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  simp only [digital, Nat.cast_add]
  constructor
  · rintro ⟨_, _, hj, hjk, hl, hu⟩
    have h0 : 0 ≤ i - j := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hk'.le (show i + 1 - j ≤ 0 by omega)
      nlinarith [mul_nonneg hm'.le hj]
    by_cases h : (k : ℤ) * (i - j) < m * (j + 1)
    · left
      refine ⟨h0, ?_, hj, hjk, by linarith only [hl], h⟩
      by_contra! he
      have := mul_le_mul_of_nonneg_left he hk'.le
      have := mul_le_mul_of_nonneg_left (show j + 1 ≤ (k : ℤ) by omega) hm'.le
      nlinarith
    · right
      push Not at h
      refine ⟨?_, ?_, hj, hjk, ?_, ?_⟩
      · by_contra! he
        have := mul_nonpos_of_nonneg_of_nonpos hk'.le (show i - j ≤ 0 by omega)
        nlinarith [mul_nonneg hm'.le hj]
      · by_contra! he
        have := mul_le_mul_of_nonneg_left he hk'.le
        have := mul_le_mul_of_nonneg_left (show j + 1 ≤ (k : ℤ) by omega) hm'.le
        nlinarith
      · nlinarith
      · linarith only [hu]
  · rintro (⟨h₀, h₁, hj, hjk, hl, hu⟩ | ⟨h₀, h₁, hj, hjk, hl, hu⟩) <;>
      refine ⟨by omega, by omega, hj, hjk, ?_, ?_⟩ <;> linarith

private def sites (m k : ℕ) (u v : Plane) : Set Plane :=
  {p | ∃ i j : ℤ, digital m k i j ∧ p = (i : ℝ) • u + (j : ℝ) • v}

private theorem sites_swap (m k : ℕ) (u v : Plane) : sites m k u v = sites k m v u := by
  ext p
  constructor <;> rintro ⟨i, j, h, rfl⟩ <;> exact ⟨j, i, (digital_swap _ _ _ _).mp h, add_comm _ _⟩

private theorem sites_left {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (u v : Plane) :
    sites (m + k) k u v = ({0, u} : Set Plane) + sites m k u (u + v) := by
  ext p
  constructor
  · rintro ⟨i, j, h, rfl⟩
    rcases (digital_left hm hk i j).mp h with h | h
    · refine ⟨0, by simp, _, ⟨i - j, j, h, rfl⟩, ?_⟩
      push_cast
      module
    · refine ⟨u, by simp, _, ⟨i - j - 1, j, h, rfl⟩, ?_⟩
      push_cast
      module
  · rintro ⟨z, hz, _, ⟨i, j, h, rfl⟩, rfl⟩
    rcases hz with h0 | h1
    · subst z
      refine ⟨i + j, j, (digital_left hm hk _ _).mpr (Or.inl (by simpa using h)), ?_⟩
      push_cast
      module
    · rw [Set.mem_singleton_iff] at h1
      subst z
      refine ⟨i + j + 1, j, (digital_left hm hk _ _).mpr (Or.inr ?_), ?_⟩
      · simpa only [show i + j + 1 - j - 1 = i by omega] using h
      · push_cast
        module

private theorem actual_sites {a n : ℕ} (ha : 1 ≤ a) (han : a < n) :
    interior (stdCleanParallelogram a n) ∩ latticePoints =
      {(1, 1)} + sites (n - a) a (0, 1) (1, 1) := by
  have hn : 0 < n := by omega
  let m := n - a
  have hm : 0 < m := by dsimp [m]; omega
  have hna : (n : ℤ) = m + (a : ℤ) := by dsimp [m]; omega
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  ext p
  constructor
  · rintro ⟨h, ⟨⟨x, y⟩, rfl⟩⟩
    obtain ⟨hl, hu, hy, hyn⟩ := (stdColumn_least_greatest.mem_interior_iff hn _ _).mp h
    norm_cast at hl hu hy hyn
    rw [hna] at hl hu hyn
    have hx : 0 < x := by
      by_contra! hx
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (add_nonneg hm'.le ha'.le),
        mul_pos hy ha']
    have hxa : x ≤ a := by
      by_contra! hx
      have h1 := mul_le_mul_of_nonneg_right (show (a : ℤ) ≤ x - 1 by omega)
        (add_nonneg hm'.le ha'.le)
      have h2 := mul_lt_mul_of_pos_right hyn ha'
      nlinarith
    have hxy : x ≤ y := by
      by_contra! hnxy
      have h1 := mul_le_mul_of_nonneg_right (show y ≤ x - 1 by omega)
        (add_nonneg hm'.le ha'.le)
      nlinarith [mul_nonneg hy.le hm'.le]
    have hym : y - x < m := by
      by_contra! hh
      have h1 := mul_le_mul_of_nonneg_right hh ha'.le
      have h2 := mul_le_mul_of_nonneg_right hxa hm'.le
      nlinarith
    refine ⟨(1, 1), rfl, _, ⟨y - x, x - 1, ⟨by omega, hym, by omega, by omega, ?_, ?_⟩,
      rfl⟩, ?_⟩
    · nlinarith only [hl]
    · nlinarith only [hu]
    · ext <;> simp
  · rintro ⟨_, rfl, _, ⟨i, j, ⟨hi, him, hj, hja, hl, hu⟩, rfl⟩, rfl⟩
    change i < (m : ℤ) at him
    change (m : ℤ) * j < _ at hl
    change _ < (m : ℤ) * _ at hu
    have he : (1, 1) + ((i : ℝ) • (0, 1) + (j : ℝ) • (1, 1)) =
        ((((j + 1 : ℤ) : ℝ)), (((i + j + 1 : ℤ) : ℝ))) := by ext <;> simp <;> ring
    change (1, 1) + ((i : ℝ) • (0, 1) + (j : ℝ) • (1, 1)) ∈
      interior (stdCleanParallelogram a n) ∩ latticePoints
    rw [he]
    refine ⟨(stdColumn_least_greatest.mem_interior_iff hn _ _).mpr ?_, ⟨(j + 1, i + j + 1), rfl⟩⟩
    norm_cast
    rw [hna]
    exact ⟨by nlinarith only [hl], by nlinarith only [hu], by omega, by omega⟩

private def consecutive (m k : ℕ) : Prop := ∃ t, m = Nat.fib (t + 2) ∧ k = Nat.fib (t + 1)

private theorem consecutive_ge {m k : ℕ} (h : consecutive m k) : k ≤ m := by
  obtain ⟨t, rfl, rfl⟩ := h
  exact Nat.fib_mono (by omega)

private theorem consecutive_add {m k : ℕ} (hm : 0 < m) :
    consecutive (m + k) k ↔ consecutive k m := by
  constructor
  · rintro ⟨t, ht, hk⟩
    cases t with
    | zero => simp at ht hk; omega
    | succ t =>
      refine ⟨t, hk, ?_⟩
      have hr : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) := Nat.fib_add_two
      change m + k = Nat.fib (t + 3) at ht
      change k = Nat.fib (t + 2) at hk
      omega
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨t + 1, Nat.fib_add_two.symm, rfl⟩

private theorem consecutive_iff {a n : ℕ} (ha : 1 ≤ a) (han : a < n) :
    (consecutive (n - a) a ∨ consecutive a (n - a)) ↔
      ∃ k : ℕ, n = Nat.fib k ∧ (a = Nat.fib (k - 1) ∨ a = Nat.fib (k - 2)) := by
  constructor
  · rintro (⟨t, hm, h⟩ | ⟨t, h, hm⟩) <;>
      have hr : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) := Nat.fib_add_two
    · exact ⟨t + 3, by omega, Or.inr h⟩
    · exact ⟨t + 3, by omega, Or.inl h⟩
  · rintro ⟨k, hn, h⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := by
      refine ⟨k - 3, ?_⟩
      by_cases hk : 3 ≤ k
      · omega
      · interval_cases k <;> simp_all
    have hr : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) := Nat.fib_add_two
    change a = Nat.fib (t + 2) ∨ a = Nat.fib (t + 1) at h
    rcases h with h | h
    · exact Or.inr ⟨t, h, by omega⟩
    · exact Or.inl ⟨t, by omega, h⟩

private def corners (z : Plane) : List Plane → Set Plane
  | [] => {z}
  | d :: ds => ({0, d} : Set Plane) + corners z ds

private theorem corners_translate (z : Plane) (ds : List Plane) :
    {z} + corners 0 ds = corners z ds := by
  induction ds with
  | nil => simp [corners]
  | cons d ds ih => simp only [corners, add_left_comm ({z} : Set Plane), ih]

private def det (u v : Plane) := u.1 * v.2 - u.2 * v.1

private theorem det_self' (u : Plane) : det u u = 0 := by simp [det, mul_comm]

private theorem det_rev (u v : Plane) : det v u = - det u v := by unfold det; ring

private theorem det_dis (u v : Plane) (h : det u v ≠ 0) : u ≠ v := by
  rintro rfl
  exact h (det_self' u)

private structure Chain (m k : ℕ) (u v : Plane) (ds : List Plane) : Prop where
  sites_eq : sites m k u v = corners 0 ds
  cone : ∀ d ∈ ds, ∃ s t : ℕ, 0 < s + t ∧ d = (s : ℝ) • u + (t : ℝ) • v
  first_axis : ∀ d ∈ ds, det u d = 0 → d = u
  second_axis : ∀ d ∈ ds, det v d = 0 → d = v
  first_mem : u ∈ ds ↔ k < m
  second_mem : v ∈ ds ↔ m < k
  parallel : ∀ d ∈ ds, ∀ e ∈ ds, det d e = 0 → d = e
  nodup : ds.Nodup ↔ consecutive m k ∨ consecutive k m

private theorem chain_swap {m k : ℕ} {u v : Plane} {ds : List Plane} (h : Chain m k u v ds) :
    Chain k m v u ds where
  sites_eq := (sites_swap _ _ _ _).trans h.sites_eq
  cone d hd := by
    obtain ⟨s, t, hp, he⟩ := h.cone d hd
    exact ⟨t, s, by omega, he.trans (add_comm _ _)⟩
  first_axis := h.second_axis
  second_axis := h.first_axis
  first_mem := h.second_mem
  second_mem := h.first_mem
  parallel := h.parallel
  nodup := h.nodup.trans or_comm

private theorem chain_left {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {u v : Plane}
    (huv : det u v ≠ 0) {ds : List Plane} (h : Chain m k u (u + v) ds) :
    Chain (m + k) k u v (u :: ds) := by
  have away (d : Plane) (hd : d ∈ ds) : det v d ≠ 0 := by
    obtain ⟨s, t, hp, rfl⟩ := h.cone d hd
    have hst : (0 : ℝ) < s + t := by exact_mod_cast hp
    have he : det v ((s : ℝ) • u + (t : ℝ) • (u + v)) = -((s : ℝ) + t) * det u v := by
      simp [det]; ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr hst.ne') huv
  have hvu : det v u ≠ 0 := by simpa [det_rev u v] using huv
  refine ⟨(sites_left hm hk u v).trans (by rw [h.sites_eq]; rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨1, 0, by decide, by simp⟩
    · obtain ⟨s, t, hp, rfl⟩ := h.cone d hd
      refine ⟨s + t, t, by omega, ?_⟩
      push_cast
      module
  · intro d hd he
    rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · exact h.first_axis d hd he
  · intro d hd he
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (hvu he).elim
    · exact (away d hd he).elim
  · simp [hm]
  · have hn : v ∉ ds := fun hv => away v hv (det_self' v)
    simp [hn, (det_dis u v huv).symm]
  · intro d hd e he hz
    rcases List.mem_cons.mp hd with hd₀ | hd₁
    · subst d
      rcases List.mem_cons.mp he with he₀ | he₁
      · exact he₀.symm
      · exact (h.first_axis e he₁ hz).symm
    · rcases List.mem_cons.mp he with he₀ | he₁
      · subst e
        exact h.first_axis d hd₁ (by rw [det_rev d u, hz, neg_zero])
      · exact h.parallel d hd₁ e he₁ hz
  · have hno : ¬consecutive k (m + k) := fun hh => by have := consecutive_ge hh; omega
    rw [List.nodup_cons, h.first_mem, h.nodup, or_iff_left hno, consecutive_add hm]
    constructor
    · rintro ⟨hn, hmk | hkm⟩
      · have he : m = k := by have := consecutive_ge hmk; omega
        simpa [he] using hmk
      · exact hkm
    · intro hh
      exact ⟨by have := consecutive_ge hh; omega, Or.inr hh⟩

private theorem chain_exists (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (hc : m.Coprime k)
    (u v : Plane) (huv : det u v ≠ 0) : ∃ ds, Chain m k u v ds := by
  obtain h | h | h := lt_trichotomy m k
  · let r := k - m
    have hr : 0 < r := by dsimp [r]; omega
    have he : r + m = k := Nat.sub_add_cancel h.le
    have hcr : r.Coprime m := by
      have := hc.symm
      rwa [← he, Nat.coprime_add_self_left] at this
    have hvu : det v u ≠ 0 := by rw [det_rev u v]; exact neg_ne_zero.mpr huv
    have hd : det v (v + u) = det v u := by simp [det]; ring
    obtain ⟨ds, hs⟩ := chain_exists r m hr hm hcr v (v + u) (hd ▸ hvu)
    rw [← he]
    exact ⟨v :: ds, chain_swap (chain_left hr hm hvu hs)⟩
  · subst k
    have he : m = 1 := by simpa [Nat.Coprime] using hc
    subst m
    refine ⟨[], ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
    · ext p
      constructor
      · rintro ⟨i, j, ⟨hi, hi', hj, hj', _, _⟩, rfl⟩
        norm_num at hi' hj'
        have : i = 0 := by omega
        have : j = 0 := by omega
        simp_all [corners]
      · rintro rfl
        exact ⟨0, 0, by norm_num [digital], by simp⟩
    · simp only [List.nodup_nil, true_iff, or_self]
      exact ⟨0, rfl, rfl⟩
  · let r := m - k
    have hr : 0 < r := by dsimp [r]; omega
    have he : r + k = m := Nat.sub_add_cancel h.le
    have hcr : r.Coprime k := by rwa [← he, Nat.coprime_add_self_left] at hc
    have hd : det u (u + v) = det u v := by simp [det]; ring
    obtain ⟨ds, hs⟩ := chain_exists r k hr hk hcr u (u + v) (hd ▸ huv)
    rw [← he]
    exact ⟨u :: ds, chain_left hr hk huv hs⟩
termination_by m + k
decreasing_by all_goals (simp_wf; omega)

private def sums (C : Set ℝ) (z : Plane) : List Plane → Set Plane
  | [] => {z}
  | d :: ds => (fun t : ℝ => t • d) '' C + sums C z ds

private abbrev bits : Set ℝ := {0, 1}
private abbrev unit : Set ℝ := Icc 0 1

private theorem sums_bits (z : Plane) (ds : List Plane) : sums bits z ds = corners z ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [sums, corners, bits, ih, image_insert_eq]

private theorem hull_corners (z : Plane) (ds : List Plane) :
    convexHull ℝ (corners z ds) = sums unit z ds := by
  induction ds with
  | nil => simp [corners, sums]
  | cons d ds ih =>
    rw [corners, convexHull_add, convexHull_pair, ih, sums]
    congr 1
    ext p
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨b, ⟨hb, by linarith⟩, by simp⟩
    · rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
      exact ⟨1 - b, b, by linarith, hb, by ring, by simp⟩

private theorem finite_corners (z : Plane) (ds : List Plane) : (corners z ds).Finite := by
  induction ds with
  | nil => exact finite_singleton _
  | cons d ds ih => exact ((finite_singleton d).insert 0).add ih

private theorem sums_base {C : Set ℝ} (h0 : 0 ∈ C) (z : Plane) (ds : List Plane) :
    z ∈ sums C z ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact ⟨_, ⟨0, h0, rfl⟩, z, ih, by simp⟩

private noncomputable def low (f : Plane →ₗ[ℝ] ℝ) (z : Plane) : List Plane → Plane
  | [] => z
  | d :: ds => (if f d < 0 then d else 0) + low f z ds

private noncomputable def free (f : Plane →ₗ[ℝ] ℝ) (ds : List Plane) := ds.filter (fun d => f d = 0)

private theorem bottom {C : Set ℝ} (hc : C ⊆ unit) (f : Plane →ₗ[ℝ] ℝ) (z : Plane)
    (ds : List Plane) {p : Plane} (hp : p ∈ sums C z ds) :
    f (low f z ds) ≤ f p ∧ (f p = f (low f z ds) → p - low f z ds ∈ sums C 0 (free f ds)) := by
  induction ds generalizing p with
  | nil =>
    have he : p = z := hp
    simp [he, low, free, sums]
  | cons d ds ih =>
    obtain ⟨_, ⟨t, ht, rfl⟩, q, hq, rfl⟩ := hp
    obtain ⟨ht0, ht1⟩ := hc ht
    obtain ⟨hmin, heq⟩ := ih hq
    rcases lt_trichotomy (f d) 0 with h | h | h
    · have hle : f d ≤ t * f d := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) h.le]
      simp only [low, ite_eq_left h, map_add, map_smul, smul_eq_mul]
      refine ⟨by linarith, fun he => ?_⟩
      have ht' : t = 1 := by
        rcases ht1.eq_or_lt with ht' | ht'
        · exact ht'
        · have hstrict := mul_pos_of_neg_of_neg (sub_neg.mpr ht') h
          nlinarith only [hmin, he, hstrict]
      have hqeq : f q = f (low f z ds) := by simpa [ht'] using he
      rw [ht', one_smul, add_sub_add_left_eq_sub]
      simpa [free, h.ne] using heq hqeq
    · simp only [low, h, lt_irrefl, ite_false, zero_add, map_add, map_smul, smul_eq_mul, mul_zero]
      refine ⟨hmin, fun he => ?_⟩
      have hfree : free f (d :: ds) = d :: free f ds := by simp [free, h]
      rw [hfree]
      exact ⟨_, ⟨t, ht, rfl⟩, _, heq he, (add_sub_assoc _ _ _).symm⟩
    · have hle : 0 ≤ t * f d := mul_nonneg ht0 h.le
      simp only [low, ite_eq_right h.not_gt, zero_add, map_add, map_smul, smul_eq_mul]
      refine ⟨by linarith, fun he => ?_⟩
      have ht' : t = 0 := by
        rcases ht0.eq_or_lt with h0 | h0
        · exact h0.symm
        · linarith [mul_pos h0 h]
      rw [ht', zero_smul, zero_add]
      simpa [free, h.ne'] using heq (by linarith)

private theorem lift_bottom {C : Set ℝ} (h0 : 0 ∈ C) (h1 : 1 ∈ C) (f : Plane →ₗ[ℝ] ℝ)
    (z : Plane) (ds : List Plane) {p : Plane} (hp : p ∈ sums C 0 (free f ds)) :
    low f z ds + p ∈ sums C z ds ∧ f p = 0 := by
  induction ds generalizing p with
  | nil =>
    have he : p = 0 := hp
    simp [he, low, sums]
  | cons d ds ih =>
    by_cases hd : f d = 0
    · have hfree : free f (d :: ds) = d :: free f ds := by simp [free, hd]
      rw [hfree] at hp
      obtain ⟨_, ⟨t, ht, rfl⟩, q, hq, rfl⟩ := hp
      obtain ⟨hmem, he⟩ := ih hq
      refine ⟨⟨_, ⟨t, ht, rfl⟩, _, hmem, ?_⟩, by simp [hd, he]⟩
      simp [low, hd, add_left_comm]
    · have hfree : free f (d :: ds) = free f ds := by simp [free, hd]
      obtain ⟨hmem, he⟩ := ih (hfree ▸ hp)
      refine ⟨?_, he⟩
      by_cases h : f d < 0
      · exact ⟨_, ⟨1, h1, rfl⟩, _, hmem, by simp [low, h, add_assoc]⟩
      · exact ⟨_, ⟨0, h0, rfl⟩, _, hmem, by simp [low, h]⟩

private def columnMap (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun p := p.1 • u + p.2 • v
  map_add' p q := by simp [add_smul]; abel
  map_smul' c p := by simp [smul_add, mul_smul]

private theorem column_onto {u v : Plane} (h : det u v ≠ 0) :
    Function.Surjective (columnMap u v) := by
  rintro ⟨x, y⟩
  refine ⟨((x * v.2 - y * v.1) / det u v, (u.1 * y - u.2 * x) / det u v), ?_⟩
  change u.1 * v.2 - u.2 * v.1 ≠ 0 at h
  apply Prod.ext <;> simp only [columnMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, det] <;>
    field_simp (disch := simpa only [mul_comm] using h) <;> ring

private theorem free_short (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (ds : List Plane)
    (hd : ds.Nodup) (hp : ∀ d ∈ ds, ∀ e ∈ ds, det d e = 0 → d = e) :
    (free f ds).length ≤ 1 := by
  have hall {d e} (h₁ : d ∈ free f ds) (h₂ : e ∈ free f ds) : d = e := by
    obtain ⟨hdm, hdf⟩ : d ∈ ds ∧ f d = 0 := by simpa [free] using h₁
    obtain ⟨hem, hef⟩ : e ∈ ds ∧ f e = 0 := by simpa [free] using h₂
    apply hp d hdm e hem
    by_contra hn
    apply hf
    apply LinearMap.ext
    intro p
    obtain ⟨⟨s, t⟩, rfl⟩ := column_onto hn p
    simp [columnMap, hdf, hef]
  have hnod : (free f ds).Nodup := hd.filter _
  cases he : free f ds with
  | nil => simp
  | cons d l =>
    cases l with
    | nil => simp
    | cons e l =>
      have hde : d = e := hall (by simp [he]) (by simp [he])
      simp [he, hde] at hnod

private theorem interior_nonempty {d e : Plane} (h : det d e ≠ 0) (z : Plane) (ds : List Plane) :
    (interior (sums unit z (d :: e :: ds))).Nonempty := by
  let U := (Ioo (0 : ℝ) 1) ×ˢ (Ioo (0 : ℝ) 1)
  let g := fun p : Plane => columnMap d e p + z
  have hg : IsOpenMap g := (Homeomorph.addRight z).isOpenMap.comp
    ((columnMap d e).isOpenMap_of_finiteDimensional (column_onto h))
  have hsub : g '' U ⊆ sums unit z (d :: e :: ds) := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨_, ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩, _,
      ⟨_, ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, _, sums_base (C := unit) (by simp [unit]) z ds, rfl⟩,
      (add_assoc _ _ _).symm⟩
  exact ⟨g (1 / 2, 1 / 2), (interior_maximal hsub (hg _ (isOpen_Ioo.prod isOpen_Ioo)))
    ⟨_, by norm_num [U], rfl⟩⟩

private theorem supporting {H : Set Plane} (hc : Convex ℝ H) (hi : (interior H).Nonempty)
    {p : Plane} (hp : p ∈ frontier H) :
    ∃ f : Plane →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ q ∈ H, f p ≤ f q := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hc.interior isOpen_interior hp.2
  have hn : f.toLinearMap ≠ 0 := by
    intro he
    obtain ⟨q, hq⟩ := hi
    have hlt := hf q hq
    change f.toLinearMap p < f.toLinearMap q at hlt
    simp [he] at hlt
  refine ⟨f.toLinearMap, hn, fun q hq => ?_⟩
  have hcl : IsClosed {q | f p ≤ f q} := isClosed_le continuous_const f.continuous
  apply closure_minimal (fun q hq => (hf q hq).le) hcl
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure hq

private theorem sums_one (C : Set ℝ) (d : Plane) (p : Plane) :
    p ∈ sums C 0 [d] ↔ ∃ t ∈ C, t • d = p := by
  change p ∈ (fun t : ℝ => t • d) '' C + ({0} : Set Plane) ↔ _
  change p ∈ (fun t : ℝ => t • d) '' C + (0 : Set Plane) ↔ _
  rw [add_zero]
  rfl

private theorem endpoint {ds : List Plane} (hs : ds.length ≤ 1) {o p x y : Plane}
    (hp : p - o ∈ sums bits 0 ds) (hx : x - o ∈ sums unit 0 ds)
    (hy : y - o ∈ sums unit 0 ds) (hseg : p ∈ openSegment ℝ x y) : x = p := by
  cases ds with
  | nil =>
    have h₁ : x - o = 0 := hx
    have h₂ : p - o = 0 := hp
    exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂).symm
  | cons d ds =>
    cases ds with
    | cons e es => simp at hs
    | nil =>
      obtain ⟨u, hu, hpu⟩ := (sums_one _ _ _).mp hp
      obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := (sums_one _ _ _).mp hx
      obtain ⟨t, ⟨ht0, ht1⟩, hyt⟩ := (sums_one _ _ _).mp hy
      obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
      have hv : (a*s + b*t) • d = u • d := calc
        _ = a • (x-o) + b • (y-o) := by rw [← hxs, ← hyt, add_smul, mul_smul, mul_smul]
        _ = (a • x + b • y) - (a+b) • o := by rw [add_smul, smul_sub, smul_sub]; abel
        _ = u • d := by rw [he, hab, one_smul, hpu]
      suffices s • d = u • d by simpa [hxs, hpu] using this
      by_cases hd : d = 0
      · simp [hd]
      have hscalar : a*s + b*t = u := (smul_left_injective ℝ hd) hv
      suffices s = u by rw [this]
      rcases (show u = 0 ∨ u = 1 from hu) with rfl | rfl
      · by_contra hn
        have := mul_pos ha (lt_of_le_of_ne hs0 (Ne.symm hn))
        linarith [mul_nonneg hb.le ht0]
      · by_contra hn
        have := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hs1 hn))
        nlinarith [mul_nonneg hb.le (sub_nonneg.mpr ht1)]

private theorem good_corner {z p : Plane} {ds : List Plane} (hd : ds.Nodup)
    (hpar : ∀ d ∈ ds, ∀ e ∈ ds, det d e = 0 → d = e)
    (hp : p ∈ corners z ds) (hb : p ∈ frontier (convexHull ℝ (corners z ds))) :
    p ∈ (convexHull ℝ (corners z ds)).extremePoints ℝ := by
  let H := convexHull ℝ (corners z ds)
  obtain ⟨f, hf, hlen⟩ : ∃ f : Plane →ₗ[ℝ] ℝ, (∀ q ∈ H, f p ≤ f q) ∧
      (free f ds).length ≤ 1 := by
    cases ds with
    | nil => exact ⟨0, by simp, by simp [free]⟩
    | cons d ds =>
      cases ds with
      | nil => exact ⟨0, by simp, by simp [free]⟩
      | cons e ds =>
        have hne : d ≠ e := fun he => (List.nodup_cons.mp hd).1 (by simp [he])
        have hdr : det d e ≠ 0 := fun he => hne (hpar d (by simp) e (by simp) he)
        have hint := interior_nonempty hdr z ds
        rw [← hull_corners] at hint
        obtain ⟨f, hf, hmin⟩ := supporting (convex_convexHull ℝ _) hint hb
        exact ⟨f, hmin, free_short _ hf _ hd hpar⟩
  have hc : bits ⊆ unit := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl <;> norm_num [unit]
  have hp' : p ∈ sums bits z ds := sums_bits z ds ▸ hp
  have hlow : low f z ds ∈ H := by
    rw [show H = sums unit z ds from hull_corners z ds]
    simpa using (lift_bottom (C := unit) (by norm_num [unit]) (by norm_num [unit]) f z ds
      (sums_base (C := unit) (by norm_num [unit]) 0 (free f ds))).1
  have hfp := le_antisymm (hf _ hlow) (bottom hc f z ds hp').1
  apply mem_extremePoints_iff_left.mpr
  refine ⟨subset_convexHull ℝ _ hp, ?_⟩
  intro x hx y hy hseg
  have hx' : x ∈ sums unit z ds := hull_corners z ds ▸ hx
  have hy' : y ∈ sums unit z ds := hull_corners z ds ▸ hy
  obtain ⟨a, b, ha, hb', hab, he⟩ := hseg
  have hs : a * f x + b * f y = f p := by simpa using congrArg f he
  have hfx := hf x hx
  have hfy := hf y hy
  have hxe : f x = f p := by
    by_contra hn
    nlinarith only [mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hfx (Ne.symm hn))),
      mul_nonneg hb'.le (sub_nonneg.mpr hfy), hs, congrArg (· * f p) hab]
  have hye : f y = f p := by
    by_contra hn
    nlinarith only [mul_pos hb' (sub_pos.mpr (lt_of_le_of_ne hfy (Ne.symm hn))),
      mul_nonneg ha.le (sub_nonneg.mpr hfx), hs, congrArg (· * f p) hab]
  exact endpoint hlen ((bottom hc f z ds hp').2 hfp)
    ((bottom Subset.rfl f z ds hx').2 (hxe.trans hfp))
    ((bottom Subset.rfl f z ds hy').2 (hye.trans hfp)) ⟨a, b, ha, hb', hab, he⟩

private theorem wiggle {H : Set Plane} {p : Plane} (hi : p ∈ interior H) :
    ∃ r : ℝ, 0 < r ∧ p + (r, 0) ∈ H ∧ p - (r, 0) ∈ H := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  refine ⟨r / 2, by positivity, hball ?_, hball ?_⟩ <;>
    simp [Metric.mem_ball, dist_eq_norm, Prod.norm_def, abs_of_pos hr,
      show (0 : ℝ) ≤ r / 2 by positivity] <;> linarith

private theorem extreme_boundary {H : Set Plane} {p : Plane} (hp : p ∈ H.extremePoints ℝ) :
    p ∈ frontier H := by
  obtain ⟨hm, he⟩ := mem_extremePoints_iff_left.mp hp
  refine ⟨subset_closure hm, fun h => ?_⟩
  obtain ⟨r, hr, h₁, h₂⟩ := wiggle h
  have heq := he _ h₁ _ h₂ (mem_openSegment_add_sub p (r, 0))
  have hx := congrArg Prod.fst heq
  simp at hx
  linarith

private theorem one_bit {d : Plane} {ds : List Plane} (hm : d ∈ ds) : d ∈ sums bits 0 ds := by
  induction ds with
  | nil => simp at hm
  | cons e ds ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, ⟨1, by simp [bits], rfl⟩, _, sums_base (C := bits) (by simp [bits]) 0 ds, by simp⟩
    · exact ⟨_, ⟨0, by simp [bits], rfl⟩, _, ih hm, by simp⟩

private theorem repeated {ds : List Plane} (hn : ¬ ds.Nodup) :
    ∃ d ∈ ds, ∀ f : Plane →ₗ[ℝ] ℝ, f d = 0 → d + d ∈ sums bits 0 (free f ds) := by
  induction ds with
  | nil => simp at hn
  | cons e ds ih =>
    by_cases hm : e ∈ ds
    · refine ⟨e, by simp, fun f hf => ?_⟩
      have hm' : e ∈ free f ds := by simp [free, hm, hf]
      rw [show free f (e :: ds) = e :: free f ds by simp [free, hf]]
      exact ⟨_, ⟨1, by simp [bits], rfl⟩, _, one_bit hm', by simp⟩
    · obtain ⟨d, hd, hrep⟩ := ih (fun h => hn (List.nodup_cons.mpr ⟨hm, h⟩))
      refine ⟨d, by simp [hd], fun f hf => ?_⟩
      by_cases hfe : f e = 0
      · rw [show free f (e :: ds) = e :: free f ds by simp [free, hfe]]
        exact ⟨_, ⟨0, by simp [bits], rfl⟩, _, hrep f hf, by simp⟩
      · simpa [free, hfe] using hrep f hf

private def normal (d : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun p := det d p
  map_add' p q := by simp [det]; ring
  map_smul' c p := by simp [det]; ring

private theorem bad_corner (z : Plane) {ds : List Plane} (hn : ¬ds.Nodup)
    (hpos : ∀ d ∈ ds, 0 < d.2) : ∃ p ∈ corners z ds,
    p ∈ frontier (convexHull ℝ (corners z ds)) ∧
      p ∉ (convexHull ℝ (corners z ds)).extremePoints ℝ := by
  obtain ⟨d, hd, hrep⟩ := repeated hn
  let f := normal d
  have hf : f d = 0 := det_self' d
  let o := low f z ds
  have extend {v : Plane} (hv : v ∈ sums bits 0 (free f ds)) : o + v ∈ corners z ds := by
    rw [← sums_bits]
    exact (lift_bottom (C := bits) (by simp [bits]) (by simp [bits]) f z ds hv).1
  have hd' : d ∈ free f ds := by simp [free, hd, hf]
  have hp := extend (one_bit hd')
  have ho : o ∈ corners z ds := by simpa using extend (sums_base (C := bits) (by simp [bits]) 0 _)
  have h₂ := extend (hrep f hf)
  let p := o + d
  have h₀ : p - d ∈ convexHull ℝ (corners z ds) := by simpa [p] using subset_convexHull ℝ _ ho
  have h₂' : p + d ∈ convexHull ℝ (corners z ds) := by
    simpa [p, add_assoc] using subset_convexHull ℝ _ h₂
  refine ⟨p, hp, ⟨subset_closure (subset_convexHull ℝ _ hp), ?_⟩, ?_⟩
  · intro h
    obtain ⟨r, hr, hplus, _⟩ := wiggle h
    rw [hull_corners] at hplus
    have hle := (bottom Subset.rfl f z ds hplus).1
    change f o ≤ f ((o + d) + (r, 0)) at hle
    rw [map_add, map_add, hf] at hle
    have hr' : f (r, 0) = -d.2 * r := by simp [f, normal, det]
    rw [hr'] at hle
    nlinarith [mul_pos (hpos d hd) hr]
  · intro he
    have h' := (mem_extremePoints_iff_left.mp he).2 _ h₂' _ h₀ (mem_openSegment_add_sub p d)
    have h'' := congrArg Prod.snd h'
    simp at h''
    linarith [hpos d hd]

private theorem convex_parallelogram (u v : Plane) : Convex ℝ (latticeParallelogram u v) := by
  intro x hx y hy s t hs ht hst
  obtain ⟨a, b, h₁, h₂, h₃, h₄, rfl⟩ := hx
  obtain ⟨c, d, h₅, h₆, h₇, h₈, rfl⟩ := hy
  refine ⟨s*a + t*c, s*b + t*d, by positivity, ?_, by positivity, ?_, ?_⟩
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr h₂), mul_nonneg ht (sub_nonneg.mpr h₆)]
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr h₄), mul_nonneg ht (sub_nonneg.mpr h₈)]
  · module

/-- **Clean interior hulls and Fibonacci numbers.** Let $F_0 = 0$, $F_1 = 1$,
$F_{k+2} = F_{k+1} + F_k$ be the Fibonacci numbers. Let $1 \le a < n$ with $\gcd(a, n) = 1$, let
$P_{a,n} = \{s (1, 0) + t (a, n) : 0 \le s \le 1,\ 0 \le t \le 1\}$, and let $H$ be the convex
hull of the lattice points in the interior of $P_{a,n}$. Then the lattice points on the boundary of
$H$ are exactly the vertices of $H$ if and only if there is a natural number $k$ with $n = F_k$
and either $a = F_{k-1}$ or $a = F_{k-2}$.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
Corollary 1 (`integers-2026-A10-cor-1`). -/
public theorem interiorHull_stdCleanParallelogram_clean_iff_fib {a n : ℕ} (ha : 1 ≤ a)
    (han : a < n) (hcop : Nat.Coprime a n) :
    let H := convexHull ℝ (interior (stdCleanParallelogram a n) ∩ latticePoints)
    frontier H ∩ latticePoints = Set.extremePoints ℝ H ↔
      ∃ k : ℕ, n = Nat.fib k ∧ (a = Nat.fib (k - 1) ∨ a = Nat.fib (k - 2)) := by
  dsimp only
  let z : Plane := (1, 1)
  have hc : (n - a).Coprime a := by
    have he := Nat.sub_add_cancel han.le
    have hh : ((n - a) + a).Coprime a := by rw [he]; exact hcop.symm
    simpa only [Nat.coprime_add_self_left] using hh
  obtain ⟨ds, h⟩ := chain_exists (n-a) a (by omega) ha hc (0, 1) (1, 1) (by norm_num [det])
  have hS : interior (stdCleanParallelogram a n) ∩ latticePoints = corners z ds :=
    (actual_sites ha han).trans ((congrArg (fun s : Set Plane => {z} + s) h.sites_eq).trans
      (corners_translate z ds))
  have hpos (d : Plane) (hd : d ∈ ds) : 0 < d.2 := by
    obtain ⟨s, t, hp, rfl⟩ := h.cone d hd
    simpa using (show (0 : ℝ) < s + t by exact_mod_cast hp)
  let H := convexHull ℝ (corners z ds)
  have hclosed : IsClosed H := ((finite_corners z ds).isCompact_convexHull ℝ).isClosed
  have hsub : H ⊆ interior (stdCleanParallelogram a n) := by
    dsimp [H]
    rw [← hS]
    exact convexHull_min inter_subset_left (convex_parallelogram _ _).interior
  rw [← consecutive_iff ha han, hS, ← h.nodup]
  constructor
  · intro he
    by_contra hn
    obtain ⟨p, hp, hb, hne⟩ := bad_corner z hn hpos
    have hp' := hS.symm ▸ hp
    exact hne (he ▸ (show p ∈ frontier H ∩ latticePoints from ⟨hb, hp'.2⟩))
  · intro hd
    ext p
    constructor
    · rintro ⟨hb, hl⟩
      have hp : p ∈ H := hclosed.closure_eq ▸ hb.1
      exact good_corner hd h.parallel (hS ▸ ⟨hsub hp, hl⟩) hb
    · intro he
      have hp : p ∈ corners z ds := extremePoints_convexHull_subset he
      have hp' := hS.symm ▸ hp
      exact ⟨extreme_boundary he, hp'.2⟩

end MetaMathlibExt
