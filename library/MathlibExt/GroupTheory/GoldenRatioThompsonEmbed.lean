/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-embedding of Cleary's golden-ratio Thompson group

`MathlibExt.GroupTheory.GoldenRatioThompsonEmbedWanted.conjecture_refuted` proves that Cleary's
golden-ratio Thompson group does not embed into Thompson's group `F`. An embedding would give
a bounded walk with steps `p` and `-q`, where `p / q` is the golden ratio. A dyadic orbit in
`F` forces the step sequence to be eventually periodic. Boundedness would then require zero
displacement over a period, contradicting the irrationality of the golden ratio.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-16167-018`), CC BY 4.0.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-16167-018`), CC BY 4.0. Following Hyde and Moore (arXiv:2103.14911, Section 7), both
groups are subgroups of `PL₊(I)`: orientation-preserving piecewise-linear homeomorphisms of
`I = [0, 1]` with finitely many breakpoints, viewed as permutations of `ℝ` that are the identity
outside `I`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GoldenRatioThompsonEmbedWanted

/-- **Dyadic rationals.** A real number $x$ is dyadic when $x = a / 2^n$ for some integer $a$ and
some natural number $n$, that is, when $x$ lies in $\mathbb{Z}[1/2]$. -/
def IsDyadic (x : ℝ) : Prop :=
  ∃ (a : ℤ) (n : ℕ), x = a / 2 ^ n

/-- **Golden integers.** Let $\tau = (1 + \sqrt{5})/2$ be the golden ratio. A real number $x$ is a
golden integer when $x = a + b\tau$ for some integers $a$ and $b$. Since $\tau^2 = \tau + 1$, these
are exactly the elements of $\mathbb{Z}[\tau]$. -/
def IsGoldenInteger (x : ℝ) : Prop :=
  ∃ a b : ℤ, x = a + b * Real.goldenRatio

/-- **Piecewise-linear maps with prescribed breakpoints and slopes.** Let $B$ and $S$ be sets of
real numbers. A permutation $f$ of $\mathbb{R}$ is piecewise linear with breakpoints in $B$ and
slopes in $S$ when $f(x) = x$ for every $x \notin [0, 1]$, and there are a natural number $n$
and points $0 = t_0 < t_1 < \dots < t_{n+1} = 1$, all in $B$, such that for each $i \le n$ there
is $s \in S$ with $f(x) = f(t_i) + s (x - t_i)$ for all $x \in [t_i, t_{i+1}]$.

Adjacent pieces agree at the shared point, so $f$ restricts to a piecewise-linear homeomorphism
of $[0, 1]$ when the slopes are positive. -/
def IsPLHomeoWith (B S : Set ℝ) (f : Equiv.Perm ℝ) : Prop :=
  (∀ x, x ∉ Set.Icc (0 : ℝ) 1 → f x = x) ∧
    ∃ (n : ℕ) (t : Fin (n + 2) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      (∀ i, t i ∈ B) ∧
      ∀ i : Fin (n + 1), ∃ s ∈ S, ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ),
        f x = f (t i.castSucc) + s * (x - t i.castSucc)

/-- **Thompson's group F.** Thompson's group $F$ is the set of permutations $f$ of $\mathbb{R}$
such that $f(x) = x$ for every $x \notin [0, 1]$, and there are a natural number $n$ and points
$0 = t_0 < t_1 < \dots < t_{n+1} = 1$, each of the form $a / 2^m$ with $a \in \mathbb{Z}$ and
$m \in \mathbb{N}$, such that on each interval $[t_i, t_{i+1}]$ the map $f$ is affine with slope
$2^k$ for some integer $k$, that is, $f(x) = f(t_i) + 2^k (x - t_i)$ for all
$x \in [t_i, t_{i+1}]$. -/
def thompsonF : Set (Equiv.Perm ℝ) :=
  {f | IsPLHomeoWith {x | IsDyadic x} (Set.range fun k : ℤ => (2 : ℝ) ^ k) f}

/-- **Cleary's golden-ratio Thompson group.** Let $\tau = (1 + \sqrt{5})/2$ be the golden
ratio. Cleary's group $F_\tau$ is the set of permutations $f$ of $\mathbb{R}$ such that
$f(x) = x$ for every $x \notin [0, 1]$, and there are a natural number $n$ and points
$0 = t_0 < t_1 < \dots < t_{n+1} = 1$, each of the form $a + b\tau$ with $a, b \in \mathbb{Z}$,
such that on each interval $[t_i, t_{i+1}]$ the map $f$ is affine with slope $\tau^k$ for some
integer $k$, that is, $f(x) = f(t_i) + \tau^k (x - t_i)$ for all $x \in [t_i, t_{i+1}]$. -/
def clearyFTau : Set (Equiv.Perm ℝ) :=
  {f | IsPLHomeoWith {x | IsGoldenInteger x} (Set.range fun k : ℤ => Real.goldenRatio ^ k) f}

/-- **Golden-ratio Thompson embedding conjecture.** The proposition that there is a map
$\varphi$ from permutations of $\mathbb{R}$ to permutations of $\mathbb{R}$ that sends every
element of Cleary's golden-ratio Thompson group $F_\tau$ into Thompson's group $F$, is injective
on $F_\tau$, and satisfies $\varphi(g h) = \varphi(g) \varphi(h)$ for all $g, h \in F_\tau$,
where the product of permutations is composition.

Since $F_\tau$ is a group under composition, this says that $F_\tau$ embeds in $F$ as a group.

Source: record OWR-16167-018. -/
def conjecture : Prop :=
  ∃ φ : Equiv.Perm ℝ → Equiv.Perm ℝ, (∀ g ∈ clearyFTau, φ g ∈ thompsonF) ∧
    Set.InjOn φ clearyFTau ∧ ∀ g ∈ clearyFTau, ∀ h ∈ clearyFTau, φ (g * h) = φ g * φ h

open Set

local notation "τ" => Real.goldenRatio

private theorem golden_inv : τ⁻¹ = τ - 1 := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
  ring

private def goldenRing : Subring ℝ where
  carrier := {x | IsGoldenInteger x}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro x y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c + b * d, a * d + b * c + b * d, ?_⟩
    push_cast
    linear_combination (b : ℝ) * (d : ℝ) * Real.goldenRatio_sq

private theorem golden_mem : τ ∈ goldenRing :=
  ⟨0, 1, by simp⟩

private theorem golden_inv_mem : τ⁻¹ ∈ goldenRing := by
  rw [golden_inv]
  exact goldenRing.sub_mem golden_mem goldenRing.one_mem

private theorem floor_eq_of_floor_mul_eq {x y : ℝ} {c : ℤ} (hc : 0 < c)
    (h : ⌊(c : ℝ) * x⌋ = ⌊(c : ℝ) * y⌋) : ⌊x⌋ = ⌊y⌋ := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hcut (i : ℤ) : ⌊x⌋ < i ↔ ⌊y⌋ < i := by
    calc
      ⌊x⌋ < i ↔ x < (i : ℝ) := Int.floor_lt
      _ ↔ (c : ℝ) * x < ((c * i : ℤ) : ℝ) := by
        push_cast
        exact ⟨fun hh => mul_lt_mul_of_pos_left hh hc', fun hh =>
          lt_of_not_ge (fun hn => (not_lt_of_ge (mul_le_mul_of_nonneg_left hn hc'.le)) hh)⟩
      _ ↔ ⌊(c : ℝ) * x⌋ < c * i := Int.floor_lt.symm
      _ ↔ ⌊(c : ℝ) * y⌋ < c * i := by rw [h]
      _ ↔ (c : ℝ) * y < ((c * i : ℤ) : ℝ) := Int.floor_lt
      _ ↔ y < (i : ℝ) := by
        push_cast
        exact ⟨fun hh =>
          lt_of_not_ge (fun hn => (not_lt_of_ge (mul_le_mul_of_nonneg_left hn hc'.le)) hh),
          fun hh => mul_lt_mul_of_pos_left hh hc'⟩
      _ ↔ ⌊y⌋ < i := Int.floor_lt.symm
  apply le_antisymm
  · exact le_of_not_gt (fun hn => (not_lt_of_ge le_rfl) ((hcut _).mpr hn))
  · exact le_of_not_gt (fun hn => (not_lt_of_ge le_rfl) ((hcut _).mp hn))

private theorem zpow_two_nonneg_int {k : ℤ} (hk : 0 ≤ k) :
    ∃ c : ℤ, 0 < c ∧ (2 : ℝ) ^ k = (c : ℝ) := by
  lift k to ℕ using hk
  refine ⟨2 ^ k, by positivity, ?_⟩
  simp

private theorem bounded_int_sequence_repeats (a : ℕ → ℤ) {C : ℤ}
    (ha : ∀ n, a n ∈ Icc (-C) C) : ∃ i j, i < j ∧ a i = a j := by
  obtain ⟨i, _, j, _, hij, h⟩ :=
    infinite_univ.exists_ne_map_eq_of_mapsTo (fun n _ => ha n) (finite_Icc (-C) C)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j, hlt, h⟩
  · exact ⟨j, i, hlt, h.symm⟩

/-- Along a bounded dyadic orbit, the integer parts of successive points are eventually periodic
when the affine rule on each unit half-open interval has a power-of-two slope and integral
constant term. -/
private theorem dyadic_itinerary (x : ℕ → ℝ) (a b : ℤ → ℤ) (D : ℕ) (u : ℤ)
    (hstart : (2 : ℝ) ^ D * x 0 = u) {R : ℝ} (hR : ∀ n, |x n| ≤ R)
    (hstep : ∀ n, x (n + 1) = 2 ^ a ⌊x n⌋ * x n + b ⌊x n⌋) :
    ∃ i j, i < j ∧ ∀ k, ⌊x (i + k)⌋ = ⌊x (j + k)⌋ := by
  let level := Nat.rec (motive := fun _ => ℤ) (D : ℤ)
    (fun n prev => max 0 (prev - a ⌊x n⌋))
  have hn (n : ℕ) : 0 ≤ level n := by
    cases n with
    | zero => exact Int.natCast_nonneg D
    | succ n => exact le_max_left _ _
  have hgrid (n : ℕ) : ∃ c : ℤ, (2 : ℝ) ^ level n * x n = (c : ℝ) := by
    induction n with
    | zero => exact ⟨u, by simpa [level] using hstart⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      have he : 0 ≤ level (n + 1) + a ⌊x n⌋ - level n := by
        have := le_max_right (0 : ℤ) (level n - a ⌊x n⌋)
        change 0 ≤ max 0 (level n - a ⌊x n⌋) + a ⌊x n⌋ - level n
        omega
      obtain ⟨p, _, hp⟩ := zpow_two_nonneg_int he
      obtain ⟨q, _, hq⟩ := zpow_two_nonneg_int (hn (n + 1))
      refine ⟨p * c + q * b ⌊x n⌋, ?_⟩
      push_cast
      rw [hstep, mul_add, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← sub_add_cancel (level (n + 1) + a ⌊x n⌋) (level n),
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc, hc, hp, hq]
  by_cases hbdd : ∃ C : ℤ, ∀ N : ℕ, ∃ n ≥ N, level n ≤ C
  · obtain ⟨C, hC⟩ := hbdd
    choose next hnext hnextC using hC
    let ns := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ prev => next (prev + 1))
    have hns : StrictMono ns := strictMono_nat_of_lt_succ (fun i =>
      lt_of_lt_of_le (Nat.lt_succ_self _) (hnext (ns i + 1)))
    have hnsC (i : ℕ) : level (ns i) ≤ C := by
      cases i with
      | zero => exact hnextC 0
      | succ i => exact hnextC (ns i + 1)
    have hz (i : ℕ) : ∃ v : ℤ, (2 : ℝ) ^ C * x (ns i) = (v : ℝ) := by
      obtain ⟨p, _, hp⟩ := zpow_two_nonneg_int (sub_nonneg.mpr (hnsC i))
      obtain ⟨q, hq⟩ := hgrid (ns i)
      refine ⟨p * q, ?_⟩
      push_cast
      rw [← sub_add_cancel C (level (ns i)), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        mul_assoc, hq, hp]
    choose v hv using hz
    obtain ⟨B, hB⟩ := exists_int_gt ((2 : ℝ) ^ C * R)
    have hvB (i : ℕ) : v i ∈ Icc (-B) B := by
      have h : |(v i : ℝ)| ≤ (2 : ℝ) ^ C * R := by
        rw [← hv, abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
        exact mul_le_mul_of_nonneg_left (hR _) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      have hu := (abs_le.mp (h.trans hB.le)).2
      have hl := (abs_le.mp (h.trans hB.le)).1
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    obtain ⟨i, j, hij, heq⟩ := bounded_int_sequence_repeats v hvB
    have h : x (ns i) = x (ns j) := by
      apply mul_left_cancel₀ (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
      rw [hv, hv, heq]
    refine ⟨ns i, ns j, hns hij, ?_⟩
    suffices he : ∀ k, x (ns i + k) = x (ns j + k) from fun k => congrArg Int.floor (he k)
    intro k
    induction k with
    | zero => simpa using h
    | succ k hk =>
      simp only [← Nat.add_assoc, hstep, hk]
  push Not at hbdd
  obtain ⟨N, hN⟩ := hbdd 0
  have hr' (n : ℕ) (h : N ≤ n) : level (n + 1) = level n - a ⌊x n⌋ := by
    have hp := hN (n + 1) (by omega)
    change 0 < max 0 (level n - a ⌊x n⌋) at hp
    change max 0 (level n - a ⌊x n⌋) = level n - a ⌊x n⌋
    omega
  have hmin (start : ℕ) :
      ∃ j ≥ start, ∀ k ≥ start, level j ≤ level k := by
    let u : Set ℤ := level '' Ici start
    have hne : u.Nonempty := ⟨level start, start, mem_Ici.mpr le_rfl, rfl⟩
    have hb : ∀ i ∈ u, 0 ≤ i := by rintro _ ⟨n, _, rfl⟩; exact hn n
    obtain ⟨m, hm, hle⟩ := Int.exists_least_of_bdd ⟨0, hb⟩ hne
    obtain ⟨j, hj, rfl⟩ := hm
    exact ⟨j, hj, fun k hk => hle (level k) ⟨k, mem_Ici.mpr hk, rfl⟩⟩
  choose find hfind hfindMin using hmin
  let ns := Nat.rec (motive := fun _ => ℕ) (find N) (fun _ prev => find (prev + 1))
  have hns : StrictMono ns := strictMono_nat_of_lt_succ (fun i =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (hfind (ns i + 1)))
  have hnsN : ∀ i, N ≤ ns i := fun i => (hfind N).trans (hns.monotone (Nat.zero_le i))
  have hnsMin (i k : ℕ) (hk : ns i ≤ k) : level (ns i) ≤ level k := by
    cases i with
    | zero => exact hfindMin N k ((hfind N).trans hk)
    | succ i => exact hfindMin (ns i + 1) k ((hfind _).trans hk)
  obtain ⟨B, hB⟩ := exists_int_gt (R + 1)
  have hBnd (i : ℕ) : ⌊x (ns i)⌋ ∈ Icc (-B) B := by
    have hh := abs_le.mp (hR (ns i))
    refine ⟨Int.le_floor.mpr ?_, (Int.floor_lt.mpr ?_).le⟩
    · rw [Int.cast_neg]
      linarith [hh.1]
    · linarith [hh.2]
  obtain ⟨i, j, hij, hcell⟩ := bounded_int_sequence_repeats (fun i => ⌊x (ns i)⌋) hBnd
  let u₀ := ns i
  let v₀ := ns j
  let gap (k : ℕ) := level (u₀ + k) - level u₀
  have hgap (k : ℕ) : 0 ≤ gap k := sub_nonneg.mpr (hnsMin i _ (by omega))
  refine ⟨u₀, v₀, hns hij, ?_⟩
  have hcompare (k : ℕ) : ∃ c : ℤ,
      (2 : ℝ) ^ gap k * x (u₀ + k) = x u₀ + c ∧
      (2 : ℝ) ^ gap k * x (v₀ + k) = x v₀ + c := by
    induction k with
    | zero => exact ⟨0, by simp [gap], by simp [gap]⟩
    | succ k ih =>
      obtain ⟨c, hcu, hcv⟩ := ih
      obtain ⟨p, hp, hp'⟩ := zpow_two_nonneg_int (hgap k)
      have he : ⌊x (u₀ + k)⌋ = ⌊x (v₀ + k)⌋ := by
        apply floor_eq_of_floor_mul_eq hp
        rw [← hp', hcu, hcv, Int.floor_add_intCast, Int.floor_add_intCast, hcell]
      have hg : gap (k + 1) + a ⌊x (u₀ + k)⌋ = gap k := by
        change level (u₀ + (k + 1)) - level u₀ + a ⌊x (u₀ + k)⌋ =
          level (u₀ + k) - level u₀
        have hle : N ≤ u₀ + k := (hnsN i).trans (Nat.le_add_right _ _)
        rw [← Nat.add_assoc, hr' (u₀ + k) hle]
        omega
      obtain ⟨q, _, hq⟩ := zpow_two_nonneg_int (hgap (k + 1))
      refine ⟨c + q * b ⌊x (u₀ + k)⌋, ?_, ?_⟩ <;> push_cast
      · rw [← Nat.add_assoc u₀ k 1, hstep, mul_add, ← mul_assoc,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hg, hcu, hq]
        ring
      · rw [← Nat.add_assoc v₀ k 1, hstep, ← he, mul_add, ← mul_assoc,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hg, hcv, hq]
        ring
  intro k
  obtain ⟨c, hcu, hcv⟩ := hcompare k
  obtain ⟨p, hp, hp'⟩ := zpow_two_nonneg_int (hgap k)
  apply floor_eq_of_floor_mul_eq hp
  rw [← hp', hcu, hcv, Int.floor_add_intCast, Int.floor_add_intCast, hcell]

private theorem piece_cover {n : ℕ} (t : Fin (n + 2) → ℝ) {x : ℝ}
    (hx : x ∈ Icc (t 0) (t (Fin.last (n + 1)))) :
    ∃ i : Fin (n + 1), x ∈ Icc (t i.castSucc) (t i.succ) := by
  classical
  let s := Finset.univ.filter (fun i : Fin (n + 1) => t i.castSucc ≤ x)
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
  let i := s.max' hs
  have hi : t i.castSucc ≤ x := (Finset.mem_filter.mp (s.max'_mem hs)).2
  refine ⟨i, hi, ?_⟩
  by_contra! h
  by_cases hi' : i.val + 1 < n + 1
  · let j : Fin (n + 1) := ⟨i.val + 1, hi'⟩
    have hji : j.castSucc = i.succ := Fin.ext rfl
    have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji ▸ h.le⟩
    have := s.le_max' j hj
    change i.val + 1 ≤ i.val at this
    omega
  · have he : i.succ = Fin.last (n + 1) := Fin.ext (by have := i.isLt; simp; omega)
    rw [he] at h
    exact (not_lt_of_ge hx.2) h

private theorem pl_maps_interval {B S : Set ℝ} {f : Equiv.Perm ℝ}
    (h : IsPLHomeoWith B S f) : MapsTo f (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro x hx
  by_contra hf
  have he := f.injective (h.1 (f x) hf)
  exact hf (he.symm ▸ hx)

private theorem pl_mono {B S : Set ℝ} {f : Equiv.Perm ℝ} (h : IsPLHomeoWith B S f)
    (hpos : ∀ s ∈ S, 0 < s) : StrictMono f := by
  have hmap := pl_maps_interval h
  rcases h with ⟨hout, n, t, hm, h0, h1, _, hform⟩
  have hs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ∃ i : Fin (n + 1), x ∈ Icc (t i.castSucc) (t i.succ) := by
    apply piece_cover t
    simpa [h0, h1] using hx
  have hpiece (i : Fin (n + 1)) : MonotoneOn f (Icc (t i.castSucc) (t i.succ)) := by
    intro x hx y hy hxy
    obtain ⟨s, hS, h⟩ := hform i
    rw [h x hx, h y hy]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) (hpos s hS).le) _
  have hmo : Monotone (fun i => f (t i)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hi : t i.castSucc ≤ t i.succ := hm.monotone (by exact Nat.le_succ _)
    exact hpiece i ⟨le_rfl, hi⟩ ⟨hi, le_rfl⟩ hi
  apply Monotone.strictMono_of_injective _ f.injective
  intro x y hxy
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · obtain ⟨i, hi⟩ := hs x hx
      obtain ⟨j, hj⟩ := hs y hy
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hij' : i.succ ≤ j.castSucc := by
          change i.val + 1 ≤ j.val
          exact Nat.succ_le_of_lt hij
        have hi' : t i.castSucc ≤ t i.succ := hi.1.trans hi.2
        have hj' : t j.castSucc ≤ t j.succ := hj.1.trans hj.2
        exact (hpiece i hi ⟨hi', le_rfl⟩ hi.2).trans
          ((hmo hij').trans (hpiece j ⟨le_rfl, hj'⟩ hj hj.1))
      · exact hpiece i hi hj hxy
      · have hij' : j.succ ≤ i.castSucc := by
          change j.val + 1 ≤ i.val
          exact Nat.succ_le_of_lt hij
        have he := hxy.antisymm (hj.2.trans ((hm.monotone hij').trans hi.1))
        rw [he]
    · rw [hout y hy]
      exact (hmap hx).2.trans (by by_contra! hy'; exact hy ⟨hx.1.trans hxy, hy'.le⟩)
  · rw [hout x hx]
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · exact (by by_contra! hx'; exact hx ⟨hx'.le, hxy.trans hy.2⟩ : x ≤ 0).trans (hmap hy).1
    · simpa only [hout y hy] using hxy

private theorem pl_endpoints {B S : Set ℝ} {f : Equiv.Perm ℝ} (h : IsPLHomeoWith B S f)
    (hm : StrictMono f) : f 0 = 0 ∧ f 1 = 1 := by
  have hs {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : f.symm y ∈ Icc (0 : ℝ) 1 := by
    by_contra hf
    have he := (h.1 _ hf).symm.trans (f.apply_symm_apply y)
    exact hf (he.symm ▸ hy)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨?_, ?_⟩
  · refine le_antisymm ?_ (pl_maps_interval h h0).1
    simpa using hm.monotone (hs h0).1
  · refine le_antisymm (pl_maps_interval h h1).2 ?_
    simpa using hm.monotone (hs h1).2

private theorem pl_maps_ring {A : Subring ℝ} {S : Set ℝ} {f : Equiv.Perm ℝ}
    (h : IsPLHomeoWith A S f) (hpos : ∀ s ∈ S, 0 < s) (hS : S ⊆ A) :
    MapsTo f A A := by
  obtain ⟨h0, _⟩ := pl_endpoints h (pl_mono h hpos)
  rcases h with ⟨hout, n, t, ht, ht0, ht1, hmem, hform⟩
  have hv (i : Fin (n + 2)) : f (t i) ∈ A := by
    induction i using Fin.induction with
    | zero => simp [ht0, h0]
    | succ i ih =>
      obtain ⟨s, hs, hf⟩ := hform i
      rw [hf _ ⟨ht.monotone (by exact Nat.le_succ _), le_rfl⟩]
      exact A.add_mem ih (A.mul_mem (hS hs) (A.sub_mem (hmem _) (hmem _)))
  intro x hx
  by_cases hx' : x ∈ Icc (0 : ℝ) 1
  · obtain ⟨i, hi⟩ := piece_cover t (by simpa [ht0, ht1] using hx')
    obtain ⟨s, hs, hf⟩ := hform i
    rw [hf x hi]
    exact A.add_mem (hv _) (A.mul_mem (hS hs) (A.sub_mem hx (hmem _)))
  · rwa [hout x hx']

private theorem pl_inv {A : Subring ℝ} {r : ℝ} (hr : 0 < r)
    (hS : Set.range (fun k : ℤ => r ^ k) ⊆ A) {f : Equiv.Perm ℝ}
    (hf : IsPLHomeoWith A (Set.range fun k : ℤ => r ^ k) f) :
    IsPLHomeoWith A (Set.range fun k : ℤ => r ^ k) f⁻¹ := by
  have hpos : ∀ s ∈ Set.range (fun k : ℤ => r ^ k), 0 < s :=
    by rintro _ ⟨k, rfl⟩; exact zpow_pos hr k
  have hm := pl_mono hf hpos
  have hmap := pl_maps_ring hf hpos hS
  obtain ⟨h0, h1⟩ := pl_endpoints hf hm
  obtain ⟨hout, n, t, ht, ht0, ht1, hmem, hform⟩ := hf
  refine ⟨?_, n, f ∘ t, hm.comp ht, ?_, ?_, fun i => hmap (hmem i), ?_⟩
  · intro x hx
    apply f.injective
    exact (f.apply_symm_apply x).trans (hout x hx).symm
  · simpa only [Function.comp_apply, ht0] using h0
  · simpa only [Function.comp_apply, ht1] using h1
  · intro i
    obtain ⟨_, ⟨k, rfl⟩, he⟩ := hform i
    refine ⟨r ^ (-k), ⟨-k, rfl⟩, ?_⟩
    intro x hx
    let y := f.symm x
    have hfy : f y = x := f.apply_symm_apply x
    have hy : y ∈ Icc (t i.castSucc) (t i.succ) := by
      refine ⟨hm.le_iff_le.mp ?_, hm.le_iff_le.mp ?_⟩
      · simpa only [Function.comp_apply, hfy] using hx.1
      · simpa only [Function.comp_apply, hfy] using hx.2
    have hy' := he y hy
    change y = f.symm (f (t i.castSucc)) + r ^ (-k) * (x - f (t i.castSucc))
    rw [f.symm_apply_apply, zpow_neg, ← hfy, hy']
    have hn : r ^ k ≠ 0 := zpow_ne_zero k hr.ne'
    field_simp
    ring

private theorem piece_refines {n : ℕ} {t : Fin (n + 2) → ℝ}
    {a b : ℝ} (hab : a < b) (ha : t 0 ≤ a) (hb : b ≤ t (Fin.last (n + 1)))
    (h : ∀ i, t i ∉ Ioo a b) :
    ∃ i : Fin (n + 1), Icc a b ⊆ Icc (t i.castSucc) (t i.succ) := by
  let x := (a + b) / 2
  have hx₁ : a < x := by dsimp [x]; linarith
  have hx₂ : x < b := by dsimp [x]; linarith
  obtain ⟨i, hi⟩ := piece_cover t ⟨ha.trans hx₁.le, hx₂.le.trans hb⟩
  have hl : t i.castSucc ≤ a := by
    by_contra! hc
    exact h _ ⟨hc, hi.1.trans_lt hx₂⟩
  have hr : b ≤ t i.succ := by
    by_contra! hc
    exact h _ ⟨hx₁.trans_le hi.2, hc⟩
  exact ⟨i, Icc_subset_Icc hl hr⟩

private theorem pl_mul {A : Subring ℝ} {r : ℝ} (hr : 0 < r)
    (hS : Set.range (fun k : ℤ => r ^ k) ⊆ A) {f g : Equiv.Perm ℝ}
    (hf : IsPLHomeoWith A (Set.range fun k : ℤ => r ^ k) f)
    (hg : IsPLHomeoWith A (Set.range fun k : ℤ => r ^ k) g) :
    IsPLHomeoWith A (Set.range fun k : ℤ => r ^ k) (f * g) := by
  classical
  have hpos : ∀ s ∈ Set.range (fun k : ℤ => r ^ k), 0 < s :=
    by rintro _ ⟨k, rfl⟩; exact zpow_pos hr k
  have hm := pl_mono hg hpos
  have hgm := pl_maps_ring (pl_inv hr hS hg) hpos hS
  obtain ⟨hg0, hg1⟩ := pl_endpoints hg hm
  obtain ⟨hfo, n, t, ht, ht0, ht1, htm, htf⟩ := hf
  obtain ⟨hgo, m, v, hv, hv0, hv1, hvm, hvf⟩ := hg
  let s : Finset ℝ := (Finset.univ.image v) ∪ (Finset.univ.image (fun i => g.symm (t i)))
  have hleft : (0 : ℝ) ∈ s := by
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hv0⟩)
  have hright : (1 : ℝ) ∈ s := by
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, hv1⟩)
  have hs (x : ℝ) (hx : x ∈ s) : x ∈ A ∧ x ∈ Icc (0 : ℝ) 1 := by
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨hvm i, by simpa [hv0, hv1] using
        (show v i ∈ Icc (v 0) (v (Fin.last _)) from
          ⟨hv.monotone (Fin.zero_le _), hv.monotone (Fin.le_last _)⟩)⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hgm (htm i), hm.le_iff_le.mp ?_, hm.le_iff_le.mp ?_⟩
      · simpa only [hg0, g.apply_symm_apply, ht0] using ht.monotone (Fin.zero_le i)
      · simpa only [hg1, g.apply_symm_apply, ht1] using ht.monotone (Fin.le_last i)
  have hsCard : 2 ≤ s.card := by
    simpa using Finset.card_le_card (show ({(0 : ℝ), 1} : Finset ℝ) ⊆ s by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hleft
      · exact hright)
  let k := s.card - 2
  have hk : s.card = k + 2 := by dsimp [k]; omega
  let w := s.orderEmbOfFin hk
  have hw := w.strictMono
  have hwm (i : Fin (k + 2)) : w i ∈ s := s.orderEmbOfFin_mem hk i
  have hwi {x : ℝ} (hx : x ∈ s) : ∃ i, w i = x :=
    Set.mem_range.mp (by simpa [w, Finset.range_orderEmbOfFin] using hx)
  have hw0 : w 0 = 0 := by
    obtain ⟨j, hj⟩ := hwi hleft
    exact ((hw.monotone (Fin.zero_le j)).trans_eq hj).antisymm (hs _ (hwm 0)).2.1
  have hw1 : w (Fin.last (k + 1)) = 1 := by
    obtain ⟨j, hj⟩ := hwi hright
    exact (hs _ (hwm _)).2.2.antisymm (hj ▸ hw.monotone (Fin.le_last j))
  refine ⟨?_, k, w, hw, hw0, hw1, fun i => (hs _ (hwm i)).1, ?_⟩
  · intro x hx
    change f (g x) = x
    rw [hgo x hx, hfo x hx]
  · intro i
    let a := w i.castSucc
    let b := w i.succ
    have hab : a < b := hw (by exact Nat.lt_succ_self _)
    have hi (x : ℝ) (hx : x ∈ s) : x ∉ Ioo a b := by
      obtain ⟨j, rfl⟩ := hwi hx
      intro hj
      have h₁ := hw.lt_iff_lt.mp hj.1
      have h₂ := hw.lt_iff_lt.mp hj.2
      change i.val < j.val at h₁
      change j.val < i.val + 1 at h₂
      omega
    have ha : 0 ≤ a := (hs _ (hwm _)).2.1
    have hb : b ≤ 1 := (hs _ (hwm _)).2.2
    obtain ⟨j, hj⟩ := piece_refines hab (hv0 ▸ ha) (hv1 ▸ hb)
      (fun l => hi _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)))
    obtain ⟨l, hl⟩ := piece_refines (t := t) (hm hab)
      (by rw [ht0, ← hg0]; exact hm.monotone ha) (by rw [ht1, ← hg1]; exact hm.monotone hb)
      (by
        intro q hq
        apply hi _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩))
        exact ⟨hm.lt_iff_lt.mp (by simpa using hq.1), hm.lt_iff_lt.mp (by simpa using hq.2)⟩)
    obtain ⟨_, ⟨u, rfl⟩, he⟩ := hvf j
    obtain ⟨_, ⟨z, rfl⟩, he'⟩ := htf l
    refine ⟨r ^ (z + u), ⟨z + u, rfl⟩, ?_⟩
    intro x hx
    have hax : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hx' (y : ℝ) (hy : y ∈ Icc a b) : g y ∈ Icc (g a) (g b) :=
      ⟨hm.monotone hy.1, hm.monotone hy.2⟩
    change f (g x) = f (g a) + r ^ (z + u) * (x - a)
    rw [he' _ (hl (hx' _ hx)), he' _ (hl (hx' _ hax)), he _ (hj hx), he _ (hj hax),
      zpow_add₀ hr.ne']
    ring

private def dyadicRing : Subring ℝ where
  carrier := {x | IsDyadic x}
  zero_mem' := ⟨0, 0, by norm_num⟩
  one_mem' := ⟨1, 0, by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨a, n, rfl⟩ ⟨b, m, rfl⟩
    refine ⟨a * 2 ^ m + b * 2 ^ n, n + m, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  neg_mem' := by
    rintro _ ⟨a, n, rfl⟩
    exact ⟨-a, n, by simp [neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨a, n, rfl⟩ ⟨b, m, rfl⟩
    exact ⟨a * b, n + m, by simp [pow_add, div_mul_div_comm]⟩

private theorem dyadic_pow : Set.range (fun k : ℤ => (2 : ℝ) ^ k) ⊆ dyadicRing := by
  rintro _ ⟨k, rfl⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨2 ^ n, 0, by simp⟩
  · exact ⟨1, n, by simp [zpow_neg, one_div]⟩

private theorem golden_pow : Set.range (fun k : ℤ => τ ^ k) ⊆ goldenRing := by
  rintro _ ⟨k, rfl⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · change τ ^ (n : ℤ) ∈ goldenRing
    rw [zpow_natCast]
    exact goldenRing.pow_mem golden_mem n
  · change τ ^ (-(n : ℤ)) ∈ goldenRing
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact goldenRing.pow_mem golden_inv_mem n

private theorem pl_one {A : Subring ℝ} {r : ℝ} :
    IsPLHomeoWith A (Set.range fun k : ℤ => r ^ k) (1 : Equiv.Perm ℝ) := by
  refine ⟨fun _ _ => rfl, 0, ![0, 1], ?_, rfl, rfl, ?_, ?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact zero_lt_one
  · intro i
    fin_cases i
    · exact A.zero_mem
    · exact A.one_mem
  · intro i
    fin_cases i
    exact ⟨1, ⟨0, zpow_zero _⟩, fun x _ => by simp⟩

private def plSubgroup (A : Subring ℝ) {r : ℝ} (hr : 0 < r)
    (hS : Set.range (fun k : ℤ => r ^ k) ⊆ A) : Subgroup (Equiv.Perm ℝ) where
  carrier := {f | IsPLHomeoWith A (Set.range fun k : ℤ => r ^ k) f}
  one_mem' := pl_one
  mul_mem' := pl_mul hr hS
  inv_mem' := pl_inv hr hS

private noncomputable abbrev sourceGroup := plSubgroup goldenRing Real.goldenRatio_pos golden_pow
private abbrev targetGroup := plSubgroup dyadicRing (by norm_num : (0 : ℝ) < 2) dyadic_pow

private theorem target_mono (f : targetGroup) : StrictMono (f.val : ℝ → ℝ) :=
  pl_mono f.property (by rintro _ ⟨n, rfl⟩; exact zpow_pos (by norm_num) n)

private theorem target_cont (f : targetGroup) : Continuous (f.val : ℝ → ℝ) := by
  let e : ℝ ≃o ℝ :=
    { f.val with
      map_rel_iff' := (target_mono f).le_iff_le }
  exact e.continuous

private theorem target_endpoints (f : targetGroup) : f.val 0 = 0 ∧ f.val 1 = 1 :=
  pl_endpoints f.property (target_mono f)

private theorem piece_cover_right {n : ℕ} (t : Fin (n + 2) → ℝ) (ht : StrictMono t)
    {x : ℝ} (hx : x ∈ Ico (t 0) (t (Fin.last (n + 1)))) :
    ∃ i : Fin (n + 1), x ∈ Ico (t i.castSucc) (t i.succ) := by
  obtain ⟨i, hi⟩ := piece_cover t ⟨hx.1, hx.2.le⟩
  rcases lt_or_eq_of_le hi.2 with h | h
  · exact ⟨i, hi.1, h⟩
  have hn : i.val + 1 < n + 1 := by
    by_contra! hle
    have he : i.succ = Fin.last (n + 1) :=
      Fin.ext (by have := i.isLt; simp; omega)
    exact (ne_of_lt hx.2) (h.trans (congrArg t he))
  let j : Fin (n + 1) := ⟨i.val + 1, hn⟩
  have hji : j.castSucc = i.succ := Fin.ext rfl
  exact ⟨j, (h.trans (congrArg t hji.symm)).ge, h ▸ ht (by exact Nat.lt_succ_self _)⟩

private def leftBoundaries (f : ℝ → ℝ) : Set ℝ :=
  {a | f a = a ∧ ∃ b > a, ∀ x ∈ Ioo a b, f x ≠ x}

private theorem target_boundaries_finite (f : targetGroup) : (leftBoundaries f.val).Finite := by
  obtain ⟨hout, n, t, ht, h0, h1, _, hpl⟩ := f.property
  have hc (x : ℝ) (hx : x ∈ leftBoundaries f.val) : x ∈ Ico (0 : ℝ) 1 := by
    obtain ⟨_, b, hb, h⟩ := hx
    refine ⟨?_, ?_⟩
    · by_contra! hx
      obtain ⟨y, hxy, hy⟩ : ∃ y, x < y ∧ y < min 0 b := exists_between (lt_min hx hb)
      exact h y ⟨hxy, hy.trans_le (min_le_right _ _)⟩
        (hout y (fun hy' => (not_lt_of_ge hy'.1) (hy.trans_le (min_le_left _ _))))
    · by_contra! hx
      obtain ⟨y, hxy, hy⟩ := exists_between hb
      exact h y ⟨hxy, hy⟩ (hout y (fun hy' => (not_lt_of_ge hy'.2) (hx.trans_lt hxy)))
  have hcover : leftBoundaries f.val ⊆ ⋃ i : Fin (n + 1),
      leftBoundaries f.val ∩ Ico (t i.castSucc) (t i.succ) := by
    intro x hx
    obtain ⟨i, hi⟩ := piece_cover_right t ht (by simpa [h0, h1] using hc x hx)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  refine (finite_iUnion fun i => ?_).subset hcover
  apply Set.Subsingleton.finite
  intro a ha b hb
  obtain ⟨s, _, hf⟩ := hpl i
  have hA := hf a ⟨ha.2.1, ha.2.2.le⟩
  have hB := hf b ⟨hb.2.1, hb.2.2.le⟩
  rw [ha.1.1] at hA
  rw [hb.1.1] at hB
  by_contra hab
  have hs : s = 1 := by
    have h : (s - 1) * (a - b) = 0 := by linear_combination hB - hA
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hab))
  obtain ⟨c, hac, hne⟩ := ha.1.2
  obtain ⟨x, hax, hxc⟩ := exists_between (lt_min hac ha.2.2)
  have hx := hf x ⟨ha.2.1.trans hax.le, hxc.le.trans (min_le_right _ _)⟩
  apply hne x ⟨hax, hxc.trans_le (min_le_left _ _)⟩
  rw [hs] at hA hx
  linarith

private theorem greatest_fixed_below (f : targetGroup) {x : ℝ} (hx : f.val x ≠ x) :
    ∃ a < x, a ∈ leftBoundaries f.val ∧ ∀ y ∈ Ioc a x, f.val y ≠ y := by
  have hx₀ : 0 ≤ x := by
    by_contra! h
    exact hx (f.property.1 x (fun hh => (not_lt_of_ge hh.1) h))
  let s := Iic x ∩ {y | f.val y = y}
  have hc : IsClosed s := isClosed_Iic.inter (isClosed_eq (target_cont f) continuous_id)
  have hn : s.Nonempty := ⟨0, hx₀, (target_endpoints f).1⟩
  have hb : BddAbove s := ⟨x, fun _ hy => hy.1⟩
  let a := sSup s
  have ha : a ∈ s := hc.csSup_mem hn hb
  have hax : a < x := lt_of_le_of_ne ha.1 (fun h => hx (h ▸ ha.2))
  have hnot (y : ℝ) (hy : y ∈ Ioc a x) : f.val y ≠ y :=
    fun h => (not_lt_of_ge (le_csSup hb ⟨hy.2, h⟩)) hy.1
  exact ⟨a, hax, ⟨ha.2, x, hax, fun y hy => hnot y ⟨hy.1, hy.2.le⟩⟩, hnot⟩

-- A positive permutation of finitely many left support endpoints fixes each endpoint.
private theorem target_commuting_fixes_boundary (f g : targetGroup) (hfg : Commute f g) :
    EqOn g.val id (leftBoundaries f.val) := by
  have hcom (x : ℝ) : f.val (g.val x) = g.val (f.val x) :=
    DFunLike.congr_fun (congrArg Subtype.val hfg.eq) x
  have hmap : MapsTo g.val (leftBoundaries f.val) (leftBoundaries f.val) := by
    intro a ha
    obtain ⟨he, b, hab, hnon⟩ := ha
    refine ⟨(hcom a).trans (congrArg g.val he), g.val b, target_mono g hab, ?_⟩
    intro x hx hf
    obtain ⟨y, rfl⟩ := g.val.surjective x
    have hy : y ∈ Ioo a b := ⟨(target_mono g).lt_iff_lt.mp hx.1,
      (target_mono g).lt_iff_lt.mp hx.2⟩
    exact hnon y hy (g.val.injective ((hcom y).symm.trans hf))
  intro a ha
  let s := leftBoundaries f.val
  let orbit : ℕ → ℝ := fun n => g.val^[n] a
  have hnext (n : ℕ) : orbit (n + 1) = g.val (orbit n) := Function.iterate_succ_apply' _ _ _
  have horbit (n : ℕ) : orbit n ∈ s := by
    induction n with
    | zero => exact ha
    | succ n ih => rw [hnext]; exact hmap ih
  suffices ¬ Function.Injective orbit from by
    by_contra hne
    apply this
    rcases lt_or_gt_of_ne hne with h | h
    · apply (strictAnti_nat_of_succ_lt fun n => ?_).injective
      induction n with
      | zero => exact h
      | succ n ih =>
        calc
          orbit (n + 2) = g.val (orbit (n + 1)) := hnext (n + 1)
          _ < g.val (orbit n) := target_mono g ih
          _ = orbit (n + 1) := (hnext n).symm
    · apply (strictMono_nat_of_lt_succ fun n => ?_).injective
      induction n with
      | zero => exact h
      | succ n ih =>
        calc
          orbit (n + 1) = g.val (orbit n) := hnext n
          _ < g.val (orbit (n + 1)) := target_mono g ih
          _ = orbit (n + 2) := (hnext (n + 1)).symm
  exact fun h =>
    (target_boundaries_finite f).not_infinite (infinite_of_injective_forall_mem h horbit)

private theorem target_affine_right (f : targetGroup) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ b > x, ∃ u : ℝ, ∀ y ∈ Icc x b, f.val y = f.val x + u * (y - x) := by
  obtain ⟨_, n, t, ht, h0, h1, _, hpl⟩ := f.property
  obtain ⟨i, hi⟩ := piece_cover_right t ht (by simpa [h0, h1] using hx)
  obtain ⟨s, _, hf⟩ := hpl i
  refine ⟨t i.succ, hi.2, s, fun y hy => ?_⟩
  rw [hf y ⟨hi.1.trans hy.1, hy.2⟩, hf x ⟨hi.1, hi.2.le⟩]
  ring

-- Two maps centralizing a bump commute near its left endpoint, hence on its whole support
-- component. A left endpoint of the commutator's support would otherwise be fixed by the bump.
private theorem centralizers_commute_on_moved (c f g : targetGroup)
    (hf : Commute c f) (hg : Commute c g) {x : ℝ} (hx : c.val x ≠ x) :
    (f * g).val x = (g * f).val x := by
  obtain ⟨a, hax, ha, hnofix⟩ := greatest_fixed_below c hx
  have hfa : f.val a = a := target_commuting_fixes_boundary c f hf ha
  have hga : g.val a = a := target_commuting_fixes_boundary c g hg ha
  have hau : a ∈ Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · by_contra! h
      obtain ⟨y, hay, hy⟩ := exists_between (lt_min h hax)
      exact hnofix y ⟨hay, hy.le.trans (min_le_right _ _)⟩
        (c.property.1 y (fun hc => (not_lt_of_ge hc.1) (hy.trans_le (min_le_left _ _))))
    · by_contra! h
      exact hx (c.property.1 x (fun hc => (not_lt_of_ge hc.2) (h.trans_lt hax)))
  obtain ⟨b, hb, s, hfl⟩ := target_affine_right f hau
  obtain ⟨d, hd, t, hgl⟩ := target_affine_right g hau
  let e := min (min b d) (min (f.val.symm d) (g.val.symm b))
  have he : a < e := lt_min (lt_min hb hd) (lt_min
    ((target_mono f).lt_iff_lt.mp (by simpa [hfa] using hd))
    ((target_mono g).lt_iff_lt.mp (by simpa [hga] using hb)))
  have heq (z : ℝ) (hz : z ∈ Icc a e) : (f * g).val z = (g * f).val z := by
    have hz₁ : z ≤ b := hz.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hz₂ : z ≤ d := hz.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hz₃ : f.val z ≤ d := by
      simpa using (target_mono f).monotone
        (hz.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hz₄ : g.val z ≤ b := by
      simpa using (target_mono g).monotone
        (hz.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hfg' : a ≤ g.val z := hga ▸ (target_mono g).monotone hz.1
    have hgf' : a ≤ f.val z := hfa ▸ (target_mono f).monotone hz.1
    change f.val (g.val z) = g.val (f.val z)
    rw [hfl _ ⟨hfg', hz₄⟩, hgl _ ⟨hgf', hz₃⟩, hfl _ ⟨hz.1, hz₁⟩,
      hgl _ ⟨hz.1, hz₂⟩, hfa, hga]
    ring
  let w := (g * f)⁻¹ * (f * g)
  have hw : Commute w c := ((hg.symm.mul_left hf.symm).inv_left).mul_left (hf.symm.mul_left hg.symm)
  have hfix (z : ℝ) (hz : z ∈ Icc a e) : w.val z = z := by
    change (g * f).val.symm ((f * g).val z) = z
    rw [heq z hz, Equiv.symm_apply_apply]
  by_contra! hxy
  have hwx : w.val x ≠ x := by
    intro h
    apply hxy
    change (g * f).val.symm ((f * g).val x) = x at h
    exact ((g * f).val.apply_symm_apply ((f * g).val x)).symm.trans
      (congrArg (g * f).val h)
  obtain ⟨p, hpx, hp, hpm⟩ := greatest_fixed_below w hwx
  obtain ⟨z, haz, hzm⟩ := exists_between (lt_min hax he)
  have hpz : z ≤ p := by
    by_contra! hl
    exact hpm z ⟨hl, hzm.le.trans (min_le_left _ _)⟩
      (hfix z ⟨haz.le, hzm.le.trans (min_le_right _ _)⟩)
  exact hnofix p ⟨haz.trans_le hpz, hpx.le⟩ (target_commuting_fixes_boundary w c hw hp)

private def moved (f : Equiv.Perm ℝ) : Set ℝ := {x | f x ≠ x}

private theorem golden_bump {l r d : ℝ} (hl : l ∈ goldenRing) (hr : r ∈ goldenRing)
    (hd : d ∈ goldenRing) (hl₀ : 0 < l) (hr₁ : r < 1) (hd₀ : 0 < d)
    (hsep : l + τ * d < r - τ ^ 2 * d) :
    ∃ f : sourceGroup, moved f.val = Ioo l r ∧
      ∀ x ∈ Icc (l + τ * d) (r - τ ^ 2 * d), f.val x = x + d := by
  let a := l + τ * d
  let b := r - τ ^ 2 * d
  have ht := Real.one_lt_goldenRatio
  have ht₀ := Real.goldenRatio_pos
  have hi₀ := inv_pos.mpr ht₀
  have hi := inv_lt_one_of_one_lt₀ ht
  have hla : l < a := lt_add_of_pos_right _ (mul_pos ht₀ hd₀)
  have hbr : b < r := sub_lt_self _ (mul_pos (pow_pos ht₀ _) hd₀)
  have hab : a < b := hsep
  have hL : (τ - 1) * (a - l) = d := by
    dsimp [a]
    linear_combination d * Real.goldenRatio_sq
  have hR : (1 - τ⁻¹) * (r - b) = d := by
    dsimp [b]
    rw [golden_inv]
    linear_combination (1 - τ) * d * Real.goldenRatio_sq
  let L (x : ℝ) := l + τ * (x - l)
  let R (x : ℝ) := r + τ⁻¹ * (x - r)
  let f (x : ℝ) := max x (min (L x) (min (x + d) (R x)))
  have hLdiff (x : ℝ) : L x - x = (τ - 1) * (x - l) := by dsimp [L]; ring
  have hRdiff (x : ℝ) : R x - x = (1 - τ⁻¹) * (r - x) := by dsimp [R]; ring
  have hLcmp (x : ℝ) : L x ≤ x + d ↔ x ≤ a := by
    rw [← sub_le_iff_le_add', hLdiff, ← hL]
    constructor
    · intro h
      by_contra! hh
      exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left (sub_lt_sub_right hh l) (sub_pos.mpr ht))
    · intro h
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right h l) (sub_nonneg.mpr ht.le)
  have hRcmp (x : ℝ) : R x ≤ x + d ↔ b ≤ x := by
    rw [← sub_le_iff_le_add', hRdiff, ← hR]
    constructor
    · intro h
      by_contra! hh
      exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left (sub_lt_sub_left hh r) (sub_pos.mpr hi))
    · intro h
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left h r) (sub_nonneg.mpr hi.le)
  have hLpos (x : ℝ) (hx : l ≤ x) : x ≤ L x := by
    rw [← sub_nonneg, hLdiff]
    exact mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hx)
  have hRpos (x : ℝ) (hx : x ≤ r) : x ≤ R x := by
    rw [← sub_nonneg, hRdiff]
    exact mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr hx)
  have hleft (x : ℝ) (hx : x ≤ l) : f x = x := by
    have hs : L x ≤ x := by
      rw [← sub_nonpos, hLdiff]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) (sub_nonpos.mpr hx)
    exact max_eq_left ((min_le_left _ _).trans hs)
  have hright (x : ℝ) (hx : r ≤ x) : f x = x := by
    have hs : R x ≤ x := by
      rw [← sub_nonpos, hRdiff]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) (sub_nonpos.mpr hx)
    exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans hs))
  have hfl (x : ℝ) (hx : x ∈ Icc l a) : f x = L x := by
    have hr' : x + d ≤ R x := by
      by_contra! h
      exact (not_le_of_gt (hx.2.trans_lt hab)) ((hRcmp x).mp h.le)
    dsimp only [f]
    rw [min_eq_left hr', min_eq_left ((hLcmp x).mpr hx.2), max_eq_right (hLpos x hx.1)]
  have hfm (x : ℝ) (hx : x ∈ Icc a b) : f x = x + d := by
    have hl' : x + d ≤ L x := by
      rcases lt_or_eq_of_le hx.1 with hh | hh
      · exact le_of_not_gt (fun h => (not_le_of_gt hh) ((hLcmp x).mp h.le))
      · subst x
        have := hLdiff a
        linarith
    have hr' : x + d ≤ R x := by
      rcases lt_or_eq_of_le hx.2 with hh | hh
      · exact le_of_not_gt (fun h => (not_le_of_gt hh) ((hRcmp x).mp h.le))
      · subst x
        have := hRdiff b
        linarith
    dsimp only [f]
    rw [min_eq_left hr', min_eq_right hl', max_eq_right (le_add_of_nonneg_right hd₀.le)]
  have hfr (x : ℝ) (hx : x ∈ Icc b r) : f x = R x := by
    have hl' : x + d ≤ L x := by
      by_contra! h
      exact (not_le_of_gt (hab.trans_le hx.1)) ((hLcmp x).mp h.le)
    have hh := (hRcmp x).mpr hx.1
    dsimp only [f]
    rw [min_eq_right hh, min_eq_right (hh.trans hl'), max_eq_right (hRpos x hx.2)]
  have hm : StrictMono f := by
    intro x y hxy
    have hl' : L x < L y := by
      dsimp [L]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) ht₀) _
    have hr' : R x < R y := by
      dsimp [R]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hi₀) _
    let m := min (L x) (min (x + d) (R x))
    have hml : m ≤ L x := min_le_left _ _
    have hmm : m ≤ x + d := (min_le_right (L x) _).trans (min_le_left _ _)
    have hmr : m ≤ R x := (min_le_right (L x) _).trans (min_le_right _ _)
    exact max_lt (hxy.trans_le (le_max_left _ _))
      ((lt_min (hml.trans_lt hl') (lt_min (hmm.trans_lt (add_lt_add_left hxy d))
        (hmr.trans_lt hr'))).trans_le (le_max_right _ _))
  have hout (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : f x = x := by
    rcases le_or_gt x l with h | h
    · exact hleft _ h
    · exact hright _ (hr₁.le.trans (le_of_not_ge (fun hy => hx ⟨hl₀.le.trans h.le, hy⟩)))
  have hf₀ : f 0 = 0 := hleft _ hl₀.le
  have hf₁ : f 1 = 1 := hright _ hr₁.le
  have hcont : Continuous f := by
    have hLc : Continuous L := continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))
    have hRc : Continuous R := continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))
    exact continuous_id.max (hLc.min ((continuous_id.add continuous_const).min hRc))
  have hs : Function.Surjective f := by
    intro y
    by_cases h : y ∈ Icc (0 : ℝ) 1
    · rw [← hf₀, ← hf₁] at h
      obtain ⟨x, _, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn h
      exact ⟨x, he⟩
    · exact ⟨y, hout y h⟩
  let g : Equiv.Perm ℝ := Equiv.ofBijective f ⟨hm.injective, hs⟩
  have hg : g ∈ sourceGroup := by
    refine ⟨hout, 4, ![0, l, a, b, r, 1], ?_, rfl, rfl, ?_, ?_⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact hl₀
      · exact hla
      · exact hab
      · exact hbr
      · exact hr₁
    · intro i
      fin_cases i
      · exact goldenRing.zero_mem
      · exact hl
      · exact goldenRing.add_mem hl (goldenRing.mul_mem golden_mem hd)
      · exact goldenRing.sub_mem hr (goldenRing.mul_mem (goldenRing.pow_mem golden_mem 2) hd)
      · exact hr
      · exact goldenRing.one_mem
    · intro i
      fin_cases i
      · refine ⟨1, ⟨0, zpow_zero _⟩, ?_⟩
        intro x hx
        change f x = f 0 + 1 * (x - 0)
        rw [hleft x hx.2, hf₀]
        ring
      · refine ⟨τ, ⟨1, zpow_one _⟩, ?_⟩
        intro x hx
        change f x = f l + τ * (x - l)
        rw [hfl x hx, hleft _ le_rfl]
      · refine ⟨1, ⟨0, zpow_zero _⟩, ?_⟩
        intro x hx
        change f x = f a + 1 * (x - a)
        rw [hfm x hx, hfm a ⟨le_rfl, hab.le⟩]
        ring
      · refine ⟨τ⁻¹, ⟨-1, zpow_neg_one _⟩, ?_⟩
        intro x hx
        change f x = f b + τ⁻¹ * (x - b)
        rw [hfr x hx, hfr b ⟨le_rfl, hbr.le⟩]
        dsimp [R]
        ring
      · refine ⟨1, ⟨0, zpow_zero _⟩, ?_⟩
        intro x hx
        change f x = f r + 1 * (x - r)
        rw [hright x hx.1, hright _ le_rfl]
        ring
  refine ⟨⟨g, hg⟩, ?_, hfm⟩
  ext x
  change f x ≠ x ↔ l < x ∧ x < r
  refine ⟨fun hx => ⟨lt_of_not_ge (fun h => hx (hleft x h)),
      lt_of_not_ge (fun h => hx (hright x h))⟩, ?_⟩
  rintro ⟨hlx, hxr⟩
  have hl' : x < L x := by
    rw [← sub_pos, hLdiff]
    exact mul_pos (sub_pos.mpr ht) (sub_pos.mpr hlx)
  have hr' : x < R x := by
    rw [← sub_pos, hRdiff]
    exact mul_pos (sub_pos.mpr hi) (sub_pos.mpr hxr)
  exact ((lt_min hl' (lt_min (lt_add_of_pos_right _ hd₀) hr')).trans_le (le_max_right _ _)).ne'

private def fixesRight (f : Equiv.Perm ℝ) (x : ℝ) : Prop :=
  ∃ y > x, EqOn f id (Ico x y)

private theorem dyadic_integral_after {x : ℝ} (hx : IsDyadic x) :
    ∃ d : ℕ, ∀ n ≥ d, ∃ c : ℤ, (2 : ℝ) ^ n * x = c := by
  obtain ⟨a, d, hd⟩ := hx
  refine ⟨d, fun n hn => ⟨2 ^ (n - d) * a, ?_⟩⟩
  push_cast
  have h : (2 : ℝ) ^ d ≠ 0 := by positivity
  calc
    (2 : ℝ) ^ n * x = (2 : ℝ) ^ (n - d + d) * ((a : ℝ) / 2 ^ d) := by
      rw [Nat.sub_add_cancel hn, hd]
    _ = _ := by rw [pow_add, mul_assoc, mul_div_cancel₀ _ h]

private theorem target_grid (f : targetGroup) :
    ∃ D : ℕ, ∀ N ≥ D, ∀ i : ℤ, ∃ a b : ℤ,
      ∀ y ∈ Ico (i : ℝ) (i + 1), (2 : ℝ) ^ N * f.val (y / 2 ^ N) = 2 ^ a * y + b := by
  have hm := pl_maps_ring f.property
    (by rintro _ ⟨k, rfl⟩; exact zpow_pos (by norm_num) k) dyadic_pow
  obtain ⟨ho, k, t, ht, ht0, ht1, htm, hp⟩ := f.property
  choose a ha using (show ∀ i : Fin (k + 1), ∃ a : ℤ, ∀ x ∈ Icc (t i.castSucc) (t i.succ),
      f.val x = (2 : ℝ) ^ a * x + (f.val (t i.castSucc) - 2 ^ a * t i.castSucc) by
    intro i
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := hp i
    refine ⟨a, fun x hx => ?_⟩
    rw [h x hx]
    ring)
  let b (i : Fin (k + 1)) := f.val (t i.castSucc) - 2 ^ a i * t i.castSucc
  have hb (i) : IsDyadic (b i) :=
    dyadicRing.sub_mem (hm (htm _)) (dyadicRing.mul_mem (dyadic_pow ⟨a i, rfl⟩) (htm _))
  choose dt hdt using (fun i => dyadic_integral_after (htm i))
  choose db hdb using (fun i => dyadic_integral_after (hb i))
  let D := Finset.univ.sup dt + Finset.univ.sup db
  refine ⟨D, fun N hN i => ?_⟩
  let C : ℝ := 2 ^ N
  let C' : ℤ := 2 ^ N
  have hC : 0 < C := by dsimp [C]; positivity
  have hC' : (C' : ℝ) = C := by simp [C', C]
  have hdt' (j : Fin (k + 2)) : ∃ c : ℤ, C * t j = c :=
    hdt j N ((Finset.le_sup (f := dt) (Finset.mem_univ j)).trans
      ((Nat.le_add_right _ _).trans hN))
  have hdb' (j : Fin (k + 1)) : ∃ c : ℤ, C * b j = c :=
    hdb j N ((Finset.le_sup (f := db) (Finset.mem_univ j)).trans
      ((Nat.le_add_left _ _).trans hN))
  have hI (y : ℝ) : C * (y / C) = y := by field_simp
  by_cases h₀ : i < 0
  · refine ⟨0, 0, fun y hy => ?_⟩
    have hy₀ : y < 0 := hy.2.trans_le (by exact_mod_cast (show i + 1 ≤ 0 by omega))
    have hy' : y / C ∉ Icc (0 : ℝ) 1 :=
      fun h => (not_lt_of_ge h.1) (div_neg_of_neg_of_pos hy₀ hC)
    change C * f.val (y / C) = _
    rw [ho _ hy', hI]
    simp
  by_cases hi : i < C'
  · have hix : (i : ℝ) / C ∈ Ico (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by exact_mod_cast (le_of_not_gt h₀)) hC.le, ?_⟩
      apply (div_lt_iff₀ hC).mpr
      rw [one_mul, ← hC']
      exact_mod_cast hi
    obtain ⟨j, hj⟩ := piece_cover_right t ht (by simpa [ht0, ht1] using hix)
    obtain ⟨q, hq⟩ := hdt' j.succ
    obtain ⟨v, hv⟩ := hdb' j
    have hj' : (i : ℝ) < (q : ℝ) := by
      rw [← hq, mul_comm C]
      exact (div_lt_iff₀ hC).mp hj.2
    have hj'' : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr
      (by exact_mod_cast hj' : i < q))
    refine ⟨a j, v, fun y hy => ?_⟩
    have hy' : y / C ∈ Icc (t j.castSucc) (t j.succ) := by
      refine ⟨hj.1.trans (div_le_div_of_nonneg_right hy.1 hC.le), (div_le_iff₀ hC).mpr ?_⟩
      rw [mul_comm, hq]
      exact hy.2.le.trans hj''
    change C * f.val (y / C) = _
    rw [ha j _ hy', mul_add]
    change C * (2 ^ a j * (y / C)) + C * b j = _
    rw [hv, mul_left_comm C, hI]
  · refine ⟨0, 0, fun y hy => ?_⟩
    have hiy : C ≤ y := by
      rw [← hC']
      exact (by exact_mod_cast (le_of_not_gt hi) : (C' : ℝ) ≤ (i : ℝ)).trans hy.1
    have hy₁ : 1 ≤ y / C := (le_div_iff₀ hC).mpr (by simpa only [one_mul] using hiy)
    have he : f.val (y / C) = y / C := by
      rcases lt_or_eq_of_le hy₁ with hlt | he
      · exact ho _ (fun h => (not_lt_of_ge h.2) hlt)
      · rw [← he, (target_endpoints f).2]
    change C * f.val (y / C) = _
    rw [he, hI]
    simp

private theorem fixesRight_grid (f : targetGroup) {C : ℝ} (hC : 0 < C)
    {i a b : ℤ}
    (h : ∀ y ∈ Ico (i : ℝ) (i + 1), C * f.val (y / C) = (2 : ℝ) ^ a * y + b)
    {y : ℝ} (hy : y ∈ Ico (i : ℝ) (i + 1)) :
    fixesRight f.val (y / C) ↔ (2 : ℝ) ^ a = 1 ∧ b = 0 := by
  have hq : y / C < ((i : ℝ) + 1) / C := div_lt_div_of_pos_right hy.2 hC
  constructor
  · rintro ⟨z, hz, hfix⟩
    have hmin : y < min (C * z) ((i : ℝ) + 1) := by
      apply lt_min _ hy.2
      rw [mul_comm]
      exact (div_lt_iff₀ hC).mp hz
    obtain ⟨u, hyu, hu⟩ := exists_between hmin
    have hufix : f.val (u / C) = u / C := hfix ⟨(div_lt_div_of_pos_right hyu hC).le,
      (div_lt_iff₀ hC).mpr (by rw [mul_comm]; exact hu.trans_le (min_le_left _ _))⟩
    have huf := h u ⟨hy.1.trans hyu.le, hu.trans_le (min_le_right _ _)⟩
    have hyf := h y hy
    have hyfix : f.val (y / C) = y / C := hfix ⟨le_rfl, hz⟩
    rw [hyfix, mul_div_cancel₀ _ hC.ne'] at hyf
    rw [hufix, mul_div_cancel₀ _ hC.ne'] at huf
    have ha : (2 : ℝ) ^ a = 1 := by
      have hh : ((2 : ℝ) ^ a - 1) * (u - y) = 0 := by linear_combination hyf - huf
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hyu.ne'))
    rw [ha, one_mul] at hyf
    refine ⟨ha, ?_⟩
    exact_mod_cast (by linarith : (b : ℝ) = 0)
  · rintro ⟨ha, rfl⟩
    refine ⟨_, hq, fun u hu => ?_⟩
    have hp : C * u ∈ Ico (i : ℝ) (i + 1) := by
      have hl := (div_le_iff₀ hC).mp hu.1
      have hr := (lt_div_iff₀ hC).mp hu.2
      rw [mul_comm u C] at hl hr
      exact ⟨hy.1.trans hl, hr⟩
    have he := h (C * u) hp
    rw [mul_div_cancel_left₀ _ hC.ne', ha, one_mul, Int.cast_zero, add_zero] at he
    exact mul_left_cancel₀ hC.ne' he

open scoped Classical in
private theorem no_bounded_dyadic_walk
    (f g σ : targetGroup) (x s : ℕ → ℝ) (p q : ℝ)
    (hq : 0 < q) (hirr : Irrational (p / q))
    (hx : ∀ n, x n ∈ Icc (0 : ℝ) 1) (hx0 : IsDyadic (x 0))
    {R : ℝ} (hs : ∀ n, |s n| ≤ R)
    (h : ∀ n, if fixesRight σ.val (x n) then
      x (n + 1) = f.val (x n) ∧ s (n + 1) = s n + p
      else x (n + 1) = g.val (x n) ∧ s (n + 1) = s n - q) : False := by
  classical
  obtain ⟨D₁, h₁⟩ := target_grid f
  obtain ⟨D₂, h₂⟩ := target_grid g
  obtain ⟨D₃, h₃⟩ := target_grid σ
  let D := max (max D₁ D₂) D₃
  let C : ℝ := 2 ^ D
  have hC : 0 < C := pow_pos (by norm_num) _
  choose a₁ b₁ hab₁ using h₁ D ((le_max_left _ _).trans (le_max_left _ _))
  choose a₂ b₂ hab₂ using h₂ D ((le_max_right _ _).trans (le_max_left _ _))
  choose a₃ b₃ hab₃ using h₃ D (le_max_right _ _)
  let flag (i : ℤ) : Prop := (2 : ℝ) ^ a₃ i = 1 ∧ b₃ i = 0
  let y (n : ℕ) := C * x n
  have hu (n : ℕ) : y n ∈ Ico (⌊y n⌋ : ℝ) (⌊y n⌋ + 1) :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hCdiv (n : ℕ) : y n / C = x n := mul_div_cancel_left₀ _ hC.ne'
  have hflag (n : ℕ) : fixesRight σ.val (x n) ↔ flag ⌊y n⌋ := by
    rw [← hCdiv n]
    exact fixesRight_grid σ hC (hab₃ _) (hu n)
  let a (i : ℤ) := if flag i then a₁ i else a₂ i
  let b (i : ℤ) := if flag i then b₁ i else b₂ i
  have hstep (n : ℕ) : y (n + 1) = (2 : ℝ) ^ a ⌊y n⌋ * y n + b ⌊y n⌋ := by
    specialize h n
    rw [hflag n] at h
    by_cases hi : flag ⌊y n⌋
    · rw [ite_eq_left hi] at h
      have he := hab₁ _ _ (hu n)
      change C * f.val (y n / C) = _ at he
      rw [hCdiv] at he
      change C * x (n + 1) = _
      rw [h.1]
      simpa only [a, b, ite_eq_left hi] using he
    · rw [ite_eq_right hi] at h
      have he := hab₂ _ _ (hu n)
      change C * g.val (y n / C) = _ at he
      rw [hCdiv] at he
      change C * x (n + 1) = _
      rw [h.1]
      simpa only [a, b, ite_eq_right hi] using he
  have hbdd (n : ℕ) : |y n| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg hC.le (hx n).1)]
    exact mul_le_of_le_one_right hC.le (hx n).2
  obtain ⟨v, N, hv⟩ := hx0
  have hstart : (2 : ℝ) ^ N * y 0 = (v * (2 : ℤ) ^ D : ℤ) := by
    push_cast
    change 2 ^ N * (C * x 0) = _
    rw [hv, mul_left_comm]
    field_simp
    ring
  obtain ⟨i, j, hij, hperiod⟩ := dyadic_itinerary y a b N _ hstart hbdd hstep
  let jump (i : ℤ) := if flag i then p else -q
  have hsuc (n : ℕ) : s (n + 1) = s n + jump ⌊y n⌋ := by
    specialize h n
    rw [hflag n] at h
    by_cases hi : flag ⌊y n⌋
    · rw [ite_eq_left hi] at h
      simpa only [jump, ite_eq_left hi] using h.2
    · rw [ite_eq_right hi] at h
      simpa only [jump, ite_eq_right hi, sub_eq_add_neg] using h.2
  have hdiff (k : ℕ) : s (j + k) - s (i + k) = s j - s i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, Nat.add_succ, hsuc, hsuc, hperiod k]
      linarith
  have hcount (n : ℕ) : ∃ a b : ℕ, a + b = n ∧ s (i + n) = s i + a * p - b * q := by
    induction n with
    | zero => exact ⟨0, 0, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, he, hh⟩ := ih
      have h_s := hsuc (i + n)
      rw [hh] at h_s
      rw [show i + n.succ = (i + n) + 1 by omega, h_s]
      by_cases hi : flag ⌊y (i + n)⌋
      · refine ⟨a + 1, b, by omega, ?_⟩
        simp only [jump, ite_eq_left hi, Nat.cast_add, Nat.cast_one]
        ring
      · refine ⟨a, b + 1, by omega, ?_⟩
        simp only [jump, ite_eq_right hi, Nat.cast_add, Nat.cast_one]
        ring
  let t := j - i
  have hij' : i + t = j := Nat.add_sub_of_le hij.le
  obtain ⟨c, d, hcd, hts⟩ := hcount t
  rw [hij'] at hts
  have hne : s j - s i ≠ 0 := by
    intro he
    by_cases hc : c = 0
    · have hd : 0 < d := by dsimp [t] at hcd; omega
      rw [hc, Nat.cast_zero, zero_mul, add_zero] at hts
      have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
      linarith [mul_pos hd' hq]
    · have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      apply hirr
      refine ⟨(d : ℚ) / c, ?_⟩
      push_cast
      apply (div_eq_div_iff hc' hq.ne').mpr
      linarith
  have hincr (n : ℕ) : s (i + n * t) = s i + n * (s j - s i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hk := hdiff (n * t)
      rw [← hij', Nat.add_assoc, add_comm t] at hk
      have he : i + (n + 1) * t = i + (n * t + t) := by rw [Nat.add_mul, one_mul]
      rw [he, Nat.cast_succ, add_mul, one_mul]
      linarith [ih, hk, congrArg s hij']
  let z := s j - s i
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + |s i|) / |z|)
  have hn' := (div_lt_iff₀ (abs_pos.mpr hne)).mp hn
  have habs : |(n : ℝ) * z| ≤ R + |s i| := by
    have ht : (n : ℝ) * z = s (i + n * t) + -s i := by rw [hincr]; dsimp [z]; ring
    rw [ht]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; gcongr; exact hs _)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at habs
  exact (not_lt_of_ge habs) hn'

private theorem moved_conj {u v : Equiv.Perm ℝ} :
    moved (u * v * u⁻¹) = u '' moved v := by
  ext x
  obtain ⟨y, rfl⟩ := u.surjective x
  change u (v (u.symm (u y))) ≠ u y ↔ u y ∈ u '' moved v
  rw [Equiv.symm_apply_apply]
  exact ⟨fun h => ⟨y, fun he => h (congrArg u he), rfl⟩, fun ⟨z, hz, hz'⟩ h =>
    hz ((u.injective hz').symm ▸ u.injective h)⟩

private theorem commute_disjoint_moved {u v : Equiv.Perm ℝ}
    (h : Disjoint (moved u) (moved v)) : Commute u v := by
  ext x
  change u (v x) = v (u x)
  by_cases hu : u x = x
  · by_cases hv : v x = x
    · simp only [hu, hv]
    · have hm : v x ∈ moved v := fun he => hv (v.injective he)
      have he : u (v x) = v x := by
        by_contra hne
        exact Set.disjoint_left.mp h hne hm
      rw [hu, he]
  · have hv : v x = x := by by_contra hne; exact Set.disjoint_left.mp h hu hne
    have hm : u x ∈ moved u := fun he => hu (u.injective he)
    have he : v (u x) = u x := by by_contra hne; exact Set.disjoint_left.mp h hm hne
    rw [hv, he]

private theorem subgroup_commute_of_disjoint {u v : sourceGroup}
    (h : Disjoint (moved u.val) (moved v.val)) : Commute u v :=
  Subtype.ext (commute_disjoint_moved h).eq

private theorem fixesRight_of_commutes_with_pair {P Q : targetGroup} {x : ℝ}
    (hx : (P * Q).val x ≠ (Q * P).val x) :
    ∀ σ : targetGroup, Commute σ P → Commute σ Q → fixesRight σ.val x := by
  intro σ hP hQ
  have ho : IsOpen {y | (P * Q).val y ≠ (Q * P).val y} :=
    isOpen_ne_fun (target_cont (P * Q)) (target_cont (Q * P))
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨x + ε, by linarith, fun y hy => ?_⟩
  by_contra! hh
  have hym : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  exact he hym (centralizers_commute_on_moved σ P Q hP hQ hh)

private theorem exists_dyadic_in_open {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, IsDyadic x := by
  obtain ⟨y, hy⟩ := hn
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp ho y hy
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  let C : ℝ := 2 ^ n
  have hC : 0 < C := pow_pos (by norm_num) _
  let a := ⌊C * y⌋
  refine ⟨(a : ℝ) / C, he ?_, ⟨a, n, rfl⟩⟩
  have ha : (a : ℝ) / C ≤ y := (div_le_iff₀ hC).mpr (by rw [mul_comm]; exact Int.floor_le _)
  have ha' : y - (a : ℝ) / C < C⁻¹ := by
    rw [inv_eq_one_div]
    apply (lt_div_iff₀ hC).mpr
    rw [sub_mul, div_mul_cancel₀ _ hC.ne']
    have hh : C * y < (a : ℝ) + 1 := Int.lt_floor_add_one _
    linarith [mul_comm C y]
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha), neg_sub]
  exact ha'.trans (by simpa only [C, inv_pow] using hn)

-- The conjugated pair still disagrees at the transported test point. Near the bottom of the
-- walk the control map commutes with both conjugates. Near the top it displaces their supports.
private theorem bounded_source_walk (Ψ : sourceGroup →* targetGroup)
    (hΨ : Function.Injective Ψ)
    (P Q σ F G : sourceGroup) (hPQ : ¬ Commute P Q)
    {p q c w : ℝ} (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p)
    (hirr : Irrational (p / q))
    (hP : moved P.val ⊆ Ioo c (c + w)) (hQ : moved Q.val ⊆ Ioo c (c + w))
    (hF : ∀ y ∈ Icc c (c + 4 * p + w), F.val y = y + p)
    (hG : ∀ y ∈ Icc c (c + 4 * p + w), G.val y = y - q)
    (hlo : ∀ s ∈ Icc (0 : ℝ) p, Disjoint (moved σ.val) (Ioo (c + s) (c + s + w)))
    (hhi : ∀ s ∈ Icc (3 * p) (4 * p),
      Disjoint (Ioo (c + s) (c + s + w)) (σ.val '' Ioo (c + s) (c + s + w))) : False := by
  classical
  have hne : Ψ P * Ψ Q ≠ Ψ Q * Ψ P := by
    intro h
    apply hPQ
    exact hΨ (by simpa only [map_mul] using h)
  let U : Set ℝ := {x | (Ψ P * Ψ Q).val x ≠ (Ψ Q * Ψ P).val x}
  have hU : IsOpen U := isOpen_ne_fun (target_cont _) (target_cont _)
  have hUne : U.Nonempty := by
    by_contra h
    apply hne
    apply Subtype.ext
    ext x
    exact not_not.mp (fun hx => h ⟨x, hx⟩)
  obtain ⟨x₀, hxU, hxdyadic⟩ := exists_dyadic_in_open hU hUne
  have hx₀ : x₀ ∈ Icc (0 : ℝ) 1 := by
    by_contra h
    exact hxU (((Ψ P * Ψ Q).property.1 x₀ h).trans ((Ψ Q * Ψ P).property.1 x₀ h).symm)
  let chooseF (a : sourceGroup) := fixesRight (Ψ σ).val ((Ψ a).val x₀)
  let step (v : sourceGroup × ℝ) : sourceGroup × ℝ :=
    if chooseF v.1 then (F * v.1, v.2 + p) else (G * v.1, v.2 - q)
  let state := Nat.rec (motive := fun _ => sourceGroup × ℝ) (1, 0) (fun _ v => step v)
  let a (n : ℕ) := (state n).1
  let s (n : ℕ) := (state n).2
  let x (n : ℕ) := (Ψ (a n)).val x₀
  have hstep (n : ℕ) : (a (n + 1), s (n + 1)) = step (a n, s n) := rfl
  have hmark (v : sourceGroup) : (Ψ (v * P * v⁻¹) * Ψ (v * Q * v⁻¹)).val ((Ψ v).val x₀) ≠
      (Ψ (v * Q * v⁻¹) * Ψ (v * P * v⁻¹)).val ((Ψ v).val x₀) := by
    simp only [map_mul, map_inv]
    change (Ψ v).val ((Ψ P).val ((Ψ v).val.symm
      ((Ψ v).val ((Ψ Q).val ((Ψ v).val.symm ((Ψ v).val x₀)))))) ≠
      (Ψ v).val ((Ψ Q).val ((Ψ v).val.symm
        ((Ψ v).val ((Ψ P).val ((Ψ v).val.symm ((Ψ v).val x₀))))))
    simp only [Equiv.symm_apply_apply]
    exact fun h => hxU ((Ψ v).val.injective h)
  have hmove (v Z : sourceGroup) {r : ℝ} (hZ : moved Z.val ⊆ Ioo c (c + w))
      (hv : ∀ y ∈ Ioo c (c + w), v.val y = y + r) :
      moved (v * Z * v⁻¹).val ⊆ Ioo (c + r) (c + r + w) := by
    change moved (v.val * Z.val * v.val⁻¹) ⊆ _
    rw [moved_conj]
    rintro z ⟨y, hy, rfl⟩
    have h := hZ hy
    rw [hv y h]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hinv (n : ℕ) : s n ∈ Icc (0 : ℝ) (4 * p) ∧
      ∀ y ∈ Ioo c (c + w), (a n).val y = y + s n := by
    induction n with
    | zero =>
      refine ⟨⟨le_rfl, by dsimp [s, state]; linarith⟩, ?_⟩
      intro y hy
      change y = y + 0
      simp
    | succ n ih =>
      have h : state (n + 1) = step (a n, s n) := hstep n
      have hy (y : ℝ) (hy : y ∈ Ioo c (c + w)) :
          (a n).val y ∈ Icc c (c + 4 * p + w) := by
        rw [ih.2 y hy]
        exact ⟨by linarith [hy.1, ih.1.1], by linarith [hy.2, ih.1.2]⟩
      let A := a n * P * (a n)⁻¹
      let B := a n * Q * (a n)⁻¹
      let L := Ioo (c + s n) (c + s n + w)
      have hA : moved A.val ⊆ L := hmove _ _ hP ih.2
      have hB : moved B.val ⊆ L := hmove _ _ hQ ih.2
      have hlow (hl : s n ≤ p) : chooseF (a n) := by
        have hdis := hlo (s n) ⟨ih.1.1, hl⟩
        exact fixesRight_of_commutes_with_pair (hmark (a n)) (Ψ σ)
          ((subgroup_commute_of_disjoint (hdis.mono_right hA)).map Ψ)
          ((subgroup_commute_of_disjoint (hdis.mono_right hB)).map Ψ)
      have hhigh (hh : 3 * p ≤ s n) : ¬ chooseF (a n) := by
        intro hf
        obtain ⟨_, hz, hfix⟩ := hf
        have hf' : (Ψ σ).val (x n) = x n := hfix ⟨le_rfl, hz⟩
        let A' := σ * A * σ⁻¹
        let B' := σ * B * σ⁻¹
        have hA' : moved A'.val ⊆ σ.val '' L := by
          change moved (σ.val * A.val * σ.val⁻¹) ⊆ _
          exact moved_conj.trans_le (image_mono hA)
        have hB' : moved B'.val ⊆ σ.val '' L := by
          change moved (σ.val * B.val * σ.val⁻¹) ⊆ _
          exact moved_conj.trans_le (image_mono hB)
        have hh' := hhi (s n) ⟨hh, ih.1.2⟩
        have hfixA : (Ψ A').val (x n) = x n := by
          by_contra! hne'
          exact hmark (a n) (centralizers_commute_on_moved (Ψ A') (Ψ A) (Ψ B)
            ((subgroup_commute_of_disjoint ((hh'.mono hA hA').symm)).map Ψ)
            ((subgroup_commute_of_disjoint ((hh'.mono hB hA').symm)).map Ψ) hne')
        have hfixB : (Ψ B').val (x n) = x n := by
          by_contra! hne'
          exact hmark (a n) (centralizers_commute_on_moved (Ψ B') (Ψ A) (Ψ B)
            ((subgroup_commute_of_disjoint ((hh'.mono hA hB').symm)).map Ψ)
            ((subgroup_commute_of_disjoint ((hh'.mono hB hB').symm)).map Ψ) hne')
        have ha' : (Ψ A).val (x n) = x n := by
          simp only [A', map_mul, map_inv] at hfixA
          change (Ψ σ).val ((Ψ A).val ((Ψ σ).val.symm (x n))) = x n at hfixA
          rw [← hf', Equiv.symm_apply_apply] at hfixA
          exact (Ψ σ).val.injective hfixA
        have hb' : (Ψ B).val (x n) = x n := by
          simp only [B', map_mul, map_inv] at hfixB
          change (Ψ σ).val ((Ψ B).val ((Ψ σ).val.symm (x n))) = x n at hfixB
          rw [← hf', Equiv.symm_apply_apply] at hfixB
          exact (Ψ σ).val.injective hfixB
        apply hmark (a n)
        change (Ψ A).val ((Ψ B).val (x n)) = (Ψ B).val ((Ψ A).val (x n))
        rw [ha', hb', ha']
      by_cases ht : chooseF (a n)
      · dsimp only [step] at h
        rw [ite_eq_left ht] at h
        have hs : s (n + 1) = s n + p := congrArg Prod.snd h
        have ha : a (n + 1) = F * a n := congrArg Prod.fst h
        have hh : s n < 3 * p := lt_of_not_ge (fun he => hhigh he ht)
        refine ⟨⟨by rw [hs]; linarith [ih.1.1], by rw [hs]; linarith⟩, fun y hy' => ?_⟩
        rw [hs, ha]
        change F.val ((a n).val y) = y + (s n + p)
        rw [hF _ (hy y hy'), ih.2 y hy', add_assoc]
      · dsimp only [step] at h
        rw [ite_eq_right ht] at h
        have hs : s (n + 1) = s n - q := congrArg Prod.snd h
        have ha : a (n + 1) = G * a n := congrArg Prod.fst h
        have hh : p < s n := lt_of_not_ge (fun he => ht (hlow he))
        refine ⟨⟨by rw [hs]; linarith, by rw [hs]; linarith [ih.1.2]⟩, fun y hy' => ?_⟩
        rw [hs, ha]
        change G.val ((a n).val y) = y + (s n - q)
        rw [hG _ (hy y hy'), ih.2 y hy', add_sub_assoc]
  apply no_bounded_dyadic_walk (Ψ F) (Ψ G) (Ψ σ) x s p q hq hirr
  · exact fun n => pl_maps_interval (Ψ (a n)).property hx₀
  · simpa [x, a, state, map_one] using hxdyadic
  · intro n
    obtain ⟨hn₀, hn₁⟩ := (hinv n).1
    rw [abs_of_nonneg hn₀]
    exact hn₁
  · intro n
    have h := hstep n
    change if chooseF (a n) then _ else _
    by_cases ht : chooseF (a n)
    · rw [ite_eq_left ht]
      dsimp only [step] at h
      rw [ite_eq_left ht] at h
      have ha : a (n + 1) = F * a n := congrArg Prod.fst h
      refine ⟨?_, congrArg Prod.snd h⟩
      change (Ψ (a (n + 1))).val x₀ = _
      rw [ha, map_mul]
      rfl
    · rw [ite_eq_right ht]
      dsimp only [step] at h
      rw [ite_eq_right ht] at h
      have ha : a (n + 1) = G * a n := congrArg Prod.fst h
      refine ⟨?_, congrArg Prod.snd h⟩
      change (Ψ (a (n + 1))).val x₀ = _
      rw [ha, map_mul]
      rfl

private theorem small_golden {r : ℝ} (hr : 0 < r) :
    ∃ d ∈ goldenRing, 0 < d ∧ d < r := by
  have hi := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hi
  exact ⟨_, goldenRing.pow_mem golden_inv_mem n, pow_pos (inv_pos.mpr Real.goldenRatio_pos) _, hn⟩

private theorem no_embedding (Ψ : sourceGroup →* targetGroup) : ¬ Function.Injective Ψ := by
  intro hΨ
  let c : ℝ := 2 - τ
  have hc : c ∈ goldenRing := goldenRing.sub_mem (natCast_mem goldenRing 2) golden_mem
  have hc₁ : 1 / 4 < c := by
    have hs : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    change 1 / 4 < 2 - (1 + Real.sqrt 5) / 2
    linarith
  have htlo : 3 / 2 < τ := by
    have hs : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    change 3 / 2 < (1 + Real.sqrt 5) / 2
    linarith
  have hc₂ : c < 1 / 2 := by dsimp [c]; linarith
  have ht := Real.goldenRatio_lt_two
  have ht' : τ ^ 2 < 3 := by linarith [Real.goldenRatio_sq]
  have ht₀ := Real.goldenRatio_pos
  have hi₀ := inv_pos.mpr ht₀
  have hi := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  obtain ⟨p, hp, hp₀, hp₁⟩ := small_golden (by norm_num : (0 : ℝ) < 1 / 1000)
  let q := τ⁻¹ * p
  have hq : q ∈ goldenRing := goldenRing.mul_mem golden_inv_mem hp
  have hq₀ : 0 < q := mul_pos hi₀ hp₀
  have hqp : q < p := mul_lt_of_lt_one_left hp₀ hi
  have hratio : p / q = τ := by
    dsimp [q]
    field_simp [ht₀.ne', hp₀.ne']
  obtain ⟨ε, hε, hε₀, hε₁⟩ := small_golden (by linarith : 0 < p / 100)
  obtain ⟨η, hη, hη₀, hη₁⟩ := small_golden (by linarith : 0 < ε / 10)
  let w := 10 * ε
  have hw : 0 < w := by dsimp [w]; positivity
  have hwp : w < p / 10 := by dsimp [w]; linarith
  have hlin (d z : ℝ) (hd : 0 < d) (hz : 0 < z) (hzd : z < d / 10) :
      τ * z + τ ^ 2 * z < d := by
    nlinarith [mul_pos (sub_pos.mpr ht) hz, mul_pos (sub_pos.mpr ht') hz]
  obtain ⟨P, hP, _⟩ := golden_bump (l := c + 3 * ε) (r := c + 4 * ε)
    (goldenRing.add_mem hc (goldenRing.mul_mem (natCast_mem goldenRing 3) hε))
    (goldenRing.add_mem hc (goldenRing.mul_mem (natCast_mem goldenRing 4) hε))
    hη (by linarith) (by linarith) hη₀ (by linarith [hlin ε η hε₀ hη₀ hη₁])
  obtain ⟨Q, hQ, hQf⟩ := golden_bump (r := c + 10 * ε) hc
    (goldenRing.add_mem hc (goldenRing.mul_mem (natCast_mem goldenRing 10) hε))
    hε (by linarith) (by linarith) hε₀
    (by nlinarith [mul_pos (sub_pos.mpr ht) hε₀, mul_pos (sub_pos.mpr ht') hε₀])
  have hPQ : ¬ Commute P Q := by
    intro he
    have he' : Q.val * P.val * Q.val⁻¹ = P.val := by
      have hh : P.val * Q.val = Q.val * P.val := congrArg Subtype.val he.eq
      rw [← hh, mul_assoc, mul_inv_cancel, mul_one]
    have hne : (c + 7 * ε / 2) ∈ moved P.val := by rw [hP]; constructor <;> linarith
    have hd : Q.val (c + 7 * ε / 2) = c + 7 * ε / 2 + ε := by
      apply hQf
      constructor <;>
        nlinarith [mul_pos (sub_pos.mpr ht) hε₀, mul_pos (sub_pos.mpr ht') hε₀]
    have h := (show Q.val (c + 7 * ε / 2) ∈ Q.val '' moved P.val from ⟨_, hne, rfl⟩)
    rw [← moved_conj, he', hP, hd] at h
    linarith [h.2]
  let d := τ⁻¹ ^ 2 * p
  have hd : d ∈ goldenRing := goldenRing.mul_mem (goldenRing.pow_mem golden_inv_mem 2) hp
  have hd₀ : 0 < d := mul_pos (pow_pos hi₀ _) hp₀
  have ha : τ * d = q := by dsimp [d, q]; field_simp [ht₀.ne']
  have hb : τ ^ 2 * d = p := by dsimp [d]; field_simp [ht₀.ne']
  have hd' : w < d := by
    have hi' : 1 / 2 < τ⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ ht₀]
      linarith
    have htq : p / 2 < q := by dsimp [q]; nlinarith [mul_pos (sub_pos.mpr hi') hp₀]
    have htd : q / 2 < d := by
      have he : d = τ⁻¹ * q := by dsimp [d, q]; ring
      rw [he]
      nlinarith [mul_pos (sub_pos.mpr hi') hq₀]
    linarith
  obtain ⟨σ, hσ, hσf⟩ := golden_bump (l := c + 2 * p) (r := c + 8 * p)
    (goldenRing.add_mem hc (goldenRing.mul_mem (natCast_mem goldenRing 2) hp))
    (goldenRing.add_mem hc (goldenRing.mul_mem (natCast_mem goldenRing 8) hp))
    hd (by linarith) (by linarith) hd₀ (by rw [ha, hb]; linarith)
  let l := c * τ⁻¹
  let r := c * τ
  have hc₀ : 0 < c := by linarith
  have hl₀ : 0 < l := mul_pos hc₀ hi₀
  have hr₁ : r < 1 := by
    have he := mul_lt_mul_of_pos_left ht hc₀
    change c * τ < 1
    linarith
  have hli : l < 2 / 3 * c := by
    have hi' : τ⁻¹ < 2 / 3 := by
      rw [inv_eq_one_div, div_lt_iff₀ ht₀]
      linarith
    simpa [l, mul_comm] using mul_lt_mul_of_pos_left hi' hc₀
  have hri : 3 / 2 * c < r := by
    simpa [r, mul_comm] using mul_lt_mul_of_pos_left htlo hc₀
  have existsTranslation (u : ℝ) (hu : u ∈ goldenRing) (hu₀ : 0 < u) (hup : u ≤ p) :
      ∃ f : sourceGroup, EqOn f.val (fun x => x + u) (Icc (c - q) (c + 4 * p + w)) := by
    have hleft : l + τ * u ≤ c - q := by
      nlinarith [mul_lt_mul_of_pos_right ht hu₀]
    have hright : c + 4 * p + w ≤ r - τ ^ 2 * u := by
      nlinarith [mul_lt_mul_of_pos_right ht' hu₀]
    have hsep : l + τ * u < r - τ ^ 2 * u := by linarith
    obtain ⟨f, _, hf⟩ := golden_bump (goldenRing.mul_mem hc golden_inv_mem)
      (goldenRing.mul_mem hc golden_mem) hu hl₀ hr₁ hu₀ hsep
    exact ⟨f, fun x hx => hf x ⟨hleft.trans hx.1, hx.2.trans hright⟩⟩
  obtain ⟨f, hFx⟩ := existsTranslation p hp hp₀ le_rfl
  obtain ⟨g, hGx⟩ := existsTranslation q hq hq₀ hqp.le
  refine bounded_source_walk (c := c) (w := w) Ψ hΨ P Q σ f g⁻¹ hPQ hp₀ hq₀ hqp.le
    (by rw [hratio]; exact Real.goldenRatio_irrational) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hP]
    intro x hx
    exact ⟨by linarith [hx.1], by dsimp [w]; linarith [hx.2]⟩
  · exact hQ.trans_le (Subset.rfl : Ioo c (c + w) ⊆ _)
  · intro y hy
    exact hFx ⟨by linarith [hy.1], hy.2⟩
  · intro y hy
    apply g.val.injective
    change g.val (g.val.symm y) = g.val (y - q)
    rw [g.val.apply_symm_apply, hGx (show y - q ∈ Icc _ _ from
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
    ring
  · intro s hs
    rw [hσ, Set.disjoint_left]
    intro x hx hx'
    linarith [hx.1, hx'.2, hs.2]
  · intro s hs
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have hf : σ.val y = y + d := by
      apply hσf
      rw [ha, hb]
      exact ⟨by linarith [hs.1, hy.1], by linarith [hs.2, hy.2]⟩
    rw [hf] at hx
    linarith [hx.2, hy.1]

/--
**Cleary's golden-ratio group does not embed in Thompson's group F.** There is no map $\varphi$
from permutations of $\mathbb{R}$ to permutations of $\mathbb{R}$ that sends every element of
Cleary's golden-ratio Thompson group $F_\tau$ into Thompson's group $F$, is injective on
$F_\tau$, and satisfies $\varphi(g h) = \varphi(g) \varphi(h)$ for all $g, h \in F_\tau$, where
the product of permutations is composition. In other words, the golden-ratio Thompson embedding
conjecture is false: $F_\tau$ does not embed in $F$ as a group.

Hyde and Moore proved this by introducing F-obstructions (Corollary 1.4; Corollary 1 in arXiv v1).

Source: J. Hyde, J. T. Moore,
Subgroups of PL+I which do not embed into Thompson's group F, Groups, Geometry, and Dynamics 17
(2023) 533-554, arXiv:2103.14911, https://arxiv.org/abs/2103.14911. Moved from
`OpenConjectures/GroupTheory/GoldenRatioThompsonEmbed`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  rintro ⟨φ, hφ, hInj, hMul⟩
  let Ψ : sourceGroup →* targetGroup :=
    { toFun := fun x => ⟨φ x.val, hφ x.val x.property⟩
      map_one' := by
        apply Subtype.ext
        change φ (1 : Equiv.Perm ℝ) = 1
        have h := hMul 1 (sourceGroup.one_mem) 1 (sourceGroup.one_mem)
        rw [mul_one] at h
        exact mul_left_cancel (h.symm.trans (mul_one _).symm)
      map_mul' := fun x y => Subtype.ext (hMul x.val x.property y.val y.property) }
  apply no_embedding Ψ
  intro x y he
  exact Subtype.ext (hInj x.property y.property (congrArg Subtype.val he))

end MathlibExt.GroupTheory.GoldenRatioThompsonEmbedWanted
