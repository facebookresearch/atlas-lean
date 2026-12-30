/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import CSLibExt.Computability.Machines.BlumShubSmale
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max

/-!
# Reconstructing circular split networks from distorted distances

`WantedExt.Biology.CircularNetworkReconstructionWanted.circularNetwork_reconstruction`
proves that one polynomial-time stack program recovers all canonical split sides and estimates
their weights to within twice the tolerance under the stated depth, incompatibility and error
bounds. The proof tests local splits using distances among four taxa, extends the labels by
bounded graph reachability and keeps the least ranked witness for each side. It compiles these
operations to a five-stack program and bounds the number of instructions.
-/

@[expose] public section

namespace WantedExt.Biology.CircularNetworkReconstructionWanted

open Cslib.Bioinformatics.Phylogenetics.Splits

/-- A split is stored by its side excluding taxon zero, so complementary sides are not
counted twice. Positive weights and separation of distinct taxa follow the source's setting. -/
def IsNetwork {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) : Prop :=
  S.Nonempty ∧
    (∀ A ∈ S, A.Nonempty ∧ (0 : Fin (n + 1)) ∉ A ∧ 0 < w A) ∧
    ∀ x y : Fin (n + 1), x ≠ y → ∃ A ∈ S, ¬ (x ∈ A ↔ y ∈ A)

/-- One ordering, starting at taxon zero, makes every canonical split side an interval. -/
def IsCircular {n : ℕ} (S : Finset (Finset (Fin (n + 1)))) : Prop :=
  ∃ e : Fin (n + 1) ≃ Fin (n + 1), e 0 = 0 ∧
    ∀ A ∈ S, ∃ p q : Fin (n + 1), 0 < p ∧ p ≤ q ∧ A = (Finset.Icc p q).image e

/-- For taxa `x`, `y` and a predicate `P` on splits, the sum of the weights `w(A)` of the splits `A`
of `S` that satisfy `P` and separate `x` from `y`; with `P` always true this is the network's
distance `d(x, y)` (Roch–Wang, Definition 4 and (4)). Roch and Wang define this, as (4), for a
weighted split network `S` with weights `w(A) > 0` (Definition 1). -/
noncomputable def restrictedDistance {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) (P : Finset (Fin (n + 1)) → Prop)
    (x y : Fin (n + 1)) : ℝ := by
  classical
  exact ∑ A ∈ S, if P A ∧ ¬ (x ∈ A ↔ y ∈ A) then w A else 0

/-- The minimum split weight. For `IsNetwork`, the set is finite and nonempty. -/
noncomputable def minimumWeight {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) : ℝ :=
  sInf (w '' (S : Set (Finset (Fin (n + 1)))))

/-- Maximum over splits of the minimum compatible distance of a separating pair.
For `IsNetwork`, every minimum and maximum is over a finite nonempty set. -/
noncomputable def chordDepth {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) : ℝ :=
  sSup {r | ∃ A ∈ S, r = sInf {d | ∃ x y : Fin (n + 1),
    ¬ (x ∈ A ↔ y ∈ A) ∧ d = restrictedDistance S w (Compatible A) x y}}

/-- Maximum total weight of splits incompatible with one network split. -/
noncomputable def maximumIncompatibility {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) : ℝ := by
  classical
  exact sSup {r | ∃ A ∈ S, r = ∑ B ∈ S, if ¬ Compatible A B then w B else 0}

/-- For `τ, R > 0`, a dissimilarity `d̂` (symmetric, zero on the diagonal, values in `[0, ∞]`) is
`(τ, R)`-distorted when `d(x, y) < R + τ` or `d̂(x, y) < R + τ` implies that `d̂(x, y)` is finite
and `|d(x, y) - d̂(x, y)| < τ`, where `d` is the network's distance (Roch–Wang, Definition 6). -/
def IsDistorted {n : ℕ} (S : Finset (Finset (Fin (n + 1))))
    (w : Finset (Fin (n + 1)) → ℝ) (τ R : ℝ)
    (dhat : Fin (n + 1) → Fin (n + 1) → ENNReal) : Prop :=
  0 < τ ∧ 0 < R ∧ (∀ x y, dhat x y = dhat y x) ∧ (∀ x, dhat x x = 0) ∧
    ∀ x y, restrictedDistance S w (fun _ => True) x y < R + τ ∨
      dhat x y < ENNReal.ofReal (R + τ) →
      dhat x y ≠ ⊤ ∧ |restrictedDistance S w (fun _ => True) x y - (dhat x y).toReal| < τ

/-- The value this stack model assigns to an operation of `BSS.Arithmetic` on reals `x` and `y`:
`x + y`, `x - y`, `x * y` and `x / y`, with `x / 0 = 0` (the Blum–Shub–Smale machine instead gets
stuck on division by zero). -/
noncomputable def arithmeticValue : BSS.Arithmetic → ℝ → ℝ → ℝ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y

/-- A finite-stack arithmetic program has rational constants, stack access, scalar arithmetic,
comparison with zero, jumps and halt. Each instruction is one unit-cost operation. -/
inductive Instruction (m : ℕ)
  | push : Fin m → ℚ → Instruction m
  | copy : Fin m → Fin m → Instruction m
  | drop : Fin m → Instruction m
  | arithmetic : Fin m → BSS.Arithmetic → Instruction m
  | branch : Fin m → ℕ → ℕ → Instruction m
  | jump : ℕ → Instruction m
  | halt : Instruction m

/-- Program counter and the finitely many real-valued stacks. -/
structure Configuration (m : ℕ) where
  pc : ℕ
  stack : Fin m → List ℝ

/-- One step of a program on a configuration. The instruction at the program counter acts on stack
`s`, whose head is its top, and every instruction except `branch`, `jump` and `halt` then moves to
the next instruction. `push s q` pushes the rational `q`; `copy s t` pushes the top of `s` onto `t`;
`drop s` pops `s`; `arithmetic s op` replaces the top `y` of `s` and the entry `x` below it by
`op(x, y)`; `branch s yes no` goes to `yes` when the top of `s` is at most `0`, and to `no`
otherwise, without popping; `jump target` goes to `target`. An empty stack reads as `0`. `halt` and
a program counter past the end of the program leave the configuration unchanged; invalid program
counters do not count as successful halts. -/
noncomputable def step {m : ℕ} (code : List (Instruction m))
    (c : Configuration m) : Configuration m := by
  classical
  exact match code[c.pc]? with
    | some (.push s q) => ⟨c.pc + 1, Function.update c.stack s ((q : ℝ) :: c.stack s)⟩
    | some (.copy s t) =>
        ⟨c.pc + 1, Function.update c.stack t ((c.stack s).headD 0 :: c.stack t)⟩
    | some (.drop s) => ⟨c.pc + 1, Function.update c.stack s (c.stack s).tail⟩
    | some (.arithmetic s op) => ⟨c.pc + 1, Function.update c.stack s
        (arithmeticValue op ((c.stack s).tail.headD 0) ((c.stack s).headD 0) :: (c.stack s).drop 2)⟩
    | some (.branch s yes no) => ⟨if (c.stack s).headD 0 ≤ 0 then yes else no, c.stack⟩
    | some (.jump target) => ⟨target, c.stack⟩
    | _ => c

/-- Encode an extended nonnegative estimate by an infinity flag and its finite value. -/
noncomputable def encodeEstimate (d : ENNReal) : List ℝ := by
  classical
  exact [if d = ⊤ then 1 else 0, d.toReal]

/-- Input contains only the taxon count, tolerance, supplied depth and incompatibility bounds,
and the dissimilarity matrix in row order; it contains no splits or weights. -/
noncomputable def encodeInput {n : ℕ} (τ Δ Ω : ℝ)
    (dhat : Fin (n + 1) → Fin (n + 1) → ENNReal) : List ℝ :=
  [((n + 1 : ℕ) : ℝ), τ, Δ, Ω] ++
    (List.ofFn fun x : Fin (n + 1) =>
      (List.ofFn fun y : Fin (n + 1) => encodeEstimate (dhat x y)).flatten).flatten

/-- Output is a list of rows, each consisting of a weight and one membership bit per taxon. -/
noncomputable def encodeOutput {n : ℕ} (rows : List (Finset (Fin (n + 1)) × ℝ)) : List ℝ :=
  (rows.map fun row => row.2 ::
    List.ofFn (fun x : Fin (n + 1) => if x ∈ row.1 then 1 else 0)).flatten

section
variable {n : ℕ}
local notation "X" => Fin (n + 1)
local notation "Side" => Finset (Fin (n + 1))
variable {S : Finset (Finset (Fin (n + 1)))} {w : Finset (Fin (n + 1)) → ℝ}
  {τ R Δ Ω : ℝ} {D : Fin (n + 1) → Fin (n + 1) → ENNReal}

private def cross (A : Side) (x y : X) : Prop := ¬ (x ∈ A ↔ y ∈ A)

private noncomputable def cut (w : Side → ℝ) (x y : X) (A : Side) : ℝ :=
  if ¬ (x ∈ A ↔ y ∈ A) then w A else 0

private noncomputable abbrev dist (S : Finset Side) (w : Side → ℝ) (x y : X) : ℝ :=
  ∑ B ∈ S, cut w x y B

private lemma dist_eq (x y : X) :
    restrictedDistance S w (fun _ => True) x y = dist S w x y := by
  classical
  simp [restrictedDistance, dist, cut]

private lemma dist_symm (S : Finset Side) (w : Side → ℝ) (x y : X) :
    dist S w x y = dist S w y x := by
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold cut
  split_ifs <;> grind

private lemma weight_le (w : Side → ℝ) {A : Side} (ha : A ∈ S) :
    minimumWeight S w ≤ w A :=
  csInf_le (S.finite_toSet.image w).bddBelow ⟨A, ha, rfl⟩

private lemma shallow (hN : IsNetwork S w) (hd : chordDepth S w ≤ Δ)
    {A : Side} (ha : A ∈ S) :
    ∃ p q, cross A p q ∧ restrictedDistance S w (Compatible A) p q ≤ Δ := by
  let f (B : Side) := {d | ∃ x y : X,
    ¬ (x ∈ B ↔ y ∈ B) ∧ d = restrictedDistance S w (Compatible B) x y}
  have hb : Set.Finite {r | ∃ B ∈ S, r = sInf (f B)} :=
    (S.finite_toSet.image (fun B => sInf (f B))).subset
      (by rintro r ⟨B, hB, rfl⟩; exact ⟨B, hB, rfl⟩)
  have hle : sInf (f A) ≤ Δ :=
    le_trans (le_csSup hb.bddAbove ⟨A, ha, rfl⟩) hd
  have hf : Set.Finite (f A) :=
    (Set.finite_range (fun z : X × X => restrictedDistance S w (Compatible A) z.1 z.2)).subset
      (by rintro r ⟨x, y, _, rfl⟩; exact ⟨(x, y), rfl⟩)
  obtain ⟨x, hx⟩ := (hN.2.1 A ha).1
  have hn : (f A).Nonempty :=
    ⟨_, x, 0, fun he => (hN.2.1 A ha).2.1 (he.mp hx), rfl⟩
  obtain ⟨r, hr, hmin⟩ := hf.toFinset.exists_min_image id (by simpa using hn)
  have hl : IsLeast (f A) r := ⟨by simpa using hr, fun z hz => hmin z (by simpa using hz)⟩
  rw [hl.csInf_eq] at hle
  obtain ⟨p, q, hpq, he⟩ := hl.1
  exact ⟨p, q, hpq, he ▸ hle⟩

open scoped Classical in
private lemma budget (hi : maximumIncompatibility S w ≤ Ω) {A : Side} (ha : A ∈ S) :
    (∑ B ∈ S, if ¬ Compatible A B then w B else 0) ≤ Ω := by
  let f (A : Side) := ∑ B ∈ S, if ¬ Compatible A B then w B else 0
  have hb : Set.Finite {r | ∃ A ∈ S, r = f A} :=
    (S.finite_toSet.image f).subset (by rintro r ⟨A, hA, rfl⟩; exact ⟨A, hA, rfl⟩)
  exact le_trans (le_csSup hb.bddAbove ⟨A, ha, rfl⟩) hi

private lemma bounds (hN : IsNetwork S w) (hd : chordDepth S w ≤ Δ)
    (hi : maximumIncompatibility S w ≤ Ω) : 0 ≤ Δ ∧ 0 ≤ Ω := by
  classical
  obtain ⟨A, ha⟩ := hN.1
  obtain ⟨p, q, _, hpq⟩ := shallow hN hd ha
  constructor
  · refine le_trans ?_ hpq
    unfold restrictedDistance
    exact Finset.sum_nonneg fun B hB => by
      split <;> first | exact le_rfl | exact (hN.2.1 B hB).2.2.le
  · exact le_trans (Finset.sum_nonneg fun B hB => by
      split <;> first | exact le_rfl | exact (hN.2.1 B hB).2.2.le) (budget hi ha)

private lemma shortPair (hN : IsNetwork S w) (hd : chordDepth S w ≤ Δ)
    (hi : maximumIncompatibility S w ≤ Ω) {A : Side} (ha : A ∈ S) :
    ∃ p q, cross A p q ∧ dist S w p q ≤ Δ + Ω := by
  classical
  obtain ⟨p, q, hp, hq⟩ := shallow hN hd ha
  refine ⟨p, q, hp, le_trans ?_ (add_le_add hq (budget hi ha))⟩
  unfold restrictedDistance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B hB => ?_
  have hw := (hN.2.1 B hB).2.2
  unfold cut
  split_ifs <;> grind

private def flank (x : X) (B : Side) : Side :=
  if x ∈ B then B else Bᶜ

private lemma mem_flank (x z : X) (B : Side) : z ∈ flank x B ↔ (x ∈ B ↔ z ∈ B) := by
  unfold flank
  split <;> simp_all

private lemma nested {A B : Side} (hc : Compatible A B) (x : X) :
    flank x B ⊆ flank x A ∨ flank x A ⊆ flank x B ∨
      ∀ z, z ∈ flank x A ∨ z ∈ flank x B := by
  have h : Compatible (flank x A) (flank x B) := by
    unfold flank
    split_ifs <;> simp [compatible_compl_left, compatible_compl_right, hc]
  have hx (C : Side) : x ∈ flank x C := (mem_flank x x C).2 Iff.rfl
  rcases h with h | h | h | h
  · exact (Finset.disjoint_left.mp h (hx A) (hx B)).elim
  · exact .inr (.inl (disjoint_compl_right_iff.mp h))
  · exact .inl (disjoint_compl_left_iff.mp h)
  · refine .inr (.inr fun z => or_iff_not_imp_left.mpr fun h₁ => ?_)
    by_contra h₂
    exact Finset.disjoint_left.mp h (Finset.mem_compl.mpr h₁) (Finset.mem_compl.mpr h₂)

private lemma inside {A B : Side} {x y p q : X} (hc : Compatible A B)
    (ha : cross A x y) (hp : cross A p q) (hB : cross B x p) (hB' : cross B x q) :
    cross B x y ∧ (flank x B).card < (flank x A).card := by
  have hy : y ∉ flank x A := mt (mem_flank x y A).mp ha
  have hu : p ∉ flank x B := mt (mem_flank x p B).mp hB
  have hv : q ∉ flank x B := mt (mem_flank x q B).mp hB'
  have hne : ¬ (p ∈ flank x A ↔ q ∈ flank x A) := by
    rw [mem_flank, mem_flank]
    unfold cross at hp
    tauto
  rcases nested hc x with h | h | h
  · refine ⟨fun he => hy (h ((mem_flank x y B).mpr he)), Finset.card_lt_card ⟨h, ?_⟩⟩
    exact fun h' => hne ⟨fun h₁ => (hu (h' h₁)).elim, fun h₂ => (hv (h' h₂)).elim⟩
  · exact (hne ⟨fun h₁ => (hu (h h₁)).elim, fun h₂ => (hv (h h₂)).elim⟩).elim
  · exact (hne (iff_of_true ((h p).resolve_right hu) ((h q).resolve_right hv))).elim

-- Order separating splits by the size of the side containing x. At the weighted
-- median, the splits strictly below it on either side carry at most half the distance.
open scoped Classical in
private lemma median (hN : IsNetwork S w) {x y : X} (hxy : x ≠ y) :
    ∃ A ∈ S, cross A x y ∧
      (∑ B ∈ S, if (flank x B).card < (flank x A).card then cut w x y B else 0) ≤
        dist S w x y / 2 ∧
      (∑ B ∈ S, if (flank y B).card < (flank y A).card then cut w y x B else 0) ≤
        dist S w x y / 2 := by
  let r (B : Side) := (flank x B).card
  let mass (k : ℕ) := ∑ B ∈ S, if r B ≤ k then cut w x y B else 0
  let T := S.filter fun B => cross B x y
  obtain ⟨C, hC, hc⟩ := hN.2.2 x y hxy
  have hT : T.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hC, hc⟩⟩
  have hoff (B : Side) (hb : ¬ cross B x y) : cut w x y B = 0 := ite_eq_right hb
  have full : ∃ A ∈ T, dist S w x y / 2 ≤ mass (r A) := by
    obtain ⟨A, ha, hm⟩ := T.exists_max_image r hT
    have he : mass (r A) = dist S w x y := by
      refine Finset.sum_congr rfl fun B hB => ?_
      by_cases hb : cross B x y
      · exact ite_eq_left (hm B (Finset.mem_filter.mpr ⟨hB, hb⟩))
      · simp [hoff B hb]
    have hn : 0 ≤ dist S w x y := Finset.sum_nonneg fun B hB => by
      unfold cut
      split <;> first | exact le_rfl | exact (hN.2.1 B hB).2.2.le
    exact ⟨A, ha, by linarith⟩
  let U := T.filter fun B => dist S w x y / 2 ≤ mass (r B)
  obtain ⟨A, ha, hmin⟩ := U.exists_min_image r (by simpa [U, Finset.Nonempty] using full)
  obtain ⟨hta, hma⟩ := Finset.mem_filter.mp ha
  obtain ⟨hA, hac⟩ := Finset.mem_filter.mp hta
  refine ⟨A, hA, hac, ?_, ?_⟩
  · let V := T.filter fun B => r B < r A
    by_cases hv : V.Nonempty
    · obtain ⟨C, hC, hmax⟩ := V.exists_max_image r hv
      have hlt : mass (r C) < dist S w x y / 2 := by
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hC
        exact lt_of_not_ge fun h => h₂.not_ge (hmin C (Finset.mem_filter.mpr ⟨h₁, h⟩))
      refine le_of_eq_of_le ?_ hlt.le
      refine Finset.sum_congr rfl fun B hB => ?_
      by_cases hb : cross B x y
      · have he : r B < r A ↔ r B ≤ r C :=
          ⟨fun h => hmax B (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB, hb⟩, h⟩),
            fun h => lt_of_le_of_lt h (Finset.mem_filter.mp hC).2⟩
        exact if_congr he rfl rfl
      · simp [hoff B hb]
    · have hn : 0 ≤ dist S w x y := Finset.sum_nonneg fun B hB => by
        unfold cut
        split <;> first | exact le_rfl | exact (hN.2.1 B hB).2.2.le
      refine le_of_eq_of_le (Finset.sum_eq_zero ?_) (by linarith)
      intro B hB
      split
      next h =>
        exact hoff B fun hb => hv ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB, hb⟩, h⟩⟩
      next => rfl
  · have he (B : Side) (hb : cross B x y) :
        (flank y B).card = Fintype.card X - r B := by
      have heq : flank y B = (flank x B)ᶜ := by
        ext z
        rw [Finset.mem_compl, mem_flank, mem_flank]
        unfold cross at hb
        tauto
      rw [heq, Finset.card_compl]
    suffices (∑ B ∈ S, if (flank y B).card < (flank y A).card then cut w y x B else 0) +
        mass (r A) ≤ dist S w x y by linarith
    unfold mass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun B hB => ?_
    by_cases hb : cross B x y
    · rw [he B hb, he A hac]
      have hw := (hN.2.1 B hB).2.2
      unfold cross at hb
      unfold cut
      split_ifs <;> grind
    · unfold cross at hb
      unfold cut
      split_ifs <;> grind

private lemma cross.symm {A : Side} {x y : X} (h : cross A x y) : cross A y x :=
  fun e => h e.symm

private lemma median_bound (hN : IsNetwork S w) (hi : maximumIncompatibility S w ≤ Ω)
    {x y p q : X} {A : Side} (hA : A ∈ S) (ha : cross A x y) (hp : cross A p q)
    (hd : restrictedDistance S w (Compatible A) p q ≤ Δ)
    (hm : (∑ B ∈ S, if (flank x B).card < (flank x A).card then cut w x y B else 0) ≤
      dist S w x y / 2) :
    dist S w x p + dist S w x q ≤ Δ + 2 * Ω + dist S w x y := by
  classical
  have hh := add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left (budget hi hA)
    (show (0 : ℝ) ≤ 2 by norm_num))) (mul_le_mul_of_nonneg_left hm
      (show (0 : ℝ) ≤ 2 by norm_num))
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hh
  refine le_trans ?_ hh
  unfold restrictedDistance dist
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B hB => ?_
  have hw := (hN.2.1 B hB).2.2
  have h := fun hc => inside (B := B) hc ha hp
  unfold cut
  unfold cross at h
  grind

-- A shortest pair across any nontrivial cut has a short replacement across the cut.
-- Use a shallow pair for its median split, comparing both endpoints when necessary.
private lemma connected (hN : IsNetwork S w) (hd : chordDepth S w ≤ Δ)
    (hi : maximumIncompatibility S w ≤ Ω) (P : X → Prop) {u v : X} (hu : P u) (hv : ¬ P v) :
    ∃ x y, P x ∧ ¬ P y ∧ dist S w x y ≤ Δ + 2 * Ω := by
  classical
  let T := Finset.univ.filter fun z : X × X => P z.1 ∧ ¬ P z.2
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := T.exists_min_image (fun z => dist S w z.1 z.2)
    ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩⟩
  obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hxy).2
  change P x at hx
  change ¬ P y at hy
  have hl (a b : X) (ha : P a) (hb : ¬ P b) : dist S w x y ≤ dist S w a b :=
    hmin (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩)
  obtain ⟨A, hA, ha, h₁, h₂⟩ := median hN (show x ≠ y by rintro rfl; contradiction)
  obtain ⟨p, q, hp, hq⟩ := shallow hN hd hA
  have hs : dist S w p q ≤ Δ + Ω := by
    refine le_trans ?_ (add_le_add hq (budget hi hA))
    unfold restrictedDistance
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun B hB => ?_
    have hw := (hN.2.1 B hB).2.2
    unfold cut
    grind
  have ho := (bounds hN hd hi).2
  by_cases hpp : P p <;> by_cases hpq : P q
  · rw [dist_symm S w x y] at h₂
    have hh := median_bound hN hi hA ha.symm hp hq h₂
    rw [dist_symm S w y p, dist_symm S w y q, dist_symm S w y x] at hh
    exact ⟨x, y, hx, hy, by linarith [hl p y hpp hy, hl q y hpq hy]⟩
  · exact ⟨p, q, hpp, hpq, by linarith⟩
  · exact ⟨q, p, hpq, hpp, by rw [dist_symm]; linarith⟩
  · have hh := median_bound hN hi hA ha hp hq h₁
    exact ⟨x, y, hx, hy, by linarith [hl x p hx hpp, hl x q hx hpq]⟩

private lemma excess (hN : IsNetwork S w) (hi : maximumIncompatibility S w ≤ Ω)
    {A : Side} (ha : A ∈ S) {x y p q : X} (hx : cross A x y) (hp : cross A p q) :
    dist S w x p + dist S w y p ≤ dist S w x y + 2 * dist S w p q + 2 * Ω := by
  classical
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (budget hi ha)
    (show (0 : ℝ) ≤ 2 by norm_num)))
  unfold dist
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B hB => ?_
  have hw := (hN.2.1 B hB).2.2
  have hk : Compatible A B → (x ∈ B ↔ y ∈ B) → (p ∈ B ↔ q ∈ B) → (x ∈ B ↔ p ∈ B) := by
    intro hc h₁ h₂
    have h := (compatible_iff_nested_or_disjoint (hN.2.1 A ha).2.1 (hN.2.1 B hB).2.1).mp hc
    unfold cross at hx hp
    simp only [Finset.subset_iff, Finset.disjoint_left] at h
    grind
  unfold cut
  grind

private lemma triangle (hN : IsNetwork S w) (x y z : X) :
    dist S w x y ≤ dist S w z x + dist S w z y := by
  unfold dist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B hB => ?_
  have hw := (hN.2.1 B hB).2.2
  unfold cut
  grind

private def near (D : X → X → ENNReal) (t : ℝ) (x y : X) : Prop :=
  D x y ≠ ⊤ ∧ (D x y).toReal ≤ t

private def lens (D : X → X → ENNReal) (τ Δ Ω : ℝ) (x y z : X) : Prop :=
  D x z ≠ ⊤ ∧ D y z ≠ ⊤ ∧
    (D x z).toReal + (D y z).toReal ≤ 3 * Δ + 7 * Ω + 8 * τ

private structure Valid (S : Finset Side) (w : Side → ℝ) (τ R Δ Ω : ℝ)
    (D : X → X → ENNReal) : Prop where
  net : IsNetwork S w
  circ : IsCircular S
  err : IsDistorted S w τ R D
  depth : chordDepth S w ≤ Δ
  inc : maximumIncompatibility S w ≤ Ω
  tol : τ < minimumWeight S w / 4
  rad : R > 3 * Δ + 7 * Ω + 5 / 2 * minimumWeight S w

namespace Valid

private lemma radius (h : Valid S w τ R Δ Ω D) : 3 * Δ + 7 * Ω + 10 * τ < R := by
  linarith only [h.tol, h.rad]

private lemma small (h : Valid S w τ R Δ Ω D) {x y : X} (hs : dist S w x y ≤ R) :
    D x y ≠ ⊤ ∧ |dist S w x y - (D x y).toReal| < τ := by
  simpa only [dist_eq] using h.err.2.2.2.2 x y (Or.inl (by
    rw [dist_eq]
    linarith only [hs, h.err.1]))

private lemma accurate (h : Valid S w τ R Δ Ω D) {x y : X} {t : ℝ}
    (hn : near D t x y) (ht : t ≤ R) :
    |dist S w x y - (D x y).toReal| < τ := by
  have hl : D x y < ENNReal.ofReal (R + τ) := by
    rw [← ENNReal.ofReal_toReal hn.1]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith [h.err.1, h.err.2.1]) |>.mpr
      (by linarith [hn.2, h.err.1])
  simpa only [dist_eq] using (h.err.2.2.2.2 x y (Or.inr hl)).2

private lemma edge (h : Valid S w τ R Δ Ω D) {x y : X} (hxy : dist S w x y ≤ Δ + 2 * Ω) :
    near D (Δ + 2 * Ω + τ) x y := by
  obtain ⟨hd, hi⟩ := bounds h.net h.depth h.inc
  obtain ⟨hf, he⟩ := h.small (x := x) (y := y) (by linarith [h.radius, h.err.1])
  exact ⟨hf, by linarith [(abs_lt.mp he).1]⟩

private lemma seed (h : Valid S w τ R Δ Ω D) {A : Side} (ha : A ∈ S) :
    ∃ x y, cross A x y ∧ near D (Δ + Ω + τ) x y := by
  obtain ⟨x, y, hh, hs⟩ := shortPair h.net h.depth h.inc ha
  obtain ⟨hd, hi⟩ := bounds h.net h.depth h.inc
  obtain ⟨hf, he⟩ := h.small (x := x) (y := y) (by linarith [h.radius, h.err.1])
  exact ⟨x, y, hh, hf, by linarith [(abs_lt.mp he).1]⟩

private lemma local_cross (h : Valid S w τ R Δ Ω D) {A : Side} (ha : A ∈ S) {x y p q : X}
    (hx : cross A x y) (hs : near D (Δ + Ω + τ) x y)
    (hp : cross A p q) (he : near D (Δ + 2 * Ω + τ) p q) :
    lens D τ Δ Ω x y p := by
  obtain ⟨hd, hi⟩ := bounds h.net h.depth h.inc
  have ht := h.err.1
  have hr := h.radius
  have hx' := (abs_lt.mp (h.accurate hs (by linarith))).2
  have hp' := (abs_lt.mp (h.accurate he (by linarith))).2
  have hn (u v : X) : 0 ≤ dist S w u v := Finset.sum_nonneg fun B hB => by
    have hw := (h.net.2.1 B hB).2.2
    unfold cut
    grind
  have hsum : dist S w x p + dist S w y p ≤ 3 * Δ + 7 * Ω + 6 * τ := by
    linarith [excess h.net h.inc ha hx hp, hs.2, he.2]
  obtain ⟨hxf, hxe⟩ := h.small (x := x) (y := p) (by linarith [hn y p])
  obtain ⟨hyf, hye⟩ := h.small (x := y) (y := p) (by linarith [hn x p])
  exact ⟨hxf, hyf, by linarith [(abs_lt.mp hxe).1, (abs_lt.mp hye).1]⟩

private lemma local_error (h : Valid S w τ R Δ Ω D) {x y p q : X}
    (hp : lens D τ Δ Ω x y p) (hq : lens D τ Δ Ω x y q) :
    |dist S w p q - (D p q).toReal| < τ := by
  have hs (z : X) (hz : lens D τ Δ Ω x y z) :
      dist S w x z + dist S w y z ≤ 3 * Δ + 7 * Ω + 10 * τ := by
    obtain ⟨hf, hg, he⟩ := hz
    have ht := h.err.1
    have hr := h.radius
    have h₁ := h.accurate (t := R) (x := x) (y := z)
      ⟨hf, by linarith [ENNReal.toReal_nonneg (a := D y z)]⟩ le_rfl
    have h₂ := h.accurate (t := R) (x := y) (y := z)
      ⟨hg, by linarith [ENNReal.toReal_nonneg (a := D x z)]⟩ le_rfl
    linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).2]
  exact (h.small (x := p) (y := q) (by
    linarith [triangle h.net p q x, triangle h.net p q y, hs p hp, hs q hq, h.radius])).2

end Valid

private def pairs (A : Side) (a b c d : X) : Prop :=
  (a ∈ A ↔ b ∈ A) ∧ (c ∈ A ↔ d ∈ A) ∧ cross A a c

private lemma between {e : X ≃ X} {A : Side} {i j : X}
    (ha : A = (Finset.Icc i j).image e) {a b c : X}
    (h₁ : e.symm a ≤ e.symm b) (h₂ : e.symm b ≤ e.symm c)
    (h₃ : a ∈ A) (h₄ : c ∈ A) : b ∈ A := by
  have he (z : X) : z ∈ A ↔ i ≤ e.symm z ∧ e.symm z ≤ j := by
    rw [ha, Finset.mem_image]
    simp only [← Equiv.eq_symm_apply, exists_eq_right, Finset.mem_Icc]
  exact (he b).mpr ⟨((he a).mp h₃).1.trans h₁, h₂.trans ((he c).mp h₄).2⟩

private lemma alternating {e : X ≃ X} {A : Side} {i j : X}
    (ha : A = (Finset.Icc i j).image e) {a b c d : X}
    (h₁ : e.symm a ≤ e.symm c) (h₂ : e.symm c ≤ e.symm b)
    (h₃ : e.symm b ≤ e.symm d) : ¬ pairs A a b c d := by
  have u := between ha h₁ h₂
  have v := between ha h₂ h₃
  unfold pairs cross
  tauto

private lemma nonalternating {e : X ≃ X}
    (he : ∀ A ∈ S, ∃ p q : X, 0 < p ∧ p ≤ q ∧ A = (Finset.Icc p q).image e)
    {u v s t : X} (hu : ∃ A ∈ S, pairs A u v s t) :
      ¬ ((e.symm u ≤ e.symm s ∧ e.symm s ≤ e.symm v ∧ e.symm v ≤ e.symm t) ∨
         (e.symm u ≤ e.symm t ∧ e.symm t ≤ e.symm v ∧ e.symm v ≤ e.symm s) ∨
         (e.symm v ≤ e.symm s ∧ e.symm s ≤ e.symm u ∧ e.symm u ≤ e.symm t) ∨
         (e.symm v ≤ e.symm t ∧ e.symm t ≤ e.symm u ∧ e.symm u ≤ e.symm s) ∨
         (e.symm s ≤ e.symm u ∧ e.symm u ≤ e.symm t ∧ e.symm t ≤ e.symm v) ∨
         (e.symm s ≤ e.symm v ∧ e.symm v ≤ e.symm t ∧ e.symm t ≤ e.symm u) ∨
         (e.symm t ≤ e.symm u ∧ e.symm u ≤ e.symm s ∧ e.symm s ≤ e.symm v) ∨
         (e.symm t ≤ e.symm v ∧ e.symm v ≤ e.symm s ∧ e.symm s ≤ e.symm u)) := by
    obtain ⟨A, hA, hP⟩ := hu
    obtain ⟨i, j, _, _, hI⟩ := he A hA
    rintro (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ |
      ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩) <;>
      apply alternating hI h₁ h₂ h₃ <;> unfold pairs cross at hP ⊢ <;> grind

private lemma no_three (hc : IsCircular S) (a b c d : X) :
    ¬ ((∃ A ∈ S, pairs A a b c d) ∧ (∃ A ∈ S, pairs A a c b d) ∧
      (∃ A ∈ S, pairs A a d b c)) := by
  obtain ⟨e, _, he⟩ := hc
  rintro ⟨ha, hb, hc⟩
  have h₁ := nonalternating he ha
  have h₂ := nonalternating he hb
  have h₃ := nonalternating he hc
  clear ha hb hc he
  grind

open scoped Classical in
private noncomputable def mass (S : Finset Side) (w : Side → ℝ) (a b c d : X) : ℝ :=
  ∑ B ∈ S, if pairs B a b c d then w B else 0

private lemma mass_zero {a b c d : X} (w : Side → ℝ) (he : ¬ ∃ B ∈ S, pairs B a b c d) :
    mass S w a b c d = 0 :=
  Finset.sum_eq_zero fun B hb => ite_eq_right fun hp => he ⟨B, hb, hp⟩

private lemma mass_nonneg (hN : IsNetwork S w) (a b c d : X) : 0 ≤ mass S w a b c d :=
  Finset.sum_nonneg fun B hb => by
    split <;> first | exact le_rfl | exact (hN.2.1 B hb).2.2.le

-- In the four-point difference, singleton cuts cancel. Only two pairings contribute,
-- with opposite signs. Circularity rules out simultaneous support for all three pairings.
private lemma gap_identity (S : Finset Side) (w : Side → ℝ) (a b c d : X) :
    dist S w a c + dist S w b d - (dist S w a b + dist S w c d) =
      2 * mass S w a b c d - 2 * mass S w a c b d := by
  classical
  unfold dist mass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold pairs cross cut
  grind

private noncomputable def gap (d : X → X → ℝ) (a b c e : X) : ℝ :=
  (max (d a c + d b e) (d a e + d b c) - (d a b + d c e)) / 2

private lemma gap_exact (hN : IsNetwork S w) (hc : IsCircular S)
    {a b c d : X} (he : ∃ A ∈ S, pairs A a b c d) :
    gap (dist S w) a b c d = mass S w a b c d := by
  have h₁ := gap_identity S w a b c d
  have h₂ := gap_identity S w a b d c
  have h₃ : mass S w a b d c = mass S w a b c d := by
    refine Finset.sum_congr rfl fun B _ => ?_
    unfold pairs cross
    grind
  rw [h₃, dist_symm S w d c] at h₂
  have h₄ := mass_nonneg hN a c b d
  have h₅ := mass_nonneg hN a d b c
  unfold gap
  rcases not_and_or.mp (show ¬ ((∃ A ∈ S, pairs A a c b d) ∧
      (∃ A ∈ S, pairs A a d b c)) from fun h => no_three hc a b c d ⟨he, h⟩) with h | h
  · rw [mass_zero w h] at h₁
    rw [max_eq_left (by linarith)]
    linarith
  · rw [mass_zero w h] at h₂
    rw [max_eq_right (by linarith)]
    linarith

private lemma gap_nonpos (hN : IsNetwork S w) {a b c d : X} (he : ¬ ∃ A ∈ S, pairs A a b c d) :
    gap (dist S w) a b c d ≤ 0 := by
  have h₁ := gap_identity S w a b c d
  have h₂ := gap_identity S w a b d c
  have he' : ¬ ∃ A ∈ S, pairs A a b d c := by
    rintro ⟨A, ha, hp⟩
    exact he ⟨A, ha, by unfold pairs cross at hp ⊢; grind⟩
  rw [mass_zero w he] at h₁
  rw [mass_zero w he', dist_symm S w d c] at h₂
  unfold gap
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (max_le
    (by linarith [mass_nonneg hN a c b d]) (by linarith [mass_nonneg hN a d b c]))) (by norm_num)

private noncomputable def estimate (D : X → X → ENNReal) (a b c d : X) : ℝ :=
  gap (fun u v => (D u v).toReal) a b c d

private lemma perturb {a b c d a' b' c' d' e f e' f' : ℝ}
    (ha : |a - a'| < τ) (hb : |b - b'| < τ) (hc : |c - c'| < τ)
    (hd : |d - d'| < τ) (he : |e - e'| < τ) (hf : |f - f'| < τ) :
    |(max (a' + b') (c' + d') - (e' + f')) / 2 -
      (max (a + b) (c + d) - (e + f)) / 2| < 2 * τ := by
  simp only [abs_lt] at *
  have h₁ : max (a + b) (c + d) < max (a' + b') (c' + d') + 2 * τ :=
    max_lt (by linarith [le_max_left (a' + b') (c' + d')])
      (by linarith [le_max_right (a' + b') (c' + d')])
  have h₂ : max (a' + b') (c' + d') < max (a + b) (c + d) + 2 * τ :=
    max_lt (by linarith [le_max_left (a + b) (c + d)])
      (by linarith [le_max_right (a + b) (c + d)])
  constructor <;> linarith

private lemma Valid.precision (h : Valid S w τ R Δ Ω D) {x y a b c d : X}
    (ha : lens D τ Δ Ω x y a) (hb : lens D τ Δ Ω x y b)
    (hc : lens D τ Δ Ω x y c) (hd : lens D τ Δ Ω x y d) :
    |estimate D a b c d - gap (dist S w) a b c d| < 2 * τ :=
  perturb (h.local_error ha hc) (h.local_error hb hd) (h.local_error ha hd)
    (h.local_error hb hc) (h.local_error ha hb) (h.local_error hc hd)

private lemma Valid.detect (h : Valid S w τ R Δ Ω D) {x y a b c d : X}
    (ha : lens D τ Δ Ω x y a) (hb : lens D τ Δ Ω x y b)
    (hc : lens D τ Δ Ω x y c) (hd : lens D τ Δ Ω x y d) :
    2 * τ < estimate D a b c d ↔ ∃ A ∈ S, pairs A a b c d := by
  classical
  have hp := abs_lt.mp (h.precision ha hb hc hd)
  constructor
  · intro he
    by_contra hn
    linarith [gap_nonpos h.net hn]
  · rintro ⟨A, hA, hP⟩
    rw [gap_exact h.net h.circ ⟨A, hA, hP⟩] at hp
    have hl : w A ≤ mass S w a b c d := by
      unfold mass
      apply le_trans _ (Finset.single_le_sum (f := fun B =>
        if pairs B a b c d then w B else 0) (fun B hB => by
          split <;> first | exact le_rfl | exact (h.net.2.1 B hB).2.2.le) hA)
      simp [hP]
    linarith [weight_le w hA, h.tol]

private lemma outside_extrema {e : X ≃ X}
    (he : ∀ A ∈ S, ∃ p q : X, 0 < p ∧ p ≤ q ∧ A = (Finset.Icc p q).image e)
    (a : X) {T : Side} (hT : T.Nonempty) :
    ∃ c ∈ T, ∃ d ∈ T, ∀ z ∈ T, ¬ ∃ B ∈ S, pairs B a z c d := by
  let L := T.filter fun z => e.symm z ≤ e.symm a
  let U := T.filter fun z => e.symm a ≤ e.symm z
  by_cases h₁ : L.Nonempty ∧ U.Nonempty
  · obtain ⟨c, hc, hmax⟩ := L.exists_max_image e.symm h₁.1
    obtain ⟨d, hd, hmin⟩ := U.exists_min_image e.symm h₁.2
    obtain ⟨hcT, hca⟩ := Finset.mem_filter.mp hc
    obtain ⟨hdT, had⟩ := Finset.mem_filter.mp hd
    refine ⟨c, hcT, d, hdT, ?_⟩
    intro z hz hp
    have hn := nonalternating he hp
    rcases le_total (e.symm z) (e.symm a) with hl | hu
    · have := hmax z (Finset.mem_filter.mpr ⟨hz, hl⟩)
      grind
    · have := hmin z (Finset.mem_filter.mpr ⟨hz, hu⟩)
      grind
  · obtain ⟨c, hc, hmin⟩ := T.exists_min_image e.symm hT
    obtain ⟨d, hd, hmax⟩ := T.exists_max_image e.symm hT
    refine ⟨c, hc, d, hd, ?_⟩
    intro z hz hp
    have hn := nonalternating he hp
    have h₁' : ¬ (e.symm c ≤ e.symm a ∧ e.symm a ≤ e.symm d) :=
      fun h => h₁ ⟨⟨c, Finset.mem_filter.mpr ⟨hc, h.1⟩⟩,
        ⟨d, Finset.mem_filter.mpr ⟨hd, h.2⟩⟩⟩
    have := hmin z hz
    have := hmax z hz
    grind

private lemma extremes (hc : IsCircular S) {A : Side} (ha : A ∈ S)
    (Y : X → Prop) {x y : X} (hx : Y x) (hy : Y y) (hs : cross A x y) :
    ∃ a b c d, Y a ∧ Y b ∧ Y c ∧ Y d ∧ a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A ∧
      ∀ z, Y z → (z ∈ A → ¬ ∃ B ∈ S, pairs B a b c z) ∧
        (z ∉ A → ¬ ∃ B ∈ S, pairs B a z c d) := by
  classical
  obtain ⟨e, _, he⟩ := hc
  obtain ⟨i, j, _, _, hi⟩ := he A ha
  let U := Finset.univ.filter fun z => Y z ∧ z ∈ A
  let T := Finset.univ.filter fun z => Y z ∧ z ∉ A
  have hu : U.Nonempty := by
    simp only [U, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold cross at hs
    by_cases h : x ∈ A
    · exact ⟨x, hx, h⟩
    · exact ⟨y, hy, by tauto⟩
  have ht : T.Nonempty := by
    simp only [T, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold cross at hs
    by_cases h : x ∈ A
    · exact ⟨y, hy, by tauto⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨a, h₁, hmin⟩ := U.exists_min_image e.symm hu
  obtain ⟨b, h₂, hmax⟩ := U.exists_max_image e.symm hu
  obtain ⟨c, h₃, d, h₄, hout⟩ := outside_extrema he a ht
  obtain ⟨hYa, ha'⟩ := (Finset.mem_filter.mp h₁).2
  obtain ⟨hYb, hb'⟩ := (Finset.mem_filter.mp h₂).2
  obtain ⟨hYc, hc'⟩ := (Finset.mem_filter.mp h₃).2
  obtain ⟨hYd, hd'⟩ := (Finset.mem_filter.mp h₄).2
  refine ⟨a, b, c, d, hYa, hYb, hYc, hYd, ha', hb', hc', hd', fun z hz =>
    ⟨?_, fun hn => hout z (by simp [T, hz, hn])⟩⟩
  intro hza hp
  have hzu : z ∈ U := by simp [U, hz, hza]
  have haz := hmin z hzu
  have hzb := hmax z hzu
  have hnc : ¬ (e.symm a ≤ e.symm c ∧ e.symm c ≤ e.symm b) :=
    fun h => hc' (between hi h.1 h.2 ha' hb')
  have hn := nonalternating he hp
  grind

-- A candidate consists of a short pair defining the neighborhood and four taxa
-- witnessing its local bipartition. The four taxa need not be distinct.
private structure Key (n : ℕ) where
  x : Fin (n + 1)
  y : Fin (n + 1)
  a : Fin (n + 1)
  b : Fin (n + 1)
  c : Fin (n + 1)
  d : Fin (n + 1)

private def yes (D : X → X → ENNReal) (τ : ℝ) (k : Key n) (z : X) : Prop :=
  2 * τ < estimate D k.a z k.c k.d

private def no (D : X → X → ENNReal) (τ : ℝ) (k : Key n) (z : X) : Prop :=
  2 * τ < estimate D k.a k.b k.c z

private def accepts (D : X → X → ENNReal) (τ Δ Ω : ℝ) (k : Key n) : Prop :=
  let Y := lens D τ Δ Ω k.x k.y
  near D (Δ + Ω + τ) k.x k.y ∧ Y k.x ∧ Y k.y ∧ Y k.a ∧ Y k.b ∧ Y k.c ∧ Y k.d ∧
    2 * τ < estimate D k.a k.b k.c k.d ∧
    ¬ (yes D τ k k.x ↔ yes D τ k k.y) ∧ ∀ z, Y z → ¬ (yes D τ k z ∧ no D τ k z)

private lemma Valid.seed_mem (h : Valid S w τ R Δ Ω D) {x y : X}
    (hs : near D (Δ + Ω + τ) x y) :
    lens D τ Δ Ω x y x ∧ lens D τ Δ Ω x y y := by
  obtain ⟨hd, hi⟩ := bounds h.net h.depth h.inc
  obtain ⟨hf, hl⟩ := hs
  unfold lens
  rw [h.err.2.2.2.1 x, h.err.2.2.2.1 y, h.err.2.2.1 y x]
  simp [hf]
  linarith [h.err.1]

private lemma Valid.complete (h : Valid S w τ R Δ Ω D) {A : Side} (ha : A ∈ S) :
    ∃ k : Key n, accepts D τ Δ Ω k ∧ pairs A k.a k.b k.c k.d := by
  obtain ⟨x, y, hxy, hs⟩ := h.seed ha
  obtain ⟨hx, hy⟩ := h.seed_mem hs
  obtain ⟨a, b, c, d, haY, hbY, hcY, hdY, ha', hb', hc', hd', hex⟩ :=
    extremes h.circ ha _ hx hy hxy
  let k : Key n := ⟨x, y, a, b, c, d⟩
  have hpair : pairs A a b c d := by simp [pairs, cross, ha', hb', hc', hd']
  have hl (z : X) (hz : lens D τ Δ Ω x y z) : yes D τ k z ↔ z ∈ A := by
    change 2 * τ < estimate D a z c d ↔ _
    rw [h.detect haY hz hcY hdY]
    exact ⟨fun hp => by_contra fun hn => (hex z hz).2 hn hp,
      fun hm => ⟨A, ha, by simp [pairs, cross, ha', hm, hc', hd']⟩⟩
  refine ⟨k, ⟨hs, hx, hy, haY, hbY, hcY, hdY,
    (h.detect haY hbY hcY hdY).mpr ⟨A, ha, hpair⟩, ?_, ?_⟩, hpair⟩
  · exact fun he => hxy ((hl x hx).symm.trans (he.trans (hl y hy)))
  · rintro z hz ⟨hyes, hno⟩
    exact (hex z hz).1 ((hl z hz).mp hyes) ((h.detect haY hbY hcY hz).mp hno)

private lemma Valid.classify (h : Valid S w τ R Δ Ω D) {k : Key n}
    (hk : accepts D τ Δ Ω k) {A : Side} (hp : pairs A k.a k.b k.c k.d) (hA : A ∈ S)
    {z : X} (hz : lens D τ Δ Ω k.x k.y z) : yes D τ k z ↔ (k.a ∈ A ↔ z ∈ A) := by
  obtain ⟨_, _, _, ha, hb, hc, hd, _, _, hu⟩ := hk
  constructor
  · intro hh
    by_contra hn
    have hn' : no D τ k z := (h.detect ha hb hc hz).mpr
      ⟨A, hA, by unfold pairs cross at hp ⊢; grind⟩
    exact hu z hz ⟨hh, hn'⟩
  · intro he
    exact (h.detect ha hz hc hd).mpr ⟨A, hA, by unfold pairs cross at hp ⊢; grind⟩

-- Every short edge crossing the candidate split has both endpoints in the neighborhood.
-- Removing all internal edges lets us propagate labels without crossing the split.
private def freeEdge (D : X → X → ENNReal) (τ Δ Ω : ℝ) (k : Key n) (u v : X) : Prop :=
  near D (Δ + 2 * Ω + τ) u v ∧
    ¬ (lens D τ Δ Ω k.x k.y u ∧ lens D τ Δ Ω k.x k.y v)

private def label (D : X → X → ENNReal) (τ Δ Ω : ℝ) (k : Key n) (u : X) : Prop :=
  ∃ z, lens D τ Δ Ω k.x k.y z ∧ yes D τ k z ∧
    Relation.ReflTransGen (freeEdge D τ Δ Ω k) z u

private lemma Valid.extend (h : Valid S w τ R Δ Ω D) {k : Key n}
    (hk : accepts D τ Δ Ω k) {A : Side} (hp : pairs A k.a k.b k.c k.d) (hA : A ∈ S)
    (u : X) : label D τ Δ Ω k u ↔ (k.a ∈ A ↔ u ∈ A) := by
  have hc := fun {z} => h.classify hk hp hA (z := z)
  have hxy : cross A k.x k.y := by
    have h₁ := hc hk.2.1
    have h₂ := hc hk.2.2.1
    have h₃ := hk.2.2.2.2.2.2.2.2.1
    unfold cross
    tauto
  have he {v z : X} (hf : freeEdge D τ Δ Ω k v z) : v ∈ A ↔ z ∈ A := by
    by_contra hn
    have hn' : cross A v z := hn
    have hs : near D (Δ + 2 * Ω + τ) z v := by
      unfold near
      rw [h.err.2.2.1 z v]
      exact hf.1
    exact hf.2 ⟨h.local_cross hA hxy hk.1 hn' hf.1, h.local_cross hA hxy hk.1 hn'.symm hs⟩
  constructor
  · rintro ⟨z, hz, hy, hr⟩
    have ht : z ∈ A ↔ u ∈ A := by
      clear hy hz
      induction hr with
      | refl => exact Iff.rfl
      | tail _ hf ih => exact ih.trans (he hf)
    exact ((hc hz).mp hy).trans ht
  · intro hu
    have base {v : X} (hv : lens D τ Δ Ω k.x k.y v) (hm : k.a ∈ A ↔ v ∈ A) :
        label D τ Δ Ω k v := ⟨v, hv, (hc hv).mpr hm, .refl⟩
    have step' {v z : X} (hl : label D τ Δ Ω k v) (hf : freeEdge D τ Δ Ω k v z) :
        label D τ Δ Ω k z := by
      obtain ⟨a, ha, hb, ht⟩ := hl
      exact ⟨a, ha, hb, ht.tail hf⟩
    by_contra hn
    let Q (v : X) := (k.a ∈ A ↔ v ∈ A) ∧ ¬ label D τ Δ Ω k v
    have hq : ¬ Q k.a := fun hq => hq.2 (base hk.2.2.2.1 Iff.rfl)
    obtain ⟨v, z, hv, hz, hd⟩ := connected h.net h.depth h.inc Q (u := u) ⟨hu, hn⟩ hq
    have hnY : ¬ lens D τ Δ Ω k.x k.y v := fun hy => hv.2 (base hy hv.1)
    have hf : freeEdge D τ Δ Ω k v z := ⟨h.edge hd, fun hh => hnY hh.1⟩
    have hr : freeEdge D τ Δ Ω k z v :=
      ⟨h.edge (by rwa [dist_symm]), fun hh => hnY hh.2⟩
    exact hz ⟨hv.1.trans (he hf), fun hl => hv.2 (step' hl hr)⟩

open scoped Classical in
private noncomputable def side (D : X → X → ENNReal) (τ Δ Ω : ℝ) (k : Key n) : Side :=
  Finset.univ.filter fun u => ¬ (label D τ Δ Ω k 0 ↔ label D τ Δ Ω k u)

private lemma Valid.side_eq (h : Valid S w τ R Δ Ω D) {k : Key n}
    (hk : accepts D τ Δ Ω k) {A : Side} (hp : pairs A k.a k.b k.c k.d) (hA : A ∈ S) :
    side D τ Δ Ω k = A := by
  classical
  ext u
  simp only [side, Finset.mem_filter, Finset.mem_univ, true_and, h.extend hk hp hA]
  have := (h.net.2.1 A hA).2.1
  tauto

private lemma Valid.sound (h : Valid S w τ R Δ Ω D) {k : Key n} (hk : accepts D τ Δ Ω k) :
    side D τ Δ Ω k ∈ S ∧ 0 < estimate D k.a k.b k.c k.d ∧
      |estimate D k.a k.b k.c k.d - w (side D τ Δ Ω k)| < 2 * τ := by
  classical
  obtain ⟨_, _, _, ha, hb, hc, hd, he, _⟩ := (show accepts D τ Δ Ω k from hk)
  obtain ⟨A, hA, hp⟩ := (h.detect ha hb hc hd).mp he
  have hu := h.side_eq hk hp hA
  have hm : mass S w k.a k.b k.c k.d = w A := by
    unfold mass
    rw [Finset.sum_eq_single_of_mem A hA]
    · simp [hp]
    · intro B hB hn
      exact ite_eq_right fun hb' => hn ((h.side_eq hk hb' hB).symm.trans hu)
  have herr := h.precision ha hb hc hd
  rw [gap_exact h.net h.circ ⟨A, hA, hp⟩, hm] at herr
  rw [hu]
  exact ⟨hA, by linarith [h.err.1], herr⟩

private def digit (v : X) (m : ℕ) := v.val + (n + 1) * m

private lemma digit_inj {v u : X} {i j : ℕ} (h : digit v i = digit u j) :
    v = u ∧ i = j := by
  unfold digit at h
  have hv := congrArg (· % (n + 1)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt u.isLt] at hv
  refine ⟨Fin.ext hv, ?_⟩
  rw [hv] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel h)

private def rank (k : Key n) : ℕ :=
  digit k.x (digit k.y (digit k.a (digit k.b (digit k.c k.d.val))))

private lemma rank_inj : Function.Injective (rank (n := n)) := by
  rintro ⟨x, y, a, b, c, d⟩ ⟨x', y', a', b', c', d'⟩ h
  obtain ⟨rfl, h⟩ := digit_inj h
  obtain ⟨rfl, h⟩ := digit_inj h
  obtain ⟨rfl, h⟩ := digit_inj h
  obtain ⟨rfl, h⟩ := digit_inj h
  obtain ⟨rfl, h⟩ := digit_inj h
  have : d = d' := Fin.ext h
  subst d'
  rfl

private def keys (n : ℕ) : List (Key n) :=
  let L := List.finRange (n + 1)
  L.flatMap fun x => L.flatMap fun y => L.flatMap fun a => L.flatMap fun b =>
    L.flatMap fun c => L.map fun d => ⟨x, y, a, b, c, d⟩

private lemma mem_keys (k : Key n) : k ∈ keys n := by
  rcases k with ⟨x, y, a, b, c, d⟩
  simp [keys]

private lemma nodup_bind {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a, (f a).Nodup)
    (hi : ∀ a b z, z ∈ f a → z ∈ f b → a = b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a, ih hl.2, ?_⟩
    rintro z hz _ hz' rfl
    obtain ⟨b, hb, hz''⟩ := List.mem_flatMap.mp hz'
    exact hl.1 ((hi a b z hz hz'').symm ▸ hb)

private lemma nodup_keys (n : ℕ) : (keys n).Nodup := by
  unfold keys
  dsimp only
  repeat' first
    | refine nodup_bind (List.nodup_finRange _) (fun _ => ?_) ?_
    | apply List.Nodup.map _ (List.nodup_finRange _)
  all_goals simp only [List.mem_flatMap, List.mem_map, Function.Injective]; grind

-- Different neighborhoods may recover the same canonical side. Mixed-radix rank
-- breaks ties using taxon indices alone.
private def keep (D : X → X → ENNReal) (τ Δ Ω : ℝ) (k : Key n) : Prop :=
  accepts D τ Δ Ω k ∧ ∀ l : Key n, accepts D τ Δ Ω l →
    side D τ Δ Ω l = side D τ Δ Ω k → rank k ≤ rank l

open scoped Classical in
private noncomputable def result (D : X → X → ENNReal) (τ Δ Ω : ℝ) : List (Side × ℝ) :=
  ((keys n).filter fun k => decide (keep D τ Δ Ω k)).map fun k =>
    (side D τ Δ Ω k, estimate D k.a k.b k.c k.d)

private lemma Valid.rows (h : Valid S w τ R Δ Ω D) :
    let rows := result D τ Δ Ω
    (rows.map Prod.fst).Nodup ∧ (rows.map Prod.fst).toFinset = S ∧
      ∀ row ∈ rows, 0 < row.2 ∧ |row.2 - w row.1| < 2 * τ := by
  classical
  let L := (keys n).filter fun k => decide (keep D τ Δ Ω k)
  have hm (k : Key n) : k ∈ L ↔ keep D τ Δ Ω k := by simp [L, mem_keys]
  simp only [result, List.map_map, Function.comp_def]
  refine ⟨List.Nodup.map_on ?_ ((nodup_keys n).filter _), ?_, ?_⟩
  · intro k hk l hl he
    have h₁ := (hm k).mp hk
    have h₂ := (hm l).mp hl
    exact rank_inj (le_antisymm (h₁.2 l h₂.1 he.symm) (h₂.2 k h₁.1 he))
  · ext A
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (h.sound ((hm k).mp hk).1).1
    · intro hA
      obtain ⟨k, hk, hp⟩ := h.complete hA
      let T := (keys n).toFinset.filter fun l => accepts D τ Δ Ω l ∧ side D τ Δ Ω l = A
      have ht (l : Key n) : l ∈ T ↔ accepts D τ Δ Ω l ∧ side D τ Δ Ω l = A := by
        simp [T, mem_keys]
      obtain ⟨l, hl, hmin⟩ := T.exists_min_image rank
        ⟨k, (ht k).mpr ⟨hk, h.side_eq hk hp hA⟩⟩
      obtain ⟨ha, he⟩ := (ht l).mp hl
      exact ⟨l, (hm l).mpr ⟨ha, fun b hb he' =>
        hmin b ((ht b).mpr ⟨hb, he'.trans he⟩)⟩, he⟩
  · intro row hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact (h.sound ((hm k).mp hk).1).2

end

end WantedExt.Biology.CircularNetworkReconstructionWanted

end

namespace WantedExt.Biology.CircularNetworkReconstructionWanted.Stack

private abbrev Reg := Fin 5 → List ℝ
private abbrev Inst := Instruction 5

-- Keep polynomial bounds separate from executable instructions. Each loop carries
-- a bound on its iteration count, discharged by the execution proof.
private inductive Cost
  | const (k : ℕ)
  | size
  | add (p q : Cost)
  | mul (p q : Cost)

private def Cost.val (N : ℕ) : Cost → ℕ
  | .const k => k
  | .size => N
  | .add p q => p.val N + q.val N
  | .mul p q => p.val N * q.val N

private lemma Cost.bound (p : Cost) : ∃ k : ℕ, ∀ N, p.val N ≤ (N + 1 + 1) ^ k := by
  induction p with
  | const k =>
    refine ⟨k, fun N => le_trans (Nat.lt_two_pow_self (n := k)).le ?_⟩
    exact Nat.pow_le_pow_left (by omega) _
  | size => exact ⟨1, fun N => by simp [val]; omega⟩
  | mul p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, fun N => by rw [pow_add]; exact Nat.mul_le_mul (ha N) (hb N)⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun N => ?_⟩
    have h₁ : p.val N ≤ (N + 1 + 1) ^ (a + b) :=
      (ha N).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h₂ : q.val N ≤ (N + 1 + 1) ^ (a + b) :=
      (hb N).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [val, pow_succ]
    exact (Nat.add_le_add h₁ h₂).trans (by rw [← mul_two]; gcongr; omega)

private inductive Cmd
  | one (i : Inst)
  | seq (p q : Cmd)
  | cond (p q : Cmd)
  | loop (cost : Cost) (p : Cmd)

private def Cmd.cost : Cmd → Cost
  | .one _ => .const 1
  | .seq p q => .add p.cost q.cost
  | .cond p q => .add (.add p.cost q.cost) (.const 2)
  | .loop b p => .add (.mul b (.add p.cost (.const 2))) (.const 1)

private def Cmd.len : Cmd → ℕ
  | .one _ => 1
  | .seq p q => p.len + q.len
  | .cond p q => 1 + p.len + 1 + q.len
  | .loop _ p => 1 + p.len + 1

private def Cmd.code : Cmd → ℕ → List Inst
  | .one i, _ => [i]
  | .seq p q, j => p.code j ++ q.code (j + p.len)
  | .cond p q, j => [.branch 0 (j + 1) (j + 1 + p.len + 1)] ++ p.code (j + 1) ++
      [.jump (j + 1 + p.len + 1 + q.len)] ++ q.code (j + 1 + p.len + 1)
  | .loop _ p, j => [.branch 3 (j + 1 + p.len + 1) (j + 1)] ++ p.code (j + 1) ++ [.jump j]

private lemma Cmd.length (p : Cmd) (j : ℕ) : (p.code j).length = p.len := by
  induction p generalizing j <;> simp_all [Cmd.code, Cmd.len, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

private def Next (i : Inst) (s t : Reg) : Prop :=
  ∀ (l : List Inst) (j : ℕ), l[j]? = some i → step l ⟨j, s⟩ = ⟨j + 1, t⟩

private inductive Exec (N : ℕ) : Cmd → Reg → Reg → Prop
  | one {i s t} (h : Next i s t) : Exec N (.one i) s t
  | seq {p q s t u} (h : Exec N p s t) (g : Exec N q t u) : Exec N (.seq p q) s u
  | left {p q s t} (hs : (s 0).headD 0 ≤ 0) (h : Exec N p s t) : Exec N (.cond p q) s t
  | right {p q s t} (hs : ¬ (s 0).headD 0 ≤ 0) (h : Exec N q s t) : Exec N (.cond p q) s t
  | loop {p b} (f : ℕ → Reg) (k : ℕ) (hk : k ≤ Cost.val N b)
      (hz : (f 0 3).headD 0 ≤ 0)
      (hs : ∀ j < k, ¬ (f (j + 1) 3).headD 0 ≤ 0)
      (h : ∀ j < k, Exec N p (f (j + 1)) (f j)) : Exec N (.loop b p) (f k) (f 0)

private def Run (l : List Inst) (a b : ℕ) (s t : Reg) (k : ℕ) : Prop :=
  ∃ i ≤ k, (step l)^[i] ⟨a, s⟩ = ⟨b, t⟩

private lemma Run.trans {l : List Inst} {a b c i j : ℕ} {s t u : Reg}
    (h : Run l a b s t i) (g : Run l b c t u j) : Run l a c s u (i + j) := by
  obtain ⟨i', hi, he⟩ := h
  obtain ⟨j', hj, hg⟩ := g
  exact ⟨j' + i', by omega, by rw [Function.iterate_add_apply, he, hg]⟩

private lemma Run.weaken {l : List Inst} {a b i j : ℕ} {s t : Reg}
    (h : Run l a b s t i) (hle : i ≤ j) : Run l a b s t j := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k, hk.trans hle, he⟩

private lemma fetch (l r : List Inst) (i : Inst) :
    (l ++ [i] ++ r)[l.length]? = some i := by simp

private lemma jump (l r : List Inst) (j : ℕ) (s : Reg) :
    Run (l ++ [.jump j] ++ r) l.length j s s 1 := by
  refine ⟨1, le_rfl, ?_⟩
  simp only [Function.iterate_one, step, fetch]

private lemma branch (l r : List Inst) (x : Fin 5) (i j : ℕ) (s : Reg) :
    Run (l ++ [.branch x i j] ++ r) l.length (if (s x).headD 0 ≤ 0 then i else j) s s 1 := by
  refine ⟨1, le_rfl, ?_⟩
  simp only [Function.iterate_one, step, fetch]

private lemma Exec.compile {N : ℕ} {p : Cmd} {s t : Reg} (h : Exec N p s t)
    (l r : List Inst) :
    Run (l ++ p.code l.length ++ r) l.length (l.length + p.len) s t (p.cost.val N) := by
  induction h generalizing l r with
  | one h => exact ⟨1, le_rfl, h _ _ (fetch _ _ _)⟩
  | @seq p q s t u _ _ ih ig =>
    have h₁ := ih l (q.code (l.length + p.len) ++ r)
    have h₂ := ig (l ++ p.code l.length) r
    simp only [List.length_append, Cmd.length, List.append_assoc] at h₁ h₂
    simpa only [Cmd.code, Cmd.cost, Cmd.len, Cost.val, Nat.add_assoc, List.append_assoc]
      using h₁.trans h₂
  | @left p q s t hs _ ih =>
    let b : Inst := .branch 0 (l.length + 1) (l.length + 1 + p.len + 1)
    let j := l.length + 1 + p.len + 1
    let z : Inst := .jump (j + q.len)
    have h₁ := branch l (p.code (l.length + 1) ++ [z] ++ q.code j ++ r) 0
      (l.length + 1) j s
    rw [ite_eq_left hs] at h₁
    have h₂ := ih (l ++ [b]) ([z] ++ q.code j ++ r)
    have h₃ := jump (l ++ [b] ++ p.code (l.length + 1)) (q.code j ++ r) (j + q.len) t
    simp only [List.length_append, List.length_cons, List.length_nil, Cmd.length,
      List.append_assoc, b, z, j, Nat.add_assoc, Nat.zero_add] at h₁ h₂ h₃
    simp only [Cmd.code, Cmd.cost, Cmd.len, Cost.val, List.append_assoc, Nat.add_assoc]
    convert ((h₁.trans h₂).trans h₃).weaken (j := p.cost.val N + q.cost.val N + 2)
      (by omega) using 1
  | @right p q s t hs _ ih =>
    let j := l.length + 1 + p.len + 1
    let b : Inst := .branch 0 (l.length + 1) j
    let z : Inst := .jump (j + q.len)
    have h₁ := branch l (p.code (l.length + 1) ++ [z] ++ q.code j ++ r) 0
      (l.length + 1) j s
    rw [ite_eq_right hs] at h₁
    have h₂ := ih (l ++ [b] ++ p.code (l.length + 1) ++ [z]) r
    simp only [List.length_append, List.length_cons, List.length_nil, Cmd.length,
      List.append_assoc, b, z, j, Nat.add_assoc, Nat.zero_add] at h₁ h₂
    simp only [Cmd.code, Cmd.cost, Cmd.len, Cost.val, List.append_assoc, Nat.add_assoc]
    convert (h₁.trans h₂).weaken (j := p.cost.val N + q.cost.val N + 2) (by omega)
      using 1
  | @loop p b f k hk hz hs _ ih =>
    let j := l.length + 1 + p.len + 1
    let i : Inst := .branch 3 j (l.length + 1)
    let L := l ++ [i] ++ p.code (l.length + 1) ++ [.jump l.length] ++ r
    have hl (m : ℕ) (hm : m ≤ k) :
        Run L l.length j (f m) (f 0) (m * (p.cost.val N + 2) + 1) := by
      induction m with
      | zero =>
        have hh := branch l (p.code (l.length + 1) ++ [.jump l.length] ++ r) 3 j
          (l.length + 1) (f 0)
        rw [ite_eq_left hz] at hh
        simpa only [L, i, List.append_assoc, zero_mul, zero_add] using hh
      | succ m im =>
        have h₁ := branch l (p.code (l.length + 1) ++ [.jump l.length] ++ r) 3 j
          (l.length + 1) (f (m + 1))
        rw [ite_eq_right (hs m hm)] at h₁
        have h₂ := ih m hm (l ++ [i]) ([.jump l.length] ++ r)
        have h₃ := jump (l ++ [i] ++ p.code (l.length + 1)) r l.length (f m)
        have h₄ := im (by omega)
        simp only [L, i, List.length_append, List.length_cons, List.length_nil, Cmd.length,
          List.append_assoc, Nat.add_assoc] at h₁ h₂ h₃ h₄ ⊢
        exact (((h₁.trans h₂).trans h₃).trans h₄).weaken (by rw [Nat.succ_mul]; omega)
    have hh := (hl k le_rfl).weaken (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 1)
    simpa only [L, j, i, Cmd.code, Cmd.len, Cmd.cost, Cost.val, List.append_assoc, Nat.add_assoc]
      using hh

-- The four working stacks hold values, memory, temporary storage and loop counters.
-- The fifth stack keeps the input size available under nested loops.
private abbrev L := List ℝ
private noncomputable def st (N : ℕ) (a b c d : L) : Reg := ![a, b, c, d, [↑N]]

variable {N : ℕ} {a b c d : L} {x y : ℝ}

private lemma push (q : ℚ) : Exec N (.one (.push 0 q))
    (st N a b c d) (st N (↑q :: a) b c d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma arith (op : BSS.Arithmetic) : Exec N (.one (.arithmetic 0 op))
    (st N (y :: x :: a) b c d) (st N (arithmeticValue op x y :: a) b c d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma dec : Exec N (.one (.push 3 1))
    (st N a b c d) (st N a b c ((↑(1 : ℚ)) :: d)) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma sub3 : Exec N (.one (.arithmetic 3 .sub))
    (st N a b c (y :: x :: d)) (st N a b c ((x - y) :: d)) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma copy10 : Exec N (.one (.copy 1 0))
    (st N a (x :: b) c d) (st N (x :: a) (x :: b) c d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma copy21 : Exec N (.one (.copy 2 1))
    (st N a b (x :: c) d) (st N a (x :: b) (x :: c) d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma copy12 : Exec N (.one (.copy 1 2))
    (st N a (x :: b) c d) (st N a (x :: b) (x :: c) d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma copy02 : Exec N (.one (.copy 0 2))
    (st N (x :: a) b c d) (st N (x :: a) b (x :: c) d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma copy03 : Exec N (.one (.copy 0 3))
    (st N (x :: a) b c d) (st N (x :: a) b c (x :: d)) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma copy43 : Exec N (.one (.copy 4 3))
    (st N a b c d) (st N a b c (↑N :: d)) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma copy40 : Exec N (.one (.copy 4 0))
    (st N a b c d) (st N (↑N :: a) b c d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma copy31 : Exec N (.one (.copy 3 1))
    (st N a b c (x :: d)) (st N a (x :: b) c (x :: d)) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma drop0 : Exec N (.one (.drop 0))
    (st N (x :: a) b c d) (st N a b c d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma drop1 : Exec N (.one (.drop 1))
    (st N a (x :: b) c d) (st N a b c d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma drop2 : Exec N (.one (.drop 2))
    (st N a b (x :: c) d) (st N a b c d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma drop3 : Exec N (.one (.drop 3))
    (st N a b c (x :: d)) (st N a b c d) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private def down : Cmd := .seq (.one (.push 3 1)) (.one (.arithmetic 3 .sub))

private lemma decrement (j : ℕ) : Exec N down
    (st N a b c (↑(j + 1) :: d)) (st N a b c (↑j :: d)) := by
  have h := (dec (N := N) (a := a) (b := b) (c := c) (d := ↑(j + 1) :: d)).seq sub3
  simpa [down] using h

private def Trace (N : ℕ) (p : Cmd) (k : ℕ) (s t : Reg) : Prop :=
  ∃ f : ℕ → Reg, f k = s ∧ f 0 = t ∧ ∀ j < k,
    ¬ (f (j + 1) 3).headD 0 ≤ 0 ∧ Exec N p (f (j + 1)) (f j)

variable {p : Cmd} {k : ℕ} {s t u : Reg}

private lemma doneTrace : Trace N p 0 s s := ⟨fun _ => s, rfl, rfl, by simp⟩

private lemma Trace.cons (h : Trace N p k t u) (he : Exec N p s t)
    (hs : ¬ (s 3).headD 0 ≤ 0) : Trace N p (k + 1) s u := by
  obtain ⟨f, rfl, rfl, hf⟩ := h
  refine ⟨Function.update f (k + 1) s, by simp, by simp, fun j hj => ?_⟩
  by_cases hj' : j = k
  · subst j
    simpa using And.intro hs he
  · simpa [Function.update_of_ne (show j + 1 ≠ k + 1 by omega),
      Function.update_of_ne (show j ≠ k + 1 by omega)] using hf j (by omega)

private def cycle (bound : Cost) (p : Cmd) := Cmd.seq (.loop bound p) (.one (.drop 3))

private lemma Trace.run {bound : Cost} (h : Trace N p k s (st N a b c (0 :: d)))
    (hk : k ≤ bound.val N) : Exec N (cycle bound p) s (st N a b c d) := by
  obtain ⟨f, rfl, ht, hf⟩ := h
  have h' := Exec.loop (p := p) f k hk (by rw [ht]; exact le_rfl)
    (fun i hi => (hf i hi).1) (fun i hi => (hf i hi).2)
  rw [ht] at h'
  exact h'.seq drop3

private lemma positive (j : ℕ) : ¬ ((st N a b c (↑(j + 1) :: d)) 3).headD 0 ≤ 0 := by
  change ¬ (↑(j + 1) : ℝ) ≤ 0
  simp only [Nat.cast_add, Nat.cast_one, not_le]; positivity

private def move02 (b : Cost) : Cmd :=
  cycle b (.seq (.seq (.one (.copy 0 2)) (.one (.drop 0))) down)

private lemma move02_exec {bnd : Cost} (l : L) (h : l.length ≤ bnd.val N) :
    Exec N (move02 bnd) (st N (l ++ a) b c (↑l.length :: d))
      (st N a b (l.reverse ++ c) d) := by
  refine Trace.run (k := l.length) ?_ h
  clear h
  induction l generalizing c with
  | nil => simp only [List.length_nil, Nat.cast_zero, List.reverse_nil, List.nil_append]
           exact doneTrace
  | cons x l ih =>
    simp only [List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    exact (ih (c := x :: c)).cons
      ((copy02.seq drop0).seq (decrement _)) (positive _)

private def move12 (b : Cost) : Cmd :=
  cycle b (.seq (.seq (.one (.copy 1 2)) (.one (.drop 1))) down)

private lemma move12_exec {bnd : Cost} (l : L) (h : l.length ≤ bnd.val N) :
    Exec N (move12 bnd) (st N a (l ++ b) c (↑l.length :: d))
      (st N a b (l.reverse ++ c) d) := by
  refine Trace.run (k := l.length) ?_ h
  clear h
  induction l generalizing c with
  | nil => simp only [List.length_nil, Nat.cast_zero, List.reverse_nil, List.nil_append]
           exact doneTrace
  | cons x l ih =>
    simp only [List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    exact (ih (c := x :: c)).cons
      ((copy12.seq drop1).seq (decrement _)) (positive _)

private def move21 (b : Cost) : Cmd :=
  cycle b (.seq (.seq (.one (.copy 2 1)) (.one (.drop 2))) down)

private lemma move21_exec {bnd : Cost} (l : L) (h : l.length ≤ bnd.val N) :
    Exec N (move21 bnd) (st N a b (l ++ c) (↑l.length :: d))
      (st N a (l.reverse ++ b) c d) := by
  refine Trace.run (k := l.length) ?_ h
  clear h
  induction l generalizing b with
  | nil => simp only [List.length_nil, Nat.cast_zero, List.reverse_nil, List.nil_append]
           exact doneTrace
  | cons x l ih =>
    simp only [List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    exact (ih (b := x :: b)).cons
      ((copy21.seq drop2).seq (decrement _)) (positive _)

private def erase (b : Cost) : Cmd :=
  cycle b (.seq (.one (.drop 1)) down)

private lemma erase_exec {bnd : Cost} (l : L) (h : l.length ≤ bnd.val N) :
    Exec N (erase bnd) (st N a (l ++ b) c (↑l.length :: d))
      (st N a b c d) := by
  refine Trace.run (k := l.length) ?_ h
  clear h
  induction l generalizing c with
  | nil => simp only [List.length_nil, Nat.cast_zero, List.nil_append]
           exact doneTrace
  | cons x l ih =>
    simp only [List.cons_append, List.length_cons]
    exact (ih (c := c)).cons
      (drop1.seq (decrement _)) (positive _)

private structure Ctx where
  α : Type
  n : α → ℕ
  mem : α → L

variable {Γ : Ctx}

private abbrev Size (Γ : Ctx) (i : Γ.α) := Γ.n i + 1
private abbrev Tax (Γ : Ctx) (i : Γ.α) := Fin (Size Γ i)

-- One command must work for every input in the context and preserve arbitrary stack
-- tails. Scalar expressions and predicates are special cases emitting one value.
private def G (Γ : Ctx) (f : Γ.α → L) : Prop :=
  ∃ p : Cmd, ∀ i a c d, Exec (Size Γ i) p (st (Size Γ i) a (Γ.mem i) c d)
    (st (Size Γ i) (f i ++ a) (Γ.mem i) c d)

private def E (Γ : Ctx) (f : Γ.α → ℝ) := G Γ fun i => [f i]

open scoped Classical in
private noncomputable def bit (P : Prop) : ℝ := if P then 1 else 0

private def B (Γ : Ctx) (P : Γ.α → Prop) := E Γ fun i => bit (P i)

variable {f g : Γ.α → ℝ} {P Q : Γ.α → Prop} {l r : Γ.α → L}

private lemma G.append (hl : G Γ l) (hr : G Γ r) : G Γ (fun i => l i ++ r i) := by
  obtain ⟨p, hp⟩ := hl
  obtain ⟨q, hq⟩ := hr
  exact ⟨.seq q p, fun i a c d => by
    rw [List.append_assoc]
    exact (hq i a c d).seq (hp i _ c d)⟩

private lemma G.nil (Γ : Ctx) : G Γ fun _ => [] :=
  ⟨_, fun _ _ _ _ => (push 0).seq drop0⟩

private lemma E.const (Γ : Ctx) (q : ℚ) : E Γ (fun _ => ↑q) :=
  ⟨_, fun _ _ _ _ => push q⟩

private lemma E.size (Γ : Ctx) : E Γ (fun i => ↑(Size Γ i)) :=
  ⟨_, fun _ _ _ _ => copy40⟩

private lemma E.op (hf : E Γ f) (hg : E Γ g) (o : BSS.Arithmetic) :
    E Γ (fun i => arithmeticValue o (f i) (g i)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨.seq (.seq p q) (.one (.arithmetic 0 o)), fun i a c d =>
    ((hp i a c d).seq (hq i _ c d)).seq (arith o)⟩

private lemma E.add (hf : E Γ f) (hg : E Γ g) : E Γ (fun i => f i + g i) :=
  hf.op hg .add

private lemma E.sub (hf : E Γ f) (hg : E Γ g) : E Γ (fun i => f i - g i) :=
  hf.op hg .sub

private lemma E.mul (hf : E Γ f) (hg : E Γ g) : E Γ (fun i => f i * g i) :=
  hf.op hg .mul

private lemma E.div (hf : E Γ f) (hg : E Γ g) : E Γ (fun i => f i / g i) :=
  hf.op hg .div

private lemma E.branchOn (hf : E Γ f) (hl : G Γ l) (hr : G Γ r) :
    G Γ (fun i => if f i ≤ 0 then l i else r i) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hl
  obtain ⟨z, hz⟩ := hr
  refine ⟨.seq p (.cond (.seq (.one (.drop 0)) q) (.seq (.one (.drop 0)) z)),
    fun i a c d => (hp i a c d).seq ?_⟩
  dsimp only
  split
  · rename_i h
    exact .left h (drop0.seq (hq i a c d))
  · rename_i h
    exact .right h (drop0.seq (hz i a c d))

private lemma ite_list (p : Prop) [Decidable p] (x y : ℝ) :
    (if p then [x] else [y]) = [if p then x else y] := by split <;> rfl

private lemma E.le (hf : E Γ f) (hg : E Γ g) : B Γ (fun i => f i ≤ g i) := by
  simpa [B, E, bit, sub_nonpos, ite_list] using
    (hf.sub hg).branchOn (E.const Γ 1) (E.const Γ 0)

private lemma B.select (h : B Γ P) (hl : G Γ l) (hr : G Γ r) [∀ i, Decidable (P i)] :
    G Γ (fun i => if P i then l i else r i) := by
  have he : E Γ (fun i => bit (P i)) := h
  convert he.branchOn hr hl using 1
  funext i
  by_cases hi : P i <;> simp [hi, bit]

private lemma B.neg (h : B Γ P) : B Γ (fun i => ¬ P i) := by
  classical
  unfold B E
  convert h.select (E.const Γ 0) (E.const Γ 1) using 1
  funext i
  by_cases hi : P i <;> simp [hi, bit]

private lemma B.and (h : B Γ P) (g : B Γ Q) : B Γ (fun i => P i ∧ Q i) := by
  classical
  unfold B E
  convert h.select g (E.const Γ 0) using 1
  funext i
  by_cases hi : P i <;> simp [hi, bit]

private lemma B.imp (h : B Γ P) (g : B Γ Q) : B Γ (fun i => P i → Q i) := by
  simpa only [not_and, not_not] using (h.and g.neg).neg

private lemma B.iff (h : B Γ P) (g : B Γ Q) : B Γ (fun i => P i ↔ Q i) := by
  simpa only [iff_iff_implies_and_implies] using (h.imp g).and (g.imp h)

private lemma E.lt (hf : E Γ f) (hg : E Γ g) : B Γ (fun i => f i < g i) := by
  simpa using (hg.le hf).neg

private lemma E.max (hf : E Γ f) (hg : E Γ g) : E Γ (fun i => max (f i) (g i)) := by
  simpa [E, max_def, ite_list] using (hf.le hg).select hg hf

-- Move a prefix of memory aside, execute the command and restore the prefix.
private def shield (m : Cost) (p : Cmd) :=
  Cmd.seq (.one (.copy 0 3)) (.seq (.one (.copy 0 3)) (.seq (.one (.drop 0))
    (.seq (move12 m) (.seq p (move21 m)))))

private lemma shield_exec {m : Cost} (v : L) (hv : v.length ≤ m.val N)
    (r : L) (hp : ∀ c d, Exec N p (st N a b c d) (st N (r ++ a) b c d)) :
    Exec N (shield m p) (st N (↑v.length :: a) (v ++ b) c d)
      (st N (r ++ a) (v ++ b) c d) := by
  refine copy03.seq (copy03.seq (drop0.seq ((move12_exec v hv).seq ((hp _ _).seq ?_))))
  have h := move21_exec (a := r ++ a) (b := b) (c := c) (d := d) (N := N)
    (bnd := m) v.reverse (by simpa)
  simpa only [List.reverse_reverse, List.length_reverse] using h

private lemma E.read {j : Γ.α → ℕ} (hj : E Γ fun i => ↑(j i))
    (m : Cost) (hm : ∀ i, j i ≤ m.val (Size Γ i))
    (h : ∀ i, ∃ v b : L, Γ.mem i = v ++ f i :: b ∧ v.length = j i) : E Γ f := by
  obtain ⟨p, hp⟩ := hj
  refine ⟨.seq p (shield m (.one (.copy 1 0))), fun i a c d => (hp i a c d).seq ?_⟩
  obtain ⟨v, b, he, hv⟩ := h i
  dsimp only
  rw [he, ← hv]
  exact shield_exec v (hv.symm ▸ hm i) [f i] fun _ _ => copy10

private lemma E.one (Γ : Ctx) : E Γ fun _ => 1 := by simpa using E.const Γ 1
private lemma E.zero (Γ : Ctx) : E Γ fun _ => 0 := by simpa using E.const Γ 0
private lemma E.two (Γ : Ctx) : E Γ fun _ => 2 := by simpa using E.const Γ 2

private def Ctx.bind (Γ : Ctx) : Ctx :=
  ⟨Σ i, Tax Γ i, fun z => Γ.n z.1, fun z => ↑z.2.val :: Γ.mem z.1⟩

private def Ctx.table (Γ : Ctx) : Ctx :=
  ⟨Σ i, Tax Γ i → ℝ, fun z => Γ.n z.1, fun z => List.ofFn z.2 ++ Γ.mem z.1⟩

private lemma E.up (h : E Γ f) : E Γ.bind (fun z => f z.1) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.seq (.one (.copy 1 2)) (.seq (.one (.drop 1))
    (.seq p (.seq (.one (.copy 2 1)) (.one (.drop 2))))), fun z a c d =>
      copy12.seq (drop1.seq ((hp z.1 a _ d).seq (copy21.seq drop2)))⟩

private lemma E.tab (h : E Γ f) : E Γ.table (fun z => f z.1) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨.seq (.one (.copy 4 0)) (shield .size p), fun z a c d => copy40.seq ?_⟩
  have hh := shield_exec (m := .size) (N := Size Γ z.1) (c := c) (d := d)
    (List.ofFn z.2) (by simp [Cost.val, Tax]) _ (hp z.1 a)
  rw [List.length_ofFn] at hh
  exact hh

private abbrev Idx (Γ : Ctx) := ∀ i, Tax Γ i
private def I (Γ : Ctx) (v : Idx Γ) := E Γ (fun i => ↑(v i).val)

variable {v u : Idx Γ}

private lemma I.up (h : I Γ v) : I Γ.bind (fun z => v z.1) := E.up h
private lemma I.tab (h : I Γ v) : I Γ.table (fun z => v z.1) := E.tab h
private lemma I.last (Γ : Ctx) : I Γ.bind (fun z => z.2) :=
  ⟨_, fun _ _ _ _ => copy10⟩

private lemma I.zero (Γ : Ctx) : I Γ (fun _ => 0) := by
  simpa [I] using E.zero Γ

-- Visit indices in descending order so that pushing each block produces ascending
-- order in the final list.
private lemma G.loop {F : ∀ i, Tax Γ i → L}
    (h : G Γ.bind (fun z => F z.1 z.2)) :
    G Γ fun i => (List.finRange (Size Γ i)).flatMap (F i) := by
  obtain ⟨p, hp⟩ := h
  let body := down.seq (.seq (.one (.copy 3 1)) (.seq p (.one (.drop 1))))
  refine ⟨.seq (.one (.copy 4 3)) (cycle .size body), fun i a c d => copy43.seq ?_⟩
  let N := Size Γ i
  let vals (j : ℕ) := ((List.finRange N).drop j).flatMap (F i) ++ a
  let states (j : ℕ) := st N (vals j) (Γ.mem i) c (↑j :: d)
  refine Trace.run (k := N) ⟨states, ?_, ?_, fun j hj => ⟨positive _, ?_⟩⟩ le_rfl
  · have hd : (List.finRange N).drop N = [] := List.drop_eq_nil_of_le (by simp)
    simp only [states, vals, hd, List.flatMap_nil, List.nil_append]; rfl
  · simp [states, vals, N]
  · have he : vals j = F i ⟨j, hj⟩ ++ vals (j + 1) := by
      unfold vals
      rw [List.drop_eq_getElem_cons (by simpa), List.getElem_finRange,
        List.flatMap_cons, List.append_assoc]
      rfl
    unfold states
    rw [he]
    exact (decrement j).seq (copy31.seq ((hp ⟨i, ⟨j, hj⟩⟩ _ c _).seq drop1))

private lemma flat_single {α β : Type} (l : List α) (f : α → β) :
    (l.flatMap fun x => [f x]) = l.map f := by
  induction l <;> simp_all

private lemma G.vector {F : ∀ i, Tax Γ i → ℝ}
    (h : E Γ.bind (fun z => F z.1 z.2)) : G Γ (fun i => List.ofFn (F i)) := by
  simpa only [flat_single, List.finRange, List.map_ofFn, Function.comp_def] using
    G.loop (F := fun i j => [F i j]) h

private def product : Cmd :=
  cycle .size (.seq (.one (.arithmetic 0 .mul)) down)

private lemma product_exec (l : L) (hl : l.length = N) :
    Exec N product (st N (x :: l ++ a) b c (↑N :: d)) (st N (l.prod * x :: a) b c d) := by
  refine Trace.run (k := l.length) ?_ (show l.length ≤ N from hl.le)
  rw [← show (↑l.length : ℝ) = ↑N by rw [hl]]
  clear hl
  induction l generalizing x with
  | nil =>
    simp only [List.prod_nil, one_mul, List.length_nil, Nat.cast_zero]
    exact doneTrace
  | cons y l ih =>
    rw [List.prod_cons, mul_comm y, mul_assoc]
    exact (ih (x := y * x)).cons ((arith .mul).seq (decrement _)) (positive _)

private lemma bits_prod {α : Type} (l : List α) (p : α → Prop) :
    (l.map fun x => bit (p x)).prod = bit (∀ x ∈ l, p x) := by
  induction l with
  | nil => simp [bit]
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.forall_mem_cons]
    unfold bit
    split_ifs <;> simp_all

private lemma B.all {F : ∀ i, Tax Γ i → Prop}
    (h : B Γ.bind (fun z => F z.1 z.2)) : B Γ fun i => ∀ x, F i x := by
  obtain ⟨p, hp⟩ := G.loop (F := fun i j => [bit (F i j)]) h
  refine ⟨.seq p (.seq (.one (.push 0 1)) (.seq (.one (.copy 4 3)) product)),
    fun i a c d => (hp i a c d).seq ((push 1).seq (copy43.seq ?_))⟩
  let l := List.finRange (Size Γ i)
  have hh := product_exec (a := a) (b := Γ.mem i) (c := c) (d := d) (x := 1)
    (N := Size Γ i) (l.map fun x => bit (F i x)) (by simp [l])
  simpa only [flat_single, bits_prod, l, List.mem_finRange, true_implies, mul_one,
    Rat.cast_one, List.cons_append, List.nil_append] using hh

private lemma B.some {F : ∀ i, Tax Γ i → Prop}
    (h : B Γ.bind (fun z => F z.1 z.2)) : B Γ fun i => ∃ x, F i x := by
  simpa only [not_forall, not_not] using (B.all (F := fun i x => ¬ F i x) h.neg).neg

-- Evaluate a command with a computed vector prepended to memory.
private def withVec (p : Cmd) : Cmd :=
  .seq (.one (.copy 4 3)) (.seq (move02 .size) (.seq (.one (.copy 4 3))
    (.seq (move21 .size) (.seq p (.seq (.one (.copy 4 3)) (erase .size))))))

private lemma withVec_exec (v : L) (hv : v.length = N) {r : L}
    (hp : Exec N p (st N a (v ++ b) c d) (st N (r ++ a) (v ++ b) c d)) :
    Exec N (withVec p) (st N (v ++ a) b c d) (st N (r ++ a) b c d) := by
  have h₁ := move02_exec (N := N) (a := a) (b := b) (c := c) (d := d)
    (bnd := .size) v hv.le
  have h₂ := move21_exec (N := N) (a := a) (b := b) (c := c) (d := d)
    (bnd := .size) v.reverse (by rw [List.length_reverse]; exact hv.le)
  have h₃ := erase_exec (N := N) (a := r ++ a) (b := b) (c := c) (d := d)
    (bnd := .size) v hv.le
  rw [List.reverse_reverse, List.length_reverse] at h₂
  rw [hv] at h₁ h₂ h₃
  exact copy43.seq (h₁.seq (copy43.seq (h₂.seq (hp.seq (copy43.seq h₃)))))

private abbrev Vec (Γ : Ctx) := ∀ i, Tax Γ i → ℝ

private lemma G.use {V : Vec Γ} {F : ∀ i, (Tax Γ i → ℝ) → L}
    (h : G Γ fun i => List.ofFn (V i)) (g : G Γ.table fun z => F z.1 z.2) :
    G Γ fun i => F i (V i) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨.seq p (withVec q), fun i a c d => (hp i a c d).seq
    (withVec_exec _ List.length_ofFn (hq ⟨i, V i⟩ a c d))⟩

private lemma G.iter {V : Vec Γ} {F : ∀ i, (Tax Γ i → ℝ) → Tax Γ i → ℝ}
    (h : G Γ fun i => List.ofFn (V i))
    (g : G Γ.table fun z => List.ofFn (F z.1 z.2)) :
    G Γ fun i => List.ofFn ((F i)^[Size Γ i] (V i)) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  refine ⟨.seq p (.seq (.one (.copy 4 3)) (cycle .size (.seq (withVec q) down))),
    fun i a c d => (hp i a c d).seq (copy43.seq ?_)⟩
  suffices ∀ j (v : Tax Γ i → ℝ), Trace (Size Γ i) (.seq (withVec q) down) j
      (st (Size Γ i) (List.ofFn v ++ a) (Γ.mem i) c (↑j :: d))
      (st (Size Γ i) (List.ofFn ((F i)^[j] v) ++ a) (Γ.mem i) c (0 :: d)) from
    Trace.run (this _ _) le_rfl
  intro j
  induction j with
  | zero => intro v; rw [Nat.cast_zero]; exact doneTrace
  | succ j ih =>
    intro v
    rw [Function.iterate_succ_apply]
    exact (ih (F i v)).cons
      ((withVec_exec _ List.length_ofFn (hq ⟨i, v⟩ a c _)).seq (decrement _)) (positive _)

-- A block of memory at a computable, polynomially bounded offset.
private def Block (Γ : Ctx) (l : Γ.α → L) :=
  ∃ (v : Γ.α → L) (m : Cost), E Γ (fun i => ↑(v i).length) ∧
    (∀ i, (v i).length ≤ m.val (Size Γ i)) ∧
    ∀ i, ∃ t, Γ.mem i = v i ++ l i ++ t

private lemma Block.root (Γ : Ctx) : Block Γ Γ.mem :=
  ⟨fun _ => [], .const 0, by simpa using E.zero Γ, fun _ => le_rfl, fun _ => ⟨[], by simp⟩⟩

private lemma Block.up (h : Block Γ l) : Block Γ.bind (fun z => l z.1) := by
  obtain ⟨v, m, hv, hm, ht⟩ := h
  refine ⟨fun z => ↑z.2.val :: v z.1, .add m (.const 1), ?_,
    fun z => Nat.add_le_add_right (hm z.1) 1, fun z => ?_⟩
  · simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hv.up.add (E.one _)
  · obtain ⟨t, he⟩ := ht z.1
    exact ⟨t, congrArg (List.cons _) he⟩

private lemma Block.tab (h : Block Γ l) : Block Γ.table (fun z => l z.1) := by
  obtain ⟨v, m, hv, hm, ht⟩ := h
  refine ⟨fun z => List.ofFn z.2 ++ v z.1, .add .size m, ?_, fun z => ?_, fun z => ?_⟩
  · simpa only [List.length_append, List.length_ofFn, Nat.cast_add] using
    (E.size Γ).tab.add hv.tab
  · rw [List.length_append, List.length_ofFn]
    exact Nat.add_le_add_left (hm z.1) _
  · obtain ⟨t, he⟩ := ht z.1
    refine ⟨t, ?_⟩
    change List.ofFn z.2 ++ Γ.mem z.1 = _
    rw [he, List.append_assoc, List.append_assoc, List.append_assoc]

private lemma Block.sub {j : Γ.α → ℕ} (h : Block Γ l) (hj : E Γ fun i => ↑(j i))
    (b : Cost) (hb : ∀ i, j i ≤ b.val (Size Γ i))
    (he : ∀ i, ∃ u t, l i = u ++ r i ++ t ∧ u.length = j i) : Block Γ r := by
  obtain ⟨v, m, hv, hm, ht⟩ := h
  choose u w he hu using he
  refine ⟨fun i => v i ++ u i, .add m b, ?_, fun i => ?_, fun i => ?_⟩
  · simpa only [List.length_append, hu, Nat.cast_add] using hv.add hj
  · rw [List.length_append, hu]
    exact Nat.add_le_add (hm i) (hb i)
  · obtain ⟨t, h⟩ := ht i
    exact ⟨w i ++ t, by simp only [h, he, List.append_assoc]⟩

private lemma Block.head (h : Block Γ l) (he : ∀ i, ∃ t, l i = f i :: t) : E Γ f := by
  obtain ⟨v, m, hv, hm, ht⟩ := h
  refine E.read hv m hm fun i => ?_
  obtain ⟨t, h⟩ := ht i
  obtain ⟨u, hu⟩ := he i
  exact ⟨v i, u ++ t, by rw [h, hu, List.append_assoc, List.cons_append], rfl⟩

private lemma Block.tail (h : Block Γ l) (hh : ∀ i, l i ≠ []) :
    Block Γ (fun i => (l i).tail) := by
  refine h.sub (j := fun _ => 1) (by simpa using E.one Γ) (.const 1)
      (fun _ => le_rfl) fun i => ?_
  cases he : l i with
  | nil => exact (hh i he).elim
  | cons x l => exact ⟨[x], [], by simp, rfl⟩

private lemma chunk {n m : ℕ} (f : Fin n → L) (hl : ∀ j, (f j).length = m)
    (x : Fin n) : ∃ u t, (List.ofFn f).flatten = u ++ f x ++ t ∧ u.length = x.val * m := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) x
    · exact ⟨[], _, rfl, by simp⟩
    · obtain ⟨u, t, he, hu⟩ := ih (fun i => f i.succ) (fun i => hl i.succ) j
      exact ⟨f 0 ++ u, t, by rw [he]; simp only [List.append_assoc],
        by rw [List.length_append, hl, hu, Fin.val_succ, Nat.succ_mul, Nat.add_comm]⟩

private lemma Block.cell {F : ∀ i, Tax Γ i → L} (m : Γ.α → ℕ)
    (h : Block Γ fun i => (List.ofFn (F i)).flatten) (hl : ∀ i j, (F i j).length = m i)
    (he : E Γ fun i => ↑(m i)) (b : Cost) (hb : ∀ i, m i ≤ b.val (Size Γ i)) (x : I Γ v) :
    Block Γ (fun i => F i (v i)) :=
  h.sub (j := fun i => (v i).val * m i) (by simpa only [Nat.cast_mul] using E.mul x he)
    (.mul .size b) (fun i => Nat.mul_le_mul (v i).isLt.le (hb i)) (fun i => chunk _ (hl i) _)

private lemma Block.get {V : Vec Γ} (h : Block Γ fun i => List.ofFn (V i)) (x : I Γ v) :
    E Γ (fun i => V i (v i)) := by
  obtain ⟨t, m, ht, hm, he⟩ := h
  refine E.read (j := fun i => (t i).length + (v i).val)
    (by simpa only [Nat.cast_add] using ht.add x) (.add m .size)
    (fun i => Nat.add_le_add (hm i) (v i).isLt.le) fun i => ?_
  obtain ⟨b, hb⟩ := he i
  let l := List.ofFn (V i)
  have hi : (v i).val < l.length := by rw [List.length_ofFn]; exact (v i).isLt
  refine ⟨t i ++ l.take (v i).val, l.drop ((v i).val + 1) ++ b, ?_,
    by rw [List.length_append, List.length_take, min_eq_left hi.le]⟩
  have hh := List.take_append_drop (v i).val l
  rw [List.drop_eq_getElem_cons hi] at hh
  have hv : l[(v i).val] = V i (v i) := by rw [List.getElem_ofFn]
  rw [hv] at hh
  rw [hb, List.append_assoc, List.append_assoc, ← List.cons_append, ← List.append_assoc
    (l.take _), hh]

private structure Data (n : ℕ) where
  τ : ℝ
  Δ : ℝ
  Ω : ℝ
  D : Fin (n + 1) → Fin (n + 1) → ENNReal

private noncomputable def Data.input {n : ℕ} (d : Data n) := encodeInput d.τ d.Δ d.Ω d.D

private abbrev DataAt (Γ : Ctx) := ∀ i, Data (Γ.n i)
private abbrev KeysAt (Γ : Ctx) := ∀ i, Key (Γ.n i)
private def Ready (Γ : Ctx) (A : DataAt Γ) := Block Γ (fun i => (A i).input)

variable {A : DataAt Γ} {K J : KeysAt Γ}

private lemma Ready.up (h : Ready Γ A) : Ready Γ.bind (fun z => A z.1) := Block.up h
private lemma Ready.tab (h : Ready Γ A) : Ready Γ.table (fun z => A z.1) := Block.tab h

private lemma Ready.params (h : Ready Γ A) :
    E Γ (fun i => (A i).τ) ∧ E Γ (fun i => (A i).Δ) ∧ E Γ (fun i => (A i).Ω) := by
  unfold Ready at h
  have ht := h.tail (fun i => List.cons_ne_nil _ _)
  have hd := ht.tail (fun i => List.cons_ne_nil _ _)
  have ho := hd.tail (fun i => List.cons_ne_nil _ _)
  exact ⟨ht.head (fun i => ⟨_, rfl⟩), hd.head (fun i => ⟨_, rfl⟩), ho.head (fun i => ⟨_, rfl⟩)⟩

private lemma row_length {n : ℕ} (f : Fin n → ENNReal) :
    (List.ofFn fun i => encodeEstimate (f i)).flatten.length = n * 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih (fun j => f j.succ),
      Nat.succ_mul, Nat.add_comm]
    rfl

private lemma Ready.entry (h : Ready Γ A) (x : I Γ v) (y : I Γ u) :
    Block Γ (fun i => encodeEstimate ((A i).D (v i) (u i))) := by
  unfold Ready at h
  have ht := h.tail (fun i => List.cons_ne_nil _ _)
  have hd := ht.tail (fun i => List.cons_ne_nil _ _)
  have ho := hd.tail (fun i => List.cons_ne_nil _ _)
  have hm := ho.tail (fun i => List.cons_ne_nil _ _)
  let F (i : Γ.α) (j : Tax Γ i) :=
    (List.ofFn fun k => encodeEstimate ((A i).D j k)).flatten
  have hr := Block.cell (F := F) (fun i => Size Γ i * 2) hm
    (fun i j => row_length ((A i).D j))
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using (E.size Γ).mul (E.two Γ))
    (.mul .size (.const 2)) (fun _ => le_rfl) x
  exact Block.cell (F := fun i j => encodeEstimate ((A i).D (v i) j)) (fun _ => 2) hr
    (fun _ _ => rfl) (by simpa using E.two Γ) (.const 2) (fun _ => le_rfl) y

private lemma Ready.val (h : Ready Γ A) (x : I Γ v) (y : I Γ u) :
    E Γ (fun i => ((A i).D (v i) (u i)).toReal) :=
  ((h.entry x y).tail (fun _ => List.cons_ne_nil _ _)).head (fun _ => ⟨_, rfl⟩)

private lemma Ready.fin (h : Ready Γ A) (x : I Γ v) (y : I Γ u) :
    B Γ (fun i => (A i).D (v i) (u i) ≠ ⊤) := by
  have he : B Γ (fun i => (A i).D (v i) (u i) = ⊤) :=
    (h.entry x y).head (fun i => ⟨[((A i).D (v i) (u i)).toReal], by simp [encodeEstimate, bit]⟩)
  exact he.neg

private lemma Ready.inLens (h : Ready Γ A) {z : Idx Γ} (x : I Γ v) (y : I Γ u) (w : I Γ z) :
    B Γ fun i => lens (A i).D (A i).τ (A i).Δ (A i).Ω (v i) (u i) (z i) := by
  obtain ⟨ht, hd, ho⟩ := h.params
  have h₃ : E Γ (fun _ => 3) := by simpa using E.const Γ 3
  have h₇ : E Γ (fun _ => 7) := by simpa using E.const Γ 7
  have h₈ : E Γ (fun _ => 8) := by simpa using E.const Γ 8
  exact (h.fin x w).and ((h.fin y w).and (((h.val x w).add (h.val y w)).le
    (((h₃.mul hd).add (h₇.mul ho)).add (h₈.mul ht))))

private lemma Ready.est (h : Ready Γ A) {a b c d : Idx Γ}
    (ha : I Γ a) (hb : I Γ b) (hc : I Γ c) (hd : I Γ d) :
    E Γ fun i => estimate (A i).D (a i) (b i) (c i) (d i) :=
  ((((h.val ha hc).add (h.val hb hd)).max ((h.val ha hd).add (h.val hb hc))).sub
    ((h.val ha hb).add (h.val hc hd))).div (E.two Γ)

private structure Known (Γ : Ctx) (K : KeysAt Γ) : Prop where
  x : I Γ fun i => (K i).x
  y : I Γ fun i => (K i).y
  a : I Γ fun i => (K i).a
  b : I Γ fun i => (K i).b
  c : I Γ fun i => (K i).c
  d : I Γ fun i => (K i).d

private lemma Known.up (k : Known Γ K) : Known Γ.bind fun z => K z.1 :=
  ⟨k.x.up, k.y.up, k.a.up, k.b.up, k.c.up, k.d.up⟩

private lemma Known.tab (k : Known Γ K) : Known Γ.table fun z => K z.1 :=
  ⟨k.x.tab, k.y.tab, k.a.tab, k.b.tab, k.c.tab, k.d.tab⟩

private lemma Ready.isYes (h : Ready Γ A) (k : Known Γ K) (x : I Γ v) :
    B Γ fun i => yes (A i).D (A i).τ (K i) (v i) :=
  ((E.two Γ).mul h.params.1).lt (h.est k.a x k.c k.d)

private lemma Ready.accept (h : Ready Γ A) (k : Known Γ K) :
    B Γ fun i => accepts (A i).D (A i).τ (A i).Δ (A i).Ω (K i) := by
  obtain ⟨ht, hd, ho⟩ := h.params
  have hxy := (h.fin k.x k.y).and ((h.val k.x k.y).le ((hd.add ho).add ht))
  have he := ((E.two Γ).mul ht).lt (h.est k.a k.b k.c k.d)
  have ht' := ((h.isYes k k.x).iff (h.isYes k k.y)).neg
  unfold accepts
  refine hxy.and ((h.inLens k.x k.y k.x).and ((h.inLens k.x k.y k.y).and
    ((h.inLens k.x k.y k.a).and ((h.inLens k.x k.y k.b).and
    ((h.inLens k.x k.y k.c).and ((h.inLens k.x k.y k.d).and (he.and (ht'.and ?_))))))))
  apply B.all
  have z := I.last Γ
  have g := h.up
  have r := k.up
  exact (g.inLens r.x r.y z).imp (((g.isYes r z).and
    (((E.two _).mul g.params.1).lt (g.est r.a r.b r.c z))).neg)

private lemma Ready.free (h : Ready Γ A) (k : Known Γ K) (x : I Γ v) (y : I Γ u) :
    B Γ fun i => freeEdge (A i).D (A i).τ (A i).Δ (A i).Ω (K i) (v i) (u i) := by
  obtain ⟨ht, hd, ho⟩ := h.params
  exact ((h.fin x y).and ((h.val x y).le ((hd.add ((E.two Γ).mul ho)).add ht))).and
    (((h.inLens k.x k.y x).and (h.inLens k.x k.y y)).neg)

private lemma B.or (h : B Γ P) (g : B Γ Q) : B Γ (fun i => P i ∨ Q i) := by
  simpa only [not_and, not_not, imp_iff_not_or] using (h.neg.and g.neg).neg

section
variable {m : ℕ} (r : Fin m → Fin m → Prop) (p : Fin m → Prop)

private def grow (q : Fin m → Prop) (x : Fin m) : Prop :=
  q x ∨ ∃ y, q y ∧ r y x

-- Each round before stabilization adds at least one taxon to the reachable set.
private lemma stationary : grow r ((grow r)^[m] p) = (grow r)^[m] p := by
  classical
  let q (i : ℕ) := (grow r)^[i] p
  let f (i : ℕ) := Finset.univ.filter (q i)
  have eq (i : ℕ) : q (i + 1) = grow r (q i) := Function.iterate_succ_apply' _ _ _
  have sub (i : ℕ) : f i ⊆ f (i + 1) := by
    intro x hx
    simp only [f, Finset.mem_filter, eq, grow] at hx ⊢
    exact ⟨hx.1, Or.inl hx.2⟩
  have aux (i : ℕ) : grow r (q i) = q i ∨ i + 1 ≤ (f (i + 1)).card := by
    induction i with
    | zero =>
      by_cases h : f 0 = f 1
      · left
        rw [← eq]
        funext x
        simpa [f] using congrArg (fun s => x ∈ s) h.symm
      · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
          (Finset.card_lt_card (ssubset_of_subset_of_ne (sub 0) h))))
    | succ i ih =>
      rcases ih with ih | ih
      · left
        rw [eq i, ih, ih]
      by_cases h : f (i + 1) = f (i + 1 + 1)
      · left
        rw [← eq]
        funext x
        simpa [f] using congrArg (fun s => x ∈ s) h.symm
      · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt ih
          (Finset.card_lt_card (ssubset_of_subset_of_ne (sub _) h))))
  rcases aux m with h | h
  · exact h
  · have hb := Finset.card_le_univ (f (m + 1))
    simp only [Fintype.card_fin] at hb
    omega

private lemma propagated (x : Fin m) : (grow r)^[m] p x ↔
    ∃ z, p z ∧ Relation.ReflTransGen r z x := by
  constructor
  · suffices ∀ j y, (grow r)^[j] p y → ∃ z, p z ∧ Relation.ReflTransGen r z y from this m x
    intro j
    induction j with
    | zero => exact fun y hy => ⟨y, hy, .refl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rintro y (hy | ⟨z, hz, hr⟩)
      · exact ih y hy
      obtain ⟨w, hw, h⟩ := ih z hz
      exact ⟨w, hw, h.tail hr⟩
  · rintro ⟨z, hz, h⟩
    induction h with
    | refl =>
      suffices ∀ j, (grow r)^[j] p z from this m
      intro j
      induction j with
      | zero => exact hz
      | succ j ih => rw [Function.iterate_succ_apply']; exact Or.inl ih
    | tail _ h ih =>
      rw [← stationary r p]
      exact Or.inr ⟨_, ih, h⟩

private noncomputable def spread (w : Fin m → ℝ) (x : Fin m) : ℝ :=
  bit (0 < w x ∨ ∃ y, 0 < w y ∧ r y x)

private lemma spread_correct (x : Fin m) :
    (spread r)^[m] (fun y => bit (p y)) x =
      bit (∃ z, p z ∧ Relation.ReflTransGen r z x) := by
  have hb (P : Prop) : 0 < bit P ↔ P := by by_cases h : P <;> simp [bit, h]
  have aux (j : ℕ) : (spread r)^[j] (fun y => bit (p y)) =
      fun y => bit ((grow r)^[j] p y) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (grow r), ih]
      funext y
      simp only [spread, hb, grow]
  rw [aux]
  simp only [propagated]
end

private lemma Block.topVec (Γ : Ctx) : Block Γ.table (fun z => List.ofFn z.2) :=
  ⟨fun _ => [], .const 0, by simpa using E.zero Γ.table, fun _ => le_rfl,
    fun z => ⟨Γ.mem z.1, rfl⟩⟩

private lemma Ready.reach (h : Ready Γ A) (k : Known Γ K) (x : I Γ v) :
    B Γ fun i => label (A i).D (A i).τ (A i).Δ (A i).Ω (K i) (v i) := by
  let r (i : Γ.α) := freeEdge (A i).D (A i).τ (A i).Δ (A i).Ω (K i)
  let p (i : Γ.α) (y : Tax Γ i) :=
    lens (A i).D (A i).τ (A i).Δ (A i).Ω (K i).x (K i).y y ∧ yes (A i).D (A i).τ (K i) y
  let V (i : Γ.α) (y : Tax Γ i) := bit (p i y)
  have init : G Γ fun i => List.ofFn (V i) :=
    G.vector (F := V) ((h.up.inLens k.up.x k.up.y (I.last Γ)).and (h.up.isYes k.up (I.last Γ)))
  have update : G Γ.table fun z => List.ofFn (spread (r z.1) z.2) := by
    apply G.vector
    unfold spread
    apply B.or
    · exact (E.zero _).lt ((Block.topVec Γ).up.get (I.last _))
    apply B.some
    exact ((E.zero _).lt ((Block.topVec Γ).up.up.get (I.last _))).and
      (h.tab.up.up.free k.tab.up.up (I.last _) (I.last Γ.table).up)
  have out := G.iter (V := V) (F := fun i => spread (r i)) init update
  have get := G.use (V := fun i => (spread (r i))^[Size Γ i] (V i))
    (F := fun i w => [w (v i)]) out ((Block.topVec Γ).get x.tab)
  simpa only [B, E, label, V, spread_correct, p, r, and_assoc] using get

private lemma Ready.member (h : Ready Γ A) (k : Known Γ K) (x : I Γ v) :
    B Γ fun i => v i ∈ side (A i).D (A i).τ (A i).Δ (A i).Ω (K i) := by
  simpa only [side, Finset.mem_filter, Finset.mem_univ, true_and] using
    ((h.reach k (I.zero Γ)).iff (h.reach k x)).neg

private lemma Ready.same (h : Ready Γ A) (k : Known Γ K) (j : Known Γ J) :
    B Γ fun i =>
      side (A i).D (A i).τ (A i).Δ (A i).Ω (K i) =
        side (A i).D (A i).τ (A i).Δ (A i).Ω (J i) := by
  simp only [Finset.ext_iff]
  apply B.all
  exact (h.up.member k.up (I.last _)).iff (h.up.member j.up (I.last _))

private lemma I.digitVal {f : Γ.α → ℕ} (x : I Γ v) (e : E Γ fun i => ↑(f i)) :
    E Γ fun i => ↑(digit (v i) (f i)) := by
  simp only [digit, Nat.cast_add, Nat.cast_mul]
  simpa only [Size, Nat.cast_add] using E.add x ((E.size Γ).mul e)

private lemma Known.number (k : Known Γ K) : E Γ fun i => ↑(rank (K i)) :=
  k.x.digitVal (k.y.digitVal (k.a.digitVal (k.b.digitVal (k.c.digitVal k.d))))

private abbrev Ctx.six (Γ : Ctx) := Γ.bind.bind.bind.bind.bind.bind
private def Ctx.base (Γ : Ctx) (z : Γ.six.α) : Γ.α := z.1.1.1.1.1.1
private def Ctx.key (Γ : Ctx) : KeysAt Γ.six :=
  fun z => ⟨z.1.1.1.1.1.2, z.1.1.1.1.2, z.1.1.1.2, z.1.1.2, z.1.2, z.2⟩

private lemma Known.key (Γ : Ctx) : Known Γ.six Γ.key :=
  ⟨(I.last Γ).up.up.up.up.up, (I.last Γ.bind).up.up.up.up,
    (I.last Γ.bind.bind).up.up.up, (I.last Γ.bind.bind.bind).up.up,
    (I.last Γ.bind.bind.bind.bind).up, I.last _⟩

private lemma B.allKeys {F : ∀ i, Key (Γ.n i) → Prop}
    (h : B Γ.six (fun z => F (Γ.base z) (Γ.key z))) : B Γ fun i => ∀ k, F i k := by
  have he (i : Γ.α) : (∀ k, F i k) ↔ ∀ x y a b c d, F i ⟨x, y, a, b, c, d⟩ :=
    ⟨fun g _ _ _ _ _ _ => g _, fun g k => g k.x k.y k.a k.b k.c k.d⟩
  simp only [he]
  iterate 6 apply B.all
  exact h

private lemma Ready.chosen (h : Ready Γ A) (k : Known Γ K) :
    B Γ fun i => keep (A i).D (A i).τ (A i).Δ (A i).Ω (K i) := by
  unfold keep
  refine (h.accept k).and ?_
  apply B.allKeys
  have g := h.up.up.up.up.up.up
  have j := Known.key Γ
  have t := k.up.up.up.up.up.up
  refine (g.accept j).imp ((g.same j t).imp ?_)
  simpa only [Nat.cast_le, Ctx.base] using! t.number.le j.number

private lemma G.keysLoop {F : ∀ i, Key (Γ.n i) → L}
    (h : G Γ.six (fun z => F (Γ.base z) (Γ.key z))) :
    G Γ fun i => (keys (Γ.n i)).flatMap (F i) := by
  simp only [keys, List.flatMap_assoc, List.flatMap_map]
  iterate 6 apply G.loop
  exact h

open scoped Classical in
private noncomputable def row {n : ℕ} (d : Data n) (k : Key n) : L :=
  if keep d.D d.τ d.Δ d.Ω k then
    estimate d.D k.a k.b k.c k.d :: List.ofFn fun x =>
      bit (x ∈ side d.D d.τ d.Δ d.Ω k)
  else []

private lemma Ready.rowCode (h : Ready Γ A) (k : Known Γ K) :
    G Γ fun i => row (A i) (K i) := by
  classical
  unfold row
  apply (h.chosen k).select _ (G.nil _)
  have hvec := G.vector
    (F := fun i x => bit (x ∈ side (A i).D (A i).τ (A i).Δ (A i).Ω (K i)))
    (h.up.member k.up (I.last Γ))
  exact G.append (h.est k.a k.b k.c k.d) hvec

private lemma rows_flat {n : ℕ} (d : Data n) :
    encodeOutput (result d.D d.τ d.Δ d.Ω) = (keys n).flatMap (row d) := by
  classical
  unfold encodeOutput result
  generalize keys n = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    by_cases hk : keep d.D d.τ d.Δ d.Ω k
    · simp only [List.filter_cons, decide_eq_true_iff, hk, ↓reduceIte, List.map_cons,
        List.flatten_cons, List.flatMap_cons, ih, row, bit]
      congr 3
      funext x
      split <;> simp_all
    · simp only [List.filter_cons, decide_eq_true_iff, hk, ↓reduceIte, ih,
        List.flatMap_cons, row, List.nil_append]

private lemma Ready.program (h : Ready Γ A) :
    G Γ fun i => encodeOutput (result (A i).D (A i).τ (A i).Δ (A i).Ω) := by
  simp only [rows_flat]
  exact G.keysLoop (F := fun i => row (A i))
    (h.up.up.up.up.up.up.rowCode (Known.key Γ))

private noncomputable def initial : Ctx :=
  ⟨Σ n, Data n, Sigma.fst, fun z => z.2.input⟩

private lemma setup {n : ℕ} (d : Data n) :
    Exec (n + 1) (.one (.copy 1 4)) (Function.update (fun _ => []) 1 d.input)
      (st (n + 1) [] d.input [] []) := by
  refine .one fun l j h => ?_
  simp only [step, h, Configuration.mk.injEq, true_and]
  funext i
  fin_cases i <;> rfl

private lemma machine :
    ∃ (code : List Inst) (C k : ℕ), ∀ n (d : Data n), ∃ t ≤ C * (n + 2) ^ k,
      (step code)^[t] ⟨0, Function.update (fun _ => []) 1 d.input⟩ =
        ⟨code.length - 1, st (n + 1) (encodeOutput (result d.D d.τ d.Δ d.Ω)) d.input [] []⟩ ∧
      code[code.length - 1]? = some .halt := by
  have ready : Ready initial (fun z => z.2) := Block.root initial
  obtain ⟨p, hp⟩ := ready.program
  let q := Cmd.seq (.one (.copy 1 4)) p
  obtain ⟨k, hk⟩ := q.cost.bound
  refine ⟨q.code 0 ++ [.halt], 2 ^ k, k, fun n d => ?_⟩
  have h := (setup d).seq (hp ⟨n, d⟩ [] [] [])
  have run := h.compile [] [.halt]
  change Run ([] ++ q.code 0 ++ [.halt]) 0 (0 + q.len) _ _ (q.cost.val (n + 1)) at run
  obtain ⟨t, ht, he⟩ := run
  refine ⟨t, ht.trans ((hk _).trans ?_), ?_, ?_⟩
  · rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  · simp only [List.nil_append, Nat.zero_add, List.append_nil] at he
    simp only [List.length_append, Cmd.length, List.length_cons, List.length_nil,
      Nat.add_sub_cancel]
    exact he
  · simp

end WantedExt.Biology.CircularNetworkReconstructionWanted.Stack

namespace WantedExt.Biology.CircularNetworkReconstructionWanted

open Stack

-- The named hypotheses in the universal quantifier are used in the proof.
set_option linter.unusedVariables false in
/-- A finite arithmetic-and-comparison program reconstructs every circular split network from
a distorted metric when `τ < ε / 4` and `R > 3Δ + 7Ω + (5/2)ε`. Its number of primitive steps
is bounded by one polynomial in the number of taxa, uniformly over networks and inputs.
The reconstructed splits are exact, distinct and canonically oriented; all weight estimates
are positive and differ from the true weights by strictly less than `2τ`.

As in the source, taxa are finite, distinct taxa are separated, the split family is nonempty,
and tolerance and radius are positive. Dissimilarities are symmetric with zero diagonal and
may take the value infinity. The supplied `Δ` and `Ω` are upper bounds: choosing `chordDepth S w`
and `maximumIncompatibility S w` gives the displayed theorem. Section 2 explicitly supplies
these parameters to the algorithm. Polynomial time uses exact scalar arithmetic and
comparisons, with each stack instruction charged; it is not a claim about real-number bit
encodings. The source's `O(n^8)` algorithm gives polynomial time in this stack model as well
by polynomial overhead for sequential data access.

Source: Sebastien Roch and Kun-Chieh Wang, "Circular Networks from Distorted Metrics" (2017),
Sections 1.1–1.2, Theorem 1, Algorithm 2, and Section 3 (correctness, exhaustivity and weight
estimates), https://doi.org/10.48550/arXiv.1707.05722.
Published in Lecture Notes in Computer Science (2018), 167–176,
https://doi.org/10.1007/978-3-319-89929-9_11. -/
public theorem circularNetwork_reconstruction :
  ∃ (m : ℕ) (input output : Fin m) (code : List (Instruction m)) (C k : ℕ),
    ∀ (n : ℕ) (S : Finset (Finset (Fin (n + 1)))) (w : Finset (Fin (n + 1)) → ℝ)
      (τ R Δ Ω : ℝ) (dhat : Fin (n + 1) → Fin (n + 1) → ENNReal)
      (hN : IsNetwork S w) (hCircular : IsCircular S) (hDistorted : IsDistorted S w τ R dhat)
      (hDepth : chordDepth S w ≤ Δ) (hIncompatibility : maximumIncompatibility S w ≤ Ω)
      (hTolerance : τ < minimumWeight S w / 4)
      (hRadius : R > 3 * Δ + 7 * Ω + (5 / 2 : ℝ) * minimumWeight S w),
      ∃ (t : ℕ) (rows : List (Finset (Fin (n + 1)) × ℝ)),
        t ≤ C * (n + 2) ^ k ∧
        let final := (step code)^[t]
          ⟨0, Function.update (fun _ => []) input (encodeInput τ Δ Ω dhat)⟩
        code[final.pc]? = some .halt ∧ final.stack output = encodeOutput rows ∧
        (rows.map Prod.fst).Nodup ∧ (rows.map Prod.fst).toFinset = S ∧
        ∀ row ∈ rows, 0 < row.2 ∧ |row.2 - w row.1| < 2 * τ
    := by
  obtain ⟨code, C, k, hcode⟩ := machine
  refine ⟨5, 1, 0, code, C, k, ?_⟩
  intro n S w τ R Δ Ω dhat hN hCircular hDistorted hDepth hIncompatibility hTolerance hRadius
  have h : Valid S w τ R Δ Ω dhat :=
    ⟨hN, hCircular, hDistorted, hDepth, hIncompatibility, hTolerance, hRadius⟩
  let d : Data n := ⟨τ, Δ, Ω, dhat⟩
  obtain ⟨t, ht, he, hh⟩ := hcode n d
  refine ⟨t, result dhat τ Δ Ω, ht, ?_⟩
  change (step code)^[t] ⟨0, Function.update (fun _ => []) 1 (encodeInput τ Δ Ω dhat)⟩ =
    _ at he
  rw [he]
  exact ⟨hh, rfl, h.rows⟩

end WantedExt.Biology.CircularNetworkReconstructionWanted
