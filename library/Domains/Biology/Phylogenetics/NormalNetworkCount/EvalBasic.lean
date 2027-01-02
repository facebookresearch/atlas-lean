/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.NormalNetworkCount.Coefficients
public import Domains.Biology.Phylogenetics.NormalNetworkCount.Decorated
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tools for evaluating the sum over placements

Computable versions of the block-graph reachability, of `forbidden` and of `BlockAcyclic`;
renaming marks by a permutation given as a list; and the recursion of `markedTreeEGF` in the
field of fractions of `ℚ⟦X⟧`, where the binary-tree series `b` satisfies `X (2 + b²) = 2 b`.

## Main definitions

* `Eval.markIdx`, `Eval.permOfList`, `Eval.mkD` and `Eval.relOfList`: marks by position,
  permutations and placements given by lists, relations given by lists of pairs;
* `Eval.blockReach`, `Eval.forbiddenB` and `Eval.acyclicB`: computable versions of reachability
  in the block graph, of `forbidden` and of `BlockAcyclic`;
* `Eval.K` and `Eval.ι`: the field of fractions of `ℚ⟦X⟧` and the embedding.

## Main results

* `Eval.reflTransGen_blockArc_iff`, `Eval.forbidden_iff`, `Eval.blockAcyclic_iff`;
* `Eval.egf_perm`, `Eval.egf_forbidden_perm`, `Eval.sum_filter_acyclic_eq`;
* `Eval.ι_injective`, `Eval.markedTreeEGF_empty_congr`, `Eval.ι_X_mul`, `Eval.two_sub_ne_zero`,
  `Eval.two_add_ne_zero`, `Eval.sqrtSeries_eq` and `Eval.egf_rec_list`.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

namespace Eval

variable {k : ℕ}

-- The position of a mark: `attach i ↦ 2i`, `green i ↦ 2i + 1`.
def markIdx : NetMark k → ℕ
  | NetMark.attach i => 2 * i.1
  | NetMark.green i => 2 * i.1 + 1

-- The map sending the mark at position `t` to the `t`-th entry of `l`.
def permOfList (l : List (NetMark k)) (x : NetMark k) : NetMark k := l.getD (markIdx x) x

-- The placement whose value at position `t` is the `t`-th entry of `v`.
def mkD (v : List (Option (Fin k))) (x : NetMark k) : Option (Fin k) := v.getD (markIdx x) none

-- The relation given by a list of pairs.
def relOfList {μ : Type} (l : List (μ × μ)) (x y : μ) : Prop := (x, y) ∈ l

instance {μ : Type} [DecidableEq μ] (l : List (μ × μ)) : DecidableRel (relOfList l) :=
  fun x y => inferInstanceAs (Decidable ((x, y) ∈ l))

-- Reachability in the block graph within `m` steps.
def blockReach (D : NetMark k → Option (Fin k)) : ℕ → Option (Fin k) → Option (Fin k) → Bool
  | 0, b, c => b == c
  | m + 1, b, c => (b == c) || (List.finRange k).any fun i =>
      (D (NetMark.attach i) == b || D (NetMark.green i) == b) && blockReach D m (some i) c

-- A computable version of `forbidden`.
def forbiddenB (D : NetMark k → Option (Fin k)) : NetMark k → NetMark k → Bool
  | NetMark.attach i, y => y == NetMark.green i || (List.finRange k).any fun j =>
      j != i && (y == NetMark.attach j || y == NetMark.green j) &&
        blockReach D (k + 1) (some j) (D (NetMark.green i))
  | NetMark.green i, y => y == NetMark.attach i || (List.finRange k).any fun j =>
      j != i && (y == NetMark.attach j || y == NetMark.green j) &&
        blockReach D (k + 1) (some j) (D (NetMark.attach i))

-- A computable version of `BlockAcyclic`.
def acyclicB (D : NetMark k → Option (Fin k)) : Bool :=
  (List.finRange k).all fun i =>
    !(blockReach D (k + 1) (some i) (D (NetMark.attach i))) &&
      !(blockReach D (k + 1) (some i) (D (NetMark.green i)))

private theorem blockReach_succ (D : NetMark k → Option (Fin k)) (m : ℕ)
    (b c : Option (Fin k)) :
    blockReach D (m + 1) b c = ((b == c) || (List.finRange k).any fun i =>
      (D (NetMark.attach i) == b || D (NetMark.green i) == b) && blockReach D m (some i) c) :=
  rfl

private theorem blockReach_succ_iff (D : NetMark k → Option (Fin k)) (m : ℕ)
    (b c : Option (Fin k)) :
    blockReach D (m + 1) b c = true ↔
      b = c ∨ ∃ i, blockArc D b (some i) ∧ blockReach D m (some i) c = true := by
  simp [blockReach_succ, blockArc]

private theorem reflTransGen_of_blockReach (D : NetMark k → Option (Fin k)) :
    ∀ (m : ℕ) (b c : Option (Fin k)), blockReach D m b c = true →
      Relation.ReflTransGen (blockArc D) b c
  | 0, b, c, h => by
    simp only [blockReach, beq_iff_eq] at h
    exact h ▸ Relation.ReflTransGen.refl
  | m + 1, b, c, h => by
    rcases (blockReach_succ_iff D m b c).1 h with rfl | ⟨i, hi, h'⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hi (reflTransGen_of_blockReach D m _ c h')

private theorem blockReach_succ_of (D : NetMark k → Option (Fin k)) :
    ∀ (m : ℕ) (b c : Option (Fin k)), blockReach D m b c = true →
      blockReach D (m + 1) b c = true
  | 0, b, c, h => (blockReach_succ_iff D 0 b c).2 (Or.inl (by simpa [blockReach] using h))
  | m + 1, b, c, h => by
    rcases (blockReach_succ_iff D m b c).1 h with rfl | ⟨i, hi, h'⟩
    · exact (blockReach_succ_iff D (m + 1) _ _).2 (Or.inl rfl)
    · exact (blockReach_succ_iff D (m + 1) b c).2 (Or.inr ⟨i, hi, blockReach_succ_of D m _ c h'⟩)

private theorem blockReach_mono (D : NetMark k → Option (Fin k)) {m n : ℕ} (hmn : m ≤ n)
    {b c : Option (Fin k)} (h : blockReach D m b c = true) : blockReach D n b c = true := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact blockReach_succ_of D _ b c ih

private theorem exists_blockReach (D : NetMark k → Option (Fin k)) {b c : Option (Fin k)}
    (h : Relation.ReflTransGen (blockArc D) b c) : ∃ m, blockReach D m b c = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by simp [blockReach]⟩
  | head hab _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨i, rfl, hi⟩ := hab
    exact ⟨m + 1, (blockReach_succ_iff D m _ c).2 (Or.inr ⟨i, ⟨i, rfl, hi⟩, hm⟩)⟩

-- Once two consecutive reachable sets agree, all later ones agree.
private theorem blockReach_stable (D : NetMark k → Option (Fin k)) (c : Option (Fin k)) (j : ℕ)
    (hj : ∀ b, blockReach D (j + 1) b c = blockReach D j b c) :
    ∀ n, j ≤ n → ∀ b, blockReach D n b c = blockReach D j b c := by
  have hstep : ∀ i b, blockReach D (j + i + 1) b c = blockReach D (j + i) b c := by
    intro i
    induction i with
    | zero => exact hj
    | succ i ih =>
      intro b
      rw [show j + (i + 1) = j + i + 1 by omega, blockReach_succ D (j + i + 1),
        blockReach_succ D (j + i)]
      simp only [ih]
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro b
    rw [← add_assoc, hstep i b, ih (by omega) b]

-- The reachable sets stabilise within `k` steps.
private theorem exists_blockReach_stable (D : NetMark k → Option (Fin k)) (c : Option (Fin k)) :
    ∃ j ≤ k, ∀ b, blockReach D (j + 1) b c = blockReach D j b c := by
  by_contra hne
  push Not at hne
  let S : ℕ → Finset (Option (Fin k)) := fun j =>
    Finset.univ.filter fun b => blockReach D j b c = true
  have hS (j : ℕ) (b : Option (Fin k)) : b ∈ S j ↔ blockReach D j b c = true := by
    simp [S]
  have hcard : ∀ j ≤ k + 1, j + 1 ≤ (S j).card := by
    intro j hj
    induction j with
    | zero => exact Finset.card_pos.2 ⟨c, (hS 0 c).2 (by simp [blockReach])⟩
    | succ j ih =>
      obtain ⟨b, hb⟩ := hne j (by omega)
      have hsub : S j ⊂ S (j + 1) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun heq => hb ?_⟩
        · exact (hS _ x).2 (blockReach_succ_of D j x c ((hS j x).1 hx))
        · have := Finset.ext_iff.1 heq b
          rw [hS, hS] at this
          exact Bool.eq_iff_iff.2 this.symm
      have := Finset.card_lt_card hsub
      have := ih (by omega)
      omega
  have h1 := hcard (k + 1) le_rfl
  have h2 := Finset.card_le_univ (S (k + 1))
  simp only [Fintype.card_option, Fintype.card_fin] at h2
  omega

theorem reflTransGen_blockArc_iff (D : NetMark k → Option (Fin k)) (b c : Option (Fin k)) :
    Relation.ReflTransGen (blockArc D) b c ↔ blockReach D (k + 1) b c = true := by
  refine ⟨fun h => ?_, reflTransGen_of_blockReach D (k + 1) b c⟩
  obtain ⟨m, hm⟩ := exists_blockReach D h
  obtain ⟨j, hjk, hj⟩ := exists_blockReach_stable D c
  have hs := blockReach_stable D c j hj
  rcases le_total m (k + 1) with hmk | hmk
  · exact blockReach_mono D hmk hm
  · rw [hs (k + 1) (by omega), ← hs m (by omega)]
    exact hm

theorem forbidden_iff (D : NetMark k → Option (Fin k)) (x y : NetMark k) :
    forbidden D x y ↔ forbiddenB D x y = true := by
  cases x <;> simp [forbidden, forbiddenB, reflTransGen_blockArc_iff, and_assoc]

private theorem acyclicB_iff (D : NetMark k → Option (Fin k)) :
    acyclicB D = true ↔ ∀ i,
      ¬ Relation.ReflTransGen (blockArc D) (some i) (D (NetMark.attach i)) ∧
        ¬ Relation.ReflTransGen (blockArc D) (some i) (D (NetMark.green i)) := by
  simp only [reflTransGen_blockArc_iff]
  simp [acyclicB]

theorem blockAcyclic_iff (D : NetMark k → Option (Fin k)) :
    BlockAcyclic D ↔ acyclicB D = true := by
  rw [acyclicB_iff]
  constructor
  · intro h i
    exact ⟨fun hr => h _ (Relation.TransGen.head' ⟨i, rfl, Or.inl rfl⟩ hr),
      fun hr => h _ (Relation.TransGen.head' ⟨i, rfl, Or.inr rfl⟩ hr)⟩
  · intro h b hb
    obtain ⟨_, ⟨i, rfl, hi⟩, hr⟩ := Relation.TransGen.head'_iff.1 hb
    rcases hi with rfl | rfl
    exacts [(h i).1 hr, (h i).2 hr]

-- Renaming the marks by a list permutation.
theorem egf_perm (l : List (NetMark k)) (hl : Function.Injective (permOfList l))
    (F G : NetMark k → NetMark k → Prop) (X Y : Finset (NetMark k))
    (hXY : X.image (permOfList l) = Y)
    (hFG : ∀ x ∈ X, ∀ y ∈ X, (F x y ↔ G (permOfList l x) (permOfList l y))) :
    markedTreeEGF F X = markedTreeEGF G Y := by
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hl)
  rw [← hXY, ← markedTreeEGF_map F e G X hFG, Finset.map_eq_image]
  rfl

-- Identifying the block series of a placement with a class representative.
theorem egf_forbidden_perm (D : NetMark k → Option (Fin k)) (b : Option (Fin k))
    (l : List (NetMark k)) (hl : Function.Injective (permOfList l))
    (G : NetMark k → NetMark k → Prop) (Y : Finset (NetMark k))
    (hXY : (placedIn D b).image (permOfList l) = Y)
    (hFG : ∀ x ∈ placedIn D b, ∀ y ∈ placedIn D b,
      (forbiddenB D x y = true ↔ G (permOfList l x) (permOfList l y))) :
    markedTreeEGF (forbidden D) (placedIn D b) = markedTreeEGF G Y := by
  rw [markedTreeEGF_congr (forbidden D) (fun x y => forbiddenB D x y = true) _
    (fun x _ y _ => forbidden_iff D x y)]
  exact egf_perm l hl _ G _ Y hXY hFG

open Classical in
-- The sum over acyclic placements as a list sum.
theorem sum_filter_acyclic_eq {M : Type*} [AddCommMonoid M]
    (f : (NetMark k → Option (Fin k)) → M)
    (Dl : List (List (Option (Fin k))))
    (hcomplete : ∀ D, acyclicB D = true → D ∈ Dl.map mkD)
    (hsound : ∀ v ∈ Dl, acyclicB (mkD v) = true) (hnd : (Dl.map (mkD (k := k))).Nodup) :
    ∑ D ∈ Finset.univ.filter (fun D : NetMark k → Option (Fin k) => BlockAcyclic D), f D =
      (Dl.map fun v => f (mkD v)).sum := by
  have hset : Finset.univ.filter (fun D : NetMark k → Option (Fin k) => BlockAcyclic D) =
      (Dl.map mkD).toFinset := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    refine ⟨fun h => hcomplete D ((blockAcyclic_iff D).1 h), fun h => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
    exact (blockAcyclic_iff _).2 (hsound v hv)
  rw [hset, List.sum_toFinset _ hnd, List.map_map]
  rfl

-- The field of fractions of `ℚ⟦X⟧`.
abbrev K : Type := FractionRing (PowerSeries ℚ)

-- The embedding of `ℚ⟦X⟧` into it.
noncomputable abbrev ι : PowerSeries ℚ →+* K := algebraMap (PowerSeries ℚ) K

theorem ι_injective : Function.Injective ι := IsFractionRing.injective _ _

section Tree

variable {μ : Type} [DecidableEq μ]

theorem markedTreeEGF_empty_congr (F G : μ → μ → Prop) :
    markedTreeEGF F ∅ = markedTreeEGF G ∅ :=
  markedTreeEGF_congr F G ∅ (by simp)

private theorem constantCoeff_markedTreeEGF_empty (F : μ → μ → Prop) :
    PowerSeries.constantCoeff (markedTreeEGF F ∅) = 0 := by
  have h := congrArg PowerSeries.constantCoeff (markedTreeEGF_empty F)
  simpa [map_ofNat PowerSeries.constantCoeff 2] using h

theorem ι_X_mul (F : μ → μ → Prop) :
    ι PowerSeries.X * (2 + ι (markedTreeEGF F ∅) ^ 2) = 2 * ι (markedTreeEGF F ∅) := by
  have h := congrArg ι (markedTreeEGF_empty F)
  simp only [map_mul, map_add, map_pow, map_ofNat] at h
  linear_combination -h

theorem two_sub_ne_zero (F : μ → μ → Prop) : (2 : K) - ι (markedTreeEGF F ∅) ^ 2 ≠ 0 := by
  have h : (2 : K) - ι (markedTreeEGF F ∅) ^ 2 = ι (2 - markedTreeEGF F ∅ ^ 2) := by
    simp only [map_sub, map_pow, map_ofNat]
  rw [h, map_ne_zero_iff ι ι_injective]
  intro h0
  have := congrArg PowerSeries.constantCoeff h0
  simp [constantCoeff_markedTreeEGF_empty, map_ofNat PowerSeries.constantCoeff 2] at this

theorem two_add_ne_zero (F : μ → μ → Prop) : (2 : K) + ι (markedTreeEGF F ∅) ^ 2 ≠ 0 := by
  have h : (2 : K) + ι (markedTreeEGF F ∅) ^ 2 = ι (2 + markedTreeEGF F ∅ ^ 2) := by
    simp only [map_add, map_pow, map_ofNat]
  rw [h, map_ne_zero_iff ι ι_injective]
  intro h0
  have := congrArg PowerSeries.constantCoeff h0
  simp [constantCoeff_markedTreeEGF_empty, map_ofNat PowerSeries.constantCoeff 2] at this

theorem sqrtSeries_eq (F : μ → μ → Prop) :
    sqrtSeries = 1 - PowerSeries.X * markedTreeEGF F ∅ := by
  have h := markedTreeEGF_empty F
  have hsq : (1 - PowerSeries.X * markedTreeEGF F ∅) ^ 2 = sqrtSeries ^ 2 := by
    rw [sqrtSeries_sq]
    linear_combination (-PowerSeries.X) * h
  have hprod : (sqrtSeries - (1 - PowerSeries.X * markedTreeEGF F ∅)) *
      (sqrtSeries + (1 - PowerSeries.X * markedTreeEGF F ∅)) = 0 := by
    linear_combination -hsq
  have hne : sqrtSeries + (1 - PowerSeries.X * markedTreeEGF F ∅) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp [sqrtSeries, sqrtOneSubTwoCoeff, PowerSeries.constantCoeff_mk] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right hne)

-- The recursion in `K`, with the two sums given by explicit lists.
theorem egf_rec_list (F : μ → μ → Prop) [DecidableRel F] (X : Finset μ) (hX : X.Nonempty)
    (Lv : List (Finset μ))
    (hLv : Lv.toFinset = (X.filter fun v => ∀ y ∈ X.erase v, ¬ F v y).image X.erase)
    (hLvnd : Lv.Nodup) (Ls : List (Finset μ × Finset μ))
    (hLs : Ls.toFinset = (X.powerset.filter fun Y => Y ≠ ∅ ∧ Y ≠ X).image fun Y => (Y, X \ Y))
    (hLsnd : Ls.Nodup) :
    ι (markedTreeEGF F X) * (2 - ι (markedTreeEGF F ∅) ^ 2) =
      ι (markedTreeEGF F ∅) * (2 * (Lv.map fun Y => ι (markedTreeEGF F Y)).sum +
        (Ls.map fun p => ι (markedTreeEGF F p.1) * ι (markedTreeEGF F p.2)).sum) := by
  have hv : ∑ v ∈ X with ∀ y ∈ X.erase v, ¬ F v y, markedTreeEGF F (X.erase v) =
      (Lv.map fun Y => markedTreeEGF F Y).sum := by
    rw [← List.sum_toFinset _ hLvnd, hLv, Finset.sum_image]
    intro v hv w hw hvw
    exact Finset.erase_injOn X (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hw).1 hvw
  have hs : ∑ Y ∈ X.powerset with Y ≠ ∅ ∧ Y ≠ X, markedTreeEGF F Y * markedTreeEGF F (X \ Y) =
      (Ls.map fun p => markedTreeEGF F p.1 * markedTreeEGF F p.2).sum := by
    rw [← List.sum_toFinset _ hLsnd, hLs, Finset.sum_image]
    intro Y _ Z _ hYZ
    exact (Prod.ext_iff.1 hYZ).1
  have h := markedTreeEGF_rec F X hX
  rw [hv, hs] at h
  have h' := congrArg ι h
  simp only [map_mul, map_add, map_sub, map_one, map_ofNat, map_list_sum, List.map_map,
    Function.comp_def] at h'
  have h2 : (2 : K) ≠ 0 := by
    rw [← map_ofNat ι 2, map_ne_zero_iff ι ι_injective]
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp [map_ofNat PowerSeries.constantCoeff 2] at this
  refine mul_left_cancel₀ h2 ?_
  linear_combination (2 + ι (markedTreeEGF F ∅) ^ 2) * h' +
    (2 * ι (markedTreeEGF F X) * ι (markedTreeEGF F ∅) +
      2 * (Lv.map fun Y => ι (markedTreeEGF F Y)).sum +
      (Ls.map fun p => ι (markedTreeEGF F p.1) * ι (markedTreeEGF F p.2)).sum) * ι_X_mul F

/- The small cases in EvalK1, EvalK2 and EvalK3 use different types of marks and different
forbidden relations. Their recursions agree once we specify the possible root deletions
and ordered splits. Check these lists on the concrete marks, but evaluate each shape once. -/
variable {F : μ → μ → Prop} [DecidableRel F] {b : K} {X A B C AB AC BC : Finset μ}

abbrev ValidLists (F : μ → μ → Prop) [DecidableRel F] (X : Finset μ)
    (Lv : List (Finset μ)) (Ls : List (Finset μ × Finset μ)) : Prop :=
  X.Nonempty ∧
    Lv.toFinset = (X.filter fun v => ∀ y ∈ X.erase v, ¬ F v y).image X.erase ∧ Lv.Nodup ∧
    Ls.toFinset = (X.powerset.filter fun Y => Y ≠ ∅ ∧ Y ≠ X).image (fun Y => (Y, X \ Y)) ∧
    Ls.Nodup

theorem egf_of_lists (h0 : ι (markedTreeEGF F ∅) = b)
    {Lv : List (Finset μ)} {Ls : List (Finset μ × Finset μ)} (h : ValidLists F X Lv Ls) :
    ι (markedTreeEGF F X) =
      b * (2 * (Lv.map fun Y => ι (markedTreeEGF F Y)).sum +
        (Ls.map fun p => ι (markedTreeEGF F p.1) * ι (markedTreeEGF F p.2)).sum) / (2 - b ^ 2) := by
  obtain ⟨hX, hv, hvnd, hs, hsnd⟩ := h
  rw [← h0, eq_div_iff (two_sub_ne_zero F)]
  exact egf_rec_list F X hX Lv hv hvnd Ls hs hsnd

theorem egf_singleton (h0 : ι (markedTreeEGF F ∅) = b)
    (h : ValidLists F X [∅] []) :
    ι (markedTreeEGF F X) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1 := by
  rw [egf_of_lists h0 h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
  ring

-- A and B are the two singleton subsets. The forbidden directions determine which
-- of them can remain after deleting the root.
theorem egf_pair_mutual (h0 : ι (markedTreeEGF F ∅) = b)
    (ha : ι (markedTreeEGF F A) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1)
    (hb : ι (markedTreeEGF F B) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1)
    (h : ValidLists F X [] [(A, B), (B, A)]) :
    ι (markedTreeEGF F X) = (8 * b ^ 5) / (2 - b ^ 2) ^ 3 := by
  rw [egf_of_lists h0 h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb]
  have hne := two_sub_ne_zero F
  rw [h0] at hne
  field_simp
  ring

theorem egf_pair_free (h0 : ι (markedTreeEGF F ∅) = b)
    (ha : ι (markedTreeEGF F A) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1)
    (hb : ι (markedTreeEGF F B) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1)
    (h : ValidLists F X [A, B] [(A, B), (B, A)]) :
    ι (markedTreeEGF F X) = (16 * b ^ 3) / (2 - b ^ 2) ^ 3 := by
  rw [egf_of_lists h0 h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb]
  have hne := two_sub_ne_zero F
  rw [h0] at hne
  field_simp
  ring

theorem egf_pair_one_way (h0 : ι (markedTreeEGF F ∅) = b)
    (ha : ι (markedTreeEGF F A) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1)
    (hb : ι (markedTreeEGF F B) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1)
    (h : ValidLists F X [A] [(A, B), (B, A)]) :
    ι (markedTreeEGF F X) = (8 * b ^ 3 + 4 * b ^ 5) / (2 - b ^ 2) ^ 3 := by
  rw [egf_of_lists h0 h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb]
  have hne := two_sub_ne_zero F
  rw [h0] at hne
  field_simp
  ring

-- A mutually forbidden pair AB and a third mark C unrelated to either member.
theorem egf_triple (h0 : ι (markedTreeEGF F ∅) = b)
    (ha : ι (markedTreeEGF F A) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1)
    (hb : ι (markedTreeEGF F B) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1)
    (hc : ι (markedTreeEGF F C) = (2 * b ^ 2) / (2 - b ^ 2) ^ 1)
    (hab : ι (markedTreeEGF F AB) = (8 * b ^ 5) / (2 - b ^ 2) ^ 3)
    (hac : ι (markedTreeEGF F AC) = (16 * b ^ 3) / (2 - b ^ 2) ^ 3)
    (hbc : ι (markedTreeEGF F BC) = (16 * b ^ 3) / (2 - b ^ 2) ^ 3)
    (h : ValidLists F X [AB] [(A, BC), (B, AC), (C, AB), (AB, C), (AC, B), (BC, A)]) :
    ι (markedTreeEGF F X) = (160 * b ^ 6 + 16 * b ^ 8) / (2 - b ^ 2) ^ 5 := by
  rw [egf_of_lists h0 h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb, hc, hab, hac, hbc]
  have hne := two_sub_ne_zero F
  rw [h0] at hne
  field_simp
  ring

end Tree

end Eval

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
