/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.BinPacking.VolumeBound
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Order.LiminfLimsup

/-!
# Deterministic online bin packing

Feasible one-item moves preserve bin assignments as the prefix grows. First Fit implements
such moves and also keeps every pair of distinct bin positions jointly overfull.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.BinPacking

open scoped ENNReal

/-- **Insertion into the first bin with room.**
Scan in creation order, append the item to the first bin that fits it, and otherwise append a
singleton bin. The implementation stores items in their arrival order.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for the First Fit rule; the lists here record natural sizes. -/
def firstFitInsert (C a : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[a]]
  | bin :: bins =>
    if bin.sum + a ≤ C then (bin ++ [a]) :: bins
    else bin :: firstFitInsert C a bins

/-- **First Fit on an arrival list.**
Process arrivals from left to right, starting with no bins and using earliest feasible placement.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for First Fit; bin contents here count occurrences including repeated sizes. -/
def firstFit (C : ℕ) (items : List ℕ) : List (List ℕ) :=
  items.foldl (fun bins a => firstFitInsert C a bins) []

/-- **Binwise extension in creation order.**
Each earlier bin retains its own item list as a prefix at the same position; any further bins
follow all earlier ones.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for irrevocable placement; its ordered-list representation is defined here. -/
def BinwiseExtends (earlier later : List (List ℕ)) : Prop :=
  ∃ additions newBins : List (List ℕ),
    additions.length = earlier.length ∧
    later = List.zipWith (fun bin extra => bin ++ extra) earlier additions ++ newBins

/-- **Number of bins containing a marked item.**
Count each bin position once when at least one occurrence in it satisfies the given predicate.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for the underlying bin-packing model; the marked-bin statistic is defined here. -/
noncomputable def binsWith (P : ℕ → Prop) (bins : List (List ℕ)) : ℕ := by
  classical
  exact bins.countP (fun bin => decide (∃ a ∈ bin, P a))

/-- **Worst ratio at an exact optimum.**
Over all individually fitting input lists with optimum `n`, take the supremum of the number of
bins used divided by `n` in the extended nonnegative reals. An empty supremum is zero.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for the large-optimum comparison; the level of exactly `n` is defined here. -/
noncomputable def ratioAtOptimum (C : ℕ) (pack : List ℕ → List (List ℕ))
    (n : ℕ) : ℝ≥0∞ :=
  ⨆ (items : List ℕ) (hfit : ∀ a ∈ items, a ≤ C)
    (_hopt : optBins items C hfit = n),
    ((pack items).length : ℝ≥0∞) / (n : ℝ≥0∞)

/-- **Asymptotic ratio of a prefix-packing rule.**
Take the limsup of the exact-optimum ratios as the natural optimal bin count tends to infinity.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for the asymptotic ratio. The formal definition uses the limsup of exact levels. -/
noncomputable def binPackingAsymptoticRatio (C : ℕ)
    (pack : List ℕ → List (List ℕ)) : ℝ≥0∞ :=
  Filter.limsup (ratioAtOptimum C pack) Filter.atTop

/-- **An online packing specification.**
The data consist of a predicate on prefix-packing functions and an extended nonnegative
competitive-ratio functional; their required laws are imposed separately.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for the online model and asymptotic ratio. -/
structure OnlineBinPackingSpecification where
  /-- **Predicate on packing functions.**
This field selects functions from observed prefixes to ordered lists of bins.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for the online model; the specification gives this predicate its laws. -/
  isAlgorithm : (List ℕ → List (List ℕ)) → Prop
  /-- **Competitive-ratio functional.**
This field assigns an extended nonnegative ratio to each function on prefixes.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for the asymptotic ratio; the specification fixes this functional. -/
  competitiveRatio : (List ℕ → List (List ℕ)) → ℝ≥0∞


private abbrev Placement (C a : ℕ) (bs cs : List (List ℕ)) : Prop :=
  cs = bs ++ [[a]] ∨ ∃ front bin tail, bs = front ++ bin :: tail ∧ bin.sum + a ≤ C ∧
    cs = front ++ (bin ++ [a]) :: tail

private abbrev Online (C : ℕ) (pack : List ℕ → List (List ℕ)) : Prop :=
  pack [] = [] ∧ ∀ xs, (∀ a ∈ xs, a ≤ C) → IsPacking xs C (pack xs) ∧
    ∀ a, a ≤ C → Placement C a (pack xs) (pack (xs ++ [a]))

private inductive Growth : List (List ℕ) → List (List ℕ) → Prop where
  | empty (ys) : Growth [] ys
  | keep {xs ys} (b extra : List ℕ) : Growth xs ys → Growth (b :: xs) ((b ++ extra) :: ys)

private theorem grow_append (xs ys : List (List ℕ)) : Growth xs (xs ++ ys) := by
  induction xs with
  | nil => exact .empty _
  | cons b bs ih => simpa only [List.append_nil, List.cons_append] using Growth.keep b [] ih

private theorem grow_update (front : List (List ℕ)) (b : List ℕ) (tail : List (List ℕ)) (a : ℕ) :
    Growth (front ++ b :: tail) (front ++ (b ++ [a]) :: tail) := by
  induction front with
  | nil => exact .keep b [a] (by simpa using grow_append tail [])
  | cons h t ih => simpa only [List.append_nil, List.cons_append] using Growth.keep h [] ih

private theorem grow_trans {xs ys zs} (h : Growth xs ys) (g : Growth ys zs) : Growth xs zs := by
  induction h generalizing zs with
  | empty => exact .empty _
  | keep b e _ ih =>
    cases g with | keep _ f g => simpa only [List.append_assoc] using Growth.keep b (e ++ f) (ih g)

private theorem grow_extends {xs ys} (h : Growth xs ys) : BinwiseExtends xs ys := by
  induction h with
  | empty ys => exact ⟨[], ys, rfl, rfl⟩
  | keep b e _ ih =>
    obtain ⟨adds, fresh, len, eq⟩ := ih
    exact ⟨e :: adds, fresh, by simp [len], by simp [eq]⟩

private theorem move_grows {C a bs cs} (h : Placement C a bs cs) : Growth bs cs := by
  rcases h with rfl | ⟨front, b, tail, rfl, _, rfl⟩
  · exact grow_append _ _
  · exact grow_update _ _ _ _

private theorem move_count {C a bs cs} (h : Placement C a bs cs) (P : ℕ → Prop) (ha : ¬ P a) :
    binsWith P cs = binsWith P bs := by
  classical
  rcases h with rfl | ⟨front, b, tail, rfl, _, rfl⟩
  · simp [binsWith, List.countP_append, ha]
  · simp [binsWith, List.countP_append, List.countP_cons, ha]

private theorem prefix_grows {C pack} (online : Online C pack) (xs ys : List ℕ)
    (fit : ∀ z ∈ xs ++ ys, z ≤ C) : Growth (pack xs) (pack (xs ++ ys)) := by
  induction ys generalizing xs with
  | nil => simpa using grow_append (pack xs) []
  | cons a rest ih =>
    have move := (online.2 xs (fun z hz => fit z (List.mem_append_left _ hz))).2 a
      (fit a (List.mem_append_right _ List.mem_cons_self))
    have more := ih (xs ++ [a]) (by simpa [List.append_assoc] using fit)
    simpa [List.append_assoc] using grow_trans (move_grows move) more

private theorem prefix_count {C pack} (online : Online C pack) (xs ys : List ℕ) (P : ℕ → Prop)
    (fit : ∀ z ∈ xs ++ ys, z ≤ C) (miss : ∀ z ∈ ys, ¬ P z) :
    binsWith P (pack (xs ++ ys)) = binsWith P (pack xs) := by
  induction ys generalizing xs with
  | nil => simp
  | cons a rest ih =>
    have move := (online.2 xs (fun z hz => fit z (List.mem_append_left _ hz))).2 a
      (fit a (List.mem_append_right _ List.mem_cons_self))
    have more := ih (xs ++ [a]) (by simpa [List.append_assoc] using fit)
      (fun z hz => miss z (List.mem_cons_of_mem _ hz))
    simpa [List.append_assoc] using more.trans (move_count move P (miss a List.mem_cons_self))

private theorem insert_shape (C a : ℕ) (bs : List (List ℕ)) :
    Placement C a bs (firstFitInsert C a bs) := by
  induction bs with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    by_cases h : b.sum + a ≤ C
    · exact Or.inr ⟨[], b, bs, rfl, h, by simp [firstFitInsert, h]⟩
    · simp only [firstFitInsert, h, ↓reduceIte]
      rcases ih with last | ⟨front, bin, tail, shape, room, placed⟩
      · exact Or.inl (congrArg (b :: ·) last)
      · exact Or.inr ⟨b :: front, bin, tail, congrArg (b :: ·) shape, room,
          congrArg (b :: ·) placed⟩

private theorem move_packs {C a xs bs cs} (h : Placement C a bs cs) (p : IsPacking xs C bs)
    (ha : a ≤ C) : IsPacking (xs ++ [a]) C cs := by
  obtain ⟨perm, cap⟩ := isPacking_iff.mp p
  rcases h with rfl | ⟨front, b, tail, rfl, room, rfl⟩
  · refine ⟨by simpa using perm.append_right [a], ?_⟩
    intro v hv; rcases List.mem_append.mp hv with hv | hv
    · exact cap v hv
    · obtain rfl := List.mem_singleton.mp hv; simpa using ha
  · constructor
    · simp only [List.flatten_append, List.flatten_cons] at perm ⊢
      apply List.Perm.trans _ (perm.append_right [a])
      simpa [List.append_assoc] using
        (List.perm_middle (a := a) (l₁ := tail.flatten) (l₂ := [])).symm.append_left
          (front.flatten ++ b)
    · intro v hv
      rcases List.mem_append.mp hv with left | right
      · exact cap v (List.mem_append_left _ left)
      rcases List.mem_cons.mp right with rfl | mem
      · simpa using room
      · exact cap v (List.mem_append_right _ (List.mem_cons_of_mem _ mem))

private theorem firstFit_online (C : ℕ) : Online C (firstFit C) := by
  refine ⟨rfl, fun xs fit => ⟨?_, fun a _ => ?_⟩⟩
  · induction xs using List.reverseRecOn with
    | nil => exact ⟨.nil, by simp [firstFit]⟩
    | append_singleton xs a ih =>
      have p := ih (fun z hz => fit z (List.mem_append_left _ hz))
      simpa [firstFit, List.foldl_append] using
        move_packs (insert_shape C a _) p (fit a (by simp))
  · simpa [firstFit, List.foldl_append] using insert_shape C a (firstFit C xs)

/-- **Irrevocable prefix packings, First Fit, and the asymptotic competitive ratio.** The
specification characterizes prefix-packing functions that start with no bins and, on each arrival,
append the item to one existing bin with room or open one new bin. Every admissible prefix is packed
feasibly. The argument is exactly the observed prefix, so no future items are available.

For every such function and individually fitting concatenation, the packing extends
that of the earlier prefix bin by bin, with further bins appended. If all new items
fail a predicate, the number of bins containing an item satisfying it is unchanged.
First Fit scans bins in creation order and uses the first with room, opening a bin
only if none fits; its prefix-packing function satisfies the same specification.

The specification also carries the asymptotic competitive ratio: the limsup as the
natural optimum bin count tends to infinity of the supremum of bins used divided by
that optimum, over individually fitting inputs with that optimum. Ratios take values
in the extended nonnegative reals; an empty supremum is zero, and division by zero
uses their convention (zero divided by zero is zero, positive divided by zero is
infinity). The index zero does not affect the limsup.

Sizes and capacity are natural numbers; zero sizes and zero capacity are allowed.
Bins are ordered by creation and items within each bin by arrival. Updates preserve
all earlier occurrences and bin assignments, including repeated sizes, and open no
empty bins.

Balogh et al. use positive rational item sizes and unit-capacity bins. Here sizes and capacity are
natural numbers, and the specification includes the two prefix invariants.

Source: A. C.-C. Yao, *New Algorithms for Bin Packing*, Journal of the ACM 27(2), 1980, pp. 207–227
(abstract: large-optimum ratio and First Fit as an online algorithm).

Source: J. Balogh, J. Békési, G. Dósa, L. Epstein and A. Levin, *A New and Improved Algorithm for
Online Bin Packing*, ESA 2018, §1, p. 5:2 (online placement, the asymptotic ratio, and
First Fit). -/
@[no_expose]
noncomputable def deterministicOnlineBinPackingAlgorithm (C : ℕ) :
    { spec : OnlineBinPackingSpecification //
      (∀ pack : List ℕ → List (List ℕ), spec.isAlgorithm pack ↔
        pack [] = [] ∧
        ∀ items : List ℕ, (∀ a ∈ items, a ≤ C) →
          IsPacking items C (pack items) ∧
          ∀ a : ℕ, a ≤ C →
            pack (items ++ [a]) = pack items ++ [[a]] ∨
            ∃ (before : List (List ℕ)) (bin : List ℕ) (after : List (List ℕ)),
              pack items = before ++ bin :: after ∧
              bin.sum + a ≤ C ∧
              pack (items ++ [a]) = before ++ (bin ++ [a]) :: after) ∧
      (∀ (pack : List ℕ → List (List ℕ)) (l1 l2 : List ℕ),
        spec.isAlgorithm pack → (∀ a ∈ l1 ++ l2, a ≤ C) →
          BinwiseExtends (pack l1) (pack (l1 ++ l2))) ∧
      (∀ (pack : List ℕ → List (List ℕ)) (l1 l2 : List ℕ) (P : ℕ → Prop),
        spec.isAlgorithm pack → (∀ a ∈ l1 ++ l2, a ≤ C) →
          (∀ a ∈ l2, ¬ P a) →
          binsWith P (pack (l1 ++ l2)) = binsWith P (pack l1)) ∧
      spec.isAlgorithm (firstFit C) ∧
      (∀ pack : List ℕ → List (List ℕ),
        spec.competitiveRatio pack = binPackingAsymptoticRatio C pack) } :=
  ⟨⟨Online C, binPackingAsymptoticRatio C⟩, fun _ => Iff.rfl,
    fun _ _ _ alg fits => grow_extends (prefix_grows alg _ _ fits),
    fun _ _ _ _ alg fits miss => prefix_count alg _ _ _ fits miss,
    firstFit_online C, fun _ => rfl⟩

private theorem overfull_iff (C : ℕ) (u v : List ℕ) :
    JointlyOverfull C u v ↔ C < u.sum + v.sum := by
  rw [jointlyOverfull_iff_not_fit, List.sum_append, not_le]

private theorem skipped_overfull {C a : ℕ} {head : List ℕ} (noRoom : C < head.sum + a)
    (tail : List (List ℕ)) (old : ∀ b ∈ tail, JointlyOverfull C head b) :
    ∀ b ∈ firstFitInsert C a tail, JointlyOverfull C head b := by
  induction tail with
  | nil => simpa [firstFitInsert, overfull_iff] using noRoom
  | cons b bs ih =>
    have hb := old b List.mem_cons_self
    have rest := fun v hv => old v (List.mem_cons_of_mem b hv)
    by_cases room : b.sum + a ≤ C
    · simp only [firstFitInsert, room, ↓reduceIte, List.forall_mem_cons]
      refine ⟨?_, rest⟩
      simp only [overfull_iff, List.sum_append, List.sum_singleton] at hb ⊢; omega
    · simp only [firstFitInsert, room, ↓reduceIte, List.forall_mem_cons]
      exact ⟨hb, ih rest⟩

private theorem insert_pairwise (C a : ℕ) (bs : List (List ℕ))
    (old : bs.Pairwise (JointlyOverfull C)) :
    (firstFitInsert C a bs).Pairwise (JointlyOverfull C) := by
  induction bs with
  | nil => simp [firstFitInsert]
  | cons b bs ih =>
    obtain ⟨sep, rest⟩ := List.pairwise_cons.mp old
    by_cases h : b.sum + a ≤ C
    · simp only [firstFitInsert, h, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun v hv => ?_, rest⟩
      have before := sep v hv
      simp only [overfull_iff, List.sum_append, List.sum_singleton] at before ⊢; omega
    · simp only [firstFitInsert, h, ↓reduceIte, List.pairwise_cons]
      exact ⟨skipped_overfull (Nat.lt_of_not_ge h) bs sep, ih rest⟩

/-- **Any two First Fit bins have combined load greater than the capacity.** For two
distinct bin positions in creation order, even nonconsecutive ones, their final contents
cannot fit together in one bin. A rejected arrival that opens a later bin already exceeds
the residual room in every earlier bin, and subsequent loads only increase.

Source: Balogh et al., [§1, p. 5:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.5/LIPIcs.ESA.2018.5.pdf#page=2),
for First Fit's earliest-feasible-bin rule. The pairwise load invariant is proved here for
natural sizes, also allowing zero-size arrivals. -/
theorem firstFit_pair_loads_gt (C : ℕ) (items : List ℕ) :
    (firstFit C items).Pairwise (JointlyOverfull C) := by
  induction items using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton xs a ih =>
    simpa [firstFit, List.foldl_append] using insert_pairwise C a (firstFit C xs) ih

end Cslib.Algorithms.Lean.Online.BinPacking
