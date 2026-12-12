/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.FinRange
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

set_option autoImplicit false

namespace OnlineListLabeling

/-- An insertion of a fresh element or a deletion of a present element. -/
inductive Operation (α : Type*) where
  | insert (element : α)
  | delete (element : α)

/-- Sorted storage in `m` slots, with at most `n` elements and gaps permitted. -/
structure Layout (α : Type*) [LinearOrder α] (n m : ℕ) where
  /-- **Keys currently stored.**
  The finite set of elements in this layout.

Source: Bender et al., [§2, p. 4](https://arxiv.org/pdf/2203.02763#page=4), for the model. -/
  elements : Finset α
  /-- **Capacity bound.**
  At most the designated number of keys are present.

Source: Bender et al., [§2, p. 4](https://arxiv.org/pdf/2203.02763#page=4), for the model. -/
  capacity : elements.card ≤ n
  /-- **Ordered slot assignment.**
  The occupied keys embed in the slots in increasing order.

Source: Bender et al., [§2, p. 4](https://arxiv.org/pdf/2203.02763#page=4), for the model. -/
  position : elements ↪o Fin m

/-- The set after an operation, without imposing legality. -/
def update {α : Type*} [LinearOrder α] (s : Finset α) : Operation α → Finset α
  | .insert x => insert x s
  | .delete x => s.erase x

/-- The set obtained from the empty set after an operation prefix. -/
def contents {α : Type*} [LinearOrder α] (ops : List (Operation α)) : Finset α :=
  ops.foldl update ∅

/-- Every insertion is fresh, every deletion is present, and every prefix respects capacity. -/
def Legal {α : Type*} [LinearOrder α] (n : ℕ) (ops : List (Operation α)) : Prop :=
  ∀ i : Fin ops.length,
    (match ops[i] with
      | .insert x => x ∉ contents (ops.take i)
      | .delete x => x ∈ contents (ops.take i)) ∧
    (contents (ops.take (i + 1))).card ≤ n

/-- Operation kinds and one-based ranks in the current set; no universe values are retained. -/
def rankHistory {α : Type*} [LinearOrder α] (ops : List (Operation α)) :
    List (Operation ℕ) :=
  ops.zipIdx.map fun (op, i) =>
    let rank := fun x => ((contents (ops.take i)).filter fun y => y < x).card + 1
    match op with
    | .insert x => .insert (rank x)
    | .delete x => .delete (rank x)

/-- Candidate online choices depend on the current prefix and past layouts.
`Admissible` restricts their observable behavior to rank information. -/
def Policy (α : Type*) [LinearOrder α] (n m : ℕ) :=
  List (Operation α) → List (Layout α n m) → PMF (Layout α n m)

/-- The law of layouts after processing the remaining fixed operations. -/
noncomputable def executionFrom {α : Type*} [LinearOrder α] {n m : ℕ}
    (policy : Policy α n m) (seen : List (Operation α))
    (past : List (Layout α n m)) : List (Operation α) → PMF (List (Layout α n m))
  | [] => PMF.pure past
  | op :: remaining => (policy (seen ++ [op]) past).bind fun next =>
      executionFrom policy (seen ++ [op]) (past ++ [next]) remaining

/-- The joint distribution of the list of layouts produced by `policy` on the fixed operation list
`ops`, one layout after each operation, starting with an empty array. -/
noncomputable def executionLaw {α : Type*} [LinearOrder α] {n m : ℕ}
    (policy : Policy α n m) (ops : List (Operation α)) : PMF (List (Layout α n m)) :=
  executionFrom policy [] [] ops

/-- The slot of an element, or `none` when it is absent. -/
def Layout.label {α : Type*} [LinearOrder α] {n m : ℕ}
    (layout : Layout α n m) (x : α) : Option (Fin m) :=
  if h : x ∈ layout.elements then some (layout.position ⟨x, h⟩) else none

/-- Slot assignments in element order, without the elements' values. All entries are present. -/
def Layout.slots {α : Type*} [LinearOrder α] {n m : ℕ}
    (layout : Layout α n m) : List (Option (Fin m)) :=
  (layout.elements.sort (· ≤ ·)).map layout.label

/-- A probability kernel whose inputs contain only operation ranks and past slot assignments. -/
def RankPolicy (m : ℕ) :=
  List (Operation ℕ) → List (List (Option (Fin m))) → PMF (List (Option (Fin m)))

/-- On reachable legal histories, the distribution of the next slot assignment depends only on
the rank history and the past slot assignments, through a single kernel. -/
def OrderOnly {α : Type*} [LinearOrder α] {n m : ℕ} (policy : Policy α n m) : Prop :=
  ∃ choose : RankPolicy m,
    ∀ (seen : List (Operation α)) (op : Operation α), Legal n (seen ++ [op]) →
      ∀ past ∈ (executionLaw policy seen).support,
        PMF.map Layout.slots (policy (seen ++ [op]) past) =
          choose (rankHistory (seen ++ [op])) (past.map Layout.slots)

/-- Every supported online choice on a reachable legal prefix stores exactly its current set,
and the algorithm observes elements only through operation ranks and slot assignments. -/
def Admissible {α : Type*} [LinearOrder α] {n m : ℕ} (policy : Policy α n m) : Prop :=
  (∀ (seen : List (Operation α)) (op : Operation α), Legal n (seen ++ [op]) →
    ∀ past ∈ (executionLaw policy seen).support,
      ∀ next ∈ (policy (seen ++ [op]) past).support,
        next.elements = contents (seen ++ [op])) ∧ OrderOnly policy

/-- Count new placements, moved survivors, and removed elements; `none` denotes the empty
initial array. The inserted or deleted element is charged; each moved survivor is charged once. -/
def relabelingCost {α : Type*} [LinearOrder α] {n m : ℕ}
    (before : Option (Layout α n m)) (after : Layout α n m) : ℕ :=
  (after.elements.filter fun x =>
    before.bind (fun layout => layout.label x) ≠ after.label x).card +
      (before.elim ∅ Layout.elements \ after.elements).card

/-- The slot count `m` equals `(1 + ε) n` exactly for the given real `ε ≥ 0`, with no rounding. -/
def SlackRegime (n m : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ (m : ℝ) = (1 + ε) * (n : ℝ)

/-- Positive constant-order relative slack along an asymptotic family of slot counts. -/
def LinearRegime (slots : ℕ → ℕ) : Prop :=
  ∃ ε : ℕ → ℝ,
    (∀ᶠ n in Filter.atTop, 0 < ε n ∧ (slots n : ℝ) = (1 + ε n) * (n : ℝ)) ∧
      Asymptotics.IsTheta Filter.atTop ε (fun _ => (1 : ℝ))

/-- The admissible algorithms, update cost, oblivious execution law, and parameter regimes. -/
structure Specification (α : Type*) [LinearOrder α] (n m : ℕ) where
  /-- **Policy admissibility predicate.**
  The model specifies which policies are allowed.

Source: Bender et al., [§2, p. 4](https://arxiv.org/pdf/2203.02763#page=4), for the model. -/
  admissible : Policy α n m → Prop
  /-- **One-update cost function.**
  The model assigns a charge to a transition between layouts.

Source: Bender et al., [§2, p. 4](https://arxiv.org/pdf/2203.02763#page=4), for the model. -/
  cost : Option (Layout α n m) → Layout α n m → ℕ
  /-- **Execution-law field.**
  A policy and a fixed operation sequence determine a law on layout histories.

Source: Bender et al., [§2, p. 4](https://arxiv.org/pdf/2203.02763#page=4), for the model. -/
  law : Policy α n m → List (Operation α) → PMF (List (Layout α n m))
  /-- **Relative slack parameter.**
  The model specifies which values of the relative slack parameter apply.

Source: Bender et al., [§2, p. 4](https://arxiv.org/pdf/2203.02763#page=4), for the model. -/
  slackRegime : ℝ → Prop
  /-- **Linear regime predicate.**
  The model specifies which families of slot counts have linear slack.

Source: Bender et al., [§2, p. 4](https://arxiv.org/pdf/2203.02763#page=4), for the model. -/
  linearRegime : (ℕ → ℕ) → Prop


/-- **The left-packed layout.** Store the keys in increasing order in the first $|S|$ slots
of an array of size $m$. The remaining slots are all gaps.

Source: Bender et al., [*Online List Labeling: Breaking the log² n Barrier*, §2, p. 4](https://arxiv.org/pdf/2203.02763#page=4),
for the sorted-array model. Packing at the left is the baseline policy considered here. -/
def packed {α : Type*} [LinearOrder α] {n m : ℕ} (hnm : n ≤ m)
    (s : Finset α) (hc : s.card ≤ n) : Layout α n m where
  elements := s
  capacity := hc
  position := (s.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb (hc.trans hnm))

private theorem rank_before {α : Type*} [LinearOrder α] (s : Finset α) {x : α} (hx : x ∈ s) :
    ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).val = (s.filter (· < x)).card := by
  let e := s.orderIsoOfFin rfl
  let j := e.symm ⟨x, hx⟩
  have size : (s.filter (· < x)).card = (Finset.Iio j).card := by
    apply Finset.card_bij (fun a h => e.symm ⟨a, (Finset.mem_filter.mp h).1⟩)
    · intro a ha; exact Finset.mem_Iio.mpr (e.symm.strictMono (Finset.mem_filter.mp ha).2)
    · intro a ha b hb eq; exact congrArg Subtype.val (e.symm.injective eq)
    · intro i hi
      have h : (e i).val < x := by
        have lt := e.strictMono (Finset.mem_Iio.mp hi)
        change e i < ⟨x, hx⟩
        simpa [j] using lt
      exact ⟨(e i).val, Finset.mem_filter.mpr ⟨(e i).property, h⟩, e.symm_apply_apply i⟩
  simpa [j, e] using size.symm

private theorem label_mem {α : Type*} [LinearOrder α] {n m : ℕ} (L : Layout α n m)
    {y : α} (hy : y ∈ L.elements) : L.label y = some (L.position ⟨y, hy⟩) := by
  simp [Layout.label, hy]

private theorem packed_slots {α : Type*} [LinearOrder α] {n m : ℕ} (hnm : n ≤ m)
    (s : Finset α) (hc : s.card ≤ n) :
    (packed hnm s hc).slots = (List.range s.card).map fun j =>
      if h : j < m then some (⟨j, h⟩ : Fin m) else none := by
  unfold Layout.slots
  change s.sort.map _ = _
  have indices (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
    apply List.ext_getElem <;> simp
  rw [← s.listMap_orderEmbOfFin_finRange rfl, List.map_map, ← indices,
    List.map_map]
  apply List.map_congr_left; intro i _
  have hi := i.isLt.trans_le (hc.trans hnm)
  change (packed hnm s hc).label ((s.orderIsoOfFin rfl i).val) = _
  have mem : (s.orderIsoOfFin rfl i).val ∈ (packed hnm s hc).elements := (s.orderIsoOfFin rfl i).2
  rw [label_mem _ mem]
  simp only [Function.comp_apply, dite_eq_left hi, Option.some.injEq]
  apply Fin.ext
  change (((s.orderIsoOfFin rfl).symm ((s.orderIsoOfFin rfl) i)).val) = i.val
  rw [OrderIso.symm_apply_apply]

private def tag {α : Type*} : Operation α → Bool
  | .insert _ => true
  | .delete _ => false

private def numberOfKeys (tags : List Bool) : ℕ :=
  tags.foldl (fun k b => if b then k + 1 else k - 1) 0

private theorem tags_rankHistory {α : Type*} [LinearOrder α] (ops : List (Operation α)) :
    (rankHistory ops).map tag = ops.map tag := by
  calc (rankHistory ops).map tag = ops.zipIdx.map (fun t => tag t.1) := by
          rw [rankHistory, List.map_map]
          apply List.map_congr_left; intro ⟨op, i⟩ _; cases op <;> rfl
       _ = (ops.zipIdx.map Prod.fst).map tag := by rw [List.map_map]; rfl
       _ = ops.map tag := by simp

private theorem contents_take_card {α : Type*} [LinearOrder α] {n : ℕ} {ops : List (Operation α)}
    (legal : Legal n ops) (k : ℕ) (hk : k ≤ ops.length) :
    (contents (ops.take k)).card = numberOfKeys ((ops.take k).map tag) := by
  induction k with
  | zero => simp [contents, numberOfKeys]
  | succ k ih =>
    have hlt : k < ops.length := by omega
    have hprev := ih hlt.le
    have hop := (legal ⟨k, hlt⟩).1
    change (match ops[k] with
      | .insert x => x ∉ contents (ops.take k)
      | .delete x => x ∈ contents (ops.take k)) at hop
    rw [List.take_succ_eq_append_getElem (h := hlt)]
    simp only [contents, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_cons, List.map_nil, numberOfKeys]
    change (update (contents (ops.take k)) ops[k]).card =
      if tag ops[k] then _ else _
    cases he : ops[k] with
    | insert x =>
      simp only [he] at hop
      change (insert x (contents (ops.take k))).card = numberOfKeys ((ops.take k).map tag) + 1
      rw [Finset.card_insert_of_notMem hop, hprev]
    | delete x =>
      simp only [he] at hop
      change ((contents (ops.take k)).erase x).card = numberOfKeys ((ops.take k).map tag) - 1
      rw [Finset.card_erase_of_mem hop, hprev]

/-- **A deterministic packed policy.** After a prefix respecting capacity, use the left-packed
layout for its contents, independently of the previous layouts. The fallback for an overfull
prefix is irrelevant to admissibility, which quantifies only over legal prefixes.

Source: Bender et al., [§2, “The list-labeling problem”, p. 4](https://arxiv.org/pdf/2203.02763#page=4),
for the model. This policy is a baseline, not the algorithm attaining the paper's bounds. -/
noncomputable def packedPolicy {α : Type*} [LinearOrder α] {n m : ℕ} (hnm : n ≤ m) :
    Policy α n m := fun ops _ => PMF.pure <|
      if h : (contents ops).card ≤ n then packed hnm (contents ops) h
      else packed hnm ∅ (by simp)

/-- **The packed policy is admissible in the rank-only model.** Every legal update stores
exactly its current contents. The distribution of its sorted slots factors through a single
kernel on rank histories: it depends only on the current number of elements.

Source: Bender et al., [§2, p. 4](https://arxiv.org/pdf/2203.02763#page=4), for black-box
keys and rank operations. This factorization for the packed policy is proved here. -/
theorem packedPolicy_admissible {α : Type*} [LinearOrder α] {n m : ℕ} (hnm : n ≤ m) :
    Admissible (packedPolicy (α := α) hnm) := by
  have capacity (seen : List (Operation α)) (op : Operation α) (hl : Legal n (seen ++ [op])) :
      (contents (seen ++ [op])).card ≤ n := by
    have h := (hl ⟨seen.length, by simp⟩).2
    have eq : (seen ++ [op]).take (seen.length + 1) = seen ++ [op] :=
      List.take_of_length_le (by simp)
    change (contents ((seen ++ [op]).take (seen.length + 1))).card ≤ n at h
    rwa [eq] at h
  constructor
  · intro seen op hl past _ next hn
    have eq : next = packed hnm (contents (seen ++ [op])) (capacity seen op hl) := by
      simpa [packedPolicy, capacity seen op hl] using hn
    rw [eq]; rfl
  · refine ⟨fun hist _ => PMF.pure ((List.range (numberOfKeys (hist.map tag))).map fun j =>
        if h : j < m then some (⟨j, h⟩ : Fin m) else none), ?_⟩
    intro seen op hl past _
    have size := contents_take_card hl (seen ++ [op]).length le_rfl
    rw [List.take_length] at size
    rw [packedPolicy, dite_eq_left (capacity seen op hl), PMF.pure_map, packed_slots]
    simp only [tags_rankHistory, size]

private theorem packed_survivor {α : Type*} [LinearOrder α] {n m : ℕ} (hnm : n ≤ m)
    (s : Finset α) {x : α} (fresh : x ∉ s) (cap : (insert x s).card ≤ n) {y : α} (hy : y ∈ s) :
    (packed hnm s ((Finset.card_le_card (Finset.subset_insert x s)).trans cap)).label y ≠
      (packed hnm (insert x s) cap).label y ↔ x < y := by
  have hy' := Finset.mem_insert_of_mem (b := x) hy
  rw [label_mem _ hy, label_mem _ hy', ne_eq, Option.some.injEq, Fin.ext_iff]
  change ¬ ((s.orderIsoOfFin rfl).symm ⟨y, hy⟩).val =
    (((insert x s).orderIsoOfFin rfl).symm ⟨y, hy'⟩).val ↔ _
  rw [rank_before _ hy, rank_before _ hy']
  have hx : x ∉ s.filter (· < y) := fun h => fresh (Finset.mem_filter.mp h).1
  by_cases lt : x < y <;> simp [Finset.filter_insert, lt, hx]

/-- **Packed insertion and deletion have the same exact relabeling cost.** Inserting a fresh
key $x$ into a left-packed set costs one plus the number of old keys larger than $x$. Deleting
$x$ to return to the old layout costs the same. Spare slots after the packed prefix do not
change this cost.

Source: Bender et al., [§2, insertion, deletion and movement charges, p. 4](https://arxiv.org/pdf/2203.02763#page=4),
for the change in ranks and the charge for the updated key. The exact packed-layout cost is
proved here; it is not a lower bound on other policies. -/
theorem packed_insert_delete_cost {α : Type*} [LinearOrder α] {n m : ℕ} (hnm : n ≤ m)
    (s : Finset α) {x : α} (fresh : x ∉ s) (cap : (insert x s).card ≤ n) :
    let before := packed hnm s ((Finset.card_le_card (Finset.subset_insert x s)).trans cap)
    let after := packed hnm (insert x s) cap
    let cost := (s.filter (x < ·)).card + 1
    relabelingCost (some before) after = cost ∧ relabelingCost (some after) before = cost := by
  dsimp only
  let before := packed hnm s ((Finset.card_le_card (Finset.subset_insert x s)).trans cap)
  let after := packed hnm (insert x s) cap
  have xn : before.label x = none := by simp [before, Layout.label, packed, fresh]
  have xy : after.label x ≠ none := by simp [after, Layout.label, packed]
  have moves (y : α) (hy : y ∈ s) : before.label y ≠ after.label y ↔ x < y :=
    packed_survivor hnm s fresh cap hy
  have forward : (insert x s).filter (fun y => before.label y ≠ after.label y) =
      insert x (s.filter (x < ·)) := by
    ext y
    by_cases e : y = x
    · subst y; simp [xn, Ne.symm xy]
    · by_cases hy : y ∈ s <;> simp [e, hy, moves y]
  have reverse : s.filter (fun y => after.label y ≠ before.label y) = s.filter (x < ·) := by
    apply Finset.filter_congr; intro y hy
    exact ne_comm.trans (moves y hy)
  have dif₁ : s \ insert x s = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert ..)
  have dif₂ : insert x s \ s = {x} := by ext y; by_cases e : y = x <;> simp [e, fresh]
  have xnot : x ∉ s.filter (x < ·) := fun h => fresh (Finset.mem_filter.mp h).1
  change ((insert x s).filter (fun y => before.label y ≠ after.label y)).card +
      (s \ insert x s).card = _ ∧ (s.filter (fun y => after.label y ≠ before.label y)).card +
      (insert x s \ s).card = _
  rw [forward, reverse, dif₁, dif₂, Finset.card_insert_of_notMem xnot]; simp

/-- **The online list-labeling problem.** For `n ≤ m`, maintain at most `n` elements of a
totally ordered universe in `m` distinct slots in sorted order, allowing gaps. Insertions and
deletions are online, and an update may relocate stored elements. The relabeling cost counts
elements moved, including the element being inserted or deleted. Randomized choices are made
on prefixes of a fixed operation sequence chosen independently by an oblivious adversary.
The linear regime is `m = (1 + Θ(1)) n`, with positive constant-order relative slack;
the general parameterization is the exact equality `m = (1 + ε) n` for nonnegative `ε`.

The model starts empty, inserts fresh elements, and deletes present elements. Elements are
black boxes: admissible policies' distributions of sorted slot assignments factor through a
single kernel receiving only insertion/deletion ranks and past slot assignments. For a current
set of size `k`, insertion ranks lie in `1,…,k+1` and deletion ranks in `1,…,k`. Universe values
serve only to track element identity for storage and costs. This restriction applies to all
reachable legal histories, rather than only to automorphisms of the whole universe.
Costs compare the layouts before and after one operation, charging each moved survivor once
and charging placement or removal. Point-mass choices give deterministic policies.
Integer parameters satisfying the real slack equality are used directly, with no rounding.

Sources: Alon Itai, Alan G. Konheim, and Michael Rodeh, *A Sparse Table Implementation of
Priority Queues*, ICALP (1981); Michael A. Bender, Alex Conway, Martín Farach-Colton,
Hanna Komlós, William Kuszmaul, and Nicole Wein, *Online List Labeling: Breaking the log² n
Barrier*, FOCS (2022), arXiv:2203.02763. The black-box rank model and the convention charging
the inserted or deleted element follow the latter source. -/
noncomputable def online_list_labeling_problem (α : Type*) [LinearOrder α] (n m : ℕ)
    (hslots : n ≤ m) :
    { specification : Specification α n m //
      specification.admissible = Admissible ∧
      specification.cost = relabelingCost ∧
      specification.law = executionLaw ∧
      specification.slackRegime = SlackRegime n m ∧
      specification.linearRegime = LinearRegime } := by
  refine ⟨⟨fun policy => n ≤ m ∧ Admissible policy, relabelingCost, executionLaw,
    SlackRegime n m, LinearRegime⟩, ?_, rfl, rfl, rfl, rfl⟩
  funext policy
  exact propext (and_iff_right hslots)

-- Preserve the linked wanted's established name.
attribute [nolint defsWithUnderscore] online_list_labeling_problem

end OnlineListLabeling
