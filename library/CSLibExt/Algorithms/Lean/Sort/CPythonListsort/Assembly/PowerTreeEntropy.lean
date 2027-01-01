/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeCost
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.PowerEntropyBound

@[expose] public section

/-!
# Entropy bound for a source-faithful PowerSort merge tree

This module is the pure bridge between the transcribed node-power arithmetic
and the implementation-independent merge-cost accounting.  A valid tree has
positive leaves laid out contiguously in source order.  Every internal label is
the actual `powerloop` result for the two aggregate child spans, and internal
labels strictly increase from a parent to each internal child.  The latter is
the min-Cartesian heap property used by Munro--Wild.

No fact about the implementation trace is assumed here.  A later bridge only
has to construct `PowerMergePlanValid` for the tree replayed from that trace.
-/

namespace CPythonListsort

namespace MergeTree

/-- The label at an internal root, if the tree is not a leaf. -/
def rootPower : MergeTree → Option Nat
  | .leaf _ => none
  | .merge power _ _ => some power

/-- Source-faithful validity of a power-labelled ordered merge tree.

`listBase` is the absolute base of the complete input, `listLength` is its
finite-width length, and `base` is the absolute base of this subtree.  The
recursive bases force the leaves to be contiguous and in source order.  At an
internal node, `power` is exactly the transcribed `powerloop` result for the
aggregate left and right spans.  The final two clauses are the strict
min-Cartesian heap condition for internal children; leaves carry no node
power. -/
def PowerValid (listBase : Nat) (listLength : PySSize) :
    Nat → MergeTree → Prop
  | base, .leaf length =>
      listBase ≤ base ∧
        base + length ≤ listBase + listLength.toNat ∧
        0 < length
  | base, .merge power left right =>
      listBase ≤ base ∧
        base + left.totalLength + right.totalLength ≤
          listBase + listLength.toNat ∧
        PowerValid listBase listLength base left ∧
        PowerValid listBase listLength (base + left.totalLength) right ∧
        ValidPowerloopInput
          (BitVec.ofNat 64 (base - listBase))
          (BitVec.ofNat 64 left.totalLength)
          (BitVec.ofNat 64 right.totalLength)
          listLength ∧
        power = powerloop
          (BitVec.ofNat 64 (base - listBase))
          (BitVec.ofNat 64 left.totalLength)
          (BitVec.ofNat 64 right.totalLength)
          listLength ∧
        (∀ childPower, left.rootPower = some childPower → power < childPower) ∧
        (∀ childPower, right.rootPower = some childPower → power < childPower)

/-- Every leaf of a valid power tree has positive length. -/
theorem PowerValid.leaf_positive
    {listBase base : Nat} {listLength : PySSize} {tree : MergeTree}
    (hvalid : tree.PowerValid listBase listLength base) :
    ∀ length ∈ tree.runLengths, 0 < length := by
  induction tree generalizing base with
  | leaf length =>
      intro candidate hcandidate
      simp only [runLengths, List.mem_singleton] at hcandidate
      subst candidate
      exact hvalid.2.2
  | merge power left right ihLeft ihRight =>
      intro length hlength
      simp only [runLengths, List.mem_append] at hlength
      rcases hlength with hleft | hright
      · exact ihLeft hvalid.2.2.1 length hleft
      · exact ihRight hvalid.2.2.2.1 length hright

/-- The exact power at an internal node is below the logarithmic inverse-size
bound for every positive leaf in that node's span. -/
theorem PowerValid.nodePower_lt_logb
    {listBase base : Nat} {listLength : PySSize}
    {power : Nat} {left right : MergeTree}
    (hvalid : PowerValid listBase listLength base (.merge power left right))
    {leafLength : Nat} (hleaf : 0 < leafLength)
    (hleafSpan : leafLength ≤ left.totalLength + right.totalLength) :
    (power : Real) <
      Real.logb 2
        ((listLength.toNat : Real) / (leafLength : Real)) + 2 := by
  rcases hvalid with
    ⟨hbase, hwithin, _hleft, _hright, hinput, hpower, _⟩
  have hspan : left.totalLength + right.totalLength ≤ listLength.toNat := by
    omega
  have lengthExact {length : Nat} (h : length ≤ left.totalLength + right.totalLength) :
      (BitVec.ofNat 64 length).toNat = length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((h.trans hspan).trans_lt listLength.isLt)]
  rw [hpower]
  apply powerloop_lt_logb_component_add_two _ _ _ _ _ hinput hleaf
  rwa [lengthExact (Nat.le_add_right _ _), lengthExact (Nat.le_add_left _ _)]

/-- The per-leaf bound holds in a valid subtree if its root depth is below
any root power and satisfies the logarithmic bound for its positive span. -/
private theorem PowerValid.leaf_depth_bound_of_root
    {listBase base : Nat} {listLength : PySSize}
    {tree : MergeTree} {depth : Nat}
    (hvalid : PowerValid listBase listLength base tree)
    (hdepth : ∀ power, tree.rootPower = some power → depth < power)
    (hspan : 0 < tree.totalLength →
      (depth : Real) ≤ Real.logb 2 ((listLength.toNat : Real) / tree.totalLength) + 2) :
    ∀ leaf ∈ tree.leavesWithDepth depth,
      (leaf.2 : Real) ≤
        Real.logb 2
          ((listLength.toNat : Real) / (leaf.1 : Real)) + 2 := by
  induction tree generalizing base depth with
  | leaf length =>
      rw [leavesWithDepth, List.forall_mem_singleton]
      exact hspan hvalid.2.2
  | merge power left right ihLeft ihRight =>
      have ⟨_, _, hleftValid, hrightValid, _, _, hleftHeap, hrightHeap⟩ := hvalid
      have hrootDepth : depth + 1 ≤ power := hdepth power rfl
      have childDepth {child : MergeTree}
          (heap : ∀ p, child.rootPower = some p → power < p) :
          ∀ p, child.rootPower = some p → depth + 1 < p :=
        fun p hp => hrootDepth.trans_lt (heap p hp)
      have childBound {length : Nat} (hle : length ≤ left.totalLength + right.totalLength)
          (hpos : 0 < length) :
          ((depth + 1 : Nat) : Real) ≤ Real.logb 2 ((listLength.toNat : Real) / length) + 2 :=
        (Nat.cast_le.mpr hrootDepth).trans (hvalid.nodePower_lt_logb hpos hle).le
      rw [leavesWithDepth, List.forall_mem_append]
      exact ⟨ihLeft hleftValid (childDepth hleftHeap) (childBound (Nat.le_add_right _ _)),
        ihRight hrightValid (childDepth hrightHeap) (childBound (Nat.le_add_left _ _))⟩

/-- Every leaf of a complete valid PowerSort tree satisfies the exact
per-leaf depth estimate used in the entropy summation.  The singleton case is
included explicitly: its only leaf has depth zero. -/
theorem PowerValid.leaf_depth_bound
    {listBase : Nat} {listLength : PySSize} {tree : MergeTree}
    (hvalid : tree.PowerValid listBase listLength listBase)
    (htotal : tree.totalLength = listLength.toNat) :
    ∀ leaf ∈ tree.leavesWithDepth 0,
      (leaf.2 : Real) ≤
        Real.logb 2
          ((listLength.toNat : Real) / (leaf.1 : Real)) + 2 := by
  apply hvalid.leaf_depth_bound_of_root
  · cases tree with
    | leaf => simp [rootPower]
    | merge power left right =>
        obtain ⟨_, _, _, _, hinput, hpower, _⟩ := hvalid
        simp only [rootPower, Option.some.injEq, forall_eq', hpower]
        exact (powerRange _ _ _ _ hinput).1
  · rw [htotal]
    intro hpos
    have hne : (listLength.toNat : Real) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    simp [div_self hne]

end MergeTree

/-- Validity of a complete PowerSort merge plan.  Empty input is represented
by `MergePlan.empty`; a nonempty input is represented by one complete ordered
tree rooted at the input base. -/
def PowerMergePlanValid (listBase : Nat) (listLength : PySSize) :
    MergePlan → Prop
  | .empty => listLength.toNat = 0
  | .tree root =>
      root.PowerValid listBase listLength listBase ∧
        root.totalLength = listLength.toNat

/-- Exact empty-input case of complete-plan validity. -/
@[simp]
theorem powerMergePlanValid_empty_iff (listBase : Nat)
    (listLength : PySSize) :
    PowerMergePlanValid listBase listLength .empty ↔
      listLength.toNat = 0 := by
  rfl

/-- Exact singleton-input case: the sole positive run covers the whole input
and incurs no internal merge. -/
@[simp]
theorem powerMergePlanValid_singleton_iff (listBase length : Nat)
    (listLength : PySSize) :
    PowerMergePlanValid listBase listLength (.tree (.leaf length)) ↔
      length = listLength.toNat ∧ 0 < length := by
  simp only [PowerMergePlanValid, MergeTree.PowerValid,
    MergeTree.totalLength]
  constructor
  · rintro ⟨⟨_, _, hpositive⟩, hlength⟩
    exact ⟨hlength, hpositive⟩
  · rintro ⟨hlength, hpositive⟩
    subst length
    omega

/-- The run lengths of a valid power plan form a positive profile of the
complete input length. -/
def PowerMergePlanValid.runProfile
    {listBase : Nat} {listLength : PySSize} {plan : MergePlan}
    (hvalid : PowerMergePlanValid listBase listLength plan) :
    RunProfile listLength.toNat where
  lengths := plan.runLengths
  sum_eq := by
    cases plan with
    | empty => simpa [MergePlan.runLengths] using hvalid.symm
    | tree root =>
        simpa [MergePlan.runLengths, MergeTree.sum_runLengths] using hvalid.2
  positive := by
    cases plan with
    | empty => simp [MergePlan.runLengths]
    | tree root =>
        simpa [MergePlan.runLengths] using hvalid.1.leaf_positive

/-- Pure Munro--Wild merge-cost bound for a complete source-faithful
PowerSort tree.  The profile is extracted from the tree itself, so the theorem
also covers the empty and singleton plans without auxiliary premises. -/
theorem PowerMergePlanValid.mergeCost_le_entropy_add_two
    {listBase : Nat} {listLength : PySSize} {plan : MergePlan}
    (hvalid : PowerMergePlanValid listBase listLength plan) :
    (plan.mergeCost : Real) ≤
      (listLength.toNat : Real) * hvalid.runProfile.entropy +
        2 * (listLength.toNat : Real) := by
  apply plan.mergeCost_le_entropy_add_two hvalid.runProfile rfl
  cases plan with
  | empty => simp [MergePlan.leavesWithDepth]
  | tree root =>
      simpa [MergePlan.leavesWithDepth] using
        hvalid.1.leaf_depth_bound hvalid.2

/-- Profile-explicit form used by bridges that already expose the formed-run
profile as a named object. -/
theorem PowerMergePlanValid.mergeCost_le_entropy_add_two_of_profile
    {listBase : Nat} {listLength : PySSize} {plan : MergePlan}
    (hvalid : PowerMergePlanValid listBase listLength plan)
    (profile : RunProfile listLength.toNat)
    (hlengths : plan.runLengths = profile.lengths) :
    (plan.mergeCost : Real) ≤
      (listLength.toNat : Real) * profile.entropy +
        2 * (listLength.toNat : Real) := by
  obtain ⟨lengths, sum_eq, positive⟩ := profile
  subst hlengths
  exact hvalid.mergeCost_le_entropy_add_two

/-- Source-order form of the same bound, `M ≤ H₂ · n + 2n`. -/
theorem PowerMergePlanValid.mergeCost_le_entropy_mul_add_two
    {listBase : Nat} {listLength : PySSize} {plan : MergePlan}
    (hvalid : PowerMergePlanValid listBase listLength plan) :
    (plan.mergeCost : Real) ≤
      hvalid.runProfile.entropy * (listLength.toNat : Real) +
        2 * (listLength.toNat : Real) := by
  simpa only [mul_comm] using hvalid.mergeCost_le_entropy_add_two

end CPythonListsort
