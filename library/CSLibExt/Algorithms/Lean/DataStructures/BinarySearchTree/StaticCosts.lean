/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel

/-!
# Static plan costs in the binary search tree access model

A legal plan pays at least one unit per request. Keeping the tree fixed gives a complementary
upper bound: the number of nodes on a longest root-to-leaf path bounds the cost per request,
including the unit charge at the beginning of each access. A root-to-root reshaping walk can
be prepended to the first access without imposing any cost on the empty request sequence.

## References

- John Iacono, *In pursuit of the dynamic optimality conjecture*, §1,
  <https://arxiv.org/abs/1306.0207>, for the single-pointer cost model. The bounds here use
  the normalized unit charge and allow an arbitrary initial tree.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- Every legal plan pays at least one unit for each request, in addition to its primitive
operations. -/
theorem Serves.length_le_cost {n : ℕ} {start finish : Tree n} {requests : List (Fin n)}
    {plan : List (List Primitive)} {cost : ℕ} (h : Serves start requests plan finish cost) :
    requests.length ≤ cost := by
  induction requests generalizing start plan cost with
  | nil => exact Nat.zero_le _
  | cons key requests ih =>
    cases plan with
    | nil => exact False.elim h
    | cons ops plan =>
      obtain ⟨mid, rest, _, tail, rfl⟩ := h
      have bound := ih tail
      simp only [List.length_cons]
      omega

/-- The offline minimum from any initial tree on the empty request sequence is zero. -/
theorem isOfflineMinimum_nil_iff {n : ℕ} (start : Tree n) (cost : ℕ) :
    IsOfflineMinimum start [] cost ↔ cost = 0 := by
  constructor
  · rintro ⟨⟨plan, finish, legal⟩, _⟩
    cases plan with
    | nil => exact legal.2
    | cons => exact False.elim legal
  · rintro rfl
    exact ⟨⟨[], start, rfl, rfl⟩, fun _ _ => Nat.zero_le _⟩

private theorem walk_to_mem_bounded {n : ℕ} (tree : BinaryTree (Fin n)) {key : Fin n}
    (mem : key ∈ tree) (ctx : List (Frame n)) :
    ∃ k l r ops finish visits, tree = .node k l r ∧
      Walk ops ⟨k, l, r, ctx⟩ finish visits ∧ key ∈ visits ∧
      finish.tree = (⟨k, l, r, ctx⟩ : Cursor n).tree ∧ ops.length < tree.height := by
  induction tree generalizing ctx with
  | nil => exact (mem_nil.mp mem).elim
  | node k l r ihl ihr =>
    rcases mem_node.mp mem with h | rfl | h
    · obtain ⟨p, a, b, ops, finish, visits, rfl, walk, hit, same, bound⟩ :=
        ihl h (.left k r :: ctx)
      refine ⟨k, _, r, .left :: ops, finish, k :: visits, rfl,
        .cons .left walk, List.mem_cons_of_mem _ hit, same, ?_⟩
      exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le bound (Nat.le_max_left _ _))
    · exact ⟨key, l, r, [], _, [key], rfl, .nil _, List.mem_singleton_self _, rfl,
        Nat.zero_lt_succ _⟩
    · obtain ⟨p, a, b, ops, finish, visits, rfl, walk, hit, same, bound⟩ :=
        ihr h (.right k l :: ctx)
      refine ⟨k, l, _, .right :: ops, finish, k :: visits, rfl,
        .cons .right walk, List.mem_cons_of_mem _ hit, same, ?_⟩
      exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le bound (Nat.le_max_right _ _))

/-- A request can be served without changing the tree, at normalized cost at most its
Mathlib `BinaryTree.height`. This height counts nodes, including the root; the construction
follows child edges and pays for one fewer edge than the number of visited nodes. -/
theorem exists_access_cost_le_height {n : ℕ} (start : Tree n) (key : Fin n) :
    ∃ ops, Access start key ops start ∧ ops.length + 1 ≤ start.tree.height := by
  obtain ⟨k, l, r, ops, finish, visits, root, walk, hit, same, bound⟩ :=
    walk_to_mem_bounded start.tree (start.full key) []
  exact ⟨ops, ⟨⟨k, l, r, []⟩, finish, visits, rfl, root.symm, walk, hit, same.trans root.symm⟩,
    Nat.succ_le_of_lt bound⟩

/-- Serving each request by a root-to-key path gives a plan that leaves the initial tree
unchanged and costs at most `requests.length * start.tree.height`, with unit charges included. -/
theorem exists_serves_cost_le_length_mul_height {n : ℕ} (start : Tree n) (requests : List (Fin n)) :
    ∃ plan cost, Serves start requests plan start cost ∧
      cost ≤ requests.length * start.tree.height := by
  induction requests with
  | nil => exact ⟨[], 0, ⟨rfl, rfl⟩, Nat.zero_le _⟩
  | cons key requests ih =>
    obtain ⟨ops, access, first⟩ := exists_access_cost_le_height start key
    obtain ⟨plan, cost, tail, rest⟩ := ih
    refine ⟨ops :: plan, 1 + ops.length + cost, ⟨start, cost, access, tail, rfl⟩, ?_⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A root-to-root walk of at most `budget` primitive operations, with no required visit
 to a request key. Including this walk in an access charges every operation. -/
def ReshapesWithin {n : ℕ} (start target : Tree n) (budget : ℕ) : Prop :=
  ∃ (s t : Cursor n) (ops : List Primitive) (visits : List (Fin n)),
    s.parents = [] ∧ t.parents = [] ∧ s.tree = start.tree ∧ t.tree = target.tree ∧
    Walk ops s t visits ∧ ops.length ≤ budget

private theorem append_walk_hit {n : ℕ} {s t finish : Cursor n} {first next : List Primitive}
    {before after : List (Fin n)} (walk : Walk first s t before)
    (suffix : Walk next t finish after) {key : Fin n} (hit : key ∈ after) :
    ∃ visits, Walk (first ++ next) s finish visits ∧ key ∈ visits := by
  induction walk with
  | nil => exact ⟨after, suffix, hit⟩
  | cons step _ ih =>
    obtain ⟨visits, walk, mem⟩ := ih suffix
    exact ⟨_, .cons step walk, List.mem_cons_of_mem _ mem⟩

/-- A root-to-root reshaping walk can be paid for once, as part of the first access. The least
cost from `start` is at most `requests.length * target.tree.height + budget` if `start` can
be reshaped to `target` within `budget` primitive operations. This uses the same initial tree
in both the legal plan and the minimization. -/
theorem IsOfflineMinimum.le_of_reshapesWithin {n : ℕ} {start target : Tree n}
    {requests : List (Fin n)} {budget cost : ℕ} (h : IsOfflineMinimum start requests cost)
    (reshape : ReshapesWithin start target budget) :
    cost ≤ requests.length * target.tree.height + budget := by
  cases requests with
  | nil => rw [(isOfflineMinimum_nil_iff start cost).mp h]; exact Nat.zero_le _
  | cons key requests =>
    obtain ⟨s, t, ops, visits, hs, ht, sTree, tTree, walk, hbudget⟩ := reshape
    obtain ⟨plan, cost', legal, bound⟩ :=
      exists_serves_cost_le_length_mul_height target (key :: requests)
    cases plan with
    | nil => exact False.elim legal
    | cons first tail =>
      obtain ⟨mid, rest, access, tailLegal, rfl⟩ := legal
      obtain ⟨u, v, after, hu, uTree, next, hit, vTree⟩ := access
      have roots : t = u := by
        obtain ⟨tk, tl, tr, tc⟩ := t
        obtain ⟨uk, ul, ur, uc⟩ := u
        cases ht
        cases hu
        have eq : BinaryTree.node tk tl tr = BinaryTree.node uk ul ur := tTree.trans uTree.symm
        cases eq
        rfl
      subst u
      obtain ⟨allVisits, fullWalk, hit'⟩ := append_walk_hit walk next hit
      have fullAccess : Access start key (ops ++ first) mid :=
        ⟨s, v, allVisits, hs, sTree, fullWalk, hit', vTree⟩
      have minimum : cost ≤ 1 + (ops ++ first).length + rest :=
        h.2 ⟨(ops ++ first) :: tail, target, mid, rest, fullAccess, tailLegal, rfl⟩
      simp only [List.length_append] at minimum
      omega

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
