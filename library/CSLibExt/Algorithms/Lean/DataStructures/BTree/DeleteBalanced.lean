/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BTree

/-!
# B-tree deletion by a top-down pass

Top-down deletion for the B-trees of
`CSLibExt.Algorithms.Lean.DataStructures.BTree`, following CLRS
Section 18.3. Unlike `deleteRebuild` in the sibling module
`CSLibExt.Algorithms.Lean.DataStructures.BTree.Delete` (the declaration
`Cslib.Algorithms.Lean.BTree.deleteRebuild`), which erases the key from
the flattening and rebuilds the tree by insertion, `delete` here descends
from the root to a leaf, repairing occupancy along the way. This `delete`
is the primary deletion operation for B-trees; `deleteRebuild` is retained
as a reference implementation with the same set semantics.
Predecessor and successor keys are found by descending a single spine
(`maxKey`/`minKey`), never by flattening a subtree. Deleting a separator
key therefore traverses that spine twice: `maxKey` (dually `minKey`)
first descends the rightmost (leftmost) spine of the child to read the
predecessor (successor), and the recursive deletion then descends the
same spine again to remove it. The total is still `O(t * height)` list
cells, matching the CLRS bound up to the list representation of nodes,
but the separator case is not literally a single root-to-leaf pass.

The descent maintains the CLRS precondition that every node entered (other
than the root) holds at least `t` keys: before descending into a child with
only `t - 1` keys, `delList` either borrows a key for it from an adjacent
sibling with at least `t` keys (`borrowRight`/`borrowLeft`: the separator
moves down into the child and the sibling's nearest key moves up), or merges
the child with the separator and the sibling into one node with `2 * t - 1`
keys (`merge`). A separator key itself is deleted by promoting its
predecessor or successor when the corresponding child has at least `t`
keys, and by merging its two children otherwise. The recursion is indexed
by height (`delH`), so a merged node is deleted from at the children's
height. The public `delete` collapses the root when a root merge leaves
it with no keys and a single child, the only way the height decreases
(`delete_validRoot`).

The specifications are `flatten_delete` (the flattening of the result is
`(flatten tree).erase x`), `IsBTree.delete` (the result is ordered and
root-valid), and the height statement `delete_validRoot` (the result is
root-valid at the height of the input or one less).
-/

set_option autoImplicit false

universe u

@[expose] public section

namespace Cslib.Algorithms.Lean

namespace BTree

variable {α : Type u}

/-- **Number of keys at the root of a B-tree.** For a raw B-tree $T$, this is the length of the
key list stored at the root of $T$: the number of keys of $T$ if $T$ is a leaf, and the number of
separator keys of $T$ if $T$ is an internal node. Keys in the children are not counted. -/
public def keyCount : BTree α → Nat
  | .leaf keys => keys.length
  | .node keys _ => keys.length

/-- **Splitting off the last element of a list.** For a nonempty list $l$, the result is the pair
consisting of $l$ with its last element removed and the last element of $l$; for the empty list
there is no result. -/
def splitLast : List α → Option (List α × α)
  | [] => none
  | a :: l => some ((a :: l).dropLast, (a :: l).getLast (by simp))

private theorem splitLast_spec {l : List α} {init : List α} {last : α}
    (h : splitLast l = some (init, last)) : l = init ++ [last] := by
  cases l with
  | nil => simp [splitLast] at h
  | cons a l =>
      simp only [splitLast, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.dropLast_append_getLast]

private theorem splitLast_concat {init : List α} {last : α} :
    splitLast (init ++ [last]) = some (init, last) := by
  cases init with
  | nil => rfl
  | cons a l => exact congrArg some (Prod.ext (List.dropLast_concat (l₁ := a :: l)) (by simp))

/-- **Rightmost key of a B-tree.** For a tree $T$, the rightmost key of $T$ is an optional key
defined by descending the rightmost spine: for a leaf it is the last of its keys (none if the
leaf has no keys); for an internal node with at least one child it is the rightmost key of its
last child; for an internal node with no children it is the last of its separator keys (none
if there are none).

If $T$ satisfies the structural B-tree invariant for a minimum degree $t \ge 2$ and has at least
one key at its root, the rightmost key exists and is the last key of the inorder flattening of
$T$, so on an ordered tree it is the greatest key. Each step splits a child list of length at
most $2t$, so on a valid tree of height $h$ the descent costs $O(t h)$, without computing the
flattening. -/
def maxKey : BTree α → Option α
  | .leaf keys => keys.getLast?
  | .node keys children =>
      match h : splitLast children with
      | some (_, last) => maxKey last
      | none => keys.getLast?
termination_by tree => sizeOf tree
decreasing_by
  have hmem : last ∈ children := by
    rw [splitLast_spec h]
    simp
  have hlt := List.sizeOf_lt_of_mem hmem
  rw [BTree.node.sizeOf_spec]
  omega

private theorem maxKey_leaf {keys : List α} :
    maxKey (.leaf keys : BTree α) = keys.getLast? := by
  rw [maxKey]

private theorem maxKey_node_concat {keys : List α} {init : List (BTree α)} {last : BTree α} :
    maxKey (.node keys (init ++ [last])) = maxKey last := by
  conv_lhs => rw [maxKey]
  rw [splitLast_concat]

/-- **Leftmost key of a B-tree.** For a tree $T$, the leftmost key of $T$ is an optional key
defined by descending the leftmost spine: for a leaf it is the first of its keys (none if the
leaf has no keys); for an internal node with at least one child it is the leftmost key of its
first child; for an internal node with no children it is the first of its separator keys (none
if there are none).

If $T$ satisfies the structural B-tree invariant for a minimum degree $t \ge 2$ and has at least
one key at its root, the leftmost key exists and is the first key of the inorder flattening of
$T$, so on an ordered tree it is the least key. -/
def minKey : BTree α → Option α
  | .leaf keys => keys.head?
  | .node keys children =>
      match children with
      | child :: _ => minKey child
      | [] => keys.head?

/-- **Merging two B-tree nodes around a separator.** Given a key $s$ and trees $L$ and $R$, the
merge of $L$ and $R$ around $s$ is defined as follows. If $L$ and $R$ are leaves with key lists
$k_1$ and $k_2$, it is the leaf with keys $k_1$, then $s$, then $k_2$. If $L$ and $R$ are internal
nodes with key lists $k_1, k_2$ and child lists $c_1, c_2$, it is the internal node with keys
$k_1$, then $s$, then $k_2$, and children $c_1$ followed by $c_2$. In every other case it is $L$.

In deletion from a B-tree of minimum degree $t$, it is applied to two trees of the same height
that each hold $t - 1$ keys at the root, so the merged node holds $2t - 1$ keys. -/
def merge (sep : α) : BTree α → BTree α → BTree α
  | .leaf ks1, .leaf ks2 => .leaf (ks1 ++ sep :: ks2)
  | .node ks1 cs1, .node ks2 cs2 => .node (ks1 ++ sep :: ks2) (cs1 ++ cs2)
  | tree, _ => tree

/-- **Borrowing a key from the right sibling.** Given a tree $c$ (the child), a separator key $k$
and a tree $s$ (the right sibling) such that $c$ and $s$ are both leaves or both internal nodes,
$s$ has at least one key, and, when they are internal nodes, $s$ has at least one child: $k$
becomes the last key of $c$, the first key of $s$ is removed from $s$ and becomes the new
separator, and, for internal nodes, the first child of $s$ is removed from $s$ and becomes the
last child of $c$. The result is the triple of the new child, the new separator and the new
sibling. In every other case the result is the unchanged triple $(c, k, s)$. -/
def borrowRight : BTree α → α → BTree α → BTree α × α × BTree α
  | .leaf ks, sep, .leaf (s0 :: ss) => (.leaf (ks ++ [sep]), s0, .leaf ss)
  | .node ks cs, sep, .node (s0 :: ss) (sc0 :: scs) =>
      (.node (ks ++ [sep]) (cs ++ [sc0]), s0, .node ss scs)
  | child, sep, sib => (child, sep, sib)

/-- **Borrowing a key from the left sibling.** Given a tree $s$ (the left sibling), a separator key
$k$ and a tree $c$ (the child) such that $s$ and $c$ are both leaves or both internal nodes, $s$
has at least one key, and, when they are internal nodes, $s$ has at least one child: the last key
of $s$ is removed from $s$ and becomes the new separator, $k$ becomes the first key of $c$, and,
for internal nodes, the last child of $s$ is removed from $s$ and becomes the first child of $c$.
The result is the triple of the new sibling, the new separator and the new child. In every other
case the result is the unchanged triple $(s, k, c)$. -/
def borrowLeft : BTree α → α → BTree α → BTree α × α × BTree α
  | .leaf ks, sep, .leaf kc =>
      match splitLast ks with
      | some (init, last) => (.leaf init, last, .leaf (sep :: kc))
      | none => (.leaf ks, sep, .leaf kc)
  | .node ks cs, sep, .node kc cc =>
      match splitLast ks, splitLast cs with
      | some (iks, last), some (ics, clast) =>
          (.node iks ics, last, .node (sep :: kc) (clast :: cc))
      | _, _ => (.node ks cs, sep, .node kc cc)
  | sib, sep, child => (sib, sep, child)

/-- **Deletion within a B-tree node.** Let $D$ be an operation that deletes a key from a tree, let
$t$ be a natural number, let $x$ be a key of a linearly ordered key type, and write $|c|$ for the
number of keys stored at the root of a tree $c$. Deleting $x$ within a node with separator list
$K$ and child list $C$, using $D$ on children, produces a new separator list and a new child list.
Write $k$ for the first separator, $c$ for the first child, and $K'$ and $C'$ for the remaining
separators and children.

If $K$ is empty and $C$ is nonempty, $D$ deletes $x$ from the first child and nothing else
changes; if both are empty, so is the result.

If $x < k$ and either $|c| \ge t$ or $C'$ is empty, $D$ deletes $x$ from $c$. Otherwise let $s$
be the first tree of $C'$. If $|s| \ge t$, borrowing for $c$ from its right sibling $s$ with
separator $k$ gives $(c', k', s')$, which replace $c$, $k$ and $s$, and $D$ deletes $x$ from $c'$.
If $|s| < t$, the trees $c$ and $s$ are merged with $k$ into one tree, which replaces $c$ and $s$,
$k$ is dropped from the separators, and $D$ deletes $x$ from the merged tree.

If $k < x$, $K'$ is empty and $C'$ consists of a single tree $l$: if $|l| \ge t$, $D$ deletes $x$
from $l$; otherwise, if $|c| \ge t$, borrowing for $l$ from its left sibling $c$ with separator
$k$ gives $(c', k', l')$, which replace $c$, $k$ and $l$, and $D$ deletes $x$ from $l'$;
otherwise the result has no separators and a single child, obtained by applying $D$ to delete $x$
from the merge of $c$ and $l$ with $k$. If $k < x$ and $K'$ is nonempty, $k$ and $c$ are kept
and the deletion continues recursively within $K'$ and $C'$.

If $x = k$ and $C'$ is nonempty with first tree $r$: if $|c| \ge t$, the key $p$ found by
descending the rightmost spine of $c$ (following last children down to a leaf or to an internal
node without children, and taking the last key there) replaces $k$ and $D$ deletes $p$ from $c$;
otherwise, if $|r| \ge t$, the key $q$ found by descending the leftmost spine of $r$ (following
first children in the same way and taking the first key there) replaces $k$ and $D$ deletes $q$
from $r$; otherwise $c$ and $r$ are merged with $k$ into one tree, which replaces $c$ and $r$,
$k$ is dropped from the separators, and $D$ deletes $x$ from the merged tree.

In every remaining case (a shape of the separator and child lists not covered above, or a spine
descent that ends at a node with no keys) the lists are returned unchanged. -/
def delList [LinearOrder α] (delChild : α → BTree α → BTree α) (t : Nat)
    (x : α) : List α → List (BTree α) → List α × List (BTree α)
  | [], child :: children => ([], delChild x child :: children)
  | [], [] => ([], [])
  | key :: keys, child :: children =>
      if x < key then
        if t ≤ keyCount child then (key :: keys, delChild x child :: children)
        else
          match children with
          | sib :: rest =>
              if t ≤ keyCount sib then
                let (child', sep', sib') := borrowRight child key sib
                (sep' :: keys, delChild x child' :: sib' :: rest)
              else (keys, delChild x (merge key child sib) :: rest)
          | [] => (key :: keys, delChild x child :: children)
      else if key < x then
        match keys, children with
        | [], [last] =>
            if t ≤ keyCount last then ([key], [child, delChild x last])
            else if t ≤ keyCount child then
              let (child', sep', last') := borrowLeft child key last
              ([sep'], [child', delChild x last'])
            else ([], [delChild x (merge key child last)])
        | _ :: _, _ =>
            let (keys', children') := delList delChild t x keys children
            (key :: keys', child :: children')
        | _, _ => (key :: keys, child :: children)
      else
        match children with
        | rchild :: rest =>
            if t ≤ keyCount child then
              match maxKey child with
              | some p => (p :: keys, delChild p child :: rchild :: rest)
              | none => (key :: keys, child :: children)
            else if t ≤ keyCount rchild then
              match minKey rchild with
              | some s => (s :: keys, child :: delChild s rchild :: rest)
              | none => (key :: keys, child :: children)
            else (keys, delChild x (merge key child rchild) :: rest)
        | [] => (key :: keys, child :: children)
  | keys, children => (keys, children)

/-- **Height-indexed B-tree deletion.** Given a height $h$, a minimum degree $t$, a key $x$ of a
linearly ordered key type and a tree $T$, the result is defined as follows. If $T$ is a leaf, the
result is the leaf whose key list is that of $T$ with the first occurrence of $x$ erased,
whatever $h$ is. If $T$ is an internal node and $h = 0$, the result is $T$. If $T$ is an internal
node and $h = n + 1$, the result is the internal node whose separator and child lists are
obtained by deletion of $x$ within the node of $T$ (with minimum degree $t$), where deletion from
a child is height-indexed deletion with minimum degree $t$ at height $n$.

The correctness specification only covers heights that match the shape of the tree. -/
def delH [LinearOrder α] : Nat → Nat → α → BTree α → BTree α
  | 0, _, x, .leaf keys => .leaf (keys.erase x)
  | 0, _, _, .node keys children => .node keys children
  | _ + 1, _, x, .leaf keys => .leaf (keys.erase x)
  | h + 1, t, x, .node keys children =>
      match delList (delH h t) t x keys children with
      | (keys', children') => .node keys' children'

/-- **Height of a B-tree along first children.** The height of a B-tree is computed by
following first children: a leaf has height $0$, an internal node with no children has height
$0$, and an internal node whose first child is $c$ has height one more than the height of $c$.

If a tree satisfies the B-tree structural invariant (or the root invariant) at height $h$,
then this height equals $h$. -/
public def treeHeight : BTree α → Nat
  | .leaf _ => 0
  | .node _ children =>
      match children with
      | [] => 0
      | child :: _ => treeHeight child + 1

/-- **Top-down B-tree deletion.** Deleting a key $x$ of a linearly ordered key type from a tree $T$
with minimum degree $t$ applies height-indexed deletion of $x$ with minimum degree $t$ to $T$ at
the height of $T$, where the height of a leaf, or of an internal node without children, is $0$,
and the height of any other internal node is one more than the height of its first child. If the
outcome is an internal node with no keys and exactly one child, the result is that child;
otherwise the result is the outcome itself.

This follows the top-down deletion of CLRS Section 18.3. -/
public def delete [LinearOrder α] (t : Nat) (x : α) (tree : BTree α) :
    BTree α :=
  match delH (treeHeight tree) t x tree with
  | .node [] [child] => child
  | other => other

/-- Deprecated alias for `delete`. Kept so existing references to
`BTree.deleteBal` keep elaborating; new code should use `delete`. -/
@[deprecated "use Cslib.Algorithms.Lean.BTree.delete instead"
  (since := "2026-10-12")]
public def deleteBal [LinearOrder α] (t : Nat) (x : α) (tree : BTree α) :
    BTree α :=
  delete t x tree

private theorem keyCount_ge_of_valid {t mink h : Nat} {tree : BTree α}
    (hv : Valid t mink h tree) : mink ≤ keyCount tree := by
  cases hv <;> assumption

private theorem valid_of_keyCount {t mink mink' h : Nat} {tree : BTree α}
    (hv : Valid t mink h tree) (hle : mink' ≤ keyCount tree) :
    Valid t mink' h tree := by
  cases hv with
  | leaf hlo hhi => exact Valid.leaf hle hhi
  | node hlo hhi hlen hch => exact Valid.node hle hhi hlen hch

/-- On a valid tree of minimum degree `t ≥ 2` with a key at its root, the rightmost-spine
descent `maxKey` finds the last key of the flattening. -/
private theorem exists_maxKey_flatten {t : Nat} (ht : 2 ≤ t) {h mink : Nat} {tree : BTree α}
    (hv : Valid t mink h tree) (hkc : 0 < keyCount tree) :
    ∃ init p, maxKey tree = some p ∧ flatten tree = init ++ [p] := by
  induction h generalizing mink tree with
  | zero =>
      cases hv with
      | @leaf _ keys _ _ =>
          obtain rfl | ⟨init, p, rfl⟩ := keys.eq_nil_or_concat'
          · simp [keyCount] at hkc
          · exact ⟨init, p, by simp [maxKey_leaf], by simp⟩
  | succ h ih =>
      cases hv with
      | @node _ _ keys children _ _ hlen hch =>
          obtain rfl | ⟨cs, c, rfl⟩ := children.eq_nil_or_concat'
          · simp at hlen
          obtain rfl | ⟨ks, k, rfl⟩ := keys.eq_nil_or_concat'
          · simp [keyCount] at hkc
          have hc := hch c (by simp)
          have hc' := keyCount_ge_of_valid hc
          obtain ⟨init, p, hmk, hfl⟩ := ih hc (by omega)
          refine ⟨flatten (.node ks cs) ++ k :: init, p, by rw [maxKey_node_concat, hmk], ?_⟩
          rw [flatten_node_append_cons (by simpa using hlen), flatten_node_nil, hfl]
          simp

/-- On a valid tree of minimum degree `t ≥ 2` with a key at its root, the leftmost-spine
descent `minKey` finds the first key of the flattening. -/
private theorem exists_minKey_flatten {t : Nat} (ht : 2 ≤ t) {h mink : Nat} {tree : BTree α}
    (hv : Valid t mink h tree) (hkc : 0 < keyCount tree) :
    ∃ s rest, minKey tree = some s ∧ flatten tree = s :: rest := by
  induction h generalizing mink tree with
  | zero =>
      cases hv with
      | @leaf _ keys _ _ =>
          rcases keys with _ | ⟨k, ks⟩
          · simp [keyCount] at hkc
          · exact ⟨k, ks, rfl, flatten_leaf⟩
  | succ h ih =>
      cases hv with
      | @node _ _ keys children _ _ hlen hch =>
          rcases children with _ | ⟨c, cs⟩
          · simp at hlen
          rcases keys with _ | ⟨k, ks⟩
          · simp [keyCount] at hkc
          have hc := hch c (by simp)
          have hc' := keyCount_ge_of_valid hc
          obtain ⟨s, rest, hmk, hfl⟩ := ih hc (by omega)
          exact ⟨s, rest ++ k :: flatten (.node ks cs), hmk, by simp [hfl]⟩

/-- Let `t ≥ 2`, and let `a` and `b` be valid trees of minimum degree `t` and height `h` with
at least `t - 1` and fewer than `t` keys at each root. Then `merge sep a b` is valid at height
`h` with at least `t` keys at its root, and its flattening is that of `a`, then `sep`, then that
of `b`. -/
private theorem merge_spec {t h : Nat} (ht : 2 ≤ t) {sep : α} {a b : BTree α}
    (ha : Valid t (t - 1) h a) (hb : Valid t (t - 1) h b)
    (hka : ¬ t ≤ keyCount a) (hkb : ¬ t ≤ keyCount b) :
    Valid t t h (merge sep a b) ∧
      flatten (merge sep a b) = flatten a ++ sep :: flatten b := by
  cases ha with
  | leaf hloA hhiA =>
      cases hb with
      | leaf hloB hhiB =>
          simp only [keyCount] at hka hkb
          exact ⟨.leaf (by simp; omega) (by simp; omega), by simp [merge]⟩
  | node hloA hhiA hlenA hchA =>
      cases hb with
      | node hloB hhiB hlenB hchB =>
          simp only [keyCount] at hka hkb
          exact ⟨.node (by simp; omega) (by simp; omega) (by simp; omega)
            (List.forall_mem_append.2 ⟨hchA, hchB⟩), flatten_node_append_cons hlenA⟩

/-- Let `t ≥ 2`, and let `child` and `sib` be valid trees of minimum degree `t` and height `h`
with at least `t - 1` keys at each root, where `child` has fewer than `t` keys at its root and
`sib` at least `t`. If `borrowRight child sep sib = (c, k, s)`, then `c` and `s` are valid at
height `h`, with at least `t` and `t - 1` keys at their roots, and there is a list `m` such that
`c` flattens to the flattening of `child`, then `sep`, then `m`, and `sib` flattens to `m`, then
`k`, then the flattening of `s`. -/
private theorem borrowRight_spec {t h : Nat} (ht : 2 ≤ t) {child sib c s : BTree α} {sep k : α}
    (hchild : Valid t (t - 1) h child) (hsib : Valid t (t - 1) h sib)
    (hkc : ¬ t ≤ keyCount child) (hks : t ≤ keyCount sib)
    (hb : borrowRight child sep sib = (c, k, s)) :
    Valid t t h c ∧ Valid t (t - 1) h s ∧
      ∃ m, flatten c = flatten child ++ sep :: m ∧ flatten sib = m ++ k :: flatten s := by
  cases hchild with
  | leaf hloC hhiC =>
      cases hsib with
      | @leaf _ kss hloS hhiS =>
          rcases kss with _ | ⟨s0, ss⟩ <;>
            simp only [keyCount, List.length_cons, List.length_nil] at hkc hks hloS hhiS
          · omega
          · cases hb
            exact ⟨.leaf (by simp; omega) (by simp; omega), .leaf (by omega) (by omega),
              [], by simp, by simp⟩
  | node hloC hhiC hlenC hchC =>
      cases hsib with
      | @node _ _ kss css hloS hhiS hlenS hchS =>
          rcases kss with _ | ⟨s0, ss⟩ <;> rcases css with _ | ⟨sc0, scs⟩ <;>
            simp only [keyCount, List.length_cons, List.length_nil] at hkc hks hloS hhiS hlenS
          any_goals omega
          cases hb
          obtain ⟨hv0, hvS⟩ := List.forall_mem_cons.1 hchS
          exact ⟨.node (by simp; omega) (by simp; omega) (by simp; omega)
            (List.forall_mem_append.2 ⟨hchC, by simpa using hv0⟩),
            .node (by omega) (by omega) (by omega) hvS, flatten sc0,
            by rw [flatten_node_append_cons hlenC, flatten_node_nil], flatten_node_cons⟩

/-- Let `t ≥ 2`, and let `sib` and `child` be valid trees of minimum degree `t` and height `h`
with at least `t - 1` keys at each root, where `sib` has at least `t` keys at its root and
`child` fewer than `t`. If `borrowLeft sib sep child = (s, k, c)`, then `s` and `c` are valid at
height `h`, with at least `t - 1` and `t` keys at their roots, and there is a list `m` such that
`sib` flattens to the flattening of `s`, then `k`, then `m`, and `c` flattens to `m`, then
`sep`, then the flattening of `child`. -/
private theorem borrowLeft_spec {t h : Nat} (ht : 2 ≤ t) {sib child s c : BTree α} {sep k : α}
    (hsib : Valid t (t - 1) h sib) (hchild : Valid t (t - 1) h child)
    (hks : t ≤ keyCount sib) (hkc : ¬ t ≤ keyCount child)
    (hb : borrowLeft sib sep child = (s, k, c)) :
    Valid t (t - 1) h s ∧ Valid t t h c ∧
      ∃ m, flatten sib = flatten s ++ k :: m ∧ flatten c = m ++ sep :: flatten child := by
  cases hsib with
  | @leaf _ kss hloS hhiS =>
      cases hchild with
      | leaf hloC hhiC =>
          obtain rfl | ⟨init, last, rfl⟩ := kss.eq_nil_or_concat' <;>
            simp only [keyCount, List.length_append, List.length_cons, List.length_nil]
              at hkc hks hloS hhiS
          · omega
          · rw [borrowLeft, splitLast_concat] at hb
            cases hb
            exact ⟨.leaf (by omega) (by omega), .leaf (by simp; omega) (by simp; omega),
              [], by simp, by simp⟩
  | @node _ _ kss css hloS hhiS hlenS hchS =>
      cases hchild with
      | node hloC hhiC hlenC hchC =>
          obtain rfl | ⟨iks, last, rfl⟩ := kss.eq_nil_or_concat' <;>
            obtain rfl | ⟨ics, clast, rfl⟩ := css.eq_nil_or_concat' <;>
            simp only [keyCount, List.length_append, List.length_cons, List.length_nil]
              at hkc hks hloS hhiS hlenS
          any_goals omega
          rw [borrowLeft, splitLast_concat, splitLast_concat] at hb
          cases hb
          obtain ⟨hvI, hvL⟩ := List.forall_mem_append.1 hchS
          exact ⟨.node (by omega) (by omega) (by omega) hvI,
            .node (by simp; omega) (by simp; omega) (by simp; omega)
              (List.forall_mem_cons.2 ⟨by simpa using hvL, hchC⟩), flatten clast,
            by rw [flatten_node_append_cons (by omega), flatten_node_nil], flatten_node_cons⟩

private theorem ordered_child_of_node [LT α] {keys : List α}
    {children : List (BTree α)} {child : BTree α} (hmem : child ∈ children)
    (h : Ordered (.node keys children)) : Ordered child := by
  have hpair : (flatten (.node keys children)).Pairwise (· < ·) := h
  exact pairwise_flatten_of_mem hmem hpair

private theorem ordered_node_cons_parts [LT α] {key : α} {keys : List α}
    {child : BTree α} {children : List (BTree α)}
    (h : Ordered (.node (key :: keys) (child :: children))) :
    (flatten child).Pairwise (· < ·) ∧ (∀ y ∈ flatten child, y < key) ∧
      (∀ y ∈ flatten (.node keys children), key < y) ∧
      Ordered (.node keys children) := by
  have hpair : (flatten child ++
      key :: flatten (.node keys children)).Pairwise (· < ·) := by
    have h' : (flatten (.node (key :: keys) (child :: children))).Pairwise
        (· < ·) := h
    rwa [flatten_node_cons] at h'
  rw [List.pairwise_append] at hpair
  obtain ⟨hpC, hpRest, hcross⟩ := hpair
  rw [List.pairwise_cons] at hpRest
  exact ⟨hpC, fun y hy => hcross y hy key List.mem_cons_self, hpRest.1,
    hpRest.2⟩

private theorem exists_flatten_tail {keys : List α} {cs : List (BTree α)}
    (hlen : cs.length = keys.length) :
    ∃ T : List α, ∀ (c : BTree α),
      flatten (.node keys (c :: cs)) = flatten c ++ T := by
  cases keys with
  | nil =>
      cases cs with
      | nil => exact ⟨[], fun c => by simp [flatten_node_nil]⟩
      | cons _ _ => simp at hlen
  | cons k ks =>
      exact ⟨k :: flatten (.node ks cs), fun c => flatten_node_cons⟩

private theorem erase_append_of_lt [LinearOrder α] {x : α} {l r : List α} (h : ∀ y ∈ r, x < y) :
    (l ++ r).erase x = l.erase x ++ r := by
  have hx : x ∉ r := fun hx => lt_irrefl x (h x hx)
  rw [List.erase_append]
  split_ifs with hl
  · rfl
  · rw [List.erase_of_not_mem hx, List.erase_of_not_mem hl]

private theorem erase_append_of_gt [LinearOrder α] {x : α} {l r : List α} (h : ∀ y ∈ l, y < x) :
    (l ++ r).erase x = l ++ r.erase x :=
  List.erase_append_right _ fun hx => lt_irrefl x (h x hx)

private theorem treeHeight_of_valid {t mink h : Nat} {tree : BTree α} (hv : Valid t mink h tree) :
    treeHeight tree = h := by
  induction h generalizing mink tree with
  | zero => cases hv; rfl
  | succ h ih =>
      cases hv with
      | @node _ _ _ children _ _ hlen hch =>
          rcases children with _ | ⟨c, cs⟩
          · simp at hlen
          · exact congrArg (· + 1) (ih (hch c (by simp)))

private theorem treeHeight_of_validRoot {t h : Nat} {tree : BTree α}
    (hv : ValidRoot t h tree) : treeHeight tree = h := by
  obtain ⟨mink, hv'⟩ := hv.valid
  exact treeHeight_of_valid hv'

/-- The specification required of child deletion in `delList`: applied to a
tree of height `h` holding at least `t` keys at its root, it erases the key
from the flattening and returns a tree whose root may drop to `t - 1` keys. -/
private def DelChildSpec [LinearOrder α] (t h : Nat)
    (delChild : α → BTree α → BTree α) : Prop :=
  ∀ (tree : BTree α), Valid t t h tree → Ordered tree → ∀ (y : α),
    flatten (delChild y tree) = (flatten tree).erase y ∧
      Valid t (t - 1) h (delChild y tree)

private theorem delList_spec [LinearOrder α] {t h : Nat} (ht : 2 ≤ t)
    {delChild : α → BTree α → BTree α} {x : α} (hdel : DelChildSpec t h delChild)
    {keys : List α} {children : List (BTree α)} (hlen : children.length = keys.length + 1)
    (hvalid : ∀ child ∈ children, Valid t (t - 1) h child) (hOrd : Ordered (.node keys children))
    (hne : keys ≠ []) :
    (delList delChild t x keys children).2.length =
        (delList delChild t x keys children).1.length + 1 ∧
      keys.length - 1 ≤ (delList delChild t x keys children).1.length ∧
      (delList delChild t x keys children).1.length ≤ keys.length ∧
      (∀ child ∈ (delList delChild t x keys children).2, Valid t (t - 1) h child) ∧
      flatten (.node (delList delChild t x keys children).1
        (delList delChild t x keys children).2) = (flatten (.node keys children)).erase x := by
  fun_induction delList delChild t x keys children with
  | case1 | case2 => exact absurd rfl hne
  -- `x < key`: delete from the first child, after a borrow or a merge if it has under `t` keys.
  | case3 key keys child children hlt hc =>
      obtain ⟨hv, hvT⟩ := List.forall_mem_cons.1 hvalid
      obtain ⟨hp, -, hgt, -⟩ := ordered_node_cons_parts hOrd
      obtain ⟨hf, hv'⟩ := hdel child (valid_of_keyCount hv hc) hp x
      refine ⟨by simpa using hlen, by simp, le_rfl, List.forall_mem_cons.2 ⟨hv', hvT⟩, ?_⟩
      rw [flatten_node_cons, flatten_node_cons, hf, erase_append_of_lt]
      exact List.forall_mem_cons.2 ⟨hlt, fun y hy => lt_trans hlt (hgt y hy)⟩
  | case4 key keys child hlt hc sib rest hs c k s hb =>
      obtain ⟨hv, hv2, hvT⟩ := by simpa only [List.forall_mem_cons] using hvalid
      obtain ⟨-, -, hgt, -⟩ := ordered_node_cons_parts hOrd
      obtain ⟨T, hT⟩ := exists_flatten_tail (keys := keys) (cs := rest) (by simpa using hlen)
      obtain ⟨hvc, hvs, m, hfc, hfs⟩ := borrowRight_spec ht hv hv2 hc hs hb
      have e : flatten (.node (key :: keys) (child :: sib :: rest)) =
          flatten c ++ k :: (flatten s ++ T) := by simp [hT, hfc, hfs]
      rw [Ordered, e, List.pairwise_append] at hOrd
      obtain ⟨hf, hv'⟩ := hdel c hvc hOrd.1 x
      refine ⟨by simpa using hlen, by simp, le_rfl,
        List.forall_mem_cons.2 ⟨hv', List.forall_mem_cons.2 ⟨hvs, hvT⟩⟩, ?_⟩
      rw [e, flatten_node_cons, hT, hf, erase_append_of_lt]
      intro y hy
      refine lt_trans hlt (hgt y ?_)
      rw [hT, hfs]
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      tauto
  | case5 key keys child hlt hc sib rest hs =>
      obtain ⟨hv, hv2, hvT⟩ := by simpa only [List.forall_mem_cons] using hvalid
      obtain ⟨-, -, hgt, -⟩ := ordered_node_cons_parts hOrd
      obtain ⟨T, hT⟩ := exists_flatten_tail (keys := keys) (cs := rest) (by simpa using hlen)
      obtain ⟨hvm, hfm⟩ := merge_spec (sep := key) ht hv hv2 hc hs
      have e : flatten (.node (key :: keys) (child :: sib :: rest)) =
          flatten (merge key child sib) ++ T := by simp [hT, hfm]
      rw [Ordered, e, List.pairwise_append] at hOrd
      obtain ⟨hf, hv'⟩ := hdel _ hvm hOrd.1 x
      refine ⟨by simpa using hlen, by simp, by simp, List.forall_mem_cons.2 ⟨hv', hvT⟩, ?_⟩
      rw [e, hT, hf, erase_append_of_lt]
      exact fun y hy => lt_trans hlt (hgt y (by rw [hT]; exact List.mem_append_right _ hy))
  | case6 => simp at hlen
  -- `key < x`, one separator: likewise for the last child.
  | case7 key child _ hgt last hc =>
      obtain ⟨hv, hv2, -⟩ := by simpa only [List.forall_mem_cons] using hvalid
      obtain ⟨-, hlt, -, hp⟩ := ordered_node_cons_parts hOrd
      rw [Ordered, flatten_node_nil] at hp
      obtain ⟨hf, hv'⟩ := hdel last (valid_of_keyCount hv2 hc) hp x
      refine ⟨rfl, by simp, le_rfl, by simp [*], ?_⟩
      rw [flatten_node_pair, flatten_node_pair, hf,
        erase_append_of_gt fun y hy => lt_trans (hlt y hy) hgt,
        List.erase_cons_tail (not_beq_of_ne (ne_of_lt hgt))]
  | case8 key child _ hgt last hs hc s k c hb =>
      obtain ⟨hv, hv2, -⟩ := by simpa only [List.forall_mem_cons] using hvalid
      obtain ⟨-, hlt, -, -⟩ := ordered_node_cons_parts hOrd
      obtain ⟨hvs, hvc, m, hfs, hfc⟩ := borrowLeft_spec ht hv hv2 hc hs hb
      have e : flatten (.node [key] [child, last]) = flatten s ++ k :: flatten c := by
        rw [flatten_node_pair, hfc, hfs]; simp
      rw [Ordered, e, List.pairwise_append, List.pairwise_cons] at hOrd
      obtain ⟨hf, hv'⟩ := hdel c hvc hOrd.2.1.2 x
      have hk : k < x := lt_trans (hlt k (by simp [hfs])) hgt
      refine ⟨rfl, by simp, le_rfl, by simp [*], ?_⟩
      rw [e, flatten_node_pair, hf, erase_append_of_gt fun y hy =>
        lt_trans (hlt y (by rw [hfs]; exact List.mem_append_left _ hy)) hgt,
        List.erase_cons_tail (not_beq_of_ne (ne_of_lt hk))]
  | case9 key child _ hgt last hs hc =>
      obtain ⟨hv, hv2, -⟩ := by simpa only [List.forall_mem_cons] using hvalid
      obtain ⟨hvm, hfm⟩ := merge_spec (sep := key) ht hv hv2 hc hs
      rw [Ordered, flatten_node_pair, ← hfm] at hOrd
      obtain ⟨hf, hv'⟩ := hdel _ hvm hOrd x
      refine ⟨rfl, by simp, by simp, by simp [*], ?_⟩
      rw [flatten_node_nil, flatten_node_pair, hf, hfm]
  -- `key < x`, more separators: recurse on the remaining separators and children.
  | case10 key child children _ hgt k ks keys' children' heq ih =>
      obtain ⟨hv, hvT⟩ := List.forall_mem_cons.1 hvalid
      obtain ⟨-, hlt, -, hp⟩ := ordered_node_cons_parts hOrd
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by simpa using hlen) hvT hp (by simp)
      simp only [List.length_cons] at h2 h3 ⊢
      refine ⟨by omega, by omega, by omega, List.forall_mem_cons.2 ⟨hv, h4⟩, ?_⟩
      rw [flatten_node_cons, flatten_node_cons, h5,
        erase_append_of_gt fun y hy => lt_trans (hlt y hy) hgt,
        List.erase_cons_tail (not_beq_of_ne (ne_of_lt hgt))]
  | case11 key keys child children _ _ h1 h2 =>
      rcases keys with _ | ⟨k, ks⟩
      · obtain ⟨last, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hlen)
        exact (h2 last rfl rfl).elim
      · exact (h1 k ks rfl).elim
  -- `key = x`: promote its predecessor or successor, or merge its two children.
  | case12 key keys child h1 h2 r rest hc p hp =>
      obtain rfl := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      obtain ⟨hv, hvT⟩ := List.forall_mem_cons.1 hvalid
      obtain ⟨hpc, hlt, -, -⟩ := ordered_node_cons_parts hOrd
      obtain ⟨init, q, hq, hfl⟩ := exists_maxKey_flatten ht hv (by omega)
      cases hp.symm.trans hq
      obtain ⟨hf, hv'⟩ := hdel child (valid_of_keyCount hv hc) hpc p
      refine ⟨by simpa using hlen, by simp, le_rfl, List.forall_mem_cons.2 ⟨hv', hvT⟩, ?_⟩
      rw [hfl, List.pairwise_append] at hpc
      rw [flatten_node_cons, flatten_node_cons, erase_append_of_gt hlt, hf, hfl,
        erase_append_of_gt fun y hy => hpc.2.2 y hy p (by simp)]
      simp
  | case13 key keys child h1 h2 r rest hc hp =>
      obtain ⟨_, _, hq, -⟩ := exists_maxKey_flatten ht (hvalid child (by simp)) (by omega)
      cases hp.symm.trans hq
  | case14 key keys child h1 h2 r rest hc hr s hs =>
      obtain rfl := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      obtain ⟨hv, hv2, hvT⟩ := by simpa only [List.forall_mem_cons] using hvalid
      obtain ⟨-, hlt, -, hpr⟩ := ordered_node_cons_parts hOrd
      obtain ⟨T, hT⟩ := exists_flatten_tail (keys := keys) (cs := rest) (by simpa using hlen)
      obtain ⟨q, restF, hq, hfr⟩ := exists_minKey_flatten ht hv2 (by omega)
      cases hs.symm.trans hq
      obtain ⟨hf, hv'⟩ := hdel r (valid_of_keyCount hv2 hr) (ordered_child_of_node (by simp) hpr) s
      refine ⟨by simpa using hlen, by simp, le_rfl,
        List.forall_mem_cons.2 ⟨hv, List.forall_mem_cons.2 ⟨hv', hvT⟩⟩, ?_⟩
      rw [flatten_node_cons, flatten_node_cons, erase_append_of_gt hlt, hT, hT, hf, hfr]
      simp
  | case15 key keys child h1 h2 r rest hc hr hs =>
      obtain ⟨_, _, hq, -⟩ := exists_minKey_flatten ht (hvalid r (by simp)) (by omega)
      cases hs.symm.trans hq
  | case16 key keys child h1 h2 r rest hc hr =>
      obtain rfl := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      obtain ⟨hv, hv2, hvT⟩ := by simpa only [List.forall_mem_cons] using hvalid
      obtain ⟨-, -, hgt, -⟩ := ordered_node_cons_parts hOrd
      obtain ⟨T, hT⟩ := exists_flatten_tail (keys := keys) (cs := rest) (by simpa using hlen)
      obtain ⟨hvm, hfm⟩ := merge_spec (sep := key) ht hv hv2 hc hr
      have e : flatten (.node (key :: keys) (child :: r :: rest)) =
          flatten (merge key child r) ++ T := by simp [hT, hfm]
      rw [Ordered, e, List.pairwise_append] at hOrd
      obtain ⟨hf, hv'⟩ := hdel _ hvm hOrd.1 key
      refine ⟨by simpa using hlen, by simp, by simp, List.forall_mem_cons.2 ⟨hv', hvT⟩, ?_⟩
      rw [e, hT, hf, erase_append_of_lt]
      exact fun y hy => hgt y (by rw [hT]; exact List.mem_append_right _ hy)
  | case17 => simp at hlen
  | case18 keys children h1 h2 h3 =>
      rcases keys with _ | ⟨k, ks⟩ <;> rcases children with _ | ⟨c, cs⟩
      all_goals simp at hlen hne
      exact (h3 k ks c cs rfl rfl).elim

private theorem delH_spec [LinearOrder α] {t : Nat} (ht : 2 ≤ t) {h mink : Nat} {tree : BTree α}
    (hv : Valid t mink h tree) (hOrd : Ordered tree)
    (hmink : ∀ ks cs, tree = .node ks cs → 1 ≤ mink) (x : α) :
    flatten (delH h t x tree) = (flatten tree).erase x ∧
      Valid t (mink - 1) h (delH h t x tree) := by
  induction h generalizing mink tree x with
  | zero =>
      cases hv with
      | leaf hlo hhi =>
          refine ⟨by simp [delH], .leaf ?_ ?_⟩ <;> rw [List.length_erase] <;> split_ifs <;> omega
  | succ h ih =>
      cases hv with
      | node hlo hhi hlen hch =>
          have hm := hmink _ _ rfl
          obtain ⟨h1, h2, h3, h4, h5⟩ := delList_spec (x := x) ht
            (fun tr hvt hOt y => ih hvt hOt (fun _ _ _ => by omega) y) hlen hch hOrd
            (List.ne_nil_of_length_pos (by omega))
          exact ⟨h5, .node (by omega) (by omega) h1 h4⟩

/-- Let `t ≥ 2`, and let `tree` be an ordered tree that satisfies the root invariant of minimum
degree `t` at height `h`. Then `delH h t x tree` flattens to the flattening of `tree` with the
first occurrence of `x` erased, and it is valid of minimum degree `t` at height `h`, with no
lower bound on the number of keys at its root. -/
private theorem delH_validRoot [LinearOrder α] {t h : Nat} (ht : 2 ≤ t) {tree : BTree α}
    (hv : ValidRoot t h tree) (hOrd : Ordered tree) (x : α) :
    flatten (delH h t x tree) = (flatten tree).erase x ∧ Valid t 0 h (delH h t x tree) := by
  cases hv with
  | leaf hhi => exact delH_spec ht (.leaf (Nat.zero_le _) hhi) hOrd (fun _ _ h => by cases h) x
  | node hlo hhi hlen hch =>
      exact delH_spec ht (.node hlo hhi hlen hch) hOrd (fun _ _ _ => Nat.le_refl 1) x

/-- **Deletion from a B-tree erases the key from its flattening.** Let $t \ge 2$ and let $T$ be a
B-tree of minimum degree $t$ over a linearly ordered key type. For every key $x$, the inorder
flattening of the tree obtained from $T$ by top-down deletion of $x$ with minimum degree $t$ is
the flattening of $T$ with the first occurrence of $x$ removed (unchanged if $x$ does not occur). -/
public theorem flatten_delete [LinearOrder α] {t : Nat} (ht : 2 ≤ t) {x : α}
    {tree : BTree α} (h : IsBTree t tree) :
    flatten (delete t x tree) = (flatten tree).erase x := by
  obtain ⟨-, hOrd, height, hroot⟩ := h
  rw [← (delH_validRoot ht hroot hOrd x).1, delete, treeHeight_of_validRoot hroot]
  split
  · rename_i h
    rw [h, flatten_node_nil]
  · rfl

/-- **Top-down deletion lowers the height by at most one.** Let $t \ge 2$ and let $T$ be an
ordered tree over a linearly ordered key type (its inorder flattening is strictly increasing)
that satisfies the root invariant of B-trees of minimum degree $t$ at height $h$. For every key
$x$, the tree obtained by deleting $x$ from $T$ with minimum degree $t$ satisfies the root
invariant of minimum degree $t$ at height $h$ or at height $h - 1$, where $h - 1$ is truncated
subtraction, so equal to $0$ when $h = 0$. -/
public theorem delete_validRoot [LinearOrder α] {t height : Nat} (ht : 2 ≤ t)
    {x : α} {tree : BTree α} (hOrd : Ordered tree)
    (hv : ValidRoot t height tree) :
    ValidRoot t height (delete t x tree) ∨
      ValidRoot t (height - 1) (delete t x tree) := by
  have hv' := (delH_validRoot ht hv hOrd x).2
  rw [delete, treeHeight_of_validRoot hv]
  generalize delH height t x tree = res at hv'
  split
  · cases hv' with
    | node _ _ _ hch =>
        refine Or.inr ?_
        cases hch _ (List.mem_singleton_self _) with
        | leaf _ hhi => exact .leaf hhi
        | node hlo hhi hlen hch' => exact .node (by omega) hhi hlen hch'
  · rename_i hne
    cases hv' with
    | leaf _ hhi => exact Or.inl (.leaf hhi)
    | @node _ _ keys children _ hhi hlen hch =>
        refine Or.inl (.node ?_ hhi hlen hch)
        rcases keys with _ | ⟨k, ks⟩
        · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hlen
          exact (hne c rfl).elim
        · simp

/-- **Top-down deletion preserves the B-tree invariant.** Let $t \ge 2$ and let $T$ be a B-tree of
minimum degree $t$ over a linearly ordered key type. For every key $x$, the tree obtained by
deleting $x$ from $T$ with minimum degree $t$ is again a B-tree of minimum degree $t$. -/
public theorem IsBTree.delete [LinearOrder α] {t : Nat} (ht : 2 ≤ t) {x : α}
    {tree : BTree α} (h : IsBTree t tree) : IsBTree t (delete t x tree) := by
  obtain ⟨-, hOrd, height, hroot⟩ := h
  refine ⟨ht, ?_, ?_⟩
  · simp only [Ordered]
    rw [flatten_delete ht ⟨ht, hOrd, height, hroot⟩]
    exact List.Pairwise.erase x hOrd
  · rcases delete_validRoot ht hOrd hroot with hv | hv
    · exact ⟨height, hv⟩
    · exact ⟨height - 1, hv⟩

/-- **Deletion from a B-tree yields an ordered tree.** Let $t \ge 2$ and let $T$ be a B-tree of
minimum degree $t$ over a linearly ordered key type. For every key $x$, the tree obtained from $T$
by deleting $x$ (with minimum degree $t$) is ordered: its inorder flattening is strictly
increasing. -/
public theorem ordered_delete [LinearOrder α] {t : Nat} (ht : 2 ≤ t) {x : α}
    {tree : BTree α} (h : IsBTree t tree) : Ordered (delete t x tree) :=
  (IsBTree.delete ht h).ordered

/-- **Top-down deletion yields a root-valid tree.** Let $t \ge 2$ and let $T$ be a B-tree of
minimum degree $t$ over a linearly ordered key type. For every key $x$, the tree obtained by
deleting $x$ from $T$ with minimum degree $t$ satisfies the root invariant of B-trees of minimum
degree $t$ at some height. -/
public theorem delete_validRoot_exists [LinearOrder α] {t : Nat} (ht : 2 ≤ t)
    {x : α} {tree : BTree α} (h : IsBTree t tree) :
    ∃ height, ValidRoot t height (delete t x tree) :=
  (IsBTree.delete ht h).exists_validRoot

/-- **Membership after deletion from a B-tree.** Let $t \ge 2$ and let $T$ be a B-tree of minimum
degree $t$ over a linearly ordered key type. For all keys $x$ and $y$, $y$ belongs to the tree
obtained from $T$ by deleting $x$ (with minimum degree $t$) if and only if $y \ne x$ and $y$
belongs to $T$. -/
public theorem mem_delete [LinearOrder α] {t : Nat} (ht : 2 ≤ t) {x y : α}
    {tree : BTree α} (h : IsBTree t tree) :
    y ∈ delete t x tree ↔ y ≠ x ∧ y ∈ tree := by
  change y ∈ flatten (delete t x tree) ↔ y ≠ x ∧ y ∈ flatten tree
  rw [flatten_delete ht h, h.ordered.flatten_nodup.mem_erase_iff]

/-- **The deleted key is absent after deletion from a B-tree.** Let $t \ge 2$ and let $T$ be a
B-tree of minimum degree $t$ over a linearly ordered key type. For every key $x$, $x$ does not
belong to the tree obtained from $T$ by deleting $x$ (with minimum degree $t$). -/
public theorem not_mem_delete [LinearOrder α] {t : Nat} (ht : 2 ≤ t) {x : α}
    {tree : BTree α} (h : IsBTree t tree) : x ∉ delete t x tree := by
  rw [mem_delete ht h]
  exact fun hcon => hcon.1 rfl

/-- **Search after top-down deletion.** Let $t \ge 2$ and let $T$ be a B-tree of minimum degree $t$
over a linearly ordered key type. For all keys $x$ and $y$, searching for $y$ in the tree obtained
by deleting $x$ from $T$ with minimum degree $t$ succeeds if and only if $y \ne x$ and $y$ is a
key of $T$. -/
public theorem contains_delete_iff [LinearOrder α] {t : Nat} (ht : 2 ≤ t)
    {x y : α} {tree : BTree α} (h : IsBTree t tree) :
    contains y (delete t x tree) = true ↔ y ≠ x ∧ y ∈ tree := by
  rw [contains_eq_true_iff (IsBTree.delete ht h), mem_delete ht h]

/-- **Deletion shortens the flattening by one exactly when the key is present.** Let $t \ge 2$,
let $T$ be a B-tree of minimum degree $t$ over a linearly ordered key type, and let $x$ be a key.
If $x$ occurs in the inorder flattening of $T$, the flattening of the tree obtained from $T$ by
deleting $x$ (with minimum degree $t$) has length one less than the flattening of $T$; otherwise
the two flattenings have the same length. -/
public theorem flatten_length_delete [LinearOrder α] {t : Nat} (ht : 2 ≤ t)
    {x : α} {tree : BTree α} (h : IsBTree t tree) :
    (flatten (delete t x tree)).length =
      if x ∈ flatten tree then (flatten tree).length - 1
      else (flatten tree).length := by
  rw [flatten_delete ht h, List.length_erase]

/-- **Repeated top-down deletion.** Let $t \ge 2$ and let $T$ be a B-tree of minimum degree $t$
over a linearly ordered key type. For every key $x$, deleting $x$ from $T$ twice with minimum
degree $t$ gives a tree with the same inorder flattening as deleting $x$ from $T$ once. -/
public theorem flatten_delete_delete [LinearOrder α] {t : Nat} (ht : 2 ≤ t)
    {x : α} {tree : BTree α} (h : IsBTree t tree) :
    flatten (delete t x (delete t x tree)) =
      flatten (delete t x tree) := by
  rw [flatten_delete ht (IsBTree.delete ht h), flatten_delete ht h]
  exact List.erase_of_not_mem h.ordered.flatten_nodup.not_mem_erase

end BTree

end Cslib.Algorithms.Lean
