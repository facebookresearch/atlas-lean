/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmannReferenceSweep
public import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmannBalanced.Costs
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.List.Sort
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# One-sided comparisons for the sweep status

The keys stored in the tree are indices. Only the order used for a search or update depends
on the current event. The tree between two crossings is not rebuilt when the abscissa changes.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann.AVL

open AvlTree (CacheCorrect Balanced inorder Ordered Valid)
open AnySegments (left right)
open scoped Topology

variable {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))

/-- Order by height at `x`, breaking ties by increasing slope just after `x` and decreasing
slope just before `x`, then by segment index. -/
@[instance_reducible] noncomputable def statusOrder (x : ℝ) (after : Bool) :
    LinearOrder (Fin n) :=
  LinearOrder.lift' (fun i => toLex (height S i x, toLex ((if after then slope S i else
    -slope S i), i))) (by intro i j h; exact congrArg (fun k => (ofLex (ofLex k).2).2) h)

private theorem sorted_side {x y : ℝ} {l : List (Fin n)} (after : Bool)
    (hy : if after then x < y else y < x)
    (hs : ∀ t, (if after then x < t ∧ t < y else y < t ∧ t < x) →
      l.Pairwise (fun u v => height S u t < height S v t)) :
    l.Pairwise (statusOrder S x after).lt := by
  rw [List.pairwise_iff_forall_sublist]
  intro i j hij
  have hcont (k : Fin n) : ContinuousAt (height S k) x := by
    unfold height lineY
    fun_prop
  have hlt (t : ℝ) (ht : if after then x < t ∧ t < y else y < t ∧ t < x) :
      height S i t < height S j t :=
    List.pairwise_iff_forall_sublist.mp (hs t ht) hij
  change toLex (height S i x, toLex ((if after then slope S i else -slope S i), i)) <
    toLex (height S j x, toLex ((if after then slope S j else -slope S j), j))
  rw [Prod.Lex.toLex_lt_toLex]
  have bound {F : Filter ℝ} [F.NeBot] (hF : F ≤ 𝓝 x)
      (hf : ∀ᶠ t in F, height S i t < height S j t) : height S i x ≤ height S j x :=
    le_of_tendsto_of_tendsto ((hcont i).tendsto.mono_left hF)
      ((hcont j).tendsto.mono_left hF) (hf.mono fun _ h => h.le)
  have sub (k : Fin n) (t : ℝ) : height S k t - height S k x = (t - x) * slope S k :=
    lineY_sub (left S k) (right S k) t x
  cases after <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hy hlt ⊢
  · have hle := bound (F := 𝓝[<] x) nhdsWithin_le_nhds
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hy) fun t ht => hlt t ht)
    rcases hle.lt_or_eq with h | h
    · exact .inl h
    refine .inr ⟨h, Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)⟩
    obtain ⟨t, hyt, htx⟩ := exists_between hy
    change -slope S i < -slope S j
    by_contra! hn
    nlinarith [sub i t, sub j t, hlt t ⟨hyt, htx⟩,
      mul_nonneg (sub_nonneg.mpr htx.le) (show 0 ≤ slope S j - slope S i by linarith)]
  · have hle := bound (F := 𝓝[>] x) nhdsWithin_le_nhds
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hy) fun t ht => hlt t ht)
    rcases hle.lt_or_eq with h | h
    · exact .inl h
    refine .inr ⟨h, Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)⟩
    obtain ⟨t, hxt, hty⟩ := exists_between hy
    change slope S i < slope S j
    by_contra! hn
    nlinarith [sub i t, sub j t, hlt t ⟨hxt, hty⟩,
      mul_nonneg (sub_nonneg.mpr hxt.le) (sub_nonneg.mpr hn)]

private theorem ordered_of_sorted {α : Type} [LT α] {t : AvlTree.Tree α}
    (h : (inorder t).Pairwise (· < ·)) : Ordered t := by
  induction t with
  | empty => trivial
  | node _ l k r il ir =>
    rw [AvlTree.inorder_node, List.pairwise_append, List.pairwise_cons] at h
    exact ⟨il h.1, ir h.2.1.2,
      AvlTree.all_iff_forall_mem.mpr fun a ha => h.2.2 a (AvlTree.mem_inorder.mpr ha) k
        List.mem_cons_self,
      AvlTree.all_iff_forall_mem.mpr fun a ha => h.2.1.1 a (AvlTree.mem_inorder.mpr ha)⟩

section Search

variable {α : Type} [LinearOrder α]

/-- Search for the greatest key strictly below `x` in a search tree, retaining a candidate
on return. Each nonempty visit costs 32 units including comparison arithmetic. -/
def predT (x : α) : AvlTree.Tree α → TimeM ℕ (Option α)
  | .empty => pure none
  | .node _ l k r => do
    TimeM.tick 32
    if k < x then return (← predT x r).or (some k) else predT x l

/-- Search for the least key strictly above `x` in a search tree, charging 32 per visit. -/
def succT (x : α) : AvlTree.Tree α → TimeM ℕ (Option α)
  | .empty => pure none
  | .node _ l k r => do
    TimeM.tick 32
    if x < k then return (← succT x l).or (some k) else succT x r

private theorem pred_spec (x : α) {t : AvlTree.Tree α} (hv : Valid t) :
    (predT x t).ret = ((inorder t).filter (· < x)).getLast? ∧
    (predT x t).time ≤ 32 * AvlTree.height t := by
  induction t with
  | empty => simp [predT]
  | node a l k r il ir =>
    obtain ⟨⟨ol, or', _, hr⟩, ⟨cl, cr, ha⟩, bl, br, _⟩ := hv
    obtain ⟨el, tl⟩ := il ⟨ol, cl, bl⟩
    obtain ⟨er, tr⟩ := ir ⟨or', cr, br⟩
    rw [AvlTree.inorder_node, List.filter_append, predT]
    by_cases hk : k < x
    · simp [hk, er, List.getLast?_append, List.getLast?_cons]
      omega
    · have hnil : (inorder r).filter (· < x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy h
        exact hk ((AvlTree.all_iff_forall_mem.mp hr y (AvlTree.mem_inorder.mp hy)).trans
          (of_decide_eq_true h))
      simp [hk, el, hnil]
      omega

private theorem succ_spec (x : α) {t : AvlTree.Tree α} (hv : Valid t) :
    (succT x t).ret = ((inorder t).filter (x < ·)).head? ∧
    (succT x t).time ≤ 32 * AvlTree.height t := by
  induction t with
  | empty => simp [succT]
  | node a l k r il ir =>
    obtain ⟨⟨ol, or', hl, _⟩, ⟨cl, cr, ha⟩, bl, br, _⟩ := hv
    obtain ⟨el, tl⟩ := il ⟨ol, cl, bl⟩
    obtain ⟨er, tr⟩ := ir ⟨or', cr, br⟩
    rw [AvlTree.inorder_node, List.filter_append, succT]
    by_cases hk : x < k
    · simp [hk, el, List.head?_append]
      omega
    · have hnil : (inorder l).filter (x < ·) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy h
        exact hk ((of_decide_eq_true h).trans
          (AvlTree.all_iff_forall_mem.mp hl y (AvlTree.mem_inorder.mp hy)))
      simp [hk, er, hnil]
      omega

/-- Two strict neighbor searches, sharing the same tree arena. -/
def around (x : α) (t : AvlTree.Tree α) : Measured (Option α × Option α) :=
  let a := predT x t
  let b := succT x t
  ⟨(a.ret, b.ret), a.time + b.time, arena t⟩

end Search

/-- A tree with correct height caches, balanced at every node, and with inorder list `l`.
The order itself is supplied separately when the sweep changes its comparison key. -/
public def Fits {α : Type} (t : AvlTree.Tree α) (l : List α) : Prop :=
  CacheCorrect t ∧ Balanced t ∧ inorder t = l

section Split

variable {α : Type} (o : LinearOrder α) {t : AvlTree.Tree α} {B A : List α} {i : α}

private theorem gap_spec (ht : Fits t (B ++ A)) (hp : (B ++ i :: A).Pairwise o.lt)
    (hs : (B ++ A).length ≤ 4 * n + 2) :
    let a := @around α o i t
    a.ret = (B.getLast?, A.head?) ∧ a.work ≤ 128 * levels n ∧ a.peak ≤ room n := by
  have hv : Valid t := ⟨ordered_of_sorted (ht.2.2.symm ▸
    hp.sublist (((List.Sublist.refl A).cons i).append_left B)), ht.1, ht.2.1⟩
  have hj : AvlTree.size t ≤ 4 * n + 2 := by
    rw [← ht.2.2, AvlTree.inorder_toBinaryTree, ← BinarySearchTree.numNodes_eq_length_inorder] at hs
    exact hs
  obtain ⟨hl, tl⟩ := pred_spec i hv
  obtain ⟨hr, tr⟩ := succ_spec i hv
  have hb (j : α) (hj : j ∈ B) : j < i :=
    (List.pairwise_append.mp hp).2.2 j hj i List.mem_cons_self
  have ha (j : α) (hj : j ∈ A) : i < j :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 j hj
  rw [ht.2.2, List.filter_append, List.filter_eq_self.mpr (fun j hj => decide_eq_true (hb j hj)),
    List.filter_eq_nil_iff.mpr (fun j hj h => (ha j hj).not_gt (of_decide_eq_true h)),
    List.append_nil] at hl
  rw [ht.2.2, List.filter_append, List.filter_eq_nil_iff.mpr (fun j hj h =>
    (hb j hj).not_gt (of_decide_eq_true h)), List.filter_eq_self.mpr (fun j hj =>
    decide_eq_true (ha j hj)), List.nil_append] at hr
  have hh := height_le ht.1 ht.2.1 hj
  exact ⟨Prod.ext hl hr, show (predT i t).time + (succT i t).time ≤ _ by omega,
    arena_le ht.1 hj⟩

private theorem insert_spec (ht : Fits t (B ++ A)) (hp : (B ++ i :: A).Pairwise o.lt)
    (hs : (B ++ A).length ≤ 4 * n + 2) :
    let w := @edit α o 28 true i t
    Fits w.ret (B ++ i :: A) ∧ w.work ≤ 184 * levels n ∧ w.peak ≤ room n := by
  have hv : Valid t := ⟨ordered_of_sorted (ht.2.2.symm ▸
    hp.sublist (((List.Sublist.refl A).cons i).append_left B)), ht.1, ht.2.1⟩
  rw [← ht.2.2, AvlTree.inorder_toBinaryTree, ← BinarySearchTree.numNodes_eq_length_inorder] at hs
  obtain ⟨hw, hc, hm⟩ := edit_spec (n := n) 28 true i hv hs
  refine ⟨⟨hw.2.1, hw.2.2, ?_⟩, hc, hm⟩
  apply (AvlTree.ordered_inorder hw.1).eq_of_mem_iff hp
  intro j
  change j ∈ inorder (AvlTree.insertT i t).ret ↔ _
  rw [AvlTree.ret_insertT, AvlTree.mem_inorder, AvlTree.mem_insert, ← AvlTree.mem_inorder,
    ht.2.2, List.mem_append, List.mem_append, List.mem_cons]
  exact or_left_comm

private theorem delete_spec (ht : Fits t (B ++ i :: A)) (hp : (B ++ i :: A).Pairwise o.lt)
    (hs : (B ++ i :: A).length ≤ 4 * n + 2) :
    let w := @edit α o 28 false i t
    Fits w.ret (B ++ A) ∧ w.work ≤ 184 * levels n ∧ w.peak ≤ room n := by
  have hv : Valid t := ⟨ordered_of_sorted (ht.2.2.symm ▸ hp), ht.1, ht.2.1⟩
  rw [← ht.2.2, AvlTree.inorder_toBinaryTree, ← BinarySearchTree.numNodes_eq_length_inorder] at hs
  obtain ⟨hw, hc, hm⟩ := edit_spec (n := n) 28 false i hv hs
  refine ⟨⟨hw.2.1, hw.2.2, ?_⟩, hc, hm⟩
  have hi : i ∉ B := fun h => (List.nodup_cons.mp (List.nodup_middle.mp hp.nodup)).1
    (List.mem_append_left _ h)
  simp only [edit, Bool.false_eq_true, ite_false, AvlTree.ret_deleteT,
    AvlTree.inorder_delete hv.1, ht.2.2, List.erase_append_right _ hi, List.erase_cons_head]

end Split

/-- A new status tree and the broken and new crossing keys at its two outer boundaries. -/
public structure Change (n : ℕ) where
  tree : AvlTree.Tree (Fin n)
  removed : List (Fin n × Fin n)
  added : List (Fin n × Fin n)

/-- Put the two crossing indices in the supplied status order. -/
def orient {α : Type} (o : LinearOrder α) (ij : α × α) : α × α :=
  if o.lt ij.1 ij.2 then ij else ij.swap

private theorem orient_key (o : LinearOrder (Fin n)) {i j : Fin n} (h : o.lt i j) :
    orient o (pairKey i j) = (i, j) := by
  have cases' : pairKey i j = (i, j) ∨ pairKey i j = (j, i) := by
    clear h o
    rcases le_total i j with hij | hji
    · left; simp [pairKey, min_eq_left hij, max_eq_right hij]
    · right; simp [pairKey, min_eq_right hji, max_eq_left hji]
  have rev {α : Type} (p : LinearOrder α) {a b : α} (hab : p.lt a b) : ¬ p.lt b a :=
    not_lt_of_gt hab
  rcases cases' with hkey | hkey
  · simp [hkey, orient, h]
  · simp [hkey, orient, rev o h]

/-- Start inserts, finish deletes and crossing exchanges two keys. The two searches bracket
an open gap *after* any deletions and *before* any insertions. Only its outside links change.

For each key, read a segment, compare endpoint abscissas, and use six field operations
for `lineY`. Reusing both coordinate differences costs one more division for the slope
and at most one negation. Two such keys, four real tests and an index comparison fit in
`28` units. A search visit with one such test costs `32`. Local charges cover the endpoint
or crossing comparison, index extrema, link construction and list edits (each link has at
most one entry). -/
public noncomputable def change (t : AvlTree.Tree (Fin n)) : Event ℝ n → Measured (Change n)
  | .start i =>
    let o := statusOrder S (left S i).1 true
    let g := @around _ o i t
    let w := @edit _ o 28 true i t
    ⟨⟨w.ret, link g.ret.1 g.ret.2, link g.ret.1 (some i) ++ link (some i) g.ret.2⟩,
      g.work + w.work + 32, max g.peak w.peak⟩
  | .finish i =>
    let o := statusOrder S (right S i).1 false
    let w := @edit _ o 28 false i t
    let g := @around _ o i w.ret
    ⟨⟨w.ret, link g.ret.1 (some i) ++ link (some i) g.ret.2, link g.ret.1 g.ret.2⟩,
      w.work + g.work + 32, max w.peak g.peak⟩
  | .crossing ij z =>
    let o := statusOrder S z.1 false
    let p := statusOrder S z.1 true
    let uv := orient o ij
    let d := @edit _ o 28 false uv.1 t
    let f := @edit _ o 28 false uv.2 d.ret
    let g := @around _ o uv.1 f.ret
    let a := @edit _ p 28 true uv.1 f.ret
    let b := @edit _ p 28 true uv.2 a.ret
    ⟨⟨b.ret, link g.ret.1 (some uv.1) ++ link (some uv.2) g.ret.2,
        link g.ret.1 (some uv.2) ++ link (some uv.1) g.ret.2⟩,
      d.work + f.work + g.work + a.work + b.work + 64,
      max (max d.peak f.peak) (max g.peak (max a.peak b.peak))⟩

/-- For a successful step from a reachable state in general position, a balanced status
representing its list produces exactly the new status and both edit lists. The bounds count
both searches and all updates, including temporary path space. -/
public theorem change_spec (h : GeneralPosition S) {s : State ℝ n} (hr : Reachable S s)
    {e : Event ℝ n} {rest : List (Event ℝ n)} {patch : Patch n}
    (he : extractNext S s.queue = some (e, rest)) (hp : statusPatch S s.status e = some patch)
    {t : AvlTree.Tree (Fin n)} (ht : Fits t s.status) :
    let w := change S t e
    Fits w.ret.tree patch.status ∧ w.ret.removed = patch.removed ∧ w.ret.added = patch.added ∧
      w.work ≤ 928 * levels n ∧ w.peak ≤ room n := by
  obtain ⟨_, _, _, _, geo⟩ := reachable_geometry h hr
  obtain ⟨c, d, hc, hd, old, new, cross⟩ := geo e rest patch he hp
  have ho := sorted_side S (x := eventX S e) (y := c) (l := s.status) false hc
    (fun t ht => old t ht.1 ht.2)
  have hn := sorted_side S (x := eventX S e) (y := d) (l := patch.status) true hd
    (fun t ht => new t ht.1 ht.2)
  have hlen : s.status.length ≤ 4 * n + 2 := by
    have := (bentleyOttmann_referenceSweep S h).1 s hr
    omega
  have hl : 1 ≤ levels n := by unfold levels; omega
  cases e with
  | start i =>
    let p := fun j => AnySegments.below S j (left S i)
    let B := s.status.takeWhile p
    let A := s.status.dropWhile p
    have heq : s.status = B ++ A := List.takeWhile_append_dropWhile.symm
    have hpatch : patch = ⟨B ++ i :: A, link B.getLast? A.head?,
        link B.getLast? (some i) ++ link (some i) A.head?⟩ := (Option.some.inj hp).symm
    rw [heq] at ht hlen
    rw [hpatch] at hn ⊢
    let o := statusOrder S (left S i).1 true
    obtain ⟨hg, tg, pg⟩ := gap_spec o (i := i) ht hn hlen
    obtain ⟨hw, tw, pw⟩ := insert_spec o (i := i) ht hn hlen
    simp only [change]
    rw [hg]
    exact ⟨hw, rfl, rfl, by omega, max_le pg pw⟩
  | finish i =>
    let p := fun j => j != i
    let B := s.status.takeWhile p
    obtain ⟨A, ha⟩ : ∃ A, s.status.dropWhile p = i :: A := by
      have hx := List.head?_dropWhile_not p s.status
      cases hA : s.status.dropWhile p with
      | nil => simp [statusPatch, show s.status.dropWhile (· != i) = [] from hA] at hp
      | cons j A =>
        rw [hA] at hx
        have hj : j = i := by simpa [p] using hx
        exact ⟨A, by rw [hj]⟩
    have heq : s.status = B ++ i :: A := by
      rw [← ha]; exact List.takeWhile_append_dropWhile.symm
    have hpatch : patch = ⟨B ++ A, link B.getLast? (some i) ++ link (some i) A.head?,
        link B.getLast? A.head?⟩ := by
      simp only [statusPatch, show s.status.dropWhile (· != i) = i :: A from ha,
        Option.some.injEq] at hp
      exact hp.symm
    rw [heq] at ho ht hlen
    let o := statusOrder S (right S i).1 false
    obtain ⟨hw, tw, pw⟩ := delete_spec o ht ho hlen
    obtain ⟨hg, tg, pg⟩ := gap_spec (n := n) o (i := i) hw ho (by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
    rw [hpatch]
    simp only [change]
    rw [hg]
    exact ⟨hw, rfl, rfl, by omega, max_le pw pg⟩
  | crossing ij z =>
    obtain ⟨B, u, v, A, rfl, heq, rfl⟩ := cross ij z rfl
    rw [heq] at ho ht hlen
    have huv := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 v List.mem_cons_self
    let o := statusOrder S z.1 false
    let p := statusOrder S z.1 true
    have hkey := orient_key o (i := u) (j := v) huv
    have hv := ho.sublist (((List.Sublist.refl (v :: A)).cons u).append_left B)
    have hu := ho.sublist ((((List.Sublist.refl A).cons v).cons_cons u).append_left B)
    have hu' := hn.sublist (((List.Sublist.refl (u :: A)).cons v).append_left B)
    have hvlen : (B ++ v :: A).length ≤ 4 * n + 2 := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hblen : (B ++ A).length ≤ 4 * n + 2 := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    obtain ⟨hd₁, td₁, pd₁⟩ := delete_spec o ht ho hlen
    obtain ⟨hd₂, td₂, pd₂⟩ := delete_spec o hd₁ hv hvlen
    obtain ⟨hg, tg, pg⟩ := gap_spec o (i := u) hd₂ hu hblen
    obtain ⟨ha₁, ta₁, pa₁⟩ := insert_spec p (i := u) hd₂ hu' hblen
    obtain ⟨ha₂, ta₂, pa₂⟩ := insert_spec (n := n) p (i := v) ha₁ hn (by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
    simp only [o] at hkey hg
    simp only [change, hkey, hg]
    exact ⟨ha₂, trivial, trivial, by omega,
      max_le (max_le pd₁ pd₂) (max_le pg (max_le pa₁ pa₂))⟩

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann.AVL
