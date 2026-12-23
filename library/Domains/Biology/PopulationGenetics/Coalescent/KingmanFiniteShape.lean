/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import MathlibExt.Probability.Statistics.Nonparametric.RankFreeness
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.GroupTheory.Perm.Fin

/-!
# The finite shape law of random joining

Read a merger history from the final tree back to the leaves, orienting each fork.
At every split, insert the missing lineage next to its former partner in the leaf order,
with the largest remaining valley rank in the intervening gap. The two permutations thus
obtained recover the oriented history; the cardinality formula for histories gives surjectivity.

The inorder traversal tracks the gap permutation, and the heap property identifies the resulting
drawing with the min-Cartesian tree of these ranks. Finally, i.i.d. atomless valleys have a
uniform rank permutation. This argument works directly with events in the unordered shape type.

Proof note for `kingman_whiteNoise_shape_law`. Orient every pair merger by an independent fair bit.
The orientations and ranked history encode both a permutation of the separating valley ranks and a
permutation of the leaves. Rebuilding the min-Cartesian tree from the separating ranks gives the
same unordered shape; neither the leaf permutation nor the numerical spacings of the valleys affect
it.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of
Horton laws*, [arXiv:1905.02629v2](https://arxiv.org/abs/1905.02629v2), Theorem 21 and its
proof, pp. 130–131, and Eq. (183).
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Combinatorics.Horton
open Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
open Cslib.Algorithms.Lean

namespace WantedExt.Biology.PopulationGenetics.Coalescent.KingmanHortonWanted
noncomputable section

private abbrev P (n : ℕ) := Equiv.Perm (Fin n)

-- Insert an entry of the range at a prescribed position, keeping the order of both complements.

private def ins {n : ℕ} (i b : Fin (n + 1)) (e : P n) : P (n + 1) :=
  Equiv.ofBijective (i.insertNth b (fun k => b.succAbove (e k))) <| by
    apply (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro j k
    cases j using Fin.succAboveCases i <;> cases k using Fin.succAboveCases i <;> simp

private lemma ins_self {n : ℕ} (i b : Fin (n + 1)) (e : P n) : ins i b e i = b := by simp [ins]

private lemma ins_skip {n : ℕ} (i b : Fin (n + 1)) (e : P n) (k : Fin n) :
    ins i b e (i.succAbove k) = b.succAbove (e k) := by simp [ins]

private lemma ins_inj {n : ℕ} (i b : Fin (n + 1)) {e d : P n} (h : ins i b e = ins i b d) : e =
    d := by
  apply Equiv.ext
  intro k
  apply Fin.succAbove_right_injective (p := b)
  simpa only [ins_skip] using Equiv.congr_fun h (i.succAbove k)

private lemma recover_insertion {n : ℕ} (b : Fin (n + 1)) :
    Function.Injective (fun z : Fin (n + 1) × P n => ins z.1 b z.2) := by
  rintro ⟨i, e⟩ ⟨j, d⟩ (h : ins i b e = ins j b d)
  have eq : i = j := (ins j b d).injective (by rw [← h, ins_self i b e, h, ins_self j b d])
  subst j
  rw [ins_inj i b h]

private def lo {m : ℕ} (p : LineagePair m) := p.val.min' (card_pos.mp (by simp [p.property]))

private def hi {m : ℕ} (p : LineagePair m) := p.val.max' (card_pos.mp (by simp [p.property]))

private lemma lo_lt {m : ℕ} (p : LineagePair m) : lo p < hi p :=
  p.val.min'_lt_max'_of_card (by simp [p.property])

private lemma lo_hi {m : ℕ} (p : LineagePair m) : {lo p, hi p} = p.val := by
  apply eq_of_subset_of_card_le
  · exact insert_subset (min'_mem ..) (singleton_subset_iff.mpr (max'_mem ..))
  · simp [p.property, (lo_lt p).ne]

private def kept {m : ℕ} (p : LineagePair (m + 1)) : Fin m :=
  Classical.choose (Fin.exists_succAbove_eq (lo_lt p).ne)

private lemma skip_kept {m : ℕ} (p : LineagePair (m + 1)) : (hi p).succAbove (kept p) = lo p :=
  Classical.choose_spec (Fin.exists_succAbove_eq (lo_lt p).ne)

private def turn {m : ℕ} (p : LineagePair m) (b : Bool) : P m :=
  if b then Equiv.swap (lo p) (hi p) else Equiv.refl _

private def gap {m : ℕ} (p : LineagePair (m + 2)) (e : P (m + 1)) := e.symm (kept p)

private def layout {m : ℕ} (p : LineagePair (m + 2)) (b : Bool) (e : P (m + 1)) : P (m + 2) :=
  (ins (gap p e).succ (hi p) e).trans (turn p b)

private lemma adjacent_skip {m : ℕ} (i : Fin (m + 1)) : i.succ.succAbove i = i.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ

private lemma layout_l {m : ℕ} (p : LineagePair (m + 2)) (b : Bool) (e : P (m + 1)) :
    layout p b e (gap p e).castSucc = turn p b (lo p) := by
  rw [← adjacent_skip]
  simp only [layout, Equiv.trans_apply, ins_skip, gap, Equiv.apply_symm_apply, skip_kept]

private lemma layout_r {m : ℕ} (p : LineagePair (m + 2)) (b : Bool) (e : P (m + 1)) :
    layout p b e (gap p e).succ = turn p b (hi p) := by simp [layout, ins_self]

private lemma layout_pair {m : ℕ} (p : LineagePair (m + 2)) (b : Bool) (e : P (m + 1)) :
    {layout p b e (gap p e).castSucc, layout p b e (gap p e).succ} = p.val := by
  rw [layout_l, layout_r]
  cases b <;> simp [turn, Finset.pair_comm (hi p) (lo p), lo_hi]

-- The adjacent entries recover the unordered pair as a set and its orientation from their
-- order. After undoing the swap, deleting the inserted entry recovers the shorter layout.

private lemma recover_layout (m : ℕ) : Function.Injective
    (fun z : LineagePair (m + 2) × Bool × P (m + 1) => (gap z.1 z.2.2,
      layout z.1 z.2.1 z.2.2)) := by
  rintro ⟨p, b, e⟩ ⟨q, c, d⟩ he
  obtain ⟨hj, hπ⟩ : gap p e = gap q d ∧ layout p b e = layout q c d := Prod.mk.inj he
  have hp : p = q := Subtype.ext (by rw [← layout_pair p b e, ← layout_pair q c d, hj, hπ])
  subst q
  have bc : turn p b (lo p) = turn p c (lo p) := by rw [← layout_l p b e, ← layout_l p c d, hj, hπ]
  have eq : b = c := by cases b <;> cases c <;> simp_all [turn, (lo_lt p).ne, (lo_lt p).ne']
  subst c
  have ed : e = d := by
    apply ins_inj (gap p d).succ (hi p)
    apply Equiv.ext; intro i; apply (turn p b).injective
    simpa only [layout, Equiv.trans_apply, hj] using Equiv.congr_fun hπ i
  subst d; rfl

private abbrev H (n : ℕ) := RankedHistory (n + 1)

private abbrev Bits (n : ℕ) := Fin n → Bool

private def first {n : ℕ} (h : H (n + 1)) : LineagePair (n + 2) := h ⟨0, by omega⟩

private def rest {n : ℕ} (h : H (n + 1)) : H n :=
  fun i => by simpa only [Fin.val_succ, Nat.add_sub_add_right] using h i.succ

private lemma history_ext {n : ℕ} {h k : H (n + 1)} (e : first h = first k) (d : rest h = rest k) :
    h = k := by
  funext i; cases i using Fin.cases with
  | zero => exact e
  | succ i => simpa [rest] using congrFun d i

-- The gap ranks and the final order of the leaves encode a history with one orientation
-- per merger. The newest fork is the largest gap rank (it is joined first from the leaves).

private def encode : (n : ℕ) → H n → Bits n → P n × P (n + 1)
  | 0, _, _ => (Equiv.refl _, Equiv.refl _)
  | n + 1, h, b =>
    let z := encode n (rest h) (Fin.tail b)
    (ins (gap (first h) z.2) (Fin.last n) z.1, layout (first h) (b 0) z.2)

private lemma encode_inj (n : ℕ) : Function.Injective (Function.uncurry (encode n)) := by
  induction n with
  | zero =>
    rintro ⟨h, b⟩ ⟨k, c⟩ _
    exact Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rintro ⟨h, b⟩ ⟨k, c⟩ eq
    let x := encode n (rest h) (Fin.tail b)
    let y := encode n (rest k) (Fin.tail c)
    have h₁ : ins (gap (first h) x.2) (Fin.last n) x.1 = ins (gap (first k) y.2)
      (Fin.last n) y.1 := congrArg Prod.fst eq
    have h₂ : layout (first h) (b 0) x.2 = layout (first k) (c 0) y.2 := congrArg Prod.snd eq
    have ep := recover_insertion (Fin.last n) (a₁ := (gap (first h) x.2,
      x.1)) (a₂ := (gap (first k) y.2, y.1)) h₁
    have eqLayout : (gap (first h) x.2, layout (first h) (b 0) x.2) = (gap (first k) y.2,
      layout (first k) (c 0) y.2) := Prod.ext (Prod.mk.inj ep).1 h₂
    have el := recover_layout n (a₁ := (first h, b 0, x.2)) (a₂ := (first k, c 0, y.2)) eqLayout
    have ez : x = y := Prod.ext (congrArg Prod.snd ep) (congrArg (fun a => a.2.2) el)
    have et := ih (a₁ := (rest h, Fin.tail b)) (a₂ := (rest k, Fin.tail c)) ez
    refine Prod.ext (history_ext (congrArg Prod.fst el) (congrArg Prod.fst et)) ?_
    funext i; cases i using Fin.cases with
    | zero => exact congrArg (fun a => a.2.1) el
    | succ i => exact congrFun (congrArg Prod.snd et) i

private def coding (n : ℕ) : H n × Bits n ≃ P n × P (n + 1) :=
  Equiv.ofBijective _ <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨encode_inj n, by
    simpa only [H, Bits, P, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_perm, Nat.add_sub_cancel,
      mul_comm n.factorial] using card_rankedHistory_mul_two_pow (n + 1)⟩

private def merged {m : ℕ} (p : LineagePair (m + 2)) (b : Bool) (f : Fin (m + 2) → BinaryTree ℕ)
    (i : Fin (m + 1)) : BinaryTree ℕ :=
  if (hi p).succAbove i = lo p then
    .node m (f (turn p b (lo p))) (f (turn p b (hi p)))
  else f ((hi p).succAbove i)

private def drawing : (n : ℕ) → H n → Bits n → (Fin (n + 1) → BinaryTree ℕ) → BinaryTree ℕ
  | 0, _, _, f => f 0
  | n + 1, h, b, f => drawing n (rest h) (Fin.tail b) (merged (first h) (b 0) f)

private lemma shape_drawing (n : ℕ) (h : H n) (b : Bits n) (f : Fin (n + 1) → BinaryTree ℕ) :
    completeValleys (drawing n h b f) = joinHistory n h (completeValleys ∘ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drawing, ih, joinHistory]; congr 1
    funext i
    change completeValleys (merged (first h) (b 0) f i) =
      mergePair (first h) (completeValleys ∘ f) i
    let p := first h
    change completeValleys (merged p (b 0) f i) = _
    unfold merged
    change completeValleys (if _ then _ else _) = if (hi p).succAbove i = lo p then _ else _
    split_ifs <;> try rfl
    cases e : b 0 <;> simp [completeValleys, turn, Function.comp_apply, lo, hi, p, fork_comm]

-- Later mergers are placed above earlier ones: keys increase towards the leaves.

private lemma heap_drawing (n : ℕ) (h : H n) (b : Bits n) (f : Fin (n + 1) → BinaryTree ℕ)
    (hh : ∀ i, CartesianTree.HeapOrdered (f i)) (ha : ∀ i, BinarySearchTree.All (n ≤ ·) (f i)) :
    CartesianTree.HeapOrdered (drawing n h b f) := by
  induction n with
  | zero => exact hh _
  | succ n ih =>
    have low (i) : BinarySearchTree.All (n ≤ ·) (f i) :=
      BinarySearchTree.all_iff_forall_mem.mpr fun k hk =>
        Nat.le_of_succ_le ((BinarySearchTree.all_iff_forall_mem.mp (ha i)) k hk)
    apply ih
    · intro i; unfold merged; split_ifs
      · exact ⟨hh _, hh _, low _, low _⟩
      · exact hh _
    · intro i; unfold merged; split_ifs
      · simp [BinarySearchTree.All, low]
      · exact low _

-- Interleave n separating keys with the inorder lists of n+1 live trees.

private def weave {α : Type*} : (n : ℕ) → (Fin n → α) → (Fin (n + 1) → List α) → List α
  | 0, _, F => F 0
  | n + 1, v, F => F 0 ++ v 0 :: weave n (Fin.tail v) (Fin.tail F)

private def collapse {α : Type*} {n : ℕ} (j : Fin (n + 1)) (x : α) (F : Fin (n + 2) → List α) (k :
    Fin (n + 1)) :=
  if k = j then F j.castSucc ++ x :: F j.succ else F (j.succ.succAbove k)

private lemma weave_insert {α : Type*} (n : ℕ) (j : Fin (n + 1)) (x : α) (v : Fin n → α) (F :
    Fin (n + 2) → List α) :
    weave (n + 1) (j.insertNth x v) F = weave n v (collapse j x F) := by
  induction n with
  | zero =>
    have hj : j = 0 := Fin.ext (by omega)
    subst j
    simp [weave, collapse, Fin.tail]
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have e : Fin.tail (collapse (0 : Fin (n + 2)) x F) = Fin.tail (Fin.tail F) := by
        funext i
        simp [Fin.tail, collapse]
      simp [weave, Fin.insertNth_zero', e, collapse, List.append_assoc, Fin.tail]
    | succ j =>
      let v' := Fin.tail v
      have insEq : j.succ.insertNth x v =
        (Fin.cons (v 0) (j.insertNth x v' : Fin (n + 1) → α) : Fin (n + 2) → α) := by
        rw [← Fin.insertNth_succ_cons, Fin.cons_self_tail]
      have tEq : Fin.tail (collapse j.succ x F) = collapse j x (Fin.tail F) := by
        funext k
        simp only [Fin.tail, collapse, Fin.succ_inj, Fin.succ_succAbove_succ, Fin.succ_castSucc]
      rw [insEq]
      change F 0 ++ v 0 :: weave (n + 1) (j.insertNth x v') (Fin.tail F) =
        collapse j.succ x F 0 ++ v 0 :: weave n v' (Fin.tail (collapse j.succ x F))
      rw [tEq, ih]
      simp only [collapse, Ne.symm (Fin.succ_ne_zero j), ite_false, Fin.succ_succAbove_zero]

private lemma weave_empty {α : Type*} (n : ℕ) (v : Fin n → α) : weave n v (fun _ => []) =
    List.ofFn v := by
  induction n with
  | zero => simp [weave]
  | succ n ih =>
    rw [weave, List.ofFn_succ]
    simp only [List.nil_append]
    exact congrArg (List.cons _) (ih (Fin.tail v))

private lemma merge_weave {m : ℕ} (p : LineagePair (m + 2)) (b : Bool) (e : P (m + 1)) (f :
    Fin (m + 2) → BinaryTree ℕ) :
    (fun k => BinarySearchTree.inorder (merged p b f (e k))) =
      collapse (gap p e) m (fun k => BinarySearchTree.inorder (f (layout p b e k))) := by
  funext k
  by_cases hk : k = gap p e
  · subst k
    rw [collapse, ite_eq_left rfl, layout_l, layout_r]
    simp [merged, gap, skip_kept, BinarySearchTree.inorder_node]
  · have ne : (hi p).succAbove (e k) ≠ lo p := by
      intro h
      apply hk
      apply e.injective
      rw [gap, Equiv.apply_symm_apply]
      apply Fin.succAbove_right_injective (p := hi p)
      exact h.trans (skip_kept p).symm
    rw [collapse, ite_eq_right hk, merged, ite_eq_right ne]
    simp only [layout, Equiv.trans_apply, ins_skip]
    cases b <;> simp [turn, Equiv.swap_apply_of_ne_of_ne ne (Fin.succAbove_ne _ _)]

private lemma rank_insert {m : ℕ} (j : Fin (m + 1)) (u : P m) :
    (fun k => (ins j (Fin.last m) u k).val) = j.insertNth m (fun k => (u k).val) := by
  funext k; cases k using Fin.succAboveCases j <;> simp [ins_self, ins_skip]

private lemma inorder_drawing (n : ℕ) (h : H n) (b : Bits n) (f : Fin (n + 1) → BinaryTree ℕ) :
    BinarySearchTree.inorder (drawing n h b f) =
      weave n (fun k => ((encode n h b).1 k).val) (fun k =>
        BinarySearchTree.inorder (f ((encode n h b).2 k))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drawing, ih]; simp only [encode, rank_insert, weave_insert, merge_weave]

private lemma split_key {α : Type*} [DecidableEq α] (k : α) (l r : List α) (hk : k ∉ l) :
    CartesianTree.splitAtFirst k (l ++ k::r) = (l, r) := by
  induction l with
  | nil => simp [CartesianTree.splitAtFirst]
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hk
    simp [CartesianTree.splitAtFirst, Ne.symm hk.1, ih hk.2]

-- With distinct keys, the heap condition and inorder traversal uniquely determine the tree.

private lemma unique_cart {α : Type*} [LinearOrder α] (t u : BinaryTree α)
    (ht : CartesianTree.HeapOrdered t) (hu : CartesianTree.HeapOrdered u)
    (he : BinarySearchTree.inorder t = BinarySearchTree.inorder u) (nd :
      (BinarySearchTree.inorder t).Nodup) : t = u := by
  induction t generalizing u with
  | nil => cases u with
           | nil => rfl
           | node v l r => simp [BinarySearchTree.inorder_node] at he
  | node k l r il ir =>
    cases u with
    | nil => simp [BinarySearchTree.inorder_node] at he
    | node a L R =>
      have rootLe {x y : α} {p q s t : BinaryTree α} (hh :
        CartesianTree.HeapOrdered (.node x p q)) (eq : BinarySearchTree.inorder (.node x p q) =
        BinarySearchTree.inorder (.node y s t)) : x ≤ y := by
        apply CartesianTree.root_le_of_heapOrdered hh rfl
        apply BinarySearchTree.mem_inorder.mp
        rw [eq]
        simp [BinarySearchTree.inorder_node]
      have ka := le_antisymm (rootLe ht he) (rootLe hu he.symm); subst a
      have ndu := he ▸ nd
      simp only [BinarySearchTree.inorder_node, List.nodup_append, List.nodup_cons] at nd ndu
      simp only [BinarySearchTree.inorder_node] at he
      have left := congrArg (CartesianTree.splitAtFirst k) he
      rw [split_key _ _ _ (fun h => nd.2.2 k h k (by simp) rfl),
        split_key _ _ _ (fun h => ndu.2.2 k h k (by simp) rfl)] at left
      exact congrArg₂ (BinaryTree.node k) (il L ht.1 hu.1 (congrArg Prod.fst left) nd.1) (ir R
        ht.2.1 hu.2.1 (congrArg Prod.snd left) nd.2.1.2)

private lemma recover {α : Type*} [LinearOrder α] (t : BinaryTree α) (ht :
    CartesianTree.HeapOrdered t) (hd : (BinarySearchTree.inorder t).Nodup) :
    t = CartesianTree.build (BinarySearchTree.inorder t) :=
  unique_cart _ _ ht (CartesianTree.heapOrdered_build _) (CartesianTree.inorder_build _).symm hd

private lemma encode_shape (n : ℕ) (h : H n) (b : Bits n) :
    kingmanShape h = extendedShape (List.ofFn fun k => ((encode n h b).1 k).val) := by
  let t := drawing n h b (fun _ => .nil)
  have ht : CartesianTree.HeapOrdered t := heap_drawing n h b _ (fun _ => trivial) (fun _ =>
    trivial)
  have ino : BinarySearchTree.inorder t = List.ofFn (fun k => ((encode n h b).1 k).val) :=
    (inorder_drawing n h b _).trans (weave_empty ..)
  have hd : (BinarySearchTree.inorder t).Nodup := ino ▸ List.nodup_ofFn.mpr
    (Fin.val_injective.comp (encode n h b).1.injective)
  calc _ = completeValleys t := (shape_drawing n h b (fun _ => .nil)).symm
       _ = _ := by rw [recover t ht hd, ino]; rfl

private lemma ino_map {α β : Type*} (g : α → β) (t : BinaryTree α) :
    BinarySearchTree.inorder (t.map g) = (BinarySearchTree.inorder t).map g := by
  induction t with
  | nil => rfl
  | node k l r il ir => simp [BinaryTree.map, BinarySearchTree.inorder_node, il, ir]

private lemma complete_map {α β : Type*} (g : α → β) (t : BinaryTree α) :
    completeValleys (t.map g) = completeValleys t := by
  induction t with
  | nil => rfl
  | node k l r il ir => simp [BinaryTree.map, completeValleys, il, ir]

private lemma heap_map {α β : Type*} [LinearOrder α] [LinearOrder β] (g : α → β) (hg :
    Monotone g) (t : BinaryTree α) (ht : CartesianTree.HeapOrdered t) :
    CartesianTree.HeapOrdered (t.map g) := by
  induction t with
  | nil => trivial
  | node k l r il ir =>
    have aux (s : BinaryTree α) (h : BinarySearchTree.All (k ≤ ·) s) : BinarySearchTree.All (g k ≤
      ·) (s.map g) := by
      rw [CartesianTree.all_iff_forall_inorder, ino_map]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hg ((CartesianTree.all_iff_forall_inorder.mp h) x hx)
    exact ⟨il ht.1, ir ht.2.1, aux l ht.2.2.1, aux r ht.2.2.2⟩

open MathlibExt.Probability.Statistics.Measurement (sampleRank)

private def rankKey {n : ℕ} (w : Fin n → ℝ) (x : ℝ) : ℕ := (univ.filter fun i => w i < x).card

private lemma shape_rank {n : ℕ} (w : Fin n → ℝ) (hw : Function.Injective w) :
    extendedShape (List.ofFn w) = extendedShape (List.ofFn fun i => sampleRank w i - 1) := by
  let t := CartesianTree.build (List.ofFn w)
  let g := rankKey w
  have hg : Monotone g := fun a b h => Finset.card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,
    ((mem_filter.mp hi).2 : w i < a).trans_le h⟩)
  have rk (i) : sampleRank w i = 1 + g (w i) := rfl
  have gi : Function.Injective (g ∘ w) := by
    intro i j eq
    apply hw; by_contra ne
    rcases lt_or_gt_of_ne ne with h | h
    · have h' := (MathlibExt.Probability.Statistics.Measurement.sampleRank_lt_sampleRank_iff w i
        j).mpr h
      simp only [rk, Nat.add_lt_add_iff_left] at h'; exact h'.ne eq
    · have h' := (MathlibExt.Probability.Statistics.Measurement.sampleRank_lt_sampleRank_iff w j
        i).mpr h
      simp only [rk, Nat.add_lt_add_iff_left] at h'; exact h'.ne' eq
  have ino : BinarySearchTree.inorder (t.map g) = List.ofFn (g ∘ w) := by rw [ino_map,
    CartesianTree.inorder_build, List.map_ofFn]
  have h := recover (t.map g) (heap_map g hg t (CartesianTree.heapOrdered_build _)) (ino ▸
    List.nodup_ofFn.mpr gi)
  rw [ino] at h
  calc _ = completeValleys (t.map g) := (complete_map g t).symm
       _ = _ := by rw [h]; unfold extendedShape; simp [rk, Function.comp_def]

private lemma avg_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ) :
    (𝔼 x : α × β, f x.1) = 𝔼 x : α, f x := by
  rw [← Finset.univ_product_univ, Finset.expect_product]; simp

private def predValue (A : Set Shape) (t : Shape) : ℝ := by classical exact if t ∈ A then 1 else 0
-- Average over orientations on the history side and over leaf orders on the rank side.

private lemma counting (n : ℕ) (A : Set Shape) :
    (𝔼 h : H n, predValue A (kingmanShape h)) =
      𝔼 e : P n, predValue A (extendedShape (List.ofFn fun k => (e k).val)) := by
  rw [← avg_fst (β := Bits n) (fun h : H n => predValue A (kingmanShape h)),
    ← avg_fst (β := P (n + 1)) (fun e : P n => predValue A (extendedShape (List.ofFn fun k =>
      (e k).val)))]
  exact Fintype.expect_equiv (coding n) _ _ (fun z =>
    congrArg (predValue A) (encode_shape n z.1 z.2))

private lemma uniform_event {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (mass : Measure α) (hm : ∀ a, mass {a} =
      (Fintype.card α : ℝ≥0∞)⁻¹) (F : α → Shape) (A : Set Shape) :
    (mass {a | F a ∈ A}).toReal = 𝔼 a : α, predValue A (F a) := by
  classical
  have eq : mass = Measure.uniformOfFinset (univ : Finset α) := by
    apply Measure.ext_of_singleton
    intro a
    rw [hm, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ a), card_univ]
  rw [eq, Measure.uniformOfFinset_apply, ENNReal.toReal_div, Fintype.expect_eq_sum_div_card]
  simp only [card_univ, ENNReal.toReal_natCast, predValue, Set.mem_ofPred_eq, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one]

/-- **Finite shape law** (Kovchegov and Zaliapin, Theorem 21). For Kingman's tree on
`n + 1` leaves and an extended white noise with `n` independent, identically distributed,
atomless valley heights, every event of unordered, unlabelled shapes has the same probability.
For `n = 0` both shapes are a single leaf. At positive `n` extend the sample by peaks above
adjacent minima as in Example 15; only the order of the minima matters. In particular (183),
pruning the Kingman shape once has the law of the ordinary sample's level-set tree. -/
public theorem kingman_whiteNoise_shape_law (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n : ℕ) : SameShapeLaw μ n := by
  classical
  intro A
  let ν := Measure.pi (fun _ : Fin n => μ)
  let X (i : Fin n) (w : Fin n → ℝ) := w i
  have hind : iIndepFun X ν := iIndepFun_pi (X := fun _ x => x) (fun _ =>
    measurable_id.aemeasurable)
  have law (i : Fin n) : HasLaw (X i) μ ν := ⟨(measurable_pi_apply i).aemeasurable, by
    simpa [ν, X, Function.eval] using Measure.pi_map_eval (fun _ : Fin n => μ) i⟩
  have hsing (x : ℝ) : μ {x} = 0 := by
    by_contra h
    exact NoAtoms.not_isAtom (μ := μ) {x} (Measure.isAtom_singleton_iff.mpr (pos_iff_ne_zero.mpr h))
  have hd := ae_injective_of_nonatomic hind μ law hsing
  have hr := sampleRank_uniform_of_nonatomic hind μ law hsing
  let B : Set (Fin n → ℕ) := {r | extendedShape (List.ofFn fun i => r i - 1) ∈ A}
  have mb : MeasurableSet B := B.to_countable.measurableSet
  have rankEvent : ν {w | extendedShape (List.ofFn w) ∈ A} = rankLaw n B := by
    rw [← hr.map_eq, Measure.map_apply_of_aemeasurable hr.aemeasurable mb]
    apply measure_congr; filter_upwards [hd] with w hw
    exact iff_of_eq (congrArg (· ∈ A) (shape_rank w hw))
  have pe : ((rankLaw n) B).toReal = 𝔼 e : P n, predValue A (extendedShape (List.ofFn fun i =>
    (e i).val)) := by
    have inj : Function.Injective (@permVec n) := by
      intro f g eq
      ext i
      exact Nat.add_right_cancel (congrFun eq i)
    rw [rankLaw, Measure.uniformOfFinset_apply, filter_image, card_image_of_injective _ inj,
      card_image_of_injective _ inj, ENNReal.toReal_div, Fintype.expect_eq_sum_div_card]
    simp only [B, Set.mem_ofPred_eq, permVec, Nat.add_sub_cancel, card_univ,
      ENNReal.toReal_natCast, predValue, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change randomJoining (n + 1) _ = ν _
  rw [rankEvent]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [uniform_event (randomJoining (n + 1)) (fun h => by rw [randomJoining_singleton_eq_inv,
    card_rankedHistory]), pe]
  exact counting n A

end
end WantedExt.Biology.PopulationGenetics.Coalescent.KingmanHortonWanted
