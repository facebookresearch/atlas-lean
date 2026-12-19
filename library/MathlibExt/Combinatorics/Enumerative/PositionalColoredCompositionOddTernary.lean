/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositionChooseTwo
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases

/-!
# Odd colored compositions and avoiding ternary strings

Split the word at every `02`. In a word avoiding `01` and `12`, this is the only possible rise,
so the pieces are weakly decreasing (and may be empty). A piece of length `m` contributes a
part of size `m + 2`, with its color specified by the three multiplicities of the letters.
Stars and bars counts these colors by `(m + 2).choose 2`.
-/

open List

namespace MetaMathlibExt
namespace PositionalColoredCompositionOddTernary

private abbrev Letter := Fin 3

private def step (a b : Letter) : Prop := b ≤ a ∨ a = 0 ∧ b = 2

private theorem step_iff (a b : Letter) :
    step a b ↔ ¬ (a = 0 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 2) := by
  unfold step
  fin_cases a <;> fin_cases b <;> decide

private theorem chain_step_iff (w : List Letter) :
    w.IsChain step ↔ ¬ [0, 1] <:+: w ∧ ¬ [1, 2] <:+: w := by
  constructor
  · intro hw
    rw [isChain_iff_forall_rel_of_append_cons_cons] at hw
    refine ⟨?_, ?_⟩
    · rintro ⟨l, r, h⟩
      exact (step_iff 0 1).mp (hw (by simpa [append_assoc] using h.symm)) |>.1 ⟨rfl, rfl⟩
    · rintro ⟨l, r, h⟩
      exact (step_iff 1 2).mp (hw (by simpa [append_assoc] using h.symm)) |>.2 ⟨rfl, rfl⟩
  · rintro ⟨h01, h12⟩
    apply (w.isChain_isInfix).imp
    intro a b h
    rw [step_iff]
    exact ⟨fun ⟨ha, hb⟩ => h01 (ha ▸ hb ▸ h), fun ⟨ha, hb⟩ => h12 (ha ▸ hb ▸ h)⟩

-- Store the first piece separately: even the empty word has one piece.
private def splitPieces : List Letter → List Letter × List (List Letter)
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: w =>
    if a = 0 ∧ b = 2 then
      let p := splitPieces w
      ([], p.1 :: p.2)
    else
      let p := splitPieces (b :: w)
      (a :: p.1, p.2)

private def joinPieces (p : List Letter × List (List Letter)) : List Letter :=
  p.1 ++ p.2.flatMap fun s => [0, 2] ++ s

private theorem join_splitPieces (w : List Letter) (hw : w.IsChain step) :
    joinPieces (splitPieces w) = w ∧ (splitPieces w).1.IsChain (· ≥ ·) ∧
      ∀ s ∈ (splitPieces w).2, s.IsChain (· ≥ ·) := by
  match w with
  | [] => simp [splitPieces, joinPieces]
  | [a] => simp [splitPieces, joinPieces]
  | a :: b :: w =>
    obtain ⟨hab, hb⟩ := isChain_cons_cons.mp hw
    rw [splitPieces]
    split
    · next h =>
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hjoin, hs, hss⟩ := join_splitPieces w hb.tail
        refine ⟨?_, isChain_nil, ?_⟩
        · simpa [joinPieces] using congrArg (fun l => 0 :: 2 :: l) hjoin
        · simpa using ⟨hs, hss⟩
    · next h =>
        obtain ⟨hjoin, hs, hss⟩ := join_splitPieces (b :: w) hb
        refine ⟨?_, ?_, hss⟩
        · simpa [joinPieces] using congrArg (a :: ·) hjoin
        · change (a :: (splitPieces (b :: w)).1).IsChain (· ≥ ·)
          cases he : (splitPieces (b :: w)).1 with
          | nil => simp
          | cons c s =>
              have hcb : c = b := by simpa [joinPieces, he] using congrArg List.head? hjoin
              exact isChain_cons_cons.mpr ⟨hcb ▸ hab.resolve_right h, he ▸ hs⟩

private theorem splitPieces_append (s t : List Letter) (hs : s.IsChain (· ≥ ·))
    (ht : t.head? ≠ some 2) :
    splitPieces (s ++ t) = (s ++ (splitPieces t).1, (splitPieces t).2) := by
  induction s with
  | nil => simp
  | cons a s ih =>
      cases s with
      | nil =>
          cases t with
          | nil => simp [splitPieces]
          | cons b t =>
              have hb : b ≠ 2 := by simpa using ht
              simp [splitPieces, hb]
      | cons b s =>
          obtain ⟨hab, hs⟩ := isChain_cons_cons.mp hs
          have h : ¬ (a = 0 ∧ b = 2) := by
            rintro ⟨rfl, rfl⟩
            exact (by decide : ¬ ((2 : Letter) ≤ 0)) hab
          change splitPieces (a :: b :: (s ++ t)) = _
          rw [splitPieces, ite_eq_right h, ← (List.cons_append (a := b) (as := s) (bs := t)), ih hs]
          rfl

private theorem splitPieces_join (s : List Letter) (ss : List (List Letter))
    (hs : s.IsChain (· ≥ ·)) (hss : ∀ t ∈ ss, t.IsChain (· ≥ ·)) :
    splitPieces (joinPieces (s, ss)) = (s, ss) := by
  induction ss generalizing s with
  | nil => simpa [joinPieces, splitPieces] using splitPieces_append s [] hs (by simp)
  | cons t ts ih =>
      change splitPieces (s ++ 0 :: 2 :: joinPieces (t, ts)) = (s, t :: ts)
      rw [splitPieces_append _ _ hs (by simp)]
      simp [splitPieces, ih t (hss t (by simp)) (fun u hu => hss u (by simp [hu]))]

private theorem chain_joinPieces (s : List Letter) (ss : List (List Letter))
    (hs : s.IsChain (· ≥ ·)) (hss : ∀ t ∈ ss, t.IsChain (· ≥ ·)) :
    (joinPieces (s, ss)).IsChain step := by
  induction ss generalizing s with
  | nil =>
      have h : s.IsChain step := hs.imp fun _ _ h => Or.inl h
      simpa [joinPieces] using h
  | cons t ts ih =>
      change (s ++ 0 :: 2 :: joinPieces (t, ts)).IsChain step
      refine isChain_append.mpr ⟨hs.imp (fun _ _ h => Or.inl h), ?_, ?_⟩
      · apply isChain_cons_cons.mpr
        refine ⟨Or.inr ⟨rfl, rfl⟩, isChain_cons.mpr ⟨fun b _ => Or.inl ?_, ?_⟩⟩
        · exact Fin.le_last b
        · exact ih t (hss t (by simp)) (fun u hu => hss u (by simp [hu]))
      · intro a _ b hb
        simp only [head?_cons, Option.mem_some_iff] at hb
        subst b
        exact Or.inl (Fin.zero_le a)

private def slots (s : List Letter) : ℕ := s.length + 2

private theorem length_joinPieces (s : List Letter) (ss : List (List Letter)) :
    (joinPieces (s, ss)).length + 2 = ((s :: ss).map slots).sum := by
  induction ss generalizing s with
  | nil => simp [joinPieces, slots]
  | cons t ts ih =>
      change (s ++ 0 :: 2 :: joinPieces (t, ts)).length + 2 = ((s :: t :: ts).map slots).sum
      have ht := ih t
      simp only [slots, length_append, length_cons, map_cons, sum_cons] at ht ⊢
      omega

private abbrev Pieces (n : ℕ) := {p : List Letter × List (List Letter) //
  (∀ s ∈ p.1 :: p.2, s.IsChain (· ≥ ·)) ∧ ((p.1 :: p.2).map slots).sum = n}

private def wordEquiv (m : ℕ) : {w : List Letter // w.length = m ∧ w.IsChain step} ≃
    Pieces (m + 2) where
  toFun w := by
    obtain ⟨hjoin, hs, hss⟩ := join_splitPieces w.1 w.2.2
    refine ⟨splitPieces w.1, List.forall_mem_cons.mpr ⟨hs, hss⟩, ?_⟩
    rw [← length_joinPieces, Prod.mk.eta, hjoin, w.2.1]
  invFun p := ⟨joinPieces p.1, by
    have hl := length_joinPieces p.1.1 p.1.2
    rw [Prod.mk.eta, p.2.2] at hl
    exact ⟨by omega, chain_joinPieces _ _ (p.2.1 _ (by simp))
      (fun s hs => p.2.1 s (mem_cons_of_mem _ hs))⟩⟩
  left_inv w := Subtype.ext (join_splitPieces w.1 w.2.2).1
  right_inv p := Subtype.ext (by
    obtain ⟨⟨s, ss⟩, h, _⟩ := p
    exact splitPieces_join s ss (h _ (by simp)) (fun t ht => h t (mem_cons_of_mem _ ht)))

private abbrev Piece (p : ℕ) := {s : List Letter // slots s = p ∧ s.IsChain (· ≥ ·)}

-- Forget the order, then recover the unique decreasing representative by sorting.
private def pieceEquiv (p : ℕ) (hp : 2 ≤ p) : Piece p ≃ Sym Letter (p - 2) where
  toFun s := ⟨s.1, by
    change s.1.length = p - 2
    have h : s.1.length + 2 = p := s.2.1
    omega⟩
  invFun s := ⟨(s : Multiset Letter).sort (· ≥ ·), by
    simp only [slots, Multiset.length_sort, Sym.card_coe]
    exact ⟨by omega, isChain_iff_pairwise.mpr (Multiset.pairwise_sort _ _)⟩⟩
  left_inv s := Subtype.ext (by
    change (s.1 : Multiset Letter).sort (· ≥ ·) = s.1
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (isChain_iff_pairwise.mp s.2.2))
  right_inv s := Sym.coe_injective (Multiset.sort_eq _ _)

private theorem piece_isEmpty (p : ℕ) (hp : p < 2) : IsEmpty (Piece p) :=
  ⟨fun s => by have := s.2.1; simp only [slots] at this; omega⟩

private noncomputable instance (p : ℕ) : Fintype (Piece p) := by
  by_cases hp : 2 ≤ p
  · exact Fintype.ofEquiv _ (pieceEquiv p hp).symm
  · letI := piece_isEmpty p (by omega)
    exact Fintype.ofIsEmpty

private theorem card_piece (p : ℕ) : Fintype.card (Piece p) = p.choose 2 := by
  by_cases hp : 2 ≤ p
  · rw [Fintype.card_congr (pieceEquiv p hp), Sym.card_sym_eq_choose, Fintype.card_fin]
    have he : 3 + (p - 2) - 1 = p := by omega
    rw [he, Nat.choose_symm hp]
  · let _ := piece_isEmpty p (by omega)
    rw [Fintype.card_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]

private abbrev Colored (n : ℕ) :=
  Σ c : Composition n, (i : Fin c.blocks.length) → Piece (c.blocks.get i)

private def blockPieces {n : ℕ} (d : Colored n) : List (List Letter) :=
  List.ofFn fun i => (d.2 i).1

private theorem map_slots_blockPieces {n : ℕ} (d : Colored n) :
    (blockPieces d).map slots = d.1.blocks := by
  change (List.ofFn fun i => (d.2 i).1).map slots = d.1.blocks
  rw [List.map_ofFn]
  calc
    _ = List.ofFn (fun i : Fin d.1.blocks.length => d.1.blocks[i.val]) := by
      congr 1
      funext i
      exact (d.2 i).2.1
    _ = _ := List.ofFn_getElem

private theorem blockPieces_injective (n : ℕ) : Function.Injective (@blockPieces n) := by
  rintro ⟨c, f⟩ ⟨d, g⟩ h
  have hcd : c = d := Composition.ext (by
    simpa only [map_slots_blockPieces] using congrArg (List.map slots) h)
  subst d
  apply congrArg (Sigma.mk c)
  funext i
  exact Subtype.ext (congrFun (List.ofFn_injective h) i)

private def decorate {n : ℕ} (p : Pieces n) : Colored n := by
  let ss := p.1.1 :: p.1.2
  let c : Composition n := ⟨ss.map slots, by
    intro j hj
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hj
    simp [slots], p.2.2⟩
  refine ⟨c, fun i => ?_⟩
  have hi : (i : ℕ) < ss.length := by simpa [c] using i.isLt
  exact ⟨ss[i], by simp [c], p.2.1 _ (List.getElem_mem hi)⟩

private theorem blockPieces_decorate {n : ℕ} (p : Pieces n) :
    blockPieces (decorate p) = p.1.1 :: p.1.2 := by
  apply List.ext_getElem
  · simp only [blockPieces, decorate, List.length_ofFn, List.length_map]
  · intro i hi hj
    simp only [blockPieces, List.getElem_ofFn, decorate]
    rfl

private noncomputable def piecesEquiv {n : ℕ} (hn : n ≠ 0) : Pieces n ≃ Colored n :=
  Equiv.ofBijective decorate ⟨by
    intro p q h
    have he := congrArg blockPieces h
    rw [blockPieces_decorate, blockPieces_decorate, List.cons.injEq] at he
    exact Subtype.ext (Prod.ext he.1 he.2), by
    intro d
    have hmap := map_slots_blockPieces d
    cases h : blockPieces d with
    | nil =>
        rw [h, List.map_nil] at hmap
        exact (hn ((Composition.blocks_eq_nil d.1).mp hmap.symm)).elim
    | cons s ss =>
        have hd : ∀ t ∈ s :: ss, t.IsChain (· ≥ ·) := by
          rw [← h]
          intro t ht
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
          exact (d.2 i).2.2
        have hw : ((s :: ss).map slots).sum = n := by rw [← h, hmap, Composition.blocks_sum]
        exact ⟨⟨(s, ss), hd, hw⟩, blockPieces_injective n (by rw [blockPieces_decorate, h])⟩⟩

private theorem card_colored (n : ℕ) :
    Nat.card (Colored n) = ∑ c : Composition n, (c.blocks.map fun p => p.choose 2).prod := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.card_pi]
  simp_rw [card_piece]
  rw [← Fin.prod_ofFn]
  exact congrArg List.prod (List.ofFn_getElem_eq_map c.blocks (fun p => p.choose 2))

end PositionalColoredCompositionOddTernary

open PositionalColoredCompositionOddTernary in
/-- **Odd colored compositions and ternary strings.** For every $k \ge 1$, the number
$o(k) = c_{2,1}(k)$ of odd colored compositions of $k$, in which only the parts at odd positions
are colored, equals the number of strings of length $k - 1$ over the alphabet $\{0, 1, 2\}$ that
contain neither $01$ nor $12$ as two consecutive letters.

Source: Andrew Li and Hua Wang, *Combinatorics of Positional Colored Compositions*, INTEGERS 26
(2026), Article A49, Corollary 1 (`integers-2026-A49-cor-1`). -/
public theorem odd_eq_ternaryStrings_avoiding (k : ℕ) (hk : 1 ≤ k) :
    positionalColoredCompositionCount 2 1 k =
      {w : List (Fin 3) | w.length = k - 1 ∧ ¬ [0, 1] <:+: w ∧ ¬ [1, 2] <:+: w}.ncard := by
  rw [odd_eq_choose_two_colorCompositions k hk, ← card_colored, ← Nat.card_coe_set_eq]
  have hn : k - 1 + 2 = k + 1 := by omega
  rw [← hn]
  symm
  apply Nat.card_congr
  exact (Equiv.subtypeEquivRight fun w => and_congr_right fun _ => (chain_step_iff w).symm).trans
    ((wordEquiv (k - 1)).trans (piecesEquiv (by omega)))

end MetaMathlibExt
