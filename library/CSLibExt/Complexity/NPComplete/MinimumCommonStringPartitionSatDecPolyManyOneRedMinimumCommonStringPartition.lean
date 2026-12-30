/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumCommonStringPartitionDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to MINIMUM COMMON STRING PARTITION

The reduction constructs two strings from a graph. Each vertex contributes an even-length
path in the first string. Pairing every letter on a path saves one more block than the shifted
pairing. In the second string, the pairs required by the two endpoints of an edge overlap, so
the fully paired paths must form an independent set. Separators rule out longer common blocks,
and singleton padding makes the strings permutations of each other.

The polynomial-time encoder produces the two strings and a block bound. Composing it with the
reductions from SAT to CLIQUE and from CLIQUE to INDEPENDENT SET proves
`satDec_polyManyOneRed_minimumCommonStringPartition`.

Goldstein, Kolman and Zheng (2005), Theorem 2.2, establish the underlying hardness result.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition

/-- A tiling records the singleton letters and directed pairs, each in their order in the word. -/
private inductive Tiling {α : Type} : List α → List α → List (α × α) → Prop
  | nil : Tiling [] [] []
  | single {w s : List α} {d : List (α × α)} (a : α) : Tiling w s d → Tiling (a :: w) (a :: s) d
  | pair {w s : List α} {d : List (α × α)} (a b : α) :
    Tiling w s d → Tiling (a :: b :: w) s ((a, b) :: d)

private def letters {α : Type} (p : α × α) : List α := [p.1, p.2]

private theorem Tiling.append {α : Type} {u v s t : List α} {d e : List (α × α)}
    (hu : Tiling u s d) (hv : Tiling v t e) : Tiling (u ++ v) (s ++ t) (d ++ e) := by
  induction hu with
  | nil => exact hv
  | single a _ ih => exact .single a ih
  | pair a b _ ih => exact .pair a b ih

private theorem Tiling.singles {α : Type} (w : List α) : Tiling w w [] := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .single a ih

private theorem Tiling.perm_letters {α : Type} {w s : List α} {d : List (α × α)}
    (h : Tiling w s d) : w.Perm (s ++ d.flatMap letters) := by
  induction h with
  | nil => exact .nil
  | single a _ ih => exact ih.cons a
  | pair a b _ ih =>
    refine ((ih.cons b).cons a).trans ?_
    simpa only [List.flatMap_cons, letters, List.append_assoc, List.cons_append,
      List.nil_append] using
      (List.perm_append_comm (l₁ := [a, b]) (l₂ := _)).append_right _

private theorem Tiling.length_eq {α : Type} {w s : List α} {d : List (α × α)}
    (h : Tiling w s d) : w.length = s.length + 2 * d.length := by
  induction h with
  | nil => rfl
  | single a _ ih => simp only [List.length_cons]; omega
  | pair a b _ ih => simp only [List.length_cons]; omega

private theorem Tiling.blocks {α : Type} {w s : List α} {d : List (α × α)}
    (h : Tiling w s d) :
    ∃ p : List (List α), p.flatten = w ∧ p.Perm (s.map (fun a => [a]) ++ d.map letters) := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | single a _ ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    exact ⟨[a] :: p, rfl, hp.cons _⟩
  | pair a b _ ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    exact ⟨[a, b] :: p, rfl, (hp.cons _).trans List.perm_middle.symm⟩

private theorem feasible_of_tilings {u v s t : List ℕ} {d e : List (ℕ × ℕ)} {k : ℕ}
    (hw : u.Perm v) (hu : Tiling u s d) (hv : Tiling v t e) (hd : e.Perm d)
    (hk : u.length ≤ k + d.length) : MinimumCommonStringPartitionFeasible (u, v, k) := by
  obtain ⟨p, hpu, hp⟩ := hu.blocks
  obtain ⟨q, hqv, hq⟩ := hv.blocks
  have hs : t.Perm s := by
    apply (List.perm_append_right_iff (d.flatMap letters)).mp
    exact ((List.Perm.refl t).append (List.Perm.flatMap_right letters hd).symm).trans
      (hv.perm_letters.symm.trans (hw.symm.trans hu.perm_letters))
  refine ⟨p, q, hpu, hqv, hq.trans (((hs.map _).append (hd.map _)).trans hp.symm), ?_⟩
  change p.length ≤ k
  have hlen := hp.length_eq
  simp only [List.length_append, List.length_map] at hlen
  have := hu.length_eq
  omega

private theorem tiling_of_blocks {α : Type} (p : List (List α))
    (hp : ∀ b ∈ p, b.length ≤ 2) :
    ∃ (s : List α) (d : List (α × α)),
      Tiling p.flatten s d ∧ d = p.filterMap (fun b => match b with
        | [a, c] => some (a, c)
        | _ => none) ∧ p.flatten.length ≤ p.length + d.length := by
  induction p with
  | nil => exact ⟨[], [], .nil, rfl, le_rfl⟩
  | cons b p ih =>
    have hlen := hp b (List.mem_cons_self ..)
    obtain ⟨s, d, ht, rfl, hk⟩ := ih fun c hc => hp c (List.mem_cons_of_mem _ hc)
    rcases b with _ | ⟨a, _ | ⟨c, _ | ⟨e, b⟩⟩⟩
    · exact ⟨s, _, ht, rfl, Nat.le_trans hk (by simp)⟩
    · refine ⟨a :: s, _, .single a ht, rfl, ?_⟩
      simp only [List.flatten_cons, List.singleton_append, List.length_cons]
      omega
    · refine ⟨s, _, .pair a c ht, rfl, ?_⟩
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.length_cons]
      omega
    · simp at hlen

private theorem Tiling.infix_of_mem {α : Type} {w s : List α} {d : List (α × α)}
    (h : Tiling w s d) {p : α × α} (hp : p ∈ d) : letters p <:+: w := by
  induction h with
  | nil => simp at hp
  | single a _ ih => exact List.infix_cons (ih hp)
  | pair a b _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨[], _, rfl⟩
    · exact List.infix_cons (List.infix_cons (ih hp))

private theorem Tiling.no_pairs_of_short {α : Type} {w s : List α} {d : List (α × α)}
    (h : Tiling w s d) (hw : w.length < 2) : d = [] := by
  cases d with
  | nil => rfl
  | cons p d =>
    have hi := (h.infix_of_mem (List.mem_cons_self ..)).length_le
    simp [letters] at hi
    omega

private theorem Tiling.split_marker {α : Type} (u : List α) {v s : List α} {a : α}
    {d : List (α × α)} (h : Tiling (u ++ a :: v) s d)
    (ha : ∀ p ∈ d, p.1 ≠ a ∧ p.2 ≠ a) :
    ∃ s₁ s₂ d₁ d₂, s = s₁ ++ a :: s₂ ∧ d = d₁ ++ d₂ ∧
      Tiling u s₁ d₁ ∧ Tiling v s₂ d₂ := by
  match u with
  | [] =>
    cases h with
    | single _ h => exact ⟨[], _, [], _, rfl, rfl, .nil, h⟩
    | pair _ _ _ => exact ((ha _ (List.mem_cons_self ..)).1 rfl).elim
  | [x] =>
    cases h with
    | single _ h =>
      obtain ⟨s₁, s₂, d₁, d₂, rfl, rfl, h₁, h₂⟩ := h.split_marker [] ha
      exact ⟨x :: s₁, s₂, d₁, d₂, rfl, rfl, .single x h₁, h₂⟩
    | pair _ _ _ => exact ((ha _ (List.mem_cons_self ..)).2 rfl).elim
  | x :: y :: u =>
    cases h with
    | single _ h =>
      obtain ⟨s₁, s₂, d₁, d₂, rfl, rfl, h₁, h₂⟩ := h.split_marker (y :: u) ha
      exact ⟨x :: s₁, s₂, d₁, d₂, rfl, rfl, .single x h₁, h₂⟩
    | pair _ _ h =>
      obtain ⟨s₁, s₂, d₁, d₂, rfl, rfl, h₁, h₂⟩ :=
        h.split_marker u fun p hp => ha p (List.mem_cons_of_mem _ hp)
      exact ⟨s₁, s₂, (x, y) :: d₁, d₂, rfl, rfl, .pair x y h₁, h₂⟩
termination_by u.length

private inductive ChunkTiling {α : Type} : List (List α) → List (α × α) → Prop
  | nil : ChunkTiling [] []
  | cons {w s : List α} {d e : List (α × α)} {ws : List (List α)} :
    Tiling w s d → ChunkTiling ws e → ChunkTiling (w :: ws) (d ++ e)

private theorem ChunkTiling.append {α : Type} {xs ys : List (List α)}
    {d e : List (α × α)} (hx : ChunkTiling xs d) (hy : ChunkTiling ys e) :
    ChunkTiling (xs ++ ys) (d ++ e) := by
  induction hx with
  | nil => exact hy
  | cons h _ ih => simpa only [List.cons_append, List.append_assoc] using ChunkTiling.cons h ih

private theorem ChunkTiling.singles {α : Type} (xs : List (List α)) : ChunkTiling xs [] := by
  induction xs with
  | nil => exact .nil
  | cons w xs ih => exact .cons (Tiling.singles w) ih

private def framed (sep : List ℕ) (xs : List (List ℕ)) : List ℕ :=
  xs.flatMap (sep ++ ·) ++ sep

private theorem framed_cons (sep w : List ℕ) (ws : List (List ℕ)) :
    framed sep (w :: ws) = sep ++ (w ++ framed sep ws) := by
  simp [framed, List.append_assoc]

private theorem framed_head (a b c : ℕ) (ws : List (List ℕ)) :
    ∃ r, framed [a, b, c] ws = a :: r := by
  cases ws with
  | nil => exact ⟨[b, c], rfl⟩
  | cons w ws => exact ⟨_, (framed_cons ..).trans rfl⟩

private theorem ChunkTiling.render {xs : List (List ℕ)} {d : List (ℕ × ℕ)} (sep : List ℕ)
    (h : ChunkTiling xs d) : ∃ s, Tiling (framed sep xs) s d := by
  induction h with
  | nil => exact ⟨sep, Tiling.singles sep⟩
  | cons hw _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, by simpa [framed, List.append_assoc] using
      (Tiling.singles sep).append (hw.append hs)⟩

private theorem chunkTiling_of_render {a b c : ℕ} (xs : List (List ℕ)) {s : List ℕ}
    {d : List (ℕ × ℕ)} (h : Tiling (framed [a, b, c] xs) s d)
    (hd : ∀ p ∈ d, 3 ≤ p.1 ∧ 3 ≤ p.2) (ha : a < 3) (hb : b < 3) (hc : c < 3) :
    ChunkTiling xs d := by
  induction xs generalizing s d with
  | nil =>
    have hd' : d = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      have hm : p.1 ∈ [a, b, c] := (h.infix_of_mem hp).sublist.subset (by simp [letters])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      have := hd p hp
      omega
    exact hd' ▸ .nil
  | cons w ws ih =>
    have unused (x : ℕ) (hx : x < 3) (p : ℕ × ℕ) (hp : p ∈ d) :
        p.1 ≠ x ∧ p.2 ≠ x := by have := hd p hp; omega
    rw [framed_cons] at h
    change Tiling (a :: b :: c :: (w ++ framed [a, b, c] ws)) s d at h
    cases h with
    | pair _ _ _ => exact ((unused a ha _ (List.mem_cons_self ..)).1 rfl).elim
    | single _ h =>
      cases h with
      | pair _ _ _ => exact ((unused b hb _ (List.mem_cons_self ..)).1 rfl).elim
      | single _ h =>
        obtain ⟨s₁, s₂, d₁, d₂, -, rfl, h₁, h₂⟩ :=
          h.split_marker [] (unused c hc)
        have he : d₁ = [] := h₁.no_pairs_of_short (by simp)
        rw [he, List.nil_append] at hd ⊢
        obtain ⟨r, hr⟩ := framed_head a b c ws
        rw [hr] at h₂
        obtain ⟨s₃, s₄, d₃, d₄, -, rfl, h₃, h₄⟩ := h₂.split_marker w (by
          intro p hp
          have := hd p hp
          omega)
        exact .cons h₃ (ih (hr ▸ Tiling.single a h₄)
          (fun p hp => hd p (List.mem_append_right _ hp)))

private def before (a c x y : ℕ) : Prop :=
  (3 ≤ x ∧ 3 ≤ y) ∨ (x = a ∧ y = 1) ∨ (x = 1 ∧ y = c) ∨
    (x = c ∧ (y = a ∨ 3 ≤ y)) ∨ (3 ≤ x ∧ y = a)

private theorem framed_chain (a c : ℕ) (xs : List (List ℕ))
    (hx : ∀ w ∈ xs, ∀ x ∈ w, 3 ≤ x) :
    (framed [a, 1, c] xs).IsChain (before a c) := by
  have attach (w v : List ℕ) {x : ℕ} (hx : x = c ∨ 3 ≤ x)
      (hw : ∀ y ∈ w, 3 ≤ y) (hv : (a :: v).IsChain (before a c)) :
      (x :: (w ++ a :: v)).IsChain (before a c) := by
    induction w generalizing x with
    | nil =>
      apply List.isChain_cons_cons.mpr
      exact ⟨by unfold before; omega, hv⟩
    | cons y w ih =>
      have hy := hw y (List.mem_cons_self ..)
      apply List.isChain_cons_cons.mpr
      exact ⟨by unfold before; omega, ih (.inr hy) (fun z hz => hw z
        (List.mem_cons_of_mem _ hz))⟩
  induction xs with
  | nil =>
    simp [framed, List.isChain_cons_cons, before]
  | cons w ws ih =>
    obtain ⟨v, hv⟩ := framed_head a 1 c ws
    have htail := ih fun u hu => hx u (List.mem_cons_of_mem _ hu)
    rw [hv] at htail
    rw [framed_cons]
    change (a :: 1 :: c :: (w ++ framed [a, 1, c] ws)).IsChain (before a c)
    rw [hv, List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨by simp [before], by simp [before],
      attach w v (.inl rfl) (hx w (List.mem_cons_self ..)) htail⟩

private theorem infix_chain {α : Type} {R : α → α → Prop} {p w : List α}
    (h : p <:+: w) (hw : w.IsChain R) : p.IsChain R := by
  obtain ⟨u, v, rfl⟩ := h
  exact (List.isChain_append.mp (List.isChain_append.mp hw).1).2.1

private theorem common_pair_above_guards {xs ys : List (List ℕ)}
    (hx : ∀ w ∈ xs, ∀ x ∈ w, 3 ≤ x) (hy : ∀ w ∈ ys, ∀ y ∈ w, 3 ≤ y)
    {p : ℕ × ℕ} (h₁ : letters p <:+: framed [0, 1, 2] xs)
    (h₂ : letters p <:+: framed [2, 1, 0] ys) : 3 ≤ p.1 ∧ 3 ≤ p.2 := by
  have hleft := List.isChain_pair.mp (infix_chain h₁ (framed_chain 0 2 xs hx))
  have hright := List.isChain_pair.mp (infix_chain h₂ (framed_chain 2 0 ys hy))
  unfold before at hleft hright
  omega

private theorem high_infix_in_chunk {a b c : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3)
    {p : List ℕ} (hp : p ≠ []) (hhi : ∀ x ∈ p, 3 ≤ x) (xs : List (List ℕ))
    (h : p <:+: framed [a, b, c] xs) : ∃ w ∈ xs, p <:+: w := by
  have peel (x : ℕ) (hx : x < 3) (v : List ℕ) :
      p <:+: x :: v → p <:+: v := by
    intro h
    rcases List.infix_cons_iff.mp h with h | h
    · rcases h with ⟨r, hr⟩
      cases p with
      | nil => exact (hp rfl).elim
      | cons y p =>
        have he : y = x := (List.cons.inj hr).1
        have := hhi y (List.mem_cons_self ..)
        omega
    · exact h
  induction xs with
  | nil =>
    change p <:+: [a, b, c] at h
    have := (peel c hc [] (peel b hb _ (peel a ha _ h))).length_le
    exact (hp (List.length_eq_zero_iff.mp (by simpa using this))).elim
  | cons w ws ih =>
    rw [framed_cons] at h
    change p <:+: a :: b :: c :: (w ++ framed [a, b, c] ws) at h
    rcases List.infix_append_iff.mp (peel c hc _ (peel b hb _ (peel a ha _ h))) with
        h₁ | h₂ | ⟨l, r, he, hl, hr⟩
    · exact ⟨w, List.mem_cons_self .., h₁⟩
    · obtain ⟨z, hz, hz'⟩ := ih h₂
      exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
    · obtain ⟨v, hv⟩ := framed_head a b c ws
      rw [hv] at hr
      cases r with
      | nil => exact ⟨w, List.mem_cons_self .., by simpa [he] using hl.isInfix⟩
      | cons x r =>
        have hx : x = a := by
          obtain ⟨z, hz⟩ := hr
          exact (List.cons.inj hz).1
        have hm := hhi x (by simp [he])
        omega

private theorem framed_perm (sep : List ℕ) (xs : List (List ℕ)) :
    (framed sep xs).Perm ((List.replicate (xs.length + 1) sep).flatten ++ xs.flatten) := by
  induction xs with
  | nil => simp [framed]
  | cons w ws ih =>
    rw [framed_cons, List.length_cons, List.replicate_succ, List.flatten_cons,
      List.flatten_cons, List.append_assoc]
    apply List.Perm.append_left
    refine (ih.append_left w).trans ?_
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := w) (l₂ := (List.replicate (ws.length + 1) sep).flatten))
        |>.append_right ws.flatten

private def padded (xs ys : List (List ℕ)) : List (List ℕ) :=
  xs ++ ys.flatten.map (fun a => [a]) ++ List.replicate (ys.length + xs.flatten.length) []

private theorem padded_length_comm (xs ys : List (List ℕ)) :
    (padded xs ys).length = (padded ys xs).length := by
  simp only [padded, List.length_append, List.length_map, List.length_replicate]
  omega

private theorem padded_flatten (xs ys : List (List ℕ)) :
    (padded xs ys).flatten = xs.flatten ++ ys.flatten := by
  have singleton_flat (w : List ℕ) : (w.map (fun x => [x])).flatten = w := by
    induction w with
    | nil => rfl
    | cons x w ih => simp [ih]
  have empty_flat (n : ℕ) : (List.replicate n ([] : List ℕ)).flatten = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  simp only [padded, List.flatten_append, singleton_flat, empty_flat, List.append_nil]

private theorem padded_letters {xs ys : List (List ℕ)}
    (hx : ∀ w ∈ xs, ∀ x ∈ w, 3 ≤ x) (hy : ∀ w ∈ ys, ∀ x ∈ w, 3 ≤ x) :
    ∀ w ∈ padded xs ys, ∀ x ∈ w, 3 ≤ x := by
  intro w hw x hx'
  have hm : x ∈ (padded xs ys).flatten := List.mem_flatten.mpr ⟨w, hw, hx'⟩
  rw [padded_flatten, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨w, hw, hx'⟩ := List.mem_flatten.mp hm
    exact hx w hw x hx'
  · obtain ⟨w, hw, hx'⟩ := List.mem_flatten.mp hm
    exact hy w hw x hx'

private theorem padded_perm (xs ys : List (List ℕ)) :
    (framed [0, 1, 2] (padded xs ys)).Perm (framed [2, 1, 0] (padded ys xs)) := by
  refine (framed_perm _ _).trans (List.Perm.trans ?_ (framed_perm _ _).symm)
  rw [padded_length_comm xs ys, padded_flatten, padded_flatten]
  apply List.Perm.append _ List.perm_append_comm
  induction (padded ys xs).length + 1 with
  | zero => exact .nil
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    apply List.Perm.append _ ih
    exact (List.Perm.swap 1 0 [2]).trans
      (((List.Perm.swap 2 0 []).cons 1).trans (List.Perm.swap 2 1 [0]))

private theorem ChunkTiling.split {α : Type} (xs : List (List α)) {ys : List (List α)}
    {d : List (α × α)} (h : ChunkTiling (xs ++ ys) d) :
    ∃ dl dr, d = dl ++ dr ∧ ChunkTiling xs dl ∧ ChunkTiling ys dr := by
  induction xs generalizing d with
  | nil => exact ⟨[], d, rfl, .nil, h⟩
  | cons w xs ih =>
    cases h with
    | cons hw hrest =>
      obtain ⟨dl, dr, rfl, hl, hr⟩ := ih hrest
      exact ⟨_, dr, (List.append_assoc _ _ _).symm, .cons hw hl, hr⟩

private theorem ChunkTiling.empty_of_short {α : Type} {xs : List (List α)}
    {d : List (α × α)} (h : ChunkTiling xs d) (hx : ∀ w ∈ xs, w.length < 2) : d = [] := by
  induction h with
  | nil => rfl
  | cons hw hrest ih =>
    rw [hw.no_pairs_of_short (hx _ (List.mem_cons_self ..)),
      ih (fun w hw => hx w (List.mem_cons_of_mem _ hw)), List.nil_append]

private theorem ChunkTiling.unpad {xs ys : List (List ℕ)} {d : List (ℕ × ℕ)}
    (h : ChunkTiling (padded xs ys) d) : ChunkTiling xs d := by
  rw [padded, List.append_assoc] at h
  obtain ⟨dl, dr, rfl, hl, hr⟩ := h.split xs
  have he : dr = [] := hr.empty_of_short (by
    intro w hw
    rcases List.mem_append.mp hw with hm | hm
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
      simp
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hm
      simp)
  simpa [he] using hl

private theorem ChunkTiling.pad {xs ys : List (List ℕ)} {d : List (ℕ × ℕ)}
    (h : ChunkTiling xs d) : ChunkTiling (padded xs ys) d := by
  rw [padded, List.append_assoc]
  simpa using h.append (ChunkTiling.singles _)

private theorem padded_feasible_iff {xs ys : List (List ℕ)} (k : ℕ)
    (hx : ∀ w ∈ xs, ∀ x ∈ w, 3 ≤ x) (hy : ∀ w ∈ ys, ∀ x ∈ w, 3 ≤ x)
    (htriple : ∀ a b c : ℕ, (∃ w ∈ xs, [a, b, c] <:+: w) →
      (∃ w ∈ ys, [a, b, c] <:+: w) → False) :
    MinimumCommonStringPartitionFeasible
      (framed [0, 1, 2] (padded xs ys), framed [2, 1, 0] (padded ys xs), k) ↔
      ∃ d e, ChunkTiling xs d ∧ ChunkTiling ys e ∧ e.Perm d ∧
        (framed [0, 1, 2] (padded xs ys)).length ≤ k + d.length := by
  let u := framed [0, 1, 2] (padded xs ys)
  let v := framed [2, 1, 0] (padded ys xs)
  have high {a b : ℕ} (h₁ : [a, b] <:+: u) (h₂ : [a, b] <:+: v) :
      3 ≤ a ∧ 3 ≤ b := common_pair_above_guards (padded_letters hx hy)
        (padded_letters hy hx) (p := (a, b)) h₁ h₂
  have long_infix {a b c : ℕ} (h₁ : [a, b, c] <:+: u) (h₂ : [a, b, c] <:+: v) :
      False := by
    have h12 : [a, b] <:+: [a, b, c] := ⟨[], [c], rfl⟩
    have h23 : [b, c] <:+: [a, b, c] := ⟨[a], [], rfl⟩
    have high₁ := high (h12.trans h₁) (h12.trans h₂)
    have high₂ := high (h23.trans h₁) (h23.trans h₂)
    have hhi : ∀ x ∈ [a, b, c], 3 ≤ x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · exact high₁.1
      · exact high₁.2
      · exact high₂.2
    have crop {as bs : List (List ℕ)} :
        (∃ w ∈ padded as bs, [a, b, c] <:+: w) → ∃ w ∈ as, [a, b, c] <:+: w := by
      rintro ⟨w, hw, ht⟩
      rw [padded, List.mem_append, List.mem_append] at hw
      have hl := ht.length_le
      rcases hw with (hw | hw) | hw
      · exact ⟨w, hw, ht⟩
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
        simp at hl
      · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hw
        simp at hl
    exact htriple _ _ _
      (crop (high_infix_in_chunk (by decide) (by decide) (by decide) (by simp) hhi _ h₁))
      (crop (high_infix_in_chunk (by decide) (by decide) (by decide) (by simp) hhi _ h₂))
  constructor
  · rintro ⟨p, q, hp, hq, hperm, hk⟩
    change p.flatten = u at hp
    change q.flatten = v at hq
    have short : ∀ b ∈ p, b.length ≤ 2 := by
      intro b hb
      have h₁ := hp ▸ List.infix_of_mem_flatten hb
      have h₂ := hq ▸ List.infix_of_mem_flatten (hperm.symm.subset hb)
      rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · decide
      · simp
      · simp
      · have h : [a, b, c] <:+: a :: b :: c :: t := ⟨[], t, rfl⟩
        exact (long_infix (h.trans h₁) (h.trans h₂)).elim
    obtain ⟨s, d, ht, hd, hk'⟩ := tiling_of_blocks p short
    obtain ⟨t, e, ht', he, -⟩ := tiling_of_blocks q (fun b hb => short b (hperm.subset hb))
    have hde : e.Perm d := by rw [hd, he]; exact hperm.filterMap _
    rw [hp] at ht hk'
    rw [hq] at ht'
    have habove (p : ℕ × ℕ) (hp : p ∈ d) : 3 ≤ p.1 ∧ 3 ≤ p.2 :=
      high (ht.infix_of_mem hp) (ht'.infix_of_mem (hde.symm.subset hp))
    refine ⟨d, e, (chunkTiling_of_render _ ht habove (by decide) (by decide) (by decide)).unpad,
      (chunkTiling_of_render _ ht' (fun p hp => habove p (hde.subset hp))
        (by decide) (by decide) (by decide)).unpad, hde, ?_⟩
    exact hk'.trans (Nat.add_le_add_right hk _)
  · rintro ⟨d, e, hd, he, hperm, hk⟩
    obtain ⟨s, hs⟩ := (hd.pad (ys := ys)).render [0, 1, 2]
    obtain ⟨t, ht⟩ := (he.pad (ys := xs)).render [2, 1, 0]
    exact feasible_of_tilings (padded_perm xs ys) hs ht hperm hk

/-! ### Tiling a vertex path -/

private def consecutive {α : Type} (w : List α) : List (α × α) :=
  w.zip w.tail

private theorem Tiling.sublist_consecutive {α : Type} {w s : List α}
    {d : List (α × α)} (h : Tiling w s d) : d.Sublist (consecutive w) := by
  induction h with
  | nil => exact .slnil
  | @single w s d a h ih =>
    cases w with
    | nil => exact ih
    | cons b w => exact ih.cons _
  | @pair w s d a b h ih =>
    cases w with
    | nil => exact ih.cons_cons _
    | cons c w => exact (ih.cons _).cons_cons _

private theorem ChunkTiling.sublist_consecutive {α : Type} {xs : List (List α)}
    {d : List (α × α)} (h : ChunkTiling xs d) : d.Sublist (xs.flatMap consecutive) := by
  induction h with
  | nil => exact .slnil
  | cons hw _ ih => exact hw.sublist_consecutive.append ih

private def alternating {α : Type} : List α → List (α × α)
  | a :: b :: w => (a, b) :: alternating w
  | _ => []

private theorem Tiling.full {α : Type} {w : List α} {d : List (α × α)} (h : Tiling w [] d) :
    d = alternating w := by
  generalize hs : ([] : List α) = s at h
  induction h with
  | nil => rfl
  | single _ _ _ => simp at hs
  | pair a b _ ih => simp [alternating, ih hs]

private theorem alternating_tiling {α : Type} (w : List α) :
    ∃ s, Tiling w s (alternating w) ∧ s.length = w.length % 2 := by
  induction w using List.twoStepInduction with
  | nil => exact ⟨[], .nil, rfl⟩
  | singleton a => exact ⟨[a], .single a .nil, rfl⟩
  | cons_cons a b w ih =>
    obtain ⟨s, h, hlen⟩ := ih
    exact ⟨s, .pair a b h, by simp only [List.length_cons]; omega⟩

private theorem Tiling.even_max {α : Type} {w s : List α} {d : List (α × α)}
    {n : ℕ} (h : Tiling w s d) (hw : w.length = 2 * n) :
    d.length ≤ n ∧ (d.length = n → d = alternating w) := by
  have he := h.length_eq
  refine ⟨by omega, fun hlen => ?_⟩
  have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
  exact (hs ▸ h).full

private theorem shifted_tiling {α : Type} (a : α) (w : List α) :
    ∃ s, Tiling (a :: w) s (alternating w) ∧ s.length = 1 + w.length % 2 := by
  obtain ⟨s, h, hlen⟩ := alternating_tiling w
  exact ⟨a :: s, .single a h, by simp [hlen, Nat.add_comm]⟩

private theorem one_pair_of_triple {α : Type} {s : List α} {d : List (α × α)}
    (a b c : α) (h : Tiling [a, b, c] s d) : d.length ≤ 1 := by
  have := h.length_eq
  simp only [List.length_cons, List.length_nil] at this
  omega

private theorem ChunkTiling.not_both {α : Type} {xs : List (List α)} {d : List (α × α)}
    {a b c : α} (hw : [a, b, c] ∈ xs) (hd : (xs.flatMap consecutive).Nodup)
    (hne : (a, b) ≠ (b, c)) (ht : ChunkTiling xs d) : (a, b) ∈ d → (b, c) ∉ d := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hw
  obtain ⟨dl, dr, rfl, hl, hrest⟩ := ht.split u
  cases hrest with
  | @cons _ _ dm dq _ hm hr =>
    simp only [List.flatMap_append, List.flatMap_cons, consecutive, List.tail_cons,
      List.zip_cons_cons, List.zip_nil_right] at hd
    obtain ⟨_, hh, hdleft⟩ := List.nodup_append.mp hd
    obtain ⟨_, _, hdright⟩ := List.nodup_append.mp (by simpa using hh :
      ([(a, b), (b, c)] ++ v.flatMap consecutive).Nodup)
    have inside {p : α × α} (hp : p ∈ [(a, b), (b, c)]) :
        p ∈ dl ++ (dm ++ dq) → p ∈ dm := by
      simp only [List.mem_append]
      rintro (hl' | hm' | hr')
      · exfalso
        exact hdleft p (hl.sublist_consecutive.subset hl') p
          (List.mem_append_left _ hp) rfl
      · exact hm'
      · exfalso
        exact hdright p hp p (hr.sublist_consecutive.subset hr') rfl
    intro hl' hr'
    have h₁ := inside (by simp) hl'
    have h₂ := inside (by simp) hr'
    have hlen := one_pair_of_triple a b c hm
    rcases dm with _ | ⟨p, _ | ⟨q, t⟩⟩
    · simp at h₁
    · simp only [List.mem_singleton] at h₁ h₂
      exact hne (h₁.trans h₂.symm)
    · simp at hlen

/-! ### Vertex paths and edge chunks -/

private abbrev Site := ℕ × ℕ × Fin 4

private def code (t i j : ℕ) : ℕ := 8 * Nat.pair i j + t + 3

private def leftLetter (i j : ℕ) : ℕ :=
  if j < i then code 1 j i else code 0 i j

private def rightLetter (i j : ℕ) : ℕ :=
  if i < j then code 1 i j else code 2 i j

private def duo : Site → ℕ × ℕ
  | (i, j, 0) => (leftLetter i j, rightLetter i j)
  | (i, j, 1) => (rightLetter i j, code 3 i j)
  | (i, j, 2) => (code 3 i j, code 4 i j)
  | (i, j, 3) => (code 4 i j, leftLetter i (j + 1))

private theorem code_eq {t u i j x y : ℕ} (ht : t < 5) (hu : u < 5) :
    code t i j = code u x y ↔ t = u ∧ i = x ∧ j = y := by
  unfold code
  constructor
  · intro h
    have he : t = u := by omega
    have hp : Nat.pair i j = Nat.pair x y := by omega
    exact ⟨he, Nat.pair_eq_pair.mp hp⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem duo_injective : Function.Injective duo := by
  rintro ⟨i, j, t⟩ ⟨x, y, u⟩ h
  fin_cases t <;> fin_cases u <;>
    simp only [duo, Prod.mk.injEq, leftLetter, rightLetter] at h ⊢ <;>
    (try split_ifs at h) <;>
    simp (disch := decide) [code_eq] at h
  all_goals exact ⟨by omega, by omega, trivial⟩

private def row (i j : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => [leftLetter i j, rightLetter i j, code 3 i j, code 4 i j] ++ row i (j + 1) m

private def rowSites (i j : ℕ) : ℕ → List Site
  | 0 => []
  | m + 1 => [(i, j, 0), (i, j, 1), (i, j, 2)] ++
      (if m = 0 then [] else [(i, j, 3)]) ++ rowSites i (j + 1) m

private theorem length_row (i j m : ℕ) : (row i j m).length = 4 * m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp [row, ih]; omega

private theorem consecutive_row (i j m : ℕ) :
    consecutive (row i j m) = (rowSites i j m).map duo := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      change duo (i, j, 0) :: duo (i, j, 1) :: duo (i, j, 2) :: duo (i, j, 3) ::
        consecutive (row i (j + 1) (m + 1)) =
        duo (i, j, 0) :: duo (i, j, 1) :: duo (i, j, 2) :: duo (i, j, 3) ::
          (rowSites i (j + 1) (m + 1)).map duo
      rw [ih]

private theorem mem_rowSites {i j m x y : ℕ} {t : Fin 4} :
    (x, y, t) ∈ rowSites i j m ↔ x = i ∧ j ≤ y ∧ y < j + m ∧
      (t ≠ 3 ∨ y + 1 < j + m) := by
  induction m generalizing j with
  | zero => simp [rowSites]; omega
  | succ m ih =>
    fin_cases t <;>
      simp only [rowSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih,
        Prod.mk.injEq] <;> split <;> simp_all <;> omega

private theorem nodup_rowSites (i j m : ℕ) : (rowSites i j m).Nodup := by
  induction m generalizing j with
  | zero => exact .nil
  | succ m ih =>
    by_cases hm : m = 0 <;>
      simp (disch := omega) [rowSites, hm, List.nodup_cons, mem_rowSites, ih]

private theorem row_high (i j m : ℕ) : ∀ x ∈ row i j m, 3 ≤ x := by
  induction m generalizing j with
  | zero => simp [row]
  | succ m ih =>
    intro x hx
    simp only [row, List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · unfold leftLetter code
      split <;> omega
    · unfold rightLetter code
      split <;> omega
    · simp [code]
    · simp [code]
    · exact ih (j + 1) x hx

private def leftChunks (n : ℕ) : List (List ℕ) :=
  (List.range n).map fun i => row i 0 n

private def portChunks (A : ℕ → ℕ → Bool) (i j : ℕ) : List (List ℕ) :=
  if i = j then [letters (duo (i, j, 0))]
  else if i < j then
    if A i j then [[code 0 i j, code 1 i j, code 2 j i]]
    else [letters (duo (i, j, 0)), letters (duo (j, i, 0))]
  else []

private def ordinarySites (n i j : ℕ) : List Site :=
  [(i, j, 1), (i, j, 2)] ++ if j + 1 < n then [(i, j, 3)] else []

private def portSites (i j : ℕ) : List Site :=
  if i = j then [(i, j, 0)] else if i < j then [(i, j, 0), (j, i, 0)] else []

private def rightCell (A : ℕ → ℕ → Bool) (n i j : ℕ) : List (List ℕ) :=
  ((ordinarySites n i j).map (letters ∘ duo)) ++ portChunks A i j

private def rightChunks (A : ℕ → ℕ → Bool) (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun i => (List.range n).flatMap (rightCell A n i)

private theorem consecutive_rightCell (A : ℕ → ℕ → Bool) (n i j : ℕ) :
    (rightCell A n i j).flatMap consecutive =
      (ordinarySites n i j ++ portSites i j).map duo := by
  have hpair (p : Site) : consecutive (letters (duo p)) = [duo p] := by
    rcases h : duo p with ⟨a, b⟩
    rfl
  simp only [rightCell, List.flatMap_append, List.map_append, List.flatMap_map,
    Function.comp_def, hpair]
  have hf (l : List Site) : l.flatMap (fun a => [duo a]) = l.map duo := by
    induction l with
    | nil => rfl
    | cons p l ih => simp [ih]
  rw [hf]
  congr 1
  unfold portChunks portSites
  split_ifs <;> simp [consecutive, letters, duo, leftLetter, rightLetter]
  omega

private theorem mem_rightCell_sites {n i j x y : ℕ} {t : Fin 4} :
    (x, y, t) ∈ ordinarySites n i j ++ portSites i j ↔
      (t ≠ 0 ∧ x = i ∧ y = j ∧ (t ≠ 3 ∨ j + 1 < n)) ∨
      (t = 0 ∧ i = min x y ∧ j = max x y) := by
  by_cases hxy : x ≤ y
  · rw [min_eq_left hxy, max_eq_right hxy]
    fin_cases t <;>
      simp [ordinarySites, portSites] <;> split_ifs <;> simp_all <;> omega
  · have hyx : y ≤ x := by omega
    rw [min_eq_right hyx, max_eq_left hyx]
    fin_cases t <;>
      simp [ordinarySites, portSites] <;> split_ifs <;> simp_all <;> omega

private theorem rightCell_sites_nodup (n i j : ℕ) :
    (ordinarySites n i j ++ portSites i j).Nodup := by
  unfold ordinarySites portSites
  split_ifs <;> simp_all [List.nodup_cons]

private theorem right_available {n i j : ℕ} {t : Fin 4} (A : ℕ → ℕ → Bool)
    (hi : i < n) (hj : j < n) (ht : t ≠ 3 ∨ j + 1 < n) :
    duo (i, j, t) ∈ (rightChunks A n).flatMap consecutive := by
  simp only [rightChunks, List.flatMap_assoc, consecutive_rightCell]
  by_cases ht0 : t = 0
  · refine List.mem_flatMap.mpr ⟨min i j, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_flatMap.mpr ⟨max i j, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map_of_mem (mem_rightCell_sites.mpr (.inr ⟨ht0, rfl, rfl⟩))
  · refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
    exact List.mem_map_of_mem (mem_rightCell_sites.mpr (.inl ⟨ht0, rfl, rfl, ht⟩))

private theorem edge_chunk {A : ℕ → ℕ → Bool} {n i j : ℕ} (hij : i < j) (hj : j < n)
    (hA : A i j = true) :
    [code 0 i j, code 1 i j, code 2 j i] ∈ rightChunks A n := by
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (hij.trans hj), ?_⟩
  refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
  simp [rightCell, portChunks, hij.ne, hij, hA]

private theorem all_right_nodup (A : ℕ → ℕ → Bool) (n : ℕ) :
    ((rightChunks A n).flatMap consecutive).Nodup := by
  simp only [rightChunks, List.flatMap_assoc, consecutive_rightCell, ← List.map_flatMap]
  apply List.Nodup.map duo_injective
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, List.nodup_range.imp ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => rightCell_sites_nodup n i j, List.nodup_range.imp ?_⟩
    rintro j j' hne ⟨x, y, t⟩ h₁ h₂
    rw [mem_rightCell_sites] at h₁ h₂
    rcases h₁ with ⟨h, -, rfl, -⟩ | ⟨h, -, rfl⟩ <;>
      rcases h₂ with ⟨h', -, he, -⟩ | ⟨h', -, he⟩
    · exact hne he
    · exact h h'
    · exact h' h
    · exact hne he.symm
  · rintro i i' hne ⟨x, y, t⟩ h₁ h₂
    obtain ⟨j, -, h₁⟩ := List.mem_flatMap.mp h₁
    obtain ⟨j', -, h₂⟩ := List.mem_flatMap.mp h₂
    rw [mem_rightCell_sites] at h₁ h₂
    rcases h₁ with ⟨h, rfl, -, -⟩ | ⟨h, rfl, -⟩ <;>
      rcases h₂ with ⟨h', he, -, -⟩ | ⟨h', he, -⟩
    · exact hne he
    · exact h h'
    · exact h' h
    · exact hne he.symm

private theorem all_left_nodup (n : ℕ) :
    ((leftChunks n).flatMap consecutive).Nodup := by
  simp only [leftChunks, List.flatMap_map, consecutive_row,
    ← List.map_flatMap]
  apply List.Nodup.map duo_injective
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => nodup_rowSites i 0 n, List.nodup_range.imp ?_⟩
  rintro i j hne ⟨x, y, t⟩ h₁ h₂
  exact hne ((mem_rowSites.mp h₁).1.symm.trans (mem_rowSites.mp h₂).1)

private theorem available {n : ℕ} {p : ℕ × ℕ} (A : ℕ → ℕ → Bool)
    (hp : p ∈ (leftChunks n).flatMap consecutive) :
    p ∈ (rightChunks A n).flatMap consecutive := by
  obtain ⟨w, hw, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  rw [consecutive_row] at hp
  obtain ⟨⟨x, y, t⟩, hm, rfl⟩ := List.mem_map.mp hp
  obtain ⟨rfl, -, hy, ht⟩ := mem_rowSites.mp hm
  exact right_available A (List.mem_range.mp hi) (by omega) (by simpa using ht)

private theorem right_high (A : ℕ → ℕ → Bool) (n : ℕ) :
    ∀ w ∈ rightChunks A n, ∀ x ∈ w, 3 ≤ x := by
  have hd (p : Site) : ∀ x ∈ letters (duo p), 3 ≤ x := by
    rcases p with ⟨i, j, t⟩
    fin_cases t <;>
      simp (disch := omega) [letters, duo, leftLetter, rightLetter, code] <;>
      split_ifs <;> omega
  intro w hw x hx
  obtain ⟨i, -, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨j, -, hw⟩ := List.mem_flatMap.mp hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hw
    exact hd p x hx
  · unfold portChunks at hw
    split_ifs at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    · subst w
      exact hd _ _ hx
    · subst w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [code]
    · rcases hw with rfl | rfl <;> exact hd _ _ hx

private theorem right_long {A : ℕ → ℕ → Bool} {n : ℕ} {w : List ℕ}
    (hw : w ∈ rightChunks A n) :
    w.length ≤ 2 ∨ ∃ i j, i < j ∧ j < n ∧ A i j = true ∧
      w = [code 0 i j, code 1 i j, code 2 j i] := by
  obtain ⟨i, -, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨j, hj, hw⟩ := List.mem_flatMap.mp hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hw
    exact Or.inl (by simp [letters])
  · unfold portChunks at hw
    split_ifs at hw with h₁ h₂ h₃ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    · exact Or.inl (by simp [hw, letters])
    · exact Or.inr ⟨i, j, h₂, List.mem_range.mp hj, h₃, hw⟩
    · rcases hw with rfl | rfl <;> exact Or.inl (by simp [letters])

private theorem triple_not_in_row (i j m x y : ℕ) :
    ¬ [code 0 x y, code 1 x y, code 2 y x] <:+: row i j m := by
  induction m generalizing j with
  | zero => simp [row, List.infix_nil]
  | succ m ih =>
    simp (disch := decide) only [row, List.cons_append, List.nil_append, List.infix_cons_iff,
      List.cons_prefix_cons, code_eq]
    unfold leftLetter rightLetter
    split_ifs <;> simp (disch := decide) [code_eq, ih]

private theorem no_common_triple (A : ℕ → ℕ → Bool) (n a b c : ℕ)
    (ha : ∃ w ∈ leftChunks n, [a, b, c] <:+: w)
    (hb : ∃ w ∈ rightChunks A n, [a, b, c] <:+: w) : False := by
  obtain ⟨w, hw, h⟩ := hb
  rcases right_long hw with hs | ⟨i, j, -, -, -, rfl⟩
  · have hl := h.length_le
    have : 3 ≤ 2 := (by simpa using hl : 3 ≤ w.length).trans hs
    omega
  · have he := h.eq_of_length (by simp)
    rw [he] at ha
    obtain ⟨v, hv, ht⟩ := ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
    exact triple_not_in_row x 0 n i j ht

private def picked (full : Bool) (i j : ℕ) : ℕ → List Site
  | 0 => []
  | m + 1 =>
    if full then (i, j, 0) :: (i, j, 2) :: picked full i (j + 1) m
    else (i, j, 1) :: ((if m = 0 then [] else [(i, j, 3)]) ++ picked full i (j + 1) m)

private theorem picked_full (i j m : ℕ) :
    alternating (row i j m) = (picked true i j m).map duo := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp [row, alternating, picked, duo, ih]

private theorem picked_shifted (i j m : ℕ) :
    alternating (row i j m).tail = (picked false i j m).map duo := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      change duo (i, j, 1) :: duo (i, j, 3) :: alternating (row i (j + 1) (m + 1)).tail =
        duo (i, j, 1) :: duo (i, j, 3) :: (picked false i (j + 1) (m + 1)).map duo
      rw [ih]

private theorem port_mem_picked {i j m x y : ℕ} {b : Bool} :
    (x, y, (0 : Fin 4)) ∈ picked b i j m ↔ b = true ∧ x = i ∧ j ≤ y ∧ y < j + m := by
  induction m generalizing j with
  | zero => simp [picked]
  | succ m ih =>
    cases b <;> simp only [picked, List.mem_cons, List.mem_append, Prod.mk.injEq, ih,
      Bool.false_eq_true, ite_false, ite_true, true_and, false_and] <;>
      (try split) <;> simp_all
    omega

private theorem picked_tiling (i j m : ℕ) (b : Bool) (hm : 0 < m) :
    ∃ s, Tiling (row i j m) s ((picked b i j m).map duo) ∧
      ((picked b i j m).map duo).length = 2 * m - 1 + b.toNat := by
  cases b with
  | false =>
    obtain ⟨a, w, haw⟩ : ∃ a w, row i j m = a :: w := by
      cases m with
      | zero => omega
      | succ m => exact ⟨_, _, rfl⟩
    obtain ⟨s, h, hs⟩ := shifted_tiling a w
    have he : (row i j m).tail = w := by rw [haw]; rfl
    rw [← haw, ← he, picked_shifted] at h
    have hl := h.length_eq
    have hw := length_row i j m
    rw [haw, List.length_cons] at hw
    refine ⟨s, h, ?_⟩
    rw [length_row, hs] at hl
    simp only [Bool.toNat_false, Nat.add_zero]
    omega
  | true =>
    obtain ⟨s, h, hs⟩ := alternating_tiling (row i j m)
    rw [picked_full] at h
    have hl := h.length_eq
    rw [length_row, hs, length_row] at hl
    simp only [Bool.toNat_true]
    exact ⟨s, h, by omega⟩

private theorem ports_form_edge {i j : ℕ} (hij : i < j) :
    duo (i, j, 0) = (code 0 i j, code 1 i j) ∧
    duo (j, i, 0) = (code 1 i j, code 2 j i) := by
  simp [duo, leftLetter, rightLetter, hij, not_lt_of_gt hij]

private theorem ChunkTiling.choose (xs : List (List ℕ)) (d : List (ℕ × ℕ))
    (hlen : ∀ w ∈ xs, w.length ≤ 3)
    (hpair : ∀ a b c : ℕ, [a, b, c] ∈ xs → (a, b) ∈ d → (b, c) ∉ d) :
    ChunkTiling xs ((xs.flatMap consecutive).filter (· ∈ d)) := by
  induction xs with
  | nil => exact .nil
  | cons w ws ih =>
    have hw := hlen w (List.mem_cons_self ..)
    have ht := ih (fun w hw => hlen w (List.mem_cons_of_mem _ hw))
      (fun a b c hw => hpair a b c (List.mem_cons_of_mem _ hw))
    rw [List.flatMap_cons, List.filter_append]
    suffices ∃ s, Tiling w s ((consecutive w).filter (· ∈ d)) by
      obtain ⟨s, hs⟩ := this
      exact .cons hs ht
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, w⟩⟩⟩⟩
    · exact ⟨[], .nil⟩
    · exact ⟨[a], .single a .nil⟩
    · by_cases h : (a, b) ∈ d
      · exact ⟨[], by simpa [consecutive, h] using Tiling.pair a b .nil⟩
      · exact ⟨[a, b], by simpa [consecutive, h] using Tiling.singles [a, b]⟩
    · by_cases h₁ : (a, b) ∈ d
      · have h₂ := hpair a b c (List.mem_cons_self ..) h₁
        exact ⟨[c], by simpa [consecutive, h₁, h₂] using Tiling.pair a b (.single c .nil)⟩
      · by_cases h₂ : (b, c) ∈ d
        · exact ⟨[a], by simpa [consecutive, h₁, h₂] using Tiling.single a (.pair b c .nil)⟩
        · exact ⟨[a, b, c], by simpa [consecutive, h₁, h₂] using Tiling.singles [a, b, c]⟩
    · simp only [List.length_cons] at hw
      omega

private def selectedPairs (S : Finset ℕ) (n : ℕ) (vs : List ℕ) : List (ℕ × ℕ) :=
  vs.flatMap fun i => (picked (decide (i ∈ S)) i 0 n).map duo

private theorem selectedPairs_tiling (S : Finset ℕ) (n : ℕ) (vs : List ℕ) (hn : 0 < n) :
    ChunkTiling (vs.map fun i => row i 0 n) (selectedPairs S n vs) ∧
      (selectedPairs S n vs).length = (2 * n - 1) * vs.length + (vs.filter (· ∈ S)).length := by
  induction vs with
  | nil => exact ⟨.nil, rfl⟩
  | cons i vs ih =>
    obtain ⟨s, hs, hlen⟩ := picked_tiling i 0 n (decide (i ∈ S)) hn
    refine ⟨.cons hs ih.1, ?_⟩
    simp only [selectedPairs, List.flatMap_cons, List.length_append, hlen, List.length_cons,
      Nat.mul_succ, List.filter_cons]
    rw [← selectedPairs, ih.2]
    by_cases hi : i ∈ S <;> simp [hi] <;> omega

private theorem selectedPairs_port {S : Finset ℕ} {n i j : ℕ} {vs : List ℕ}
    (h : duo (i, j, 0) ∈ selectedPairs S n vs) : i ∈ S := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  obtain ⟨p, hp, he⟩ := List.mem_map.mp h
  have hp' : (i, j, 0) ∈ picked (decide (x ∈ S)) x 0 n := duo_injective he ▸ hp
  obtain ⟨h, rfl, -, -⟩ := port_mem_picked.mp hp'
  exact of_decide_eq_true h

private theorem choose_right (A : ℕ → ℕ → Bool) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ i ∈ S, ∀ j ∈ S, i < j → A i j = false)
    (hd : ChunkTiling (leftChunks n) (selectedPairs S n (List.range n))) :
    ∃ e, ChunkTiling (rightChunks A n) e ∧ e.Perm (selectedPairs S n (List.range n)) := by
  let d := selectedPairs S n (List.range n)
  have hshort : ∀ w ∈ rightChunks A n, w.length ≤ 3 := by
    intro w hw
    rcases right_long hw with h | ⟨i, j, -, -, -, rfl⟩
    · omega
    · simp
  have hpair : ∀ a b c : ℕ, [a, b, c] ∈ rightChunks A n → (a, b) ∈ d → (b, c) ∉ d := by
    intro a b c hw hab hbc
    rcases right_long hw with h | ⟨i, j, hij, -, hA, h⟩
    · simp at h
    · simp only [List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨h₁, h₂⟩ := ports_form_edge hij
      have hc := hS i (selectedPairs_port (h₁ ▸ hab)) j (selectedPairs_port (h₂ ▸ hbc)) hij
      rw [hA] at hc
      contradiction
  refine ⟨_, ChunkTiling.choose _ d hshort hpair, ?_⟩
  apply (List.perm_ext_iff_of_nodup ((all_right_nodup A n).filter _)
    (hd.sublist_consecutive.nodup (all_left_nodup n))).mpr
  intro p
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨available A (hd.sublist_consecutive.subset h), h⟩⟩

private theorem recover_full_rows (n : ℕ) (vs : List ℕ) (hnd : vs.Nodup) (hn : 0 < n)
    {d : List (ℕ × ℕ)} (h : ChunkTiling (vs.map fun i => row i 0 n) d) :
    ∃ S : Finset ℕ, (∀ i ∈ S, i ∈ vs) ∧
      d.length ≤ (2 * n - 1) * vs.length + S.card ∧
      ∀ i ∈ S, ∀ j < n, duo (i, j, 0) ∈ d := by
  induction vs generalizing d with
  | nil =>
    cases h
    exact ⟨∅, by simp, by simp, by simp⟩
  | cons i vs ih =>
    cases h with
    | @cons _ s di dr _ hi hr =>
      obtain ⟨S, hs, hcount, hport⟩ := ih hnd.of_cons hr
      have hmax := hi.even_max (n := 2 * n) (by rw [length_row]; omega)
      by_cases he : di.length = 2 * n
      · have hf := hmax.2 he
        rw [picked_full] at hf
        have hnot : i ∉ S := fun hi => (List.nodup_cons.mp hnd).1 (hs i hi)
        refine ⟨insert i S, ?_, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hs _ ha)
        · rw [Finset.card_insert_of_notMem hnot, List.length_append, List.length_cons,
            Nat.mul_succ, he]
          omega
        · intro a ha j hj
          rcases Finset.mem_insert.mp ha with rfl | ha
          · rw [hf]
            exact List.mem_append_left _ (List.mem_map_of_mem
              (port_mem_picked.mpr ⟨rfl, rfl, Nat.zero_le _, by simpa using hj⟩))
          · exact List.mem_append_right _ (hport a ha j hj)
      · refine ⟨S, fun i hi => List.mem_cons_of_mem _ (hs i hi), ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, Nat.mul_succ]
          omega
        · exact fun a ha j hj => List.mem_append_right _ (hport a ha j hj)

private def leftString (A : ℕ → ℕ → Bool) (n : ℕ) : List ℕ :=
  framed [0, 1, 2] (padded (leftChunks n) (rightChunks A n))

private def rightString (A : ℕ → ℕ → Bool) (n : ℕ) : List ℕ :=
  framed [2, 1, 0] (padded (rightChunks A n) (leftChunks n))

private def bound (A : ℕ → ℕ → Bool) (n k : ℕ) : ℕ :=
  (leftString A n).length - ((2 * n - 1) * n + k)

private theorem bound_add (A : ℕ → ℕ → Bool) {n k : ℕ} (hk : k ≤ n) :
    bound A n k + ((2 * n - 1) * n + k) = (leftString A n).length := by
  have hleft : (leftChunks n).flatten.length = (4 * n) * n := by
    simp [leftChunks, List.length_flatten, List.map_map, Function.comp_def, length_row,
      List.map_const', Nat.mul_comm]
  have hlen := (framed_perm [0, 1, 2] (padded (leftChunks n) (rightChunks A n))).length_eq
  rw [List.length_append, padded_flatten, List.length_append, hleft] at hlen
  have hn : (2 * n - 1) * n + k ≤ 4 * n * n := by
    by_cases hz : n = 0
    · subst n
      simpa using hk
    calc
      _ ≤ (2 * n - 1) * n + n := Nat.add_le_add_left hk _
      _ = (2 * n - 1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right n (by omega)
  apply Nat.sub_add_cancel
  exact hn.trans (by
    unfold leftString
    rw [hlen]
    omega)

private theorem feasible_iff_independent (A : ℕ → ℕ → Bool) {n k : ℕ} (hk : k ≤ n) :
    MinimumCommonStringPartitionFeasible (leftString A n, rightString A n, bound A n k) ↔
      ∃ S : Finset ℕ, S.card = k ∧ (∀ i ∈ S, i < n) ∧
        ∀ i ∈ S, ∀ j ∈ S, i < j → A i j = false := by
  have hx : ∀ w ∈ leftChunks n, ∀ x ∈ w, 3 ≤ x := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
    exact row_high i 0 n
  rw [leftString, rightString, padded_feasible_iff _ hx (right_high A n) (no_common_triple A n)]
  have hbound := bound_add A hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 0 := by omega
    subst k
    constructor
    · exact fun _ => ⟨∅, by simp, by simp, by simp⟩
    · exact fun _ => ⟨[], [], .nil, .nil, .nil, by
        simp [framed, padded, leftChunks, rightChunks, bound, leftString]⟩
  constructor
  · rintro ⟨d, e, hd, he, heq, hlen⟩
    change (leftString A n).length ≤ bound A n k + d.length at hlen
    obtain ⟨S, hs, hcount, hfull⟩ := recover_full_rows n (List.range n) List.nodup_range hn hd
    rw [List.length_range] at hcount
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (show k ≤ S.card by omega)
    refine ⟨T, hT, fun i hi => List.mem_range.mp (hs i (hTS hi)), ?_⟩
    intro i hi j hj hij
    cases hA : A i j with
    | false => rfl
    | true =>
      have hjn := List.mem_range.mp (hs j (hTS hj))
      have hm₁ := heq.symm.subset (hfull i (hTS hi) j hjn)
      have hm₂ := heq.symm.subset (hfull j (hTS hj) i (hij.trans hjn))
      obtain ⟨h₁, h₂⟩ := ports_form_edge hij
      rw [h₁] at hm₁
      rw [h₂] at hm₂
      have hne : (code 0 i j, code 1 i j) ≠ (code 1 i j, code 2 j i) := by
        rw [← h₁, ← h₂]
        intro h
        exact hij.ne (congrArg Prod.fst (duo_injective h))
      exact (he.not_both (edge_chunk hij hjn hA) (all_right_nodup A n) hne hm₁ hm₂).elim
  · rintro ⟨S, hc, hs, hind⟩
    obtain ⟨hd, hlen⟩ := selectedPairs_tiling S n (List.range n) hn
    obtain ⟨e, he, heq⟩ := choose_right A n S hind hd
    refine ⟨_, e, hd, he, heq, ?_⟩
    change (leftString A n).length ≤ bound A n k + _
    have hf : ((List.range n).filter (· ∈ S)).toFinset = S := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨And.right, fun hi => ⟨hs i hi, hi⟩⟩
    have hh : ((List.range n).filter (· ∈ S)).length = k := by
      exact (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm.trans
        ((congrArg Finset.card hf).trans hc)
    rw [hlen, hh, List.length_range, hbound]

/-! ### Enumerating a unary range in polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyEncodedLength {word : Bits → Bits} (hw : IsPolyTime word) :
    IsPolyTime (fun x => encodeNat (word x).length) := by
  apply hw.comp (g := fun bits : Bits => encodeNat bits.length)
  apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (710 * Polynomial.X + 306) rfl
  intro x
  let input := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨v, tapes, run, output, _⟩ := UnaryNat.run_raw x.length [] false input
    (by simp [input, TM2Program.cnt]) (by simp [input]) (by simp [input])
    (by simp [input]) (by simp [input])
  refine ⟨v, tapes, ?_, ?_⟩
  · simpa [input] using run
  · change tapes .O = (encodeNat x.length).map id
    simpa only [List.map_id, List.append_nil] using output

private def residue : Bits → Bits := afterFrame ∘ afterFrame ∘ afterFrame

private noncomputable def reserve (p : Polynomial ℕ) (x counter : Bits) : Bits :=
  List.replicate (((Polynomial.X + 1) * p).eval (delimit x ++ counter).length) false

private noncomputable def enumState (p : Polynomial ℕ) (x counter out : Bits) : Bits :=
  delimit counter ++ delimit x ++ delimit (reserve p x counter) ++ out

private noncomputable def prependIndex (p : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (x counter out : Bits) : Bits :=
  enumState p x counter (f x counter.length ++ out)

private def stepCounter (update : Bits → Bits → Bits → Bits) (s : Bits) : Bits :=
  let counter := firstFrame s
  let candidate := update (firstFrame (afterFrame s)) counter.tail (residue s)
  if !counter.isEmpty && decide (candidate.length ≤ s.length) then candidate else s

private theorem polyResidue : IsPolyTime residue :=
  polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)

private theorem polyEnumState (p : Polynomial ℕ) {a b c : Bits → Bits}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime (fun x => enumState p (a x) (b x) (c x)) := by
  have hr := (polyAppend (ha.comp polyDelimit) hb).comp (polySize ((Polynomial.X + 1) * p))
  simpa only [enumState, reserve, List.append_assoc, Function.comp_apply] using
    polyPack hb (polyPack ha (polyPack hr hc))

private theorem polyPrependIndex (p : Polynomial ℕ) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime (fun x => f (firstFrame x) (afterFrame x).length)) :
    IsPolyTime (fun s => prependIndex p f (firstFrame (afterFrame s))
      (firstFrame s).tail (residue s)) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hcode : IsPolyTime (fun x => f (firstFrame (afterFrame x)) (firstFrame x).tail.length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hx hc).comp hf
  exact polyEnumState p hx hc (polyAppend hcode polyResidue)

private theorem polyEnumStep (p : Polynomial ℕ) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime (fun x => f (firstFrame x) (afterFrame x).length)) :
    IsPolyTime (stepCounter (prependIndex p f)) := by
  have advance := polyPrependIndex p hf
  have run := (polyPair polyId advance).comp polyLengthLe
  exact polyIte (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
    (polyNotB (polyFirstFrame.comp polyIsEmpty)) run) advance polyId

private theorem enum_step_cons (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (x counter out : Bits)
    (b : Bool) (hb : (f x counter.length).length ≤ p.eval (delimit x ++ counter).length) :
    stepCounter (prependIndex p f) (enumState p x (b :: counter) out) =
      enumState p x counter (f x counter.length ++ out) := by
  have hpad :
      (reserve p x counter).length + (f x counter.length).length ≤
        (reserve p x (b :: counter)).length := by
    let m := (delimit x ++ counter).length
    have hn : (delimit x ++ b :: counter).length = m + 1 := by
      simp [m, Nat.add_assoc]
    simp only [reserve, List.length_replicate, hn, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    change (m + 1) * p.eval m + (f x counter.length).length ≤ (m + 1 + 1) * p.eval (m + 1)
    rw [Nat.add_mul (m + 1) 1, Nat.one_mul]
    have hm := TM2Composition.eval_mono p (Nat.le_succ m)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hm) (hb.trans hm)
  have hlen :
      (enumState p x counter (f x counter.length ++ out)).length ≤
        (enumState p x (b :: counter) out).length := by
    simp only [enumState, List.length_append, length_delimit, List.length_cons]
    omega
  have hcounter : (firstFrame (enumState p x (b :: counter) out)).isEmpty = false := by
    simp [enumState, List.append_assoc]
  have candidate : prependIndex p f (firstFrame (afterFrame (enumState p x (b :: counter) out)))
      (firstFrame (enumState p x (b :: counter) out)).tail (residue (enumState p x (b :: counter)
        out)) = enumState p x counter (f x counter.length ++ out) := by
    simp [prependIndex, enumState, residue, List.append_assoc]
  simp [stepCounter, candidate, hcounter, hlen]

private theorem enum_run (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (x : Bits)
    (hb : ∀ counter : Bits, (f x counter.length).length ≤ p.eval (delimit x ++ counter).length)
    (counter out : Bits) (m : ℕ) (hm : counter.length ≤ m) :
    residue ((stepCounter (prependIndex p f))^[m] (enumState p x counter out)) =
      (List.range counter.length).flatMap (f x) ++ out := by
  induction counter generalizing out m with
  | nil =>
    have he : stepCounter (prependIndex p f) (enumState p x [] out) = enumState p x [] out := by
      simp [stepCounter, enumState, List.append_assoc]
    rw [Function.iterate_fixed he]
    simp [enumState, residue, List.append_assoc]
  | cons b counter ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      rw [Function.iterate_succ_apply, enum_step_cons p f x counter out b (hb counter),
        ih _ _ (by simp at hm; omega)]
      simp [List.range_succ]

private theorem polyEnumerate {f : Bits → ℕ → Bits} {g : Bits → Bits}
    (hf : IsPolyTime (fun x => f (firstFrame x) (afterFrame x).length)) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (List.range (g x).length).flatMap (f x)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hp' (x b : Bits) : (f x b.length).length ≤ p.eval (delimit x ++ b).length := by
    simpa only [firstFrame_delimit, afterFrame_delimit] using hp (delimit x ++ b)
  have hs := (polyEnumStep p hf).iterate 0 (by
    intro s
    simp only [stepCounter, length_bitEncode_bits, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> omega)
  have hc := ((polyEnumState p polyId hg (polyConst [])).comp hs).comp polyResidue
  convert hc using 2 with x
  have hk : (g x).length ≤ (bitEncode (enumState p x (g x) [])).length + 1 := by
    simp only [length_bitEncode_bits, enumState, List.length_append, length_delimit]
    omega
  have he := enum_run p f x (hp' x) (g x) [] _ hk
  rw [List.append_nil] at he
  exact he.symm

private theorem polyGrid {g wrap : Bits → Bits} {f : Bits → ℕ → ℕ → Bits}
    (hg : IsPolyTime g) (hw : IsPolyTime wrap)
    (hf : IsPolyTime (fun s => f (firstFrame (firstFrame s))
      (afterFrame (firstFrame s)).length (afterFrame s).length)) :
    IsPolyTime (fun x => (List.range (g x).length).flatMap fun i =>
      wrap ((List.range (g x).length).flatMap (f x i))) := by
  have hi := polyEnumerate (g := fun s => g (firstFrame s))
    (f := fun s => f (firstFrame s) (afterFrame s).length) hf (polyFirstFrame.comp hg)
  refine polyEnumerate (g := g) (f := fun x i =>
    wrap ((List.range (g x).length).flatMap (f x i))) ?_ hg
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hi.comp hw

open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private theorem encode_append {α : Type} [BitstringEncoding α] (a b : List α) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem encode_flatMap {α β : Type} [BitstringEncoding β] (l : List α)
    (f : α → List β) : bitEncode (l.flatMap f) = l.flatMap (fun a => bitEncode (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, encode_append, ih]

private def Encoded {α : Type} [BitstringEncoding α] (f : Bits → α) : Prop :=
  IsPolyTime (fun s => bitEncode (f s))

private theorem encoded_const {α : Type} [BitstringEncoding α] (a : α) :
    Encoded (fun _ => a) := polyConst _

private theorem encoded_cons {α : Type} [BitstringEncoding α] {f : Bits → α}
    {g : Bits → List α} (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun x => f x :: g x) := by
  simpa only [Encoded, bitEncode_cons] using polyPack hf hg

private theorem encoded_append {α : Type} [BitstringEncoding α] {f g : Bits → List α}
    (hf : Encoded f) (hg : Encoded g) : Encoded (fun x => f x ++ g x) := by
  simpa only [Encoded, encode_append] using polyAppend hf hg

private theorem encoded_ite {α : Type} [BitstringEncoding α] {f g : Bits → α}
    {b : Bits → Bool} (hb : IsPolyTime b) (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun x => if b x then f x else g x) := by
  simpa only [Encoded, apply_ite bitEncode] using polyIte hb hf hg

private theorem encoded_add {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun s => f s + g s) := by
  simpa only [Encoded, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
    polyEncodeAdd hf hg

private theorem encoded_mul {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun s => f s * g s) := by
  simpa only [Encoded, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
    polyEncodeMul hf hg

private theorem encoded_lt {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g) :
    IsPolyTime (fun s => decide (f s < g s)) := by
  simpa only [Encoded, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using polyNatLt hf hg

private theorem encoded_eq {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g) :
    IsPolyTime (fun s => decide (f s = g s)) := by
  simpa only [Encoded, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using polyNatEq hf hg

private theorem encoded_code (t : ℕ) {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g) :
    Encoded (fun s => code t (f s) (g s)) := by
  have hpair : Encoded (fun s => Nat.pair (f s) (g s)) := by
    simpa only [Nat.pair, decide_eq_true_eq, pow_two] using
      encoded_ite (encoded_lt hf hg) (encoded_add (encoded_mul hg hg) hf)
        (encoded_add (encoded_add (encoded_mul hf hf) hf) hg)
  unfold code
  exact encoded_add (encoded_add (encoded_mul (encoded_const 8) hpair)
    (encoded_const t)) (encoded_const 3)

private theorem encoded_left {i j : Bits → ℕ} (hi : Encoded i) (hj : Encoded j) :
    Encoded (fun s => leftLetter (i s) (j s)) := by
  simpa only [leftLetter, decide_eq_true_eq] using
    encoded_ite (encoded_lt hj hi) (encoded_code 1 hj hi) (encoded_code 0 hi hj)

private theorem encoded_right {i j : Bits → ℕ} (hi : Encoded i) (hj : Encoded j) :
    Encoded (fun s => rightLetter (i s) (j s)) := by
  simpa only [rightLetter, decide_eq_true_eq] using
    encoded_ite (encoded_lt hi hj) (encoded_code 1 hi hj) (encoded_code 2 hi hj)

private def leftCell (i j : ℕ) : List ℕ :=
  [leftLetter i j, rightLetter i j, code 3 i j, code 4 i j]

private theorem row_flatMap (i j m : ℕ) :
    row i j m = (List.range' j m).flatMap (leftCell i) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp [List.range'_succ, row, leftCell, ih]

private theorem polyLeftCell {i j : Bits → ℕ} (hi : Encoded i) (hj : Encoded j) :
    Encoded (fun s => leftCell (i s) (j s)) :=
  encoded_cons (encoded_left hi hj) (encoded_cons (encoded_right hi hj)
    (encoded_cons (encoded_code 3 hi hj)
      (encoded_cons (encoded_code 4 hi hj) (encoded_const []))))

private def endpoints (w : Bits) : ℕ × ℕ :=
  (decodeNat (firstFrame w), decodeNat (afterFrame w))

private def matchEdge (key p : Bits) : Bool := decide (endpoints key = endpoints p)

private theorem polyMatchEdge :
    IsPolyTime (fun s => matchEdge (firstFrame s) (afterFrame s)) := by
  have h₁ := polyFirstFrame
  have h₂ := polyAfterFrame
  convert MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
    (polyNatEq (h₁.comp h₁) (h₂.comp h₁))
    (polyNatEq (h₁.comp h₂) (h₂.comp h₂)) using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [matchEdge, endpoints]

private def hit (es : Bits) (i j : ℕ) : Bool := anyF matchEdge (bitEncode (i, j)) es

private theorem polyHit {es : Bits → Bits} {i j : Bits → ℕ} (he : IsPolyTime es)
    (hi : Encoded i) (hj : Encoded j) :
    IsPolyTime (fun s => hit (es s) (i s) (j s)) :=
  polyAnyF polyMatchEdge (polyPack hi hj) he

private theorem hit_correct (es : List (ℕ × ℕ)) (i j : ℕ) :
    hit (bitEncode es) i j = decide ((i, j) ∈ es) := by
  have h (b : Bits) (a : ℕ × ℕ) (hb : bitDecode b = some a) :
      matchEdge (bitEncode (i, j)) b = decide ((i, j) = a) := by
    obtain ⟨u, v⟩ := a
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    change some (decodeNat (firstFrame b)) = some u at hu
    change some (decodeNat (afterFrame b)) = some v at hv
    change matchEdge (delimit (encodeNat i) ++ encodeNat j) b = _
    simp [matchEdge, endpoints, Option.some.inj hu, Option.some.inj hv, decode_encodeNat]
  rw [hit, anyF_decode (bitDecode_bitEncode es) h, Bool.eq_iff_iff, List.any_eq_true,
    decide_eq_true_eq]
  simp

private theorem polyRightCell {es : Bits → Bits} {n i j : Bits → ℕ} (he : IsPolyTime es)
    (hn : Encoded n) (hi : Encoded i) (hj : Encoded j) :
    Encoded (fun s => rightCell (hit (es s)) (n s) (i s) (j s)) := by
  let emit {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g) :=
    encoded_cons hf (encoded_cons hg (encoded_const ([] : List ℕ)))
  have hl := encoded_left hi hj
  have hr := encoded_right hi hj
  have hd := encoded_code 3 hi hj
  have hz := encoded_code 4 hi hj
  have hnext := encoded_add hj (encoded_const 1)
  have hl' := encoded_left hi hnext
  have hc := encoded_const ([] : List (List ℕ))
  have hordinary := encoded_cons (emit hr hd) (encoded_cons (emit hd hz)
    (encoded_ite (encoded_lt hnext hn) (encoded_cons (emit hz hl') hc) hc))
  have hport := emit hl hr
  have hswap := emit (encoded_left hj hi) (encoded_right hj hi)
  have htriple := encoded_cons (encoded_code 0 hi hj)
    (encoded_cons (encoded_code 1 hi hj) (encoded_cons (encoded_code 2 hj hi)
      (encoded_const [])))
  have hports := encoded_ite (encoded_eq hi hj) (encoded_cons hport hc)
    (encoded_ite (encoded_lt hi hj)
      (encoded_ite (polyHit he hi hj) (encoded_cons htriple hc)
        (encoded_cons hport (encoded_cons hswap hc))) hc)
  simpa only [rightCell, ordinarySites, portChunks, decide_eq_true_eq, Function.comp_def,
    List.map_append, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, duo, letters, apply_ite (List.map _)] using encoded_append hordinary hports

private def leftTable (x : Bits) : Bits :=
  bitEncode (leftChunks (firstFrame x).length)

private def rightTable (x : Bits) : Bits :=
  bitEncode (rightChunks (hit (afterFrame x)) (firstFrame x).length)

private theorem polyLeftTable : IsPolyTime leftTable := by
  have h := polyGrid (g := firstFrame) (wrap := delimit) (f := fun _ i j =>
    bitEncode (leftCell i j)) polyFirstFrame polyDelimit
    (polyLeftCell (polyEncodedLength (polyFirstFrame.comp polyAfterFrame))
      (polyEncodedLength polyAfterFrame))
  convert h using 2 with s
  rw [leftTable, leftChunks, bitEncode_eq_flatMap, List.flatMap_map]
  congr 1
  funext i
  rw [row_flatMap, ← List.range_eq_range', encode_flatMap]

private theorem polyRightTable : IsPolyTime rightTable := by
  have h := polyGrid (g := firstFrame) (wrap := id) (f := fun s i j =>
    bitEncode (rightCell (hit (afterFrame s)) (firstFrame s).length i j))
    polyFirstFrame polyId
    (polyRightCell ((polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame)
      (polyEncodedLength ((polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame))
      (polyEncodedLength (polyFirstFrame.comp polyAfterFrame))
      (polyEncodedLength polyAfterFrame))
  convert h using 2 with x
  simp only [rightTable, rightChunks, encode_flatMap, id_eq]

private theorem unnest_encode (xs : List (List ℕ)) :
    unframeBits (bitEncode xs) = bitEncode xs.flatten := by
  induction xs with
  | nil => exact blocks_nil [] (fun b => [b]) (fun _ => [])
  | cons w ws ih =>
    unfold unframeBits at ih ⊢
    simp [bitEncode_cons, blocks_frame, ih, encode_append]

private def withGuards (g : List ℕ) : Bits → Bits :=
  blocks (bitEncode g) (fun b => [b]) (fun _ => [])

private theorem withGuards_encode (g : List ℕ) (xs : List (List ℕ)) :
    withGuards g (bitEncode xs) = bitEncode (xs.flatMap (g ++ ·)) := by
  induction xs with
  | nil => exact blocks_nil (bitEncode g) (fun b => [b]) (fun _ => [])
  | cons w ws ih =>
    unfold withGuards at ih ⊢
    simp [bitEncode_cons, blocks_frame, ih, encode_append, List.append_assoc]

private def padSingles (g : List ℕ) : Bits → Bits :=
  blocks (bitEncode g) (fun b => [true, b]) (fun _ => [false])

private theorem delimit_bits (w : Bits) : delimit w = w.flatMap (fun b => [true, b]) ++ [false] :=
  by
    induction w with
    | nil => rfl
    | cons b w ih => simp [delimit, ih]

private theorem padSingles_encode (g w : List ℕ) :
    padSingles g (bitEncode w) = bitEncode (w.flatMap (fun a => g ++ [a])) := by
  induction w with
  | nil => exact blocks_nil (bitEncode g) (fun b => [true, b]) (fun _ => [false])
  | cons a w ih =>
    unfold padSingles at ih ⊢
    rw [bitEncode_cons, blocks_frame, ih, List.flatMap_cons, encode_append, encode_append,
      bitEncode_cons]
    simp [delimit_bits, List.append_assoc]
    rfl

private theorem marks_encode {α : Type} [BitstringEncoding α] (m : Bits) (xs : List α) :
    marks m (bitEncode xs) = (List.replicate xs.length m).flatten := by
  simpa only [bitEncode_eq_flatMap, List.flatMap_def, List.map_map, Function.comp_def,
    List.length_map] using
    marks_frames (xs.map bitEncode) m

private theorem marks_append (g : List ℕ) (n m : ℕ) :
    (List.replicate n (bitEncode g)).flatten ++ (List.replicate m (bitEncode g)).flatten =
      bitEncode ((List.replicate (n + m) g).flatten) := by
  have eq (k : ℕ) :
      (List.replicate k (bitEncode g)).flatten = bitEncode (List.replicate k g).flatten := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.replicate_succ, List.flatten_cons,
        List.flatten_cons, encode_append, ih]
  rw [List.replicate_add, List.flatten_append, encode_append, eq, eq]

private def renderBits (g : List ℕ) (xs ys : Bits) : Bits :=
  withGuards g xs ++ padSingles g (unframeBits ys) ++
    marks (bitEncode g) ys ++ marks (bitEncode g) (unframeBits xs) ++ bitEncode g

private theorem renderBits_correct (g : List ℕ) (xs ys : List (List ℕ)) :
    renderBits g (bitEncode xs) (bitEncode ys) = bitEncode (framed g (padded xs ys)) := by
  have hrep (n : ℕ) : (List.replicate n ([] : List ℕ)).flatMap (g ++ ·) =
      (List.replicate n g).flatten := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  simp only [renderBits, unnest_encode, withGuards_encode, padSingles_encode, marks_encode,
    framed, padded, List.flatMap_append, List.flatMap_map,
    encode_append, hrep, ← marks_append, List.append_assoc]

private theorem polyRenderBits (g : List ℕ) {a b : Bits → Bits} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun x => renderBits g (a x) (b x)) := by
  have hflat : IsPolyTime unframeBits := polyBlocks _ _ _
  have hg : IsPolyTime (marks (bitEncode g)) := polyBlocks _ _ _
  exact polyAppend (polyAppend (polyAppend (polyAppend
    (ha.comp (polyBlocks _ _ _)) ((hb.comp hflat).comp (polyBlocks _ _ _))) (hb.comp hg))
    ((ha.comp hflat).comp hg)) (polyConst _)

private def leading (take : Bool) : Bits → Bits :=
  scan (fun done b => (done || !b, if (take && !done && b) || (!take && done) then [b] else []))
    (fun _ => []) false

private theorem leading_spec (n : ℕ) (r : Bits) :
    leading true (List.replicate n true ++ false :: r) = List.replicate n true ∧
    leading false (List.replicate n true ++ false :: r) = r := by
  induction n with
  | zero =>
    constructor
    · unfold leading
      simp only [List.replicate_zero, List.nil_append]
      simp only [scan, Bool.false_or, Bool.not_false, Bool.and_false, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append]
      induction r with
      | nil => rfl
      | cons b r ih => simpa [scan] using ih
    · unfold leading
      simp only [List.replicate_zero, List.nil_append]
      simp only [scan, Bool.false_or, Bool.not_false, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_false, List.nil_append]
      induction r with
      | nil => rfl
      | cons b r ih => simpa [scan] using congrArg (b :: ·) ih
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨congrArg (true :: ·) ih.1, ih.2⟩

private theorem polyLeading (b : Bool) : IsPolyTime (leading b) := polyScan _ _ _

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)

private def edgeData (x : Bits) : Bits := firstFrame (afterFrame (cliqueToDensest x))

private def vertexData (x : Bits) : Bits := leading true (leading false x)

private def context (x : Bits) : Bits := delimit (vertexData x) ++ edgeData x

private theorem polyContext : IsPolyTime context :=
  polyPack ((polyLeading false).comp (polyLeading true))
    (isPolyTime_cliqueToDensest.comp (polyAfterFrame.comp polyFirstFrame))

private def unaryBound (x : Bits) (r : Bits) : Bits :=
  let n := firstFrame x
  let v := rightTable x
  List.replicate (14 * n.length * n.length + 3 * n.length + 3) false ++
    marks (List.replicate 4 false) (unframeBits v) ++ marks (List.replicate 3 false) v ++ r

private theorem polyUnaryBound {x r : Bits → Bits} (hx : IsPolyTime x) (hr : IsPolyTime r) :
    IsPolyTime (fun w => unaryBound (x w) (r w)) := by
  have hn := hx.comp polyFirstFrame
  have hv := hx.comp polyRightTable
  have h₁ := hn.comp (polySize (14 * Polynomial.X * Polynomial.X + 3 * Polynomial.X + 3))
  have h₂ := hv.comp ((polyBlocks _ _ _ : IsPolyTime unframeBits).comp
    (polyBlocks _ _ _ : IsPolyTime (marks (List.replicate 4 false))))
  have h₃ := hv.comp (polyBlocks _ _ _ : IsPolyTime (marks (List.replicate 3 false)))
  have hbase : IsPolyTime (fun w =>
      List.replicate (14 * (firstFrame (x w)).length * (firstFrame (x w)).length +
        3 * (firstFrame (x w)).length + 3) false) := by
    simpa [Function.comp_def, Polynomial.eval_add, Polynomial.eval_mul] using h₁
  exact polyAppend (polyAppend (polyAppend hbase h₂) h₃) hr

private theorem framed_length_three (g : List ℕ) (hg : g.length = 3)
    (xs : List (List ℕ)) :
    (framed g xs).length = xs.flatten.length + 3 * (xs.length + 1) := by
  induction xs with
  | nil => simp [framed, hg]
  | cons w ws ih =>
    rw [framed_cons, List.length_append, List.length_append, hg, ih,
      List.flatten_cons, List.length_append, List.length_cons]
    omega

private theorem length_left_chunks (n : ℕ) :
    (leftChunks n).length = n ∧ (leftChunks n).flatten.length = 4 * n * n := by
  simp [leftChunks, List.length_flatten, List.map_map, Function.comp_def, length_row,
    List.map_const', Nat.mul_comm]

private theorem bound_formula (A : ℕ → ℕ → Bool) {n k : ℕ} (hk : k ≤ n) :
    bound A n k = 14 * n * n + 3 * n + 3 +
      4 * (rightChunks A n).flatten.length + 3 * (rightChunks A n).length + (n - k) := by
  obtain ⟨hn, hl⟩ := length_left_chunks n
  have he := bound_add A hk
  have hb : (2 * n - 1) * n + n = 2 * n * n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rfl
    · calc
        _ = (2 * n - 1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * n * n := by congr 1; omega
  unfold leftString at he
  rw [framed_length_three _ (by decide), padded_flatten, List.length_append, hl] at he
  simp only [padded, List.length_append, List.length_replicate, List.length_map, hn, hl] at he
  simp only [Nat.mul_assoc 4, Nat.mul_assoc 2, Nat.mul_assoc 14] at he hb ⊢
  omega

private theorem unaryBound_correct (x : Bits) (n : ℕ) (es : Bits)
    (hn : firstFrame x = List.replicate n true) (he : afterFrame x = es) (k : ℕ) (hk : k ≤ n) :
    (unaryBound x (List.replicate (n - k) true)).length = bound (hit es) n k := by
  simp only [unaryBound, rightTable, he, hn, List.length_replicate, unnest_encode,
    marks_encode, List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul]
  rw [bound_formula _ hk, List.length_flatten]
  omega

private def payload (c remainder : Bits) : Bits :=
  let left := leftTable c
  let right := rightTable c
  delimit (renderBits [0, 1, 2] left right) ++
    (delimit (renderBits [2, 1, 0] right left) ++ encodeNat (unaryBound c remainder).length)

private def validGraph (x : Bits) : Bool :=
  !(cliqueToDensest x).isEmpty && decide ((leading true x).length ≤ (vertexData x).length)

private def encodeGraph (x : Bits) : Bits :=
  if validGraph x then payload (context x) (leading true (isToVc x)) else []

private theorem polyEncodeGraph : IsPolyTime encodeGraph := by
  have hn := (polyLeading false).comp (polyLeading true)
  have hk := polyLeading true
  have ha := polyContext.comp polyLeftTable
  have hb := polyContext.comp polyRightTable
  have hbound := polyUnaryBound polyContext (isPolyTime_isToVc.comp hk)
  have data := polyPack (polyRenderBits [0, 1, 2] ha hb)
    (polyPack (polyRenderBits [2, 1, 0] hb ha) (polyEncodedLength hbound))
  have valid : IsPolyTime validGraph := MetaMathlibExt.ComplexityTheory.IsPolyTime.combine
    Bool.and (polyNotB (isPolyTime_cliqueToDensest.comp polyIsEmpty))
    ((polyPair hn hk).comp polyLengthLe)
  exact polyIte valid data (polyConst [])

private theorem empty_rejected : minimumCommonStringPartitionDec [] = false := rfl

private theorem serialized_adj {n i j : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) (hij : i < j) (hj : j < n) :
    hit (bitEncode (edgesOfBits n bits)) i j = adjBits n bits i j := by
  rw [hit_correct]
  let zs := (pairs n).zip bits
  have hz : zs.map Prod.fst = pairs n := List.map_fst_zip hb.ge
  have hlook (b : Bool) (hm : ((i, j), b) ∈ zs) : adjBits n bits i j = b := by
    have hnd : (zs.map Prod.fst).Nodup := by rw [hz]; exact pairs_nodup n
    change (zs.lookup (min i j, max i j)).getD false = b
    rw [min_eq_left hij.le, max_eq_right hij.le, KGVerify.lookup_of_mem hnd hm]
    rfl
  have hm : (i, j) ∈ zs.map Prod.fst := by rw [hz]; exact mem_pairs.mpr ⟨hij, hj⟩
  obtain ⟨⟨⟨u, v⟩, b⟩, hp, he⟩ := List.mem_map.mp hm
  change (u, v) = (i, j) at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he.symm
  rw [hlook b hp, Bool.eq_iff_iff, decide_eq_true_eq]
  have mark : (i, j) ∈ edgesOfBits n bits ↔ ((i, j), true) ∈ zs := by
    change (i, j) ∈ zs.filterMap (fun p => if p.2 then some p.1 else none) ↔ _
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨⟨p, c⟩, hm, hc⟩
      cases c <;> simp at hc
      simpa [hc] using hm
    · intro h
      exact ⟨((i, j), true), h, rfl⟩
  rw [mark]
  exact ⟨fun h => (hlook b hp).symm.trans (hlook true h), fun h => h ▸ hp⟩

private theorem independent_iff {n k : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      ∃ S : Finset ℕ, S.card = k ∧ (∀ i ∈ S, i < n) ∧
        ∀ i ∈ S, ∀ j ∈ S, i < j → hit (bitEncode (edgesOfBits n bits)) i j = false := by
  let val : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map val, (Finset.card_map _).trans hs.card_eq, ?_, ?_⟩
    · intro i hi
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hi
      exact u.isLt
    · intro i hi j hj hij
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
      have hne : u ≠ v := fun h => hij.ne (congrArg (fun x => val x) h)
      rw [serialized_adj hb hij v.isLt]
      change adjBits n bits u.val v.val = false
      cases ha : adjBits n bits u v with
      | false => rfl
      | true => exact (hs.isIndepSet hu hv hne ⟨hne, ha⟩).elim
  · rintro ⟨S, hc, hs, hS⟩
    let s : Finset (Fin n) := Finset.univ.filter fun x => x.val ∈ S
    have hm : s.map val = S := by
      ext i
      simp only [s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hi => ⟨⟨i, hs i hi⟩, hi, rfl⟩⟩
    refine ⟨s, ⟨?_, (Finset.card_map val).symm.trans ((congrArg Finset.card hm).trans hc)⟩⟩
    intro u hu v hv hne hA
    have hu' : u.val ∈ S := (Finset.mem_filter.mp hu).2
    have hv' : v.val ∈ S := (Finset.mem_filter.mp hv).2
    have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · have hf := hS _ hu' _ hv' h
      rw [serialized_adj hb h v.isLt, hA.2] at hf
      contradiction
    · have hf := hS _ hv' _ hu' h
      rw [serialized_adj hb h u.isLt, adjBits_comm, hA.2] at hf
      contradiction

private theorem encoder_good {k n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) :
    let A := hit (bitEncode (edgesOfBits n bits))
    encodeGraph (encodeKG k n bits) =
      bitEncode ((leftString A n, rightString A n, bound A n k) :
        MinimumCommonStringPartitionInstance) := by
  let x := encodeKG k n bits
  let es := bitEncode (edgesOfBits n bits)
  have hk' : leading true x = List.replicate k true := (leading_spec k _).1
  have hn : vertexData x = List.replicate n true := by
    unfold vertexData x encodeKG
    rw [(leading_spec k _).2, (leading_spec n bits).1]
  have hd : cliqueToDensest x = delimit (encodeNat n) ++
      (delimit es ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    unfold cliqueToDensest x
    rw [decodeKG_encodeKG]
    simp only [hb, ite_true]
    rfl
  have he : edgeData x = es := by
    simp only [edgeData, hd, afterFrame_delimit, firstFrame_delimit]
  have hc : context x = delimit (List.replicate n true) ++ es := by simp [context, hn, he]
  have hcf : firstFrame (context x) = List.replicate n true := by rw [hc, firstFrame_delimit]
  have hca : afterFrame (context x) = es := by rw [hc, afterFrame_delimit]
  have hv : leading true (isToVc x) = List.replicate (n - k) true := by
    unfold isToVc x
    simp only [decodeKG_encodeKG, hk, ite_true]
    exact (leading_spec (n - k) _).1
  have hd' : (cliqueToDensest x).isEmpty = false := by
    rw [hd]
    cases encodeNat n <;> rfl
  change encodeGraph x = bitEncode ((leftString (hit es) n, rightString (hit es) n,
    bound (hit es) n k) : MinimumCommonStringPartitionInstance)
  simp only [encodeGraph, validGraph, payload, hd', hk', hn, List.length_replicate, hk, decide_true,
    Bool.not_false, Bool.true_and, ite_true, leftTable, rightTable, hcf, hca,
    hv, renderBits_correct, unaryBound_correct _ _ _ hcf hca _ hk]
  rfl

private theorem encoder_correct (x : Bits) :
    indSetDec x = minimumCommonStringPartitionDec (encodeGraph x) := by
  classical
  cases h : decodeKG x with
  | none =>
    rw [indSetDec, kgDec_of_decodeKG_eq_none h]
    simp [encodeGraph, validGraph, cliqueToDensest, h, empty_rejected]
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    obtain rfl := decodeKG_eq_some_iff.mp h
    by_cases hb : bits.length = (pairs n).length
    · by_cases hk : k ≤ n
      · let A := hit (bitEncode (edgesOfBits n bits))
        have hwf : WellFormed (leftString A n, rightString A n, bound A n k) :=
          padded_perm _ _
        rw [encoder_good hb hk, Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true,
          minimumCommonStringPartitionDec, bitDecode_bitEncode, decide_eq_true_eq,
          and_iff_right hb, and_iff_right hwf,
          feasible_iff_independent _ hk, independent_iff hb]
      · have he : encodeGraph (encodeKG k n bits) = [] := by
          simp [encodeGraph, validGraph, vertexData, encodeKG, (leading_spec k _).1,
            (leading_spec k _).2, (leading_spec n bits).1, hk]
        rw [he, empty_rejected, Bool.eq_false_iff, ne_eq, indSetDec, kgDec_encodeKG_eq_true]
        rintro ⟨-, s, hs⟩
        have hc := Finset.card_le_univ s
        simp only [hs.card_eq, Fintype.card_fin] at hc
        exact hk hc
    · have he : encodeGraph (encodeKG k n bits) = [] := by
        simp [encodeGraph, validGraph, cliqueToDensest, decodeKG_encodeKG, hb]
      rw [he, empty_rejected, Bool.eq_false_iff, ne_eq, indSetDec, kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

/-- **SAT reduces to MINIMUM COMMON STRING PARTITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Goldstein, Kolman and Zheng (2005), Theorem 2.2. -/
public theorem satDec_polyManyOneRed_minimumCommonStringPartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCommonStringPartitionDec
    := by
  exact satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans ⟨encodeGraph, polyEncodeGraph, encoder_correct⟩)

end MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition
