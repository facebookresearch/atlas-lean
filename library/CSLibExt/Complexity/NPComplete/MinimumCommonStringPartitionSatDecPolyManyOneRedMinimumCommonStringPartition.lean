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
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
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

private theorem common_pair_above_guards {xs ys : List (List ℕ)}
    (hx : ∀ w ∈ xs, ∀ x ∈ w, 3 ≤ x) (hy : ∀ w ∈ ys, ∀ y ∈ w, 3 ≤ y)
    {p : ℕ × ℕ} (h₁ : letters p <:+: framed [0, 1, 2] xs)
    (h₂ : letters p <:+: framed [2, 1, 0] ys) : 3 ≤ p.1 ∧ 3 ≤ p.2 := by
  have hleft := List.isChain_pair.mp ((framed_chain 0 2 xs hx).infix h₁)
  have hright := List.isChain_pair.mp ((framed_chain 2 0 ys hy).infix h₂)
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
  simp only [padded, List.flatten_append, ← List.flatMap_def, List.flatMap_singleton',
    List.flatten_replicate_nil, List.append_nil]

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
  rw [← List.map_eq_flatMap]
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

/-! ### Writing the strings in polynomial time

The strings come from list programs whose input is the number of vertices in unary, as the length
of a list of bits, and the list of edges. The closure properties of `PolyRaw` cover these. -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.Karp.UnaryGraph
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan

section raw

variable {α : Type} [BitstringEncoding α]

@[local fun_prop]
private theorem raw_code (t : ℕ) {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun a => code t (i a) (j a)) := by
  unfold code Nat.pair
  fun_prop

@[local fun_prop]
private theorem raw_left {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun a => leftLetter (i a) (j a)) := by
  unfold leftLetter
  fun_prop

@[local fun_prop]
private theorem raw_right {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun a => rightLetter (i a) (j a)) := by
  unfold rightLetter
  fun_prop

private theorem row_flatMap (i j m : ℕ) : row i j m = (List.range' j m).flatMap fun j =>
    [leftLetter i j, rightLetter i j, code 3 i j, code 4 i j] := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp [List.range'_succ, row, ih]

@[local fun_prop]
private theorem raw_leftChunks {u : α → List Bool} (hu : PolyRaw u) :
    PolyRaw (fun a => leftChunks (u a).length) := by
  simp only [leftChunks, row_flatMap, ← List.range_eq_range']
  fun_prop

@[local fun_prop]
private theorem raw_rightChunks {u : α → List Bool} {es : α → List (ℕ × ℕ)} (hu : PolyRaw u)
    (hes : PolyRaw es) :
    PolyRaw (fun a => rightChunks (fun i j => decide ((i, j) ∈ es a)) (u a).length) := by
  unfold rightChunks rightCell
  simp only [ordinarySites, portChunks, decide_eq_true_eq, Function.comp_def, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, duo, letters, apply_ite (List.map _)]
  fun_prop

@[local fun_prop]
private theorem raw_framed (sep : List ℕ) {xs ys : α → List (List ℕ)} (hx : PolyRaw xs)
    (hy : PolyRaw ys) : PolyRaw (fun a => framed sep (padded (xs a) (ys a))) := by
  simp only [framed, padded, List.replicate_add, ← List.map_const']
  fun_prop

/-- When `k ≤ n`, the two strings and the block bound for the target size `k` and the graph on the
vertices `0, …, n - 1` whose edges are the pairs `(i, j)` in `es` with `i < j < n`. When `n < k`,
two strings that are not permutations of each other, and the bound `0`. -/
private def graphInstance (k n : ℕ) (es : List (ℕ × ℕ)) : MinimumCommonStringPartitionInstance :=
  let A := fun i j => decide ((i, j) ∈ es)
  if n < k then ([0], [], 0) else (leftString A n, rightString A n, bound A n k)

private theorem raw_graphInstance {u v : α → List Bool} {es : α → List (ℕ × ℕ)}
    (hu : PolyRaw u) (hv : PolyRaw v) (hes : PolyRaw es) :
    PolyRaw (fun a => graphInstance (u a).length (v a).length (es a)) := by
  simp only [graphInstance, bound, leftString, rightString]
  fun_prop

end raw

/-- The instance `graphInstance k n es` for the target size `k` and the number of vertices `n`, both
in unary, and the edge list `es` read off `x`. -/
private def convertGraph (x : List Bool) : MinimumCommonStringPartitionInstance :=
  graphInstance (firstFrame (header x)).length
    (firstFrame (header (afterFrame (header x)))).length (sourceEdges x)

private theorem raw_convertGraph : PolyRaw convertGraph := by
  have hh : IsPolyTime header := polyScan _ _ _
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  exact raw_graphInstance (.of_bits (hh.comp polyFirstFrame))
    (.of_bits (((hh.comp polyAfterFrame).comp hh).comp polyFirstFrame))
    ⟨_, hu.comp polySourceEdges, fun x => by simp [unframeBits_encode]⟩

/-! ### Correctness on graph instances -/

private theorem independent_iff {n k : ℕ} {bits : List Bool} :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      ∃ S : Finset ℕ, S.card = k ∧ (∀ i ∈ S, i < n) ∧
        ∀ i ∈ S, ∀ j ∈ S, i < j → adjBits n bits i j = false := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map Fin.valEmbedding, (Finset.card_map _).trans hs.card_eq, by simp, ?_⟩
    simp only [Finset.mem_map, Fin.valEmbedding_apply]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have hne : u ≠ v := fun h => huv.ne (congrArg Fin.val h)
    exact Bool.eq_false_iff.mpr fun ha => hs.isIndepSet hu hv hne ⟨hne, ha⟩
  · rintro ⟨S, hc, hs, hS⟩
    refine ⟨S.attachFin hs, ?_, (Finset.card_attachFin S hs).trans hc⟩
    intro u hu v hv hne hA
    have hu' := (Finset.mem_attachFin hs).mp hu
    have hv' := (Finset.mem_attachFin hs).mp hv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact Bool.eq_false_iff.mp (hS _ hu' _ hv' h) hA.2
    · exact Bool.eq_false_iff.mp (hS _ hv' _ hu' h) (adjBits_comm .. ▸ hA.2)

private theorem convertGraph_correct (k n : ℕ) (bits : List Bool)
    (hb : bits.length = (pairs n).length) :
    indSetDec (encodeKG k n bits) =
      minimumCommonStringPartitionDec (bitEncode (convertGraph (encodeKG k n bits))) := by
  classical
  let es := sourceEdges (encodeKG k n bits)
  have hA {i j : ℕ} (hij : i < j) : decide ((i, j) ∈ es) = adjBits n bits i j := by
    simp [es, sourceEdges, hb, mem_edgesOfBits hb hij]
  have he : convertGraph (encodeKG k n bits) = graphInstance k n es := by
    simp [convertGraph, encodeKG, header_unary, es]
  rw [he, Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb,
    minimumCommonStringPartitionDec, bitDecode_bitEncode, decide_eq_true_eq, graphInstance]
  split_ifs with hk
  · refine iff_of_false (fun ⟨s, hs⟩ => ?_) (fun h => by simpa [WellFormed] using h.1)
    exact (hs.card_eq ▸ (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)).not_gt hk
  · refine .trans ?_ ((feasible_iff_independent _ (not_lt.mp hk)).symm.trans
      (and_iff_right (padded_perm _ _)).symm)
    simp +contextual only [independent_iff, hA]

/-- **SAT reduces to MINIMUM COMMON STRING PARTITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Goldstein, Kolman and Zheng (2005), Theorem 2.2. -/
public theorem satDec_polyManyOneRed_minimumCommonStringPartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCommonStringPartitionDec
    := by
  have hb : IsPolyTime (fun x : List Bool => bitEncode x) := by
    convert polyScan (fun (_ : Unit) b => ((), [true, b, false])) (fun _ => []) () using 1
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg (true :: b :: false :: ·) ih
  obtain ⟨F, hF, he⟩ := raw_convertGraph
  refine ⟨F ∘ bitEncode ∘ flipKG ∘ reduceClique,
    ((isPolyTime_reduceClique.comp isPolyTime_flipKG).comp hb).comp hF, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
  simp only [Function.comp_apply, he, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact convertGraph_correct 1 0 [] rfl
  | some φ =>
    simp only [toClique, flipKG, decodeKG_encodeKG]
    exact convertGraph_correct _ _ _ (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition
