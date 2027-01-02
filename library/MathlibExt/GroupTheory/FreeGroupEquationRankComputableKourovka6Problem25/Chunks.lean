/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Pairs

/-!
# Counting explicit chunks of signed equation sides

A subadditive cost on explicit stretches cannot increase when neighboring stretches
are joined. For pairs the cost is the number of chunks after packing, so it already
accounts for every pair selected in the old explicit stretches.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {P V A B : Type}

/-- Number of signed variable occurrences, with repetitions. -/
def slots (s : Side P V) := (s.filterMap Sum.getRight?).length

/-- Total cost of the explicit stretches, with repetitions. -/
def cost (f : List P → ℕ) (s : Side P V) := ((s.filterMap Sum.getLeft?).map f).sum

private def starts : Side P V → ℕ
  | .inl _ :: _ => 1
  | _ => 0

private lemma joined (f : List P → ℕ) (sub : ∀ u v, f (u ++ v) ≤ f u + f v) (s : Side P V) :
    slots (coalesce s) = slots s ∧ cost f (coalesce s) ≤ cost f s ∧
      ((coalesce s).filterMap Sum.getLeft?).length ≤ slots s + starts (coalesce s) := by
  induction s with
  | nil => exact ⟨rfl, le_rfl, le_rfl⟩
  | cons a s ih =>
    obtain ⟨hv, hf, hn⟩ := ih
    cases a with
    | inr v =>
      have h : starts (coalesce s) ≤ 1 := by unfold starts; split <;> decide
      simp only [slots, cost, coalesce, List.filterMap_cons, Sum.getRight?, Sum.getLeft?,
        List.length_cons, starts] at *
      exact ⟨by rw [hv], hf, by omega⟩
    | inl u =>
      rw [coalesce]
      cases he : coalesce s with
      | nil =>
        rw [he] at hv hf hn
        simp [List.filterMap_cons, Sum.getLeft?, Sum.getRight?, slots, cost, attach, starts] at *
        omega
      | cons b t =>
        rw [he] at hv hf hn
        cases b with
        | inl v =>
          have := sub u v
          simp [List.filterMap_cons, Sum.getLeft?, Sum.getRight?, slots, cost, attach, starts] at *
          omega
        | inr v =>
          simp [List.filterMap_cons, Sum.getLeft?, Sum.getRight?, slots, cost, attach, starts] at *
          omega

private lemma raw_cost (p : Ends A V) (f : List (Piece A (Index V)) → ℕ)
    (short : ∀ u, f u ≤ u.length) (s : Side (A × Bool) V) :
    let raw := s.flatMap (Sum.elim (fun w => [.inl (w.map fun a => (a, none))]) p.emit)
    slots raw ≤ slots s ∧ cost f raw ≤
      cost (fun w => f (w.map fun a => (a, none))) s + 2 * slots s := by
  induction s with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons a s ih =>
    cases a with
    | inl w =>
      simp [List.filterMap_cons, Sum.getLeft?, Sum.getRight?, slots, cost] at *
      omega
    | inr v =>
      have h (i : Bool) : f (p.boundary v.1 i v.2) ≤ 1 := by
        apply (short _).trans
        unfold Ends.boundary
        cases p.tip v.1 i <;> simp
      have h₁ := h v.2
      have h₂ := h (!v.2)
      cases he : p.keep v.1 <;>
        simp [List.filterMap_cons, Sum.getLeft?, Sum.getRight?, slots, cost, Ends.emit, he] at * <;>
        omega

private lemma pop_cost (p : Ends A V) (f : List (Piece A (Index V)) → ℕ)
    (sub : ∀ u v, f (u ++ v) ≤ f u + f v) (short : ∀ u, f u ≤ u.length)
    (ss : List (Side (A × Bool) V)) :
    slots (ss.map p.pop).flatten ≤ slots ss.flatten ∧
      cost f (ss.map p.pop).flatten ≤
        cost (fun w => f (w.map fun a => (a, none))) ss.flatten + 2 * slots ss.flatten ∧
      (stretches (ss.map p.pop)).length ≤ slots ss.flatten + ss.length := by
  induction ss with
  | nil => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | cons s ss ih =>
    let raw := s.flatMap (Sum.elim (fun w => [.inl (w.map fun a => (a, none))]) p.emit)
    have hj := joined f sub raw
    have hr := raw_cost p f short s
    have h : starts (coalesce raw) ≤ 1 := by unfold starts; split <;> decide
    simp only [List.map_cons, List.flatten_cons, List.length_cons]
    rw [show p.pop s = coalesce raw from rfl]
    simp only [slots, cost, stretches, List.filterMap_append, List.length_append, List.map_append,
      List.sum_append, List.flatten_cons, raw] at *
    omega

/-- Mapping explicit stretches preserves the variable count and maps exactly the stretches. -/
theorem map_account (g : List P → List B) (ss : List (Side P V)) :
    slots (ss.map (mapSide g)).flatten = slots ss.flatten ∧
      stretches (ss.map (mapSide g)) = (stretches ss).map g := by
  unfold slots stretches mapSide
  rw [← List.map_flatten, List.filterMap_map, List.filterMap_map, List.map_filterMap]
  have h₁ : (Sum.getRight? ∘ Sum.map g (id : V × Bool → V × Bool)) = Sum.getRight? := by
    funext a
    cases a <;> rfl
  have h₂ : (Sum.getLeft? ∘ Sum.map g (id : V × Bool → V × Bool)) =
      fun a => (Sum.getLeft? a).map g := by
    funext a
    cases a <;> rfl
  rw [h₁, h₂]
  exact ⟨rfl, rfl⟩

/-- After exposing ends and joining neighboring stretches, the number of stretches is
bounded by the number of original variable occurrences plus the number of sides. -/
theorem pop_stretches (p : Ends A V) (ss : List (Side (A × Bool) V)) :
    (stretches (ss.map p.pop)).length ≤ slots ss.flatten + ss.length :=
  (pop_cost p List.length (fun _ _ => List.length_append.le) (fun _ => le_rfl) ss).2.2

/-- For an alphabet with decidable equality, exposing ends adds at most two pieces per
variable occurrence. Packing runs cannot increase this new length or the original
variable count. The number of output stretches is at most the original variable count
plus the number of sides. -/
theorem run_budget [DecidableEq A] (p : Ends A V) (x : Index V → ℕ)
    (ss : List (Side (A × Bool) V)) :
    let popped := ss.map p.pop
    let out := popped.map (mapSide (packRuns x))
    (stretches popped).flatten.length ≤ (stretches ss).flatten.length + 2 * slots ss.flatten ∧
      (stretches out).flatten.length ≤ (stretches popped).flatten.length ∧
      (stretches out).length ≤ slots ss.flatten + ss.length ∧
      slots out.flatten ≤ slots ss.flatten := by
  have h := pop_cost p List.length (fun _ _ => (List.length_append).le) (fun _ => le_rfl) ss
  obtain ⟨hv, he⟩ := map_account (packRuns x) (ss.map p.pop)
  dsimp only
  rw [hv, he, List.length_map]
  refine ⟨?_, ?_, h.2.2, h.1⟩
  · simpa [cost, stretches, List.length_flatten] using h.2.1
  · rw [List.length_flatten, List.length_flatten, List.map_map]
    apply List.sum_le_sum
    intro w _
    change (packRuns x w).length ≤ w.length
    unfold packRuns
    refine (length_subst _ (k := 1) ?_ _).trans ?_
    · intro u
      cases u <;> simp
    · rw [one_mul]
      exact chunkCount _ _

/-- When adjacent explicit letters of each stretch have distinct unsigned atoms, an
orientation can be chosen before popping that works for every choice of ends and tag key.
Four times the new explicit length is bounded by three times the old length plus eight per
variable occurrence and one per old stretch. Popping cannot increase the variable count. -/
theorem pair_budget (ss : List (Side (A × Bool) V))
    (hd : ∀ w ∈ stretches ss, w.IsChain fun a b => a.1 ≠ b.1) :
    ∃ c : A → Bool, ∀ (p : Ends A V) (key : Word A → ℕ),
      let out := (ss.map p.pop).map (mapSide (pairStretch key c))
      4 * (stretches out).flatten.length ≤
        3 * (stretches ss).flatten.length + 8 * slots ss.flatten + (stretches ss).length ∧
        slots out.flatten ≤ slots ss.flatten := by
  obtain ⟨c, hc⟩ := choosePairs (stretches ss) hd
  refine ⟨c, fun p key => ?_⟩
  let len (w : Word A) := (packPairs key c w).length
  have eq (w) : len w + edges (select c) w = w.length := by
    simpa [len, packPairs] using split_count (select c) w
  have sub (u v : Word A) : len (u ++ v) ≤ len u + len v := by
    have := edges_append (select c) u v
    have := eq u
    have := eq v
    have he := eq (u ++ v)
    rw [List.length_append] at he
    omega
  let f (w : List (Piece A (Index V))) := len (w.map Prod.fst)
  have hf (u v) : f (u ++ v) ≤ f u + f v := by
    unfold f
    rw [List.map_append]
    exact sub _ _
  have hs (u) : f u ≤ u.length := by
    have := eq (u.map Prod.fst)
    rw [List.length_map] at this
    unfold f
    omega
  have h := pop_cost p f hf hs ss
  obtain ⟨hv, he⟩ := map_account (pairStretch key c) (ss.map p.pop)
  dsimp only
  rw [hv, he]
  refine ⟨?_, h.1⟩
  have bound : ((stretches (ss.map p.pop)).map f).sum ≤
      ((stretches ss).map len).sum + 2 * slots ss.flatten := by
    simpa [cost, stretches, f, Function.comp_def] using h.2.1
  have tally : ((stretches ss).map len).sum + ((stretches ss).map (edges (select c))).sum =
      (stretches ss).flatten.length := by
    rw [← List.sum_map_add, List.length_flatten]
    simp_rw [eq]
  rw [List.length_flatten, List.map_map]
  change 4 * ((stretches (ss.map p.pop)).map f).sum ≤ _
  omega

/-- For a relation invariant under reversing a pair and flipping both signs, splitting
the inverse reversal gives the chunks in reverse order, each inverted and reversed. -/
theorem split_inverse (r : A × Bool → A × Bool → Bool)
    (symm : ∀ a b : A × Bool, r (b.1, !b.2) (a.1, !a.2) = r a b) (w : Word A) :
    (FreeGroup.invRev w).splitBy r = (w.splitBy r).reverse.map FreeGroup.invRev := by
  have flat (l : List (Word A)) :
      FreeGroup.invRev l.flatten = (l.reverse.map FreeGroup.invRev).flatten := by
    induction l with
    | nil => rfl
    | cons u us ih =>
      rw [List.flatten_cons, FreeGroup.invRev_append, ih, List.reverse_cons, List.map_append,
        List.flatten_append, List.map_singleton, List.flatten_cons,
        List.flatten_nil, List.append_nil]
  apply List.splitBy_eq_iff.mpr
  refine ⟨by rw [← flat, List.flatten_splitBy], ?_, ?_, ?_⟩
  · simp [FreeGroup.invRev]
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    rw [List.mem_reverse] at hv
    rw [FreeGroup.invRev, List.isChain_reverse, List.isChain_map]
    simpa only [symm] using List.isChain_of_mem_splitBy hv
  · rw [List.isChain_map, List.isChain_reverse]
    apply (List.isChain_getLast_head_splitBy r w).imp
    rintro u v ⟨hu, hv, h⟩
    refine ⟨by simp [FreeGroup.invRev, hv], by simp [FreeGroup.invRev, hu], ?_⟩
    simpa [FreeGroup.invRev, symm] using h

/-- A code for nonempty reduced chunks of a reversible relation. Inverse reversal
flips their tag signs. Decoding respects this operation on all signed tags and recovers
each such chunk. -/
structure Packing (A B : Type) where
  rel : A × Bool → A × Bool → Bool
  tag : Word A → B × Bool
  read : B × Bool → Word A
  symm : ∀ a b : A × Bool, rel (b.1, !b.2) (a.1, !a.2) = rel a b
  neg : ∀ a : B × Bool, read (a.1, !a.2) = FreeGroup.invRev (read a)
  unpack : ∀ w : Word A, w ≠ [] → FreeGroup.IsReduced w →
    (w.IsChain fun a b => rel a b = true) → read (tag w) = w
  swap : ∀ w : Word A, w ≠ [] → FreeGroup.IsReduced w →
    (w.IsChain fun a b => rel a b = true) →
    tag (FreeGroup.invRev w) = ((tag w).1, !(tag w).2)

namespace Packing

variable (p : Packing A B)

/-- Split at the unrelated boundaries and replace each chunk by its signed tag. -/
def pack (w : Word A) : Word B := (w.splitBy p.rel).map p.tag

/-- Packing does not increase length. -/
theorem length_pack (w : Word A) : (p.pack w).length ≤ w.length := by
  rw [pack, List.length_map]
  exact chunkCount _ _

private theorem chunk_red {w u : Word A} (hw : FreeGroup.IsReduced w)
    (hu : u ∈ w.splitBy p.rel) : FreeGroup.IsReduced u := by
  apply hw.infix
  obtain ⟨l, r, h⟩ := List.mem_iff_append.mp hu
  have hc := List.flatten_splitBy p.rel w
  rw [h, List.flatten_append, List.flatten_cons, ← List.append_assoc] at hc
  rw [← hc]
  exact List.infix_append _ _ _

/-- Inverse reversal commutes with packing a reduced word. -/
theorem pack_inverse {w : Word A} (hw : FreeGroup.IsReduced w) :
    p.pack (FreeGroup.invRev w) = FreeGroup.invRev (p.pack w) := by
  rw [pack, split_inverse _ p.symm, pack, FreeGroup.invRev, List.map_reverse,
    List.map_reverse, List.map_map, List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro u hu
  exact p.swap u (List.ne_nil_of_mem_splitBy hu) (p.chunk_red hw hu)
    (List.isChain_of_mem_splitBy hu)

/-- Decoding all tags recovers the reduced input word. -/
theorem unpack_word {w : Word A} (hw : FreeGroup.IsReduced w) :
    (p.pack w).flatMap p.read = w := by
  rw [pack, List.flatMap_map]
  calc
    _ = (w.splitBy p.rel).flatMap id := by
      apply List.flatMap_congr
      intro u hu
      exact p.unpack u (List.ne_nil_of_mem_splitBy hu) (p.chunk_red hw hu)
        (List.isChain_of_mem_splitBy hu)
    _ = _ := by simp

/-- Packed reduced words are reduced. An inverse pair of tags would decode to adjacent
inverse words, each nonempty, contradicting reducedness at their common boundary. -/
theorem reduced {w : Word A} (hw : FreeGroup.IsReduced w) : FreeGroup.IsReduced (p.pack w) := by
  rw [FreeGroup.IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro ⟨a, b⟩ ⟨a', b'⟩ l r he (ha : a = a')
  subst a'
  change b = b'
  by_contra hn
  have hb : b' = !b := by cases b <;> cases b' <;> first | rfl | contradiction
  subst b'
  have mem : (a, b) ∈ p.pack w := by rw [he]; simp
  have ne : p.read (a, b) ≠ [] := by
    obtain ⟨u, hu, e⟩ := List.mem_map.mp mem
    rw [← e, p.unpack _ (List.ne_nil_of_mem_splitBy hu) (p.chunk_red hw hu)
      (List.isChain_of_mem_splitBy hu)]
    exact List.ne_nil_of_mem_splitBy hu
  have hr := hw
  rw [← p.unpack_word hw, he, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
    show p.read (a, !b) = FreeGroup.invRev (p.read (a, b)) from p.neg (a, b)] at hr
  have hcross := (List.isChain_append.mp (List.isChain_append.mp hr).2.1).2.2
  let x := (p.read (a, b)).getLast ne
  have hm : (x.1, !x.2) ∈ (FreeGroup.invRev (p.read (a, b)) ++ r.flatMap p.read).head? := by
    rw [List.head?_append_of_ne_nil _ (by simp [FreeGroup.invRev, ne])]
    simp [FreeGroup.invRev, List.getLast?_eq_some_getLast ne, x]
  have bad : x.2 = !x.2 := hcross x (List.getLast_mem_getLast? ne) _ hm rfl
  exact (Bool.not_eq_self _).mp bad.symm

end Packing

private lemma short_ne_inverse (w : Word A) (hne : w ≠ []) (hr : FreeGroup.IsReduced w)
    (hl : w.length ≤ 2) : w ≠ FreeGroup.invRev w := by
  match w with
  | [] => contradiction
  | [a] => cases a; simp [FreeGroup.invRev]
  | [a, b] =>
    intro h
    have hab : a = (b.1, !b.2) := (List.cons.inj h).1
    have hfst := congrArg Prod.fst hab
    have he := (List.isChain_cons_cons.mp hr).1 hfst
    exact (Bool.not_eq_self _).mp ((congrArg Prod.snd hab).symm.trans he)
  | _ :: _ :: _ :: _ => simp at hl

/-- An injective key consistently orients the tags of every reduced singleton or selected
pair. Inverse reversal exchanges left and right. -/
def pairPacking (c : A → Bool) (key : Word A → ℕ) (hk : Function.Injective key) :
    Packing A (Word A) where
  rel := select c
  tag := pairTag key
  read := decodePair
  symm := by
    rintro ⟨a, b⟩ ⟨x, y⟩
    simp only [select, left]
    cases c a <;> cases c x <;> cases b <;> cases y <;> decide
  neg := decodePair_neg
  unpack w _ _ h := decodeTag key w (pair_length c h)
  swap w ne hr h := by
    have hne := hk.ne (short_ne_inverse w ne hr (pair_length c h))
    rcases lt_or_gt_of_ne hne with hl | hl
    · simp [pairTag, FreeGroup.invRev_invRev, hl.le, hl.not_ge]
    · simp [pairTag, FreeGroup.invRev_invRev, hl.le, hl.not_ge]

section Runs

variable [DecidableEq A] [Inhabited A]

/-- Tag a word by the atom and sign of its first letter and its length, using the default
atom with positive sign on the empty word. -/
def runTag (w : Word A) : (A × ℕ) × Bool :=
  let a := w.headD (default, true)
  ((a.1, w.length), a.2)

omit [DecidableEq A] in
private lemma runTag_rep (k : ℕ) (a : A × Bool) (hk : 0 < k) :
    runTag (List.replicate k a) = ((a.1, k), a.2) := by
  cases k with
  | zero => contradiction
  | succ n => simp [runTag, List.replicate_succ]

/-- The code for maximal runs of equal signed letters. Its decoder restores the full
length and is used here only for the forward direction. -/
def runPacking (A : Type) [DecidableEq A] [Inhabited A] : Packing A (A × ℕ) where
  rel a b := decide (a = b)
  tag := runTag
  read := decodeRun id
  symm := by
    rintro ⟨a, b⟩ ⟨x, y⟩
    simp [eq_comm]
  neg a := by simp [decodeRun, FreeGroup.invRev]
  unpack w ne _ h := by
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil ne
    have he := List.isChain_cons_eq_iff_eq_replicate.mp
      (h.imp fun _ _ e => of_decide_eq_true e)
    simpa [runTag, decodeRun, List.replicate_succ] using he.symm
  swap w ne _ h := by
    have h' : w.IsChain (· = ·) := h.imp fun _ _ e => of_decide_eq_true e
    have he := List.isChain_eq_iff_eq_replicate.mp h' _ (List.head_mem_head? ne)
    rw [he, runTag_rep _ _ (List.length_pos_of_ne_nil ne)]
    simp only [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]
    rw [runTag_rep _ _ (List.length_pos_of_ne_nil ne)]

/-- In a reduced word, neighboring run tags have different unsigned atoms. -/
theorem different_runs {w : Word A} (hw : FreeGroup.IsReduced w) :
    ((runPacking A).pack w).IsChain fun a b => a.1 ≠ b.1 := by
  have hr := (runPacking A).reduced hw
  rw [FreeGroup.IsReduced, Packing.pack, List.isChain_map,
    List.isChain_iff_forall_rel_of_append_cons_cons] at hr
  rw [Packing.pack, List.isChain_map, List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b l r he hab
  have hs := hr he hab
  obtain ⟨ha, hb, hne⟩ := List.isChain_iff_forall_rel_of_append_cons_cons.mp
    (List.isChain_getLast_head_splitBy (runPacking A).rel w) he
  have hm : a ∈ w.splitBy (runPacking A).rel := by rw [he]; simp
  have hc : a.IsChain (· = ·) :=
    (List.isChain_of_mem_splitBy hm).imp fun _ _ h => of_decide_eq_true h
  have hl : a.getLast ha = a.headD (default, true) := by
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha
    simp only [List.headD_cons]
    exact (List.eq_replicate_iff.mp
      (List.isChain_eq_iff_eq_replicate.mp hc x (by simp))).2 _ (List.getLast_mem ha)
  have hh : b.head hb = b.headD (default, true) := by cases b <;> first | contradiction | rfl
  have eq : a.getLast ha = b.head hb := by
    rw [hl, hh]
    have hfst := congrArg Prod.fst hab
    exact Prod.ext hfst hs
  change decide (a.getLast ha = b.head hb) = false at hne
  simp [eq] at hne

omit [Inhabited A] in
private lemma piece_run {I : Type} (x : I → ℕ) {w : List (Piece A I)}
    (pos : ∀ p ∈ w, 0 < x p.2) {u : List (Piece A I)} (hu : u ∈ runs w) :
    ∃ k, 0 < k ∧ k = ((u.map Prod.snd).map x).sum ∧
      ∀ h : u ≠ [], u.flatMap (expand x) = List.replicate k (u.head h).1 ∧
        (u.getLast h).1 = (u.head h).1 := by
  obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hu)
  have hp : p ∈ w := by
    have hh : p ∈ (runs w).flatten := List.mem_flatten.mpr ⟨_, hu, .head _⟩
    simpa [runs] using hh
  have hc : (p :: t).IsChain fun a b => a.1 = b.1 :=
    (List.isChain_of_mem_splitBy hu).imp fun _ _ e => of_decide_eq_true e
  refine ⟨_, ?_, rfl, fun h => ⟨expand_eq x hc, ?_⟩⟩
  · simp only [List.map_cons, List.sum_cons]
    exact Nat.add_pos_left (pos p hp) _
  · have hm : ((p :: t).getLast h).1 ∈ (p :: t).map Prod.fst :=
      List.mem_map_of_mem (List.getLast_mem h)
    have chain : ((p :: t).map Prod.fst).IsChain (· = ·) := by
      rw [List.isChain_map]
      exact hc
    exact (List.eq_replicate_iff.mp
      (List.isChain_eq_iff_eq_replicate.mp chain p.1 (by simp))).2 _ hm

/-- If every piece has positive length, grouping the pieces by signed letter and summing
their parameters gives exactly the packing of the expanded word. -/
theorem packRuns_expand {I : Type} (x : I → ℕ) (w : List (Piece A I))
    (pos : ∀ p ∈ w, 0 < x p.2) :
    packRuns x w = (runPacking A).pack (w.flatMap (expand x)) := by
  let g (u : List (Piece A I)) := u.flatMap (expand x)
  have shape (u) (hu : u ∈ runs w) := piece_run x pos hu
  have split : (w.flatMap (expand x)).splitBy (runPacking A).rel = (runs w).map g := by
    apply List.splitBy_eq_iff.mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · change _ = (runs w).flatMap g
      have hflat : (runs w).flatten = w := List.flatten_splitBy _ _
      conv_lhs => rw [← hflat, List.flatten_eq_flatMap, List.flatMap_assoc]
      rfl
    · intro h
      obtain ⟨u, hu, hu'⟩ := List.mem_map.mp h
      obtain ⟨k, hk, _, he⟩ := shape u hu
      have he' := (he (List.ne_nil_of_mem_splitBy hu)).1
      rw [show g u = _ from he', List.replicate_eq_nil_iff] at hu'
      omega
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      obtain ⟨k, _, _, he⟩ := shape u hu
      rw [show g u = _ from (he (List.ne_nil_of_mem_splitBy hu)).1]
      exact List.isChain_replicate_of_rel _ (by simp [runPacking])
    · rw [List.isChain_map, List.isChain_iff_forall_rel_of_append_cons_cons]
      intro u v l r he
      have hu : u ∈ runs w := by rw [he]; simp
      have hv : v ∈ runs w := by rw [he]; simp
      obtain ⟨hn, hn', hne⟩ := List.isChain_iff_forall_rel_of_append_cons_cons.mp
        (List.isChain_getLast_head_splitBy _ w) he
      obtain ⟨k, hk, _, h⟩ := shape u hu
      obtain ⟨j, hj, _, h'⟩ := shape v hv
      rw [show g u = _ from (h hn).1, show g v = _ from (h' hn').1]
      refine ⟨by simp [hk.ne'], by simp [hj.ne'], ?_⟩
      rw [List.getLast_replicate, List.head_replicate]
      rw [(h hn).2] at hne
      exact hne
  rw [Packing.pack, split, List.map_map, packRuns, List.map_eq_flatMap]
  apply List.flatMap_congr
  intro u hu
  obtain ⟨k, hk, he, h⟩ := shape u hu
  have hn := List.ne_nil_of_mem_splitBy hu
  simp only [Function.comp_apply, show g u = _ from (h hn).1]
  change _ = [runTag _]
  rw [runTag_rep _ _ hk, he]
  cases u with
  | nil => contradiction
  | cons => rfl

end Runs

end MathlibExt.GroupTheory.WordCompression
