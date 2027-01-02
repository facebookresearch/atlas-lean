/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Pop
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Selecting disjoint signed pairs

An orientation chooses one sign of each atom to be on the left. A left letter followed
by a right one forms a pair. Flipping the orientations of the two distinct atoms of an
edge gives four assignments, exactly one of which selects that edge.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {A : Type}

/-- True when the letter has the sign chosen by the orientation. -/
def left (c : A → Bool) (a : A × Bool) : Bool := c a.1 == a.2

/-- Select a left letter followed by a right letter. -/
def select (c : A → Bool) (a b : A × Bool) : Bool := left c a && !left c b

/-- Number of related adjacencies in a list, with multiplicity. -/
def edges (r : A → A → Bool) (u : List A) :=
  (u.consecutivePairs.map fun ab => (r ab.1 ab.2).toNat).sum

/-- The recurrence for adjacent pairs is `List.sum_cons` on their indicator values. -/
private lemma edges_cons (r : A → A → Bool) (a b : A) (u : List A) :
    edges r (a :: b :: u) = (r a b).toNat + edges r (b :: u) := by
  rw [edges, edges]
  exact List.sum_cons

/-- Joining stretches keeps every old related adjacency. -/
theorem edges_append (r : A → A → Bool) (u v : List A) :
    edges r u + edges r v ≤ edges r (u ++ v) := by
  induction u with
  | nil => simp [edges, List.consecutivePairs]
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => exact Nat.le_refl 0
      | cons b v =>
        change 0 + edges r (b :: v) ≤ edges r (a :: b :: v)
        rw [edges_cons, Nat.zero_add]
        exact Nat.le_add_left _ _
    | cons b u =>
      rw [edges_cons, List.cons_append, List.cons_append, edges_cons, Nat.add_assoc]
      exact Nat.add_le_add_left ih _

private def toggle [DecidableEq A] (a : A) : Equiv.Perm (A → Bool) :=
  Function.Involutive.toPerm (fun c x => if x = a then !c x else c x) (by
    intro c
    funext x
    by_cases h : x = a <;> simp [h])

private lemma one_edge {F : Type} [Fintype F] [DecidableEq F] (i j : F) (h : i ≠ j)
    (b d : Bool) :
    (∑ c : F → Bool, 4 * (select c (i, b) (j, d)).toNat) = Fintype.card (F → Bool) := by
  let t (c : F → Bool) := (select c (i, b) (j, d)).toNat
  let e := (toggle i).trans (toggle j)
  have point (c) : t c + t (toggle i c) + t (toggle j c) + t (e c) = 1 := by
    have app (x : F) (f : F → Bool) (y : F) : toggle x f y = if y = x then !f y else f y := rfl
    simp only [t, select, left, e, Equiv.trans_apply, app,
      ite_eq_right h, ite_eq_right (Ne.symm h)]
    cases c i <;> cases c j <;> cases b <;> cases d <;> decide
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => point c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp (toggle i) t, Equiv.sum_comp (toggle j) t, e.sum_comp t] at s
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at s
  rw [← Finset.mul_sum]
  change 4 * ∑ c, t c = _
  omega

private lemma average (s : Finset A) [DecidableEq A] (w : Word A)
    (hd : w.IsChain fun a b => a.1 ≠ b.1) (hs : ∀ a ∈ w, a.1 ∈ s) :
    (∑ c : s → Bool, 4 * edges (select (fun a => if h : a ∈ s then c ⟨a, h⟩ else false)) w) =
      Fintype.card (s → Bool) * (w.length - 1) := by
  induction w with
  | nil => simp [edges, List.consecutivePairs]
  | cons a w ih =>
    cases w with
    | nil => simp [edges, List.consecutivePairs]
    | cons b w =>
      have ha := hs a (by simp)
      have hb := hs b (by simp)
      obtain ⟨hne, ht⟩ := List.isChain_cons_cons.mp hd
      have hp := one_edge (⟨a.1, ha⟩ : s) ⟨b.1, hb⟩ (fun h => hne (congrArg Subtype.val h))
        a.2 b.2
      specialize ih ht (fun x hx => hs x (.tail _ hx))
      simp only [edges_cons, Nat.mul_add, Finset.sum_add_distrib, ih]
      simp only [select, left, dite_eq_left ha, dite_eq_left hb] at hp ⊢
      rw [hp]
      simp [Nat.mul_add, Nat.add_comm]

/-- Among a finite list of stretches in which adjacent letters always have different
unsigned atoms, some orientation selects at least a quarter of the total length minus
the number of stretches, with the subtraction performed before dividing by four.
The alphabet can be infinite. -/
theorem choosePairs (ws : List (Word A))
    (hd : ∀ w ∈ ws, w.IsChain fun a b => a.1 ≠ b.1) :
    ∃ c : A → Bool, ws.flatten.length ≤ 4 * (ws.map (edges (select c))).sum + ws.length := by
  classical
  let s := (ws.flatten.map Prod.fst).toFinset
  let ext (c : s → Bool) (a : A) := if h : a ∈ s then c ⟨a, h⟩ else false
  have aux (us : List (Word A)) (hu : ∀ w ∈ us, w ∈ ws) :
      (∑ _c : s → Bool, us.flatten.length) ≤
        ∑ c : s → Bool, (4 * (us.map (edges (select (ext c)))).sum + us.length) := by
    induction us with
    | nil => simp
    | cons w us ih =>
      have hw := hu w (.head _)
      have hs (a) (ha : a ∈ w) : a.1 ∈ s :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, List.mem_flatten.mpr ⟨w, hw, ha⟩, rfl⟩)
      have av := average s w (hd w hw) hs
      specialize ih (fun u h => hu u (.tail _ h))
      simp only [List.flatten_cons, List.length_append, List.length_cons, List.map_cons,
        List.sum_cons, Nat.mul_add, Finset.sum_add_distrib] at ih ⊢
      change (∑ _c : s → Bool, w.length) + _ ≤
        ((∑ c : s → Bool, 4 * edges (select (ext c)) w) + _) + _
      unfold ext at *
      rw [av]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at ih ⊢
      have hle := Nat.mul_le_mul_left (Fintype.card (s → Bool))
        (show w.length ≤ w.length - 1 + 1 by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
  obtain ⟨c, _, h⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (aux ws fun _ h => h)
  exact ⟨ext c, h⟩

private lemma split_prepend (r : A → A → Bool) (a b : A) (w : List A) (hab : r a b = true) :
    ((a :: b :: w).splitBy r).length = ((b :: w).splitBy r).length := by
  obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil
    (List.splitBy_ne_nil.mpr (List.cons_ne_nil b w) : (b :: w).splitBy r ≠ [])
  obtain ⟨hw, ne, inside, outside⟩ := List.splitBy_eq_iff.mp hu
  obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil
    (show u ≠ [] by rintro rfl; exact ne (.head _))
  simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  have h : (a :: b :: (v ++ us.flatten)).splitBy r = (a :: b :: v) :: us := by
    apply List.splitBy_eq_iff.mpr
    refine ⟨by simp, by simpa using ne, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact List.isChain_cons_cons.mpr ⟨hab, inside _ (.head _)⟩
      · exact inside _ (.tail _ hmem)
    · cases us with
      | nil => simp
      | cons t us =>
        obtain ⟨⟨_, ht, h⟩, tail⟩ := List.isChain_cons_cons.mp outside
        exact List.isChain_cons_cons.mpr ⟨⟨List.cons_ne_nil _ _, ht, h⟩, tail⟩
  rw [h, hu]
  rfl

/-- The number of chunks plus the number of related adjacencies is the original length. -/
theorem split_count (r : A → A → Bool) (w : List A) :
    (w.splitBy r).length + edges r w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      rw [edges_cons]
      cases hab : r a b with
      | true =>
        rw [split_prepend r a b w hab]
        change _ + (1 + _) = (b :: w).length + 1
        omega
      | false =>
        have h : ([a] ++ (b :: w)).splitBy r = [a].splitBy r ++ (b :: w).splitBy r :=
          List.splitBy_append (by simp [hab])
        rw [show a :: b :: w = [a] ++ b :: w from rfl, h, List.length_append]
        change 1 + _ + (0 + _) = (b :: w).length + 1
        omega

/-- A chain of left-to-right steps contains at most two letters. -/
theorem pair_length (c : A → Bool) {w : Word A}
    (h : w.IsChain fun a b => select c a b = true) : w.length ≤ 2 := by
  match w with
  | [] | [_] | [_, _] => simp
  | a :: b :: d :: u =>
    simp only [List.isChain_cons_cons, select, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact (Bool.false_ne_true (h.1.2.symm.trans h.2.1.1)).elim

variable {V W : Type}

/-- Store the orientation with smaller key as the unsigned tag, breaking ties in favor
of the input word. -/
def pairTag (key : Word A → ℕ) (w : Word A) : Word A × Bool :=
  if key w ≤ key (FreeGroup.invRev w) then (w, true) else (FreeGroup.invRev w, false)

/-- Split at every unselected boundary and tag the resulting singletons and pairs. -/
def packPairs (key : Word A → ℕ) (c : A → Bool) (w : Word A) : Word (Word A) :=
  (w.splitBy (select c)).map (pairTag key)

/-- Decode a signed tag, sending tags longer than two letters to the empty word. -/
def decodePair (p : Word A × Bool) : Word A :=
  if p.1.length ≤ 2 then (if p.2 then p.1 else FreeGroup.invRev p.1) else []

/-- Weight of the decoded positive tag, including weight zero for tags longer than two. -/
def pairWeight [AddCommMonoid W] (wt : A → W) (a : Word A) :=
  weight wt (decodePair (a, true))

/-- A tag made from at most two letters decodes to the input word. -/
lemma decodeTag (key : Word A → ℕ) (w : Word A) (h : w.length ≤ 2) :
    decodePair (pairTag key w) = w := by
  unfold pairTag
  split <;> simp [decodePair, h, FreeGroup.invRev_invRev]

/-- Decoding a packed word recovers the input for any key and orientation. -/
theorem decode_pairs (key : Word A → ℕ) (c : A → Bool) (w : Word A) :
    (packPairs key c w).flatMap decodePair = w := by
  rw [packPairs, List.flatMap_map]
  calc
    _ = (w.splitBy (select c)).flatMap id := by
      apply List.flatMap_congr
      intro u hu
      exact decodeTag key u (pair_length c (List.isChain_of_mem_splitBy hu))
    _ = _ := by simp

/-- Flipping the sign of a pair tag gives the inverse reversal of its decoding. -/
lemma decodePair_neg (w : Word A × Bool) :
    decodePair (w.1, !w.2) = FreeGroup.invRev (decodePair w) := by
  obtain ⟨w, b⟩ := w
  by_cases h : w.length ≤ 2
  · cases b <;> simp [decodePair, h, FreeGroup.invRev_invRev]
  · simp [decodePair, h, FreeGroup.invRev]

/-- The explicit stretches after popping for a pair step use unit multiplicities. -/
def pairStretch (key : Word A → ℕ) (c : A → Bool) (w : List (Piece A (Index V))) :=
  packPairs key c (w.map Prod.fst)

/-- Decoding the evaluation of a side after exposing unit ends and packing pairs gives
the original side evaluated at the decoded middles with their ends restored. -/
theorem unpair_side (key : Word A → ℕ) (c : A → Bool) (p : Ends A V)
    (z : V → Word (Word A)) (s : Side (A × Bool) V) :
    (interpret id z (mapSide (pairStretch key c) (p.pop s))).flatMap decodePair =
      interpret id (p.wrap (fun _ => 1) (fun v => (z v).flatMap decodePair)) s := by
  rw [interpret_mapSide, ← p.interpret_pop _ rfl]
  unfold interpret
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  rintro (w | ⟨v, b⟩) _
  · simp only [Sum.elim_inl, pairStretch, decode_pairs]
    rw [List.map_eq_flatMap]
    rfl
  · cases b
    · exact invRev_subst decodePair decodePair_neg (z v)
    · rfl

/-- For unit ends, any assignment of words of length at most `k` with the required middle
weights lifts to one of length at most `2 * k + 2` with the restored weights. Every literal
equality of packed sides carries back. The weight monoid is commutative. -/
theorem restorePairs [AddCommMonoid W] (wt : A → W)
    (key : Word A → ℕ) (c : A → Bool) (p : Ends A V) (mid : V → Word A)
    (z : V → Word (Word A)) {k : ℕ} (hz : ∀ v, (z v).length ≤ k)
    (hw : ∀ v, weight (pairWeight wt) (z v) = weight wt (mid v)) :
    ∃ y : V → Word A, (∀ v, (y v).length ≤ 2 * k + 2) ∧
      (∀ v, weight wt (y v) = weight wt (p.wrap (fun _ => 1) mid v)) ∧
      ∀ s t, interpret id z (mapSide (pairStretch key c) (p.pop s)) =
        interpret id z (mapSide (pairStretch key c) (p.pop t)) →
        interpret id y s = interpret id y t := by
  let z' (v) := (z v).flatMap decodePair
  refine ⟨p.wrap (fun _ => 1) z', fun v => ?_, ?_, ?_⟩
  · have hd (a : Word A × Bool) : (decodePair a).length ≤ 2 := by
      obtain ⟨w, b⟩ := a
      by_cases h : w.length ≤ 2 <;> cases b <;> simp [decodePair, h, FreeGroup.invRev]
    refine (p.length_wrap _ z' (k := 1) (fun _ => le_rfl) v).trans (Nat.add_le_add_right ?_ _)
    exact (length_subst _ hd _).trans (Nat.mul_le_mul_left _ (hz v))
  · apply p.weight_wrap wt (fun _ _ => rfl)
    intro v
    refine (weight_flatMap wt (pairWeight wt) decodePair ?_ (z v)).trans (hw v)
    rintro ⟨a, b⟩
    cases b
    · exact (congrArg (weight wt) (decodePair_neg (a, true))).trans (weight_invRev wt _)
    · rfl
  · intro s t he
    rw [← unpair_side key c p z s, ← unpair_side key c p z t, he]

end MathlibExt.GroupTheory.WordCompression
