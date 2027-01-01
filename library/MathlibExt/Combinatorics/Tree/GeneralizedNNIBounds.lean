/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Tree.GeneralizedNNI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Split distance and generalized nearest-neighbor interchanges on node-labeled trees -/

namespace SimpleGraph.NodeLabeledTree

open Finset
open scoped symmDiff

section Cuts

variable {L : Type*} [Fintype L]

private noncomputable def side (T : Tree L) (a b : L) :=
  Finset.univ.filter (fun x ↦ T.val.dist x a < T.val.dist x b)

private noncomputable def other (A : Finset L) : Finset L := by
  classical exact Aᶜ

private noncomputable def pack (A : Finset L) : Sym2 (Finset L) := by
  classical exact s(A, Aᶜ)

-- An edge determines the unordered partition precisely by being its only crossing edge.
private def Only (G : SimpleGraph L) (A : Finset L) (e : Sym2 L) :=
  ∀ ⦃x y⦄, G.Adj x y → ((x ∈ A ↔ y ∈ A) ↔ s(x, y) ≠ e)

private lemma mem_side (T : Tree L) (a b x : L) :
    x ∈ side T a b ↔ T.val.dist x a < T.val.dist x b := by simp [side]

private lemma side_compl (T : Tree L) {a b : L} (h : T.val.Adj a b) :
    side T b a = other (side T a b) := by
  classical
  ext x
  simp only [other, Finset.mem_compl, mem_side]
  rcases T.2.dist_eq_dist_add_one_of_adj x h with h | h <;> omega

private lemma edge_pack (T : Tree L) {a b : L} (h : T.val.Adj a b) :
    edgeSplit T s(a, b) = pack (side T a b) := by
  classical
  change s(side T a b, side T b a) = s(side T a b, other (side T a b)); rw [side_compl T h]

private lemma reaches_nearer (T : Tree L) {x a b : L} (h : x ∈ side T a b) :
    (T.val.deleteEdges {s(a, b)}).Reachable x a := by
  classical
  obtain ⟨p, hp⟩ := T.2.connected.exists_walk_length_eq_dist x a
  refine ⟨p.toDeleteEdges _ (fun e he eq ↦ ?_)⟩
  change e = s(a, b) at eq; subst e
  have hb := p.snd_mem_support_of_mem_edges he
  have le := (T.val.dist_le (p.takeUntil b hb)).trans (p.length_takeUntil_le_length hb)
  exact ((mem_side ..).mp h).not_ge (hp ▸ le)

private lemma nearer_iff (T : Tree L) {x a b : L} (h : T.val.Adj a b) :
    x ∈ side T a b ↔ (T.val.deleteEdges {s(a, b)}).Reachable x a := by
  classical
  refine ⟨reaches_nearer T, fun p ↦ ?_⟩
  by_contra hn
  have q := reaches_nearer T (a := b) (b := a) (x := x) (by
    rw [side_compl T h]; exact Finset.mem_compl.mpr hn)
  rw [Sym2.eq_swap (a := b) (b := a)] at q
  exact (isBridge_iff.mp ((isAcyclic_iff_forall_isBridge.mp T.2.isAcyclic) h)) (p.symm.trans q)

private lemma side_left (T : Tree L) {a b : L} (h : T.val.Adj a b) : a ∈ side T a b :=
  (nearer_iff T h).mpr (Reachable.refl _)

private lemma side_right (T : Tree L) {a b : L} (h : T.val.Adj a b) : b ∉ side T a b := by
  classical
  have H := side_left T h.symm; rw [side_compl T h] at H; exact Finset.mem_compl.mp H

private lemma side_only (T : Tree L) {a b : L} (h : T.val.Adj a b) :
    Only T.val (side T a b) s(a, b) := by
  intro x y hxy
  by_cases eq : s(x, y) = s(a, b)
  · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [side_left T h, side_right T h, Sym2.eq_swap]
  · have adj : (T.val.deleteEdges {s(a, b)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, eq⟩
    have link := adj.reachable
    simp only [nearer_iff T h, ne_eq, eq, not_false_eq_true, iff_true]
    exact ⟨link.symm.trans, link.trans⟩

private lemma pack_eq {A B : Finset L} (h : ∀ x y : L, (x ∈ A ↔ y ∈ A) ↔ (x ∈ B ↔ y ∈ B)) :
    pack A = pack B := by
  classical
  by_cases ex : ∃ x, x ∈ A
  · obtain ⟨x, hx⟩ := ex; by_cases hy : x ∈ B
    · have e : A = B := by ext y; simpa [hx, hy] using h x y
      rw [e]
    · have e : B = Aᶜ := by
        ext y; have := h x y; simp [hx, hy] at this; simp only [Finset.mem_compl]; tauto
      simp [pack, e, Sym2.eq_swap]
  · have ha : A = ∅ := by ext x; simpa using not_exists.mp ex x
    by_cases eb : ∃ y, y ∈ B
    · obtain ⟨y, hy⟩ := eb
      have eu : B = univ := by ext x; have := h x y; simp [ha, hy] at this; simpa using this
      simp [pack, ha, eu, Sym2.eq_swap]
    · have he : B = ∅ := by ext x; simpa using not_exists.mp eb x
      rw [ha, he]

private lemma pack_same {A B : Finset L} (e : pack A = pack B) (x y : L) :
    (x ∈ A ↔ y ∈ A) ↔ (x ∈ B ↔ y ∈ B) := by
  classical
  change s(A, Aᶜ) = s(B, Bᶜ) at e
  rcases Sym2.eq_iff.mp e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp; tauto

private lemma only_pack {G : SimpleGraph L} (hc : G.Connected) {A B : Finset L} {e : Sym2 L}
    (hA : Only G A e) (hB : Only G B e) : pack A = pack B := by
  apply pack_eq; intro x y; obtain ⟨p⟩ := hc.preconnected x y
  induction p with
  | nil => simp
  | cons h p ih => have H := (hA h).trans (hB h).symm; tauto

private lemma pack_of_only (T : Tree L) {A : Finset L} {a b : L} (h : T.val.Adj a b)
    (hc : Only T.val A s(a, b)) : pack A = edgeSplit T s(a, b) := by
  rw [edge_pack T h]
  exact only_pack T.2.connected hc (side_only T h)

private lemma pivot_mem (T : Tree L) {a b : L} (h : T.val.Adj a b) :
    edgeSplit T s(a, b) ∈ splits T :=
  (mem_splits_iff ..).mpr ⟨_, h, rfl⟩

private lemma edge_injective (T : Tree L) : Set.InjOn (edgeSplit T) T.val.edgeSet := by
  intro e he f hf eq; induction e using Sym2.inductionOn with | _ a b =>
  induction f using Sym2.inductionOn with | _ u v =>
  have hab : T.val.Adj a b := he; have huv : T.val.Adj u v := hf
  rw [edge_pack T hab, edge_pack T huv] at eq
  by_contra ne
  have H := (side_only T huv hab).mpr ne
  have := (pack_same eq a b).mpr H
  exact side_right T hab (this.mp (side_left T hab))

private lemma size_splits (T : Tree L) : (splits T).card + 1 = Fintype.card L := by
  classical
  rw [splits, Finset.card_image_of_injOn]
  · exact T.2.card_edgeFinset
  · simpa only [coe_edgeFinset] using edge_injective T

/-! ### The action of one interchange on edge splits -/

section Flips
variable [DecidableEq L]

omit [Fintype L]

private def flipEdge (a b : L) (m : L → Bool) : Sym2 L → Sym2 L :=
  Sym2.lift ⟨fun x y ↦ if m x || m y then s(Equiv.swap a b x, Equiv.swap a b y) else s(x, y), by
    intro x y; dsimp only; rw [Bool.or_comm (m x)]; split_ifs <;> exact Sym2.eq_swap⟩

private lemma flip_pair (a b : L) (m : L → Bool) (x y : L) : flipEdge a b m s(x, y) =
    if m x || m y then s(Equiv.swap a b x, Equiv.swap a b y) else s(x, y) := rfl

private lemma mark_swap {a b : L} {m : L → Bool} (h : m a = false) (h' : m b = false) (x : L) :
    m (Equiv.swap a b x) = m x := by
  by_cases hx : x = a; · subst x; simp [h, h']
  by_cases hx' : x = b; · subst x; simp [h, h']
  rw [Equiv.swap_apply_of_ne_of_ne hx hx']

private lemma flip_inv {a b : L} {m : L → Bool} (ha : m a = false) (hb : m b = false) (e : Sym2 L) :
    flipEdge a b m (flipEdge a b m e) = e := by
  induction e using Sym2.inductionOn with | _ x y =>
  simp only [flip_pair]; split_ifs with h
  · simp only [flip_pair, mark_swap ha hb, h, ite_true, Equiv.swap_apply_self]
  · simp [flip_pair, h]

private lemma flip_witness {G H : SimpleGraph L} {a b : L} (h : InterchangesAt G H a b) :
    ∃ m : L → Bool, m a = false ∧ m b = false ∧ ∀ x y,
      H.Adj x y ↔ flipEdge a b m s(x, y) ∈ G.edgeSet := by
  classical
  let m (x : L) := decide (x ≠ a ∧ x ≠ b ∧ ¬ (G.Adj a x ↔ H.Adj a x))
  have ma : m a = false := by simp [m]
  have mb : m b = false := by simp [m]
  have ends (x : L) : (H.Adj a x ↔ flipEdge a b m s(a, x) ∈ G.edgeSet) ∧
      (H.Adj b x ↔ flipEdge a b m s(b, x) ∈ G.edgeSet) := by
    by_cases xa : x = a
    · subst x; simp [flip_pair, ma, mb, h.pivot.symm, h.pivot'.symm]
    by_cases xb : x = b
    · subst x; simp [flip_pair, ma, mb, h.pivot, h.pivot']
    have hx := h.branches x xa xb
    by_cases same : G.Adj a x ↔ H.Adj a x
    · have hB : G.Adj b x ↔ H.Adj b x := by rcases hx with u | u <;> tauto
      simp [flip_pair, m, xa, xb, same, hB]
    · obtain e | e := hx
      · exact (same e.1).elim
      · have mx : m x = true := by simp [m, xa, xb, same]
        simp [flip_pair, ma, mb, mx, Equiv.swap_apply_of_ne_of_ne xa xb, e.1, e.2]
  refine ⟨m, ma, mb, fun x y ↦ ?_⟩
  by_cases xa : x = a; · subst x; exact (ends y).1
  by_cases xb : x = b; · subst x; exact (ends y).2
  by_cases ya : y = a; · subst y; rw [Sym2.eq_swap, adj_comm]; exact (ends x).1
  by_cases yb : y = b; · subst y; rw [Sym2.eq_swap, adj_comm]; exact (ends x).2
  simp only [flip_pair, Equiv.swap_apply_of_ne_of_ne xa xb,
    Equiv.swap_apply_of_ne_of_ne ya yb, ite_self]
  exact (h.outside x xa xb y ya yb).symm

end Flips

-- A nonpivot split puts the two pivot labels on the same side. Swapping those labels
-- on selected edges therefore preserves the split, even if its inducing edge changes.
private lemma survives {S T : Tree L} {a b : L} (h : InterchangesAt S.val T.val a b)
    {p : Sym2 (Finset L)} (hp : p ∈ splits S) (ne : p ≠ edgeSplit S s(a, b)) : p ∈ splits T := by
  classical
  obtain ⟨e, he, rfl⟩ := (mem_splits_iff ..).mp hp
  induction e using Sym2.inductionOn with | _ u v =>
  have huv : S.val.Adj u v := he
  let A := side S u v
  have onlyA : Only S.val A s(u, v) := side_only S huv
  have same : a ∈ A ↔ b ∈ A := (onlyA h.pivot).mpr (fun eq ↦ ne (congrArg (edgeSplit S) eq.symm))
  have sw (x : L) : Equiv.swap a b x ∈ A ↔ x ∈ A := by
    by_cases xa : x = a; · subst x; simpa using same.symm
    by_cases xb : x = b; · subst x; simpa using same
    rw [Equiv.swap_apply_of_ne_of_ne xa xb]
  obtain ⟨m, ma, mb, hm⟩ := flip_witness h
  let e' := flipEdge a b m s(u, v)
  have mem : e' ∈ T.val.edgeSet := by
    have all (z : Sym2 L) : z ∈ T.val.edgeSet ↔ flipEdge a b m z ∈ S.val.edgeSet := by
      induction z using Sym2.inductionOn with | _ x y => exact hm x y
    apply (all _).mpr; rw [flip_inv ma mb]; exact he
  have oa : Only T.val A e' := by
    intro x y adj; have link := (hm x y).mp adj
    have mod : flipEdge a b m s(x, y) ≠ s(u, v) ↔ s(x, y) ≠ e' := by
      constructor
      · intro h eq; apply h; rw [eq, flip_inv ma mb]
      · intro h eq; apply h; exact (flip_inv ma mb _).symm.trans (congrArg (flipEdge a b m) eq)
    rw [← mod]; simp only [flip_pair] at link ⊢; split_ifs at link ⊢ with hm'
    · simpa only [sw] using onlyA (show S.val.Adj (Equiv.swap a b x) (Equiv.swap a b y) from link)
    · exact onlyA (show S.val.Adj x y from link)
  have pack' (z : Sym2 L) (hz : z ∈ T.val.edgeSet) (o : Only T.val A z) :
      pack A = edgeSplit T z := by
    induction z using Sym2.inductionOn with | _ x y => exact pack_of_only T hz o
  rw [edge_pack S huv]; exact (mem_splits_iff ..).mpr ⟨e', mem, (pack' e' mem oa).symm⟩

/-! ### Moving all branches away from one end of a pivot -/

private def flipped [DecidableEq L] (S : Tree L) (a b : L) (m : L → Bool) : SimpleGraph L where
  Adj x y := flipEdge a b m s(x, y) ∈ S.val.edgeSet
  symm := ⟨fun x y h ↦ by rwa [Sym2.eq_swap (a := y) (b := x)]⟩
  loopless := ⟨fun x ↦ by rw [flip_pair]; split_ifs <;> exact S.val.loopless.irrefl _⟩

omit [Fintype L] in
private lemma flip_moves [DecidableEq L] (S : Tree L) {a b : L}
    (hab : S.val.Adj a b) {m : L → Bool}
    (ma : m a = false) (mb : m b = false) : InterchangesAt S.val (flipped S a b m) a b := by
  have adj (x y) : (flipped S a b m).Adj x y ↔ (if m x || m y then
      S.val.Adj (Equiv.swap a b x) (Equiv.swap a b y) else S.val.Adj x y) := by
    change flipEdge a b m s(x, y) ∈ _ ↔ _; rw [flip_pair]; split_ifs <;> rfl
  refine ⟨hab, (adj a b).mpr (by simpa [ma, mb] using hab), ?_, ?_⟩
  · intro x xa xb y ya yb; rw [adj]
    simp [Equiv.swap_apply_of_ne_of_ne xa xb, Equiv.swap_apply_of_ne_of_ne ya yb]
  · intro x xa xb; cases mx : m x <;> simp [adj, ma, mb, mx, Equiv.swap_apply_of_ne_of_ne xa xb]

omit [Fintype L] in
private lemma connected_move {G H : SimpleGraph L} {a b : L} (mv : InterchangesAt G H a b)
    (hc : G.Connected) : H.Connected := by
  let := hc.nonempty
  have ends (p q : L) (hpq : H.Adj p q) {x : L} (h : H.Adj p x ∨ H.Adj q x) : H.Reachable p x :=
    h.elim (·.reachable) (fun h ↦ hpq.reachable.trans h.reachable)
  have left (x : L) (h : G.Adj a x) : H.Reachable a x := by
    by_cases xa : x = a; · subst x; exact .refl _
    by_cases xb : x = b; · subst x; exact mv.pivot'.reachable
    apply ends a b mv.pivot'; exact (mv.branches x xa xb).elim
      (fun e ↦ Or.inl (e.1.mp h)) (fun e ↦ Or.inr (e.1.mp h))
  have right (x : L) (h : G.Adj b x) : H.Reachable b x := by
    by_cases xb : x = b; · subst x; exact .refl _
    by_cases xa : x = a; · subst x; exact mv.pivot'.symm.reachable
    apply ends b a mv.pivot'.symm; exact (mv.branches x xa xb).elim
      (fun e ↦ Or.inl (e.2.mp h)) (fun e ↦ Or.inr (e.2.mp h))
  have step (x y : L) (h : G.Adj x y) : H.Reachable x y := by
    by_cases xa : x = a; · subst x; exact left _ h
    by_cases xb : x = b; · subst x; exact right _ h
    by_cases ya : y = a; · subst y; exact (left _ h.symm).symm
    by_cases yb : y = b; · subst y; exact (right _ h.symm).symm
    exact ((mv.outside _ xa xb _ ya yb).mp h).reachable
  refine ⟨fun x y ↦ ?_⟩; obtain ⟨p⟩ := hc.preconnected x y
  induction p with | nil => exact .refl _ | cons h _ ih => exact (step _ _ h).trans ih

omit [Fintype L] in
private lemma flipped_tree [Finite L] [DecidableEq L] (S : Tree L) {a b : L}
    (hab : S.val.Adj a b) {m : L → Bool}
    (ma : m a = false) (mb : m b = false) : (flipped S a b m).IsTree := by
  classical
  let H := flipped S a b m
  have hc := connected_move (flip_moves S hab ma mb) S.2.connected
  apply isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm _ hc.card_vert_le_card_edgeSet_add_one⟩
  have inc : ∀ e ∈ H.edgeSet, flipEdge a b m e ∈ S.val.edgeSet := by
    intro e; induction e using Sym2.inductionOn with | _ x y => exact id
  have inj : Function.Injective (flipEdge a b m) :=
    (show Function.Involutive (flipEdge a b m) from flip_inv ma mb).injective
  have card := Nat.card_le_card_of_injective (fun e : H.edgeSet ↦ (⟨_, inc _ e.2⟩ : S.val.edgeSet))
    (fun e f eq ↦ Subtype.ext (inj (congrArg Subtype.val eq)))
  change Nat.card H.edgeSet + 1 ≤ Nat.card L
  exact (Nat.add_le_add_right card 1).trans_eq (isTree_iff_connected_and_card.mp S.2).2

omit [Fintype L] in
private lemma trans_move {G H K : SimpleGraph L} {a b : L} (h : InterchangesAt G H a b)
    (k : InterchangesAt H K a b) : InterchangesAt G K a b := by
  refine ⟨h.pivot, k.pivot', fun x hx hx' y hy hy' ↦
    (h.outside x hx hx' y hy hy').trans (k.outside x hx hx' y hy hy'), ?_⟩
  intro x hx hx'
  rcases h.branches x hx hx' with h | h <;> rcases k.branches x hx hx' with k | k <;> tauto

omit [Fintype L] in
private lemma pivot_not_triangle [Finite L] (S : Tree L) {a b x : L} (hab : S.val.Adj a b)
    (xa : x ≠ a) (xb : x ≠ b) (hx : S.val.Adj a x) : ¬S.val.Adj b x := by
  let := Fintype.ofFinite L
  intro hy
  have l := (side_only S hab hx).mpr (by simp [xb, xa, hab.ne])
  have r := (side_only S hab hy).mpr (by simp [xb, xa, hab.ne.symm])
  exact side_right S hab (r.mpr (l.mp (side_left S hab)))

omit [Fintype L] in
private lemma make_leaf [Finite L] (S : Tree L) {a b : L} (hab : S.val.Adj a b) :
    ∃ T : Tree L, InterchangesAt S.val T.val a b ∧ ∀ x, T.val.Adj a x ↔ x = b := by
  classical
  let m (x : L) := decide (x ≠ a ∧ x ≠ b ∧ S.val.Adj a x)
  have ma : m a = false := by simp [m]
  have mb : m b = false := by simp [m]
  let T : Tree L := ⟨flipped S a b m, flipped_tree S hab ma mb⟩
  have move := flip_moves S hab ma mb
  refine ⟨T, move, fun x ↦ ?_⟩
  by_cases xb : x = b; · subst x; exact ⟨fun _ ↦ rfl, fun _ ↦ move.pivot'⟩
  by_cases xa : x = a; · subst x; simp [hab.ne]
  change flipEdge a b m s(a, x) ∈ S.val.edgeSet ↔ x = b
  by_cases adj : S.val.Adj a x
  · have not := pivot_not_triangle S hab xa xb adj
    simp [flip_pair, m, xa, xb, adj, Equiv.swap_apply_of_ne_of_ne xa xb, not]
  · simp [flip_pair, m, xa, xb, adj]

private lemma leaf_pack (S : Tree L) {a b : L} (h : ∀ x, S.val.Adj a x ↔ x = b) :
    pack {a} = edgeSplit S s(a, b) := by
  classical
  have adj := (h b).mpr rfl
  apply pack_of_only S adj; intro x y xy
  by_cases xa : x = a
  · subst x; have e := (h y).mp xy; subst b; simp [xy.ne.symm]
  by_cases ya : y = a
  · subst y; have e := (h x).mp xy.symm; subst b; simp [xa, Sym2.eq_swap]
  simp [xa, ya]

private lemma crossing_pivot (T : Tree L) {x y : L} (xy : T.val.Adj x y) {A : Finset L}
    (mem : pack A ∈ splits T) (cross : ¬(x ∈ A ↔ y ∈ A)) : pack A = edgeSplit T s(x, y) := by
  obtain ⟨e, he, eq⟩ := (mem_splits_iff ..).mp mem
  induction e using Sym2.inductionOn with | _ u v =>
  have huv : T.val.Adj u v := he
  have h := pack_same ((edge_pack T huv).symm.trans eq) x y
  have same := side_only T huv xy
  have ee : s(x, y) = s(u, v) := by by_contra neq; exact cross (h.mp (same.mpr neq))
  rw [ee, eq]

private lemma toward (T : Tree L) {a b : L} (ne : a ≠ b) :
    ∃ x, T.val.Adj a x ∧ b ∉ side T a x := by
  obtain ⟨p, hp⟩ := T.2.connected.exists_walk_length_eq_dist a b
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ x _ adj p =>
    refine ⟨x, adj, ?_⟩
    rw [mem_side, @SimpleGraph.dist_comm _ T.val b a, @SimpleGraph.dist_comm _ T.val b x]
    have le := T.val.dist_le p; rw [Walk.length_cons] at hp; omega

private lemma same_tree {S T : Tree L} (eq : splits S = splits T) : S = T := by
  have sub (U V : Tree L) (hEq : splits U = splits V) {a b : L} (h : U.val.Adj a b) :
      V.val.Adj a b := by
    obtain ⟨x, ax, bx⟩ := toward V h.ne
    obtain ⟨y, by', ay⟩ := toward V h.ne.symm
    have identify {u v : L} (e : V.val.Adj u v) (sep : ¬(a ∈ side V u v ↔ b ∈ side V u v)) :
        edgeSplit V s(u, v) = edgeSplit U s(a, b) := by
      rw [edge_pack V e]; apply crossing_pivot U h _ sep
      rw [hEq, ← edge_pack V e]; exact pivot_mem V e
    have ex := identify ax (fun z ↦ bx (z.mp (side_left V ax)))
    have ey := identify by' (fun z ↦ ay (z.mpr (side_left V by')))
    have ee := edge_injective V
      (show s(a, x) ∈ V.val.edgeSet from ax) (show s(b, y) ∈ V.val.edgeSet from by')
      (ex.trans ey.symm)
    rcases Sym2.eq_iff.mp ee with ⟨ab, _⟩ | ⟨_, xb⟩
    · exact (h.ne ab).elim
    · exact xb ▸ ax
  apply Subtype.ext; exact le_antisymm (fun _ _ ↦ sub S T eq) (fun _ _ ↦ sub T S eq.symm)

end Cuts

/-! ### Comparing distances -/

variable {L : Type*} [Fintype L]

private noncomputable def common (S T : Tree L) := by
  classical exact splits S ∩ splits T

private lemma split_balance (S T : Tree L) :
    rfDist S T + 2 * (common S T).card + 2 = 2 * Fintype.card L := by
  classical
  let A := splits S
  let B := splits T
  unfold rfDist common
  change (A ∆ B).card + 2 * (A ∩ B).card + 2 = _
  have dj : Disjoint (A \ B) (B \ A) := by
    apply Finset.disjoint_left.mpr; intro x h k
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  rw [symmDiff_def, Finset.card_union_of_disjoint dj]
  have h := card_sdiff_add_card_inter A B
  have h' := card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h'
  have s : A.card + 1 = _ := size_splits S; have t : B.card + 1 = _ := size_splits T; omega

private lemma rf_triangle (S T U : Tree L) : rfDist S U ≤ rfDist S T + rfDist T U := by
  classical
  exact (card_le_card (symmDiff_triangle (splits S) (splits T) (splits U))).trans (card_union_le ..)

private lemma step_bound {S T : Tree L} (h : (interchangeGraph L).Adj S T) : rfDist S T ≤ 2 := by
  classical
  obtain ⟨_, a, b, h⟩ := h
  have one (U V : Tree L) (mv : InterchangesAt U.val V.val a b) :
        (splits U \ splits V).card ≤ 1 := by
    have sub : splits U \ splits V ⊆ {edgeSplit U s(a, b)} := by
      intro p hp; apply Finset.mem_singleton.mpr; by_contra ne
      exact (Finset.mem_sdiff.mp hp).2 (survives mv (Finset.mem_sdiff.mp hp).1 ne)
    simpa using card_le_card sub
  have lhs := one S T h; have rhs := one T S h.symm
  unfold rfDist; rw [symmDiff_def]; exact (card_union_le ..).trans (by omega)

private lemma rf_walk {S T : Tree L} (p : (interchangeGraph L).Walk S T) :
    rfDist S T ≤ 2 * p.length := by
  induction p with
  | nil => simp [rfDist]
  | @cons S U T adj p ih =>
    have := rf_triangle S U T; have := step_bound adj; rw [Walk.length_cons]; omega

-- Start from an edge of the first tree whose split is absent from the second tree. The first
-- edge toward its opposite endpoint in the second tree separates the same two labels, so its
-- split is absent from the first tree.
private lemma separate_pivots {S T : Tree L} (hne : S ≠ T) :
    ∃ a b c, S.val.Adj a b ∧ T.val.Adj a c ∧ edgeSplit S s(a, b) ∉ splits T ∧
      edgeSplit T s(a, c) ∉ splits S := by
  classical
  have miss : ¬ splits S ⊆ splits T := by
    intro sub; apply hne; apply same_tree; apply eq_of_subset_of_card_le sub
    have := size_splits S; have := size_splits T; omega
  obtain ⟨p, ps, pt⟩ := Finset.not_subset.mp miss
  obtain ⟨e, he, rfl⟩ := (mem_splits_iff ..).mp ps
  induction e using Sym2.inductionOn with | _ a b =>
  have hab : S.val.Adj a b := he
  obtain ⟨c, ac, bc⟩ := toward T hab.ne
  refine ⟨a, b, c, hab, ac, pt, ?_⟩
  rw [edge_pack T ac]; intro hp
  have eq := crossing_pivot S hab hp (fun z ↦ bc (z.mp (side_left T ac)))
  apply pt; rw [← eq, ← edge_pack T ac]; exact pivot_mem T ac

omit [Fintype L] in
private lemma move_le {S T : Tree L} {a b : L} (mv : InterchangesAt S.val T.val a b) :
    gnniDist S T ≤ 1 := by
  apply edist_le_one_iff_adj_or_eq.mpr
  by_cases h : S = T
  · exact Or.inr h
  · exact Or.inl ⟨h, a, b, mv⟩

-- Make the same label a leaf on both sides, without destroying any common split. If the
-- two intermediate trees coincide, their unique neighbor of that leaf is the same pivot,
-- and the two moves compose to at most one rather than two.
private lemma shorten {S T : Tree L} (hne : S ≠ T) :
    ∃ U V : Tree L, rfDist U V + 2 ≤ rfDist S T ∧ gnniDist S U ≤ 1 ∧ gnniDist V T ≤ 1 ∧
      (U = V → gnniDist S T ≤ 1) := by
  classical
  obtain ⟨a, b, c, sab, tac, st, ts⟩ := separate_pivots hne
  obtain ⟨U, su, leafU⟩ := make_leaf S sab
  obtain ⟨V, tv, leafV⟩ := make_leaf T tac
  have sub : splits S ∩ splits T ⊆ splits U ∩ splits V := by
    intro p hp; obtain ⟨ps, pt⟩ := mem_inter.mp hp
    exact mem_inter.mpr
      ⟨survives su ps (fun e ↦ st (e ▸ pt)), survives tv pt (fun e ↦ ts (e ▸ ps))⟩
  have gained : pack {a} ∈ splits U ∩ splits V := mem_inter.mpr
    ⟨leaf_pack U leafU ▸ pivot_mem U su.pivot', leaf_pack V leafV ▸ pivot_mem V tv.pivot'⟩
  have absent : pack {a} ∉ splits S ∩ splits T := by
    intro mem; obtain ⟨ps, pt⟩ := mem_inter.mp mem
    have eq := crossing_pivot S sab ps (by simp [sab.ne.symm]); exact st (eq ▸ pt)
  have lt : (common S T).card < (common U V).card :=
    card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨_, gained, absent⟩)
  have dec : rfDist U V + 2 ≤ rfDist S T := by
    have := split_balance S T; have := split_balance U V; omega
  refine ⟨U, V, dec, move_le su, move_le tv.symm, ?_⟩
  rintro rfl
  have bc : b = c := (leafV b).mp su.pivot'
  subst c
  exact move_le (trans_move su tv.symm)

private lemma strict_upper (S T : Tree L) (h : S ≠ T) :
    ∃ k : ℕ, k < rfDist S T ∧ gnniDist S T ≤ k := by
  obtain ⟨U, V, dec, one, two, last⟩ := shorten h
  by_cases eq : U = V
  · exact ⟨1, by omega, last eq⟩
  obtain ⟨k, hk, hg⟩ := strict_upper U V eq
  refine ⟨k + 2, by omega, ?_⟩
  calc gnniDist S T ≤ gnniDist S U + (gnniDist U V + gnniDist V T) :=
         (@SimpleGraph.edist_triangle _ (interchangeGraph L) S U T).trans
           (add_le_add_right (@SimpleGraph.edist_triangle _ (interchangeGraph L) U V T) _)
       _ ≤ 1 + ((k : ℕ∞) + 1) := add_le_add one (add_le_add hg two)
       _ = _ := by push_cast; ring
termination_by rfDist S T

private lemma lower (S T : Tree L) : (rfDist S T : ℕ∞) ≤ 2 * gnniDist S T := by
  generalize eq : gnniDist S T = d
  induction d using ENat.recTopCoe with
  | top => simp
  | coe n =>
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (G := interchangeGraph L) eq
    have H := rf_walk p; rw [hp] at H; exact_mod_cast H

/-- **Split-distance bounds for generalized nearest-neighbor interchanges.** On unrooted trees
with a distinct label at every vertex, let $r$ be the number of edge splits in the symmetric
difference, including pendant-edge splits. A shortest walk of generalized interchanges has
length at least $r/2$ and at most $r$, with strict upper bound for distinct trees. Thus
every pair of trees on the same finite label set admits a finite connecting walk. This does
not assert a tree exists on an empty label set.

Source: K. Jahn, N. Beerenwinkel and L. Zhang, [“The Bourque distances for mutation trees of
cancers”](https://doi.org/10.1186/s13015-021-00188-3), *Algorithms for Molecular Biology*
16 (2021), Definition 1 and Propositions 2–3. Proposition 3 prints the strict inequality
for any pair; it requires distinct trees, since both distances vanish on the diagonal. -/
public theorem gnniDist_rf_bounds {L : Type*} [Fintype L] (S T : Tree L) :
    (rfDist S T : ℕ∞) ≤ 2 * gnniDist S T ∧ gnniDist S T ≤ rfDist S T ∧
      (S ≠ T → gnniDist S T < rfDist S T) := by
  refine ⟨lower S T, ?_⟩
  by_cases h : S = T
  · subst T; simp [gnniDist, rfDist]
  · obtain ⟨k, hk, hg⟩ := strict_upper S T h
    have lt := hg.trans_lt (ENat.natCast_lt_natCast.mpr hk)
    exact ⟨lt.le, fun _ ↦ lt⟩

end SimpleGraph.NodeLabeledTree
