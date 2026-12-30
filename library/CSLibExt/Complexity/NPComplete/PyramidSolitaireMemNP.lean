/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PyramidSolitaireDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic

/-!
# Generalized Pyramid Solitaire belongs to NP

The certificate lists the states along a winning play. We need not trust their order: each
listed state must be terminal or have a legal successor on the list. Every move strictly
decreases the number of cards left, so these local checks suffice. An auxiliary list of
indices lets the verifier check the shape of the layout and uniqueness of the cards.

The polynomial-time arguments below work with arbitrary payloads accepted by the decoder,
not just canonical encodings. To concatenate the layout and stock, we first canonicalize
these two lists and then flatten the layout and append the stock.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire

open MetaMathlibExt BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Decoded (Readable)

private abbrev Bits := List Bool
private abbrev Pos := ℕ × ℕ
private abbrev State := List Pos × ℕ
private abbrev Certificate := List ℕ × List State

/-! ### Reading fields of a decoded environment and testing predicates on them -/

variable {E : Type} [BitstringEncoding E] {a b : E → ℕ}

private theorem Checks.iff {P Q : E → Prop} (h : ∀ e, P e ↔ Q e) (hq : Checks Q) : Checks P := by
  rwa [show P = Q from funext fun e => propext (h e)]

private theorem Checks.odd (ha : Reads a) : Checks fun e => a e % 2 = 1 := by
  obtain ⟨f, hf, h⟩ := ha
  have hp := polyEqNat (polyMod2Nat ComplexityTheory.PolyTime.polyId)
    (ComplexityTheory.PolyTime.const 1)
  refine ⟨_, hf.comp (polyDecodeThen hp false), ?_⟩
  intro s e he
  simp [h he]

variable {i : E → PyramidSolitaireInstance} {x y : E → Pos} {r u : E → List Pos}

private theorem readsDeck (hi : Reads i) : Reads fun e => (i e).2.1.flatten ++ (i e).2.2 := by
  obtain ⟨f, hf, h⟩ := hi.snd
  obtain ⟨c, hc, hc'⟩ := Decodable.canon (α := List (List Pos) × List Pos)
  have hd : PolyRaw (fun p : List (List Pos) × List Pos => p.1.flatten ++ p.2) :=
    (PolyRaw.fst.comp PolyRaw.flatten).append PolyRaw.snd
  obtain ⟨d, hd, hd'⟩ := hd
  refine ⟨_, (hf.comp hc).comp hd, ?_⟩
  intro s e he
  simp only [Function.comp_apply, hc' _ _ (h he), hd', bitDecode_bitEncode]

private theorem Checks.posEq (hx : Reads x) (hy : Reads y) : Checks fun e => x e = y e :=
  Checks.iff (fun _ => Prod.ext_iff) ((Checks.eq hx.fst hy.fst).and (Checks.eq hx.snd hy.snd))

/-! ### Checking one move -/

private def state (s : State) := (s.1.toFinset, s.2)

private theorem Checks.exposed (hr : Reads r) (hx : Reads x) :
    Checks fun e => Exposed (r e).toFinset (x e) := by
  refine Checks.iff (Q := fun e => (x e).1 = 0 ∨ ∀ z ∈ r e, z.1 + 1 = (x e).1 →
    ¬ (z.2 = (x e).2 ∨ z.2 = (x e).2 + 1)) ?_ ?_
  · intro e
    simp only [Exposed, List.mem_toFinset]
    by_cases h : (x e).1 = 0
    · simp [h]
    simp only [h, false_or]
    constructor
    · rintro ⟨h₁, h₂⟩ ⟨j, p⟩ hz hj hp
      change j + 1 = _ at hj
      have he : j = (x e).1 - 1 := by omega
      subst j
      rcases hp with hp | hp
      · exact h₁ (hp ▸ hz)
      · exact h₂ (hp ▸ hz)
    · intro hall
      exact ⟨fun hz => hall _ hz (by dsimp; omega) (.inl rfl),
        fun hz => hall _ hz (by dsimp; omega) (.inr rfl)⟩
  · refine (Checks.eq hx.fst (.const 0)).or (Checks.all hr ?_)
    have hz : Reads (fun q : E × Pos => q.2) := Reads.self.snd
    exact (Checks.eq (Readable.add hz.fst (.const 1)) hx.fst.lift).imp
      ((Checks.eq hz.snd hx.snd.lift).or
        (Checks.eq hz.snd (Readable.add hx.snd.lift (.const 1)))).not

private theorem Checks.matches (hi : Reads i) (ha : Reads a) (hb : Reads b) :
    Checks fun e => Matches (i e) (a e) (b e) := by
  have hsum := Readable.add ha hb
  refine Checks.iff (Q := fun e => ((i e).1 % 2 = 1 ∧ a e + b e = (i e).1) ∨
    (¬ (i e).1 % 2 = 1) ∧ a e + b e = (i e).1 + 1) ?_
    (((Checks.odd hi.fst).and (Checks.eq hsum hi.fst)).or
      ((Checks.odd hi.fst).not.and (Checks.eq hsum (Readable.add hi.fst (.const 1)))))
  intro e
  unfold Matches
  split <;> omega

private theorem readsRank (hi : Reads i) (hx : Reads x) :
    Reads fun e => (card (i e) (x e)).1 :=
  (Readable.get (Readable.get hi.snd.fst hx.fst []) hx.snd (0, 0)).fst

-- Taking x = y covers a single erasure. Both inclusions are checked, so the list
-- representation need not be sorted or free of repeats.
private theorem Checks.erase (hr : Reads r) (hu : Reads u) (hx : Reads x) (hy : Reads y) :
    Checks fun e => (u e).toFinset = ((r e).toFinset.erase (x e)).erase (y e) := by
  refine Checks.iff (Q := fun e => (∀ z ∈ u e, z ≠ y e ∧ z ≠ x e ∧ z ∈ r e) ∧
    ∀ z ∈ r e, z ≠ y e → z ≠ x e → z ∈ u e) ?_ ?_
  · intro e
    simp only [Finset.ext_iff, Finset.mem_erase, List.mem_toFinset]
    grind
  · have hz : Reads (fun q : E × Pos => q.2) := Reads.self.snd
    have h₁ := (Checks.posEq hz hy.lift).not
    have h₂ := (Checks.posEq hz hx.lift).not
    exact (Checks.all hu (h₁.and (h₂.and (Checks.edge hr.lift hz.fst hz.snd)))).and
      (Checks.all hr (h₁.imp (h₂.imp (Checks.edge hu.lift hz.fst hz.snd))))

private theorem Checks.eraseOne (hr : Reads r) (hu : Reads u) (hx : Reads x) :
    Checks fun e => (u e).toFinset = (r e).toFinset.erase (x e) := by
  simpa using Checks.erase hr hu hx hx

private theorem Checks.same (hr : Reads r) (hu : Reads u) :
    Checks fun e => (u e).toFinset = (r e).toFinset := by
  refine Checks.iff (Q := fun e => (∀ z ∈ u e, z ∈ r e) ∧ ∀ z ∈ r e, z ∈ u e) ?_ ?_
  · intro e
    simp only [Finset.ext_iff, List.mem_toFinset]
    grind
  · have hz : Reads (fun q : E × Pos => q.2) := Reads.self.snd
    exact (Checks.all hu (Checks.edge hr.lift hz.fst hz.snd)).and
      (Checks.all hr (Checks.edge hu.lift hz.fst hz.snd))

private theorem move_iff (i : PyramidSolitaireInstance) (s t : State) :
    Move i (state s) (state t) ↔ s.2 < stockSize i ∧
      ((t.2 = s.2 + 1 ∧ t.1.toFinset = s.1.toFinset) ∨
        ∃ x ∈ s.1, Exposed s.1.toFinset x ∧
          ((t.2 = s.2 + 1 ∧ t.1.toFinset = s.1.toFinset.erase x ∧
            Matches i (card i x).1 (stockCard i s.2).1) ∨
          t.2 = s.2 ∧ ((t.1.toFinset = s.1.toFinset.erase x ∧ IsKing i (card i x).1) ∨
            ∃ y ∈ s.1, x ≠ y ∧ Exposed s.1.toFinset y ∧
              Matches i (card i x).1 (card i y).1 ∧
              t.1.toFinset = (s.1.toFinset.erase x).erase y))) := by
  simp only [← List.mem_toFinset, state]
  constructor
  · generalize s.1.toFinset = R, t.1.toFinset = U, s.2 = m, t.2 = n
    intro h
    cases h with
    | pair hxy hx hy he hf hm ht =>
      exact ⟨ht, .inr ⟨_, hx, he, .inr ⟨rfl, .inr ⟨_, hy, hxy, hf, hm, rfl⟩⟩⟩⟩
    | king hx he hk ht => exact ⟨ht, .inr ⟨_, hx, he, .inr ⟨rfl, .inl ⟨rfl, hk⟩⟩⟩⟩
    | stock hx he hm ht => exact ⟨ht, .inr ⟨_, hx, he, .inl ⟨rfl, rfl, hm⟩⟩⟩
    | discard ht => exact ⟨ht, .inl ⟨rfl, rfl⟩⟩
  · rintro ⟨ht, ⟨hn, hu⟩ | ⟨x, hx, he, ⟨hn, hu, hm⟩ | ⟨hn, ⟨hu, hk⟩ |
        ⟨y, hy, hxy, hf, hm, hu⟩⟩⟩⟩ <;> rw [hu, hn]
    · exact .discard ht
    · exact .stock hx he hm ht
    · exact .king hx he hk ht
    · exact .pair hxy hx hy he hf hm ht

private theorem Checks.move {s t : E → State} (hi : Reads i) (hs : Reads s) (ht : Reads t) :
    Checks fun e => Move (i e) (state (s e)) (state (t e)) := by
  refine Checks.iff (fun _ => move_iff _ _ _) ?_
  have hnext : Reads (fun e => (s e).2 + 1) := Readable.add hs.snd (.const 1)
  refine (Checks.lt hs.snd (Readable.len hi.snd.snd)).and
    (((Checks.eq ht.snd hnext).and (Checks.same hs.fst ht.fst)).or (Checks.any hs.fst ?_))
  have hx : Reads (fun q : E × Pos => q.2) := Reads.self.snd
  have hr := readsRank hi.lift hx
  have he := Checks.eraseOne hs.fst.lift ht.fst.lift hx
  refine (Checks.exposed hs.fst.lift hx).and
    (((Checks.eq ht.snd.lift hnext.lift).and (he.and (Checks.matches hi.lift hr
      (Readable.get hi.snd.snd.lift hs.snd.lift (0, 0)).fst))).or
      ((Checks.eq ht.snd.lift hs.snd.lift).and ?_))
  refine (he.and ((Checks.odd hi.fst.lift).and (Checks.eq hr hi.fst.lift))).or
    (Checks.any hs.fst.lift ?_)
  have hy : Reads (fun q : (E × Pos) × Pos => q.2) := Reads.self.snd
  exact (Checks.posEq hx.lift hy).not.and ((Checks.exposed hs.fst.lift.lift hy).and
    ((Checks.matches hi.lift.lift hr.lift (readsRank hi.lift.lift hy)).and
      (Checks.erase hs.fst.lift.lift ht.fst.lift.lift hx.lift hy)))

/-! ### Checking the layout and the play -/

-- A supplied index list need not be canonical. Checking zero and successor closure
-- below n prevents a certificate from hiding any layer or any duplicate card.
private def Covers (ns : List ℕ) (n : ℕ) := ∀ j ≤ n, j ∈ ns

private def Valid (i : PyramidSolitaireInstance) (ns : List ℕ) :=
  Covers ns (layers i) ∧ Covers ns (i.2.1.flatten ++ i.2.2).length ∧ WellFormed i

private def Closed (i : PyramidSolitaireInstance) (ss : List State) :=
  ∀ s ∈ ss, state s = (∅, stockSize i) ∨ ∃ t ∈ ss, Move i (state s) (state t)

private def Check (i : PyramidSolitaireInstance) (w : Certificate) :=
  Valid i w.1 ∧ (∃ s ∈ w.2, state s = (positions i, 0)) ∧ Closed i w.2

variable {ns : E → List ℕ} {ss : E → List State}

private theorem Checks.covers (hn : Reads ns) (ha : Reads a) :
    Checks fun e => Covers (ns e) (a e) := by
  refine Checks.iff (Q := fun e => 0 ∈ ns e ∧ ∀ j ∈ ns e, j < a e → j + 1 ∈ ns e) ?_ ?_
  · intro e
    constructor
    · exact fun h => ⟨h 0 (by omega), fun j _ hj => h (j + 1) hj⟩
    · rintro ⟨hz, hs⟩ j hj
      induction j with
      | zero => exact hz
      | succ j ih => exact hs j (ih (by omega)) hj
  · have hj : Reads (fun q : E × ℕ => q.2) := Reads.self.snd
    exact (Checks.mem (.const 0) hn).and (Checks.all hn
      ((Checks.lt hj ha.lift).imp (Checks.mem (Readable.add hj (.const 1)) hn.lift)))

private def Distinct (ns : List ℕ) (xs : List Pos) :=
  ∀ j ∈ ns, ∀ k ∈ ns, j < xs.length → k < xs.length →
    xs.getD j (0, 0) = xs.getD k (0, 0) → j = k

private theorem distinct_iff {ns : List ℕ} {xs : List Pos} (h : Covers ns xs.length) :
    Distinct ns xs ↔ xs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hd j k he
    refine Fin.ext (hd j (h _ j.isLt.le) k (h _ k.isLt.le) j.isLt k.isLt ?_)
    rwa [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt]
  · intro hd j _ k _ hj hk he
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at he
    exact congrArg Fin.val (@hd ⟨j, hj⟩ ⟨k, hk⟩ he)

private theorem Checks.distinct (hn : Reads ns) (hr : Reads r) :
    Checks fun e => Distinct (ns e) (r e) := by
  have hj : Reads (fun q : (E × ℕ) × ℕ => q.1.2) := Reads.self.fst.snd
  have hk : Reads (fun q : (E × ℕ) × ℕ => q.2) := Reads.self.snd
  refine Checks.all hn (Checks.all hn.lift ?_)
  have xs : Reads (fun q : (E × ℕ) × ℕ => r q.1.1) := hr.lift.lift
  exact (Checks.lt hj (Readable.len xs)).imp ((Checks.lt hk (Readable.len xs)).imp
    ((Checks.posEq (Readable.get xs hj (0, 0)) (Readable.get xs hk (0, 0))).imp (Checks.eq hj hk)))

private theorem valid_iff (i : PyramidSolitaireInstance) (ns : List ℕ) :
    Valid i ns ↔ Covers ns (layers i) ∧ Covers ns (i.2.1.flatten ++ i.2.2).length ∧
      0 < i.1 ∧ (∀ j ∈ ns, j < layers i → j + (i.2.1.getD j []).length = layers i) ∧
      (∀ z ∈ i.2.1.flatten ++ i.2.2, 0 < z.1 ∧ ¬ i.1 < z.1 ∧ z.2 < 4) ∧
      Distinct ns (i.2.1.flatten ++ i.2.2) ∧
      ∃ m ∈ ns, i.1 + i.1 = m ∧ m + m = (i.2.1.flatten ++ i.2.2).length := by
  constructor
  · rintro ⟨hl, hd, hk, rows, cards, nd, len⟩
    refine ⟨hl, hd, hk, fun j _ hj => ?_, fun z hz => ?_, (distinct_iff hd).mpr nd,
      ⟨i.1 + i.1, hd _ (by omega), rfl, by omega⟩⟩
    · rw [rows j hj]; omega
    · obtain ⟨_, _, _⟩ := cards z hz
      omega
  · rintro ⟨hl, hd, hk, rows, cards, nd, m, _, hm, he⟩
    refine ⟨hl, hd, hk, fun j hj => ?_, fun z hz => ?_, (distinct_iff hd).mp nd, by omega⟩
    · have := rows j (hl j hj.le) hj
      omega
    · obtain ⟨_, _, _⟩ := cards z hz
      omega

private theorem Checks.valid (hi : Reads i) (hn : Reads ns) :
    Checks fun e => Valid (i e) (ns e) := by
  have hl : Reads (fun e => layers (i e)) := Readable.len hi.snd.fst
  have hd := readsDeck hi
  have hj : Reads (fun q : E × ℕ => q.2) := Reads.self.snd
  have hz : Reads (fun q : E × Pos => q.2) := Reads.self.snd
  refine Checks.iff (fun _ => valid_iff _ _) ?_
  refine (Checks.covers hn hl).and ((Checks.covers hn (Readable.len hd)).and
    ((Checks.lt (.const 0) hi.fst).and ((Checks.all hn ?_).and
      ((Checks.all hd ?_).and ((Checks.distinct hn hd).and (Checks.any hn ?_))))))
  · exact (Checks.lt hj hl.lift).imp
      (Checks.eq (Readable.add hj (Readable.get hi.snd.fst.lift hj []).len) hl.lift)
  · exact (Checks.lt (.const 0) hz.fst).and
      ((Checks.lt hi.fst.lift hz.fst).not.and (Checks.lt hz.snd (.const 4)))
  · exact (Checks.eq (Readable.add hi.fst.lift hi.fst.lift) hj).and
      (Checks.eq (Readable.add hj hj) (Readable.len hd.lift))

-- With the layer lengths checked, the bounds on the two list lookups characterize positions.
private def Inside (i : PyramidSolitaireInstance) (x : Pos) :=
  x.1 < layers i ∧ x.2 < (i.2.1.getD x.1 []).length

private def Initial (i : PyramidSolitaireInstance) (ns : List ℕ) (s : State) :=
  s.2 = 0 ∧ (∀ x ∈ s.1, Inside i x) ∧
    ∀ j ∈ ns, ∀ p ∈ ns, Inside i (j, p) → (j, p) ∈ s.1

private theorem initial_iff {i : PyramidSolitaireInstance} {ns : List ℕ} (h : Valid i ns)
    (s : State) : Initial i ns s ↔ state s = (positions i, 0) := by
  have hin (x : Pos) : Inside i x ↔ x ∈ positions i := by
    simp only [Inside, positions, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    by_cases hj : x.1 < layers i
    · rw [h.2.2.2.1 _ hj]; omega
    · simp [hj]
  simp only [Initial, hin, state, Prod.mk.injEq]
  constructor
  · rintro ⟨ht, hsub, hall⟩
    refine ⟨Finset.ext fun x => ?_, ht⟩
    rw [List.mem_toFinset]
    refine ⟨hsub x, fun hx => ?_⟩
    obtain ⟨hj, hp⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    exact hall _ (h.1 _ (Finset.mem_range.mp hj).le) _ (h.1 _ (Finset.mem_range.mp hp).le) hx
  · rintro ⟨hs, ht⟩
    simp [← hs, ht]

private theorem Checks.inside (hi : Reads i) (hx : Reads x) : Checks fun e => Inside (i e) (x e) :=
  (Checks.lt hx.fst (Readable.len hi.snd.fst)).and
    (Checks.lt hx.snd (Readable.get hi.snd.fst hx.fst []).len)

private theorem Checks.initial {s : E → State} (hi : Reads i) (hn : Reads ns) (hs : Reads s) :
    Checks fun e => Initial (i e) (ns e) (s e) := by
  refine (Checks.eq hs.snd (.const 0)).and
    ((Checks.all hs.fst (Checks.inside hi.lift Reads.self.snd)).and
      (Checks.all hn (Checks.all hn.lift ?_)))
  have hx : Reads (fun q : (E × ℕ) × ℕ => (q.1.2, q.2)) :=
    Reads.self.fst.snd.pair Reads.self.snd
  exact (Checks.inside hi.lift.lift hx).imp (Checks.edge hs.fst.lift.lift hx.fst hx.snd)

private theorem Checks.closed (hi : Reads i) (hs : Reads ss) :
    Checks fun e => Closed (i e) (ss e) := by
  have ht : Reads (fun q : E × State => q.2) := Reads.self.snd
  refine Checks.all hs (Checks.or ?_ (Checks.any hs.lift
    (Checks.move hi.lift.lift ht.lift Reads.self.snd)))
  refine Checks.iff (Q := fun q : E × State => q.2.1.length = 0 ∧ q.2.2 = stockSize (i q.1)) ?_
    ((Checks.lengthEq ht.fst (.const 0)).and (Checks.eq ht.snd (Readable.len hi.snd.snd.lift)))
  intro q
  simp [state]

private theorem testCheck :
    Checks fun q : PyramidSolitaireInstance × Certificate => Check q.1 q.2 := by
  have hi : Reads (fun q : PyramidSolitaireInstance × Certificate => q.1) := Reads.self.fst
  have hw : Reads (fun q : PyramidSolitaireInstance × Certificate => q.2) := Reads.self.snd
  refine Checks.iff (Q := fun q => Valid q.1 q.2.1 ∧
    (∃ s ∈ q.2.2, Initial q.1 q.2.1 s) ∧ Closed q.1 q.2.2) ?_
    ((Checks.valid hi hw.fst).and ((Checks.any hw.snd
      (Checks.initial hi.lift hw.fst.lift Reads.self.snd)).and (Checks.closed hi hw.snd)))
  intro q
  by_cases h : Valid q.1 q.2.1
  · simp only [Check, initial_iff h]
  · simp [Check, h]

/-! ### Soundness and completeness of the certificate -/

private abbrev Board := Finset Pos × ℕ

private def left (i : PyramidSolitaireInstance) (s : Board) := s.1.card + (stockSize i - s.2)

private def InBounds (i : PyramidSolitaireInstance) (s : Board) :=
  s.1 ⊆ positions i ∧ s.2 ≤ stockSize i

private theorem progress {i : PyramidSolitaireInstance} {s t : Board} (h : Move i s t) :
    left i t < left i s ∧ (InBounds i s → InBounds i t) := by
  cases h with
  | @pair R t x y _ hx _ _ _ _ _ =>
    exact ⟨Nat.add_lt_add_right (lt_of_le_of_lt Finset.card_erase_le
      (Finset.card_erase_lt_of_mem hx)) _, fun h => ⟨(Finset.erase_subset _ _).trans
        ((Finset.erase_subset _ _).trans h.1), h.2⟩⟩
  | king hx _ _ _ =>
    exact ⟨Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hx) _,
      fun h => ⟨(Finset.erase_subset _ _).trans h.1, h.2⟩⟩
  | stock hx _ _ ht =>
    refine ⟨?_, fun h => ⟨(Finset.erase_subset _ _).trans h.1, ht⟩⟩
    have := Finset.card_erase_lt_of_mem hx
    simp only [left]
    omega
  | discard ht =>
    refine ⟨?_, fun h => ⟨h.1, ht⟩⟩
    simp only [left]
    omega

private theorem sound {i : PyramidSolitaireInstance} {w : Certificate} (h : Check i w) :
    WellFormed i ∧ PyramidSolitaireFeasible i := by
  obtain ⟨hv, ⟨s, hs, he⟩, hc⟩ := h
  refine ⟨hv.2.2, ?_⟩
  unfold PyramidSolitaireFeasible
  rw [← he]
  clear he
  induction hl : left i (state s) using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases hc s hs with he | ⟨t, ht, hm⟩
    · rw [he]
    · exact .head hm (ih _ (hl ▸ (progress hm).1) t ht rfl)

private noncomputable def row (s : Board) : State := (s.1.toList, s.2)

private theorem state_row (s : Board) : state (row s) = s := by simp [state, row]

-- Record the boards along a path, including the terminal one. The length counts one
-- more than the number of moves, and every board can use the original coordinate bounds.
private theorem play {i : PyramidSolitaireInstance} {s : Board}
    (hp : Relation.ReflTransGen (Move i) s (∅, stockSize i)) (hb : InBounds i s) :
    ∃ ss : List State, row s ∈ ss ∧ Closed i ss ∧ ss.length ≤ left i s + 1 ∧
      ∀ t ∈ ss, ∃ p, InBounds i p ∧ t = row p := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[row (∅, stockSize i)], by simp, ?_, by simp, ?_⟩
    · intro t ht
      rw [List.mem_singleton.mp ht]
      exact .inl (state_row _)
    · exact fun _ ht => ⟨_, hb, List.mem_singleton.mp ht⟩
  | @head s t hm _ ih =>
    obtain ⟨hd, ht⟩ := progress hm
    obtain ⟨ss, hmem, hc, hl, hr⟩ := ih (ht hb)
    refine ⟨row s :: ss, by simp, ?_, by rw [List.length_cons]; omega, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inr ⟨_, List.mem_cons_of_mem _ hmem, by rwa [state_row, state_row]⟩
      rcases hc u hu with he | ⟨v, hv, hm⟩
      · exact .inl he
      · exact .inr ⟨v, List.mem_cons_of_mem _ hv, hm⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨_, hb, rfl⟩
      · exact hr u hu

private theorem positions_le {i : PyramidSolitaireInstance} (h : WellFormed i) :
    (positions i).card ≤ i.2.1.flatten.length := by
  have hl (rows : List (List Pos)) : rows.flatten.length =
      ∑ j ∈ Finset.range rows.length, (rows.getD j []).length := by
    induction rows with
    | nil => simp
    | cons a l ih => simp [Finset.sum_range_succ', ih, add_comm]
  have hm : Set.MapsTo Prod.fst (positions i : Set Pos) (Finset.range (layers i)) :=
    fun _ hx => (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rw [Finset.card_eq_sum_card_fiberwise hm, hl]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [h.2.1 j (Finset.mem_range.mp hj), ← Finset.card_range (layers i - j)]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro x hx
    obtain ⟨hp, rfl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  · intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he

private theorem rowBits {i : PyramidSolitaireInstance} {n : ℕ} (hl : layers i ≤ n)
    (hd : (positions i).card + stockSize i ≤ n) {s : Board} (hs : InBounds i s) :
    (bitEncode (row s)).length ≤ 2 * (n * (2 * (3 * n + 1) + 1)) + 1 + n := by
  have size (j : ℕ) (hj : j ≤ n) : j.size ≤ n := (size_le_self j).trans hj
  have hp : (bitEncode s.1.toList).length ≤ n * (2 * (3 * n + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * n + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro x hx
      obtain ⟨hj, hk⟩ := Finset.mem_product.mp
        (Finset.mem_filter.mp (hs.1 (Finset.mem_toList.mp hx))).1
      have ha := size x.1 ((Finset.mem_range.mp hj).le.trans hl)
      have hb := size x.2 ((Finset.mem_range.mp hk).le.trans hl)
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    · rw [Finset.length_toList]
      exact (Finset.card_le_card hs.1).trans (by omega)
  have ht := size s.2 (hs.2.trans (by omega))
  simp only [row, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {x : Bits} {i : PyramidSolitaireInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hp : PyramidSolitaireFeasible i) :
    ∃ w, (bitEncode w).length ≤ 40 * (x.length + 1) ^ 3 ∧ Check i w := by
  have hl : layers i ≤ x.length := decoded_middle_list_length_le hx
  have hd : (i.2.1.flatten ++ i.2.2).length ≤ x.length := by
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts hx
    obtain ⟨_, _, rfl, hr, ht⟩ := decoded_pair_parts h
    have hr' := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hr
    have ht' := decoded_list_length_le ht
    simp only [List.length_append, length_delimit, List.length_flatten]
    exact (Nat.add_le_add hr' ht').trans (by omega)
  have hn : (positions i).card + stockSize i ≤ x.length := by
    rw [List.length_append] at hd
    exact (Nat.add_le_add_right (positions_le hw) (stockSize i)).trans hd
  obtain ⟨ss, hm, hc, hb, hr⟩ := play (i := i) (s := (positions i, 0)) hp
    ⟨Finset.Subset.refl _, Nat.zero_le _⟩
  let n := x.length
  have hb' : ss.length ≤ n + 1 := hb.trans (by simp [left, n, hn])
  have hcovers (k : ℕ) (hk : k ≤ n) : Covers (List.range (n + 1)) k :=
    fun j hj => List.mem_range.mpr (by omega)
  refine ⟨(List.range (n + 1), ss), ?_, ⟨hcovers _ hl, hcovers _ hd, hw⟩,
    ⟨_, hm, state_row _⟩, hc⟩
  have hns := bounded_nat_list_encode_length_le (List.range (n + 1)) (n + 1) (by simp)
    (fun _ h => List.mem_range.mp h)
  have hss : (bitEncode ss).length ≤
      (n + 1) * (2 * (2 * (n * (2 * (3 * n + 1) + 1)) + 1 + n) + 1) := by
    refine (length_bitEncode_list_le ?_).trans (Nat.mul_le_mul_right _ hb')
    intro t ht
    obtain ⟨p, h, rfl⟩ := hr t ht
    exact rowBits hl hn h
  rw [length_bitEncode_prod]
  nlinarith

/-! ### The verifier on arbitrary bit strings -/

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PyramidSolitaireInstance) q.1).any fun i =>
    (bitDecode (α := Certificate) q.2).any fun w => decide (Check i w)

/-- **GENERALIZED PYRAMID SOLITAIRE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pyramidSolitaire_mem_NP :
    pyramidSolitaireDec ∈ Cslib.Complexity.NP := by
  classical
  have inst : PolyDecodable PyramidSolitaireInstance :=
    fun _ h => h.comp (Decodable.isSome (α := PyramidSolitaireInstance))
  have cert : PolyDecodable Certificate := fun _ h => h.comp (Decodable.isSome (α := Certificate))
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ PyramidSolitaireFeasible i) (check := Check)
    inst cert (Polynomial.C 40 * (Polynomial.X + 1) ^ 3) (fun x => ?_) testCheck
    (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := PyramidSolitaireInstance) x <;> simp [pyramidSolitaireDec, hx]
  · obtain ⟨w, hl, hc⟩ := complete hx hg.1 hg.2
    exact ⟨w, hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire
