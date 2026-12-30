/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KurodokoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# KURODOKO (KUROMASU) belongs to NP

The width and the height of the board are in binary, so the board can have exponentially many
squares and a certificate cannot list them all. A certificate consists of a list of black squares,
a root square and a list of white squares, each with a rank. The list of white squares contains
every white square whose row is `0`, the row of a black square or the row after one, and whose
column is `0`, the column of a black square or the column after one. Each listed square other than
the root shares a row or a column with a listed square of smaller rank, and no black square lies
between the two.

The verifier is stated with quantifiers over lists read from the instance and the certificate.
`Checkable` says that such a property is decided by a polynomial-time test
(`Cslib.Complexity.PolynomialEncoding.PolyRaw`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.Kurodoko

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MaximumWeightConnectedSubgraph (length_encode_list_le size_decodeNat_le)

/-! ### Properties decided in polynomial time -/

section Checkable

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- Some raw polynomial-time test accepts exactly the values with property `P`.
private def Checkable (P : α → Prop) : Prop :=
  ∃ t : α → Bool, PolyRaw t ∧ ∀ a, t a = true ↔ P a

variable {P Q : α → Prop}

private theorem Checkable.and (hP : Checkable P) (hQ : Checkable Q) :
    Checkable fun a => P a ∧ Q a :=
  let ⟨_, p, hp⟩ := hP
  let ⟨_, q, hq⟩ := hQ
  ⟨_, p.boolOp Bool.and q, fun a => by simp [hp, hq]⟩

private theorem Checkable.not (hP : Checkable P) : Checkable fun a => ¬P a :=
  let ⟨_, p, hp⟩ := hP
  ⟨_, p.boolOp (fun u _ => !u) p, fun a => by simp [← hp]⟩

private theorem Checkable.or (hP : Checkable P) (hQ : Checkable Q) :
    Checkable fun a => P a ∨ Q a := by
  simpa only [not_and_or, not_not] using (hP.not.and hQ.not).not

private theorem Checkable.imp (hP : Checkable P) (hQ : Checkable Q) :
    Checkable fun a => P a → Q a := by
  simpa only [imp_iff_not_or] using hP.not.or hQ

-- Each element of the list that fails the test leaves a mark.
private theorem Checkable.all {l : α → List β} {R : α → β → Prop} (hl : PolyRaw l)
    (hR : Checkable fun x : α × β => R x.1 x.2) : Checkable fun a => ∀ b ∈ l a, R a b := by
  obtain ⟨t, ht, e⟩ := hR
  have marks := hl.listFlatMap (f := fun a b => if t (a, b) then [] else [true])
    (ht.ite .nil (.const [true]))
  refine ⟨_, ((marks.comp .length).pair (.const 0)).comp .natEq, fun a => ?_⟩
  rw [decide_eq_true_iff, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp [e]

private theorem Checkable.any {l : α → List β} {R : α → β → Prop} (hl : PolyRaw l)
    (hR : Checkable fun x : α × β => R x.1 x.2) : Checkable fun a => ∃ b ∈ l a, R a b := by
  simpa using (Checkable.all (R := fun a b => ¬R a b) hl hR.not).not

private theorem Checkable.mem {l : α → List β} {f : α → β} (hl : PolyRaw l)
    (hf : Checkable fun x : α × β => x.2 = f x.1) : Checkable fun a => f a ∈ l a := by
  simpa using Checkable.any (R := fun a b => b = f a) hl hf

private theorem Checkable.eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Checkable fun a => f a = g a :=
  ⟨_, (hf.pair hg).comp .natEq, fun _ => decide_eq_true_iff⟩

private theorem Checkable.lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Checkable fun a => f a < g a :=
  ⟨_, (hf.pair hg).comp .natLt, fun _ => decide_eq_true_iff⟩

private theorem Checkable.le {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Checkable fun a => f a ≤ g a := by
  simpa only [not_lt] using (Checkable.lt hg hf).not

private theorem fstOf {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).1 := h.comp .fst

private theorem sndOf {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).2 := h.comp .snd

-- Read a value from the context of a quantifier.
private theorem up {f : α → β} (h : PolyRaw f) : PolyRaw fun x : α × γ => f x.1 :=
  PolyRaw.fst.comp h

private theorem Checkable.pairEq {f g : α → ℕ × ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Checkable fun a => f a = g a := by
  simpa only [Prod.ext_iff] using .and (.eq (fstOf hf) (fstOf hg)) (.eq (sndOf hf) (sndOf hg))

private theorem Checkable.nodup {l : α → List (ℕ × ℕ)} (hl : PolyRaw l) :
    Checkable fun a => (l a).Nodup := by
  have e (l : List (ℕ × ℕ)) :
      l.Nodup ↔ ∀ x ∈ l.zipIdx, ∀ y ∈ l.zipIdx, x.1 = y.1 → x.2 = y.2 := by
    simp only [List.mem_zipIdx_iff_getElem?]
    refine ⟨fun h x hx y hy hxy => ?_, fun h => List.nodup_iff_injective_getElem.mpr fun j k e =>
      Fin.ext (h (_, j) (List.getElem?_eq_getElem j.2) (_, k) (List.getElem?_eq_getElem k.2) e)⟩
    obtain ⟨_, ex⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨_, ey⟩ := List.getElem?_eq_some_iff.mp hy
    exact h.getElem_inj_iff.mp (ex.trans (hxy.trans ey.symm))
  have hz := hl.comp .zipIdx
  simp only [e]
  exact .all hz (.all (up hz) (.imp (.pairEq (fstOf (sndOf .fst)) (fstOf .snd))
    (.eq (sndOf (sndOf .fst)) (sndOf .snd))))

end Checkable

/-! ### Boards as lists of black squares -/

-- A square as its row and its column.
private abbrev Square := ℕ × ℕ

-- The columns of the squares of `B` in row `r`.
private def row (B : List Square) (r : ℕ) : List ℕ :=
  B.flatMap fun b => if b.1 = r then [b.2] else []

-- The rows of the squares of `B` in column `c`.
private def col (B : List Square) (c : ℕ) : List ℕ :=
  B.flatMap fun b => if b.2 = c then [b.1] else []

private theorem mem_row {B : List Square} {r y : ℕ} : y ∈ row B r ↔ (r, y) ∈ B := by simp [row]

private theorem mem_col {B : List Square} {c x : ℕ} : x ∈ col B c ↔ (x, c) ∈ B := by simp [col]

-- The squares `p` and `q` share a side.
private def Touch (p q : Square) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

-- In a line of `n` squares with black squares at the positions `K`, the white run through
-- position `c` consists of the positions `a, …, b - 1`.
private def Run (K : List ℕ) (n c a b : ℕ) : Prop :=
  (a ≤ c ∧ c < b ∧ b ≤ n) ∧ (∀ x ∈ K, x < a ∨ b ≤ x) ∧ (a = 0 ∨ ∃ x ∈ K, x + 1 = a) ∧
    (b = n ∨ b ∈ K)

-- The square `p` lies on the board.
private def Inside (i : KurodokoInstance) (p : Square) : Prop := p.1 < i.2.1 ∧ p.2 < i.1

-- Every rule for the black squares `B` except connectivity. The number at a clue square is the
-- total length of its two white runs, the square itself counted once.
private def Rules (i : KurodokoInstance) (B : List Square) : Prop :=
  (∀ b ∈ B, Inside i b) ∧ (∀ q ∈ i.2.2, q.1 ∉ B) ∧ (∀ a ∈ B, ∀ b ∈ B, ¬Touch a b) ∧
    ∀ q ∈ i.2.2, ∃ a b s t, Run (row B q.1.1) i.1 q.1.2 a b ∧ Run (col B q.1.2) i.2.1 q.1.1 s t ∧
      b - a + (t - s) = q.2 + 1

-- With the black squares `B`, the square `p` of the board is white.
private def White (i : KurodokoInstance) (B : List Square) (p : Square) : Prop :=
  Inside i p ∧ p ∉ B

-- The white squares `p` and `q` share a side.
private def Step (i : KurodokoInstance) (B : List Square) (p q : Square) : Prop :=
  Touch p q ∧ White i B p ∧ White i B q

-- Some path of white squares joins `p` and `q`.
private def Linked (i : KurodokoInstance) (B : List Square) : Square → Square → Prop :=
  Relation.ReflTransGen (Step i B)

-- The black squares `B` satisfy every rule.
private def Solves (i : KurodokoInstance) (B : List Square) : Prop :=
  Rules i B ∧ ∀ p q, White i B p → White i B q → Linked i B p q

private theorem exists_run (K : List ℕ) {n c : ℕ} (hc : c < n) (hK : c ∉ K) :
    ∃ a b, Run K n c a b := by
  classical
  let P a := a = 0 ∨ ∃ x ∈ K, x + 1 = a
  have hex : ∃ b, c < b ∧ (b = n ∨ b ∈ K) := ⟨n, hc, .inl rfl⟩
  refine ⟨Nat.findGreatest P c, Nat.find hex, ⟨Nat.findGreatest_le c, (Nat.find_spec hex).1,
    Nat.find_min' hex ⟨hc, .inl rfl⟩⟩, fun x hx => ?_,
    Nat.findGreatest_spec (P := P) (Nat.zero_le c) (.inl rfl), (Nat.find_spec hex).2⟩
  rcases Nat.lt_trichotomy x c with h | rfl | h
  · exact .inl (Nat.le_findGreatest h (.inr ⟨x, hx, rfl⟩))
  · exact absurd hx hK
  · exact .inr (Nat.find_min' hex ⟨h, .inr hx⟩)

private def coords {h w : ℕ} (v : Fin h × Fin w) : Square := (v.1, v.2)

private theorem coords_injective {h w : ℕ} : Function.Injective (coords (h := h) (w := w)) :=
  fun u v e => by simpa [coords, Prod.ext_iff, Fin.ext_iff] using e

section Fin

variable {i : KurodokoInstance} {F : Finset (Fin i.2.1 × Fin i.1)} {B : List Square}

-- The number of squares visible from `v`, read off the two white runs through it.
private theorem visible_card (hF : ∀ v, v ∈ F ↔ coords v ∈ B) {v : Fin i.2.1 × Fin i.1}
    {a b s t : ℕ} (hr : Run (row B v.1) i.1 v.2 a b) (hc : Run (col B v.2) i.2.1 v.1 s t) :
    (Finset.univ.filter (Visible F v)).card + 1 = b - a + (t - s) := by
  have line {K : List ℕ} {n c a b y : ℕ} (h : Run K n c a b) (hy : y < n) :
      (∀ z, min c y ≤ z → z ≤ max c y → z ∉ K) ↔ a ≤ y ∧ y < b := by
    obtain ⟨⟨hac, hcb, hbn⟩, hK, ha, hb⟩ := h
    refine ⟨fun H => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ z hz₁ hz₂ hz => ?_⟩
    · by_contra hlt
      rcases ha with rfl | ⟨x, hx, rfl⟩
      · omega
      · exact H x (by omega) (by omega) hx
    · by_contra hle
      rcases hb with rfl | hb
      · omega
      · exact H b (by omega) (by omega) hb
    · have := hK z hz
      omega
  have conv {n : ℕ} (x y : Fin n) {P : Fin n → Prop} {Q : ℕ → Prop} (h : ∀ z : Fin n, P z ↔ Q z) :
      (∀ z, min x y ≤ z → z ≤ max x y → P z) ↔
        ∀ z : ℕ, min (x : ℕ) y ≤ z → z ≤ max (x : ℕ) y → Q z := by
    simp only [min_le_iff, le_max_iff, Fin.le_def]
    exact ⟨fun H z h₁ h₂ => (h ⟨z, by omega⟩).mp (H ⟨z, by omega⟩ h₁ h₂),
      fun H z h₁ h₂ => (h z).mpr (H z h₁ h₂)⟩
  have vis (u : Fin i.2.1 × Fin i.1) : Visible F v u ↔
      ((u.1 : ℕ) = v.1 ∧ a ≤ u.2 ∧ u.2 < b) ∨ ((u.2 : ℕ) = v.2 ∧ s ≤ u.1 ∧ u.1 < t) :=
    or_congr
      (and_congr Fin.ext_iff ((conv _ _ fun z => by rw [hF, mem_row]; rfl).trans (line hr u.2.2)))
      (and_congr Fin.ext_iff ((conv _ _ fun z => by rw [hF, mem_col]; rfl).trans (line hc u.1.2)))
  have image : (Finset.univ.filter (Visible F v)).image coords =
      {(v.1 : ℕ)} ×ˢ Finset.Ico a b ∪ Finset.Ico s t ×ˢ {(v.2 : ℕ)} := by
    ext ⟨x, y⟩
    have hb := hr.1.2.2
    have ht := hc.1.2.2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico, vis, coords, Prod.mk.injEq]
    constructor
    · rintro ⟨u, hu, rfl, rfl⟩
      omega
    · intro h
      exact ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), by dsimp only; omega, rfl, rfl⟩
  have inter : ({(v.1 : ℕ)} ×ˢ Finset.Ico a b) ∩ (Finset.Ico s t ×ˢ {(v.2 : ℕ)}) =
      {((v.1 : ℕ), (v.2 : ℕ))} := by
    ext ⟨x, y⟩
    have := hr.1
    have := hc.1
    simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico,
      Prod.mk.injEq]
    omega
  have card := Finset.card_union_add_card_inter ({(v.1 : ℕ)} ×ˢ Finset.Ico a b)
    (Finset.Ico s t ×ˢ {(v.2 : ℕ)})
  rw [inter, Finset.card_singleton] at card
  rw [← Finset.card_image_of_injective _ coords_injective, image]
  simpa using card

private theorem adj_iff (u v : Fin i.2.1 × Fin i.1) :
    (Grid i).Adj u v ↔ Touch (coords u) (coords v) := by
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Touch, coords, Fin.ext_iff]
  tauto

private theorem preconnected_iff (hF : ∀ v, v ∈ F ↔ coords v ∈ B) :
    ((Grid i).induce {v | v ∉ F}).Preconnected ↔
      ∀ p q, White i B p → White i B q → Linked i B p q := by
  let f (x : {v | v ∉ F}) : Square := coords x.1
  have white (x) : White i B (f x) := ⟨⟨x.1.1.2, x.1.2.2⟩, mt (hF _).mpr x.2⟩
  have lift {p} (hp : White i B p) : ∃ x, f x = p :=
    ⟨⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), mt (hF _).mp hp.2⟩, rfl⟩
  constructor
  · intro h p q hp hq
    obtain ⟨x, rfl⟩ := lift hp
    obtain ⟨y, rfl⟩ := lift hq
    exact Relation.ReflTransGen.lift f (fun a b hab => ⟨(adj_iff _ _).mp hab, white a, white b⟩)
      _ _ ((SimpleGraph.reachable_iff_reflTransGen x y).mp (h x y))
  · intro h x y
    have key (q : Square) (hq : Linked i B (f x) q) :
        ∀ y, f y = q → ((Grid i).induce {v | v ∉ F}).Reachable x y := by
      induction hq with
      | refl =>
        intro y hy
        rw [Subtype.ext (coords_injective hy)]
      | tail _ hs ih =>
        rintro y rfl
        obtain ⟨z, rfl⟩ := lift hs.2.1
        exact (ih z rfl).trans (SimpleGraph.Adj.reachable ((adj_iff _ _).mpr hs.1))
    exact key _ (h _ _ (white x) (white y)) y rfl

end Fin

-- The rules for sets of squares of the board and for lists of pairs of numbers agree.
private theorem feasible_iff {i : KurodokoInstance} (hw : WellFormed i) :
    KurodokoFeasible i ↔ ∃ B, Solves i B := by
  constructor
  · rintro ⟨F, clue, sep, conn, count⟩
    have hF (v) : v ∈ F ↔ coords v ∈ F.toList.map coords := by
      rw [List.mem_map_of_injective coords_injective, Finset.mem_toList]
    have hB {b} (hb : b ∈ F.toList.map coords) : ∃ v ∈ F, coords v = b := by simpa using hb
    refine ⟨F.toList.map coords, ⟨fun b hb => ?_, fun q hq hb => ?_, fun a ha b hb => ?_,
      fun q hq => ?_⟩, (preconnected_iff hF).mp conn⟩
    · obtain ⟨v, -, rfl⟩ := hB hb
      exact ⟨v.1.2, v.2.2⟩
    · obtain ⟨v, hv, e⟩ := hB hb
      exact clue q hq v e hv
    · obtain ⟨u, hu, rfl⟩ := hB ha
      obtain ⟨v, hv, rfl⟩ := hB hb
      exact mt (adj_iff u v).mpr (sep u hu v hv)
    · obtain ⟨hr, hc, -⟩ := hw.2.2.2 q hq
      let v : Fin i.2.1 × Fin i.1 := (⟨q.1.1, hr⟩, ⟨q.1.2, hc⟩)
      have hv := mt (hF v).mpr (clue q hq v rfl)
      obtain ⟨a, b, h⟩ := exists_run (row _ q.1.1) hc (mt mem_row.mp hv)
      obtain ⟨s, t, h'⟩ := exists_run (col _ q.1.2) hr (mt mem_col.mp hv)
      exact ⟨a, b, s, t, h, h', count q hq v rfl ▸ (visible_card hF h h').symm⟩
  · rintro ⟨B, ⟨-, clue, sep, count⟩, conn⟩
    let F : Finset (Fin i.2.1 × Fin i.1) := Finset.univ.filter fun v => coords v ∈ B
    have hF (v) : v ∈ F ↔ coords v ∈ B := by simp [F]
    refine ⟨F, fun q hq v e hv => clue q hq (e ▸ (hF v).mp hv), fun u hu v hv h =>
      sep _ ((hF u).mp hu) _ ((hF v).mp hv) ((adj_iff u v).mp h), (preconnected_iff hF).mpr conn,
      fun q hq v e => ?_⟩
    obtain ⟨a, b, s, t, h, h', hsum⟩ := count q hq
    rw [← e] at h h'
    exact Nat.succ.inj ((visible_card hF h h').trans hsum)

/-! ### Uncovering black squares -/

section Thin

variable {i : KurodokoInstance} {B D : List Square} {p q : Square}

private theorem Linked.symm (h : Linked i B p q) : Linked i B q p := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .head ⟨by have := hs.1; unfold Touch at *; omega, hs.2.symm⟩ ih

private theorem Linked.mono (hD : D ⊆ B) (h : Linked i B p q) : Linked i D p q :=
  Relation.ReflTransGen.mono (fun _ _ hs => ⟨hs.1, hs.2.imp (And.imp_right (mt (hD ·)))
    (And.imp_right (mt (hD ·)))⟩) _ _ h

-- When no two black squares are adjacent, turning some of them white keeps the white squares
-- linked.
private theorem linked_of_subset (hD : D ⊆ B) (sep : ∀ a ∈ B, ∀ b ∈ B, ¬Touch a b)
    (conn : ∀ p q, White i B p → White i B q → Linked i B p q) (hp : White i D p)
    (hq : White i D q) : Linked i D p q := by
  have leave {p q : Square} (hp : White i D p) (hq : White i D q) (hne : p ≠ q) :
      ∃ z, White i B z ∧ Linked i D p z := by
    by_cases hB : p ∈ B
    · obtain ⟨z, hz, ht⟩ : ∃ z, Inside i z ∧ Touch p z := by
        have h₁ := hp.1
        have h₂ := hq.1
        rw [ne_eq, Prod.ext_iff] at hne
        unfold Inside at *
        unfold Touch
        rcases Nat.lt_trichotomy p.1 q.1 with h | h | h
        · exact ⟨(p.1 + 1, p.2), by dsimp only; omega⟩
        · rcases Nat.lt_or_gt_of_ne fun e => hne ⟨h, e⟩ with h' | h'
          · exact ⟨(p.1, p.2 + 1), by dsimp only; omega⟩
          · exact ⟨(p.1, p.2 - 1), by dsimp only; omega⟩
        · exact ⟨(p.1 - 1, p.2), by dsimp only; omega⟩
      have hw : z ∉ B := fun h => sep p hB z h ht
      exact ⟨z, ⟨hz, hw⟩, .single ⟨ht, hp, hz, mt (hD ·) hw⟩⟩
    · exact ⟨p, ⟨hp.1, hB⟩, .refl⟩
  by_cases hne : p = q
  · exact hne ▸ .refl
  · obtain ⟨y, hy, hpy⟩ := leave hp hq hne
    obtain ⟨z, hz, hqz⟩ := leave hq hp (Ne.symm hne)
    exact hpy.trans (((conn y z hy hz).mono hD).trans hqz.symm)

private theorem Run.of_subset {K K' : List ℕ} {n c a b : ℕ} (h : Run K n c a b) (hs : K' ⊆ K)
    (ha : a - 1 ∈ K → a - 1 ∈ K') (hb : b ∈ K → b ∈ K') : Run K' n c a b := by
  refine ⟨h.1, fun x hx => h.2.1 x (hs hx), h.2.2.1.imp_right ?_, h.2.2.2.imp_right hb⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨x, ha hx, rfl⟩

-- At most four black squares for each clue suffice.
private theorem thin (h : Solves i B) : ∃ D, D.length ≤ 4 * i.2.2.length ∧ Solves i D := by
  obtain ⟨⟨inside, clue, sep, count⟩, conn⟩ := h
  have keep (q : Square × ℕ) : ∃ E : List Square, E.length ≤ 4 ∧ E ⊆ B ∧ (q ∈ i.2.2 →
      ∀ D, E ⊆ D → D ⊆ B → ∃ a b s t, Run (row D q.1.1) i.1 q.1.2 a b ∧
        Run (col D q.1.2) i.2.1 q.1.1 s t ∧ b - a + (t - s) = q.2 + 1) := by
    by_cases hq : q ∈ i.2.2
    · obtain ⟨a, b, s, t, h, h', hsum⟩ := count q hq
      let E := [(q.1.1, a - 1), (q.1.1, b), (s - 1, q.1.2), (t, q.1.2)]
      refine ⟨E.filter (· ∈ B), List.length_filter_le _ E, fun x hx => by
        simpa using (List.mem_filter.mp hx).2, fun _ D hE hD => ?_⟩
      have mem {x : Square} (h : x ∈ E) (hx : x ∈ B) : x ∈ D := hE (by simp [h, hx])
      exact ⟨a, b, s, t, h.of_subset (fun x hx => mem_row.mpr (hD (mem_row.mp hx)))
        (fun hx => mem_row.mpr (mem (by simp [E]) (mem_row.mp hx)))
        (fun hx => mem_row.mpr (mem (by simp [E]) (mem_row.mp hx))),
        h'.of_subset (fun x hx => mem_col.mpr (hD (mem_col.mp hx)))
        (fun hx => mem_col.mpr (mem (by simp [E]) (mem_col.mp hx)))
        (fun hx => mem_col.mpr (mem (by simp [E]) (mem_col.mp hx))), hsum⟩
    · exact ⟨[], by simp, by simp, fun h => absurd h hq⟩
  choose E hlen hsub hE using keep
  have hD : i.2.2.flatMap E ⊆ B := fun x hx =>
    let ⟨q, _, hx⟩ := List.mem_flatMap.mp hx
    hsub q hx
  refine ⟨i.2.2.flatMap E, ?_, ⟨fun b hb => inside b (hD hb), fun q hq hb => clue q hq (hD hb),
    fun a ha b hb => sep a (hD ha) b (hD hb), fun q hq => hE q hq _
      (fun x hx => List.mem_flatMap.mpr ⟨q, hq, hx⟩) hD⟩, fun p q => linked_of_subset hD sep conn⟩
  have h := List.sum_le_length_nsmul (i.2.2.map fun q => (E q).length) 4 fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact hlen q
  rw [List.length_flatMap, Nat.mul_comm]
  simpa using h

end Thin

/-! ### Certifying connectivity -/

-- The position `x` is not between `a` and `b`, ends included.
private def Apart (x a b : ℕ) : Prop := (x < a ∧ x < b) ∨ (a < x ∧ b < x)

-- The squares `p` and `q` are the ends of a horizontal or vertical segment that avoids `B`.
private def Clear (B : List Square) (p q : Square) : Prop :=
  (p.1 = q.1 ∧ ∀ y ∈ row B p.1, Apart y p.2 q.2) ∨ (p.2 = q.2 ∧ ∀ x ∈ col B p.2, Apart x p.1 q.1)

-- The positions `0` and `n`, and for each position in `K` that position and the next one.
private def cuts (n : ℕ) (K : List ℕ) : List ℕ := 0 :: n :: K.flatMap fun k => [k, k + 1]

-- The list `T` of ranked white squares, with root `s`, is a certificate of connectivity.
private def Traced (i : KurodokoInstance) (B : List Square) (s : Square)
    (T : List (Square × ℕ)) : Prop :=
  (∀ e ∈ T, White i B e.1) ∧ (∀ e ∈ T, e.1 = s ∨ ∃ f ∈ T, f.2 < e.2 ∧ Clear B e.1 f.1) ∧
    ∀ x ∈ cuts i.2.1 (B.map Prod.fst), ∀ y ∈ cuts i.1 (B.map Prod.snd), White i B (x, y) →
      ∃ e ∈ T, e.1 = (x, y)

-- The last position of `X` up to `x`.
private def snap (X : List ℕ) (x : ℕ) : ℕ := Nat.findGreatest (· ∈ X) x

section Snap

variable {n x k : ℕ} {K X : List ℕ}

private theorem snap_le : snap X x ≤ x := Nat.findGreatest_le x

private theorem le_snap {y : ℕ} (h : y ≤ x) (hy : y ∈ X) : y ≤ snap X x :=
  Nat.le_findGreatest h hy

private theorem snap_of_mem (h : x ∈ X) : snap X x = x := snap_le.antisymm (le_snap le_rfl h)

private theorem snap_mem : snap (cuts n K) x ∈ cuts n K :=
  Nat.findGreatest_spec (P := (· ∈ cuts n K)) (Nat.zero_le x) (by simp [cuts])

private theorem mem_cuts (hk : k ∈ K) : k ∈ cuts n K ∧ k + 1 ∈ cuts n K := by
  simp only [cuts, List.mem_cons, List.mem_flatMap]
  exact ⟨.inr (.inr ⟨k, hk, by simp⟩), .inr (.inr ⟨k, hk, by simp⟩)⟩

private theorem apart_snap (hk : k ∈ K) (hne : k ≠ x) : Apart k x (snap (cuts n K) x) := by
  have h₁ := snap_le (X := cuts n K) (x := x)
  by_contra h
  unfold Apart at h
  have h₂ := le_snap (x := x) (by omega) (mem_cuts (n := n) hk).2
  omega

private theorem apart_snap_snap (hk : k ∈ K) (h₁ : k ≠ snap (cuts n K) x)
    (h₂ : k ≠ snap (cuts n K) (x + 1)) :
    Apart k (snap (cuts n K) x) (snap (cuts n K) (x + 1)) := by
  have h₃ := snap_le (X := cuts n K) (x := x)
  have h₄ := snap_le (X := cuts n K) (x := x + 1)
  have h₅ : snap (cuts n K) x ≤ snap (cuts n K) (x + 1) := le_snap (by omega) snap_mem
  have hx : k ≠ x := by rintro rfl; exact h₁ (snap_of_mem (mem_cuts hk).1).symm
  have hx' : k ≠ x + 1 := by rintro rfl; exact h₂ (snap_of_mem (mem_cuts hk).1).symm
  have := apart_snap (n := n) hk hx
  unfold Apart at *
  omega

private theorem length_cuts : (cuts n K).length = 2 * K.length + 2 := by
  simp [cuts, List.length_flatMap, Nat.mul_comm]

end Snap

section Connect

variable {i : KurodokoInstance} {B : List Square} {p q : Square}

private theorem Clear.symm (h : Clear B p q) : Clear B q p :=
  h.imp (fun ⟨e, h⟩ => ⟨e.symm, e ▸ fun y hy => (h y hy).imp And.symm And.symm⟩)
    fun ⟨e, h⟩ => ⟨e.symm, e ▸ fun x hx => (h x hx).imp And.symm And.symm⟩

private theorem Clear.notMem (h : Clear B p q) : q ∉ B := by
  intro hq
  have irrefl {a b : ℕ} (h : Apart b a b) : False := by unfold Apart at h; omega
  rcases h with ⟨e, h⟩ | ⟨e, h⟩
  · exact irrefl (h q.2 (mem_row.mpr (e ▸ hq)))
  · exact irrefl (h q.1 (mem_col.mpr (e ▸ hq)))

private theorem linked_line (f : ℕ → Square) (hf : ∀ n, Touch (f n) (f (n + 1))) {a b : ℕ}
    (h : ∀ k, min a b ≤ k → k ≤ max a b → White i B (f k)) : Linked i B (f a) (f b) := by
  have forward {a b : ℕ} (hab : a ≤ b) (h : ∀ k, a ≤ k → k ≤ b → White i B (f k)) :
      Linked i B (f a) (f b) := by
    induction b, hab using Nat.le_induction with
    | base => exact .refl
    | succ b hab ih =>
      exact (ih fun k h₁ h₂ => h k h₁ (h₂.trans b.le_succ)).tail
        ⟨hf b, h b hab b.le_succ, h _ (hab.trans b.le_succ) le_rfl⟩
  rcases le_total a b with hab | hab
  · exact forward hab (by simpa [hab] using h)
  · exact (forward hab (by simpa [hab] using h)).symm

private theorem linked_of_clear (hp : Inside i p) (hq : Inside i q) (h : Clear B p q) :
    Linked i B p q := by
  have between {x a b : ℕ} (h₁ : min a b ≤ x) (h₂ : x ≤ max a b) (h : Apart x a b) : False := by
    unfold Apart at h
    omega
  obtain ⟨r, c⟩ := p
  obtain ⟨r', c'⟩ := q
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact linked_line (fun y => (r, y)) (fun y => .inl ⟨rfl, .inl rfl⟩) fun y h₁ h₂ =>
      ⟨⟨hp.1, h₂.trans_lt (max_lt hp.2 hq.2)⟩, fun hy => between h₁ h₂ (h y (mem_row.mpr hy))⟩
  · exact linked_line (fun x => (x, c)) (fun x => .inr ⟨rfl, .inl rfl⟩) fun x h₁ h₂ =>
      ⟨⟨h₂.trans_lt (max_lt hp.1 hq.1), hp.2⟩, fun hx => between h₁ h₂ (h x (mem_col.mpr hx))⟩

-- The first square of the cell of `p` when the cuts divide the board into rectangles.
private def corner (i : KurodokoInstance) (B : List Square) (p : Square) : Square :=
  (snap (cuts i.2.1 (B.map Prod.fst)) p.1, snap (cuts i.1 (B.map Prod.snd)) p.2)

private theorem inside_corner (hp : Inside i p) : Inside i (corner i B p) :=
  ⟨snap_le.trans_lt hp.1, snap_le.trans_lt hp.2⟩

private theorem mem_rows {c x : ℕ} (h : x ∈ col B c) : x ∈ B.map Prod.fst :=
  List.mem_map.mpr ⟨_, mem_col.mp h, rfl⟩

private theorem mem_cols {r y : ℕ} (h : y ∈ row B r) : y ∈ B.map Prod.snd :=
  List.mem_map.mpr ⟨_, mem_row.mp h, rfl⟩

-- The corner of a white square is white and linked to it.
private theorem linked_corner (hp : White i B p) :
    White i B (corner i B p) ∧ Linked i B p (corner i B p) := by
  let m : Square := ((corner i B p).1, p.2)
  have hm : Inside i m := ⟨(inside_corner hp.1).1, hp.1.2⟩
  have h : Clear B p m := .inr ⟨rfl, fun x hx => apart_snap (mem_rows hx) (by
    rintro rfl; exact hp.2 (mem_col.mp hx))⟩
  have h' : Clear B m (corner i B p) := .inl ⟨rfl, fun y hy => apart_snap (mem_cols hy) (by
    rintro rfl; exact h.notMem (mem_row.mp hy))⟩
  exact ⟨⟨inside_corner hp.1, h'.notMem⟩,
    (linked_of_clear hp.1 hm h).trans (linked_of_clear hm (inside_corner hp.1) h')⟩

-- No black square separates the corners of two white squares that share a side.
private theorem clear_corner (h : Step i B p q) : Clear B (corner i B p) (corner i B q) := by
  have across {r c : ℕ} (hp : corner i B (r, c) ∉ B) (hq : corner i B (r, c + 1) ∉ B) :
      Clear B (corner i B (r, c)) (corner i B (r, c + 1)) :=
    .inl ⟨rfl, fun y hy => apart_snap_snap (mem_cols hy) (by rintro rfl; exact hp (mem_row.mp hy))
      (by rintro rfl; exact hq (mem_row.mp hy))⟩
  have down {r c : ℕ} (hp : corner i B (r, c) ∉ B) (hq : corner i B (r + 1, c) ∉ B) :
      Clear B (corner i B (r, c)) (corner i B (r + 1, c)) :=
    .inr ⟨rfl, fun x hx => apart_snap_snap (mem_rows hx) (by rintro rfl; exact hp (mem_col.mp hx))
      (by rintro rfl; exact hq (mem_col.mp hx))⟩
  obtain ⟨ht, hp, hq⟩ := h
  have hp := (linked_corner hp).1.2
  have hq := (linked_corner hq).1.2
  obtain ⟨r, c⟩ := p
  obtain ⟨r', c'⟩ := q
  dsimp only [Touch] at ht
  rcases ht with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact across hp hq
  · exact (across hq hp).symm
  · exact down hp hq
  · exact (down hq hp).symm

-- A ranked list certifies connectivity.
private theorem linked_of_traced {s : Square} {T : List (Square × ℕ)} (h : Traced i B s T)
    (hp : White i B p) (hq : White i B q) : Linked i B p q := by
  obtain ⟨white, parent, cover⟩ := h
  have root (n : ℕ) : ∀ e ∈ T, e.2 = n → Linked i B e.1 s := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro e he rfl
      rcases parent e he with h | ⟨f, hf, hlt, hc⟩
      · exact h ▸ .refl
      · exact (linked_of_clear (white e he).1 (white f hf).1 hc).trans (ih _ hlt f hf rfl)
  have reach {p : Square} (hp : White i B p) : Linked i B p s := by
    obtain ⟨hw, h⟩ := linked_corner hp
    obtain ⟨e, he, h' : e.1 = corner i B p⟩ := cover _ snap_mem _ snap_mem hw
    exact h.trans (h' ▸ root _ e he rfl)
  exact (reach hp).trans (reach hq).symm

-- Connectivity has a certificate of polynomial size, with ranks by distance in the graph of
-- clear segments between corners.
private theorem exists_traced (h : ∀ p q, White i B p → White i B q → Linked i B p q) :
    ∃ s T, Traced i B s T ∧ T.length ≤ (2 * B.length + 2) ^ 2 ∧
      (∀ e ∈ T, e.2 ≤ (2 * B.length + 2) ^ 2) ∧ (Inside i s ∨ s = (0, 0)) := by
  classical
  let V : List Square := (cuts i.2.1 (B.map Prod.fst) ×ˢ cuts i.1 (B.map Prod.snd)).filter
    fun p => White i B p
  have mem {p : Square} : p ∈ V ↔ (p.1 ∈ cuts i.2.1 (B.map Prod.fst) ∧
      p.2 ∈ cuts i.1 (B.map Prod.snd)) ∧ White i B p := by
    rw [List.mem_filter, decide_eq_true_iff, ← List.pair_mem_product]
    rfl
  have len : V.length ≤ (2 * B.length + 2) ^ 2 := by
    refine (List.length_filter_le _ _).trans ?_
    simp [List.length_product, length_cuts, sq]
  rcases V.eq_nil_or_concat with hV | ⟨V', s, hV⟩
  · exact ⟨(0, 0), [], ⟨by simp, by simp, fun x hx y hy hw =>
      absurd (mem.mpr ⟨⟨hx, hy⟩, hw⟩) (by simp [hV])⟩, by simp, by simp, .inr rfl⟩
  have hs : s ∈ V := by simp [hV]
  let H : SimpleGraph {p // p ∈ V} := .fromRel fun p q => Clear B p q
  have corner_mem {p : Square} (hp : White i B p) : corner i B p ∈ V :=
    mem.mpr ⟨⟨snap_mem, snap_mem⟩, (linked_corner hp).1⟩
  have reach {p q : Square} (hp : White i B p) (h : Linked i B p q) (hq : White i B q) :
      H.Reachable ⟨_, corner_mem hp⟩ ⟨_, corner_mem hq⟩ := by
    induction h with
    | refl => exact .refl _
    | @tail b c _ hs ih =>
      refine (ih hs.2.1).trans ?_
      by_cases e : corner i B b = corner i B c
      · simp only [e, SimpleGraph.Reachable.refl]
      · exact SimpleGraph.Adj.reachable ⟨by simpa using e, .inl (clear_corner hs)⟩
  have conn : H.Connected := by
    have : Nonempty {p // p ∈ V} := ⟨⟨s, hs⟩⟩
    refine ⟨fun x y => ?_⟩
    have hx := mem.mp x.2
    have hy := mem.mp y.2
    simpa [corner, snap_of_mem hx.1.1, snap_of_mem hx.1.2, snap_of_mem hy.1.1,
      snap_of_mem hy.1.2] using reach hx.2 (h _ _ hx.2 hy.2) hy.2
  refine ⟨s, V.attach.map fun p => (p.1, H.dist ⟨s, hs⟩ p), ⟨?_, ?_, fun x hx y hy hw =>
    ⟨_, List.mem_map.mpr ⟨⟨(x, y), mem.mpr ⟨⟨hx, hy⟩, hw⟩⟩, V.mem_attach _, rfl⟩, rfl⟩⟩,
    by simpa using len, ?_, .inl (mem.mp hs).2.1⟩ <;> intro e he <;>
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
  · exact (mem.mp p.2).2
  · refine or_iff_not_imp_left.mpr fun hne => ?_
    obtain ⟨q, ha, hq⟩ := SimpleGraph.exists_parent conn (s := ⟨s, hs⟩) (v := p)
      (mt (congrArg Subtype.val) hne)
    exact ⟨_, List.mem_map.mpr ⟨q, V.mem_attach q, rfl⟩, Nat.lt_of_succ_le hq.le,
      ha.2.elim id Clear.symm⟩
  · obtain ⟨w, hw, hl⟩ := (conn.preconnected ⟨s, hs⟩ p).exists_path_of_dist
    have card : Fintype.card {p // p ∈ V} ≤ V.length := by
      rw [Fintype.card_of_subtype V.toFinset fun _ => List.mem_toFinset]
      exact V.toFinset_card_le
    exact (hl ▸ hw.length_lt.le).trans (card.trans len)

end Connect

/-! ### The verifier -/

-- The black squares, the root and the ranked white squares.
private abbrev Certificate := List Square × Square × List (Square × ℕ)

private def Passes (z : KurodokoInstance × Certificate) : Prop :=
  WellFormed z.1 ∧ Rules z.1 z.2.1 ∧ Traced z.1 z.2.1 z.2.2.1 z.2.2.2

private theorem sound {z : KurodokoInstance × Certificate} (h : Passes z) :
    WellFormed z.1 ∧ KurodokoFeasible z.1 :=
  ⟨h.1, (feasible_iff h.1).mpr ⟨_, h.2.1, fun _ _ => linked_of_traced h.2.2⟩⟩

private theorem exists_certificate {x : List Bool} {i : KurodokoInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : KurodokoFeasible i) :
    ∃ c : Certificate, Passes (i, c) ∧ (bitEncode c).length ≤ 19 * (8 * x.length + 4) ^ 4 := by
  obtain ⟨B, hB⟩ := (feasible_iff hw).mp hf
  obtain ⟨D, hD, hsolves⟩ := thin hB
  obtain ⟨s, T, hT, hTl, hTd, hs⟩ := exists_traced hsolves.2
  refine ⟨(D, s, T), ⟨hw, hsolves.1, hT⟩, ?_⟩
  obtain ⟨w, h, C⟩ := i
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂
  have l₁ := length_frames x
  have l₂ := length_frames (afterFrame x)
  have hwl : w.size ≤ x.length + 1 := by
    rw [← Option.some.inj h₁]
    exact (size_decodeNat_le _).trans (by omega)
  have hhl : h.size ≤ x.length + 1 := by
    rw [← Option.some.inj h₂]
    exact (size_decodeNat_le _).trans (by omega)
  have hC : C.length ≤ x.length := (decoded_list_length_le h₃).trans (by omega)
  dsimp only at hD
  generalize hN : 8 * x.length + 4 = N
  have square {p : Square} (hp : Inside (w, h, C) p) : (bitEncode p).length ≤ N := by
    have := Nat.size_le_size hp.1.le
    have := Nat.size_le_size hp.2.le
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only at *
    omega
  have hpow : (2 * D.length + 2) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have lD : (bitEncode D).length ≤ N * (2 * N + 1) :=
    (length_encode_list_le N D fun b hb => square (hsolves.1.1 b hb)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have ls : (bitEncode s).length ≤ N := by
    rcases hs with hs | rfl
    · exact square hs
    · rw [BinaryNatEncoding.bitEncode_pair_nat_length, Nat.size_zero]
      omega
  have lT : (bitEncode T).length ≤ N ^ 2 * (2 * (2 * N + 1 + N ^ 2) + 1) := by
    refine (length_encode_list_le _ T fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (hTl.trans hpow))
    have := square (hT.1 e he).1
    have := hTd e he
    have : e.2.size ≤ e.2 := Nat.size_le.mpr Nat.lt_two_pow_self
    change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  change (delimit (bitEncode D) ++ (delimit (bitEncode s) ++ bitEncode T)).length ≤ _
  simp only [List.length_append, length_delimit]
  have pow (k : ℕ) (hk : k ≤ 4) : N ^ k ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) hk
  linarith [pow 0 (by decide), pow 1 (by decide), pow 2 (by decide), pow 3 (by decide)]

/-! ### Polynomial time -/

section Poly

variable {α : Type} [BitstringEncoding α] {i : α → KurodokoInstance} {B : α → List Square}
  {p q : α → Square} {n c a b m : α → ℕ} {K : α → List ℕ}

private theorem polyRow (hB : PolyRaw B) (hc : PolyRaw c) : PolyRaw fun x => row (B x) (c x) :=
  hB.listFlatMap (f := fun x (b : Square) => if b.1 = c x then [b.2] else [])
    ((PolyRaw.ite (((fstOf .snd).pair (up hc)).comp .natEq) (.singleton (sndOf .snd)) .nil).congr
      fun _ => by simp)

private theorem polyCol (hB : PolyRaw B) (hc : PolyRaw c) : PolyRaw fun x => col (B x) (c x) :=
  hB.listFlatMap (f := fun x (b : Square) => if b.2 = c x then [b.1] else [])
    ((PolyRaw.ite (((sndOf .snd).pair (up hc)).comp .natEq) (.singleton (fstOf .snd)) .nil).congr
      fun _ => by simp)

private theorem polyCuts (hn : PolyRaw n) (hK : PolyRaw K) : PolyRaw fun x => cuts (n x) (K x) :=
  .cons (.const 0) (.cons hn (hK.listFlatMap (f := fun _ k => [k, k + 1])
    (.cons .snd (.singleton (PolyRaw.snd.comp .succ)))))

private theorem checkable_white (hi : PolyRaw i) (hB : PolyRaw B) (hp : PolyRaw p) :
    Checkable fun x => White (i x) (B x) (p x) :=
  .and (.and (.lt (fstOf hp) (fstOf (sndOf hi))) (.lt (sndOf hp) (fstOf hi)))
    (.not (.mem hB (.pairEq .snd (up hp))))

private theorem checkable_touch (hp : PolyRaw p) (hq : PolyRaw q) :
    Checkable fun x => Touch (p x) (q x) :=
  .or (.and (.eq (fstOf hp) (fstOf hq)) (.or (.eq ((sndOf hp).comp .succ) (sndOf hq))
    (.eq ((sndOf hq).comp .succ) (sndOf hp)))) (.and (.eq (sndOf hp) (sndOf hq))
      (.or (.eq ((fstOf hp).comp .succ) (fstOf hq)) (.eq ((fstOf hq).comp .succ) (fstOf hp))))

private theorem checkable_run (hK : PolyRaw K) (hn : PolyRaw n) (hc : PolyRaw c) (ha : PolyRaw a)
    (hb : PolyRaw b) : Checkable fun x => Run (K x) (n x) (c x) (a x) (b x) :=
  .and (.and (.le ha hc) (.and (.lt hc hb) (.le hb hn))) (.and
    (.all hK (.or (.lt .snd (up ha)) (.le (up hb) .snd))) (.and
      (.or (.eq ha (.const 0)) (.any hK (.eq (PolyRaw.snd.comp .succ) (up ha))))
      (.or (.eq hb hn) (.mem hK (.eq .snd (up hb))))))

-- The ends of a run are cut positions, so finitely many candidates suffice.
private theorem checkable_runs {K' : α → List ℕ} {n' c' : α → ℕ} (hK : PolyRaw K)
    (hn : PolyRaw n) (hc : PolyRaw c) (hK' : PolyRaw K') (hn' : PolyRaw n') (hc' : PolyRaw c')
    (hm : PolyRaw m) :
    Checkable fun x => ∃ a b s t, Run (K x) (n x) (c x) a b ∧ Run (K' x) (n' x) (c' x) s t ∧
      b - a + (t - s) = m x + 1 := by
  have ends {K : List ℕ} {n c a b : ℕ} (h : Run K n c a b) : a ∈ cuts n K ∧ b ∈ cuts n K := by
    obtain ⟨-, -, ha, hb⟩ := h
    constructor
    · rcases ha with rfl | ⟨x, hx, rfl⟩
      · simp [cuts]
      · exact (mem_cuts hx).2
    · rcases hb with rfl | hb
      · simp [cuts]
      · exact (mem_cuts hb).1
  have e (x : α) : (∃ a b s t, Run (K x) (n x) (c x) a b ∧ Run (K' x) (n' x) (c' x) s t ∧
        b - a + (t - s) = m x + 1) ↔
      ∃ a ∈ cuts (n x) (K x), ∃ b ∈ cuts (n x) (K x), ∃ s ∈ cuts (n' x) (K' x),
        ∃ t ∈ cuts (n' x) (K' x), Run (K x) (n x) (c x) a b ∧ Run (K' x) (n' x) (c' x) s t ∧
          b - a + (t - s) = m x + 1 :=
    ⟨fun ⟨a, b, s, t, h, h', hm⟩ => ⟨a, (ends h).1, b, (ends h).2, s, (ends h').1, t,
      (ends h').2, h, h', hm⟩, fun ⟨a, _, b, _, s, _, t, _, h⟩ => ⟨a, b, s, t, h⟩⟩
  have X := polyCuts hn hK
  have Y := polyCuts hn' hK'
  have a := sndOf (fstOf (fstOf (PolyRaw.fst (α := (((α × ℕ) × ℕ) × ℕ)) (β := ℕ))))
  have b := sndOf (fstOf (PolyRaw.fst (α := (((α × ℕ) × ℕ) × ℕ)) (β := ℕ)))
  have s := sndOf (PolyRaw.fst (α := (((α × ℕ) × ℕ) × ℕ)) (β := ℕ))
  simp only [e]
  exact .any X (.any (up X) (.any (up (up Y)) (.any (up (up (up Y))) (.and
    (checkable_run (up (up (up (up hK)))) (up (up (up (up hn)))) (up (up (up (up hc)))) a b) (.and
    (checkable_run (up (up (up (up hK')))) (up (up (up (up hn')))) (up (up (up (up hc')))) s .snd)
    (.eq ((b.natSub a).natAdd (PolyRaw.snd.natSub s)) ((up (up (up (up hm)))).comp .succ)))))))

private theorem checkable_wellFormed (hi : PolyRaw i) : Checkable fun x => WellFormed (i x) :=
  .and (.lt (.const 0) (fstOf hi)) (.and (.lt (.const 0) (fstOf (sndOf hi))) (.and
    (.nodup ((sndOf (sndOf hi)).listMap (f := fun _ => Prod.fst) (fstOf .snd)))
    (.all (sndOf (sndOf hi)) (.and (.lt (fstOf (fstOf .snd)) (up (fstOf (sndOf hi)))) (.and
      (.lt (sndOf (fstOf .snd)) (up (fstOf hi))) (.and (.le (.const 1) (sndOf .snd))
        (.le (sndOf .snd) (up (((fstOf hi).natAdd (fstOf (sndOf hi))).natSub (.const 1))))))))))

private theorem checkable_rules (hi : PolyRaw i) (hB : PolyRaw B) :
    Checkable fun x => Rules (i x) (B x) :=
  .and (.all hB (.and (.lt (fstOf .snd) (up (fstOf (sndOf hi)))) (.lt (sndOf .snd)
    (up (fstOf hi))))) (.and
    (.all (sndOf (sndOf hi)) (.not (.mem (up hB) (.pairEq .snd (fstOf (sndOf .fst)))))) (.and
    (.all hB (.all (up hB) (.not (checkable_touch (sndOf .fst) .snd))))
    (.all (sndOf (sndOf hi)) (checkable_runs (polyRow (up hB) (fstOf (fstOf .snd)))
      (up (fstOf hi)) (sndOf (fstOf .snd)) (polyCol (up hB) (sndOf (fstOf .snd)))
      (up (fstOf (sndOf hi))) (fstOf (fstOf .snd)) (sndOf .snd)))))

private theorem checkable_clear (hB : PolyRaw B) (hp : PolyRaw p) (hq : PolyRaw q) :
    Checkable fun x => Clear (B x) (p x) (q x) := by
  have apart {β : Type} [BitstringEncoding β] {x a b : β → ℕ} (hx : PolyRaw x) (ha : PolyRaw a)
      (hb : PolyRaw b) : Checkable fun y => Apart (x y) (a y) (b y) :=
    .or (.and (.lt hx ha) (.lt hx hb)) (.and (.lt ha hx) (.lt hb hx))
  exact .or (.and (.eq (fstOf hp) (fstOf hq)) (.all (polyRow hB (fstOf hp))
    (apart .snd (up (sndOf hp)) (up (sndOf hq))))) (.and (.eq (sndOf hp) (sndOf hq))
    (.all (polyCol hB (sndOf hp)) (apart .snd (up (fstOf hp)) (up (fstOf hq)))))

private theorem checkable_traced {s : α → Square} {T : α → List (Square × ℕ)} (hi : PolyRaw i)
    (hB : PolyRaw B) (hs : PolyRaw s) (hT : PolyRaw T) :
    Checkable fun x => Traced (i x) (B x) (s x) (T x) :=
  have rows := polyCuts (fstOf (sndOf hi)) (hB.listMap (f := fun _ => Prod.fst) (fstOf .snd))
  have cols := polyCuts (fstOf hi) (hB.listMap (f := fun _ => Prod.snd) (sndOf .snd))
  .and (.all hT (checkable_white (up hi) (up hB) (fstOf .snd))) (.and
    (.all hT (.or (.pairEq (fstOf .snd) (up hs)) (.any (up hT) (.and
      (.lt (sndOf .snd) (sndOf (sndOf .fst)))
      (checkable_clear (up (up hB)) (fstOf (sndOf .fst)) (fstOf .snd))))))
    (.all rows (.all (up cols) (.imp
      (checkable_white (up (up hi)) (up (up hB)) ((sndOf .fst).pair .snd))
      (.any (up (up hT)) (.pairEq (fstOf .snd) ((sndOf (fstOf .fst)).pair (sndOf .fst))))))))

end Poly

private theorem checkable_passes : Checkable Passes :=
  .and (checkable_wellFormed .fst) (.and (checkable_rules .fst (fstOf .snd))
    (checkable_traced .fst (fstOf .snd) (fstOf (sndOf .snd)) (sndOf (sndOf .snd))))

private theorem readable :
    PolyCanonical (KurodokoInstance × Certificate) ∧
      PolyDecodable (KurodokoInstance × Certificate) := by
  have prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
      (a : PolyCanonical α ∧ PolyDecodable α) (b : PolyCanonical β ∧ PolyDecodable β) :
      PolyCanonical (α × β) ∧ PolyDecodable (α × β) :=
    ⟨polyCanonical_prod a.1 b.1, polyDecodable_prod a.2 b.2⟩
  have list {α : Type} [BitstringEncoding α] (a : PolyCanonical α ∧ PolyDecodable α) :
      PolyCanonical (List α) ∧ PolyDecodable (List α) :=
    ⟨polyCanonical_list a.1, polyDecodable_list a.2⟩
  have nat := And.intro polyCanonical_nat polyDecodable_nat
  have marked := list (prod (prod nat nat) nat)
  exact prod (prod nat (prod nat marked)) (prod (list (prod nat nat)) (prod (prod nat nat) marked))

/-- **KURODOKO (KUROMASU) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kurodoko_mem_NP :
    kurodokoDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, spec⟩ := checkable_passes
  have join : PolyRaw fun q : List Bool × List Bool => delimit q.1 ++ q.2 :=
    .append (PolyRaw.fst.comp (.of_bits StreamScan.polyDelimit)) .snd
  have verifier := join.comp (.of_bits (PolyRaw.decodeElim readable.1 readable.2 ht false))
  refine ⟨.C 19 * (.C 8 * .X + .C 4) ^ 4, _, verifier.isPolyTime, fun x => ?_⟩
  have parts (w : List Bool) : bitDecode (α := KurodokoInstance × Certificate) (delimit x ++ w) =
      (bitDecode x).bind fun i => (bitDecode w).map fun c => (i, c) := by
    rw [bitDecode_prod_eq, undelimit_delimit]
    rfl
  simp only [parts]
  cases hx : bitDecode (α := KurodokoInstance) x with
  | none => simp [kurodokoDec, hx]
  | some i =>
    simp only [kurodokoDec, hx, decide_eq_true_eq, Option.bind_some]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := exists_certificate hx hw hf
      exact ⟨bitEncode c, by simpa using hl, by simpa using (spec _).mpr hc⟩
    · rintro ⟨w, -, hw⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [hc] at hw
      | some c => exact sound (z := (i, c)) ((spec _).mp (by simpa [hc] using hw))

end MetaMathlibExt.Complexity.NPComplete.Kurodoko
