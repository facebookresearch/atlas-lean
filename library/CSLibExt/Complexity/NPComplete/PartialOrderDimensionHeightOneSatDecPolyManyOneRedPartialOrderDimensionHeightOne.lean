/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionHeightOneDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to partial order dimension for height-one orders

For each fixed `K ≥ 4`, the reduction from SAT passes through graph 3-colorability.
Two incomparable lower-upper pairs at each graph vertex use two of the three available
orders. The remaining order gives the vertex its color. Each edge has two further pairs
which must use the remaining orders at its endpoints and must be reversed in different
orders. Additional pairs reserve all orders beyond the three used for coloring.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionHeightOne

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

private abbrev Color := Fin 3
private abbrev Slot := Fin 2

private inductive Cell (n m : ℕ)
  | vertex (v : Fin n) (i : Slot)
  | edge (e : Fin m) (i : Slot)
  deriving DecidableEq

private def cross {n m : ℕ} (endpt : Fin m → Slot → Fin n) :
    Cell n m → Cell n m → Prop
  | .vertex v i, .vertex w j => v = w ∧ i ≠ j
  | .vertex _ _, .edge _ _ => True
  | .edge e i, .vertex w _ => endpt e i = w
  | .edge e i, .edge f j => e < f ∨ e = f ∧ i ≠ j

private instance instDecidableCross {n m : ℕ} (endpt : Fin m → Slot → Fin n)
    (x y : Cell n m) : Decidable (cross endpt x y) := by
  cases x <;> cases y <;> dsimp [cross] <;> infer_instance

private abbrev Key := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

private def key (a b c d : ℕ) : Key :=
  toLex (a, toLex (b, toLex (c, d)))

private theorem key_lt (a b c d a' b' c' d' : ℕ) :
    key a b c d < key a' b' c' d' ↔
      a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (c < c' ∨ c = c' ∧ d < d')) := by
  simp only [key, Prod.Lex.toLex_lt_toLex]

private def firstColor (c : Color) : Color := c + 1

private def orderIndex {n : ℕ} (c d : Color) (v : Fin n) : ℕ :=
  if c = firstColor d then v.val else n - v.val

private def chosenSlot (c d : Color) : Slot :=
  if c = firstColor d then 0 else 1

private theorem firstColor_ne (d : Color) : firstColor d ≠ d := by
  fin_cases d <;> decide

private theorem nextColor (d : Color) : ∃ c : Color, c ≠ d ∧ c ≠ firstColor d := by
  fin_cases d <;> decide

private theorem slot_color (d : Color) (i : Slot) :
    ∃ c : Color, c ≠ d ∧ chosenSlot c d = i := by
  fin_cases d <;> fin_cases i <;> decide

private theorem orderIndex_separates {n : ℕ} {v w : Fin n} (h : v ≠ w) (d : Color) :
    ∃ c : Color, c ≠ d ∧ orderIndex c d w < orderIndex c d v := by
  rcases lt_or_gt_of_ne h with hvw | hwv
  · obtain ⟨c, hc, hc'⟩ := nextColor d
    refine ⟨c, hc, ?_⟩
    simp only [orderIndex, hc', ite_false]
    have hval : v.val < w.val := hvw
    omega
  · exact ⟨firstColor d, firstColor_ne d, by simpa [orderIndex] using hwv⟩

private def vertexKey {n : ℕ} (g : Fin n → Color) (c : Color) (v : Fin n) (r : ℕ) : Key :=
  key 1 (g v).val (orderIndex c (g v) v) r

private def lowKey {n m : ℕ} (endpt : Fin m → Slot → Fin n) (g : Fin n → Color)
    (c : Color) : Cell n m → Key
  | .vertex v i =>
      if c = g v then key 2 0 0 0
      else vertexKey g c v (if i = chosenSlot c (g v) then 3 else 1)
  | .edge e i =>
      if c = g (endpt e i) then key 3 e.val 0 2
      else vertexKey g c (endpt e i) 0

private def highKey {n m : ℕ} (endpt : Fin m → Slot → Fin n) (g : Fin n → Color)
    (c : Color) : Cell n m → Key
  | .vertex v i =>
      if c = g v then key 4 0 0 0
      else vertexKey g c v (if i = chosenSlot c (g v) then 2 else 4)
  | .edge e i => key 3 e.val 0 (if c = g (endpt e i) then 1 else 3)

private theorem cross_preserved {n m : ℕ} {endpt : Fin m → Slot → Fin n}
    {g : Fin n → Color} (good : ∀ e, g (endpt e 0) ≠ g (endpt e 1))
    (c : Color) {x y : Cell n m} (h : cross endpt x y) :
    lowKey endpt g c x < highKey endpt g c y := by
  cases x with
  | vertex v i =>
    cases y with
    | vertex w j =>
      obtain ⟨rfl, hij⟩ := h
      simp only [lowKey, highKey, vertexKey]
      split_ifs <;> simp_all [key_lt]
    | edge e j =>
      simp only [lowKey, highKey, vertexKey]
      split_ifs <;> simp [key_lt]
  | edge e i =>
    cases y with
    | vertex w j =>
      have hw : endpt e i = w := h
      subst w
      simp only [lowKey, highKey, vertexKey]
      split_ifs <;> simp [key_lt]
    | edge f j =>
      rcases (show e < f ∨ e = f ∧ i ≠ j from h) with hef | ⟨rfl, hij⟩
      · have hv : e.val < f.val := hef
        simp only [lowKey, highKey, vertexKey]
        split_ifs <;> simp [key_lt, hv]
      · have hcolor : g (endpt e i) ≠ g (endpt e j) := by
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact good e
          · exact (good e).symm
          · exact (hij rfl).elim
        by_cases hsel : c = g (endpt e i)
        · simp [lowKey, highKey, hsel, hcolor, key_lt]
        · simp only [lowKey, highKey, vertexKey, hsel, ite_false]
          split_ifs <;> simp [key_lt]

private theorem cross_reversed {n m : ℕ} {endpt : Fin m → Slot → Fin n}
    {g : Fin n → Color} {x y : Cell n m} (h : ¬ cross endpt x y) :
    ∃ c : Color, highKey endpt g c y < lowKey endpt g c x := by
  have offBlock {v w : Fin n} (hvw : v ≠ w) :
      ∃ c : Color, c ≠ g w ∧
        (c = g v ∨ g v = g w ∧ orderIndex c (g w) w < orderIndex c (g v) v) := by
    by_cases heq : g v = g w
    · obtain ⟨c, hc, hlt⟩ := orderIndex_separates hvw (g w)
      exact ⟨c, hc, Or.inr ⟨heq, by simpa only [heq] using hlt⟩⟩
    · exact ⟨g v, heq, Or.inl rfl⟩
  cases x with
  | vertex v i =>
    cases y with
    | vertex w j =>
      by_cases hvw : v = w
      · subst w
        have hij : i = j := by simpa [cross] using h
        subst j
        obtain ⟨c, hc, hi⟩ := slot_color (g v) i
        exact ⟨c, by simp [lowKey, highKey, vertexKey, hc, hi.symm, key_lt]⟩
      · obtain ⟨c, hc, heq | ⟨heq, hlt⟩⟩ := offBlock hvw
        · subst c
          exact ⟨g v, by simp [lowKey, highKey, vertexKey, hc, key_lt]⟩
        · have hcv : c ≠ g v := by rwa [heq]
          refine ⟨c, ?_⟩
          simp only [lowKey, highKey, vertexKey, hc, hcv, ite_false]
          exact (key_lt ..).2 (Or.inr ⟨rfl, Or.inr ⟨congrArg Fin.val heq.symm, Or.inl hlt⟩⟩)
    | edge e j => exact (h trivial).elim
  | edge e i =>
    cases y with
    | vertex w j =>
      obtain ⟨c, hc, heq | ⟨heq, hlt⟩⟩ := offBlock (show endpt e i ≠ w from h)
      · subst c
        exact ⟨g (endpt e i), by simp [lowKey, highKey, vertexKey, hc, key_lt]⟩
      · have hcv : c ≠ g (endpt e i) := by rwa [heq]
        refine ⟨c, ?_⟩
        simp only [lowKey, highKey, vertexKey, hc, hcv, ite_false]
        exact (key_lt ..).2 (Or.inr ⟨rfl, Or.inr ⟨congrArg Fin.val heq.symm, Or.inl hlt⟩⟩)
    | edge f j =>
      refine ⟨g (endpt e i), ?_⟩
      have hef : f < e ∨ e = f ∧ i = j := by
        simp only [cross, not_or, not_and, not_not] at h
        rcases lt_or_eq_of_le (le_of_not_gt h.1) with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq.symm, h.2 heq.symm⟩
      rcases hef with hlt | ⟨rfl, rfl⟩
      · have hv : f.val < e.val := hlt
        simp [lowKey, highKey, key_lt, hv]
      · simp [lowKey, highKey, key_lt]

private abbrev PairLabel (n m r : ℕ) := Cell n m ⊕ Fin r

private abbrev Vertex (n m r : ℕ) := PairLabel n m r × Bool

private def lower {n m r : ℕ} (x : PairLabel n m r) : Vertex n m r := (x, false)

private def upper {n m r : ℕ} (x : PairLabel n m r) : Vertex n m r := (x, true)

private def comparison {n m r : ℕ} (endpt : Fin m → Slot → Fin n) :
    PairLabel n m r → PairLabel n m r → Prop
  | .inl x, .inl y => cross endpt x y
  | .inr x, .inr y => x ≠ y
  | .inl _, .inr _ | .inr _, .inl _ => True

private instance instDecidableComparison {n m r : ℕ} (endpt : Fin m → Slot → Fin n)
    (x y : PairLabel n m r) : Decidable (comparison endpt x y) := by
  cases x <;> cases y <;> dsimp [comparison] <;> infer_instance

private def relation {n m r : ℕ} (endpt : Fin m → Slot → Fin n)
    (x y : Vertex n m r) : Prop :=
  x.2 = false ∧ y.2 = true ∧ comparison endpt x.1 y.1

private instance instDecidableRelation {n m r : ℕ} (endpt : Fin m → Slot → Fin n)
    (x y : Vertex n m r) : Decidable (relation endpt x y) := by
  unfold relation
  infer_instance

private theorem no_diagonal {n m r : ℕ} (endpt : Fin m → Slot → Fin n)
    (x : PairLabel n m r) : ¬ relation endpt (lower x) (upper x) := by
  rcases x with (⟨v, i⟩ | ⟨e, i⟩) | j <;>
    simp [relation, lower, upper, comparison, cross]

private theorem adjacent_vertex_slots {n m : ℕ} (endpt : Fin m → Slot → Fin n)
    (v : Fin n) : cross endpt (.vertex v 0) (.vertex v 1) ∧
      cross endpt (.vertex v 1) (.vertex v 0) :=
  ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩

private theorem adjacent_edge_slots {n m : ℕ} (endpt : Fin m → Slot → Fin n)
    (e : Fin m) : cross endpt (.edge e 0) (.edge e 1) ∧
      cross endpt (.edge e 1) (.edge e 0) :=
  ⟨Or.inr ⟨rfl, by decide⟩, Or.inr ⟨rfl, by decide⟩⟩

private def third (a b : Color) : Color :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private theorem eq_third {a b c : Color} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    c = third a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [third]

private theorem extractColoring {n m r k N : ℕ} {endpt : Fin m → Slot → Fin n}
    (hk : k ≤ r + 3) (f : Fin k → Vertex n m r → Fin N)
    (hreal : ∀ x y, relation endpt x y ↔ ∀ j, f j x < f j y) :
    ∃ g : Fin n → Color, ∀ e, g (endpt e 0) ≠ g (endpt e 1) := by
  classical
  have reversal (x : PairLabel n m r) : ∃ j, f j (upper x) ≤ f j (lower x) := by
    simpa only [not_forall, not_lt] using mt (hreal (lower x) (upper x)).2 (no_diagonal endpt x)
  choose paint hp using reversal
  have conflict {x y : PairLabel n m r} (hxy : comparison endpt x y)
      (hyx : comparison endpt y x) : paint x ≠ paint y := by
    intro h
    have h₁ := (hreal (lower x) (upper y)).1 ⟨rfl, rfl, hxy⟩ (paint x)
    have h₂ := (hreal (lower y) (upper x)).1 ⟨rfl, rfl, hyx⟩ (paint y)
    have h₃ := hp x
    have h₄ := hp y
    rw [h] at h₁ h₃
    exact (not_lt_of_ge h₃) (lt_trans (lt_of_lt_of_le h₁ h₄) h₂)
  let reserved : Finset (Fin k) := Finset.univ.image (fun a : Fin r => paint (.inr a))
  have hinj : Function.Injective (fun a : Fin r => paint (.inr a)) := by
    intro a b h
    by_contra hne
    exact conflict (x := .inr a) (y := .inr b) hne (Ne.symm hne) h
  have hrs : reserved.card = r := by simp [reserved, Finset.card_image_of_injective _ hinj]
  have hrem : Fintype.card (↥reservedᶜ) ≤ 3 := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hrs]
    omega
  have hm (x : Cell n m) : paint (.inl x) ∈ reservedᶜ := by
    simp only [Finset.mem_compl, reserved, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨a, ha⟩
    exact conflict (x := .inl x) (y := .inr a) trivial trivial ha.symm
  let q (x : Cell n m) : Color :=
    Fin.castLE hrem ((Fintype.equivFin _) ⟨paint (.inl x), hm x⟩)
  have qConflict {x y : Cell n m} (hxy : cross endpt x y) (hyx : cross endpt y x) :
      q x ≠ q y := by
    intro h
    have he := (Fintype.equivFin (↥reservedᶜ)).injective (Fin.castLE_injective hrem h)
    exact conflict (x := .inl x) (y := .inl y) hxy hyx (congrArg Subtype.val he)
  let g (v : Fin n) := third (q (.vertex v 0)) (q (.vertex v 1))
  have edgeColor (e : Fin m) (i : Slot) : q (.edge e i) = g (endpt e i) :=
    eq_third (qConflict (adjacent_vertex_slots endpt _).1
      (adjacent_vertex_slots endpt _).2)
      (qConflict (x := .edge e i) (y := .vertex (endpt e i) 0) rfl trivial)
      (qConflict (x := .edge e i) (y := .vertex (endpt e i) 1) rfl trivial)
  refine ⟨g, fun e => ?_⟩
  rw [← edgeColor e 0, ← edgeColor e 1]
  exact qConflict (adjacent_edge_slots endpt e).1
    (adjacent_edge_slots endpt e).2

private structure Ranked (N : ℕ) {α : Type} (f : Fin N → α) where
  index : Fin N

private def rankedEquiv {N : ℕ} {α : Type} (f : Fin N → α) : Fin N ≃ Ranked N f where
  toFun i := ⟨i⟩
  invFun i := i.index
  left_inv _ := rfl
  right_inv := by rintro ⟨i⟩; rfl

private instance instFintypeRanked {N : ℕ} {α : Type} (f : Fin N → α) :
    Fintype (Ranked N f) :=
  Fintype.ofEquiv (Fin N) (rankedEquiv f)

private instance instLinearOrderRanked {N : ℕ} {α : Type} [LinearOrder α] (f : Fin N → α) :
    LinearOrder (Ranked N f) :=
  LinearOrder.lift' (fun i : Ranked N f => toLex (f i.index, i.index.val)) (by
    rintro ⟨i⟩ ⟨j⟩ h
    have hval : i.val = j.val := congrArg (fun z : α ×ₗ ℕ => (ofLex z).2) h
    have he := Fin.ext hval
    subst j
    rfl)

private noncomputable def rankOrder {N : ℕ} {α : Type} [LinearOrder α] (f : Fin N → α) :
    Fin N ≃o Ranked N f :=
  Fintype.orderIsoFinOfCardEq _
    ((Fintype.card_congr (rankedEquiv f)).symm.trans (Fintype.card_fin N))

private noncomputable def rank {N : ℕ} {α : Type} [LinearOrder α] (f : Fin N → α) :
    Equiv.Perm (Fin N) :=
  (rankedEquiv f).trans (rankOrder f).symm.toEquiv

private theorem rank_lt {N : ℕ} {α : Type} [LinearOrder α] (f : Fin N → α)
    {i j : Fin N} (h : f i < f j) : rank f i < rank f j :=
  (rankOrder f).symm.strictMono
    (show toLex (f i, i.val) < toLex (f j, j.val) from Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

private def colorKey {n m r : ℕ} (endpt : Fin m → Slot → Fin n) (g : Fin n → Color)
    (c : Color) : Vertex n m r → Key
  | (.inl x, false) => lowKey endpt g c x
  | (.inl x, true) => highKey endpt g c x
  | (.inr _, false) => key 0 0 0 0
  | (.inr _, true) => key 5 0 0 0

private theorem coreKey_between {n m r : ℕ} (endpt : Fin m → Slot → Fin n) (g : Fin n → Color)
    (c : Color) (x : Cell n m) (b : Bool) :
    key 0 0 0 0 < colorKey (r := r) endpt g c (.inl x, b) ∧
      colorKey (r := r) endpt g c (.inl x, b) < key 5 0 0 0 := by
  cases x <;> cases b <;> simp only [colorKey, lowKey, highKey, vertexKey] <;>
    split_ifs <;> simp [key_lt]

private def reservedKey {n m r N : ℕ} (base : Vertex n m r → Fin N)
    (s : Fin r) : Vertex n m r → ℕ ×ₗ ℕ
  | (Sum.inl x, false) => toLex (1, N - (base (.inl x, false)).val)
  | (Sum.inl x, true) => toLex (4, N - (base (.inl x, true)).val)
  | (Sum.inr a, false) => toLex (if a = s then 3 else 0, 0)
  | (Sum.inr a, true) => toLex (if a = s then 2 else 5, 0)

private theorem realizeColoring {n m r N : ℕ} {endpt : Fin m → Slot → Fin n}
    (hr : 0 < r) (idx : Fin N ≃ Vertex n m r) (g : Fin n → Color)
    (good : ∀ e, g (endpt e 0) ≠ g (endpt e 1)) :
    ∃ σ : Fin r ⊕ Color → Equiv.Perm (Fin N),
      ∀ i j, relation endpt (idx i) (idx j) ↔ ∀ c, σ c i < σ c j := by
  let ordinary (c : Color) := rank (colorKey endpt g c ∘ idx)
  let spare (s : Fin r) := rank (reservedKey (ordinary 0 ∘ idx.symm) s ∘ idx)
  let σ : Fin r ⊕ Color → Equiv.Perm (Fin N) := Sum.elim spare ordinary
  refine ⟨σ, fun i j => ⟨?_, ?_⟩⟩
  · rintro ⟨hi, hj, h⟩ (s | c)
    · apply rank_lt
      simp only [Function.comp_apply]
      rcases hi' : idx i with ⟨x, b⟩
      rcases hj' : idx j with ⟨y, d⟩
      rw [hi'] at hi h
      rw [hj'] at hj h
      change b = false at hi
      change d = true at hj
      subst b
      subst d
      rcases x with x | x <;> rcases y with y | y <;>
        simp only [comparison] at h <;>
        simp only [reservedKey, Prod.Lex.toLex_lt_toLex] <;>
        (try split_ifs) <;> simp_all
    · apply rank_lt
      simp only [Function.comp_apply]
      rcases hi' : idx i with ⟨x, b⟩
      rcases hj' : idx j with ⟨y, d⟩
      rw [hi'] at hi h
      rw [hj'] at hj h
      change b = false at hi
      change d = true at hj
      subst b
      subst d
      rcases x with x | x <;> rcases y with y | y
      · exact cross_preserved good c h
      · exact (coreKey_between endpt g c x false).2
      · exact (coreKey_between endpt g c y true).1
      · simp [colorKey, key_lt]
  · intro h
    have hne : i ≠ j := fun h' => (lt_irrefl _) (h' ▸ h (.inr 0))
    have hd (c : Fin r ⊕ Color) : ¬ σ c j < σ c i := not_lt_of_ge (h c).le
    let s : Fin r := ⟨0, hr⟩
    rcases hi : idx i with ⟨x, b⟩
    rcases hj : idx j with ⟨y, d⟩
    have revOrder {t : Fin r} :
        reservedKey (ordinary 0 ∘ idx.symm) t (y, d) <
          reservedKey (ordinary 0 ∘ idx.symm) t (x, b) → False := by
      intro hlt
      apply hd (.inl t)
      apply rank_lt
      simpa only [Function.comp_apply, hi, hj] using hlt
    have inOrder {c : Color} :
        colorKey endpt g c (y, d) < colorKey endpt g c (x, b) → False := by
      intro hlt
      apply hd (.inr c)
      apply rank_lt
      simpa only [Function.comp_apply, hi, hj] using hlt
    have hrank : N - (ordinary 0 j).val < N - (ordinary 0 i).val := by
      have huv : (ordinary 0 i).val < (ordinary 0 j).val := h (.inr 0)
      have hjN := (ordinary 0 j).isLt
      omega
    have hx : idx.symm (x, b) = i := by rw [← hi, Equiv.symm_apply_apply]
    have hy : idx.symm (y, d) = j := by rw [← hj, Equiv.symm_apply_apply]
    have hvertex : (x, b) ≠ (y, d) := fun heq => hne (idx.injective (hi.trans (heq.trans hj.symm)))
    cases b <;> cases d
    · exfalso
      rcases x with x | x <;> rcases y with y | y
      · exact revOrder (t := s) (by
          simpa [reservedKey, Prod.Lex.toLex_lt_toLex, Function.comp_apply, hx, hy] using hrank)
      · exact inOrder (c := 0) (coreKey_between endpt g 0 x false).1
      · exact revOrder (t := x) (by simp [reservedKey, Prod.Lex.toLex_lt_toLex])
      · have hxy : x ≠ y := fun heq => hvertex (by rw [heq])
        exact revOrder (t := x) (by simp [reservedKey, Prod.Lex.toLex_lt_toLex, hxy.symm])
    · refine ⟨rfl, rfl, ?_⟩
      rcases x with x | x <;> rcases y with y | y
      · by_contra hc
        obtain ⟨c, hlt⟩ := cross_reversed (g := g) hc
        exact inOrder (c := c) hlt
      · trivial
      · trivial
      · intro hxy
        change x = y at hxy
        subst y
        exact revOrder (t := x) (by simp [reservedKey, Prod.Lex.toLex_lt_toLex])
    · exfalso
      rcases x with x | x <;> rcases y with y | y
      · exact revOrder (t := s) (by simp [reservedKey, Prod.Lex.toLex_lt_toLex])
      · exact inOrder (c := 0) (coreKey_between endpt g 0 x true).1
      · exact inOrder (c := 0) (coreKey_between endpt g 0 y false).2
      · exact inOrder (c := 0) (by simp [colorKey, key_lt])
    · exfalso
      rcases x with x | x <;> rcases y with y | y
      · exact revOrder (t := s) (by
          simpa [reservedKey, Prod.Lex.toLex_lt_toLex, Function.comp_apply, hx, hy] using hrank)
      · exact revOrder (t := y) (by simp [reservedKey, Prod.Lex.toLex_lt_toLex])
      · exact inOrder (c := 0) (coreKey_between endpt g 0 y true).2
      · have hxy : x ≠ y := fun heq => hvertex (by rw [heq])
        exact revOrder (t := y) (by simp [reservedKey, Prod.Lex.toLex_lt_toLex, hxy])

private def labels (n m r : ℕ) : List (PairLabel n m r) :=
  (((List.finRange n ×ˢ List.finRange 2).map fun (v, i) => .inl (.vertex v i)) ++
    ((List.finRange m ×ˢ List.finRange 2).map fun (e, i) => .inl (.edge e i))) ++
  (List.finRange r).map Sum.inr

private def vertices (n m r : ℕ) : List (Vertex n m r) :=
  labels n m r ×ˢ [false, true]

private theorem labels_nodup (n m r : ℕ) : (labels n m r).Nodup := by
  unfold labels
  simp only [List.nodup_append]
  constructor
  · refine ⟨(List.nodup_finRange n).product (List.nodup_finRange 2) |>.map ?_,
      (List.nodup_finRange m).product (List.nodup_finRange 2) |>.map ?_, ?_⟩
    · rintro ⟨v, i⟩ ⟨w, j⟩ h
      simpa using h
    · rintro ⟨e, i⟩ ⟨f, j⟩ h
      simpa using h
    · rintro _ hx _ hy hxy
      obtain ⟨⟨v, i⟩, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨e, j⟩, _, rfl⟩ := List.mem_map.mp hy
      cases hxy
  · refine ⟨(List.nodup_finRange r).map Sum.inr_injective, ?_⟩
    simp

private theorem vertices_length (n m r : ℕ) : (vertices n m r).length = (2*n + 2*m + r)*2 := by
  simp [vertices, labels, List.length_product, Nat.mul_comm, Nat.add_assoc]

private noncomputable def vertexEquiv (n m r : ℕ) :
    Fin (vertices n m r).length ≃ Vertex n m r := by
  refine Equiv.ofBijective (vertices n m r).get ⟨?_, ?_⟩
  · apply List.nodup_iff_injective_get.mp
    exact (labels_nodup n m r).product (by decide)
  · rintro ⟨x, b⟩
    apply List.mem_iff_get.mp
    apply List.mem_product.mpr
    refine ⟨?_, by cases b <;> simp⟩
    rcases x with (⟨v, i⟩ | ⟨e, i⟩) | a <;> simp [labels]

private def matrix {n m : ℕ} (r : ℕ) (endpt : Fin m → Slot → Fin n) : List (List Bool) :=
  let vs := vertices n m r
  vs.map fun x => vs.map fun y => decide (relation endpt x y)

private noncomputable def atVertex {n m r : ℕ} (endpt : Fin m → Slot → Fin n) :
    Fin (matrix r endpt).length ≃ Vertex n m r :=
  (finCongr (List.length_map ..)).trans (vertexEquiv n m r)

private theorem matrix_arc {n m r k : ℕ} (endpt : Fin m → Slot → Fin n)
    (i j : Fin (matrix r endpt).length) :
    PartialOrderDimension.Arc (matrix r endpt, k) i j ↔
      relation endpt (atVertex endpt i) (atVertex endpt j) := by
  have hi : i.val < (vertices n m r).length := by simpa [matrix] using i.isLt
  have hj : j.val < (vertices n m r).length := by simpa [matrix] using j.isLt
  change ((matrix r endpt).getD i.val []).getD j.val false = true ↔ _
  rw [List.getD_eq_getElem _ _ i.isLt]
  simp only [matrix, List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hj), List.getElem_map]
  exact decide_eq_true_iff

private theorem matrix_wellFormed {n m k r : ℕ} (endpt : Fin m → Slot → Fin n)
    (hk : 0 < k) (hkr : k ≤ r + 3) (hn : 2 ≤ n) :
    WellFormed k (matrix r endpt) := by
  have height (i j t : Fin (matrix r endpt).length)
      (h₁ : PartialOrderDimension.Arc (matrix r endpt, k) i j)
      (h₂ : PartialOrderDimension.Arc (matrix r endpt, k) j t) : False := by
    have htrue := ((matrix_arc endpt i j).1 h₁).2.1
    have hfalse := ((matrix_arc endpt j t).1 h₂).1
    simp [htrue] at hfalse
  have irref (i : Fin (matrix r endpt).length) :
      ¬ Relation.TransGen (PartialOrderDimension.Arc (matrix r endpt, k)) i i := by
    have aux {j : Fin (matrix r endpt).length}
        (h : Relation.TransGen (PartialOrderDimension.Arc (matrix r endpt, k)) i j) :
        PartialOrderDimension.Arc (matrix r endpt, k) i j := by
      induction h with
      | single h => exact h
      | tail _ h ih => exact (height _ _ _ ih h).elim
    exact fun h => height i i i (aux h) (aux h)
  refine ⟨⟨?_, irref, fun i j t h₁ h₂ => (height i j t h₁ h₂).elim, hk, ?_⟩, height⟩
  · intro row hrow
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
    simp [matrix]
  · simp only [matrix, List.length_map, vertices_length]
    have hsize : r + 3 ≤ (2 * n + 2 * m + r) * 2 := by omega
    exact hkr.trans (hsize.trans (Nat.le_self_pow (by decide) _))

private theorem matrix_iff {n m r : ℕ} (endpt : Fin m → Slot → Fin n) (hr : 0 < r) :
    PartialOrderDimension.PartialOrderDimensionFeasible (matrix r endpt, r + 3) ↔
      ∃ g : Fin n → Color, ∀ e, g (endpt e 0) ≠ g (endpt e 1) := by
  let idx := atVertex (r := r) endpt
  constructor
  · rintro ⟨k, hk, f, hf⟩
    apply extractColoring hk (fun j v => f j (idx.symm v))
    intro x y
    simpa [idx, matrix_arc] using hf (idx.symm x) (idx.symm y)
  · rintro ⟨g, hg⟩
    obtain ⟨σ, hσ⟩ := realizeColoring hr idx g hg
    let e : Fin r ⊕ Color ≃ Fin (r + 3) := Fintype.equivFinOfCardEq (by simp [Color])
    refine ⟨r + 3, le_rfl, fun j => σ (e.symm j), fun i j => ?_⟩
    rw [matrix_arc, hσ i j]
    constructor
    · exact fun h t => h (e.symm t)
    · intro h c
      simpa using h (e c)

private def sourceEndpoint {n : ℕ} (es : List (ℕ × ℕ))
    (bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (e : Fin es.length) (i : Slot) : Fin n :=
  if i = 0 then ⟨es[e.val].1, (bounds _ (List.getElem_mem e.isLt)).1⟩
  else ⟨es[e.val].2, (bounds _ (List.getElem_mem e.isLt)).2⟩

private theorem endpoints_iff {n : ℕ} (es : List (ℕ × ℕ))
    (bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (loopless : ∀ e ∈ es, e.1 ≠ e.2) :
    (∃ g : Fin n → Color, ∀ e, g (sourceEndpoint es bounds e 0) ≠
      g (sourceEndpoint es bounds e 1)) ↔ (edgeGraph n es).Colorable 3 := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨SimpleGraph.Coloring.mk g ?_⟩
    intro u v huv
    have h : (u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es :=
      ((SimpleGraph.fromRel_adj _ _ _).1 huv).2
    rcases h with h | h
    · obtain ⟨e, he⟩ := List.mem_iff_get.mp h
      have eq : es[e.val] = (u.val, v.val) := he
      have hu : sourceEndpoint es bounds e 0 = u := Fin.ext (congrArg Prod.fst eq)
      have hv : sourceEndpoint es bounds e 1 = v := Fin.ext (congrArg Prod.snd eq)
      exact hu ▸ hv ▸ hg e
    · obtain ⟨e, he⟩ := List.mem_iff_get.mp h
      have eq : es[e.val] = (v.val, u.val) := he
      have hv : sourceEndpoint es bounds e 0 = v := Fin.ext (congrArg Prod.fst eq)
      have hu : sourceEndpoint es bounds e 1 = u := Fin.ext (congrArg Prod.snd eq)
      exact (hv ▸ hu ▸ hg e).symm
  · rintro ⟨g⟩
    refine ⟨g, fun e => g.valid ?_⟩
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl ?_⟩
    · intro h
      exact loopless _ (List.getElem_mem e.isLt)
        (by simpa [sourceEndpoint] using congrArg Fin.val h)
    · simp [sourceEndpoint]

/-! ### Writing the order matrix -/

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyLengthLe polySize)

private theorem polyIdentity : IsPolyTime (fun x : Bits => x) :=
  polyDecode polyEncode

-- Each step spends one counter bit and releases space for that index's output.
private def emitState (q : Polynomial ℕ) (context counter output : Bits) : Bits :=
  let length := (delimit context ++ counter).length
  delimit context ++ delimit counter ++
    delimit (List.replicate (length * q.eval length) false) ++ output

private def emitNext (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let ctx := firstFrame s
  let ctr := (firstFrame (afterFrame s)).tail
  emitState q ctx ctr (f ctx ctr.length ++ afterFrame (afterFrame (afterFrame s)))

private def emitStep (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if (emitNext q f s).length ≤ s.length then emitNext q f s else s

private theorem emitStep_length (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) :
    (emitStep q f s).length ≤ s.length := by
  unfold emitStep
  split_ifs <;> omega

private theorem polyEmitState (q : Polynomial ℕ) {c u a : Bits → Bits} (hc : IsPolyTime c)
    (hu : IsPolyTime u) (ha : IsPolyTime a) :
    IsPolyTime (fun x => emitState q (c x) (u x) (a x)) := by
  have pad := (polyPack hc hu).comp (polySize (Polynomial.X * q))
  have hp : IsPolyTime fun x =>
      List.replicate ((delimit (c x) ++ u x).length * q.eval (delimit (c x) ++ u x).length)
        false := by
    simpa only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] using pad
  simpa [emitState, List.append_assoc] using polyPack hc (polyPack hu (polyPack hp ha))

private theorem emitLoop (q : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (bound : ∀ c u : Bits, (f c u.length).length ≤ q.eval (delimit c ++ u).length)
    (c u a : Bits) (t : ℕ) (ht : u.length ≤ t) :
    (emitStep q f)^[t] (emitState q c u a) =
      emitState q c [] ((List.range u.length).flatMap (f c) ++ a) := by
  induction u generalizing t a with
  | nil =>
    simpa using (Function.iterate_fixed (f := emitStep q f)
      (x := emitState q c [] a) (by simp [emitStep, emitState, List.append_assoc]) t)
  | cons b u ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let m := (delimit c ++ u).length
      have hb := bound c u
      change (f c u.length).length ≤ q.eval m at hb
      have hmon := TM2Composition.eval_mono q (Nat.le_succ m)
      have hspace : m * q.eval m + (f c u.length).length ≤ (m + 1) * q.eval (m + 1) := by
        exact (Nat.add_le_add_left hb _).trans (by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hmon) hmon)
      have hm : (delimit c ++ b :: u).length = m + 1 := by simp [m, Nat.add_assoc]
      have hs : emitStep q f (emitState q c (b :: u) a) =
          emitState q c u (f c u.length ++ a) := by
        have hnext : emitNext q f (emitState q c (b :: u) a) =
            emitState q c u (f c u.length ++ a) := by
          simp [emitNext, emitState, List.append_assoc]
        have hlen : (emitState q c u (f c u.length ++ a)).length ≤
            (emitState q c (b :: u) a).length := by
          have hu : (delimit c ++ u).length = m := rfl
          simp only [emitState, hm, hu, List.length_append, length_delimit, List.length_cons,
            List.length_replicate]
          omega
        have hnonempty : (firstFrame (afterFrame (emitState q c (b :: u) a))).isEmpty =
            false := by simp [emitState, List.append_assoc]
        simp only [emitStep, hnonempty, Bool.false_eq_true, ite_false, hnext, hlen, ite_true]
      rw [Function.iterate_succ_apply, hs, ih _ _ (by simpa using ht)]
      simp [List.range_succ, List.append_assoc]

private theorem polyEmitRange {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun x => f (firstFrame x) (afterFrame x).length)
    {c u : Bits → Bits} (hc : IsPolyTime c) (hu : IsPolyTime u) :
    IsPolyTime fun x => (List.range (u x).length).flatMap (f (c x)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have bound (x y : Bits) := hq (delimit x ++ y)
  have hbound (x y : Bits) : (f x y.length).length ≤ q.eval (delimit x ++ y).length := by
    simpa using bound x y
  have hctx := polyFirstFrame
  have hctr := (polyAfterFrame.comp polyFirstFrame).comp polyTail
  have hout := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hwrite := (polyPack hctx hctr).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hwrite
  have hnext : IsPolyTime (emitNext q f) :=
    polyEmitState q hctx hctr (polyAppend hwrite hout)
  have hs : IsPolyTime (emitStep q f) := by
    unfold emitStep
    simpa only [Function.comp_def, decide_eq_true_eq] using
      polyIte ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty) polyIdentity
        (polyIte ((polyPair polyIdentity hnext).comp polyLengthLe) hnext polyIdentity)
  have hiter := hs.iterate 0 (by
    intro s
    simp only [length_bitEncode_bits, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (emitStep_length q f s))
  have hcalc := ((polyEmitState q hc hu (polyConst [])).comp hiter).comp hout
  convert hcalc using 1
  funext x
  simp only [Function.comp_apply]
  rw [emitLoop q f hbound _ _ _ _ (by
    simp only [length_bitEncode_bits, emitState, List.length_append, length_delimit]
    omega)]
  simp [emitState, List.append_assoc]

private def unaryFrameStep (_ : Unit) (b : Bool) : Unit × Bits :=
  ((), if b then [true, true] else [false])

private def framedFields : Bits → Bits := scan unaryFrameStep (fun _ => []) ()

private def edgeFields : Bits → Bits := afterFrame ∘ framedFields

private def vertexCount : Bits → Bits := firstFrame ∘ framedFields

private inductive Field
  | count | left | right
  deriving DecidableEq

private instance instFintypeField : Fintype Field where
  elems := {.count, .left, .right}
  complete q := by cases q <;> decide

private def countStep (q : Field) (b : Bool) : Field × Bits :=
  if b then (q, []) else
    match q with
    | .count => (.left, [])
    | .left => (.right, [])
    | .right => (.left, [false])

private def edgeCount : Bits → Bits := scan countStep (fun _ => []) .count

private theorem unaryFrame (n : ℕ) (s : Bits) :
    framedFields (List.replicate n true ++ false :: s) =
      delimit (List.replicate n true) ++ framedFields s := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, framedFields, scan, unaryFrameStep, delimit] using ih

private def words (es : List (ℕ × ℕ)) : List Bits :=
  es.flatMap fun (a, b) => [List.replicate a true, List.replicate b true]

private theorem framedFields_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    framedFields (encodeE n es) =
      delimit (List.replicate n true) ++ ((words es).map delimit).flatten := by
  rw [encodeE, unaryFrame]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      unaryFrame, words, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]

private theorem countFrame (q : Field) (n : ℕ) (s : Bits) :
    scan countStep (fun _ => []) q (List.replicate n true ++ false :: s) =
      (countStep q false).2 ++ scan countStep (fun _ => []) (countStep q false).1 s := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, scan, countStep] using ih

private theorem edgeCount_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeCount (encodeE n es) = List.replicate es.length false := by
  rw [edgeCount, encodeE, countFrame]
  change scan countStep (fun _ => []) .left _ = _
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      countFrame, countStep, Bool.false_eq_true, ↓reduceIte, ih,
      List.length_cons, List.replicate_succ]

private theorem polyVertexCount : IsPolyTime vertexCount :=
  (polyScan unaryFrameStep (fun _ => []) ()).comp polyFirstFrame

private theorem polyEdgeFields : IsPolyTime edgeFields :=
  (polyScan unaryFrameStep (fun _ => []) ()).comp polyAfterFrame

private theorem polyEdgeCount : IsPolyTime edgeCount :=
  polyScan countStep (fun _ => []) .count

private def endpointWord (x : Bits) (e : ℕ) (i : Slot) : Bits :=
  frameAt (Computability.encodeNat (2 * e + i.val)) (edgeFields x)

private theorem word_at_edge (es : List (ℕ × ℕ)) (e : Fin es.length) (i : Slot) :
    (words es).getD (2 * e.val + i.val) [] =
      List.replicate (if i = 0 then es[e.val].1 else es[e.val].2) true := by
  induction es with
  | nil => exact Fin.elim0 e
  | cons p es ih =>
    refine Fin.cases ?_ (fun j => ?_) e
    · fin_cases i <;> rfl
    · have eq : 2 * j.succ.val + i.val = (2 * j.val + i.val) + 2 := by
        simp only [Fin.val_succ]
        omega
      rw [eq]
      simp only [words, List.flatMap_cons, List.cons_append, List.nil_append,
        List.getD_cons_succ, Fin.val_succ, List.getElem_cons_succ]
      exact ih j

private theorem endpointWord_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (e : Fin es.length)
    (i : Slot) :
    endpointWord (encodeE n es) e.val i =
      List.replicate (if i = 0 then es[e.val].1 else es[e.val].2) true := by
  simp only [endpointWord, edgeFields, Function.comp_apply, framedFields_encodeE,
    afterFrame_delimit, frameAt, undelimitBlocks_flatten_delimit,
    Computability.decode_encodeNat]
  exact word_at_edge es e i

private theorem polyBinaryIndex :
    IsPolyTime (fun x : Bits => Computability.encodeNat x.length) := by
  have hw : IsPolyTime (fun x : Bits => delimit (Computability.encodeNat x.length)) := by
    refine Cslib.Complexity.Host.isPolyTime_reduction
      (c := UnaryNat.component true) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
      (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
      (Equiv.refl Bool) _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl ?_
    intro x
    let input : (k : EmitSS.K) → List (EmitSS.Γ k) :=
      Function.update (fun _ => []) EmitSS.K.A (x.map fun _ => EmitSS.U)
    obtain ⟨result, run, out, _⟩ := UnaryNat.run_framed x.length [] false input
      (by simp [input, MetaMathlibExt.TM2Program.cnt]) (by simp [input]) (by simp [input])
      (by simp [input])
    refine ⟨false, result, ?_, ?_⟩
    · simpa [UnaryNat.component, input] using run
    · simpa [UnaryNat.component, Equiv.refl_symm] using out
  have unframe (p : Bits) : firstFrame (delimit p) = p := by
    simpa only [List.append_nil] using firstFrame_delimit p []
  simpa only [Function.comp_def, unframe] using hw.comp polyFirstFrame

private theorem polyEndpointWord {x e : Bits → Bits} (hx : IsPolyTime x)
    (he : IsPolyTime e) (i : Slot) :
    IsPolyTime fun s => endpointWord (x s) (e s).length i := by
  have h := (polyAppend (polyAppend he he) (polyConst (List.replicate i.val false))).comp
    polyBinaryIndex
  have hi : IsPolyTime fun s => Computability.encodeNat (2 * (e s).length + i.val) := by
    simpa [Function.comp_def, two_mul, Nat.add_assoc] using h
  exact polyFrameAt hi (hx.comp polyEdgeFields)

private inductive Kind (r : ℕ)
  | vertex (i : Slot)
  | edge (i : Slot)
  | reserved (j : Fin r)

private abbrev Label (r : ℕ) := Kind r × ℕ × Bool

private def eraseBounds {n m r : ℕ} : Vertex n m r → Label r
  | (.inl (.vertex v i), b) => (.vertex i, v.val, b)
  | (.inl (.edge e i), b) => (.edge i, e.val, b)
  | (.inr j, b) => (.reserved j, 0, b)

private def cellBit {r : ℕ} (x : Bits) (u v : Label r) : Bool :=
  if u.2.2 || !v.2.2 then false
  else match u.1, v.1 with
    | .vertex i, .vertex j => decide (u.2.1 = v.2.1) && decide (i ≠ j)
    | .vertex _, .edge _ => true
    | .edge i, .vertex _ => decide ((endpointWord x u.2.1 i).length = v.2.1)
    | .edge i, .edge j => decide (u.2.1 < v.2.1) ||
        (decide (u.2.1 = v.2.1) && decide (i ≠ j))
    | .reserved i, .reserved j => decide (i ≠ j)
    | _, _ => true

private theorem cellBit_correct {n r : ℕ} (es : List (ℕ × ℕ))
    (bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (u v : Vertex n es.length r) :
    cellBit (encodeE n es) (eraseBounds u) (eraseBounds v) =
      decide (relation (sourceEndpoint es bounds) u v) := by
  have endpointLength (e : Fin es.length) (s : Slot) :
      (endpointWord (encodeE n es) e.val s).length = (sourceEndpoint es bounds e s).val := by
    rw [endpointWord_encodeE, List.length_replicate]
    unfold sourceEndpoint
    split <;> rfl
  apply Bool.eq_iff_iff.mpr
  rcases u with ⟨x, b⟩
  rcases v with ⟨y, d⟩
  rcases x with (⟨i, s⟩ | ⟨i, s⟩) | i <;>
    rcases y with (⟨j, t⟩ | ⟨j, t⟩) | j <;>
    cases b <;> cases d <;>
    simp [cellBit, eraseBounds, relation, comparison, cross, endpointLength, Fin.val_inj]

private theorem polyLengthEq {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => decide ((u s).length = (v s).length) := by
  convert IsPolyTime.combine Bool.and ((polyPair hu hv).comp polyLengthLe)
    ((polyPair hv hu).comp polyLengthLe) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem polyCellBit {r : ℕ} {x u v : Bits → Bits} (hx : IsPolyTime x)
    (hu : IsPolyTime u) (hv : IsPolyTime v) (a b : Kind r) (s t : Bool) :
    IsPolyTime fun z => delimit [cellBit (x z) (a, (u z).length, s) (b, (v z).length, t)] := by
  have hlt : IsPolyTime (fun z => decide ((u z).length < (v z).length)) := by
    simpa [Function.comp_def, ← decide_not, not_le] using
      polyNotB ((polyPair hu hv).comp polyLengthLe)
  have equal := polyLengthEq hu hv
  have fromBool {f : Bits → Bool} (hf : IsPolyTime f) :
      IsPolyTime (fun z => delimit [f z]) :=
    (hf.comp isPolyTime_singleton).comp polyDelimit
  have constant (b : Bool) : IsPolyTime (fun _ : Bits => b) := polyHead (polyConst [b])
  cases s <;> cases t
  any_goals exact polyConst (delimit [false])
  cases a with
  | vertex i =>
    cases b with
    | vertex j => exact fromBool (IsPolyTime.combine Bool.and equal (constant (decide (i ≠ j))))
    | edge _ | reserved _ => exact polyConst (delimit [true])
  | edge i =>
    cases b with
    | vertex _ => exact fromBool (polyLengthEq (polyEndpointWord hx hu i) hv)
    | edge j => exact fromBool (IsPolyTime.combine Bool.or hlt
        (IsPolyTime.combine Bool.and equal (constant (decide (i ≠ j)))))
    | reserved _ => exact polyConst (delimit [true])
  | reserved i =>
    cases b with
    | vertex _ | edge _ => exact polyConst (delimit [true])
    | reserved j => exact polyConst (delimit [decide (i ≠ j)])

private def emitLabels (r n m : ℕ) (f : Label r → Bits) : Bits :=
  let visit (a : Kind r) (i : ℕ) := f (a, i, false) ++ f (a, i, true)
  (((List.range n).flatMap fun v => visit (.vertex 0) v ++ visit (.vertex 1) v) ++
    ((List.range m).flatMap fun e => visit (.edge 0) e ++ visit (.edge 1) e)) ++
    (List.finRange r).flatMap fun j => visit (.reserved j) 0

private theorem emitLabels_spec (r n m : ℕ) (f : Label r → Bits) :
    emitLabels r n m f = (vertices n m r).flatMap (f ∘ eraseBounds) := by
  simp only [vertices, labels, SProd.sprod, List.product, List.flatMap_append,
    List.flatMap_assoc, List.flatMap_map, Function.comp_apply]
  simp only [emitLabels, eraseBounds, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← @List.map_coe_finRange_eq_range n, ← @List.map_coe_finRange_eq_range m]
  simp only [List.flatMap_map]
  rfl

private theorem polyEmitLabels {r : ℕ} {f : Bits → Label r → Bits} {ctx n m : Bits → Bits}
    (hc : IsPolyTime ctx) (hn : IsPolyTime n) (hm : IsPolyTime m)
    (hf : ∀ a b, IsPolyTime fun z => f (firstFrame z) (a, (afterFrame z).length, b)) :
    IsPolyTime fun z => emitLabels r (n z).length (m z).length (f (ctx z)) := by
  have pair (a : Kind r) := polyAppend (hf a false) (hf a true)
  have fixed (l : List (Fin r)) :
      IsPolyTime fun z => l.flatMap (fun j =>
        f (ctx z) (.reserved j, 0, false) ++ f (ctx z) (.reserved j, 0, true)) := by
    induction l with
    | nil => exact polyConst []
    | cons j l ih =>
      have h := (polyPack hc (polyConst [])).comp (pair (.reserved j))
      simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit, List.length_nil] at h
      exact polyAppend h ih
  have visit (a b : Kind r) {count : Bits → Bits} (hcount : IsPolyTime count) :=
    polyEmitRange (f := fun x i =>
      (f x (a, i, false) ++ f x (a, i, true)) ++ (f x (b, i, false) ++ f x (b, i, true)))
      (polyAppend (pair a) (pair b)) hc hcount
  exact polyAppend (polyAppend (visit (.vertex 0) (.vertex 1) hn) (visit (.edge 0) (.edge 1) hm))
    (fixed (List.finRange r))

private def rowBits {r : ℕ} (x : Bits) (u : Label r) : Bits :=
  emitLabels r (vertexCount x).length (edgeCount x).length
    (fun v => delimit [cellBit x u v])

private def toOrder (r : ℕ) (x : Bits) : Bits :=
  emitLabels r (vertexCount x).length (edgeCount x).length
    (fun u => delimit (rowBits x u))

private theorem polyToOrder (r : ℕ) : IsPolyTime (toOrder r) := by
  apply polyEmitLabels polyIdentity polyVertexCount polyEdgeCount
  intro a b
  apply IsPolyTime.comp _ polyDelimit
  apply polyEmitLabels polyIdentity (polyFirstFrame.comp polyVertexCount)
    (polyFirstFrame.comp polyEdgeCount)
  intro c d
  exact polyCellBit (polyFirstFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyAfterFrame) polyAfterFrame a c b d

private theorem toOrder_encodeE {r n : ℕ} (es : List (ℕ × ℕ))
    (bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    toOrder r (encodeE n es) = bitEncode (matrix r (sourceEndpoint es bounds)) := by
  have hn : (vertexCount (encodeE n es)).length = n := by
    simp [vertexCount, framedFields_encodeE]
  have hm : (edgeCount (encodeE n es)).length = es.length := by simp [edgeCount_encodeE]
  simp only [toOrder, rowBits, hn, hm, emitLabels_spec, Function.comp_def,
    cellBit_correct es bounds, matrix, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_map]
  rfl

private theorem reduceCol_good (x : Bits) :
    ∃ n es, reduceCol x = encodeE n es ∧ 2 ≤ n ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    have h := colGood_colSt φ
    exact ⟨_, _, rfl, (by decide : 2 ≤ 3).trans h.three_le,
      fun e he => h.em_lt e (List.mem_reverse.mp he)⟩
  · exact ⟨_, _, rfl, by decide, by decide⟩

/-- **SAT reduces to PARTIAL ORDER DIMENSION for height-one orders (fixed $K \ge 4$).** For every
fixed integer $K \ge 4$, an instance is the order matrix of a partial order on $n$ elements with
$K \le n^2$ and no chain of three elements (height at most one, counting arcs; orders with no arc
are allowed), and the question is whether the order has dimension at most $K$; a bit string that
does not encode such an instance, for example an order with $n^2 < K$, is a no-instance. The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1982), as recorded by Felsner, Mustaţă and Pergel
(2017), abstract and §1 (their height 2 counts the elements of a longest chain). -/
public theorem satDec_polyManyOneRed_partialOrderDimensionHeightOne (K : ℕ) (_hK : 4 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (partialOrderDimensionHeightOneDec K)
    := by
  let r := K - 3
  have hr : 0 < r := by dsimp [r]; omega
  have hKr : K = r + 3 := by dsimp [r]; omega
  refine ⟨toOrder r ∘ reduceCol, isPolyTime_reduceCol.comp (polyToOrder r), fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, he, hn, hb⟩ := reduceCol_good x
  rw [he]
  have bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [toOrder_encodeE es bounds]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right bounds, hKr]
  simp only [partialOrderDimensionHeightOneDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (matrix_wellFormed _ (by omega) le_rfl hn), matrix_iff _ hr]
  exact (endpoints_iff es bounds (fun e h => (hb e h).2.2)).symm

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionHeightOne
