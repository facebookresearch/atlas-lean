/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridXor
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Blocks
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Clause
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Variable

/-!
# The grid after the exclusive-or stage splits into gadgets

After the ladders and the exclusive-or gadgets are eliminated, the grid matrix `gridW` is block
diagonal: one clause gadget per clause row (`chainMat`, closed), one variable gadget per variable
column (`varMat`), one all-ones two-vertex block per literal cell, and isolated vertices with a
self-loop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

variable {R : Type*} [CommRing R]

/- Equality of blocks is decidable; instance search needs a larger budget here. -/
local instance instDecidableEqBlock (m V k : ℕ) :
    DecidableEq (Fin (m + 1) ⊕ Fin (V + 1) ⊕ Vtx m V k) :=
  instDecidableEqSum

section Coordinates

variable {φ : CNF} {m V k : ℕ}

theorem rowOf_val {i : ℕ} (h : i < m) : (rowOf m i : ℕ) = i + 1 := by
  simp [rowOf, Nat.mod_eq_of_lt (show i + 1 < m + 1 by omega)]

theorem colOf_val {j : ℕ} (h : j < V) : (colOf V j : ℕ) = j + 1 := by
  simp [colOf, Nat.mod_eq_of_lt (show j + 1 < V + 1 by omega)]

theorem ofNat_val_of_lt {n i : ℕ} (h : i < n + 1) : (Fin.ofNat (n + 1) i : ℕ) = i := by
  simp [Nat.mod_eq_of_lt h]

theorem slotAt_isSome_lt {i j : ℕ} (h : (slotAt φ i j).isSome) : i < φ.length := by
  by_contra hi
  simp only [slotAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (show φ.length ≤ i by omega)] at h
  simp at h

theorem cellSlot_eq_slotAt {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) :
    cellSlot φ r s = slotAt φ (r - 1) (s - 1) := by
  simp [cellSlot, slotAt, hr, hs]

theorem mem_litCells_iff {o : ℕ × ℕ} :
    o ∈ litCells φ V ↔ o.1 < φ.length ∧ o.2 < V ∧ (slotAt φ o.1 o.2).isSome := by
  simp [litCells, and_assoc]

theorem mem_litCells_of_cellSlot {r : Fin (m + 1)} {s : Fin (V + 1)}
    (h : (cellSlot φ r s).isSome) : ((r : ℕ) - 1, (s : ℕ) - 1) ∈ litCells φ V := by
  obtain ⟨hr, hs⟩ := cellSlot_isSome_imp h
  rw [cellSlot_eq_slotAt hr hs] at h
  have := s.isLt
  exact mem_litCells_iff.2 ⟨slotAt_isSome_lt h, by simp only; omega, h⟩

theorem cellSlot_rowOf_colOf {i j : ℕ} (hi : i < m) (hj : j < V) :
    cellSlot φ (rowOf m i) (colOf V j) = slotAt φ i j := by
  rw [rowOf_val hi, colOf_val hj, cellSlot_eq_slotAt (by omega) (by omega)]
  rfl

theorem rowOf_pred (r : Fin (m + 1)) (hr : (r : ℕ) ≠ 0) : rowOf m ((r : ℕ) - 1) = r :=
  Fin.ext (by have := r.isLt; rw [rowOf_val (by omega)]; omega)

theorem colOf_pred (s : Fin (V + 1)) (hs : (s : ℕ) ≠ 0) : colOf V ((s : ℕ) - 1) = s :=
  Fin.ext (by have := s.isLt; rw [colOf_val (by omega)]; omega)

end Coordinates

section Isolated

variable {φ : CNF} {m V k : ℕ}

-- The offsets that the earlier stages isolate in a literal cell: the fixed vertices
-- $3, \dots, 6$ (the exclusive-or gadget) and every ladder offset.
def isoOff : Off k → Prop
  | .inl i => 3 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 6
  | .inr _ => True

-- The vertices isolated by the earlier stages: the vertices `xorG o a` of the exclusive-or
-- gadgets of the literal cells `o` of `litCells φ V`, and the vertices `x` of the ladders `o` of
-- `gridLadders φ m V` (`gridLv φ o x ≠ none`).
def gIso (φ : CNF) {m V k : ℕ} (x : Vtx m V k) : Prop :=
  (∃ o ∈ litCells φ V, ∃ a, xorG o a = x) ∨ ∃ o ∈ gridLadders φ m V, (gridLv φ o x).isSome

theorem isoOff_of_gIso {x : Vtx m V k} (h : gIso φ x) : isoOff x.2.2 := by
  rcases h with ⟨o, -, a, rfl⟩ | ⟨o, -, h⟩
  · simp only [xorG, isoOff]
    omega
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨-, -, -, ℓ, j, h3, -, -⟩ := gridLv_eq_some φ hp
    rw [h3]
    trivial

theorem gIso_of_cellSlot {x : Vtx m V k} (hs : (cellSlot φ x.1 x.2.1).isSome)
    (h : isoOff x.2.2) : gIso φ x := by
  obtain ⟨r, s, o⟩ := x
  obtain ⟨hr0, hs0⟩ := cellSlot_isSome_imp hs
  rcases o with i | ⟨ℓ, j⟩
  · left
    simp only [isoOff] at h
    refine ⟨((r : ℕ) - 1, (s : ℕ) - 1), mem_litCells_of_cellSlot hs, ⟨(i : ℕ) - 3, by omega⟩, ?_⟩
    simp only [xorG, rowOf_pred r hr0, colOf_pred s hs0, Prod.mk.injEq, true_and]
    congr 1
    apply Fin.ext
    simp only
    omega
  · right
    refine ⟨((r, s), ⟨(ℓ : ℕ) / 2, by omega⟩), by simpa [gridLadders] using hs, ?_⟩
    simp only [gridLv, hs, and_self, ite_true]
    split_ifs with h1 h2 <;> try rfl
    omega

theorem cellSlot_eq_none_of_not_gIso {x : Vtx m V k} (hx : ¬ gIso φ x) (h : isoOff x.2.2) :
    cellSlot φ x.1 x.2.1 = none := by
  by_contra hc
  exact hx (gIso_of_cellSlot (Option.isSome_iff_ne_none.2 hc) h)

theorem not_gIso_of_not_isoOff {x : Vtx m V k} (h : ¬ isoOff x.2.2) : ¬ gIso φ x :=
  fun hx => h (isoOff_of_gIso hx)

theorem not_gadget_of_not_gIso {x y : Vtx m V k} (hx : ¬ gIso φ x) (hy : ¬ gIso φ y) :
    ¬ ∃ o ∈ litCells φ V, ∃ a, xorG o a = x ∨ xorG o a = y := by
  rintro ⟨o, ho, a, h | h⟩
  exacts [hx (Or.inl ⟨o, ho, a, h⟩), hy (Or.inl ⟨o, ho, a, h⟩)]

theorem xorV_snd_ne_inr (o : ℕ × ℕ) (p : Fin 4 × Fin k) :
    (xorV φ o : Vtx m V k).2.2 ≠ .inr p := by
  unfold xorV
  split_ifs <;> simp

theorem xorU_inj (hm : φ.length ≤ m) {o o' : ℕ × ℕ} (ho : o ∈ litCells φ V)
    (ho' : o' ∈ litCells φ V) (h : (xorU o : Vtx m V k) = xorU o') : o = o' := by
  obtain ⟨h1, h2, -⟩ := mem_litCells_iff.1 ho
  obtain ⟨h1', h2', -⟩ := mem_litCells_iff.1 ho'
  have e1 := congrArg (fun z : Vtx m V k => (z.1 : ℕ)) h
  have e2 := congrArg (fun z : Vtx m V k => (z.2.1 : ℕ)) h
  simp only [xorU] at e1 e2
  rw [rowOf_val (by omega), rowOf_val (by omega)] at e1
  rw [ofNat_val_of_lt (by omega), ofNat_val_of_lt (by omega)] at e2
  exact Prod.ext (by omega) e2

theorem xorV_fst_val (hm : φ.length ≤ m) {o : ℕ × ℕ} (ho : o ∈ litCells φ V) :
    ((xorV φ o : Vtx m V k).1 : ℕ) = o.1 := by
  obtain ⟨h1, -, -⟩ := mem_litCells_iff.1 ho
  unfold xorV
  split_ifs with h
  · simp [h]
  · exact ofNat_val_of_lt (by omega)

theorem xorV_inj (hm : φ.length ≤ m) {o o' : ℕ × ℕ} (ho : o ∈ litCells φ V)
    (ho' : o' ∈ litCells φ V) (h : (xorV φ o : Vtx m V k) = xorV φ o') : o = o' := by
  obtain ⟨-, h2, -⟩ := mem_litCells_iff.1 ho
  obtain ⟨-, h2', -⟩ := mem_litCells_iff.1 ho'
  have e1 := congrArg (fun z : Vtx m V k => (z.1 : ℕ)) h
  have e2 := congrArg (fun z : Vtx m V k => (z.2.1 : ℕ)) h
  simp only [xorV_fst_val hm ho, xorV_fst_val hm ho'] at e1
  have c : ∀ o : ℕ × ℕ, (xorV φ o : Vtx m V k).2.1 = colOf V o.2 := fun o => by
    unfold xorV; split_ifs <;> rfl
  simp only [c, colOf_val h2, colOf_val h2'] at e2
  exact Prod.ext e1 (by omega)

end Isolated

section Entries

variable {φ : CNF} {m V k : ℕ} {T : Finset (ℕ × ℕ)}

theorem gridW_iso {x y : Vtx m V k} (h : gIso φ x ∨ gIso φ y) :
    (gridW φ m V k T : Matrix _ _ R) x y = if x = y then 1 else 0 := by
  unfold gridW
  by_cases hg : ∃ o ∈ litCells φ V, ∃ a, xorG o a = x ∨ xorG o a = y
  · exact xorFamilyRest_apply_gadget hg
  have hl : ∃ o ∈ gridLadders φ m V, (gridLv φ o x).isSome ∨ (gridLv φ o y).isSome := by
    rcases h with (⟨o, ho, a, ha⟩ | ⟨o, ho, h⟩) | (⟨o, ho, a, ha⟩ | ⟨o, ho, h⟩)
    · exact absurd ⟨o, ho, a, Or.inl ha⟩ hg
    · exact ⟨o, ho, Or.inl h⟩
    · exact absurd ⟨o, ho, a, Or.inr ha⟩ hg
    · exact ⟨o, ho, Or.inr h⟩
  have hxy : (∃ p, x.2.2 = .inr p) ∨ (∃ p, y.2.2 = .inr p) := by
    obtain ⟨o, -, h | h⟩ := hl <;> obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h <;>
      obtain ⟨-, -, -, ℓ, j, h3, -, -⟩ := gridLv_eq_some φ hp
    exacts [Or.inl ⟨_, h3⟩, Or.inr ⟨_, h3⟩]
  by_cases hu : ∃ o ∈ litCells φ V ∩ T, xorU o = x
  · rw [xorFamilyRest_apply_u hg hu]
    obtain ⟨o, -, rfl⟩ := hu
    have h1 : ¬ ∃ o' ∈ litCells φ V ∩ T, (xorU o' : Vtx m V k) = xorU o ∧ xorU' o' = y := by
      rintro ⟨o', -, -, rfl⟩
      rcases hxy with ⟨p, h⟩ | ⟨p, h⟩ <;> simp [xorU, xorU'] at h
    have h2 : (xorU o : Vtx m V k) ≠ y := by
      rintro rfl
      rcases hxy with ⟨p, h⟩ | ⟨p, h⟩ <;> simp [xorU] at h
    rw [ite_eq_right h1, ite_eq_right h2]
  by_cases hv : ∃ o ∈ litCells φ V \ T, xorV φ o = x
  · rw [xorFamilyRest_apply_v hg hu hv]
    obtain ⟨o, -, rfl⟩ := hv
    have h1 : ¬ ∃ o' ∈ litCells φ V \ T, (xorV φ o' : Vtx m V k) = xorV φ o ∧ xorV' φ o' = y := by
      rintro ⟨o', -, -, rfl⟩
      rcases hxy with ⟨p, h⟩ | ⟨p, h⟩
      · exact xorV_snd_ne_inr o p h
      · simp [xorV'] at h
    have h2 : (xorV φ o : Vtx m V k) ≠ y := by
      rintro rfl
      rcases hxy with ⟨p, h⟩ | ⟨p, h⟩ <;> exact xorV_snd_ne_inr o p h
    rw [ite_eq_right h1, ite_eq_right h2]
  rw [xorFamilyRest_apply_rest hg hu hv]
  exact ladderFamilyResult_of_exists hl

theorem gridW_u (hm : φ.length ≤ m) {x y : Vtx m V k} (hx : ¬ gIso φ x) (hy : ¬ gIso φ y)
    {o : ℕ × ℕ} (ho : o ∈ litCells φ V ∩ T) (hxo : xorU o = x) :
    (gridW φ m V k T : Matrix _ _ R) x y = if xorU' o = y then 1 else 0 := by
  unfold gridW
  rw [xorFamilyRest_apply_u (not_gadget_of_not_gIso hx hy) ⟨o, ho, hxo⟩]
  refine if_congr ⟨?_, fun h => ⟨o, ho, hxo, h⟩⟩ rfl rfl
  rintro ⟨o', ho', h1, h2⟩
  rw [xorU_inj hm (Finset.mem_inter.1 ho).1 (Finset.mem_inter.1 ho').1 (hxo.trans h1.symm)]
  exact h2

theorem gridW_v (hm : φ.length ≤ m) {x y : Vtx m V k} (hx : ¬ gIso φ x) (hy : ¬ gIso φ y)
    (hu : ∀ o ∈ litCells φ V ∩ T, xorU o ≠ x) {o : ℕ × ℕ} (ho : o ∈ litCells φ V \ T)
    (hxo : xorV φ o = x) :
    (gridW φ m V k T : Matrix _ _ R) x y = if xorV' φ o = y then 1 else 0 := by
  unfold gridW
  rw [xorFamilyRest_apply_v (not_gadget_of_not_gIso hx hy) (fun ⟨o, ho, h⟩ => hu o ho h)
    ⟨o, ho, hxo⟩]
  refine if_congr ⟨?_, fun h => ⟨o, ho, hxo, h⟩⟩ rfl rfl
  rintro ⟨o', ho', h1, h2⟩
  rw [xorV_inj hm (Finset.mem_sdiff.1 ho).1 (Finset.mem_sdiff.1 ho').1 (hxo.trans h1.symm)]
  exact h2

theorem gIso_gridLp {o : (Fin (m + 1) × Fin (V + 1)) × Fin 2} (ho : o ∈ gridLadders φ m V) :
    gIso φ (gridLp o : Vtx m V k) := by
  apply gIso_of_cellSlot (by simpa [gridLadders, gridLp] using ho)
  simp only [gridLp, isoOff]
  split_ifs <;> simp

theorem gridW_rest {x y : Vtx m V k} (hx : ¬ gIso φ x) (hy : ¬ gIso φ y)
    (hu : ∀ o ∈ litCells φ V ∩ T, xorU o ≠ x) (hv : ∀ o ∈ litCells φ V \ T, xorV φ o ≠ x) :
    (gridW φ m V k T : Matrix _ _ R) x y = if vadj φ m V k x y then 1 else 0 := by
  unfold gridW
  rw [xorFamilyRest_apply_rest (not_gadget_of_not_gIso hx hy) (fun ⟨o, ho, h⟩ => hu o ho h)
    (fun ⟨o, ho, h⟩ => hv o ho h)]
  unfold gridInt
  rw [ladderFamilyResult_eq_of_not_exists]
  · rfl
  · rintro ⟨o, ho, h | h⟩
    exacts [hx (Or.inr ⟨o, ho, h⟩), hy (Or.inr ⟨o, ho, h⟩)]
  · rintro o ho ⟨rfl, -⟩
    exact hx (gIso_gridLp ho)

end Entries

section Fibres

variable {φ : CNF} {m V k : ℕ} {T : Finset (ℕ × ℕ)}

-- The block of a vertex. A fixed vertex `x = (r, s, inl i)` goes to the clause row `inl r`
-- when $i = 0$ and $r \ne 0$; otherwise to the variable column `inr (inl s)` when $i = 0$ and
-- $s \ne 0$, or $i \in \{1, 2\}$, $r \ne 0$ and $s \ne 0$; otherwise to `inr (inr (r, s, inl 7))`
-- when $i = 8$ and cell $(r, s)$ holds a literal (the all-ones two-vertex block on the fixed
-- vertices $7$ and $8$); and otherwise to `inr (inr x)`. A ladder vertex `x` goes to
-- `inr (inr x)`.
def fib (φ : CNF) {m V k : ℕ} : Vtx m V k → Fin (m + 1) ⊕ Fin (V + 1) ⊕ Vtx m V k
  | (r, s, .inl i) =>
    if (i : ℕ) = 0 ∧ (r : ℕ) ≠ 0 then .inl r
    else if ((i : ℕ) = 0 ∧ (s : ℕ) ≠ 0) ∨ (((i : ℕ) = 1 ∨ (i : ℕ) = 2) ∧ (r : ℕ) ≠ 0 ∧ (s : ℕ) ≠ 0)
      then .inr (.inl s)
    else if (i : ℕ) = 8 ∧ (cellSlot φ r s).isSome then .inr (.inr (r, s, .inl 7))
    else .inr (.inr (r, s, .inl i))
  | (r, s, .inr p) => .inr (.inr (r, s, .inr p))

theorem fib_clause (r : Fin (m + 1)) (s : Fin (V + 1)) (hr : (r : ℕ) ≠ 0) :
    fib φ ((r, s, .inl 0) : Vtx m V k) = .inl r := by
  simp [fib, hr]

theorem fib_hub (s : Fin (V + 1)) (hs : (s : ℕ) ≠ 0) :
    fib φ ((0, s, .inl 0) : Vtx m V k) = .inr (.inl s) := by
  simp [fib, hs]

theorem fib_path (r : Fin (m + 1)) (s : Fin (V + 1)) (i : Fin 9) (hr : (r : ℕ) ≠ 0)
    (hs : (s : ℕ) ≠ 0) (hi : (i : ℕ) = 1 ∨ (i : ℕ) = 2) :
    fib φ ((r, s, .inl i) : Vtx m V k) = .inr (.inl s) := by
  have : (i : ℕ) ≠ 0 := by omega
  simp [fib, this, hr, hs, hi]

theorem pathOff_val (b : Option Bool) : (pathOff b : ℕ) = 1 ∨ (pathOff b : ℕ) = 2 := by
  unfold pathOff
  split_ifs <;> simp

theorem fib_xorU_eq (hm : φ.length ≤ m) {o : ℕ × ℕ} (ho : o ∈ litCells φ V) :
    fib φ (xorU o : Vtx m V k) = .inl (rowOf m o.1) := by
  obtain ⟨h1, -, -⟩ := mem_litCells_iff.1 ho
  exact fib_clause _ _ (by rw [rowOf_val (by omega)]; omega)

theorem fib_xorU (hm : φ.length ≤ m) {o : ℕ × ℕ} (ho : o ∈ litCells φ V) :
    fib φ (xorU o : Vtx m V k) = fib φ (xorU' o : Vtx m V k) := by
  obtain ⟨h1, -, -⟩ := mem_litCells_iff.1 ho
  rw [fib_xorU_eq hm ho]
  exact (fib_clause _ _ (by rw [rowOf_val (by omega)]; omega)).symm

theorem fib_xorV_eq (hm : φ.length ≤ m) {o : ℕ × ℕ} (ho : o ∈ litCells φ V) :
    fib φ (xorV φ o : Vtx m V k) = .inr (.inl (colOf V o.2)) := by
  obtain ⟨h1, h2, -⟩ := mem_litCells_iff.1 ho
  have hc : (colOf V o.2 : ℕ) ≠ 0 := by rw [colOf_val h2]; omega
  unfold xorV
  split_ifs with h0
  · exact fib_hub _ hc
  · exact fib_path _ _ _ (by rw [ofNat_val_of_lt (by omega)]; exact h0) hc (pathOff_val _)

theorem fib_xorV (hm : φ.length ≤ m) {o : ℕ × ℕ} (ho : o ∈ litCells φ V) :
    fib φ (xorV φ o : Vtx m V k) = fib φ (xorV' φ o : Vtx m V k) := by
  obtain ⟨h1, h2, -⟩ := mem_litCells_iff.1 ho
  have hr : (rowOf m o.1 : ℕ) ≠ 0 := by rw [rowOf_val (by omega)]; omega
  have hc : (colOf V o.2 : ℕ) ≠ 0 := by rw [colOf_val h2]; omega
  rw [fib_xorV_eq hm ho]
  exact (fib_path _ _ _ hr hc (pathOff_val _)).symm

set_option linter.flexible false in
-- The case analysis runs over the offsets of both vertices.
theorem fib_eq_of_vadj {x y : Vtx m V k} (hx : ¬ gIso φ x) (hy : ¬ gIso φ y)
    (h : vadj φ m V k x y = true) : fib φ x = fib φ y := by
  have hxn : isoOff x.2.2 → cellSlot φ x.1 x.2.1 = none := cellSlot_eq_none_of_not_gIso hx
  have hyn : isoOff y.2.2 → cellSlot φ y.1 y.2.1 = none := cellSlot_eq_none_of_not_gIso hy
  clear hx hy
  obtain ⟨⟨xr, hxr⟩, ⟨xs, hxs⟩, xo⟩ := x
  obtain ⟨⟨yr, hyr⟩, ⟨ys, hys⟩, yo⟩ := y
  rcases xo with i | ⟨ℓ, ⟨j, hj⟩⟩ <;> rcases yo with i' | ⟨ℓ', ⟨j', hj'⟩⟩ <;> (try fin_cases i) <;>
    (try fin_cases i') <;> (try fin_cases ℓ) <;> (try fin_cases ℓ') <;>
    simp [isoOff] at hxn hyn <;>
    simp [vadj, valRule, selfLoop, activeKind, edgeRule, offKind, offIdx, hxn, hyn] at h <;>
    simp [fib, hxn, hyn] <;> (try split_ifs) <;> simp_all <;> (casesm* _ ∨ _, _ ∧ _) <;> omega

theorem gridW_fib (hm : φ.length ≤ m) {x y : Vtx m V k} (h : fib φ x ≠ fib φ y) :
    (gridW φ m V k T : Matrix _ _ R) x y = 0 := by
  by_cases hi : gIso φ x ∨ gIso φ y
  · rw [gridW_iso hi, ite_eq_right]
    rintro rfl
    exact h rfl
  rw [not_or] at hi
  obtain ⟨hx, hy⟩ := hi
  by_cases hu : ∃ o ∈ litCells φ V ∩ T, xorU o = x
  · obtain ⟨o, ho, hxo⟩ := hu
    rw [gridW_u hm hx hy ho hxo, ite_eq_right]
    rintro rfl
    exact h (hxo ▸ fib_xorU hm (Finset.mem_inter.1 ho).1)
  simp only [not_exists, not_and] at hu
  by_cases hv : ∃ o ∈ litCells φ V \ T, xorV φ o = x
  · obtain ⟨o, ho, hxo⟩ := hv
    rw [gridW_v hm hx hy hu ho hxo, ite_eq_right]
    rintro rfl
    exact h (hxo ▸ fib_xorV hm (Finset.mem_sdiff.1 ho).1)
  simp only [not_exists, not_and] at hv
  rw [gridW_rest hx hy hu hv, ite_eq_right]
  intro hadj
  exact h (fib_eq_of_vadj hx hy hadj)

end Fibres

section ClauseBlock

variable {φ : CNF} {m V k : ℕ} {T : Finset (ℕ × ℕ)}

-- The slot kinds of the clause gadget of grid row $r$: slot $t$ is `empty` when cell $(r, t)$
-- holds no literal, `used` when it holds one and $(r - 1, t - 1) \in T$, and `unused`
-- otherwise.
def ckind (φ : CNF) (T : Finset (ℕ × ℕ)) (r t : ℕ) : SlotKind :=
  match cellSlot φ r t with
  | none => .empty
  | some _ => if (r - 1, t - 1) ∈ T then .used else .unused

theorem ckind_eq_empty {r t : ℕ} : ckind φ T r t = .empty ↔ cellSlot φ r t = none := by
  unfold ckind
  rcases cellSlot φ r t with _ | b
  · simp
  · simp only [reduceCtorEq, iff_false]
    split_ifs <;> simp

theorem ckind_eq_used {r t : ℕ} :
    ckind φ T r t = .used ↔ (cellSlot φ r t).isSome ∧ (r - 1, t - 1) ∈ T := by
  unfold ckind
  rcases cellSlot φ r t with _ | b
  · simp
  · split_ifs with h <;> simp [h]

theorem ckind_eq_unused {r t : ℕ} :
    ckind φ T r t = .unused ↔ (cellSlot φ r t).isSome ∧ (r - 1, t - 1) ∉ T := by
  unfold ckind
  rcases cellSlot φ r t with _ | b
  · simp
  · split_ifs with h <;> simp [h]

set_option linter.flexible false in
set_option maxHeartbeats 1000000 in
-- The final case analysis runs over the slots of the two cells.
theorem gridW_clause (hm : φ.length ≤ m) (hT : T ⊆ litCells φ V) (r : Fin (m + 1))
    (hr : (r : ℕ) ≠ 0) (a b : ℕ) (ha : a < V + 1) (hb : b < V + 1) :
    (gridW φ m V k T : Matrix _ _ R) (r, ⟨a, ha⟩, .inl 0) (r, ⟨b, hb⟩, .inl 0) =
      chainEntry V (ckind φ T r) false a b := by
  have hx : ¬ gIso φ ((r, ⟨a, ha⟩, .inl 0) : Vtx m V k) :=
    not_gIso_of_not_isoOff (by simp [isoOff])
  have hy : ¬ gIso φ ((r, ⟨b, hb⟩, .inl 0) : Vtx m V k) :=
    not_gIso_of_not_isoOff (by simp [isoOff])
  have hrm := r.isLt
  unfold chainEntry
  by_cases hu : a + 1 ≤ V ∧ ckind φ T r (a + 1) = .used
  · rw [ite_eq_left hu]
    obtain ⟨-, hc⟩ := ckind_eq_used.1 hu.2
    simp only [Nat.add_sub_cancel] at hc
    have ho : ((r : ℕ) - 1, a) ∈ litCells φ V ∩ T := Finset.mem_inter.2 ⟨hT hc, hc⟩
    have hxo : (xorU ((r : ℕ) - 1, a) : Vtx m V k) = (r, ⟨a, ha⟩, .inl 0) := by
      simp only [xorU, rowOf_pred r hr]
      congr
      exact Fin.ext (ofNat_val_of_lt ha)
    rw [gridW_u hm hx hy ho hxo]
    refine if_congr ?_ rfl rfl
    simp only [xorU', rowOf_pred r hr, Prod.mk.injEq, true_and, and_true, Fin.ext_iff,
      colOf_val (show a < V by omega)]
    constructor <;> intro h <;> omega
  · rw [ite_eq_right hu]
    have hu' : ∀ o ∈ litCells φ V ∩ T, (xorU o : Vtx m V k) ≠ (r, ⟨a, ha⟩, .inl 0) := by
      intro o ho h
      obtain ⟨h1, h2, h3⟩ := mem_litCells_iff.1 (Finset.mem_inter.1 ho).1
      have e1 := congrArg (fun z : Vtx m V k => (z.1 : ℕ)) h
      have e2 := congrArg (fun z : Vtx m V k => (z.2.1 : ℕ)) h
      simp only [xorU] at e1 e2
      rw [rowOf_val (by omega)] at e1
      rw [ofNat_val_of_lt (by omega)] at e2
      apply hu
      refine ⟨by omega, ckind_eq_used.2 ⟨?_, ?_⟩⟩
      · rw [cellSlot_eq_slotAt hr (by omega), show a + 1 - 1 = o.2 by omega,
          show (r : ℕ) - 1 = o.1 by omega]
        exact h3
      · rw [show ((r : ℕ) - 1, a + 1 - 1) = o from Prod.ext (by dsimp only; omega)
          (by dsimp only; omega)]
        exact (Finset.mem_inter.1 ho).2
    have hv' : ∀ o ∈ litCells φ V \ T, (xorV φ o : Vtx m V k) ≠ (r, ⟨a, ha⟩, .inl 0) := by
      intro o _ h
      unfold xorV at h
      split_ifs at h with h0
      · have := congrArg (fun z : Vtx m V k => (z.1 : ℕ)) h
        simp only [Fin.val_zero] at this
        omega
      · have := congrArg (fun z : Vtx m V k => z.2.2) h
        simp only [Sum.inl.injEq] at this
        have hp := pathOff_val (slotAt φ o.1 o.2)
        rw [this] at hp
        simp at hp
    rw [gridW_rest hx hy hu' hv']
    have e1 : (b = a + 1 ∧ ckind φ T r (a + 1) = .empty) ↔
        (b = a + 1 ∧ cellSlot φ r b = none) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h1]; exact ckind_eq_empty.1 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, ckind_eq_empty.2 (by rw [← h1]; exact h2)⟩
    rw [if_congr e1 rfl rfl]
    simp only [ne_eq, ckind_eq_empty]
    have c0 : cellSlot φ r 0 = none := by simp [cellSlot]
    clear hu' hv' hx hy e1 hu
    simp only [vadj, valRule, selfLoop, activeKind, edgeRule, offKind, offIdx]
    by_cases hba : b = a
    · subst b
      by_cases ha0 : a = 0
      · subst a
        have hr' : r ≠ 0 := fun h => hr (by simp [h])
        rcases Nat.eq_zero_or_pos V with hV | hV
        · subst hV
          simp [c0, hr']
        · simp [c0, hr', show V ≠ 0 by omega, show 0 ≠ V by omega]
      · rcases hcs : cellSlot φ r a with _ | bs <;> simp_all
    · by_cases ha0 : a = 0
      · subst a
        rcases hct : cellSlot φ r b with _ | bt <;> simp_all
      · by_cases hb0 : b = 0
        · subst b
          rcases hcs : cellSlot φ r a with _ | bs <;> simp_all <;> split_ifs <;> simp_all
        · rcases hcs : cellSlot φ r a with _ | bs <;> rcases hct : cellSlot φ r b with _ | bt <;>
            simp_all <;> split_ifs <;> simp_all <;> omega

theorem pm_chainMat_ckind (r : Fin (m + 1)) (hr : (r : ℕ) ≠ 0) :
    pm (chainMat V (ckind φ T r) false : Matrix _ _ R) =
      if ∃ s < V, (slotAt φ ((r : ℕ) - 1) s).isSome ∧ ((r : ℕ) - 1, s) ∉ T then 1 else 0 := by
  rw [pm_chainMat]
  refine if_congr ?_ rfl rfl
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨t, htV, ht0, hk⟩
    obtain ⟨h1, h2⟩ := ckind_eq_unused.1 hk
    rw [cellSlot_eq_slotAt hr (by omega)] at h1
    exact ⟨t - 1, by omega, h1, h2⟩
  · rintro ⟨t, htV, h1, h2⟩
    refine ⟨t + 1, by omega, by omega, ckind_eq_unused.2 ⟨?_, by simpa using h2⟩⟩
    rw [cellSlot_eq_slotAt hr (by omega)]
    simpa using h1

end ClauseBlock

section VariableBlock

variable {φ : CNF} {m V k : ℕ} {T : Finset (ℕ × ℕ)}

-- The vertices of the variable gadget of grid column $s$: `none` is the hub `(0, s, inl 0)`,
-- and `some (b, r)` is the vertex of cell $(r + 1, s)$ on the true path (fixed vertex $1$) when $b$
-- is true and on the false path (fixed vertex $2$) otherwise.
def eVar {m V k : ℕ} (s : Fin (V + 1)) : Option (Bool × Fin m) → Vtx m V k
  | none => (0, s, .inl 0)
  | some (b, r) => (r.succ, s, .inl (if b then 1 else 2))

-- The occurrences of variable $j$ on the paths of its gadget: `occ φ T j r` is `none` when slot
-- $j$ of clause $r$ holds no literal, and `some (b, u)` when it holds the literal $x_j = b$, with
-- $u$ true exactly when $(r, j) \notin T$.
def occ (φ : CNF) (T : Finset (ℕ × ℕ)) (j : ℕ) {m : ℕ} (r : Fin m) : Option (Bool × Bool) :=
  (slotAt φ r j).map fun b => (b, decide (((r : ℕ), j) ∉ T))

theorem occ_eq_some {j : ℕ} {r : Fin m} {b u : Bool} :
    occ φ T j r = some (b, u) ↔ slotAt φ r j = some b ∧ u = decide (((r : ℕ), j) ∉ T) := by
  simp only [occ, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨c, h1, rfl, rfl⟩
    exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨b, h1, rfl, rfl⟩

theorem eVar_injective (s : Fin (V + 1)) : Function.Injective (eVar s : _ → Vtx m V k) := by
  rintro (_ | ⟨b, r⟩) (_ | ⟨b', r'⟩) h
  · rfl
  · simp only [eVar, Prod.mk.injEq] at h
    exact absurd h.1.symm (Fin.succ_ne_zero _)
  · simp only [eVar, Prod.mk.injEq] at h
    exact absurd h.1 (Fin.succ_ne_zero _)
  · simp only [eVar, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    rw [Fin.succ_inj.1 h1]
    cases b <;> cases b' <;> simp_all

theorem cellSlot_succ (s : Fin (V + 1)) (hs : (s : ℕ) ≠ 0) (r : ℕ) :
    cellSlot φ (r + 1) s = slotAt φ r ((s : ℕ) - 1) := by
  rw [cellSlot_eq_slotAt (by omega) hs]
  rfl

set_option linter.flexible false in
set_option maxHeartbeats 1000000 in
-- The case analysis runs over the two vertices, the slots and the choice.
theorem gridW_var (hm : φ.length = m) (s : Fin (V + 1)) (hs : (s : ℕ) ≠ 0)
    (x y : Option (Bool × Fin m)) :
    (gridW φ m V k T : Matrix _ _ R) (eVar s x) (eVar s y) =
      varMat m (occ φ T ((s : ℕ) - 1)) x y := by
  have hjV : (s : ℕ) - 1 < V := by have := s.isLt; omega
  have hsj : colOf V ((s : ℕ) - 1) = s := colOf_pred s hs
  have hiso : ∀ z, ¬ gIso φ (eVar s z : Vtx m V k) := by
    intro z
    apply not_gIso_of_not_isoOff
    rcases z with _ | ⟨b, r⟩
    · simp [eVar, isoOff]
    · cases b <;> simp [eVar, isoOff]
  have hu : ∀ z, ∀ o ∈ litCells φ V ∩ T, (xorU o : Vtx m V k) ≠ eVar s z := by
    intro z o ho h
    obtain ⟨h1, -, -⟩ := mem_litCells_iff.1 (Finset.mem_inter.1 ho).1
    rcases z with _ | ⟨b, r⟩
    · have := congrArg (fun z : Vtx m V k => (z.1 : ℕ)) h
      simp only [xorU, eVar, rowOf_val (show o.1 < m by omega), Fin.val_zero] at this
      omega
    · have := congrArg (fun z : Vtx m V k => z.2.2) h
      cases b <;> simp [xorU, eVar] at this
  have hs' : s ≠ 0 := fun h => hs (by simp [h])
  conv_rhs => rw [varMat, Matrix.of_apply]
  by_cases hF : ∃ b r, varPrev b r = x ∧ occ φ T ((s : ℕ) - 1) r = some (b, true)
  · rw [ite_eq_left hF]
    obtain ⟨b, r, hx, hocc⟩ := hF
    obtain ⟨hsl, hnT⟩ := occ_eq_some.1 hocc
    have hnT' : ((r : ℕ), (s : ℕ) - 1) ∉ T := by simpa using hnT.symm
    have hr := r.isLt
    have ho : ((r : ℕ), (s : ℕ) - 1) ∈ litCells φ V \ T :=
      Finset.mem_sdiff.2 ⟨mem_litCells_iff.2 ⟨by omega, hjV, by simp [hsl]⟩, hnT'⟩
    have hxo : xorV φ ((r : ℕ), (s : ℕ) - 1) = (eVar s x : Vtx m V k) := by
      subst hx
      by_cases h0 : (r : ℕ) = 0
      · have : varPrev b r = none := varPrev_eq_none.2 h0
        rw [this]
        simp [xorV, h0, eVar, hsj]
      · have : varPrev b r = some (b, ⟨(r : ℕ) - 1, by omega⟩) :=
          varPrev_eq_some.2 ⟨rfl, by simp only; omega⟩
        rw [this]
        simp only [xorV, h0, ite_false, eVar, hsj, hsl, Prod.mk.injEq, true_and]
        refine ⟨Fin.ext ?_, ?_⟩
        · rw [ofNat_val_of_lt (by omega)]
          simp only [Fin.val_succ]
          omega
        · cases b <;> simp [pathOff]
    rw [gridW_v hm.le (hiso x) (hiso y) (hu x) ho hxo]
    have hv' : xorV' φ ((r : ℕ), (s : ℕ) - 1) = (eVar s (some (b, r)) : Vtx m V k) := by
      simp only [xorV', eVar, hsj, hsl, Prod.mk.injEq, true_and]
      refine ⟨Fin.ext ?_, ?_⟩
      · rw [rowOf_val (by omega), Fin.val_succ]
      · cases b <;> simp [pathOff]
    rw [hv']
    refine if_congr ⟨fun h => ⟨b, r, hx, hocc, (eVar_injective s h).symm⟩, ?_⟩ rfl rfl
    rintro ⟨b', r', hx', hocc', rfl⟩
    have hrr : r' = r := val_eq_of_varPrev_eq (hx'.trans hx.symm)
    subst hrr
    rw [hocc] at hocc'
    simp only [Option.some.injEq, Prod.mk.injEq] at hocc'
    rw [hocc'.1]
  · rw [ite_eq_right hF]
    simp only [not_exists, not_and] at hF
    have hv : ∀ o ∈ litCells φ V \ T, xorV φ o ≠ (eVar s x : Vtx m V k) := by
      rintro ⟨o1, o2⟩ ho h
      obtain ⟨hl, hnT⟩ := Finset.mem_sdiff.1 ho
      obtain ⟨h1, h2, h3⟩ := mem_litCells_iff.1 hl
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h3
      simp only at h1 h2 hc
      have c2 : (xorV φ (o1, o2) : Vtx m V k).2.1 = colOf V o2 := by
        unfold xorV; split_ifs <;> rfl
      have hcol := congrArg (fun z : Vtx m V k => (z.2.1 : ℕ)) h
      simp only [c2, colOf_val h2] at hcol
      have hrow := congrArg (fun z : Vtx m V k => (z.1 : ℕ)) h
      simp only [xorV_fst_val hm.le hl] at hrow
      rcases x with _ | ⟨b, r⟩
      · simp only [eVar, Fin.val_zero] at hrow hcol
        have e1 : o1 = 0 := by omega
        have e2 : o2 = (s : ℕ) - 1 := by omega
        subst e1 e2
        apply hF c ⟨0, by omega⟩ (varPrev_eq_none.2 rfl)
        rw [occ_eq_some]
        exact ⟨hc, by simpa using hnT⟩
      · simp only [eVar, Fin.val_succ] at hrow hcol
        have hoff := congrArg (fun z : Vtx m V k => z.2.2) h
        simp only [xorV, show o1 ≠ 0 by omega, ite_false, eVar, Sum.inl.injEq, hc] at hoff
        have hcb : c = b := by
          rcases b <;> rcases c <;> simp_all [pathOff]
        subst hcb
        have e2 : o2 = (s : ℕ) - 1 := by omega
        subst e2
        apply hF c ⟨o1, by omega⟩ (varPrev_eq_some.2 ⟨rfl, by simp only; omega⟩)
        rw [occ_eq_some]
        exact ⟨hc, by simpa using hnT⟩
    rw [gridW_rest (hiso x) (hiso y) (hu x) hv]
    clear hv hu hiso
    rcases x with _ | ⟨b, ⟨r, hr⟩⟩ <;> rcases y with _ | ⟨b', ⟨r', hr'⟩⟩
    · simp [eVar, vadj, valRule, selfLoop, activeKind, edgeRule, offKind, offIdx, hs']
    · have h1 := hF b' ⟨r', hr'⟩
      simp only [varPrev_eq_none, occ_eq_some] at h1
      clear hF
      simp [eVar, vadj, valRule, selfLoop, activeKind, edgeRule, offKind, offIdx, hs,
        varPrev_eq_none, occ_eq_some, cellSlot_succ s hs]
      rcases hsl : slotAt φ r' ((s : ℕ) - 1) with _ | c <;> rcases b' <;> (try rcases c) <;>
        simp_all <;> (intro h0 h2; subst h0; exact absurd (h1 rfl hsl) h2)
    · clear hF
      cases b <;> simp [eVar, vadj, valRule, selfLoop, activeKind, edgeRule, offKind, offIdx,
        hs]
    · have h1 := hF b ⟨r', hr'⟩
      simp only [varPrev_eq_some, occ_eq_some] at h1
      clear hF
      rcases b <;> rcases b' <;>
        simp [eVar, vadj, valRule, selfLoop, activeKind, edgeRule, offKind, offIdx, hs,
          varPrev_eq_some, occ_eq_some, cellSlot_succ s hs] at h1 ⊢ <;>
        rcases hsl : slotAt φ r' ((s : ℕ) - 1) with _ | c <;> (try rcases c) <;>
        simp_all <;> split_ifs <;> first | (exfalso; omega) | (exfalso; tauto) | simp

theorem occ_forall (j : ℕ) (b c : Bool) :
    (∀ (r : Fin m) u, occ φ T j r = some (b, u) → u = c) ↔
      ∀ r < m, slotAt φ r j = some b → ((r, j) ∉ T ↔ c = true) := by
  constructor
  · intro h r hr hs
    have := h ⟨r, hr⟩ _ (occ_eq_some.2 ⟨hs, rfl⟩)
    rw [← this]
    simp
  · intro h r u hru
    obtain ⟨h1, rfl⟩ := occ_eq_some.1 hru
    have := h r r.isLt h1
    cases c <;> simp_all

end VariableBlock

section Assembly

variable {φ : CNF} {m V k : ℕ} {T : Finset (ℕ × ℕ)}

theorem pm_submatrix_empty {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop)
    [DecidablePred p] (h : ∀ x, ¬ p x) (M : Matrix ι ι R) :
    pm (M.submatrix (Subtype.val : {x // p x} → ι) Subtype.val) = 1 := by
  rw [pm_submatrix_subtype_eq p (Fin.elim0 : Fin 0 → ι) (fun a => a.elim0)
    (fun x => ⟨fun hx => absurd hx (h x), fun ⟨a, _⟩ => a.elim0⟩)]
  exact pm_fin_zero _

theorem pm_submatrix_single {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop)
    [DecidablePred p] (y : ι) (h : ∀ x, p x ↔ y = x) (M : Matrix ι ι R) :
    pm (M.submatrix (Subtype.val : {x // p x} → ι) Subtype.val) = M y y := by
  rw [pm_submatrix_subtype_eq p (fun _ : Fin 1 => y) (fun a b _ => Subsingleton.elim a b)
    (fun x => ⟨fun hx => ⟨0, (h x).1 hx⟩, fun ⟨_, hx⟩ => (h x).2 hx⟩), pm_fin_expand,
    pm_fin_zero]
  simp

theorem pm_bool_ones (M : Matrix Bool Bool R) (h : ∀ a b, M a b = 1) : pm M = 2 := by
  simp [pm, h, Fintype.card_perm]

theorem fib_eq_inl_iff (r : Fin (m + 1)) (x : Vtx m V k) :
    fib φ x = .inl r ↔ (r : ℕ) ≠ 0 ∧ ∃ t, ((r, t, .inl 0) : Vtx m V k) = x := by
  constructor
  · intro h
    obtain ⟨r', s', o⟩ := x
    rcases o with i | p
    · simp only [fib] at h
      split_ifs at h with h1
      simp only [Sum.inl.injEq] at h
      subst h
      refine ⟨h1.2, s', ?_⟩
      rw [show i = 0 from Fin.ext h1.1]
    · simp [fib] at h
  · rintro ⟨hr, t, rfl⟩
    exact fib_clause r t hr

theorem fib_eVar (s : Fin (V + 1)) (hs : (s : ℕ) ≠ 0) (a : Option (Bool × Fin m)) :
    fib φ (eVar s a : Vtx m V k) = .inr (.inl s) := by
  rcases a with _ | ⟨b, r⟩
  · exact fib_hub s hs
  · exact fib_path _ _ _ (by simp) hs (by cases b <;> simp)

theorem fib_eq_inr_inl_iff (s : Fin (V + 1)) (x : Vtx m V k) :
    fib φ x = .inr (.inl s) ↔ (s : ℕ) ≠ 0 ∧ ∃ a, (eVar s a : Vtx m V k) = x := by
  constructor
  · intro h
    obtain ⟨r', s', o⟩ := x
    rcases o with i | p
    · simp only [fib] at h
      split_ifs at h with h1 h2 h3 <;> simp only [reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq] at h
      subst h
      rcases h2 with ⟨hi, hs'⟩ | ⟨hi, hr', hs'⟩
      · refine ⟨hs', none, ?_⟩
        simp only [eVar, Prod.mk.injEq, true_and]
        exact ⟨Fin.ext (by simp only [Fin.val_zero]; omega),
          congrArg Sum.inl (Fin.ext (by simp [hi]))⟩
      · refine ⟨hs', some (decide ((i : ℕ) = 1), ⟨(r' : ℕ) - 1, by omega⟩), ?_⟩
        simp only [eVar, Prod.mk.injEq, true_and]
        refine ⟨Fin.ext (by simp only [Fin.val_succ]; omega), congrArg Sum.inl (Fin.ext ?_)⟩
        rcases hi with hi | hi <;> simp [hi]
    · simp [fib] at h
  · rintro ⟨hs, a, rfl⟩
    exact fib_eVar s hs a

theorem fib_eq_inr_inr {x y : Vtx m V k} (h : fib φ x = .inr (.inr y)) :
    y = x ∨ (x.2.2 = .inl 8 ∧ (cellSlot φ x.1 x.2.1).isSome ∧ y = (x.1, x.2.1, .inl 7)) := by
  obtain ⟨r, s, o⟩ := x
  rcases o with i | p
  · simp only [fib] at h
    split_ifs at h with h1 h2 h3 <;> simp only [reduceCtorEq, Sum.inr.injEq] at h
    · exact Or.inr ⟨congrArg Sum.inl (Fin.ext h3.1), h3.2, h.symm⟩
    · exact Or.inl h.symm
  · simp only [fib, Sum.inr.injEq] at h
    exact Or.inl h.symm

set_option linter.flexible false in
theorem gridW_self (hm : φ.length ≤ m) (y : Vtx m V k) (hself : fib φ y = .inr (.inr y))
    (hD : ¬ (y.2.2 = .inl 7 ∧ (cellSlot φ y.1 y.2.1).isSome)) :
    (gridW φ m V k T : Matrix _ _ R) y y = 1 := by
  by_cases hi : gIso φ y
  · rw [gridW_iso (Or.inl hi)]
    simp
  have hu : ∀ o ∈ litCells φ V ∩ T, (xorU o : Vtx m V k) ≠ y := by
    rintro o ho rfl
    rw [fib_xorU_eq hm (Finset.mem_inter.1 ho).1] at hself
    simp at hself
  have hv : ∀ o ∈ litCells φ V \ T, (xorV φ o : Vtx m V k) ≠ y := by
    rintro o ho rfl
    rw [fib_xorV_eq hm (Finset.mem_sdiff.1 ho).1] at hself
    simp at hself
  rw [gridW_rest hi hi hu hv, ite_eq_left]
  clear hu hv
  have hn := cellSlot_eq_none_of_not_gIso hi
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, o⟩ := y
  rcases o with i | ⟨ℓ, j⟩
  · fin_cases i <;> simp [fib, isoOff] at hself hD hn <;> (try split_ifs at hself) <;>
      simp_all [vadj, valRule, selfLoop, activeKind, edgeRule, offKind, offIdx]
  · simp [isoOff] at hn
    fin_cases ℓ <;> simp [vadj, valRule, selfLoop, activeKind, offKind, offIdx, hn]

theorem pm_fib_vtx (hm : φ.length ≤ m) (y : Vtx m V k) :
    pm ((gridW φ m V k T : Matrix _ _ R).submatrix
        (Subtype.val : {x // fib φ x = .inr (.inr y)} → _) Subtype.val) =
      if y.2.2 = .inl 7 ∧ (cellSlot φ y.1 y.2.1).isSome then 2 else 1 := by
  split_ifs with hD
  · obtain ⟨r, s, o⟩ := y
    obtain ⟨ho, hs⟩ := hD
    simp only at ho hs
    subst ho
    rw [pm_submatrix_subtype_eq _ (fun b : Bool => ((r, s, .inl (if b then 8 else 7)) : Vtx m V k))
      (fun a b h => by cases a <;> cases b <;> simp_all)]
    · apply pm_bool_ones
      have hx : ∀ b : Bool, ¬ gIso φ ((r, s, .inl (if b then 8 else 7)) : Vtx m V k) :=
        fun b => not_gIso_of_not_isoOff (by cases b <;> simp [isoOff])
      have hu : ∀ b : Bool, ∀ o ∈ litCells φ V ∩ T,
          (xorU o : Vtx m V k) ≠ (r, s, .inl (if b then 8 else 7)) := by
        intro b o _ h
        have := congrArg (fun z : Vtx m V k => z.2.2) h
        cases b <;> simp [xorU] at this
      have hv : ∀ b : Bool, ∀ o ∈ litCells φ V \ T,
          (xorV φ o : Vtx m V k) ≠ (r, s, .inl (if b then 8 else 7)) := by
        intro b o ho h
        have := congrArg (fib φ) h
        rw [fib_xorV_eq hm (Finset.mem_sdiff.1 ho).1] at this
        cases b <;> simp [fib, hs] at this
      intro a b
      simp only [Matrix.submatrix_apply]
      rw [gridW_rest (hx a) (hx b) (hu a) (hv a), ite_eq_left]
      cases a <;> cases b <;> simp [vadj, valRule, selfLoop, activeKind, edgeRule, offKind,
        offIdx, hs]
    · intro x
      constructor
      · intro h
        rcases fib_eq_inr_inr h with h | ⟨h1, -, h3⟩
        · exact ⟨false, by simpa using h⟩
        · refine ⟨true, ?_⟩
          obtain ⟨xr, xs, xo⟩ := x
          simp only [Prod.mk.injEq] at h3 h1
          obtain ⟨rfl, rfl, -⟩ := h3
          simp [h1]
      · rintro ⟨b, rfl⟩
        cases b
        · simp [fib]
        · simp [fib, hs]
  · by_cases hself : fib φ y = .inr (.inr y)
    · rw [pm_submatrix_single _ y, gridW_self hm y hself hD]
      intro x
      constructor
      · intro h
        rcases fib_eq_inr_inr h with h | ⟨-, h2, h3⟩
        · exact h
        · exact absurd ⟨by rw [h3], by rw [h3]; exact h2⟩ hD
      · rintro rfl
        exact hself
    · apply pm_submatrix_empty
      intro x h
      rcases fib_eq_inr_inr h with rfl | ⟨-, h2, h3⟩
      · exact hself h
      · exact hD ⟨by rw [h3], by rw [h3]; exact h2⟩

theorem card_dRep (hm : φ.length ≤ m) :
    (Finset.univ.filter fun y : Vtx m V k =>
      y.2.2 = .inl 7 ∧ (cellSlot φ y.1 y.2.1).isSome).card = (litCells φ V).card := by
  apply Finset.card_nbij' (fun y : Vtx m V k => ((y.1 : ℕ) - 1, (y.2.1 : ℕ) - 1))
    (fun o => ((rowOf m o.1, colOf V o.2, .inl 7) : Vtx m V k))
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
    exact mem_litCells_of_cellSlot hy.2
  · intro o ho
    obtain ⟨h1, h2, h3⟩ := mem_litCells_iff.1 ho
    simp [cellSlot_rowOf_colOf (show o.1 < m by omega) h2, h3]
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
    obtain ⟨r, s, o⟩ := y
    obtain ⟨hr, hs⟩ := cellSlot_isSome_imp hy.2
    simp only at hy
    change (rowOf m ((r : ℕ) - 1), colOf V ((s : ℕ) - 1), Sum.inl 7) = (r, s, o)
    rw [rowOf_pred r hr, colOf_pred s hs, hy.1]
  · intro o ho
    obtain ⟨h1, h2, -⟩ := mem_litCells_iff.1 ho
    simp only [rowOf_val (show o.1 < m by omega), colOf_val h2, Nat.add_sub_cancel]

theorem prod_dRep (hm : φ.length ≤ m) :
    ∏ y : Vtx m V k, (if y.2.2 = .inl 7 ∧ (cellSlot φ y.1 y.2.1).isSome then (2 : R) else 1) =
      2 ^ (litCells φ V).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, card_dRep hm]

end Assembly


/-- **The permanent after the exclusive-or stage.** Let $\varphi$ be a nonempty dense CNF formula
with $m$ clauses, all of length $V$, let $L$ be its set of literal cells, and let $T \subseteq L$.
Over every commutative ring and for every $k$, the permanent of the grid after the exclusive-or
stage for $T$ (with parameters $m$, $V$ and $k$) is $2^{|L|}$ times the term of the
choice $T$. -/
theorem pm_gridW (φ : CNF) (V k : ℕ) (hV : ∀ c ∈ φ, c.length = V) (hφ : φ ≠ [])
    (T : Finset (ℕ × ℕ)) (hT : T ⊆ litCells φ V) :
    pm (gridW φ φ.length V k T : Matrix _ _ R) =
      2 ^ (litCells φ V).card * (choiceTerm φ V T : R) := by
  have hm0 : 0 < φ.length := by
    cases φ with
    | nil => exact absurd rfl hφ
    | cons _ _ => simp
  let FV : Fin (φ.length + 1) ⊕ Fin (V + 1) ⊕ Vtx φ.length V k → R := Sum.elim
    (fun r => if (r : ℕ) = 0 then 1 else
      if ∃ s < V, (slotAt φ ((r : ℕ) - 1) s).isSome ∧ ((r : ℕ) - 1, s) ∉ T then 1 else 0)
    (Sum.elim (fun s => if (s : ℕ) = 0 then 1 else
      (if (∀ r < φ.length, slotAt φ r ((s : ℕ) - 1) = some true → (r, (s : ℕ) - 1) ∉ T) ∧
          (∀ r < φ.length, slotAt φ r ((s : ℕ) - 1) = some false → (r, (s : ℕ) - 1) ∈ T)
        then 1 else 0) +
      (if (∀ r < φ.length, slotAt φ r ((s : ℕ) - 1) = some true → (r, (s : ℕ) - 1) ∈ T) ∧
          (∀ r < φ.length, slotAt φ r ((s : ℕ) - 1) = some false → (r, (s : ℕ) - 1) ∉ T)
        then 1 else 0))
      (fun y => if y.2.2 = .inl 7 ∧ (cellSlot φ y.1 y.2.1).isSome then 2 else 1))
  have hFV : ∀ b, pm ((gridW φ φ.length V k T : Matrix _ _ R).submatrix
      (Subtype.val : {x // fib φ x = b} → _) Subtype.val) = FV b := by
    rintro (r | s | y)
    · by_cases hr : (r : ℕ) = 0
      · simp only [FV, Sum.elim_inl, hr, ite_true]
        exact pm_submatrix_empty _ (fun x h => ((fib_eq_inl_iff r x).1 h).1 hr) _
      · simp only [FV, Sum.elim_inl, hr, ite_false]
        rw [pm_submatrix_subtype_eq (fun x => fib φ x = .inl r)
          (fun t : Fin (V + 1) => ((r, t, .inl 0) : Vtx φ.length V k))
          (fun a b h => by simpa using h) (fun x => by rw [fib_eq_inl_iff]; simp [hr]),
          ← pm_chainMat_ckind (T := T) r hr]
        congr 1
        ext a b
        exact gridW_clause le_rfl hT r hr a b a.isLt b.isLt
    · by_cases hs : (s : ℕ) = 0
      · simp only [FV, Sum.elim_inr, Sum.elim_inl, hs, ite_true]
        exact pm_submatrix_empty _ (fun x h => ((fib_eq_inr_inl_iff s x).1 h).1 hs) _
      · simp only [FV, Sum.elim_inr, Sum.elim_inl, hs, ite_false]
        rw [pm_submatrix_subtype_eq (fun x => fib φ x = .inr (.inl s)) (eVar s) (eVar_injective s)
          (fun x => by rw [fib_eq_inr_inl_iff]; simp [hs]),
          show ((gridW φ φ.length V k T : Matrix _ _ R).submatrix (eVar s) (eVar s)) =
            varMat φ.length (occ φ T ((s : ℕ) - 1)) from
            Matrix.ext fun x y => gridW_var rfl s hs x y,
          pm_varMat _ hm0]
        simp only [occ_forall]
        simp
    · simp only [FV, Sum.elim_inr]
      exact pm_fib_vtx le_rfl y
  rw [pm_eq_prod_fibers (fib φ) _ (fun x y h => gridW_fib le_rfl h),
    Finset.prod_congr rfl (fun b _ => hFV b), Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_zero, ite_true, one_mul, Fin.val_succ,
    Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
  rw [prod_dRep le_rfl]
  push_cast [choiceTerm]
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
  ring

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
