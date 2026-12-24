/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Defs
public import CSLibExt.Computability.Complexity.CountingCookLevin.SatCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Push

/-!
# Counting satisfying assignments through edge choices

A literal cell `(r, s)` of a dense CNF formula is a slot `s` of clause `r` holding a literal. A
*choice* is a set `T` of literal cells, read as the cells whose literal is false. Summing, over all
choices, the number of assignments consistent with `T` times the indicator that every clause has a
literal cell outside `T` gives the number of satisfying assignments.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Cslib.Complexity.DenseSAT
open Cslib.Complexity.CountingCookLevin (satCount)

-- Slot s of clause r of the dense formula φ: entry s of clause r, read as `none` (an empty slot)
-- when r or s is out of range.
def slotAt (φ : CNF) (r s : ℕ) : Option Bool := (φ.getD r []).getD s none

/-- **The literal cells of a dense formula.** For a dense CNF formula $\varphi$ and $V \in
\mathbb{N}$, the set of pairs $(r, s)$ with $r < |\varphi|$ (the number of clauses of $\varphi$),
$s < V$ and slot $s$ of clause $r$ of $\varphi$ holding a literal. -/
def litCells (φ : CNF) (V : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range φ.length) ×ˢ (Finset.range V)).filter fun rs => (slotAt φ rs.1 rs.2).isSome

/-- The value of variable $s$ under an assignment $a$ from `Fin V` to `Bool`: $a_s$ if $s < V$,
and `false` otherwise. -/
private def valAt {V : ℕ} (a : Fin V → Bool) (s : ℕ) : Bool :=
  if h : s < V then a ⟨s, h⟩ else false

/-- The literal cells $(r, s)$ of $\varphi$ below $V$ whose literal is false under the assignment
$a$: slot $s$ of clause $r$ is not `some (valAt a s)`. -/
private def falseCells (φ : CNF) (V : ℕ) (a : Fin V → Bool) : Finset (ℕ × ℕ) :=
  (litCells φ V).filter fun rs => slotAt φ rs.1 rs.2 ≠ some (valAt a rs.2)

/-- Column $s$ of a set $T$ of cells is consistent with the value $b$ of variable $s$: for every
$r < |\varphi|$, $(r, s) \notin T$ if slot $s$ of clause $r$ holds the literal $x_s = b$, and
$(r, s) \in T$ if it holds the literal $x_s = \neg b$. -/
private def colOK (φ : CNF) (T : Finset (ℕ × ℕ)) (s : ℕ) (b : Bool) : Prop :=
  (∀ r < φ.length, slotAt φ r s = some b → (r, s) ∉ T) ∧
    (∀ r < φ.length, slotAt φ r s = some (!b) → (r, s) ∈ T)

/- Membership in the literal cells. -/
private theorem mem_litCells {φ : CNF} {V r s : ℕ} :
    (r, s) ∈ litCells φ V ↔ r < φ.length ∧ s < V ∧ (slotAt φ r s).isSome := by
  simp [litCells, and_assoc]

/- On an index in range, `valAt` is the assignment itself. -/
private theorem valAt_coe {V : ℕ} (a : Fin V → Bool) (s : Fin V) : valAt a s = a s := by
  simp [valAt]

/- For a choice `T` of literal cells, every column of `T` is consistent with the assignment `a`
exactly when `T` is the set of literal cells whose literal is false under `a`. -/
private theorem colOK_iff {φ : CNF} {V : ℕ} {T : Finset (ℕ × ℕ)} (hT : T ⊆ litCells φ V)
    (a : Fin V → Bool) :
    (∀ s ∈ (Finset.univ : Finset (Fin V)), colOK φ T s (a s)) ↔ falseCells φ V a = T := by
  constructor
  · intro h
    ext ⟨r, s⟩
    simp only [falseCells, Finset.mem_filter, mem_litCells]
    constructor
    · rintro ⟨⟨hr, hs, hsome⟩, hne⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      have h2 := (h ⟨s, hs⟩ (Finset.mem_univ _)).2 r hr
      simp only [valAt, hs, ↓reduceDIte, hc] at hne
      apply h2
      rw [hc]
      cases c <;> cases ha : a ⟨s, hs⟩ <;> simp_all
    · intro hmem
      obtain ⟨hr, hs, hsome⟩ := mem_litCells.mp (hT hmem)
      refine ⟨⟨hr, hs, hsome⟩, fun heq => ?_⟩
      simp only [valAt, hs, ↓reduceDIte] at heq
      exact (h ⟨s, hs⟩ (Finset.mem_univ _)).1 r hr heq hmem
  · rintro rfl s _
    refine ⟨fun r hr heq hmem => ?_, fun r hr heq => ?_⟩
    · simp only [falseCells, Finset.mem_filter] at hmem
      exact hmem.2 (by rw [valAt_coe]; exact heq)
    · simp only [falseCells, Finset.mem_filter, mem_litCells]
      refine ⟨⟨hr, s.isLt, by simp [heq]⟩, ?_⟩
      rw [valAt_coe, heq]
      cases a s <;> simp

/- For a choice `T` of literal cells, the product of the column factors counts the assignments
whose false literal cells are exactly `T`. -/
private theorem prod_cols_eq (φ : CNF) (V : ℕ) {T : Finset (ℕ × ℕ)} (hT : T ⊆ litCells φ V) :
    ∏ s ∈ Finset.range V,
        ((if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∉ T) ∧
            (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∈ T) then 1 else 0) +
          (if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∈ T) ∧
            (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∉ T) then 1 else 0)) =
      ∑ a : Fin V → Bool, if falseCells φ V a = T then 1 else 0 := by
  classical
  have h1 : ∀ s ∈ Finset.range V,
      ((if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∉ T) ∧
            (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∈ T) then 1 else 0) +
          (if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∈ T) ∧
            (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∉ T) then 1 else 0)) =
        ∑ b : Bool, if colOK φ T s b then 1 else 0 := by
    intro s _
    rw [Fintype.sum_bool]
    exact congrArg₂ (· + ·) (if_congr Iff.rfl rfl rfl) (if_congr and_comm rfl rfl)
  rw [Finset.prod_congr rfl h1,
    Finset.prod_range (fun s => ∑ b : Bool, if colOK φ T s b then (1 : ℕ) else 0),
    Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : falseCells φ V a = T
  · simp only [h, ↓reduceIte]
    exact Finset.prod_eq_one fun s _ => by
      simp [(colOK_iff hT a).mpr h s (Finset.mem_univ _)]
  · simp only [h, ↓reduceIte]
    have hn : ¬ ∀ s ∈ (Finset.univ : Finset (Fin V)), colOK φ T s (a s) :=
      fun h' => h ((colOK_iff hT a).mp h')
    push Not at hn
    obtain ⟨s, -, hs⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

/- A clause factor: a literal cell of clause `r` lies outside the false cells of `a` exactly when
its literal is true under `a`. -/
private theorem cell_true {φ : CNF} {V r s : ℕ} (hr : r < φ.length) (hs : s < V)
    (a : Fin V → Bool) :
    ((slotAt φ r s).isSome ∧ (r, s) ∉ falseCells φ V a) ↔ slotAt φ r s = some (valAt a s) := by
  simp only [falseCells, Finset.mem_filter, mem_litCells]
  constructor
  · rintro ⟨h, h'⟩
    by_contra hne
    exact h' ⟨⟨hr, hs, h⟩, hne⟩
  · intro h
    exact ⟨by simp [h], fun h' => h'.2 h⟩

/- Every clause has a literal cell outside the false cells of `a` exactly when `a` satisfies the
formula. -/
private theorem sat_iff (φ : CNF) (V : ℕ) (hV : ∀ c ∈ φ, c.length = V) (a : Fin V → Bool) :
    (∀ r ∈ Finset.range φ.length,
        ∃ s < V, (slotAt φ r s).isSome ∧ (r, s) ∉ falseCells φ V a) ↔
      cnfSat φ (List.ofFn a) := by
  have hslot : ∀ r (hr : r < φ.length) j, slotAt φ r j = (φ[r][j]?).getD none := by
    intro r hr j
    simp [slotAt, List.getD_eq_getElem?_getD, hr]
  rw [cnfSat, List.forall_mem_iff_getElem]
  simp only [Finset.mem_range]
  refine forall_congr' fun r => ?_
  constructor
  · intro h hr
    obtain ⟨s, hs, hcell⟩ := h hr
    have hlen : φ[r].length = V := hV _ (List.getElem_mem hr)
    rw [cell_true hr hs, hslot r hr, List.getElem?_eq_getElem (by omega)] at hcell
    refine ⟨s, valAt a s, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by omega)]
      simpa using hcell
    · simp [valAt, hs]
  · intro h hr
    obtain ⟨j, b, hj, ha⟩ := h hr
    have hjV : j < V := by
      have := (List.getElem?_eq_some_iff.mp ha).1
      simpa using this
    refine ⟨j, hjV, (cell_true hr hjV a).mpr ?_⟩
    rw [hslot r hr, hj]
    simp only [Option.getD_some]
    simp [hjV] at ha
    simp [valAt, hjV, ha]

/-- **Satisfying assignments through edge choices.** Let $\varphi$ be a dense CNF formula all of
whose clauses have length $V$, let $m$ be its number of clauses, and let $L$ be its set of literal
cells: the pairs $(r, s)$ with $r < m$, $s < V$ and slot $s$ of clause $r$ holding a literal. For
a set $T$ of cells and $s < V$, let $t_s(T)$ be $1$ if, for every $r < m$, $(r, s) \notin T$ when
slot $s$ of clause $r$ holds the literal $x_s$ and $(r, s) \in T$ when it holds $\neg x_s$, and
$0$ otherwise; let $f_s(T)$ be defined in the same way with $x_s$ and $\neg x_s$ exchanged; and for
$r < m$ let $c_r(T)$ be $1$ if some $s < V$ has slot $s$ of clause $r$ holding a literal and
$(r, s) \notin T$, and $0$ otherwise. Then
$\sum_{T \subseteq L} \prod_{s < V} (t_s(T) + f_s(T)) \cdot \prod_{r < m} c_r(T)$ is the number
of assignments $a : \{0, \dots, V - 1\} \to \{\mathrm{true}, \mathrm{false}\}$ that satisfy
$\varphi$. -/
theorem sum_choices_eq_satCount (φ : CNF) (V : ℕ) (hV : ∀ c ∈ φ, c.length = V) :
    ∑ T ∈ (litCells φ V).powerset,
      (∏ s ∈ Finset.range V,
        ((if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∉ T) ∧
            (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∈ T) then 1 else 0) +
          (if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∈ T) ∧
            (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∉ T) then 1 else 0))) *
      ∏ r ∈ Finset.range φ.length,
        (if ∃ s < V, (slotAt φ r s).isSome ∧ (r, s) ∉ T then 1 else 0) = satCount V φ := by
  trans ∑ T ∈ (litCells φ V).powerset, ∑ a : Fin V → Bool,
      if falseCells φ V a = T then
        ∏ r ∈ Finset.range φ.length,
          (if ∃ s < V, (slotAt φ r s).isSome ∧ (r, s) ∉ T then 1 else 0)
      else 0
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [prod_cols_eq φ V (Finset.mem_powerset.mp hT), Finset.sum_mul]
    simp only [boole_mul]
  rw [Finset.sum_comm]
  trans ∑ a : Fin V → Bool, ∏ r ∈ Finset.range φ.length,
      (if ∃ s < V, (slotAt φ r s).isSome ∧ (r, s) ∉ falseCells φ V a then 1 else 0)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    simp [falseCells]
  classical
  have hterm : ∀ a : Fin V → Bool,
      (∏ r ∈ Finset.range φ.length,
        (if ∃ s < V, (slotAt φ r s).isSome ∧ (r, s) ∉ falseCells φ V a then 1 else 0)) =
        if cnfSat φ (List.ofFn a) then 1 else 0 := fun a => by
    exact Finset.prod_boole.trans (if_congr (sat_iff φ V hV a) rfl rfl)
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_boole, Nat.cast_id, satCount,
    ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
