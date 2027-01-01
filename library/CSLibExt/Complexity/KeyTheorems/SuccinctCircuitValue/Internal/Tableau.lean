/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Automaton
public import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Evaluation

/-!
# Circuits of cellular automata

A cellular automaton with finitely many tiles, in which the next tile of a column depends on the
tiles of this column, of its two neighbours and of one fixed column, has a circuit with one gate for
each kind, column and row (`circuit`). This circuit is well-formed, and its last gate tells whether
the last tile of a given row is accepting (`value_circuit`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal

/-! ### Addresses -/

/-- The sizes of a circuit whose gates are indexed by a kind below `W`, a column below `U` and a
row. The gates of column `H` can be read from every column. -/
structure Dims where
  /-- The number of kinds. -/
  W : ℕ
  /-- The number of columns. -/
  U : ℕ
  /-- The distinguished column. -/
  H : ℕ

namespace Dims

variable (d : Dims)

/-- The index of the gate of kind `κ` in column `u` and row `t`. -/
@[expose] def cell (κ u t : ℕ) : ℕ := κ + d.W * (u + d.U * t)

/-- The column that is read from column `u` in the direction `δ`: column `H` for `1`, the left
neighbour for `2`, the right neighbour for `4` and `u` itself for all others. -/
@[expose] def column (u δ : ℕ) : ℕ :=
  if δ = 1 then d.H else if δ = 2 then left d.U u else if δ = 4 then right d.U u else u

/-- The gate of kind `p.1` in the direction `p.2`: in the same cell for the direction `0`, and in
the row before for the other directions. -/
@[expose] def wire (u t : ℕ) (p : ℕ × ℕ) : ℕ :=
  d.cell p.1 (d.column u p.2) (if p.2 = 0 then t else t - 1)

/-- The kind and the predecessors of gate `i`. Row `0` is not read. In column `u` of row `1` only
the gate of kind `first u` is true. In the other rows the entry of `tab` for the kind of the gate
gives its operation and the kinds and directions of its predecessors. -/
@[expose] def gate (tab : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ))) (first : ℕ → ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  if i / d.W / d.U = 0 then (0, 0, 0)
  else if i / d.W / d.U = 1 then (if i % d.W = first (i / d.W % d.U) then 4 else 5, 0, 0)
  else ((tab.getD (i % d.W) (5, (0, 3), (0, 3))).1,
    d.wire (i / d.W % d.U) (i / d.W / d.U) (tab.getD (i % d.W) (5, (0, 3), (0, 3))).2.1,
    d.wire (i / d.W % d.U) (i / d.W / d.U) (tab.getD (i % d.W) (5, (0, 3), (0, 3))).2.2)

variable {d}

private theorem cell_mod {κ u t : ℕ} (hκ : κ < d.W) : d.cell κ u t % d.W = κ := by
  rw [cell, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hκ]

private theorem cell_div {κ u t : ℕ} (hκ : κ < d.W) : d.cell κ u t / d.W = u + d.U * t := by
  rw [cell, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hκ, Nat.zero_add]

private theorem col_mod {u t : ℕ} (hu : u < d.U) : (u + d.U * t) % d.U = u := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

private theorem col_div {u t : ℕ} (hu : u < d.U) : (u + d.U * t) / d.U = t := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hu, Nat.zero_add]

private theorem cell_lt {κ u t T : ℕ} (hκ : κ < d.W) (hu : u < d.U) (ht : t < T) :
    d.cell κ u t < d.W * (d.U * T) := by
  have h₁ := Nat.mul_le_mul_left d.U (Nat.succ_le_of_lt ht)
  have h₂ := Nat.mul_le_mul_left d.W (show u + d.U * t + 1 ≤ d.U * T by
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h₁
    omega)
  rw [Nat.mul_add, Nat.mul_one] at h₂
  unfold cell
  omega

private theorem exists_cell {i : ℕ} (hW : 0 < d.W) (hU : 0 < d.U) :
    ∃ κ < d.W, ∃ u < d.U, ∃ t, i = d.cell κ u t := by
  refine ⟨i % d.W, Nat.mod_lt _ hW, i / d.W % d.U, Nat.mod_lt _ hU, i / d.W / d.U, ?_⟩
  rw [cell, Nat.mod_add_div, Nat.mod_add_div]

private theorem column_lt {u δ : ℕ} (hu : u < d.U) (hH : d.H < d.U) : d.column u δ < d.U := by
  unfold column left right
  split_ifs <;> omega

private theorem wire_lt {κ u t : ℕ} {p : ℕ × ℕ} (hu : u < d.U) (hH : d.H < d.U)
    (ht : 0 < t) (hp : p.1 < if p.2 = 0 then κ else d.W) : d.wire u t p < d.cell κ u t := by
  unfold wire
  split_ifs at hp ⊢ with h
  · rw [column, h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Nat.add_lt_add_right hp _
  · refine (cell_lt hp (column_lt hu hH) (Nat.sub_lt ht one_pos)).trans_le ?_
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)

private theorem gate_cell {tab : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ))} {first : ℕ → ℕ} {κ u t : ℕ}
    (hκ : κ < d.W) (hu : u < d.U) : d.gate tab first (d.cell κ u t) =
      if t = 0 then (0, 0, 0) else if t = 1 then (if κ = first u then 4 else 5, 0, 0)
      else ((tab.getD κ (5, (0, 3), (0, 3))).1, d.wire u t (tab.getD κ (5, (0, 3), (0, 3))).2.1,
        d.wire u t (tab.getD κ (5, (0, 3), (0, 3))).2.2) := by
  rw [gate, cell_mod hκ, cell_div hκ, col_mod hu, col_div hu]

end Dims

/-! ### The kinds of gates -/

section Table

variable {R : Type} (nxt : R → R → R → R → R) (acc : R → Prop) (code : R → ℕ)
  (quad : ℕ → R × R × R × R) (A B : ℕ)

/-- The tile below the tiles of the quadruple `j`. -/
private def below (j : ℕ) : R := nxt (quad j).1 (quad j).2.1 (quad j).2.2.1 (quad j).2.2.2

/-- The kind of the gate that is true if the cell carries the tile `r`. -/
@[expose] def top (r : R) : ℕ := code r + 3 + A * (B - 1)

/-- Whether the running disjunction `s` has a term for the quadruple `j`. -/
private def Hit (s j : ℕ) : Prop :=
  code (below nxt quad j) + 3 = s ∨ s + 1 = A ∧ acc (below nxt quad j)

open Classical in
/-- The operation of a gate of kind `s + A * j` with `s < A`, and the kinds and directions of its
predecessors. For `j = 0` the gate is constantly false. For `j > 0`, the gate with `s = 0` tests
whether the cells above in column `H` and in the left neighbour carry the first two tiles of the
quadruple `j`, the gate with `s = 1` tests whether the cells above in the same column and in the
right neighbour carry its last two tiles, and the gate with `s = 2` is the conjunction of these two
gates, so it tests the whole quadruple. For `j > 0` and `s ≥ 3` the gate is a running disjunction of
the gates with `s = 2` over those of the quadruples `1, …, j` whose tile below has the code `s - 3`
or, if `s = A - 1`, is accepting. -/
noncomputable def entry (κ : ℕ) : ℕ × (ℕ × ℕ) × (ℕ × ℕ) :=
  if κ / A = 0 then (5, (0, 3), (0, 3))
  else if κ % A = 0 then
    (1, (top code A B (quad (κ / A)).1, 1), (top code A B (quad (κ / A)).2.1, 2))
  else if κ % A = 1 then
    (1, (top code A B (quad (κ / A)).2.2.1, 3), (top code A B (quad (κ / A)).2.2.2, 4))
  else if κ % A = 2 then (1, (κ - 2, 0), (κ - 1, 0))
  else (2, (κ - A, 0), (if Hit nxt acc code quad A (κ % A) (κ / A) then 2 + A * (κ / A)
    else κ - A, 0))

variable {nxt acc code quad A B}

private theorem entry_eq {s j : ℕ} (hs : s < A) : entry nxt acc code quad A B (s + A * j) =
    if j = 0 then (5, (0, 3), (0, 3))
    else if s = 0 then (1, (top code A B (quad j).1, 1), (top code A B (quad j).2.1, 2))
    else if s = 1 then (1, (top code A B (quad j).2.2.1, 3), (top code A B (quad j).2.2.2, 4))
    else if s = 2 then (1, (A * j, 0), (1 + A * j, 0))
    else (2, (s + A * (j - 1), 0), (open Classical in if Hit nxt acc code quad A s j then 2 + A * j
      else s + A * (j - 1), 0)) := by
  have h₁ : (s + A * j) / A = j := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]
  have h₂ : (s + A * j) % A = s := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  have h₃ : j ≠ 0 → s + A * j - A = s + A * (j - 1) := by
    intro hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_sub_cancel, Nat.mul_one]
    omega
  rw [entry, h₁, h₂]
  split_ifs with h h h h
  · rfl
  · rfl
  · rfl
  · subst h
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) <;> simp only <;> omega
  · rw [h₃ ‹_›]
  · rw [h₃ ‹_›]

/-! ### The predecessors of a gate -/

variable (nxt acc code quad A B) (d : Dims) in
/-- The kinds and the predecessors of the gates of the circuit of the automaton whose first row is
`first`. -/
@[expose] noncomputable def circuit (first : ℕ → R) : ℕ → ℕ × ℕ × ℕ :=
  d.gate ((List.range d.W).map (entry nxt acc code quad A B)) fun u => top code A B (first u)

variable {d : Dims} (hW : d.W = A * B) (hH : d.H < d.U) (hA : ∀ r, code r + 4 < A)

include hW hA in
private theorem top_lt (r : R) (hB : 0 < B) : top code A B r < d.W := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_lt hB
  have := hA r
  rw [hW, top, Nat.zero_add, Nat.add_sub_cancel, Nat.mul_add]
  omega

include hW hA in
private theorem entry_lt {κ : ℕ} (hκ : κ < d.W) (hB : 0 < B) :
    (entry nxt acc code quad A B κ).1 < 8 ∧
      ((entry nxt acc code quad A B κ).2.1.1 <
        if (entry nxt acc code quad A B κ).2.1.2 = 0 then κ else d.W) ∧
      (entry nxt acc code quad A B κ).2.2.1 <
        if (entry nxt acc code quad A B κ).2.2.2 = 0 then κ else d.W := by
  have htop (r : R) := top_lt (B := B) hW hA r hB
  have h₁ := Nat.mod_add_div κ A
  have h₂ : κ / A ≠ 0 → A ≤ κ ∧ 0 < A := by
    intro h
    have hA₀ : 0 < A := Nat.pos_of_ne_zero fun h' => h (by rw [h', Nat.div_zero])
    exact ⟨(Nat.div_pos_iff.mp (Nat.pos_of_ne_zero h)).2, hA₀⟩
  clear hW
  unfold entry
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp_all <;> omega

private theorem circuit_cell {first : ℕ → R} {κ u t : ℕ} (hκ : κ < d.W) (hu : u < d.U) :
    circuit nxt acc code quad A B d first (d.cell κ u t) =
      if t = 0 then (0, 0, 0) else if t = 1 then (if κ = top code A B (first u) then 4 else 5, 0, 0)
      else ((entry nxt acc code quad A B κ).1, d.wire u t (entry nxt acc code quad A B κ).2.1,
        d.wire u t (entry nxt acc code quad A B κ).2.2) := by
  have h : ((List.range d.W).map (entry nxt acc code quad A B)).getD κ (5, (0, 3), (0, 3)) =
      entry nxt acc code quad A B κ := by
    rw [List.getD_eq_getElem _ _ (by simpa using hκ)]
    simp
  rw [circuit, Dims.gate_cell hκ hu, h]

include hW hH hA in
private theorem circuit_lt (hB : 0 < B) (hW₀ : 0 < d.W) (first : ℕ → R) {i : ℕ} (hi : 0 < i) :
    (circuit nxt acc code quad A B d first i).1 < 8 ∧
      (circuit nxt acc code quad A B d first i).2.1 < i ∧
        (circuit nxt acc code quad A B d first i).2.2 < i := by
  obtain ⟨κ, hκ, u, hu, t, rfl⟩ := Dims.exists_cell (d := d) (i := i) hW₀ (by omega)
  obtain ⟨h₁, h₂, h₃⟩ := entry_lt (nxt := nxt) (acc := acc) (quad := quad) hW hA hκ hB
  rw [circuit_cell hκ hu]
  split_ifs
  · exact ⟨by norm_num, hi, hi⟩
  · exact ⟨by norm_num, hi, hi⟩
  · exact ⟨by norm_num, hi, hi⟩
  · exact ⟨h₁, Dims.wire_lt hu hH (by omega) h₂, Dims.wire_lt hu hH (by omega) h₃⟩

include hW hH hA in
/-- Suppose that there are `A * B > 0` kinds, that `H` is a column and that all codes are below
`A - 4`. Then the kind of a gate below `m` is less than `8`, and its predecessors are below `m`. -/
theorem circuit_bound (hB : 0 < B) (hW₀ : 0 < d.W) (first : ℕ → R) {i m : ℕ} (hi : i < m) :
    (circuit nxt acc code quad A B d first i).1 < 8 ∧
      (circuit nxt acc code quad A B d first i).2.1 < m ∧
        (circuit nxt acc code quad A B d first i).2.2 < m := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · simp [circuit, Dims.gate, hi]
  · obtain ⟨h₁, h₂, h₃⟩ :=
      circuit_lt (nxt := nxt) (acc := acc) (quad := quad) hW hH hA hB hW₀ first hi₀
    exact ⟨h₁, h₂.trans hi, h₃.trans hi⟩

/-! ### The values of the gates -/

variable {τ : ℕ → ℕ → R} {v : ℕ → Bool} {T : ℕ} (hcode : Function.Injective code)
  (hquad : ∀ q, ∃ j < B, 0 < j ∧ quad j = q)
  (hτ : ∀ t u, τ (t + 1) u =
    nxt (τ t d.H) (τ t (left d.U u)) (τ t u) (τ t (right d.U u)))
  (hv : ∀ t < T, 0 < t → ∀ κ < d.W, ∀ u < d.U, ∀ g,
    circuit nxt acc code quad A B d (τ 0) (d.cell κ u t) = g →
      v (d.cell κ u t) = kindBit g.1 (v g.2.1) (v g.2.2))

include hW hv in
private theorem value_eq {s j u t : ℕ} (ht : t + 2 < T) (hs : s < A) (hj : j < B) (hu : u < d.U) :
    v (d.cell (s + A * j) u (t + 2)) =
      if j = 0 then false
      else if s = 0 then v (d.cell (top code A B (quad j).1) d.H (t + 1)) &&
        v (d.cell (top code A B (quad j).2.1) (left d.U u) (t + 1))
      else if s = 1 then v (d.cell (top code A B (quad j).2.2.1) u (t + 1)) &&
        v (d.cell (top code A B (quad j).2.2.2) (right d.U u) (t + 1))
      else if s = 2 then v (d.cell (A * j) u (t + 2)) && v (d.cell (1 + A * j) u (t + 2))
      else v (d.cell (s + A * (j - 1)) u (t + 2)) ||
        (open Classical in if Hit nxt acc code quad A s j then v (d.cell (2 + A * j) u (t + 2))
          else v (d.cell (s + A * (j - 1)) u (t + 2))) := by
  have hκ : s + A * j < d.W := by
    rw [hW]
    have := Nat.mul_le_mul_left A (Nat.succ_le_of_lt hj)
    rw [Nat.succ_eq_add_one, Nat.mul_add] at this
    omega
  rw [hv (t + 2) ht (by omega) _ hκ u hu _ (circuit_cell hκ hu), ite_eq_right (by omega),
    ite_eq_right (by omega), entry_eq hs]
  split_ifs <;> simp [kindBit, Dims.wire, Dims.column]

include hW hH hτ hv hquad

-- If the gates of the row above tell its tiles, then the last running disjunctions of a cell tell
-- its tile.
private theorem value_chain {t u : ℕ} (ht : t + 2 < T) (hu : u < d.U)
    (hprev : ∀ u < d.U, ∀ r, v (d.cell (top code A B r) u (t + 1)) = true ↔ τ t u = r) {s : ℕ}
    (h₃ : 3 ≤ s) (hs : s < A) : v (d.cell (s + A * (B - 1)) u (t + 2)) = true ↔
      code (τ (t + 1) u) + 3 = s ∨ s + 1 = A ∧ acc (τ (t + 1) u) := by
  have hl : left d.U u < d.U := Dims.column_lt (δ := 2) hu hH
  have hr : right d.U u < d.U := Dims.column_lt (δ := 4) hu hH
  set q := (τ t d.H, τ t (left d.U u), τ t u, τ t (right d.U u)) with hq
  -- The test of a quadruple.
  have h₂ {j : ℕ} (hj : j < B) (h₀ : j ≠ 0) :
      v (d.cell (2 + A * j) u (t + 2)) = true ↔ quad j = q := by
    have e₀ := value_eq hW hv ht (show 0 < A by omega) hj hu
    have e₁ := value_eq hW hv ht (show 1 < A by omega) hj hu
    have e₂ := value_eq hW hv ht (show 2 < A by omega) hj hu
    simp only [h₀, Nat.zero_add, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one] at e₀ e₁ e₂
    rw [e₂, e₀, e₁, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, hprev _ hH, hprev _ hl,
      hprev _ hu, hprev _ hr, hq]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => by rw [h₁, h₂, h₃, h₄], fun h => by simp [h]⟩
  -- The running disjunction.
  have key (j : ℕ) (hj : j < B) : v (d.cell (s + A * j) u (t + 2)) = true ↔
      ∃ i ≤ j, i ≠ 0 ∧ Hit nxt acc code quad A s i ∧ quad i = q := by
    induction j with
    | zero =>
      rw [value_eq hW hv ht hs hj hu, ite_eq_left rfl]
      simp
    | succ j ih =>
      have ih := ih (by omega)
      have e := value_eq hW hv ht hs hj hu
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.add_sub_cancel] at e
      have hsucc : (∃ i ≤ j + 1, i ≠ 0 ∧ Hit nxt acc code quad A s i ∧ quad i = q) ↔
          (∃ i ≤ j, i ≠ 0 ∧ Hit nxt acc code quad A s i ∧ quad i = q) ∨
            Hit nxt acc code quad A s (j + 1) ∧ quad (j + 1) = q := by
        constructor
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with hi | rfl
          · exact Or.inl ⟨i, by omega, h⟩
          · exact Or.inr h.2
        · rintro (⟨i, hi, h⟩ | h)
          · exact ⟨i, by omega, h⟩
          · exact ⟨j + 1, le_rfl, by omega, h⟩
      rw [e, hsucc, Bool.or_eq_true, ih]
      split_ifs with h
      · rw [h₂ hj (by omega)]
        simp [h]
      · rw [ih]
        simp [h]
  obtain ⟨j₀, hj₀, h₀, hq₀⟩ := hquad q
  have hbelow {i : ℕ} (h : quad i = q) : below nxt quad i = τ (t + 1) u := by
    rw [below, h, hq, hτ]
  rw [key _ (by omega)]
  constructor
  · rintro ⟨i, -, -, h, hi⟩
    rwa [Hit, hbelow hi] at h
  · intro h
    refine ⟨j₀, by omega, by omega, ?_, hq₀⟩
    rwa [Hit, hbelow hq₀]

include hcode hA

private theorem value_top : ∀ t, t + 1 < T → ∀ u < d.U, ∀ r,
    v (d.cell (top code A B r) u (t + 1)) = true ↔ τ t u = r := by
  obtain ⟨j₀, hj₀, h₀, -⟩ := hquad (τ 0 0, τ 0 0, τ 0 0, τ 0 0)
  intro t
  induction t with
  | zero =>
    intro ht u hu r
    have hr := top_lt (B := B) hW hA r (by omega)
    rw [hv 1 ht one_pos _ hr u hu _ (circuit_cell hr hu), ite_eq_right one_ne_zero, ite_eq_left rfl]
    have : top code A B r = top code A B (τ 0 u) ↔ τ 0 u = r := by
      rw [top, top, Nat.add_right_cancel_iff, Nat.add_right_cancel_iff, hcode.eq_iff, eq_comm]
    split_ifs with h
    · simpa [kindBit] using this.mp h
    · simpa [kindBit] using fun h' => h (this.mpr h')
  | succ t ih =>
    intro ht u hu r
    have := hA r
    refine (value_chain hW hH hquad hτ hv ht hu (ih (by omega)) (s := code r + 3)
      (by omega) (by omega)).trans ?_
    have := hA (τ (t + 1) u)
    rw [Nat.add_right_cancel_iff, hcode.eq_iff]
    exact ⟨fun h => h.resolve_right fun h => by omega, Or.inl⟩

-- The last gate of a cell tells whether its tile is accepting.
private theorem value_last {t u : ℕ} (ht : t + 2 < T) (hu : u < d.U) :
    v (d.cell (d.W - 1) u (t + 2)) = true ↔ acc (τ (t + 1) u) := by
  obtain ⟨j₀, hj₀, h₀, -⟩ := hquad (τ 0 0, τ 0 0, τ 0 0, τ 0 0)
  have h₁ := hA (τ (t + 1) u)
  have h₂ : d.W - 1 = A - 1 + A * (B - 1) := by
    obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt hj₀)
    rw [hW, Nat.zero_add, Nat.add_sub_cancel, Nat.mul_add]
    omega
  rw [h₂]
  refine (value_chain hW hH hquad hτ hv ht hu
    (value_top hW hH hA hcode hquad hτ hv t (by omega)) (by omega) (by omega)).trans ?_
  exact ⟨fun h => (h.resolve_left (by omega)).2, fun h => Or.inr ⟨by omega, h⟩⟩

omit hv in
/-- Let `τ` be the rows of the automaton. Suppose that there are `A * B` kinds, that `H` is a
column, that the codes of the tiles are distinct and below `A - 4`, and that `quad` takes every
value at some `j` with `0 < j < B`. If `C` describes the first `t + 3` rows of the circuit, with
`2 ^ n` gates and `n ≤ W * U`, then the described circuit is well-formed and, for every input `x`,
its last value is true if and only if the last tile of row `t + 1` of the automaton is accepting. -/
theorem value_circuit {C : List SCVGate} {n t : ℕ} (x : List Bool)
    (hn : 2 ^ n = d.W * (d.U * (t + 3))) (hn' : n ≤ d.W * d.U)
    (h : ∀ i < 2 ^ n, succGateInfo C n i = circuit nxt acc code quad A B d (τ 0) i) :
    succWellFormed C n ∧
      ((succEval C n x).getLast? = some true ↔ acc (τ (t + 1) (d.U - 1))) := by
  obtain ⟨j₀, hj₀, h₀, -⟩ := hquad (τ 0 0, τ 0 0, τ 0 0, τ 0 0)
  have hB : 0 < B := by omega
  have hU : 0 < d.U := by omega
  have hW₀ : 0 < d.W := Nat.pos_of_ne_zero fun h' => by
    rw [h', Nat.zero_mul] at hn
    exact (Nat.two_pow_pos n).ne' hn
  have hlt {i : ℕ} (hi : 0 < i) :=
    circuit_lt (nxt := nxt) (acc := acc) (quad := quad) hW hH hA hB hW₀ (τ 0) hi
  -- The first `n` gates are in row `0`.
  have hrow {i : ℕ} (hi : i < n) : i / d.W / d.U = 0 := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt (by omega)
  refine ⟨fun i hi => ?_, ?_⟩
  · split_ifs with hin
    · rw [h i hi, circuit, Dims.gate, ite_eq_left (hrow hin)]
    · have hi₀ : 0 < i := by
        by_contra hi₀
        obtain rfl : i = 0 := by omega
        obtain rfl : n = 0 := by omega
        have := Nat.mul_le_mul hW₀ (Nat.mul_le_mul hU (show 2 ≤ t + 3 by omega))
        omega
      obtain ⟨-, h₁, h₂⟩ := hlt hi₀
      rw [h i hi]
      split
      · trivial
      · trivial
      · next heq => exact ⟨by simpa [heq] using h₁, by simpa [heq] using h₂⟩
  · have hv : ∀ s < t + 3, 0 < s → ∀ κ < d.W, ∀ u < d.U, ∀ g,
        circuit nxt acc code quad A B d (τ 0) (d.cell κ u s) = g → gateBit C n x (d.cell κ u s) =
          kindBit g.1 (gateBit C n x g.2.1) (gateBit C n x g.2.2) := by
      rintro s hs hs₀ κ hκ u hu _ rfl
      have hi : d.W * d.U ≤ d.cell κ u s :=
        (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ hs₀).trans (Nat.le_add_left _ _))).trans
          (Nat.le_add_left _ _)
      obtain ⟨-, h₁, h₂⟩ := hlt ((Nat.mul_pos hW₀ hU).trans_le hi)
      exact gateBit_eq (hn'.trans hi) (h _ (hn ▸ Dims.cell_lt hκ hu hs)) h₁ h₂
    have hlast : 2 ^ n - 1 = d.cell (d.W - 1) (d.U - 1) (t + 2) := by
      rw [hn, Dims.cell, show d.U * (t + 3) = d.U - 1 + d.U * (t + 2) + 1 by
        rw [show t + 3 = t + 2 + 1 by omega, Nat.mul_add d.U (t + 2)]; omega, Nat.mul_add d.W _ 1]
      omega
    rw [getLast?_succEval, Option.some_inj, hlast]
    exact value_last hW hH hA hcode hquad hτ hv (by omega) (by omega)

end Table

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal
