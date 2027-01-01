/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Gadget

/-!
# The graph of the reduction

For `m` clauses over `n` variables with incidence bits `bit i c` (literal `c < 2 * n` belongs to
clause `i < m`), the graph consists of `(m + 1) * (2 * n + 2)` cells. The cell in column `X` and row
`Y` is a tile for `X < m` and `1 ≤ Y ≤ 2 * n`, for the clause `X` and the literal `Y - 1`; the rows
`0` and `2 * n + 1` close the clause columns, and the column `m` joins the rows of the two literals
of each variable. Neighbouring cells are linked by one edge between their ports.

`mem_edgeList_iff` describes the edges, and `wellFormed_instance` shows that the instance is well
formed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

/- The cell in column `X` and row `Y`. -/
def cellAt (m n : ℕ) (bit : ℕ → ℕ → Bool) (X Y : ℕ) : Cell :=
  if X < m then
    if Y = 0 then .bottom else if Y = 2 * n + 1 then .top else .tile (bit X (Y - 1))
  else if Y = 0 ∨ Y = 2 * n + 1 then .blank
  else if Y % 2 = 1 then .lower else .upper

/- The vertex `a` of the cell in column `X` and row `Y`. -/
def vtx (n X Y a : ℕ) : ℕ := (X * (2 * n + 2) + Y) * 77 + a

/- The cells in the columns `X` and `X + 1` of the row `Y` are linked. -/
def EastLink (m n X Y : ℕ) : Prop := X < m ∧ 1 ≤ Y ∧ Y ≤ 2 * n

/- The cells in the rows `Y` and `Y + 1` of the column `X` are linked. -/
def NorthLink (m n X Y : ℕ) : Prop :=
  X < m ∧ Y ≤ 2 * n ∨ X = m ∧ Y % 2 = 1 ∧ Y < 2 * n

instance instDecidableEastLink (m n X Y : ℕ) : Decidable (EastLink m n X Y) := by
  unfold EastLink; infer_instance

instance instDecidableNorthLink (m n X Y : ℕ) : Decidable (NorthLink m n X Y) := by
  unfold NorthLink; infer_instance

/- The edges whose first vertex lies in the cell in column `X` and row `Y`. -/
def cellBlock (m n : ℕ) (bit : ℕ → ℕ → Bool) (X Y : ℕ) : List (ℕ × ℕ) :=
  (cellAt m n bit X Y).edges.map (fun e => (vtx n X Y e.1, vtx n X Y e.2)) ++
    ((if EastLink m n X Y then [(vtx n X Y 2, vtx n (X + 1) Y 3)] else []) ++
      if NorthLink m n X Y then [(vtx n X Y 0, vtx n X (Y + 1) 1)] else [])

/- The edges of the graph. -/
def edgeList (m n : ℕ) (bit : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range (m + 1)).flatMap fun X => (List.range (2 * n + 2)).flatMap fun Y =>
    cellBlock m n bit X Y

/- The number of vertices of the graph. -/
def vertexCount (m n : ℕ) : ℕ := (m + 1) * (2 * n + 2) * 77

/- The instance of the reduction. -/
def cellInstance (m n : ℕ) (bit : ℕ → ℕ → Bool) : BOneCPGRecognitionInstance :=
  (vertexCount m n, edgeList m n bit)

/- The truth value of the literal `c`: the literals `2 * j` and `2 * j + 1` are the variable `j`
and its negation. -/
def litTrue (v : ℕ → Bool) (c : ℕ) : Bool := if c % 2 = 0 then v (c / 2) else !v (c / 2)

/-! ### Vertices -/

private theorem mul_add_inj {r x y x' y' : ℕ} (hy : y < r) (hy' : y' < r)
    (h : x * r + y = x' * r + y') : x = x' ∧ y = y' := by
  have hx : x = x' := by
    have h1 := congrArg (· / r) h
    simpa [Nat.add_div_of_dvd_right (Dvd.intro_left x rfl), Nat.add_div_of_dvd_right
      (Dvd.intro_left x' rfl), Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hy',
      Nat.mul_div_cancel _ (Nat.zero_lt_of_lt hy)] using h1
  subst hx
  exact ⟨rfl, by omega⟩

theorem vtx_inj {n X Y a X' Y' a' : ℕ} (hY : Y < 2 * n + 2) (hY' : Y' < 2 * n + 2) (ha : a < 77)
    (ha' : a' < 77) (h : vtx n X Y a = vtx n X' Y' a') : X = X' ∧ Y = Y' ∧ a = a' := by
  obtain ⟨h1, h2⟩ := mul_add_inj ha ha' h
  obtain ⟨h3, h4⟩ := mul_add_inj hY hY' h1
  exact ⟨h3, h4, h2⟩

theorem vtx_lt {m n X Y a : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2) (ha : a < 77) :
    vtx n X Y a < vertexCount m n := by
  have h1 : (X + 1) * (2 * n + 2) ≤ (m + 1) * (2 * n + 2) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul X] at h1
  unfold vtx vertexCount
  omega

theorem exists_vtx {m n x : ℕ} (hx : x < vertexCount m n) :
    ∃ X ≤ m, ∃ Y < 2 * n + 2, ∃ a < 77, vtx n X Y a = x := by
  unfold vertexCount at hx
  refine ⟨x / 77 / (2 * n + 2), ?_, x / 77 % (2 * n + 2), Nat.mod_lt _ (by omega), x % 77,
    Nat.mod_lt _ (by omega), ?_⟩
  · refine Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul ?_)
    rw [Nat.mul_comm]
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  · unfold vtx
    rw [Nat.div_add_mod', Nat.div_add_mod']

/-! ### Edges -/

theorem Cell.edges_lt (c : Cell) : ∀ e ∈ c.edges, e.1 < e.2 ∧ e.2 < 77 := by
  have h : ∀ c : Cell, (c.edges.all fun e => decide (e.1 < e.2 ∧ e.2 < 77)) = true := by
    rintro (b | _ | _ | _ | _ | _) <;> try cases b
    all_goals decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h c

private theorem Cell.edges_nodup (c : Cell) : c.edges.Nodup := by
  rcases c with (b | _ | _ | _ | _ | _) <;> try cases b
  all_goals decide +kernel

/- The edge relation between vertices given by column, row and position in the cell. -/
def Linked (m n : ℕ) (bit : ℕ → ℕ → Bool) (X Y a X' Y' a' : ℕ) : Prop :=
  (X' = X ∧ Y' = Y ∧ (a, a') ∈ (cellAt m n bit X Y).edges) ∨
    (X' = X + 1 ∧ Y' = Y ∧ a = 2 ∧ a' = 3 ∧ EastLink m n X Y) ∨
      (X' = X ∧ Y' = Y + 1 ∧ a = 0 ∧ a' = 1 ∧ NorthLink m n X Y)

variable {m n : ℕ} {bit : ℕ → ℕ → Bool}

private theorem mem_cellBlock_iff {X Y : ℕ} {e : ℕ × ℕ} :
    e ∈ cellBlock m n bit X Y ↔ ∃ a X' Y' a', Linked m n bit X Y a X' Y' a' ∧
      e = (vtx n X Y a, vtx n X' Y' a') := by
  simp only [cellBlock, List.mem_append, List.mem_map, Prod.exists]
  constructor
  · rintro (⟨a, a', h, rfl⟩ | h | h)
    · exact ⟨a, X, Y, a', Or.inl ⟨rfl, rfl, h⟩, rfl⟩
    · split_ifs at h with hl
      · exact ⟨2, X + 1, Y, 3, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, hl⟩), by simpa using h⟩
      · simp at h
    · split_ifs at h with hl
      · exact ⟨0, X, Y + 1, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hl⟩), by simpa using h⟩
      · simp at h
  · rintro ⟨a, X', Y', a', ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩, rfl⟩
    · exact Or.inl ⟨a, a', h, rfl⟩
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (by simp [h]))

private theorem Linked.bounds {X Y a X' Y' a' : ℕ} (h : Linked m n bit X Y a X' Y' a') (hX : X ≤ m)
    (hY : Y < 2 * n + 2) : a < 77 ∧ a' < 77 ∧ X' ≤ m ∧ Y' < 2 * n + 2 := by
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩
  · have := Cell.edges_lt _ _ h
    dsimp only at this
    omega
  · unfold EastLink at h
    omega
  · unfold NorthLink at h
    omega

private theorem Linked.vtx_lt_vtx {X Y a X' Y' a' : ℕ} (h : Linked m n bit X Y a X' Y' a') :
    vtx n X Y a < vtx n X' Y' a' := by
  unfold vtx
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩
  · have := Cell.edges_lt _ _ h
    dsimp only at this
    omega
  · rw [Nat.add_mul X]
    omega
  · omega

private theorem mem_edgeList {e : ℕ × ℕ} : e ∈ edgeList m n bit ↔ ∃ X ≤ m, ∃ Y < 2 * n + 2,
    ∃ a X' Y' a', Linked m n bit X Y a X' Y' a' ∧ e = (vtx n X Y a, vtx n X' Y' a') := by
  simp only [edgeList, List.mem_flatMap, List.mem_range, mem_cellBlock_iff, Nat.lt_succ_iff]

theorem mem_edgeList_iff {X Y a X' Y' a' : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2) (ha : a < 77)
    (hY' : Y' < 2 * n + 2) (ha' : a' < 77) :
    (vtx n X Y a, vtx n X' Y' a') ∈ edgeList m n bit ↔ Linked m n bit X Y a X' Y' a' := by
  rw [mem_edgeList]
  constructor
  · rintro ⟨X₁, hX₁, Y₁, hY₁, a₁, X₂, Y₂, a₂, h, he⟩
    obtain ⟨b1, b2, b3, b4⟩ := h.bounds hX₁ hY₁
    rw [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := vtx_inj hY hY₁ ha b1 he.1
    obtain ⟨rfl, rfl, rfl⟩ := vtx_inj hY' b4 ha' b2 he.2
    exact h
  · exact fun h => ⟨X, hX, Y, hY, a, X', Y', a', h, rfl⟩

theorem lt_of_mem_edgeList {e : ℕ × ℕ} (h : e ∈ edgeList m n bit) :
    e.1 < e.2 ∧ e.2 < vertexCount m n := by
  obtain ⟨X, hX, Y, hY, a, X', Y', a', hl, rfl⟩ := mem_edgeList.mp h
  obtain ⟨-, h2, h3, h4⟩ := hl.bounds hX hY
  exact ⟨hl.vtx_lt_vtx, vtx_lt h3 h4 h2⟩

private theorem nodup_cellBlock {X Y : ℕ} : (cellBlock m n bit X Y).Nodup := by
  have hlt := (cellAt m n bit X Y).edges_lt
  have h1 : ((cellAt m n bit X Y).edges.map
      fun e => (vtx n X Y e.1, vtx n X Y e.2)).Nodup := by
    refine (Cell.edges_nodup _).map fun e e' h => ?_
    simp only [Prod.mk.injEq, vtx] at h
    exact Prod.ext (by omega) (by omega)
  refine List.nodup_append.mpr ⟨h1, List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp
  · intro x hx y hy hxy
    subst hxy
    split_ifs at hx hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hx hy
    rw [hx, Prod.mk.injEq] at hy
    unfold vtx at hy
    omega
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := hlt e he
    rcases List.mem_append.mp hy with hy | hy <;> split_ifs at hy <;>
      simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hy
    · have h3 := hy.2
      unfold vtx at h3
      rw [Nat.add_mul X] at h3
      omega
    · have h3 := hy.2
      unfold vtx at h3
      omega

private theorem nodup_edgeList : (edgeList m n bit).Nodup := by
  have hdis : ∀ {X Y X' Y' : ℕ}, Y < 2 * n + 2 → Y' < 2 * n + 2 → X ≤ m → X' ≤ m →
      ∀ e, e ∈ cellBlock m n bit X Y → e ∈ cellBlock m n bit X' Y' → X = X' ∧ Y = Y' := by
    intro X Y X' Y' hY hY' hX hX' e h h'
    obtain ⟨a, X₁, Y₁, a₁, hl, rfl⟩ := mem_cellBlock_iff.mp h
    obtain ⟨a', X₂, Y₂, a₂, hl', he⟩ := mem_cellBlock_iff.mp h'
    rw [Prod.mk.injEq] at he
    obtain ⟨h1, h2, -⟩ := vtx_inj hY hY' (hl.bounds hX hY).1 (hl'.bounds hX' hY').1 he.1
    exact ⟨h1, h2⟩
  rw [edgeList, List.nodup_flatMap]
  refine ⟨fun X hX => ?_, ?_⟩
  · rw [List.mem_range] at hX
    rw [List.nodup_flatMap]
    refine ⟨fun Y _ => nodup_cellBlock, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun Y hY Y' hY' hne e h h' => ?_
    rw [List.mem_range] at hY hY'
    exact hne (hdis hY hY' (by omega) (by omega) e h h').2
  · refine List.nodup_range.pairwise_of_forall_ne fun X hX X' hX' hne e h h' => ?_
    rw [List.mem_range] at hX hX'
    obtain ⟨Y, hY, h⟩ := List.mem_flatMap.mp h
    obtain ⟨Y', hY', h'⟩ := List.mem_flatMap.mp h'
    rw [List.mem_range] at hY hY'
    exact hne (hdis hY hY' (by omega) (by omega) e h h').1

theorem wellFormed_instance : WellFormed (cellInstance m n bit) := by
  refine ⟨nodup_edgeList, fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := lt_of_mem_edgeList he
  exact ⟨h1.trans h2, h2, h1.ne, fun h => absurd (lt_of_mem_edgeList h).1 (by simpa using h1.le)⟩

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction
