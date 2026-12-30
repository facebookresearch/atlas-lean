/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Score

/-!
# Saturated K-tilings

Read a tiling one tile at a time. In a tagged sequence at the score ceiling, a lost domino
must have no crowns. The end board must have each crowned color connected. Conversely these
two conditions suffice.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino

/-- Inventory before any placement. -/
def stock (τ : List Domino) := τ.flatMap fun d => [d.1, d.2]

/-- A step in a play that loses no crowned domino. -/
inductive Move (B : List PlacedCell) (d : Domino) : List PlacedCell → Prop
  | put {u v} (h : CanPlace B d u v) : Move B d (B ++ [(u, d.1), (v, d.2)])
  | lose (h : ∀ u v, ¬ CanPlace B d u v) (h₁ : d.1.2 = 0) (h₂ : d.2.2 = 0) : Move B d B

/-- Playing a list of dominoes from board `B` to board `C` without losing a crowned domino. -/
inductive Plays : List PlacedCell → List Domino → List PlacedCell → Prop
  | nil {B} : Plays B [] B
  | cons {B C D d τ} (h : Move B d C) (t : Plays C τ D) : Plays B (d :: τ) D

variable {B C D : List PlacedCell} {τ σ : List Domino} {d : Domino}

/-- A play of `τ ++ σ` from `B` to `D` exists exactly when there is a board `C` with a play of
`τ` from `B` to `C` and a play of `σ` from `C` to `D`. -/
theorem plays_append : Plays B (τ ++ σ) D ↔ ∃ C, Plays B τ C ∧ Plays C σ D := by
  induction τ generalizing B with
  | nil =>
    constructor
    · exact fun h => ⟨B, .nil, h⟩
    · rintro ⟨_, h, t⟩; cases h; exact t
  | cons d τ ih =>
    constructor
    · intro h
      cases h with
      | cons m p =>
        obtain ⟨C, hc, hd⟩ := ih.mp p
        exact ⟨C, .cons m hc, hd⟩
    · rintro ⟨C, h, t⟩
      cases h with
      | cons m p => exact .cons m (ih.mpr ⟨C, p, t⟩)

private abbrev Plan := List (Option ((ℤ × ℤ) × (ℤ × ℤ)))

private def Legal (B : List PlacedCell) (τ : List Domino) (pl : Plan) : Prop :=
  pl.length = τ.length ∧ ∀ k < τ.length,
    (∀ u v, pl.getD k none = some (u, v) →
      CanPlace (B ++ placedCells τ pl k) (τ.getD k ((0, 0), (0, 0))) u v) ∧
    (pl.getD k none = none → ∀ u v,
      ¬ CanPlace (B ++ placedCells τ pl k) (τ.getD k ((0, 0), (0, 0))) u v)

private theorem cells_cons (a) (pl : Plan) (k : ℕ) :
    placedCells (d :: τ) (a :: pl) (k + 1) =
      placedCells [d] [a] 1 ++ placedCells τ pl k := by
  cases a <;> rfl

private theorem legal_cons (a) (pl : Plan) :
    Legal B (d :: τ) (a :: pl) ↔
      ((∀ u v, a = some (u, v) → CanPlace B d u v) ∧
        (a = none → ∀ u v, ¬CanPlace B d u v)) ∧
      Legal (B ++ placedCells [d] [a] 1) τ pl := by
  have zero : placedCells (d :: τ) (a :: pl) 0 = [] := rfl
  simp only [Legal, List.length_cons, Nat.succ.injEq, Nat.forall_lt_succ_left, zero,
    List.append_nil, List.getD_cons_zero, List.getD_cons_succ, cells_cons a pl, List.append_assoc]
  exact and_left_comm

private theorem fresh {u v} (h : CanPlace B d u v) (hn : (B.map Prod.fst).Nodup) :
    ((B ++ [(u, d.1), (v, d.2)]).map Prod.fst).Nodup := by
  simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_self,
    and_true]
  refine ⟨hn, h.1.ne, ?_⟩
  intro a ha b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  rcases hb with rfl | rfl
  · exact (h.2.2.2.1 c hc).1
  · exact (h.2.2.2.1 c hc).2

private theorem inventory (h : Tagged (B.map Prod.snd ++ stock (d :: τ))) :
    Tagged (B.map Prod.snd ++ stock τ) ∧
    ceilingScore (B.map Prod.snd ++ stock τ) ≤ ceilingScore (B.map Prod.snd ++ stock (d :: τ)) ∧
    (ceilingScore (B.map Prod.snd ++ stock (d :: τ)) = ceilingScore (B.map Prod.snd ++ stock τ) ↔
      d.1.2 = 0 ∧ d.2.2 = 0) := by
  have hh : Tagged (B.map Prod.snd ++ d.2 :: stock τ) := by
    simp only [Tagged, stock, List.flatMap_cons, List.cons_append, List.nil_append,
      List.forall_mem_append, List.forall_mem_cons] at h ⊢
    exact ⟨h.1, h.2.2⟩
  have ht : Tagged (B.map Prod.snd ++ stock τ) := by
    simp only [Tagged, List.forall_mem_append, List.forall_mem_cons] at hh ⊢
    exact ⟨hh.1, hh.2.2⟩
  have e := ceiling_insert (B.map Prod.snd) (d.2 :: stock τ) d.1 h
  have f := ceiling_insert (B.map Prod.snd) (stock τ) d.2 hh
  change _ ∧ _ ≤ ceilingScore (B.map Prod.snd ++ d.1 :: d.2 :: stock τ) ∧
    (ceilingScore (B.map Prod.snd ++ d.1 :: d.2 :: stock τ) = _ ↔ _)
  exact ⟨ht, f.1.trans e.1, by omega⟩

private theorem after_put {u v : ℤ × ℤ} :
    (B ++ [(u, d.1), (v, d.2)]).map Prod.snd ++ stock τ = B.map Prod.snd ++ stock (d :: τ) := by
  rw [List.map_append, List.append_assoc]
  rfl

private theorem from_plan {pl : Plan} (h : Legal B τ pl) (hn : (B.map Prod.fst).Nodup)
    (ht : Tagged (B.map Prod.snd ++ stock τ)) :
    let C := B ++ placedCells τ pl τ.length
    score C ≤ ceilingScore (B.map Prod.snd ++ stock τ) ∧
      (ceilingScore (B.map Prod.snd ++ stock τ) ≤ score C → Plays B τ C ∧ Joined C) := by
  induction τ generalizing B pl with
  | nil =>
    have hp : pl = [] := List.eq_nil_of_length_eq_zero h.1
    subst pl
    simp only [List.length_nil, placedCells, List.take_zero, List.flatMap_nil,
      stock, List.append_nil]
    exact ⟨score_le_ceiling _, fun e => ⟨.nil, (ceiling_le_score_iff hn).mp e⟩⟩
  | cons d τ ih =>
    cases pl with
    | nil => have := h.1; simp at this
    | cons a pl =>
      obtain ⟨⟨put, lost⟩, t⟩ := (legal_cons _ _).mp h
      simp only [List.length_cons, cells_cons a pl, ← List.append_assoc]
      cases a with
      | none =>
        rw [show placedCells [d] [none] 1 = [] from rfl, List.append_nil] at t ⊢
        obtain ⟨ht', le, iff⟩ := inventory ht
        obtain ⟨upper, play⟩ := ih t hn ht'
        refine ⟨upper.trans le, fun e => ?_⟩
        obtain ⟨h₁, h₂⟩ := iff.mp (le_antisymm (e.trans upper) le)
        obtain ⟨p, j⟩ := play (le.trans e)
        exact ⟨.cons (.lose (lost rfl) h₁ h₂) p, j⟩
      | some uv =>
        obtain ⟨u, v⟩ := uv
        have m := put u v rfl
        rw [show placedCells [d] [some (u, v)] 1 = [(u, d.1), (v, d.2)] from rfl] at t ⊢
        have h' := ih t (fresh m hn) (by rw [after_put]; exact ht)
        rw [after_put] at h'
        exact ⟨h'.1, fun e => ⟨.cons (.put m) (h'.2 e).1, (h'.2 e).2⟩⟩

private theorem to_plan (p : Plays B τ C) (hn : (B.map Prod.fst).Nodup)
    (ht : Tagged (B.map Prod.snd ++ stock τ)) (hj : Joined C) :
    ∃ pl, Legal B τ pl ∧ C = B ++ placedCells τ pl τ.length ∧
      ceilingScore (B.map Prod.snd ++ stock τ) ≤ score C := by
  induction p with
  | nil =>
    simp only [stock, List.flatMap_nil, List.append_nil] at ht ⊢
    exact ⟨[], by simp [Legal], by simp [placedCells], (ceiling_le_score_iff hn).mpr hj⟩
  | @cons B C D d τ m _ ih =>
    cases m with
    | put h =>
      obtain ⟨pl, t, e, s⟩ := ih (fresh h hn) (by rw [after_put]; exact ht) hj
      rw [after_put] at s
      refine ⟨some (_, _) :: pl, (legal_cons _ _).mpr ⟨?_, t⟩, ?_, s⟩
      · simp [h]
      · rw [List.length_cons, cells_cons, ← List.append_assoc]; exact e
    | lose h h₁ h₂ =>
      obtain ⟨ht', _, iff⟩ := inventory ht
      obtain ⟨pl, t, e, s⟩ := ih hn ht' hj
      refine ⟨none :: pl, (legal_cons _ _).mpr ?_, ?_, by rwa [iff.mpr ⟨h₁, h₂⟩]⟩
      · simp [show placedCells [d] [none] 1 = [] from rfl, h, t]
      · rw [List.length_cons, cells_cons, show placedCells [d] [none] 1 = [] from rfl,
          List.nil_append]; exact e

/-- **Exact threshold criterion.** For tagged tiles the inventory bound is feasible exactly
when a play loses no crowned domino and all crowned colors end connected. -/
theorem feasible_ceiling_iff (h : Tagged (stock τ)) :
    KingdominoFeasible (τ, ceilingScore (stock τ)) ↔ ∃ B, Plays [] τ B ∧ Joined B := by
  have e (pl : Plan) : IsKTiling τ pl ↔ Legal [] τ pl := by simp [IsKTiling, Legal]
  constructor
  · rintro ⟨pl, hp, hs⟩
    have p := (from_plan ((e pl).mp hp) (by simp) h).2 hs
    exact ⟨_, p⟩
  · rintro ⟨B, hp, hj⟩
    obtain ⟨pl, hpl, rfl, hs⟩ := to_plan hp (by simp) h hj
    exact ⟨pl, (e pl).mpr hpl, hs⟩

/-- A play only adds cells. -/
theorem Plays.subset (p : Plays B τ C) : B ⊆ C := by
  induction p with
  | nil => exact List.Subset.refl _
  | cons m _ ih =>
    cases m with
    | put => exact fun _ h => ih (List.mem_append_left _ h)
    | lose => exact ih

/-- Playing from pairwise distinct sites preserves that property. -/
theorem Plays.nodup (p : Plays B τ C) (h : (B.map Prod.fst).Nodup) :
    (C.map Prod.fst).Nodup := by
  induction p with
  | nil => exact h
  | cons m _ ih =>
    cases m with
    | put hm => exact ih (fresh hm h)
    | lose => exact ih h

/-- A cell on the final board was either already present or came from the inventory. -/
theorem Plays.source (p : Plays B τ C) {x : PlacedCell} (hx : x ∈ C) :
    x ∈ B ∨ x.2 ∈ stock τ := by
  induction p with
  | nil => exact Or.inl hx
  | cons m _ ih =>
    rcases ih hx with h | h
    · cases m with
      | put =>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact Or.inl h
        · exact Or.inr (.head _)
        · exact Or.inr (.tail _ (.head _))
      | lose => exact Or.inl h
    · exact Or.inr (.tail _ (.tail _ h))

end MetaMathlibExt.Complexity.NPComplete.Kingdomino
