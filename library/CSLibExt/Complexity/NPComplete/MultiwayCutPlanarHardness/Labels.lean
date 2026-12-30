/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Threshold

/-! # The cut threshold of the array -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

open Finset

private theorem Board.total_charge (b : Board) (f : ℕ → ℕ) :
    charge f b.edges = total b.m b.n (fun i j => charge f (b.tile i j))
      (fun i => charge f (b.ends i)) (fun i j => charge f (b.test i (j + 1) 17))
      (fun i j => charge f (b.test i (j + 1) 16)) (fun k => charge f (b.test 0 (2*k+1) 18)) := by
  simp only [edges, charge_append, charge_range, total, rect, sum_add_distrib, add_assoc]

private theorem Board.budget_eq (b : Board) :
    b.budget = rect b.m (2 * b.n) (fun i j => fee (b.flag i j)) +
      b.m * ((2 * b.n - 1) * 2) + (b.m - 1) * (2 * b.n * 2) + b.n * 515 := by
  simp only [budget, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, rect]

private noncomputable def Board.defect (b : Board) (f : ℕ → ℕ) (i j : ℕ) : ℕ := by
  classical
  exact if ∃ x, b.represents f i j x then 0 else 1

private theorem Board.defect_cases (b : Board) (f : ℕ → ℕ) (i j : ℕ) :
    (∃ x, b.represents f i j x) ∨ b.defect f i j = 1 := by
  classical
  by_cases h : ∃ x, b.represents f i j x
  · exact .inl h
  · exact .inr (by simp [defect, h])

private theorem Board.single_bound {b : Board} {i j : ℕ} (hi : i < b.m) (hj : j < 2 * b.n)
    {f : ℕ → ℕ} (hp : Pinned (b.area * 46) f) :
    fee (b.flag i j) + 16 * b.defect f i j ≤ charge f (b.tile i j) := by
  classical
  by_cases h : ∃ x, b.represents f i j x
  · simp only [defect, h, ↓reduceIte, mul_zero, add_zero]
    obtain ⟨x, hx⟩ := h
    exact (energy_bound _ x).1.trans (Board.tile_cost hi hj hp hx).1
  · simpa [defect, h] using Board.tile_excess hi hj hp h

/-- On a board with positive row and variable counts, a labeling pinned to the first
`b.area * 46` vertices with total edge charge at most `b.budget` implies the existence of a
wiring. -/
theorem Board.sound (b : Board) (hm : 0 < b.m) (hn : 0 < b.n) {f : ℕ → ℕ}
    (hp : Pinned (b.area * 46) f) (hc : charge f b.edges ≤ b.budget) : ∃ x, Wired b x := by
  rw [total_charge, budget_eq] at hc
  have hor (i) (hi : i < b.m) (j) (hj : j + 1 < 2 * b.n) :
      2 ≤ charge f (b.test i (j+1) 17) + 3 * b.defect f i j + 3 * b.defect f i (j+1) := by
    rcases b.defect_cases f i j with ⟨x, hx⟩ | he
    · rcases b.defect_cases f i (j+1) with ⟨y, hy⟩ | he
      · rw [Board.horizontal hi hj hp hx hy]; omega
      · omega
    · omega
  have ver (i) (hi : i + 1 < b.m) (j) (hj : j < 2 * b.n) :
      2 ≤ charge f (b.test i (j+1) 16) + 3 * b.defect f i j + 3 * b.defect f (i+1) j := by
    rcases b.defect_cases f i j with ⟨x, hx⟩ | he
    · rcases b.defect_cases f (i+1) j with ⟨y, hy⟩ | he
      · rw [Board.vertical hi hj hp hx hy]; omega
      · omega
    · omega
  have top (j) (hj : j < b.n) : 515 ≤ charge f (b.test 0 (2*j+1) 18) +
      3 * b.defect f 0 (2*j) + 3 * b.defect f 0 (2*j+1) := by
    have h := Board.top_floor hm hj hp
    rcases b.defect_cases f 0 (2*j) with ⟨x, hx⟩ | he
    · rcases b.defect_cases f 0 (2*j+1) with ⟨y, hy⟩ | he
      · have := (Board.top_cost hm hj hp hx hy).1
        omega
      · omega
    · omega
  obtain ⟨ht, he, hh, hv, htop⟩ := threshold (n := b.n) hm (b.defect f)
    (fun i j => fee (b.flag i j)) (fun i j => charge f (b.tile i j))
    (fun i => charge f (b.ends i)) (fun i j => charge f (b.test i (j + 1) 17))
    (fun i j => charge f (b.test i (j + 1) 16)) (fun k => charge f (b.test 0 (2*k+1) 18))
    (fun _ hi _ hj => Board.single_bound hi hj hp) hor ver top hc
  have aux (i j : ℕ) : ∃ y, i < b.m → j < 2 * b.n → b.represents f i j y := by
    rcases b.defect_cases f i j with ⟨x, hx⟩ | h
    · exact ⟨x, fun _ _ => hx⟩
    · exact ⟨fun _ => false, fun hi hj => False.elim (by have := (ht i hi j hj).1; omega)⟩
  let x := fun i j => (aux i j).choose
  have rep (i j) (hi : i < b.m) (hj : j < 2 * b.n) : b.represents f i j (x i j) :=
    (aux i j).choose_spec hi hj
  refine ⟨x, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨hb, hg⟩ := energy_bound (b.flag i j) (x i j)
    exact hg (le_antisymm ((Board.tile_cost hi hj hp (rep i j hi hj)).1.trans_eq
      (ht i hi j hj).2.symm) hb)
  · intro i hi
    have hz := he i hi
    rw [Board.ends_cost hi hn hp (rep _ _ hi (by omega)) (rep _ _ hi (by omega))] at hz
    simpa using hz
  · intro i hi j hj
    have hz := hh i hi j hj
    rw [Board.horizontal hi hj hp (rep _ _ hi (by omega)) (rep _ _ hi hj)] at hz
    simpa using hz
  · intro i hi j hj
    have hz := hv i hi j hj
    rw [Board.vertical hi hj hp (rep _ _ (by omega) hj) (rep _ _ hi hj)] at hz
    simpa using hz
  · intro k hk
    have hl := (Board.top_cost hm hk hp (rep _ _ hm (by omega)) (rep _ _ hm (by omega))).1
    rw [htop k hk] at hl
    cases h₁ : x 0 (2*k) 0 <;> cases h₂ : x 0 (2*k+1) 0 <;> simp [h₁, h₂] at hl ⊢

private def Board.pigment (b : Board) (x : ℕ → ℕ → ℕ → Bool) (s i c : ℕ) : ℕ :=
  let y := x i (c - 1)
  if s < 82 then
    let p := s - 38
    if y (owner p) then b.point i c (owner p) else b.sat i (c - 1) p
  else
    let k := s - 82
    if y (if k < 16 then owner (ports k).1 else 0) then b.atPos (27 + k) i c
    else b.atPos (8 + k) i c

private theorem Board.paint (b : Board) (x : ℕ → ℕ → ℕ → Bool) :
    ∃ f, Pinned (b.area * 46) f ∧ ∀ i < b.m, ∀ j < 2 * b.n,
      b.represents f i j (x i j) ∧ b.centers f i j (x i j) := by
  let val := fun u => b.pigment x (b.coords u).1 (b.coords u).2.1 (b.coords u).2.2
  let f := fun u => if u < b.area * 46 then u else if val u < b.area * 46 then val u else 0
  have ha : 0 < b.area := Nat.mul_pos (by omega) (by omega)
  have aux (s i j y : ℕ) (hs : 46 ≤ s) (hi : i < b.m) (hj : j < 2 * b.n)
      (he : b.pigment x s i (j+1) = y) (hy : y < b.area * 46) : f (b.atPos s i (j+1)) = y := by
    have hco := b.coords_atPos hi.le (by omega : j+1 ≤ 2*b.n+1) s
    have hlt : ¬ b.atPos s i (j+1) < b.area * 46 := by
      intro hlt
      have hl : (b.coords (b.atPos s i (j+1))).1 < 46 := Nat.div_lt_of_lt_mul hlt
      rw [hco] at hl
      exact (not_lt.mpr hs) hl
    simp only [f, hlt, val, hco, he, hy, ↓reduceIte]
  refine ⟨f, ⟨fun u => ?_, fun u hu => by simp [f, hu]⟩, ?_⟩
  · unfold f; split_ifs <;> omega
  intro i hi j hj
  constructor
  · intro v hv p hmem
    obtain ⟨hp, hlt, hv'⟩ := rim_owner hv hmem
    have ep : b.point i (j+1) p = b.atPos (38+p) i (j+1) := by simp [point, not_lt.mpr hp]
    rw [ep]
    apply aux _ _ _ _ (by omega) hi hj
    · simp [pigment, show 38+p < 82 by omega, hv']
    · split
      · exact (Board.hub_spec hi hj hv).1
      · exact Board.sat_lt hi hj _
  · intro k hk
    unfold best
    apply aux _ _ _ _ (by omega) hi hj
    · simp [pigment]
    · split_ifs <;> exact b.atPos_lt hi.le (by omega) (by omega)

private theorem Board.saturate {b : Board} {x : ℕ → ℕ → ℕ → Bool} (hm : 0 < b.m) (hn : 0 < b.n)
    (h : Wired b x) : ∃ y, Wired b y ∧
      ∀ i < b.m, ∀ j < 2 * b.n, energy (b.flag i j) (y i j) = fee (b.flag i j) := by
  have aux (i j) : ∃ z : ℕ → Bool, i < b.m → j < 2 * b.n →
      (∀ k < 4, z k = x i j k) ∧ energy (b.flag i j) z = fee (b.flag i j) := by
    by_cases hi : i < b.m
    · by_cases hj : j < 2 * b.n
      · obtain ⟨z, hz⟩ := energy_extend _ _ (h.1 i hi j hj)
        exact ⟨z, fun _ _ => hz⟩
      · exact ⟨x i j, fun _ he => (hj he).elim⟩
    · exact ⟨x i j, fun he => (hi he).elim⟩
  let y := fun i j => (aux i j).choose
  have eq (i j) (hi : i < b.m) (hj : j < 2 * b.n) : ∀ k < 4, y i j k = x i j k :=
    ((aux i j).choose_spec hi hj).1
  have he (i) (hi : i < b.m) (j) (hj : j < 2 * b.n) :
      energy (b.flag i j) (y i j) = fee (b.flag i j) := ((aux i j).choose_spec hi hj).2
  refine ⟨y, ⟨fun i hi j hj => (energy_bound _ _).2 (he i hi j hj), ?_, ?_, ?_, ?_⟩, he⟩
  · intro i hi
    rw [eq _ _ hi (by omega) 1 (by decide), eq _ _ hi (by omega) 3 (by decide)]
    exact h.2.1 i hi
  · intro i hi j hj
    rw [eq _ _ hi (by omega) 3 (by decide), eq _ _ hi hj 1 (by decide)]
    exact h.2.2.1 i hi j hj
  · intro i hi j hj
    rw [eq _ _ (by omega) hj 2 (by decide), eq _ _ hi hj 0 (by decide)]
    exact h.2.2.2.1 i hi j hj
  · intro k hk
    rw [eq _ _ hm (by omega) 0 (by decide), eq _ _ hm (by omega) 0 (by decide)]
    exact h.2.2.2.2 k hk

/-- On a board with positive row and variable counts, a wiring yields a labeling pinned to the
first `b.area * 46` vertices with total edge charge at most `b.budget`. -/
theorem Board.complete (b : Board) (hm : 0 < b.m) (hn : 0 < b.n) {x : ℕ → ℕ → ℕ → Bool}
    (h : Wired b x) : ∃ f, Pinned (b.area * 46) f ∧ charge f b.edges ≤ b.budget := by
  obtain ⟨y, hy, he⟩ := Board.saturate hm hn h
  obtain ⟨f, hp, hf⟩ := b.paint y
  have ht : rect b.m (2*b.n) (fun i j => charge f (b.tile i j)) =
      rect b.m (2*b.n) (fun i j => fee (b.flag i j)) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hi hj
    obtain ⟨hr, hc⟩ := hf i hi j hj
    exact ((Board.tile_cost hi hj hp hr).2 hc).trans (he i hi j hj)
  have hend : (∑ i ∈ range b.m, charge f (b.ends i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [Board.ends_cost hi hn hp (hf i hi 0 (by omega)).1 (hf i hi _ (by omega)).1,
      (hy.2.1 i hi).1, (hy.2.1 i hi).2]
    rfl
  have hor : rect b.m (2*b.n-1) (fun i j => charge f (b.test i (j+1) 17)) =
      b.m * ((2*b.n-1)*2) := by
    unfold rect
    refine (sum_congr rfl (g := fun _ => ∑ _ ∈ range (2*b.n-1), (2 : ℕ)) ?_).trans (by simp)
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hi hj
    have hj' : j + 1 < 2 * b.n := by omega
    dsimp only
    rw [Board.horizontal hi hj' hp (hf i hi j (by omega)).1 (hf i hi _ hj').1, hy.2.2.1 i hi j hj']
    simp
  have ver : rect (b.m-1) (2*b.n) (fun i j => charge f (b.test i (j+1) 16)) =
      (b.m-1)*(2*b.n*2) := by
    unfold rect
    refine (sum_congr rfl (g := fun _ => ∑ _ ∈ range (2*b.n), (2 : ℕ)) ?_).trans (by simp)
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hi hj
    have hi' : i + 1 < b.m := by omega
    dsimp only
    rw [Board.vertical hi' hj hp (hf i (by omega) j hj).1 (hf _ hi' j hj).1, hy.2.2.2.1 i hi' j hj]
    simp
  have top : (∑ k ∈ range b.n, charge f (b.test 0 (2*k+1) 18)) = b.n * 515 := by
    refine (sum_congr rfl (g := fun _ => (515 : ℕ)) ?_).trans (by simp)
    intro k hk
    rw [mem_range] at hk
    obtain ⟨hx, hc⟩ := hf 0 hm (2*k) (by omega)
    rw [(Board.top_cost hm hk hp hx (hf 0 hm (2*k+1) (by omega)).1).2 hc, hy.2.2.2.2 k hk]
    cases y 0 (2*k) 0 <;> rfl
  refine ⟨f, hp, le_of_eq ?_⟩
  rw [total_charge, budget_eq, total, ht, hend, add_zero, hor, ver, top]

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
