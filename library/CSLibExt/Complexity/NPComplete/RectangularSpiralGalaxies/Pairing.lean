/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxiesDefs
public import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Board

/-!
# Rectangular galaxies on a board whose free cells lie on one colour

Let `F` mark some cells of a board, the *free* cells, and put a centre in the middle of every
other cell (`puzzle`). Suppose that every free cell lies on the board and that the sum of its
coordinates is even, so that no two free cells share a side. Then a galaxy of the puzzle is a cell
that is not free, alone or with two free cells on opposite sides of it, so the puzzle has a
solution with rectangular galaxies exactly when the free cells can be paired, each pair joined by
the cell between them (`exists_pairing`, `feasible_of_pairing`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal

open SpiralGalaxies (board rows cols centres rows_board cols_board mem_centres_board nodup_centres)

/-- The puzzle on `R` rows and `C` columns of cells with a centre in the middle of each cell that
is not in `F`. The cells in `F` are the *free* cells. -/
def puzzle (R C : ℕ) (F : ℕ → ℕ → Bool) : RectangularSpiralGalaxiesInstance :=
  board R C fun a b => decide (a % 2 = 1 ∧ b % 2 = 1 ∧ F (a / 2) (b / 2) = false)

/-- A pairing of the free cells `F`. The cell `(r, c)` may pair the cells on its left and on its
right (`x r c`) or the cells above and below it (`y r c`), but not both, and every free cell is in
exactly one pair. -/
structure Pairing (F x y : ℕ → ℕ → Bool) : Prop where
  row : ∀ r c, x r c = true → 1 ≤ c ∧ F r (c - 1) = true ∧ F r (c + 1) = true
  col : ∀ r c, y r c = true → 1 ≤ r ∧ F (r - 1) c = true ∧ F (r + 1) c = true
  apart : ∀ r c, x r c = true → y r c = true → False
  cover : ∀ r c, F r c = true → (x r (c - 1)).toNat + (x r (c + 1)).toNat +
    (y (r - 1) c).toNat + (y (r + 1) c).toNat = 1

variable {R C : ℕ} {F : ℕ → ℕ → Bool}

private theorem exists_centre (j : Fin (centres (puzzle R C F)).length) :
    ∃ k l, (centres (puzzle R C F)).get j = (2 * k + 1, 2 * l + 1) ∧ k < R ∧ l < C ∧
      F k l = false := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_centres_board.1 (List.get_mem (centres (puzzle R C F)) j)
  obtain ⟨h₃, h₄, h₅⟩ := of_decide_eq_true h₃
  exact ⟨_, _, Prod.ext (by dsimp only; omega) (by dsimp only; omega), by omega, by omega, h₅⟩

private theorem exists_index {k l : ℕ} (hk : k < R) (hl : l < C) (h : F k l = false) :
    ∃ j, (centres (puzzle R C F)).get j = (2 * k + 1, 2 * l + 1) := by
  refine List.get_of_mem (mem_centres_board.2 ⟨by dsimp only; omega, by dsimp only; omega,
    decide_eq_true ⟨by omega, by omega, ?_⟩⟩)
  rwa [show (2 * k + 1) / 2 = k by omega, show (2 * l + 1) / 2 = l by omega]

/-- The galaxies of a solution: `G r c k l` says that the cell `(r, c)` lies in the galaxy with its
centre in the cell `(k, l)`. -/
private structure Galaxies (R C : ℕ) (F : ℕ → ℕ → Bool) (G : ℕ → ℕ → ℕ → ℕ → Prop) : Prop where
  total : ∀ {r c}, r < R → c < C → ∃ k l, G r c k l
  bound : ∀ {r c k l}, G r c k l → r < R ∧ c < C ∧ k < R ∧ l < C ∧ F k l = false
  own : ∀ {r c}, r < R → c < C → F r c = false → G r c r c
  uniq : ∀ {r c k l k' l'}, G r c k l → G r c k' l' → k = k' ∧ l = l'
  mirror : ∀ {r c k l}, G r c k l → ∃ r' c', r' + r = 2 * k ∧ c' + c = 2 * l ∧ G r' c' k l
  hull : ∀ {r c r' c' k l} (u v), G r c k l → G r' c' k l → min r r' ≤ u → u ≤ max r r' →
    min c c' ≤ v → v ≤ max c c' → G u v k l

private theorem exists_galaxies (h : RectangularSpiralGalaxiesFeasible (puzzle R C F)) :
    ∃ G, Galaxies R C F G := by
  obtain ⟨g, hsol, hrect⟩ := h
  have hr : rows (puzzle R C F) = R := rows_board
  have hc : cols (puzzle R C F) = C := cols_board
  choose K L hKL hK hL hFK using exists_centre (R := R) (C := C) (F := F)
  have hinj {j j'} (h₁ : K j = K j') (h₂ : L j = L j') : j = j' :=
    (nodup_centres _).injective_get (by rw [hKL, hKL, h₁, h₂])
  refine ⟨fun r c k l => ∃ p, (p.1 : ℕ) = r ∧ (p.2 : ℕ) = c ∧ K (g p) = k ∧ L (g p) = l,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c h₁ h₂
    exact ⟨_, _, (⟨r, hr.symm ▸ h₁⟩, ⟨c, hc.symm ▸ h₂⟩), rfl, rfl, rfl, rfl⟩
  · rintro r c k l ⟨p, rfl, rfl, rfl, rfl⟩
    exact ⟨p.1.2.trans_eq hr, p.2.2.trans_eq hc, hK _, hL _, hFK _⟩
  · intro r c h₁ h₂ h
    obtain ⟨j, hj⟩ := exists_index h₁ h₂ h
    have hj' := Prod.mk.inj ((hKL j).symm.trans hj)
    have := (hsol j).1 (⟨r, hr.symm ▸ h₁⟩, ⟨c, hc.symm ▸ h₂⟩) (by rw [hj]; dsimp only; omega)
      (by rw [hj]; dsimp only; omega) (by rw [hj]; dsimp only; omega)
      (by rw [hj]; dsimp only; omega)
    exact ⟨_, rfl, rfl, by rw [this]; omega, by rw [this]; omega⟩
  · rintro r c k l k' l' ⟨p, h₁, h₂, rfl, rfl⟩ ⟨q, h₃, h₄, rfl, rfl⟩
    obtain rfl : p = q := Prod.ext (Fin.ext (h₁.trans h₃.symm)) (Fin.ext (h₂.trans h₄.symm))
    exact ⟨rfl, rfl⟩
  · rintro r c k l ⟨p, rfl, rfl, rfl, rfl⟩
    obtain ⟨q, hq, h₁, h₂⟩ := (hsol (g p)).2.1 p rfl
    rw [hKL] at h₁ h₂
    dsimp only at h₁ h₂
    exact ⟨_, _, by omega, by omega, q, rfl, rfl, by rw [hq], by rw [hq]⟩
  · rintro r c r' c' k l u v ⟨p, rfl, rfl, rfl, rfl⟩ ⟨q, rfl, rfl, h₁, h₂⟩ h₃ h₄ h₅ h₆
    obtain ⟨r₁, r₂, c₁, c₂, hG⟩ := hrect (g p)
    have hp := (hG p).1 rfl
    have hq := (hG q).1 (hinj h₁ h₂)
    have := (hG (⟨u, by omega⟩, ⟨v, by omega⟩)).2 (by dsimp only; omega)
    exact ⟨_, rfl, rfl, by rw [this], by rw [this]⟩

/-- If every free cell lies on the board and the sum of its coordinates is even, the galaxies of a
solution with rectangular galaxies pair the free cells. -/
theorem exists_pairing (hF : ∀ r c, F r c = true → r < R ∧ c < C ∧ (r + c) % 2 = 0)
    (h : RectangularSpiralGalaxiesFeasible (puzzle R C F)) : ∃ x y, Pairing F x y := by
  classical
  obtain ⟨G, total, bound, own, uniq, mirror, hull⟩ := exists_galaxies h
  -- a cell in the galaxy of another cell is free
  have free {r c k l} (h : G r c k l) (hne : ¬ (r = k ∧ c = l)) : F r c = true := by
    by_contra hf
    obtain ⟨h₁, h₂, -⟩ := bound h
    exact hne (uniq (own h₁ h₂ (by simpa using hf)) h)
  -- the reflection of a cell, at given coordinates
  have swap {r c k l r' c'} (h₁ : r' + r = 2 * k) (h₂ : c' + c = 2 * l) (h : G r c k l) :
      G r' c' k l := by
    obtain ⟨u, v, h₃, h₄, h₅⟩ := mirror h
    rwa [show r' = u by omega, show c' = v by omega]
  refine ⟨fun r c => decide (G r (c + 1) r c), fun r c => decide (G (r + 1) c r c), ?_, ?_, ?_, ?_⟩
  · intro r c h
    have h := of_decide_eq_true h
    obtain ⟨-, v, -, hv, -⟩ := mirror h
    have hc : 1 ≤ c := by omega
    exact ⟨hc, free (swap (by omega) (by omega) h) (by omega), free h (by omega)⟩
  · intro r c h
    have h := of_decide_eq_true h
    obtain ⟨u, -, hu, -, -⟩ := mirror h
    have hr : 1 ≤ r := by omega
    exact ⟨hr, free (swap (by omega) (by omega) h) (by omega), free h (by omega)⟩
  · intro r c h h'
    have h := of_decide_eq_true h
    have h' := of_decide_eq_true h'
    have h₁ := hF _ _ (free h (by omega))
    have h₂ := hF _ _ (free (hull (r + 1) (c + 1) h h' (by omega) (by omega) (by omega) (by omega))
      (by omega))
    omega
  · intro r c h
    obtain ⟨h₁, h₂, h₃⟩ := hF r c h
    obtain ⟨k, l, hG⟩ := total h₁ h₂
    obtain ⟨-, -, hk, hl, hkl⟩ := bound hG
    have hself := own hk hl hkl
    have hne : ¬ (k = r ∧ l = c) := by rintro ⟨rfl, rfl⟩; rw [h] at hkl; cases hkl
    -- the centre of the galaxy is in a cell beside `(r, c)`
    have near (u v) (hu : min r k ≤ u) (hu' : u ≤ max r k) (hv : min c l ≤ v) (hv' : v ≤ max c l)
        (hp : (u + v) % 2 = 1) : u = k ∧ v = l := by
      by_contra hne
      have := hF _ _ (free (hull u v hG hself hu hu' hv hv') hne)
      omega
    have beside : (k = r ∧ (l = c + 1 ∨ (1 ≤ c ∧ l = c - 1))) ∨
        (l = c ∧ (k = r + 1 ∨ (1 ≤ r ∧ k = r - 1))) := by
      rcases Nat.lt_trichotomy r k with h₄ | h₄ | h₄
      · have := near (r + 1) c (by omega) (by omega) (by omega) (by omega) (by omega); omega
      · rcases Nat.lt_trichotomy c l with h₅ | h₅ | h₅
        · have := near r (c + 1) (by omega) (by omega) (by omega) (by omega) (by omega); omega
        · omega
        · have := near r (c - 1) (by omega) (by omega) (by omega) (by omega) (by omega); omega
      · have := near (r - 1) c (by omega) (by omega) (by omega) (by omega) (by omega); omega
    have e₁ : G r (c - 1 + 1) r (c - 1) ↔ 1 ≤ c ∧ k = r ∧ l = c - 1 := by
      constructor
      · intro h₄
        obtain ⟨-, v, -, hv, -⟩ := mirror h₄
        have hc₁ : 1 ≤ c := by omega
        rw [show c - 1 + 1 = c by omega] at h₄
        have := uniq hG h₄
        omega
      · rintro ⟨h₄, rfl, rfl⟩
        rwa [show c - 1 + 1 = c by omega]
    have e₂ : G r (c + 1 + 1) r (c + 1) ↔ k = r ∧ l = c + 1 :=
      ⟨fun h₄ => uniq hG (swap (by omega) (by omega) h₄),
        by rintro ⟨rfl, rfl⟩; exact swap (by omega) (by omega) hG⟩
    have e₃ : G (r - 1 + 1) c (r - 1) c ↔ 1 ≤ r ∧ k = r - 1 ∧ l = c := by
      constructor
      · intro h₄
        obtain ⟨u, -, hu, -, -⟩ := mirror h₄
        have hr₁ : 1 ≤ r := by omega
        rw [show r - 1 + 1 = r by omega] at h₄
        have := uniq hG h₄
        omega
      · rintro ⟨h₄, rfl, rfl⟩
        rwa [show r - 1 + 1 = r by omega]
    have e₄ : G (r + 1 + 1) c (r + 1) c ↔ k = r + 1 ∧ l = c :=
      ⟨fun h₄ => uniq hG (swap (by omega) (by omega) h₄),
        by rintro ⟨rfl, rfl⟩; exact swap (by omega) (by omega) hG⟩
    have toNat {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
        (decide p).toNat = if q then 1 else 0 := by
      by_cases hq : q <;> simp [h, hq]
    rw [toNat e₁, toNat e₂, toNat e₃, toNat e₄]
    clear * - beside hne
    split_ifs <;> omega

/-- If every free cell lies on the board and the sum of its coordinates is even, a pairing of the
free cells gives a solution with rectangular galaxies: the cells that are not free, alone or with
their pair of free cells. -/
theorem feasible_of_pairing
    (hF : ∀ r c, F r c = true → r < R ∧ c < C ∧ (r + c) % 2 = 0) {x y : ℕ → ℕ → Bool}
    (h : Pairing F x y) : RectangularSpiralGalaxiesFeasible (puzzle R C F) := by
  classical
  have hr : rows (puzzle R C F) = R := rows_board
  have hc : cols (puzzle R C F) = C := cols_board
  choose K L hKL hK hL hFK using exists_centre (R := R) (C := C) (F := F)
  -- the cell `(r, c)` lies in the galaxy with its centre in the cell `(k, l)`
  let G (k l r c : ℕ) : Prop := k ≤ r + (y k l).toNat ∧ r ≤ k + (y k l).toNat ∧
    l ≤ c + (x k l).toNat ∧ c ≤ l + (x k l).toNat
  have cells {k l r c} (hG : G k l r c) : (r = k ∧ c = l) ∨ (F r c = true ∧
      ((r = k ∧ x k l = true ∧ (l = c - 1 ∧ 1 ≤ c ∨ l = c + 1)) ∨
        (c = l ∧ y k l = true ∧ (k = r - 1 ∧ 1 ≤ r ∨ k = r + 1)))) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hG
    cases hx : x k l with
    | true =>
      have hy : y k l = false := by simpa using h.apart k l hx
      obtain ⟨h₅, h₆, h₇⟩ := h.row k l hx
      rw [hx, Bool.toNat_true] at h₃ h₄
      rw [hy, Bool.toNat_false] at h₁ h₂
      obtain rfl : r = k := by omega
      obtain h₈ | rfl | h₈ : c = l - 1 ∨ c = l ∨ c = l + 1 := by omega
      · exact .inr ⟨by rwa [h₈], .inl ⟨rfl, rfl, .inr (by omega)⟩⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨by rwa [h₈], .inl ⟨rfl, rfl, .inl (by omega)⟩⟩
    | false =>
      rw [hx, Bool.toNat_false] at h₃ h₄
      obtain rfl : c = l := by omega
      cases hy : y k c with
      | true =>
        obtain ⟨h₅, h₆, h₇⟩ := h.col k c hy
        rw [hy, Bool.toNat_true] at h₁ h₂
        obtain h₈ | rfl | h₈ : r = k - 1 ∨ r = k ∨ r = k + 1 := by omega
        · exact .inr ⟨by rwa [h₈], .inr ⟨rfl, rfl, .inr (by omega)⟩⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨by rwa [h₈], .inr ⟨rfl, rfl, .inl (by omega)⟩⟩
      | false =>
        rw [hy, Bool.toNat_false] at h₁ h₂
        exact .inl ⟨by omega, rfl⟩
  have self (k l) : G k l k l := by simp [G]
  -- every cell lies in exactly one galaxy
  have key : ∀ p : Fin (rows (puzzle R C F)) × Fin (cols (puzzle R C F)),
      ∃ j, ∀ j', j = j' ↔ G (K j') (L j') p.1 p.2 := by
    intro p
    have h₁ : (p.1 : ℕ) < R := by omega
    have h₂ : (p.2 : ℕ) < C := by omega
    suffices H : ∃ k l, k < R ∧ l < C ∧ F k l = false ∧ G k l p.1 p.2 ∧
        ∀ k' l', F k' l' = false → G k' l' p.1 p.2 → k = k' ∧ l = l' by
      obtain ⟨k, l, h₃, h₄, h₅, h₆, h₇⟩ := H
      obtain ⟨j, hj⟩ := exists_index h₃ h₄ h₅
      have hj' := Prod.mk.inj ((hKL j).symm.trans hj)
      obtain rfl : K j = k := by omega
      obtain rfl : L j = l := by omega
      refine ⟨j, fun j' => ⟨fun h => h ▸ h₆, fun h => (nodup_centres _).injective_get ?_⟩⟩
      obtain ⟨h₈, h₉⟩ := h₇ _ _ (hFK j') h
      rw [hKL, hKL, h₈, h₉]
    generalize (p.1 : ℕ) = r at *
    generalize (p.2 : ℕ) = c at *
    cases hf : F r c with
    | false =>
      refine ⟨r, c, h₁, h₂, hf, self r c, fun k' l' _ hG => ?_⟩
      rcases cells hG with h₃ | ⟨h₃, -⟩
      · exact h₃
      · rw [hf] at h₃; cases h₃
    | true =>
      have hsum := h.cover r c hf
      have par := (hF r c hf).2.2
      -- the four cells beside `(r, c)` are not free
      have nf (u v) (huv : (u + v) % 2 = 1) : F u v = false := by
        by_contra hn
        have := (hF u v (by simpa using hn)).2.2
        omega
      have other {k' l'} (hk : F k' l' = false) (hG : G k' l' r c) :
          (r = k' ∧ x k' l' = true ∧ (l' = c - 1 ∧ 1 ≤ c ∨ l' = c + 1)) ∨
            (c = l' ∧ y k' l' = true ∧ (k' = r - 1 ∧ 1 ≤ r ∨ k' = r + 1)) := by
        rcases cells hG with ⟨rfl, rfl⟩ | ⟨-, h₃⟩
        · rw [hf] at hk; cases hk
        · exact h₃
      cases e₁ : x r (c - 1) <;> cases e₂ : x r (c + 1) <;> cases e₃ : y (r - 1) c <;>
        cases e₄ : y (r + 1) c <;> simp [e₁, e₂, e₃, e₄] at hsum
      · have h₃ := h.col _ _ e₄
        have h₄ := hF _ _ h₃.2.2
        refine ⟨r + 1, c, by omega, h₂, nf _ _ (by omega), by simp [G, e₄]; omega, ?_⟩
        intro k' l' hk hG
        rcases other hk hG with ⟨rfl, hx, ⟨rfl, -⟩ | rfl⟩ | ⟨rfl, hy, ⟨rfl, -⟩ | rfl⟩ <;>
          simp_all
      · have h₃ := h.col _ _ e₃
        refine ⟨r - 1, c, by omega, h₂, nf _ _ (by omega), by simp [G, e₃]; omega, ?_⟩
        intro k' l' hk hG
        rcases other hk hG with ⟨rfl, hx, ⟨rfl, -⟩ | rfl⟩ | ⟨rfl, hy, ⟨rfl, -⟩ | rfl⟩ <;>
          simp_all
      · have h₃ := h.row _ _ e₂
        have h₄ := hF _ _ h₃.2.2
        refine ⟨r, c + 1, h₁, by omega, nf _ _ (by omega), by simp [G, e₂]; omega, ?_⟩
        intro k' l' hk hG
        rcases other hk hG with ⟨rfl, hx, ⟨rfl, -⟩ | rfl⟩ | ⟨rfl, hy, ⟨rfl, -⟩ | rfl⟩ <;>
          simp_all
      · have h₃ := h.row _ _ e₁
        refine ⟨r, c - 1, h₁, by omega, nf _ _ (by omega), by simp [G, e₁]; omega, ?_⟩
        intro k' l' hk hG
        rcases other hk hG with ⟨rfl, hx, ⟨rfl, -⟩ | rfl⟩ | ⟨rfl, hy, ⟨rfl, -⟩ | rfl⟩ <;>
          simp_all
  choose g hg using key
  refine ⟨g, fun j => ⟨fun p h₁ h₂ h₃ h₄ => ?_, fun p hp => ?_, ?_⟩, fun j => ?_⟩
  · rw [hKL] at h₁ h₂ h₃ h₄
    dsimp only at h₁ h₂ h₃ h₄
    rw [hg, show (p.1 : ℕ) = K j by omega, show (p.2 : ℕ) = L j by omega]
    exact self _ _
  · rw [hg] at hp
    have h₁ := hK j
    have h₂ := hL j
    have h₃ : (y (K j) (L j)).toNat ≤ K j ∧ K j + (y (K j) (L j)).toNat < R := by
      cases hy : y (K j) (L j) with
      | true =>
        have h₃ := h.col _ _ hy
        have h₄ := hF _ _ h₃.2.2
        simp only [Bool.toNat_true]; omega
      | false => simpa using h₁
    have h₄ : (x (K j) (L j)).toNat ≤ L j ∧ L j + (x (K j) (L j)).toNat < C := by
      cases hx : x (K j) (L j) with
      | true =>
        have h₃ := h.row _ _ hx
        have h₄ := hF _ _ h₃.2.2
        simp only [Bool.toNat_true]; omega
      | false => simpa using h₂
    obtain ⟨h₅, h₆, h₇, h₈⟩ := hp
    refine ⟨(⟨2 * K j - p.1, by omega⟩, ⟨2 * L j - p.2, by omega⟩), (hg _ _).2 ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
    · rw [hKL]; dsimp only; omega
    · rw [hKL]; dsimp only; omega
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨(⟨K j, hr.symm ▸ hK j⟩, ⟨L j, hc.symm ▸ hL j⟩), (hg _ _).2 (self _ _)⟩, ?_⟩
    rintro ⟨p, hp⟩
    rcases cells ((hg p j).1 hp) with ⟨h₁, h₂⟩ | ⟨-, h₁⟩
    · obtain rfl : p = (⟨K j, hr.symm ▸ hK j⟩, ⟨L j, hc.symm ▸ hL j⟩) :=
        Prod.ext (Fin.ext h₁) (Fin.ext h₂)
      exact .refl _
    · refine SimpleGraph.Adj.reachable ?_
      simp only [SimpleGraph.induce_adj, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
        Fin.ext_iff]
      omega
  · refine ⟨K j - (y (K j) (L j)).toNat, K j + (y (K j) (L j)).toNat + 1,
      L j - (x (K j) (L j)).toNat, L j + (x (K j) (L j)).toNat + 1, fun p => ?_⟩
    rw [hg]
    dsimp only [G]
    omega

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal
