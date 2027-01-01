/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.FiniteStateConjugacy.Extension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Prod

/-!
# A finite stencil and marked horizontal input

A local relation inspects three consecutive cells and the cell above the middle one. List all
Boolean windows on this stencil that are not legal one-hot encodings. For a marked string it
then suffices to require the single true bit at each position.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

variable {C : Type}

/-- Local constraint on the left, middle, right and upper tiles, in that order. -/
abbrev Rule (C : Type) := C → C → C → C → Prop

/-- A grid of tiles satisfies the local constraint at every point. -/
def Legal (R : Rule C) (w : Point → C) : Prop := ∀ x y : ℤ,
  R (w (x - 1, y)) (w (x, y)) (w (x + 1, y)) (w (x, y + 1))

/-- A word occurs starting at column zero on row zero. -/
def Spells (w : Point → C) (u : List C) : Prop :=
  ∀ i : ℕ, ∀ c, u[i]? = some c → w (i, 0) = c

/-- The four offsets of the local window. -/
def offset : Fin 4 → Point := ![(-1, 0), (0, 0), (1, 0), (0, 1)]

/-- The unique true bit is the bit tagged `c`. -/
def AtTile (s : C → Bool) (c : C) : Prop := ∀ d, s d = true ↔ d = c

private theorem tile_unique {s : C → Bool} {c d : C} (hc : AtTile s c) (hd : AtTile s d) :
    c = d := (hd c).mp ((hc c).mpr rfl)

/-- The bit window encodes one tile per cell and obeys the given local relation. -/
def Allowed (R : Rule C) (b : Fin 4 × C → Bool) : Prop :=
  ∃ l m r u : C, AtTile (fun c => b (0, c)) l ∧ AtTile (fun c => b (1, c)) m ∧
    AtTile (fun c => b (2, c)) r ∧ AtTile (fun c => b (3, c)) u ∧ R l m r u

/-- The bits in the stencil based at a point. -/
def window (ω : Coloring C) (p : Point) (x : Fin 4 × C) := ω (p + offset x.1, x.2)

/-- The list of positive marks starting at the origin, shifting the tail one place right. -/
def marks : List C → Pattern C
  | [] => []
  | c :: u => ((0, c), true) :: relocate (1, 0) (marks u)

private theorem marks_at (ω : Coloring C) (x : ℤ) (u : List C) :
    Agrees (ω ∘ shiftSite (x, 0)) (marks u) ↔
      ∀ i : ℕ, ∀ c, u[i]? = some c → ω ((x + i, 0), c) = true := by
  induction u generalizing x with
  | nil => simp [marks, Agrees]
  | cons a u ih =>
    have h : (ω ∘ shiftSite (x, 0)) ∘ shiftSite (1, 0) = ω ∘ shiftSite (x + 1, 0) := by
      funext ⟨p, c⟩
      change ω ((x, 0) + ((1, 0) + p), c) = ω ((x + 1, 0) + p, c)
      rw [← add_assoc]
      rfl
    have ha : Agrees (ω ∘ shiftSite (x, 0)) (marks (a :: u)) ↔
        ω ((x, 0), a) = true ∧ Agrees (ω ∘ shiftSite (x + 1, 0)) (marks u) := by
      rw [← h, ← agrees_relocate (ω ∘ shiftSite (x, 0)) (1, 0)]
      simp only [marks, Agrees, List.forall_mem_cons]
      simp [shiftSite]
    rw [ha, ih]
    constructor
    · rintro ⟨h₀, hs⟩ (_ | i) c hc
      · simp at hc
        simpa [← hc] using h₀
      simpa [add_assoc, add_comm (1 : ℤ)] using hs i c (by simpa using hc)
    · intro hs
      refine ⟨by simpa using hs 0 a rfl, fun i c hc => ?_⟩
      simpa [add_assoc, add_comm (1 : ℤ)] using hs (i + 1) c (by simpa using hc)

/-- A coloring encodes the indicated tile at each point. -/
def Encodes (ω : Coloring C) (w : Point → C) : Prop :=
  ∀ p, AtTile (fun c => ω (p, c)) (w p)

private theorem marks_iff {ω : Coloring C} {w : Point → C} (h : Encodes ω w) (u : List C) :
    Agrees ω (marks u) ↔ Spells w u := by
  have he : ω ∘ shiftSite (0, 0) = ω := by
    funext ⟨p, c⟩
    change ω ((0 : Point) + p, c) = _
    rw [zero_add]
  have hh := marks_at ω 0 u
  rw [he] at hh
  simp only [hh, Spells, zero_add]
  exact forall_congr' fun i => forall_congr' fun c => imp_congr_right fun _ =>
    (h (i, 0) c).trans eq_comm

private theorem window_iff {ω : Coloring C} {w : Point → C} (h : Encodes ω w)
    (R : Rule C) (x y : ℤ) : Allowed R (window ω (x, y)) ↔
      R (w (x - 1, y)) (w (x, y)) (w (x + 1, y)) (w (x, y + 1)) := by
  have h₀ : AtTile (fun c => window ω (x, y) (0, c)) (w (x - 1, y)) := by
    simpa [window, offset, sub_eq_add_neg] using h (x - 1, y)
  have h₁ : AtTile (fun c => window ω (x, y) (1, c)) (w (x, y)) := by
    simpa [window, offset] using h (x, y)
  have h₂ : AtTile (fun c => window ω (x, y) (2, c)) (w (x + 1, y)) := by
    simpa [window, offset] using h (x + 1, y)
  have h₃ : AtTile (fun c => window ω (x, y) (3, c)) (w (x, y + 1)) := by
    simpa [window, offset] using h (x, y + 1)
  constructor
  · rintro ⟨l, m, r, u, hl, hm, hr, hu, hrule⟩
    rwa [tile_unique hl h₀, tile_unique hm h₁, tile_unique hr h₂, tile_unique hu h₃] at hrule
  · exact fun hr => ⟨_, _, _, _, h₀, h₁, h₂, h₃, hr⟩

variable [Fintype C]

/-- A pattern listing every bit of a given four-cell window. -/
noncomputable def describe (b : Fin 4 × C → Bool) : Pattern C :=
  Finset.univ.toList.map fun i : Fin 4 × C => ((offset i.1, i.2), b i)

open Classical in
/-- Forbid precisely the windows that are not valid encodings of legal tuples. -/
noncomputable def forbidden (R : Rule C) : Finset (Pattern C) :=
  (Finset.univ.filter fun b => ¬Allowed R b).image describe

private theorem read_window (ω : Coloring C) (p : Point) (b : Fin 4 × C → Bool) :
    Agrees ω (relocate p (describe b)) ↔ window ω p = b := by
  rw [agrees_relocate]
  constructor
  · intro h
    funext i
    exact h _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ i)))
  · intro h x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact congrFun h i

private theorem avoids_iff (ω : Coloring C) (R : Rule C) :
    Avoids (forbidden R) ω ↔ ∀ p, Allowed R (window ω p) := by
  classical
  constructor
  · intro h p
    by_contra hn
    exact h p _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩)
      ((read_window ω p _).mpr rfl)
  · intro h p P hp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hb).2 ((read_window ω p b).mp he ▸ h p)

/-- Extension of the marked bits is equivalent to a legal plane containing the word. -/
theorem tableau_iff (R : Rule C) (u : List C) :
    Extends (forbidden R) (marks u) ↔ ∃ w, Legal R w ∧ Spells w u := by
  classical
  constructor
  · rintro ⟨ω, hm, hf⟩
    have ha := (avoids_iff ω R).mp hf
    have hc (p : Point) : ∃ a, AtTile (fun c => ω (p, c)) a := by
      obtain ⟨_, a, _, _, _, h, -⟩ := ha p
      change AtTile (fun c => ω (p + 0, c)) a at h
      rw [add_zero] at h
      exact ⟨a, h⟩
    choose w hw using hc
    exact ⟨w, fun x y => (window_iff hw R x y).mp (ha _), (marks_iff hw u).mp hm⟩
  · rintro ⟨w, hr, hm⟩
    let ω : Coloring C := fun a => decide (a.2 = w a.1)
    have hw : Encodes ω w := fun _ _ => decide_eq_true_iff
    refine ⟨ω, (marks_iff hw u).mpr hm, (avoids_iff ω R).mpr ?_⟩
    exact fun ⟨x, y⟩ => (window_iff hw R x y).mpr (hr x y)

end Cslib.FiniteStateConjugacy
