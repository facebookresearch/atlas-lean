/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Connected envy-free division on alternating supports -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AlternatingCakeConnectivity

/-- **Own values at a single cut inside an alternating pair of strips.** The cake has
$2k$ pairs of unit strips. Only the first agent values the first strip of each pair;
only the second values the second, each at unit density. The cut follows $j$ complete
pairs and penetrates the next by $x∈[0,2]$. The Boolean selects whether the first agent
gets the prefix. Endpoints are allowed and the two ways to describe a boundary agree.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, concerns fair
cake shares. The alternating densities and single-cut valuations are defined here. -/
def shares (k j : ℕ) (x : ℝ) (forward : Bool) : ℝ × ℝ :=
  let a := (j : ℝ) + min x 1; let b := (j : ℝ) + max 0 (x - 1)
  if forward then (a, 2 * k - b) else (2 * k - a, b)

/-- **Connectivity can waste almost half the welfare of an envy-free allocation.**
Let $k≥2$. Each agent values the whole cake at $2k$, so envy freedom means both get at
least $k$. With the first agent on the left, precisely the cut coordinates in
$[2k-1,2k+1]$ are envy-free; in the reverse orientation only the midpoint is. The best
sum of own values among all connected envy-free divisions is $2k+1$. Assigning every
first strip to the first agent and every second strip to the second gives $2k$ each:
both strictly prefer that disconnected division to *every* connected envy-free split.
The best connected fair welfare as a fraction of this allocation is $1/2+1/(4k)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, discusses interval
pieces. The complete fair-cut sets and welfare comparison are proved here. -/
theorem connected (k : ℕ) (many : 2 ≤ k) :
    let K := (k : ℝ); let fair := fun (s : ℝ × ℝ) => K ≤ s.1 ∧ K ≤ s.2
    let valid := fun (j : ℕ) (x : ℝ) => j<2 * k ∧ x ∈ Set.Icc 0 2
    let W := {w : ℝ | ∃ j x p, valid j x ∧ fair (shares k j x p) ∧
      w=(shares k j x p).1 + (shares k j x p).2}
    (∀ j x, valid j x → (fair (shares k j x true) ↔ 2 * j + x ∈ Set.Icc (2 * K - 1) (2 * K + 1)) ∧
      (fair (shares k j x false) ↔ 2 * j + x=2 * K)) ∧ IsGreatest W (2 * K + 1) ∧
      (∀ j x p, valid j x → fair (shares k j x p) →
        (shares k j x p).1 < 2 * K ∧ (shares k j x p).2 < 2 * K) ∧
      (2 * K + 1) / (4 * K)=1 / 2 + 1 / (4 * K) := by
  intro K fair valid W
  have kp : 1<K := by dsimp [K]; exact_mod_cast (show 1<k by omega)
  have char j x (h : valid j x) :
      (fair (shares k j x true) ↔ 2 * j + x ∈ Set.Icc (2 * K - 1) (2 * K + 1)) ∧
      (fair (shares k j x false) ↔ 2 * j + x=2 * K) := by
    obtain ⟨_, lo, hi⟩ := h
    have casesJ : (j : ℝ) + 2 ≤ K ∨ (j : ℝ) + 1=K ∨ (j : ℝ)=K ∨ K + 1 ≤ j := by
      dsimp [K]; by_cases small : j + 2 ≤ k
      · exact Or.inl (by exact_mod_cast small)
      · right; rcases lt_trichotomy j k with l|e|r
        · left; exact_mod_cast (show j + 1=k by omega)
        · right; left; exact_mod_cast e
        · right; right; exact_mod_cast (show k + 1 ≤ j by omega)
    dsimp [fair, shares, K] at *; rw [Set.mem_Icc]
    rcases le_total x 1 with l|l
    · rw [min_eq_left l, max_eq_left (by linarith only [l])]
      rcases casesJ with jl|jl|jl|jl <;> constructor <;> constructor <;> intro z <;> grind
    · rw [min_eq_right l, max_eq_right (by linarith only [l])]
      rcases casesJ with jl|jl|jl|jl <;> constructor <;> constructor <;> intro z <;> grind
  have bound j x p (h : valid j x) : (shares k j x p).1 + (shares k j x p).2 ≤ 2 * K + 1 := by
    obtain ⟨_, lo, hi⟩ := h; cases p <;> dsimp [shares, K] <;>
      rcases le_total x 1 with l|l <;>
      first | (rw [min_eq_left l, max_eq_left (by linarith only [l])]; linarith) |
        (rw [min_eq_right l, max_eq_right (by linarith only [l])]; linarith)
  refine ⟨char,⟨?_, ?_⟩, ?_, ?_⟩
  · have h : valid k 1 := ⟨by omega, by norm_num⟩
    refine ⟨k, 1, true, h, ?_, ?_⟩
    · apply ((char _ _ h).1).2; dsimp [K]; constructor <;> linarith
    · norm_num [shares, K]; ring
  · rintro _ ⟨j, x, p, h, _, rfl⟩; exact bound _ _ _ h
  · intro j x p h f; have b := bound _ _ p h
    exact ⟨by linarith only [b, f.2, kp], by linarith only [b, f.1, kp]⟩
  · have pos : K ≠ 0 := by linarith
    field_simp; ring

end MathlibExt.GameTheory.AlternatingCakeConnectivity
