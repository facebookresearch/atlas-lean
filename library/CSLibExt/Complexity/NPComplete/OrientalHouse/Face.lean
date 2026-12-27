/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Paths
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Clues
import Mathlib.Tactic.FinCases

/-!
# Seams at a seed and at the cut

No ordinary parent link ends at a reserved block. Consequently the lower
seed block has two occupied sides, its partner just one, and the optional
cut block just one. Follow the four corners of these blocks in order to
locate the seed cells and the cut in the actual core permutation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Core

open Block

variable {w : ℕ} {cut : Bool} {p q : Point} {s : Fin (2 * w)} (upper : w ≤ 6)

include upper in
private theorem incoming (hp : Spur s cut p) (e : Parent w cut q p) :
    p.2 = -20 ∧ q = (p.1, -21) := by
  have reserved : Reserved w cut p := .inr ⟨s, hp⟩
  cases e with
  | path u k hk hl =>
    exact ((clear upper ⟨u, k + 1, by omega, hl, rfl⟩ cut).2 reserved).elim
  | spur t z hz =>
    unfold spurParent at reserved ⊢
    split_ifs at *
    · exact ⟨rfl, Prod.ext rfl (by assumption)⟩
    obtain ⟨k, hk, hl, he⟩ := (spur upper hz).2.2
    exact ((clear upper ⟨t, k, hk, hl, he⟩ cut).2 reserved).elim
  | blank z inside _ off =>
    have hw : 1 ≤ w := by have := s.isLt; omega
    exact ((filler hw upper inside off cut).2.2.1 reserved).elim
def leaf (h : Spur s cut p) (upper : w ≤ 6) : (sewing w cut).White :=
  ⟨p, (cost_spur upper h).1⟩

/-- At widths up to six, the used sides at a spur give the two seed links
and, when present, the single cut link. -/
theorem leaf_used (hp : Spur s cut p) (d : Fin 4) :
    (sewing w cut).Used (leaf hp upper) d ↔
      (p.2 = -21 ∧ d = 2) ∨ (p.2 ≠ -21 ∧ d = 1) ∨ (p.2 = -20 ∧ d = 0) := by
  have out : Parent w cut p (spurParent p) := .spur s p hp
  have hw : 1 ≤ w := by have := s.isLt; omega
  change White w (p + delta d) ∧ (Parent w cut p (p + delta d) ∨ Parent w cut (p + delta d) p) ↔ _
  constructor
  · rintro ⟨-, e | e⟩
    · have eq := parent_single upper e out
      fin_cases d <;> simp [delta, spurParent, Prod.ext_iff] at eq ⊢ <;> split_ifs at eq <;> omega
    · obtain ⟨a, b⟩ := incoming upper hp e
      fin_cases d <;> simp [delta, a, Prod.ext_iff] at b ⊢
  have extend (d : Fin 4) (eq : p + delta d = spurParent p) :
      White w (p + delta d) ∧ (Parent w cut p (p + delta d) ∨ Parent w cut (p + delta d) p) := by
    rw [eq]
    exact ⟨(parent_step hw upper out).2.1, .inl out⟩
  rintro (⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩)
  · exact extend 2 (by norm_num [delta, spurParent, Prod.ext_iff, y])
  · exact extend 1 (by simp [delta, spurParent, Prod.ext_iff, y])
  have sp : Spur s cut (p + delta 0) := by
    simp [Spur, delta, hp.1, y]
  have eq : spurParent (p + delta 0) = p := by simp [spurParent, delta, Prod.ext_iff, y]
  have e := Parent.spur s _ sp
  rw [eq] at e
  exact ⟨(cost_spur upper sp).1, .inr e⟩

/-- Position of a seed in the closed switch rectangle, in the row-major
numbering of the unrotated two-row footprint. -/
def seedCorner (upper : w ≤ 6) (cut : Bool) (s : Fin (2 * w)) (k : Fin 8) :
    (sewing w cut).White × Fin 4 :=
  let a := leaf (s := s) (cut := cut) (p := (outlet s - 1, -20)) ⟨rfl, .inl rfl⟩ upper
  let b := leaf (s := s) (cut := cut) (p := (outlet s - 1, -21)) ⟨rfl, .inr (.inl rfl)⟩ upper
  ![(a, 3), (a, 0), (b, 3), (b, 0), (a, 2), (a, 1), (b, 2), (b, 1)] k

theorem seed_position (k : Fin 8) :
    (sewing w cut).atCorner (seedCorner upper cut s k) =
      place (outlet s - 1, -20) 3 (spot k) := by
  fin_cases k <;>
    norm_num [seedCorner, leaf, Sewing.atCorner, corner, place, spot, Prod.ext_iff]

/-- Corner sequence beginning at the first forced cell of a seed. -/
def walk : Fin 8 → Fin 8 := ![4, 0, 1, 2, 3, 7, 6, 5]

theorem seed_steps (s : Fin (2 * w)) (cut : Bool) (j : Fin 7) :
    (sewing w cut).seams.contour (seedCorner upper cut s (walk j.castSucc)) =
      seedCorner upper cut s (walk j.succ) := by
  apply (sewing w cut).injective
  rw [Sewing.next_corner, seed_position, seed_position]
  have lo := leaf_used upper (s := s) (cut := cut) (p := (outlet s - 1, -20)) ⟨rfl, .inl rfl⟩
  have hi := leaf_used upper (s := s) (cut := cut) (p := (outlet s - 1, -21))
    ⟨rfl, .inr (.inl rfl)⟩
  fin_cases j <;> norm_num [walk, seedCorner, Sewing.arrow, lo, hi, delta, place, corner,
    spot, Prod.ext_iff, Fin.ext_iff]

/-- At slot zero of a core of width at most six, the cut removes the southern
edge of a leaf. The next edge points north, then the walk turns east. -/
theorem cut_steps (h : s.val = 0) :
    let b := leaf (s := s) (cut := true) (p := (outlet s - 1, -25))
      ⟨rfl, .inr (.inr ⟨rfl, h, rfl⟩)⟩ upper
    let c := (sewing w true).seams.contour
    c (b, 2) = (b, 3) ∧ c (b, 3) = (b, 0) ∧ c (b, 0) = (b, 1) ∧
      (sewing w true).Used b 1 := by
  intro b c
  have used (d : Fin 4) : (sewing w true).Used b d ↔ d = 1 := by
    simpa using leaf_used upper (s := s) (cut := true) (p := (outlet s - 1, -25))
      ⟨rfl, .inr (.inr ⟨rfl, h, rfl⟩)⟩ d
  have step (d : Fin 4) (hd : d ≠ 1) : c (b, d) = (b, d + 1) := by
    have no : ¬(sewing w true).Used b d := mt (used d).mp hd
    change (((sewing w true).exchange (b, d)).1,
      finRotate 4 ((sewing w true).exchange (b, d)).2) = _
    rw [Sewing.fixed _ no, finRotate_apply]
  exact ⟨step 2 (by decide), step 3 (by decide), step 0 (by decide), (used 1).mpr rfl⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Core
