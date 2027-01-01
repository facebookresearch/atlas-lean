/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Separation
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Amounts

/-!
# Axis tests and costs for pairs of twins
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain

open Tiles Boundary GapEstimates

local notation "D" => (ℝ × ℝ) × (ℝ × ℝ)

variable {m : ℕ} {a c : Mark} {p q : D} {k : ℤ}

/-- The pair at a marked port, ordered by its requested tilt sign.
Sign `1` puts the unshifted twin first. Every other value puts it last. -/
def bar (m : ℕ) (a : Mark) : D :=
  let x := pt (twin m a false)
  let y := pt (twin m a true)
  if a.p.sign = 1 then (x, y) else (y, x)

/-- The endpoints of a pair are the two twins in either order. -/
def Own (m : ℕ) (a : Mark) (p : D) : Prop :=
  p = bar m a ∨ p = (bar m a).swap

/-- Swapping the endpoints preserves the mark. -/
theorem Own.swap (hp : Own m a p) : Own m a p.swap := by
  rcases hp with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

/-- Either order gives a permutation of the two points of the mark. -/
theorem Own.perm (hp : Own m a p) :
    [p.1, p.2].Perm [pt (twin m a false), pt (twin m a true)] := by
  rcases hp with rfl | rfl <;> unfold bar <;> dsimp only <;> split <;>
    first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

/-- Each endpoint of an ordered twin pair comes from the mark. -/
theorem Own.ends (hp : Own m a p) :
    (∃ i, p.1 = pt (twin m a i)) ∧ (∃ j, p.2 = pt (twin m a j)) := by
  have mem (x : ℝ × ℝ) (hx : x ∈ [p.1, p.2]) : ∃ i, x = pt (twin m a i) := by
    have h := hp.perm.mem_iff.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  exact ⟨mem _ (by simp), mem _ (by simp)⟩

/-- Both twins of `c` are on the positive side of `p`, with signed
doubled areas at most `k`. -/
def Faces (m : ℕ) (k : ℤ) (p : D) (c : Mark) : Prop :=
  ∀ i, 0 < turn p.1 p.2 (pt (twin m c i)) ∧ turn p.1 p.2 (pt (twin m c i)) ≤ (k : ℝ)

/-- A link with toll at most twice the given integer. -/
def Paid (k : ℤ) (p q : D) : Prop := Link p q ∧ toll p q ≤ ((2 * k : ℤ) : ℝ)

/-- For pairs belonging to the tested marks, the forward test on the first
axis and the reverse test on the second with bound `k` give a link with
toll at most `2 * k`. -/
theorem paid (hp : Own m a p) (hq : Own m c q)
    (h₁ : Faces m k p c) (h₂ : Faces m k q.swap a) : Paid k p q := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hp.ends
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hq.ends
  have hl : Link p q :=
    ⟨⟨hu.symm ▸ (h₁ u).1, hv.symm ▸ (h₁ v).1⟩, hi.symm ▸ (h₂ i).1, hj.symm ▸ (h₂ j).1⟩
  refine ⟨hl, ?_⟩
  rw [hl.toll_eq, turn_swap p.1 q.1 p.2, turn_cycle q.1 q.2 p.2, turn_swap q.2 p.2 q.1]
  have h := (h₁ u).2
  have h' := (h₂ j).2
  rw [← hu] at h
  rw [← hj] at h'
  simp only [Prod.fst_swap, Prod.snd_swap] at h'
  push_cast
  linarith only [h, h']

/-- Reversing a paid link and swapping both axes preserves its toll bound. -/
theorem Paid.flip (h : Paid k p q) : Paid k q.swap p.swap := by
  have hl : Link q.swap p.swap := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h.1
    exact ⟨⟨h₄, h₃⟩, h₂, h₁⟩
  refine ⟨hl, ?_⟩
  have ht := h.2
  rw [h.1.toll_eq] at ht
  rw [hl.toll_eq]
  simp only [Prod.fst_swap, Prod.snd_swap]
  simp only [turn_eq, term] at ht ⊢
  linarith only [ht]

-- In both directions, Framing.turn_pt converts real turns to the integer determinants.
private theorem faces_out (h : ∀ i, 0 < a.p.sign * charge m a c i ∧
    a.p.sign * charge m a c i ≤ k) (hs : |a.p.sign| = 1) : Faces m k (bar m a) c := by
  intro i
  have hf := h i
  unfold bar
  dsimp only
  split
  next he =>
    simp only [he, one_mul, charge] at hf
    rw [Framing.turn_pt]
    exact_mod_cast hf
  next he =>
    have he' : a.p.sign = -1 := ((abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hs).resolve_left he
    simp only [he', neg_one_mul, charge] at hf
    rw [turn_cycle, turn_swap, Framing.turn_pt]
    exact_mod_cast hf

private theorem faces_in (h : ∀ i, 0 < -(a.p.sign * charge m a c i) ∧
    -(a.p.sign * charge m a c i) ≤ k) (hs : |a.p.sign| = 1) :
    Faces m k (bar m a).swap c := by
  intro i
  have hf := h i
  unfold bar
  dsimp only
  split <;> dsimp only [Prod.fst_swap, Prod.snd_swap]
  next he =>
    simp only [he, one_mul, charge] at hf
    rw [turn_cycle, turn_swap, Framing.turn_pt]
    exact_mod_cast hf
  next he =>
    have he' : a.p.sign = -1 := ((abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hs).resolve_left he
    simp only [he', neg_one_mul, neg_neg, charge] at hf
    rw [Framing.turn_pt]
    exact_mod_cast hf

variable (hm : 1000 ≤ m) (he : Estimates m (scale m)) (ha : Small m a) (hc : Small m c)

include hm he ha hc

/-- For small marks at grid bound `m ≥ 1000` with the scale estimates,
`Estimates.aligned` gives the outgoing test for a nonzero ray equal to
the coarse direction, with bound `n^780 + n^775` for `n = scale m`. -/
theorem aligned (hn : a.p.ray ≠ (0, 0)) (hd : a.p.ray = direction m a c) :
    Faces m (scale m ^ 780 + scale m ^ 775) (bar m a) c := by
  have hs := ha.2.2.2.2.2
  apply faces_out _ hs
  intro i
  have h := abs_le.mp (he.aligned a c ha hc hn hd i)
  have ht := scale_ge hm
  have := step ht (show 775 < 780 by decide)
  have : 0 < scale m ^ 775 := by positivity
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hs with e | e <;>
    simp only [e, one_mul, neg_one_mul] at h ⊢ <;> omega

private theorem local_charge (hx : a.x ≠ (0, 0)) (hy : a.x = c.x) (i : Bool) :
    let z := det a.p.ray (c.p.offset - a.p.offset)
    let q := charge m a c i
    (0 < z → 0 < q) ∧ (z < 0 → q < 0) ∧ |q| ≤ scale m ^ 775 := by
  have hs := abs_le.mp (he.same a c ha hc hx hy i)
  have hn := scale_ge hm
  have h₁ := step hn (show 735 < 740 by decide)
  have h₂ : 0 < scale m ^ 735 := by positivity
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ det a.p.ray (c.p.offset - a.p.offset) by omega)
      (show 0 ≤ scale m ^ 740 by omega)
    omega
  · have ht := mul_le_mul_of_nonneg_left (show det a.p.ray (c.p.offset - a.p.offset) ≤ -1 by omega)
      (show 0 ≤ scale m ^ 740 by omega)
    rw [mul_neg_one] at ht
    omega
  have hdet := ha.2.1.area (hc.2.2.1.sub ha.2.2.1)
  have ht := mul_le_mul_of_nonneg_left hdet (show 0 ≤ scale m ^ 740 by omega)
  rw [← abs_of_nonneg (show 0 ≤ scale m ^ 740 by omega), ← abs_mul,
    abs_of_nonneg (show 0 ≤ scale m ^ 740 by omega),
    show scale m ^ 740 * (2 * (scale m * (scale m ^ 4 + scale m ^ 4))) =
      4 * scale m ^ 745 by ring] at ht
  have h₃ := step hn (show 745 < 775 by decide)
  have h₄ := step hn (show 740 < 745 by decide)
  exact abs_le.mpr (by have := abs_le.mp ht; constructor <;> omega)

/-- For two small marks at one nonzero site under the scale estimates
with `m ≥ 1000`, suppose the product of the first sign and the determinant
of the first ray with the offset difference is negative. The reversed
first pair passes the axis test with bound `(scale m)^775`. -/
theorem inward (hx : a.x ≠ (0, 0)) (hy : a.x = c.x)
    (h : a.p.sign * det a.p.ray (c.p.offset - a.p.offset) < 0) :
    Faces m (scale m ^ 775) (bar m a).swap c := by
  have hs := ha.2.2.2.2.2
  apply faces_in _ hs
  intro i
  obtain ⟨h₁, h₂, h₃⟩ := local_charge hm he ha hc hx hy i
  have := abs_le.mp h₃
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hs with e | e <;>
    simp only [e, one_mul, neg_one_mul] at h ⊢ <;> omega

/-- For two small marks at one nonzero site under the scale estimates
with `m ≥ 1000`, suppose the product of the first sign and the determinant
of the first ray with the offset difference is positive. The first pair
passes the axis test with bound `(scale m)^775`. -/
theorem outward (hx : a.x ≠ (0, 0)) (hy : a.x = c.x)
    (h : 0 < a.p.sign * det a.p.ray (c.p.offset - a.p.offset)) :
    Faces m (scale m ^ 775) (bar m a) c := by
  have hs := ha.2.2.2.2.2
  apply faces_out _ hs
  intro i
  obtain ⟨h₁, h₂, h₃⟩ := local_charge hm he ha hc hx hy i
  have := abs_le.mp h₃
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hs with e | e <;>
    simp only [e, one_mul, neg_one_mul] at h ⊢ <;> omega

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain
