/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Access

/-!
# Chords of a shield cap

Number each cap from right to left, so its hub has index one. Each pair center is a
weighted combination of two hubs. Even if one is in the cap, the contribution from
the distant hub puts the center on the outer side of every secant of the cap.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

/-- Position in a cap, in order of decreasing abscissa. -/
abbrev Pos (n : ℕ) := Fin (depth n + 2)

variable {n : ℕ} {t : Coeff n} {u v : Fin n} {i j k : Pos n} {p : Vertex n}

/-- Reorder the hull vertices by exchanging the hub and its right neighbor. -/
def cap (u : Fin n) (i : Pos n) : Hull n := (u, Equiv.swap 0 1 i)

/-- The corresponding vertex of the full instance. -/
def tip (u : Fin n) (i : Pos n) : Vertex n := .inl (cap u i)

/-- A vertex belonging to the cap of `u`. -/
def InCap (u : Fin n) (p : Vertex n) := ∃ i, p = tip u i

/-- The hub is in position one. -/
@[simp] theorem cap_one (u : Fin n) : cap u 1 = hub u := by
  rw [cap, Equiv.swap_apply_right]
  rfl

/-- The cap coordinates are one unit apart before the common dilation. -/
theorem cap_base (u : Fin n) (i : Pos n) : baseX (cap u i) = baseX (hub u) + 1 - i.val := by
  by_cases hz : i = 0
  · subst i
    rw [cap, Equiv.swap_apply_left]
    simp [baseX, hub]
  by_cases ho : i = 1
  · subst i; simp
  rw [cap, Equiv.swap_apply_of_ne_of_ne hz ho]
  have hz' : i.val ≠ 0 := fun h => hz (Fin.ext h)
  have ho' : i.val ≠ 1 := fun h => ho (Fin.ext h)
  simp only [baseX, hub, ho', ↓reduceIte, Nat.zero_ne_one]
  omega

/-- Each hull point belongs to its own cap. -/
theorem in_cap (a : Hull n) : InCap a.1 (.inl a) := by
  exact ⟨Equiv.swap 0 1 a.2, by simp [tip, cap]⟩

/-- Two cap vertices are equal exactly when their groups and positions agree. -/
@[simp] theorem tip_eq : tip u i = tip v j ↔ u = v ∧ i = j := by
  simp [tip, cap]

private def gap (u : Fin n) (i j : Pos n) (a : Hull n) :=
  (baseX a - baseX (cap u i)) * (baseX a - baseX (cap u j))

private theorem near (u : Fin n) (i j : Pos n) (a : Hull n) :
    -((depth n : ℤ) + 2)^2 ≤ gap u i j a := by
  rw [gap,cap_base,cap_base]
  have hh : -((depth n : ℤ) + 2) ≤ (i.val : ℤ) - j.val ∧
      (i.val : ℤ) - j.val ≤ (depth n : ℤ) + 2 := by omega
  have h := mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)
  nlinarith [sq_nonneg (2 * (baseX a - baseX (hub u) - 1) + i.val + j.val)]

private theorem far (i j : Pos n) {a : Hull n} (h : a.1 ≠ u) :
    4 * ((depth n : ℤ) + 2)^2 < gap u i j a := by
  have large : 5 * (depth n + 2) < stride n := by unfold stride; nlinarith
  obtain ⟨k,hk⟩ := in_cap a
  have ha : a = cap a.1 k := Sum.inl.inj hk
  have shift : baseX a = baseX (hub a.1) + 1 - k.val :=
    (congrArg baseX ha).trans (cap_base _ _)
  have base (v : Fin n) : baseX (hub v) = (stride n : ℤ) * (v.val + 1 : ℤ) := by
    simp [baseX, hub]
  have sep (v w : Fin n) (lt : v < w) :
      baseX (hub v) + 5 * (depth n + 2 : ℤ) < baseX (hub w) := by
    have hs : (stride n : ℤ) * (v.val + 1 : ℤ) ≤ (stride n : ℤ) * w.val :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (show v.val + 1 ≤ w.val from lt))
        (by positivity)
    rw [base, base, mul_add _ (w.val : ℤ), mul_one]
    omega
  rw [gap, cap_base, cap_base, shift]
  rcases lt_or_gt_of_ne h with hl | hl
  · have hs := sep _ _ hl
    have h₁ : baseX (hub a.1) + 1 - k.val - (baseX (hub u) + 1 - i.val) <
        -(2 * (depth n + 2 : ℤ)) := by omega
    have h₂ : baseX (hub a.1) + 1 - k.val - (baseX (hub u) + 1 - j.val) <
        -(2 * (depth n + 2 : ℤ)) := by omega
    nlinarith
  · have hs := sep _ _ hl
    have h₁ : 2 * (depth n + 2 : ℤ) <
        baseX (hub a.1) + 1 - k.val - (baseX (hub u) + 1 - i.val) := by omega
    have h₂ : 2 * (depth n + 2 : ℤ) <
        baseX (hub a.1) + 1 - k.val - (baseX (hub u) + 1 - j.val) := by omega
    nlinarith

private theorem weighted (t : Coeff n) (u : Fin n) (i j : Pos n) (e : Slot n) :
    0 < (↑(3 * scale n - num t e : ℕ) : ℤ) * gap u i j (hub e.lo) +
      num t e * gap u i j (hub e.hi) := by
  let z : ℤ := scale n
  let d := ((depth n : ℤ) + 2)^2
  have hz : 0 < z := by unfold z; exact_mod_cast scale_pos n
  have hd : 0 < d := by unfold d; positivity
  have w := num_bounds t e
  have he : z ≤ (num t e : ℤ) ∧ (num t e : ℤ) ≤ 2 * z := by unfold z; omega
  have hf : z ≤ (↑(3 * scale n - num t e : ℕ) : ℤ) ∧
      (↑(3 * scale n - num t e : ℕ) : ℤ) ≤ 2 * z := by unfold z; omega
  have low (p : Hull n) (a : ℤ) (h : z ≤ a ∧ a ≤ 2 * z) : -d * (2*z) ≤ a * gap u i j p := by
    linarith [mul_le_mul_of_nonneg_left (near u i j p) (hz.le.trans h.1),
      mul_le_mul_of_nonneg_left h.2 hd.le, show d = ((depth n : ℤ) + 2)^2 from rfl]
  have high (p : Hull n) (hp : p.1 ≠ u) (a : ℤ) (h : z ≤ a ∧ a ≤ 2 * z) :
      4 * d * z < a * gap u i j p := by
    rw [mul_comm a]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (far i j hp) h.1 (by positivity) (hz.trans_le h.1)
  have hh : (hub e.lo).1 ≠ u ∨ (hub e.hi).1 ≠ u :=
    or_iff_not_imp_left.mpr fun h h' => e.lt.ne ((not_not.mp h).trans h'.symm)
  rcases hh with hl | hr
  · linarith only [high _ hl _ hf,low (hub e.hi) _ he,mul_pos hd hz]
  · linarith only [high _ hr _ he,low (hub e.lo) _ hf,mul_pos hd hz]

private theorem hull_formula (t : Coeff n) (u : Fin n) (i j : Pos n) (a : Hull n) :
    area (macroPt t (.inl (cap u i))) (macroPt t (.inl (cap u j))) (macroPt t (.inl a)) =
      (↑(3 * scale n : ℕ) : ℤ)^2 * ((i.val : ℤ) - j.val) * gap u i j a := by
  simp only [macroPt, area, Prod.smul_mk, smul_eq_mul, parabola, gap, cap_base]
  ring

/-- Every vertex outside a cap lies strictly to the right of each directed chord in
increasing cap order. -/
theorem cap_outside (t : Coeff n) (h : i < j) (hp : ¬ InCap u p) :
    area (site t (tip u i)) (site t (tip u j)) (site t p) < 0 := by
  have hs := scale_pos n
  have hi : (i.val : ℤ) - j.val < 0 := sub_neg.mpr (Int.ofNat_lt.mpr h)
  apply area_neg
  simp only [tip, mark]
  rcases p with a | ⟨e,r,k⟩
  · have ne : a.1 ≠ u := fun h => hp (h ▸ in_cap a)
    rw [hull_formula]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hi)
      (lt_trans (by positivity) (far i j ne))
  · have w := weighted t u i j e
    have hl := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (show (0 : ℤ) < (↑(3 * scale n : ℕ) : ℤ) by positivity) hi) w
    have hb : num t e ≤ 3 * scale n := (num_bounds t e).2.trans (by omega)
    convert hl using 1
    simp only [macroPt, area, Prod.smul_mk, smul_eq_mul, parabola, gap, cap_base,
      Prod.fst_add, Prod.snd_add, Int.natCast_sub hb]
    ring

/-- A third cap vertex is on the positive side of a directed chord precisely when it
is strictly between the endpoints in increasing cap order. -/
theorem cap_between (t : Coeff n) (u : Fin n) (h : i < j) (k : Pos n) :
    0 < area (site t (tip u i)) (site t (tip u j)) (site t (tip u k)) ↔ i < k ∧ k < j := by
  have hu := unit_pos n
  have hs := scale_pos n
  have h₀ : (i.val : ℤ) - j.val < 0 := sub_neg.mpr (Int.ofNat_lt.mpr h)
  have eq : area (site t (tip u i)) (site t (tip u j)) (site t (tip u k)) = unit n ^ 12 *
      area (macroPt t (.inl (cap u i))) (macroPt t (.inl (cap u j)))
        (macroPt t (.inl (cap u k))) := by
    simp only [tip, area, mark, shift, site, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have neg : (↑(3 * scale n : ℕ) : ℤ)^2 * ((i.val : ℤ) - j.val) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) h₀
  rw [eq, hull_formula, mul_pos_iff_of_pos_left (by positivity), mul_pos_iff,
    or_iff_right (fun h => neg.not_ge h.1.le), and_iff_right neg, gap,
    cap_base, cap_base, cap_base, mul_neg_iff]
  change _ ↔ i.val < k.val ∧ k.val < j.val
  omega

/-- A segment from an intermediate cap vertex to an exterior vertex crosses the chord. -/
theorem Model.escape {I : Instance} (M : Model t I) (h : i < k) (h' : k < j)
    (hp : ¬ InCap u p) : Crosses (pts I) (M.idx (tip u i)) (M.idx (tip u j))
      (M.idx (tip u k)) (M.idx p) := by
  simp only [Crosses, M.orient, Cslib.Algorithms.Lean.Geometry.Straddles, Int.cast_pos,
    Int.cast_lt_zero]
  refine ⟨.inr ⟨?_,?_⟩,.inl ⟨(cap_between t u (h.trans h') k).mpr ⟨h,h'⟩,
    cap_outside t (h.trans h') hp⟩⟩
  · rw [cycle]; exact cap_outside t h hp
  · rw [cycle, reverse]; exact neg_pos.mpr (cap_outside t h' hp)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
