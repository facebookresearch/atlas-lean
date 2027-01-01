/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Grid
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An assignment gives a triangulation of the grid

`feasible_of_assignment`: an assignment of the rows that satisfies every column gives a
triangulation by allowed edges.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

/-! ### Triangles with natural coordinates -/

private theorem weighted_mem {w₁ w₂ w₃ d : ℤ} {p q r y lo hi : ℕ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂)
    (h₃ : 0 ≤ w₃) (hs : w₁ + w₂ + w₃ = d) (hd : 0 < d) (e : d * y = w₁ * p + w₂ * q + w₃ * r)
    (hp : lo ≤ p ∧ p ≤ hi) (hq : lo ≤ q ∧ q ≤ hi) (hr : lo ≤ r ∧ r ≤ hi) : lo ≤ y ∧ y ≤ hi := by
  have mono {w : ℤ} {a b : ℕ} (hw : 0 ≤ w) (hab : a ≤ b) : w * a ≤ w * b :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hw
  have h4 : d * lo ≤ d * y := by
    rw [e, ← hs]
    linarith [mono h₁ hp.1, mono h₂ hq.1, mono h₃ hr.1]
  have h5 : d * y ≤ d * hi := by
    rw [e, ← hs]
    linarith [mono h₁ hp.2, mono h₂ hq.2, mono h₃ hr.2]
  exact ⟨by exact_mod_cast le_of_mul_le_mul_left h4 hd,
    by exact_mod_cast le_of_mul_le_mul_left h5 hd⟩

-- A point of a closed counterclockwise triangle lies in every box that contains the triangle.
private theorem mem_box_of_mem_triangle {a b c z lo hi : Pt} (h : 0 < area a b c)
    (h1 : 0 ≤ area a b z) (h2 : 0 ≤ area b c z) (h3 : 0 ≤ area c a z)
    (ha : (lo.1 ≤ a.1 ∧ a.1 ≤ hi.1) ∧ lo.2 ≤ a.2 ∧ a.2 ≤ hi.2)
    (hb : (lo.1 ≤ b.1 ∧ b.1 ≤ hi.1) ∧ lo.2 ≤ b.2 ∧ b.2 ≤ hi.2)
    (hc : (lo.1 ≤ c.1 ∧ c.1 ≤ hi.1) ∧ lo.2 ≤ c.2 ∧ c.2 ≤ hi.2) :
    (lo.1 ≤ z.1 ∧ z.1 ≤ hi.1) ∧ lo.2 ≤ z.2 ∧ z.2 ≤ hi.2 := by
  have hs : area b c z + area c a z + area a b z = area a b c := by unfold area; ring
  exact ⟨weighted_mem h2 h3 h1 hs h (by unfold area; ring) ha.1 hb.1 hc.1,
    weighted_mem h2 h3 h1 hs h (by unfold area; ring) ha.2 hb.2 hc.2⟩

-- A triangle that passes the emptiness check contains no vertex of the pattern except its
-- corners.
private theorem area_neg_of_empty {u v w z : Node} {i j : ℕ}
    (hu : u.1 ≤ 1 ∧ u.2.1 ≤ 1) (hv : v.1 ≤ 1 ∧ v.2.1 ≤ 1) (hw : w.1 ≤ 1 ∧ w.2.1 ≤ 1)
    (hu8 : u.2.2 < 8) (hv8 : v.2.2 < 8) (hw8 : w.2.2 < 8) (hz8 : z.2.2 < 8)
    (h : 0 < area (pos (shift i j u)) (pos (shift i j v)) (pos (shift i j w)))
    (he : emptyTriangle u v w = true)
    (h1 : 0 ≤ area (pos (shift i j u)) (pos (shift i j v)) (pos z))
    (h2 : 0 ≤ area (pos (shift i j u)) (pos z) (pos (shift i j w)))
    (hzu : z ≠ shift i j u) (hzv : z ≠ shift i j v) (hzw : z ≠ shift i j w) :
    area (pos (shift i j v)) (pos (shift i j w)) (pos z) < 0 := by
  by_contra hcon
  rw [not_lt] at hcon
  have h3 : 0 ≤ area (pos (shift i j w)) (pos (shift i j u)) (pos z) := by
    rw [← area_rotate]; exact h2
  have box {q : Node} (hq : q.1 ≤ 1 ∧ q.2.1 ≤ 1) :
      ((8 * i, 8 * j) : Pt).1 ≤ (pos (shift i j q)).1 ∧
        (pos (shift i j q)).1 ≤ ((8 * i + 14, 8 * j + 14) : Pt).1 ∧
      ((8 * i, 8 * j) : Pt).2 ≤ (pos (shift i j q)).2 ∧
        (pos (shift i j q)).2 ≤ ((8 * i + 14, 8 * j + 14) : Pt).2 := by
    have := offX_le q.2.2
    have := offY_le q.2.2
    simp only [pos, shift]
    omega
  have hz := mem_box_of_mem_triangle (lo := (8 * i, 8 * j)) (hi := (8 * i + 14, 8 * j + 14)) h h1
    hcon h3 (by have := box hu; tauto) (by have := box hv; tauto) (by have := box hw; tauto)
  have := offX_le z.2.2
  have := offY_le z.2.2
  simp only [pos] at hz
  have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp he (z.1 + 1 - i)
    (List.mem_range.mpr (by omega))) (z.2.1 + 1 - j) (List.mem_range.mpr (by omega))) z.2.2
      (List.mem_range.mpr hz8)
  have hi : z.1 + 1 = i + (z.1 + 1 - i) := by omega
  have hj : z.2.1 + 1 = j + (z.2.1 + 1 - j) := by omega
  have norm (p q : Node) : left (pos (shift 1 1 p)) (pos (shift 1 1 q))
      (pos (z.1 + 1 - i, z.2.1 + 1 - j, z.2.2)) =
        left (pos (shift i j p)) (pos (shift i j q)) (pos z) := by
    have e1 : z = shift z.1 z.2.1 (0, 0, z.2.2) := by simp [shift]
    have e2 : (z.1 + 1 - i, z.2.1 + 1 - j, z.2.2) =
        shift (z.1 + 1 - i) (z.2.1 + 1 - j) (0, 0, z.2.2) := by simp [shift]
    rw [e2]
    conv_rhs => rw [e1]
    exact (left_shift hi hj p q (0, 0, z.2.2)).symm
  have off (p q : Node) (hpq : 0 ≤ area (pos (shift i j p)) (pos (shift i j q)) (pos z)) :
      left (pos (shift 1 1 q)) (pos (shift 1 1 p)) (pos (z.1 + 1 - i, z.2.1 + 1 - j, z.2.2)) =
        false := by
    rw [norm, Bool.eq_false_iff, Ne, left_iff, area_swap]
    omega
  have ne (q : Node) (hq8 : q.2.2 < 8) (hq : z ≠ shift i j q) :
      decide (pos (z.1 + 1 - i, z.2.1 + 1 - j, z.2.2) = pos (shift 1 1 q)) = false := by
    rw [decide_eq_false_iff_not]
    intro e
    have := pos_injective (u := (z.1 + 1 - i, z.2.1 + 1 - j, z.2.2)) hz8
      (show (shift 1 1 q).2.2 < 8 from hq8) e
    refine hq ?_
    simp only [shift, Prod.ext_iff] at this ⊢
    omega
  simp only [off u v h1, off v w hcon, off w u h3, ne u hu8 hzu, ne v hv8 hzv, ne w hw8 hzw,
    Bool.or_self, Bool.false_eq_true] at check

/-! ### Fans -/

-- `l`, translated, consists of edges for `E`, and the segment from `u` to `z` meets every edge for
-- `E` other than itself only in common endpoints.
private structure Clear (E : Node → Node → Prop) (l : List Link) (i j : ℕ) (u z : Node) : Prop where
  edge : ∀ v w, joined l v w = true → E (shift i j v) (shift i j w)
  bound : ∀ v w, joined l v w = true → (v.1 ≤ 1 ∧ v.2.1 ≤ 1 ∧ v.2.2 < 8)
  symm : ∀ v w, E v w → E w v
  ne : z ≠ shift i j u
  lt : z.2.2 < 8
  meets : ∀ v w, E v w → (v, w) ≠ (shift i j u, z) → (v, w) ≠ (z, shift i j u) →
    MeetsAtEnds (pos (shift i j u)) (pos z) (pos v) (pos w)

private theorem joined_comm (l : List Link) (u v : Node) : joined l u v = joined l v u :=
  Bool.or_comm _ _

-- Inside one triangle of a fan there is no clear segment except the sides.
private theorem Clear.of_cone {E : Node → Node → Prop} {l : List Link} {i j : ℕ} {u z v w : Node}
    (h : Clear E l i j u z) (h1 : joined l u v = true) (h2 : joined l v w = true)
    (h3 : joined l u w = true) (h4 : left (pos u) (pos v) (pos w) = true)
    (h5 : emptyTriangle u v w = true)
    (h6 : 0 ≤ area (pos (shift i j u)) (pos (shift i j v)) (pos z))
    (h7 : area (pos (shift i j u)) (pos (shift i j w)) (pos z) ≤ 0) :
    z = shift i j v ∨ z = shift i j w := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨bu1, bu2, bu3⟩ := h.bound u v h1
  obtain ⟨bv1, bv2, bv3⟩ := h.bound v w h2
  obtain ⟨bw1, bw2, bw3⟩ := h.bound w u (by rwa [joined_comm])
  have h0 : 0 < area (pos (shift i j u)) (pos (shift i j v)) (pos (shift i j w)) := by
    rw [← left_iff]
    simpa only [pos_shift, left_add] using h4
  have h8 : 0 ≤ area (pos (shift i j u)) (pos z) (pos (shift i j w)) := by
    have : area (pos (shift i j u)) (pos z) (pos (shift i j w)) =
      -area (pos (shift i j u)) (pos (shift i j w)) (pos z) := by unfold area; ring
    omega
  have h9 := area_neg_of_empty ⟨bu1, bu2⟩ ⟨bv1, bv2⟩ ⟨bw1, bw2⟩ bu3 bv3 bw3 h.lt h0 h5 h6 h8 h.ne
    hcon.1 hcon.2
  have hvu : shift i j v ≠ shift i j u := fun e => by
    rw [e] at h0; simp [area] at h0
  have hwu : shift i j w ≠ shift i j u := fun e => by
    rw [e] at h0; simp [area] at h0
  refine false_of_mem_cone h0 h6 h8 h9 (h.meets _ _ (h.edge _ _ h1) ?_ ?_)
    (h.meets _ _ (h.edge _ _ h3) ?_ ?_) (h.meets _ _ (h.edge _ _ h2) ?_ ?_) <;>
    simp only [ne_eq, Prod.mk.injEq, not_and] <;> intro e <;> first
    | exact fun e' => hcon.1 e'.symm
    | exact fun e' => hcon.2 e'.symm
    | exact absurd e h.ne.symm
    | exact absurd e.symm hcon.1

-- A clear segment that points into a fan is an edge.
private theorem Clear.of_fan {E : Node → Node → Prop} {l : List Link} {i j : ℕ} {u z : Node}
    (h : Clear E l i j u z) : ∀ (r : List Node) (v : Node), fan l u (v :: r) = true →
      0 ≤ area (pos (shift i j u)) (pos (shift i j v)) (pos z) →
      (∃ w ∈ r, area (pos (shift i j u)) (pos (shift i j w)) (pos z) ≤ 0) → E (shift i j u) z
  | [], _, _, _, hw => by simp at hw
  | w :: r, v, hf, hv, hw => by
    simp only [fan, Bool.and_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hf
    rcases le_or_gt (area (pos (shift i j u)) (pos (shift i j w)) (pos z)) 0 with hw' | hw'
    · rcases h.of_cone h1 h2 h3 h4 h5 hv hw' with e | e
      · rw [e]; exact h.edge _ _ h1
      · rw [e]; exact h.edge _ _ h3
    · refine h.of_fan r w h6 hw'.le ?_
      obtain ⟨y, hy, hy'⟩ := hw
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hy' (not_le.mpr hw')
      · exact ⟨y, hy, hy'⟩

private theorem fan_suffix {l : List Link} {u w : Node} {r₂ : List Node} :
    ∀ r₁ : List Node, fan l u (r₁ ++ w :: r₂) = true → fan l u (w :: r₂) = true
  | [], h => h
  | [v], h => by
    simp only [List.cons_append, List.nil_append, fan, Bool.and_eq_true] at h
    exact h.2
  | v :: v' :: r, h => by
    simp only [List.cons_append, fan, Bool.and_eq_true] at h
    exact fan_suffix (v' :: r) h.2

-- A clear segment from a vertex with a closed fan is an edge.
private theorem Clear.of_closedFan {E : Node → Node → Prop} {l : List Link} {i j : ℕ} {u z : Node}
    (h : Clear E l i j u z) (hf : closedFan l u = true) : E (shift i j u) z := by
  unfold closedFan at hf
  split at hf
  · exact absurd hf Bool.false_ne_true
  rename_i v r _
  rw [Bool.and_eq_true] at hf
  obtain ⟨hf, hs⟩ := hf
  simp only [surrounds, List.any_eq_true, Bool.and_eq_true] at hs
  obtain ⟨a, ha, b, hb, hab, c, hc, hbc, hca⟩ := hs
  have sh {p q : Node} (hpq : left (pos u) (pos p) (pos q) = true) :
      0 < area (pos (shift i j u)) (pos (shift i j p)) (pos (shift i j q)) := by
    rw [← left_iff]
    simpa only [pos_shift, left_add] using hpq
  let f (w : Node) : ℤ := area (pos (shift i j u)) (pos (shift i j w)) (pos z)
  have id : area (pos (shift i j u)) (pos (shift i j b)) (pos (shift i j c)) * f a +
      area (pos (shift i j u)) (pos (shift i j c)) (pos (shift i j a)) * f b +
      area (pos (shift i j u)) (pos (shift i j a)) (pos (shift i j b)) * f c = 0 := by
    simp only [f, area]; ring
  have neg : ∃ w ∈ v :: r, f w ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos (sh hbc) (hcon a ha)
    have := mul_pos (sh hca) (hcon b hb)
    have := mul_pos (sh hab) (hcon c hc)
    omega
  have nonneg : ∃ w ∈ v :: r, 0 ≤ f w := by
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_pos_of_neg (sh hbc) (hcon a ha)
    have := mul_neg_of_pos_of_neg (sh hca) (hcon b hb)
    have := mul_neg_of_pos_of_neg (sh hab) (hcon c hc)
    omega
  rcases le_or_gt 0 (f v) with hv | hv
  · obtain ⟨w, hw, hw'⟩ := neg
    refine h.of_fan _ v hf hv ⟨w, ?_, hw'⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · simp
    · exact List.mem_append_left _ hw
  · obtain ⟨w, hw, hw'⟩ := nonneg
    rcases List.mem_cons.mp hw with rfl | hw
    · exact absurd hw' (not_le.mpr hv)
    obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hw
    refine h.of_fan (r₂ ++ [v]) w (fan_suffix (v :: r₁) ?_) hw' ⟨v, by simp, hv.le⟩
    simpa using hf

/-! ### The used edges -/

section Used

variable (K R : ℕ) (x : ℕ → Bool) (c : ℕ → ℕ → Bool)

-- The edge `e` is used at the lattice point `(i, j)` when row `j` has the value `x j` and the
-- port below cell `(i, j)` has the value `c i j`.
private def Present (e : Part × Link) (i j : ℕ) : Prop :=
  e.1.column.Holds K i ∧ e.1.row.Holds R j ∧ used (x j) (c i j) (c i (j + 1)) e = true

-- The used edges, each in one direction.
private def Used (u v : Node) : Prop :=
  ∃ e ∈ parts, ∃ i j, Present K R x c e i j ∧ (u, v) = shiftLink i j e.2

-- The used edges in both directions.
private def UsedBoth (u v : Node) : Prop := Used K R x c u v ∨ Used K R x c v u

variable {K R x c}

private theorem UsedBoth.symm {u v : Node} (h : UsedBoth K R x c u v) : UsedBoth K R x c v u :=
  Or.symm h

private theorem used_literal : (parts.all fun e => [false, true].all fun h =>
    [false, true].all fun s => [false, true].all fun n => !used h s n e || match e.1 with
      | .literal a b => h == a && s == b && n == b
      | _ => true) = true := by decide +kernel

-- Used edges are allowed.
private theorem Used.allowed {lit : ℕ → ℕ → Bool → Prop} (h0 : ∀ i < K, c i 0 = false)
    (h1 : ∀ i < K, c i R = true)
    (h2 : ∀ i < K, ∀ j < R, c i j = c i (j + 1) → lit i j (x j) ∧ c i j = decide (j % 2 = 1))
    {u v : Node} (h : Used K R x c u v) : Allowed K R lit u v := by
  obtain ⟨⟨p, l⟩, he, i, j, ⟨hc, hr, hu⟩, heq⟩ := h
  refine ⟨(p, l), he, i, j, ⟨hc, hr, ?_⟩, heq⟩
  have mem (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  have lt := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp used_literal _ he) _ (mem (x j))) _ (mem (c i j))) _ (mem (c i (j + 1)))
  rw [hu, Bool.not_true, Bool.false_or] at lt
  cases p with
  | along b =>
    have hb : c i j = b := by simpa [used] using hu
    have hi : i < K := hc
    exact ⟨fun e => by rw [← hb, e]; exact h0 i hi, fun e => by rw [← hb, e]; exact h1 i hi⟩
  | literal a b =>
    simp only [Bool.and_eq_true, beq_iff_eq] at lt
    obtain ⟨⟨h3, h4⟩, h5⟩ := lt
    have := h2 i hc j hr (h4.trans h5.symm)
    rw [h3, h4] at this
    exact this
  | _ => trivial

private theorem not_valueClash {a b : ℕ} {e e' : Part × Link} (h : valueClash a b e e' = true)
    {h₁ s₁ n₁ h₂ s₂ n₂ : Bool} (hu : used h₁ s₁ n₁ e = true) (hu' : used h₂ s₂ n₂ e' = true)
    (h1 : b = 1 → h₁ = h₂) (h2 : a = 1 → (b = 2 → n₁ = s₂) ∧ (b = 0 → s₁ = n₂) ∧
      (b = 1 → s₁ = s₂ ∧ n₁ = n₂)) : False := by
  have mem (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ (mem h₁)) _ (mem s₁))
    _ (mem n₁)
  rw [hu, Bool.not_true, Bool.false_or] at this
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp this _ (mem h₂)) _
    (mem s₂)) _ (mem n₂)
  rw [hu', Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff] at this
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.and_eq_false_iff] at this
  rcases this with ⟨hb, hh⟩ | ⟨ha, hr⟩
  · simp [h1 hb] at hh
  · obtain ⟨k1, k2, k3⟩ := h2 ha
    rcases hr with (⟨hb, hh⟩ | ⟨hb, hh⟩) | ⟨hb, hh⟩
    · simp [k1 hb] at hh
    · simp [k2 hb] at hh
    · simp [k3 hb] at hh

-- Two used edges are apart or equal.
private theorem Present.apart {e e' : Part × Link} (he : e ∈ parts) (he' : e' ∈ parts)
    {i j i' j' : ℕ} (hK : 0 < K) (hR : 0 < R) (h : Present K R x c e i j)
    (h' : Present K R x c e' i' j') : linksApart (shiftLink i j e.2) (shiftLink i' j' e'.2) = true ∨
      sameLink (shiftLink i j e.2) (shiftLink i' j' e'.2) = true := by
  obtain ⟨⟨b1, b2, -⟩, b3, b4, -⟩ := parts_bound e he
  obtain ⟨⟨b1', b2', -⟩, b3', b4', -⟩ := parts_bound e' he'
  by_cases near : i' < i + 2 ∧ i < i' + 2 ∧ j' < j + 2 ∧ j < j' + 2
  swap
  · exact Or.inl (linksApart_of_far ⟨⟨b1, b2⟩, b3, b4⟩ ⟨⟨b1', b2'⟩, b3', b4'⟩ (by omega))
  have hi : i' + 1 = i + (i' + 1 - i) := by omega
  have hj : j' + 1 = j + (j' + 1 - j) := by omega
  have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp usedApart_eq e he) e' he') (i' + 1 - i) (List.mem_range.mpr (by omega)))
      (j' + 1 - j) (List.mem_range.mpr (by omega))
  rw [linksApart_shift hi hj]
  simp only [Bool.or_eq_true] at check
  rcases check with (((h1 | h1) | h1) | h1) | h1
  · exact Or.inl h1
  · right
    simp only [sameLink, Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
    refine h1.imp (fun h1 => ?_) (fun h1 => ?_) <;>
      (simp only [shiftLink, shift, Prod.ext_iff] at h1 ⊢; omega)
  · exact (Zone.false_of_clash h1 h.1 h'.1 hi hK).elim
  · exact (Zone.false_of_clash h1 h.2.1 h'.2.1 hj hR).elim
  · refine (not_valueClash h1 h.2.2 h'.2.2 (fun hb => ?_) (fun ha => ⟨fun hb => ?_, fun hb => ?_,
      fun hb => ⟨?_, ?_⟩⟩)).elim
    · rw [show j' = j by omega]
    · rw [show j' = j + 1 by omega, show i' = i by omega]
    · rw [show j = j' + 1 by omega, show i' = i by omega]
    · rw [show j' = j by omega, show i' = i by omega]
    · rw [show j' = j by omega, show i' = i by omega]

-- Two different used edges meet only in common endpoints.
private theorem UsedBoth.meets (hK : 0 < K) (hR : 0 < R) {u v u' v' : Node}
    (h : UsedBoth K R x c u v) (h' : UsedBoth K R x c u' v') (hne : (u', v') ≠ (u, v))
    (hne' : (u', v') ≠ (v, u)) : MeetsAtEnds (pos u) (pos v) (pos u') (pos v') := by
  have key {u v u' v' : Node} (h : Used K R x c u v) (h' : Used K R x c u' v')
      (hne : (u', v') ≠ (u, v)) (hne' : (u', v') ≠ (v, u)) :
      MeetsAtEnds (pos u) (pos v) (pos u') (pos v') := by
    obtain ⟨e, he, i, j, hp, heq⟩ := h
    obtain ⟨e', he', i', j', hp', heq'⟩ := h'
    have := hp.apart he he' hK hR hp'
    rw [← heq, ← heq'] at this
    rcases this with h | h
    · exact meetsAtEnds_of_apart h
    · simp only [sameLink, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact absurd h.symm hne
      · refine absurd ?_ hne'
        rw [Prod.ext_iff] at h ⊢
        exact ⟨h.2.symm, h.1.symm⟩
  have flip {a b a' b' : Node} (h : (a, b) ≠ (a', b')) : (b, a) ≠ (b', a') := fun e => h (by
    simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)
  rcases h with h | h <;> rcases h' with h' | h'
  · exact key h h' hne hne'
  · exact (key h h' (flip hne') (flip hne)).symm.swap.symm
  · exact (key h h' hne' hne).swap
  · exact (key h h' (flip hne) (flip hne')).swap.symm.swap.symm

/-! ### The used edges around a vertex -/

-- The region `r` lies at the lattice point `(i, j)` and its ports have the given values.
private def Region.At (K R : ℕ) (x : ℕ → Bool) (c : ℕ → ℕ → Bool) (i j : ℕ) : Region → Prop
  | .cell h s n => i < K ∧ j < R ∧ x j = h ∧ c i j = s ∧ c i (j + 1) = n
  | .west h => i = 0 ∧ j < R ∧ x j = h
  | .east h => i = K ∧ j < R ∧ x j = h
  | .south s => i < K ∧ j = 0 ∧ c i j = s
  | .north s => i < K ∧ j = R ∧ c i j = s
  | .corner r t => i = (if r then K else 0) ∧ j = if t then R else 0

private theorem used_pick {p : Part → Bool} {i j a b : ℕ}
    (hp : ∀ q l, p q = true → Present K R x c (q, l) (i + a) (j + b)) :
    ∀ e ∈ pick p a b, Used K R x c (shift i j e.1) (shift i j e.2) := by
  intro e he
  simp only [pick, List.mem_map, List.mem_filter] at he
  obtain ⟨⟨q, l⟩, ⟨hq, hpq⟩, rfl⟩ := he
  refine ⟨(q, l), hq, i + a, j + b, hp q l hpq, ?_⟩
  simp only [shiftLink, shift, Nat.add_assoc, Nat.add_comm i a, Nat.add_comm j b]

private theorem chords_parts : ([false, true].all fun h => [false, true].all fun s =>
    [false, true].all fun n => (chords h s n).all fun e => parts.any fun p =>
      decide (p.2 = chord e) && used h s n p && decide (p.1.column = .below) &&
        decide (p.1.row = .below)) = true := by decide +kernel

private theorem used_chords {h s n : Bool} {i j : ℕ} (hr : Region.At K R x c i j (.cell h s n)) :
    ∀ e ∈ (chords h s n).map chord, Used K R x c (shift i j e.1) (shift i j e.2) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  obtain ⟨hi, hj, rfl, rfl, rfl⟩ := hr
  have mem (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    chords_parts _ (mem (x j))) _ (mem (c i j))) _ (mem (c i (j + 1)))) e' he'
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨p, hp, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨p, hp, i, j, ⟨by rw [h3]; exact hi, by rw [h4]; exact hj, h2⟩, by rw [h1]; rfl⟩

-- All edges listed for a region are used.
private theorem Region.At.used (hK : 0 < K) (hR : 0 < R) {r : Region} {i j : ℕ}
    (hr : Region.At K R x c i j r) :
    ∀ e ∈ r.edges, Used K R x c (shift i j e.1) (shift i j e.2) := by
  cases r with
  | cell h s n =>
    have hch := used_chords hr
    obtain ⟨hi, hj, h1, h2, h3⟩ := hr
    simp only [Region.edges, List.mem_append]
    rintro e ((((he | he) | he) | he) | he)
    · refine used_pick (fun q l hq => ?_) e he
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
      rcases hq with (rfl | rfl) | rfl <;>
        exact ⟨by simp only [Part.column, Zone.Holds]; omega,
          by simp only [Part.row, Zone.Holds]; omega, by simp [ConstrainedTriangulation.used, *]⟩
    · refine used_pick (fun q l hq => ?_) e he
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
      rcases hq with rfl | rfl <;>
        exact ⟨by simp only [Part.column, Zone.Holds]; omega,
          by simp only [Part.row, Zone.Holds]; omega, by simp [ConstrainedTriangulation.used, *]⟩
    · refine used_pick (fun q l hq => ?_) e he
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
      rcases hq with rfl | rfl <;>
        exact ⟨by simp only [Part.column, Zone.Holds]; omega,
          by simp only [Part.row, Zone.Holds]; omega, by simp [ConstrainedTriangulation.used, *]⟩
    · refine used_pick (fun q l hq => ?_) e he
      simp only [decide_eq_true_eq] at hq
      subst hq
      exact ⟨by simp only [Part.column, Zone.Holds]; omega,
        by simp only [Part.row, Zone.Holds]; omega, by simp [ConstrainedTriangulation.used]⟩
    · exact hch e he
  | corner r t =>
    obtain ⟨hi, hj⟩ := hr
    simp only [Region.edges]
    refine used_pick (fun q l hq => ?_)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with rfl | rfl <;> cases r <;> cases t <;>
      exact ⟨by simp_all [Part.column, Zone.Holds], by simp_all [Part.row, Zone.Holds],
        by simp [ConstrainedTriangulation.used]⟩
  | _ =>
    obtain ⟨hi, hj, h1⟩ := hr
    simp only [Region.edges, List.mem_append]
    rintro e (he | he) <;> refine used_pick (fun q l hq => ?_) e he <;>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
    · rcases hq with (rfl | rfl) | rfl <;>
        exact ⟨by simp only [Part.column, Zone.Holds]; omega,
          by simp only [Part.row, Zone.Holds]; omega, by simp [ConstrainedTriangulation.used, h1]⟩
    · subst hq
      exact ⟨by simp only [Part.column, Zone.Holds]; omega,
        by simp only [Part.row, Zone.Holds]; omega, by simp [ConstrainedTriangulation.used]⟩

private theorem mem_regions (r : Region) : r ∈ regions := by
  cases r with
  | cell h s n => cases h <;> cases s <;> cases n <;> simp [regions]
  | corner r t => cases r <;> cases t <;> simp [regions]
  | _ h => cases h <;> simp [regions]

private theorem regions_bound : (regions.all fun r => r.edges.all fun e =>
    decide (e.1.1 ≤ 1 ∧ e.1.2.1 ≤ 1 ∧ e.1.2.2 < 8) &&
      decide (e.2.1 ≤ 1 ∧ e.2.2.1 ≤ 1 ∧ e.2.2.2 < 8))
      = true := by decide +kernel

-- `z` is a vertex of the grid, and the segment from `u` to `z` meets every used edge except itself
-- only in common endpoints.
private def Free (K R : ℕ) (x : ℕ → Bool) (c : ℕ → ℕ → Bool) (u z : Node) : Prop :=
  InGrid K R z ∧ z ≠ u ∧ ∀ v w, UsedBoth K R x c v w → (v, w) ≠ (u, z) → (v, w) ≠ (z, u) →
    MeetsAtEnds (pos u) (pos z) (pos v) (pos w)

private theorem Free.clear (hK : 0 < K) (hR : 0 < R) {r : Region} {i j : ℕ}
    (hr : Region.At K R x c i j r) {u z : Node} (h : Free K R x c (shift i j u) z) :
    Clear (UsedBoth K R x c) r.edges i j u z where
  edge v w hvw := by
    simp only [joined, Bool.or_eq_true, decide_eq_true_eq] at hvw
    exact hvw.imp (hr.used hK hR _) (hr.used hK hR _)
  bound v w hvw := by
    simp only [joined, Bool.or_eq_true, decide_eq_true_eq] at hvw
    have := List.all_eq_true.mp regions_bound r (mem_regions r)
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases hvw with hvw | hvw
    · exact (this _ hvw).1
    · exact (this _ hvw).2
  symm v w := UsedBoth.symm
  ne := h.2.1
  lt := h.1.2.2
  meets := h.2.2

-- A free segment from a vertex inside a region is used.
private theorem Free.used_of_inside (hK : 0 < K) (hR : 0 < R) {r : Region} {i j : ℕ}
    (hr : Region.At K R x c i j r) {u z p : Node} (hp : p ∈ r.inside) (hu : u = shift i j p)
    (h : Free K R x c u z) : UsedBoth K R x c u z := by
  subst hu
  have := List.all_eq_true.mp fans_eq r (mem_regions r)
  rw [Bool.and_eq_true] at this
  exact (h.clear hK hR hr).of_closedFan (List.all_eq_true.mp this.1 p hp)

-- A free segment that points into the fan of a border vertex of a region is used.
private theorem Free.used_of_border (hK : 0 < K) (hR : 0 < R) {r : Region} {i j : ℕ}
    (hr : Region.At K R x c i j r) {u z p v w : Node} {l : List Node} (hp : (p, v :: l) ∈ r.border)
    (hw : w ∈ l) (hu : u = shift i j p) (h : Free K R x c u z)
    (h1 : 0 ≤ area (pos u) (pos (shift i j v)) (pos z))
    (h2 : area (pos u) (pos (shift i j w)) (pos z) ≤ 0) : UsedBoth K R x c u z := by
  subst hu
  have := List.all_eq_true.mp fans_eq r (mem_regions r)
  rw [Bool.and_eq_true] at this
  exact (h.clear hK hR hr).of_fan l v (List.all_eq_true.mp this.2 _ hp) h1 ⟨w, hw, h2⟩

-- `used_of_border` with the directions to the first and last neighbor.
private theorem Free.used_of_border' (hK : 0 < K) (hR : 0 < R) {r : Region} {i j : ℕ}
    (hr : Region.At K R x c i j r) {u z p v w : Node} {l : List Node} {dx dy ex ey : ℤ}
    (hp : (p, v :: l) ∈ r.border) (hw : w ∈ l) (hu : u = shift i j p)
    (hv' : ((pos (shift i j v)).1 : ℤ) = (pos u).1 + dx ∧
      ((pos (shift i j v)).2 : ℤ) = (pos u).2 + dy)
    (hw' : ((pos (shift i j w)).1 : ℤ) = (pos u).1 + ex ∧
      ((pos (shift i j w)).2 : ℤ) = (pos u).2 + ey)
    (hs : 0 ≤ dx * (((pos z).2 : ℤ) - (pos u).2) - dy * (((pos z).1 : ℤ) - (pos u).1) ∧
      ex * (((pos z).2 : ℤ) - (pos u).2) - ey * (((pos z).1 : ℤ) - (pos u).1) ≤ 0)
    (h : Free K R x c u z) : UsedBoth K R x c u z := by
  refine h.used_of_border hK hR hr hp hw hu ?_ ?_
  · refine hs.1.trans_eq ?_
    unfold area; rw [hv'.1, hv'.2]; ring
  · refine Eq.trans_le ?_ hs.2
    unfold area; rw [hw'.1, hw'.2]; ring

private theorem off_bounds (p : ℕ) : 3 ≤ offX p + offY p ∧ offX p + offY p ≤ 9 ∧
    offX p ≤ offY p + 3 ∧ offY p ≤ offX p + 3 := by
  unfold offX offY; split <;> simp

private theorem off_values : (offX 0 = 6 ∧ offX 1 = 4 ∧ offX 2 = 3 ∧ offX 3 = 2 ∧ offX 4 = 0 ∧
    offX 5 = 2 ∧ offX 6 = 3 ∧ offX 7 = 4) ∧ offY 0 = 3 ∧ offY 1 = 4 ∧ offY 2 = 6 ∧ offY 3 = 4 ∧
    offY 4 = 3 ∧ offY 5 = 2 ∧ offY 6 = 0 ∧ offY 7 = 2 := by decide

-- Closes the linear conditions at a vertex of the outer boundary.
local macro "hull" : tactic => `(tactic| (simp only [pos, shift, off_values]; omega))

-- Finds a vertex in the list of a region.
local macro "place" : tactic =>
  `(tactic| simp [Region.inside, label, shift, Nat.add_comm])

-- **Every free segment is used.**
private theorem Free.used (hK : 0 < K) (hR : 0 < R) {u z : Node} (hu : InGrid K R u)
    (h : Free K R x c u z) : UsedBoth K R x c u z := by
  obtain ⟨i, j, p⟩ := u
  obtain ⟨hi, hj, hp⟩ := hu
  simp only at hi hj hp
  obtain ⟨hz1, hz2, -⟩ := h.1
  have o1 := offX_le z.2.2
  have o2 := offY_le z.2.2
  have o3 := off_bounds z.2.2
  interval_cases p
  · rcases hi.lt_or_eq with hi | rfl
    · cases hc : c i j with
      | false =>
        rcases j with _ | j
        · exact h.used_of_inside hK hR (r := .south false) (i := i) (j := 0) ⟨hi, rfl, hc⟩
            (p := (0, 0, 0))
            (by place) (by place)
        · exact h.used_of_inside hK hR (r := .cell (x j) (c i j) false) (i := i) (j := j)
            ⟨hi, hj, rfl, rfl, hc⟩ (p := (0, 1, 0))
            (by place) (by place)
      | true =>
        rcases hj.lt_or_eq with hj | rfl
        · exact h.used_of_inside hK hR (r := .cell (x j) true (c i (j + 1))) (i := i) (j := j)
            ⟨hi, hj, rfl, hc, rfl⟩ (p := (0, 0, 0))
            (by place) (by place)
        · exact h.used_of_inside hK hR (r := .north true) (i := i) (j := j) ⟨hi, rfl, hc⟩
            (p := (0, 0, 0))
            (by place) (by place)
    · rcases le_total (8 * j + 3) (pos z).2 with hy | hy <;> simp only [pos] at hy
      · rcases hj.lt_or_eq with hj | rfl
        · exact h.used_of_border' hK hR (r := .east (x j)) (i := i) (j := j) ⟨rfl, hj, rfl⟩
            (p := (0, 0, 0)) (v := (0, 1, 0))
            (w := (0, 0, 7)) (dx := 0) (dy := 8) (ex := -2) (ey := -1) (.head _) (by place)
            (by place) (by hull) (by hull) (by hull)
        · exact h.used_of_border' hK hR (r := .corner true true) (i := i) (j := j) ⟨rfl, rfl⟩
            (p := (0, 0, 0)) (v := (0, 0, 2))
            (w := (0, 0, 7)) (dx := -3) (dy := 3) (ex := -2) (ey := -1) (.head _) (by place)
            (by place) (by hull) (by hull) (by hull)
      · rcases j with _ | j
        · exact h.used_of_border' hK hR (r := .corner true false) (i := i) (j := 0) ⟨rfl, rfl⟩
            (p := (0, 0, 0)) (v := (0, 0, 1))
            (w := (0, 0, 6)) (dx := -2) (dy := 1) (ex := -3) (ey := -3) (.tail _ (.head _))
                (by place)
            (by place) (by hull) (by hull) (by hull)
        · exact h.used_of_border' hK hR (r := .east (x j)) (i := i) (j := j) ⟨rfl, hj, rfl⟩
            (p := (0, 1, 0)) (v := (0, 1, 1))
            (w := (0, 0, 0)) (dx := -2) (dy := 1) (ex := 0) (ey := -8) (.tail _ (.head _))
                (by place)
            (by place) (by hull) (by hull) (by hull)
  · rcases hi.lt_or_eq with hi | rfl <;> rcases hj.lt_or_eq with hj | rfl
    · exact h.used_of_inside hK hR (r := .cell (x j) (c i j) (c i (j + 1))) (i := i) (j := j)
        ⟨hi, hj, rfl, rfl, rfl⟩ (p := (0, 0, 1))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .north (c i j)) (i := i) (j := j) ⟨hi, rfl, rfl⟩
        (p := (0, 0, 1))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .east (x j)) (i := i) (j := j) ⟨rfl, hj, rfl⟩
        (p := (0, 0, 1))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .corner true true) (i := i) (j := j) ⟨rfl, rfl⟩
        (p := (0, 0, 1))
        (by place) (by place)
  · rcases hj.lt_or_eq with hj | rfl
    · cases hx : x j with
      | false =>
        rcases hi.lt_or_eq with hi | rfl
        · exact h.used_of_inside hK hR (r := .cell false (c i j) (c i (j + 1))) (i := i) (j := j)
            ⟨hi, hj, hx, rfl, rfl⟩ (p := (0, 0, 2))
            (by place) (by place)
        · exact h.used_of_inside hK hR (r := .east false) (i := i) (j := j) ⟨rfl, hj, hx⟩
            (p := (0, 0, 2))
            (by place) (by place)
      | true =>
        rcases i with _ | i
        · exact h.used_of_inside hK hR (r := .west true) (i := 0) (j := j) ⟨rfl, hj, hx⟩
            (p := (0, 0, 2))
            (by place) (by place)
        · exact h.used_of_inside hK hR (r := .cell true (c i j) (c i (j + 1))) (i := i) (j := j)
            ⟨hi, hj, hx, rfl, rfl⟩ (p := (1, 0, 2))
            (by place) (by place)
    · rcases le_total (8 * i + 3) (pos z).1 with hy | hy <;> simp only [pos] at hy
      · rcases hi.lt_or_eq with hi | rfl
        · exact h.used_of_border' hK hR (r := .north (c i j)) (i := i) (j := j) ⟨hi, rfl, rfl⟩
            (p := (0, 0, 2)) (v := (0, 0, 3))
            (w := (1, 0, 2)) (dx := -1) (dy := -2) (ex := 8) (ey := 0) (.head _) (by place)
            (by place) (by hull) (by hull) (by hull)
        · exact h.used_of_border' hK hR (r := .corner true true) (i := i) (j := j) ⟨rfl, rfl⟩
            (p := (0, 0, 2)) (v := (0, 0, 3))
            (w := (0, 0, 0)) (dx := -1) (dy := -2) (ex := 3) (ey := -3) (.tail _ (.head _))
                (by place)
            (by place) (by hull) (by hull) (by hull)
      · rcases i with _ | i
        · exact h.used_of_border' hK hR (r := .corner false true) (i := 0) (j := j) ⟨rfl, rfl⟩
            (p := (0, 0, 2)) (v := (0, 0, 4))
            (w := (0, 0, 1)) (dx := -3) (dy := -3) (ex := 1) (ey := -2) (.head _) (by place)
            (by place) (by hull) (by hull) (by hull)
        · exact h.used_of_border' hK hR (r := .north (c i j)) (i := i) (j := j) ⟨hi, rfl, rfl⟩
            (p := (1, 0, 2)) (v := (0, 0, 2))
            (w := (1, 0, 1)) (dx := -8) (dy := 0) (ex := 1) (ey := -2) (.tail _ (.head _))
                (by place)
            (by place) (by hull) (by hull) (by hull)
  · rcases i with _ | i <;> rcases hj.lt_or_eq with hj | rfl
    · exact h.used_of_inside hK hR (r := .west (x j)) (i := 0) (j := j) ⟨rfl, hj, rfl⟩
        (p := (0, 0, 3))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .corner false true) (i := 0) (j := j) ⟨rfl, rfl⟩
        (p := (0, 0, 3))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .cell (x j) (c i j) (c i (j + 1))) (i := i) (j := j)
        ⟨hi, hj, rfl, rfl, rfl⟩ (p := (1, 0, 3))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .north (c i j)) (i := i) (j := j) ⟨hi, rfl, rfl⟩
        (p := (1, 0, 3))
        (by place) (by place)
  · rcases i with _ | i
    · rcases le_total (8 * j + 3) (pos z).2 with hy | hy <;> simp only [pos] at hy
      · rcases hj.lt_or_eq with hj | rfl
        · exact h.used_of_border' hK hR (r := .west (x j)) (i := 0) (j := j) ⟨rfl, hj, rfl⟩
            (p := (0, 0, 4)) (v := (0, 0, 5))
            (w := (0, 1, 4)) (dx := 2) (dy := -1) (ex := 0) (ey := 8) (.head _) (by place)
            (by place) (by hull) (by hull) (by hull)
        · exact h.used_of_border' hK hR (r := .corner false true) (i := 0) (j := j) ⟨rfl, rfl⟩
            (p := (0, 0, 4)) (v := (0, 0, 5))
            (w := (0, 0, 2)) (dx := 2) (dy := -1) (ex := 3) (ey := 3) (.tail _ (.head _)) (by place)
            (by place) (by hull) (by hull) (by hull)
      · rcases j with _ | j
        · exact h.used_of_border' hK hR (r := .corner false false) (i := 0) (j := 0) ⟨rfl, rfl⟩
            (p := (0, 0, 4)) (v := (0, 0, 6))
            (w := (0, 0, 3)) (dx := 3) (dy := -3) (ex := 2) (ey := 1) (.head _) (by place)
            (by place) (by hull) (by hull) (by hull)
        · exact h.used_of_border' hK hR (r := .west (x j)) (i := 0) (j := j) ⟨rfl, hj, rfl⟩
            (p := (0, 1, 4)) (v := (0, 0, 4))
            (w := (0, 1, 3)) (dx := 0) (dy := -8) (ex := 2) (ey := 1) (.tail _ (.head _)) (by place)
            (by place) (by hull) (by hull) (by hull)
    · cases hc : c i j with
      | false =>
        rcases hj.lt_or_eq with hj | rfl
        · exact h.used_of_inside hK hR (r := .cell (x j) false (c i (j + 1))) (i := i) (j := j)
            ⟨hi, hj, rfl, hc, rfl⟩ (p := (1, 0, 4))
            (by place) (by place)
        · exact h.used_of_inside hK hR (r := .north false) (i := i) (j := j) ⟨hi, rfl, hc⟩
            (p := (1, 0, 4))
            (by place) (by place)
      | true =>
        rcases j with _ | j
        · exact h.used_of_inside hK hR (r := .south true) (i := i) (j := 0) ⟨hi, rfl, hc⟩
            (p := (1, 0, 4))
            (by place) (by place)
        · exact h.used_of_inside hK hR (r := .cell (x j) (c i j) true) (i := i) (j := j)
            ⟨hi, hj, rfl, rfl, hc⟩ (p := (1, 1, 4))
            (by place) (by place)
  · rcases i with _ | i <;> rcases j with _ | j
    · exact h.used_of_inside hK hR (r := .corner false false) (i := 0) (j := 0) ⟨rfl, rfl⟩
        (p := (0, 0, 5))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .west (x j)) (i := 0) (j := j) ⟨rfl, hj, rfl⟩
        (p := (0, 1, 5))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .south (c i 0)) (i := i) (j := 0) ⟨hi, rfl, rfl⟩
        (p := (1, 0, 5))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .cell (x j) (c i j) (c i (j + 1))) (i := i) (j := j)
        ⟨hi, hj, rfl, rfl, rfl⟩ (p := (1, 1, 5))
        (by place) (by place)
  · rcases j with _ | j
    · rcases le_total (8 * i + 3) (pos z).1 with hy | hy <;> simp only [pos] at hy
      · rcases hi.lt_or_eq with hi | rfl
        · exact h.used_of_border' hK hR (r := .south (c i 0)) (i := i) (j := 0) ⟨hi, rfl, rfl⟩
            (p := (0, 0, 6)) (v := (1, 0, 6))
            (w := (0, 0, 5)) (dx := 8) (dy := 0) (ex := -1) (ey := 2) (.head _) (by place)
            (by place) (by hull) (by hull) (by hull)
        · exact h.used_of_border' hK hR (r := .corner true false) (i := i) (j := 0) ⟨rfl, rfl⟩
            (p := (0, 0, 6)) (v := (0, 0, 0))
            (w := (0, 0, 5)) (dx := 3) (dy := 3) (ex := -1) (ey := 2) (.head _) (by place)
            (by place) (by hull) (by hull) (by hull)
      · rcases i with _ | i
        · exact h.used_of_border' hK hR (r := .corner false false) (i := 0) (j := 0) ⟨rfl, rfl⟩
            (p := (0, 0, 6)) (v := (0, 0, 7))
            (w := (0, 0, 4)) (dx := 1) (dy := 2) (ex := -3) (ey := 3) (.tail _ (.head _)) (by place)
            (by place) (by hull) (by hull) (by hull)
        · exact h.used_of_border' hK hR (r := .south (c i 0)) (i := i) (j := 0) ⟨hi, rfl, rfl⟩
            (p := (1, 0, 6)) (v := (1, 0, 7))
            (w := (0, 0, 6)) (dx := 1) (dy := 2) (ex := -8) (ey := 0) (.tail _ (.head _)) (by place)
            (by place) (by hull) (by hull) (by hull)
    · cases hx : x j with
      | false =>
        rcases i with _ | i
        · exact h.used_of_inside hK hR (r := .west false) (i := 0) (j := j) ⟨rfl, hj, hx⟩
            (p := (0, 1, 6))
            (by place) (by place)
        · exact h.used_of_inside hK hR (r := .cell false (c i j) (c i (j + 1))) (i := i) (j := j)
            ⟨hi, hj, hx, rfl, rfl⟩ (p := (1, 1, 6))
            (by place) (by place)
      | true =>
        rcases hi.lt_or_eq with hi | rfl
        · exact h.used_of_inside hK hR (r := .cell true (c i j) (c i (j + 1))) (i := i) (j := j)
            ⟨hi, hj, hx, rfl, rfl⟩ (p := (0, 1, 6))
            (by place) (by place)
        · exact h.used_of_inside hK hR (r := .east true) (i := i) (j := j) ⟨rfl, hj, hx⟩
            (p := (0, 1, 6))
            (by place) (by place)
  · rcases hi.lt_or_eq with hi | rfl <;> rcases j with _ | j
    · exact h.used_of_inside hK hR (r := .south (c i 0)) (i := i) (j := 0) ⟨hi, rfl, rfl⟩
        (p := (0, 0, 7))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .cell (x j) (c i j) (c i (j + 1))) (i := i) (j := j)
        ⟨hi, hj, rfl, rfl, rfl⟩ (p := (0, 1, 7))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .corner true false) (i := i) (j := 0) ⟨rfl, rfl⟩
        (p := (0, 0, 7))
        (by place) (by place)
    · exact h.used_of_inside hK hR (r := .east (x j)) (i := i) (j := j) ⟨rfl, hj, rfl⟩
        (p := (0, 1, 7))
        (by place) (by place)

end Used

/-- For an instance realizing a grid with `K > 0` columns of cells and a positive even number `R`
of rows, a Boolean assignment to the rows satisfying every column gives a triangulation by allowed
edges. -/
theorem feasible_of_assignment {K R : ℕ} {lit : ℕ → ℕ → Bool → Prop}
    {i : ConstrainedTriangulationInstance} (h : Realizes K R lit i) (hK : 0 < K) (hR : 0 < R)
    (hE : R % 2 = 0) {x : ℕ → Bool} (hx : ∀ k < K, ∃ j < R, lit k j (x j)) :
    ConstrainedTriangulationFeasible i := by
  classical
  -- column `k` is satisfied by a row below `j`
  let sat (k j : ℕ) : Prop := ∃ j' < j, lit k j' (x j')
  let c (k j : ℕ) : Bool := decide (sat k j) ^^ decide (j % 2 = 1)
  have h0 : ∀ k < K, c k 0 = false := fun k _ => by simp [c, sat]
  have h1 : ∀ k < K, c k R = true := fun k hk => by
    have : sat k R := hx k hk
    simp [c, this, hE]
  have h2 : ∀ k < K, ∀ j < R, c k j = c k (j + 1) →
      lit k j (x j) ∧ c k j = decide (j % 2 = 1) := by
    intro k _ j _ hc
    have parity : decide ((j + 1) % 2 = 1) = !decide (j % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · rw [show (j + 1) % 2 = 1 by omega, h]; rfl
      · rw [show (j + 1) % 2 = 0 by omega, h]; rfl
    by_cases hs : sat k j
    · have hs' : sat k (j + 1) := by
        obtain ⟨j', hj', hl⟩ := hs
        exact ⟨j', by omega, hl⟩
      simp only [c, hs, hs', parity] at hc
      cases h : decide (j % 2 = 1) <;> simp [h] at hc
    · by_cases hs' : sat k (j + 1)
      · obtain ⟨j', hj', hl⟩ := hs'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
        · exact absurd ⟨j', hj', hl⟩ hs
        · exact ⟨hl, by simp [c, hs]⟩
      · simp only [c, hs, hs', parity] at hc
        cases h : decide (j % 2 = 1) <;> simp [h] at hc
  have allowed {u v : Node} (hu : Used K R x c u v) : Allowed K R lit u v := hu.allowed h0 h1 h2
  let T : SimpleGraph (Fin i.1) :=
    SimpleGraph.fromRel fun a b => Used K R x c (nodeOf K a) (nodeOf K b)
  have adj (a b : Fin i.1) : T.Adj a b ↔ a ≠ b ∧ UsedBoth K R x c (nodeOf K a) (nodeOf K b) :=
    SimpleGraph.fromRel_adj _ _ _
  have pair {a b a' b' : Fin i.1} (hne : s(a, b) ≠ s(a', b')) :
      (nodeOf K a', nodeOf K b') ≠ (nodeOf K a, nodeOf K b) ∧
        (nodeOf K a', nodeOf K b') ≠ (nodeOf K b, nodeOf K a) := by
    have inj {a b : Fin i.1} (h : nodeOf K a = nodeOf K b) : a = b :=
      Fin.ext (nodeOf_injective K h)
    constructor <;> intro e <;> rw [Prod.mk.injEq] at e <;> refine hne ?_
    · rw [inj e.1, inj e.2]
    · rw [inj e.1, inj e.2, Sym2.eq_swap]
  refine ⟨T, fun a b hab => ?_, (h.meets_iff T).mpr fun a b a' b' hab hab' hne => ?_,
    fun U hU hTU a b hab => ?_⟩
  · rw [adj] at hab
    exact (h.adj_iff a b).mpr ⟨hab.1, hab.2.imp allowed allowed⟩
  · rw [adj] at hab hab'
    exact hab.2.meets hK hR hab'.2 (pair hne).1 (pair hne).2
  · have grid (a : Fin i.1) : InGrid K R (nodeOf K a) := inGrid_nodeOf (by rw [← h.size]; exact a.2)
    refine (adj a b).mpr ⟨hab.ne, Free.used hK hR (grid a) ⟨grid b, fun e =>
      hab.ne (Fin.ext (nodeOf_injective K e)).symm, fun v w hvw hne hne' => ?_⟩⟩
    have hvw' : InGrid K R v ∧ InGrid K R w ∧ v ≠ w := by
      rcases hvw with hvw | hvw
      · exact (allowed hvw).inGrid
      · obtain ⟨g1, g2, g3⟩ := (allowed hvw).inGrid
        exact ⟨g2, g1, g3.symm⟩
    obtain ⟨g1, g2, g3⟩ := hvw'
    have num {u : Node} (hu : InGrid K R u) : ∃ a : Fin i.1, nodeOf K a = u :=
      ⟨⟨codeOf K u, by rw [h.size]; exact codeOf_lt hu⟩, nodeOf_codeOf hu.1 hu.2.2⟩
    obtain ⟨a', rfl⟩ := num g1
    obtain ⟨b', rfl⟩ := num g2
    refine (h.meets_iff U).mp hU hab
      (hTU ((adj a' b').mpr ⟨fun e => g3 (by rw [e]), hvw⟩)) fun e => ?_
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hne' rfl

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
