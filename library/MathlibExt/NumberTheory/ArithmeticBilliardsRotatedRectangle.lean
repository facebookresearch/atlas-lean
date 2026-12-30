/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.ZMod.Basic

/-!
# Arithmetic billiards in a tilted rectangle

For a prime `p ≡ 1 (mod 4)` and an even `l`, a billiard path in the tilted rectangle
determined by `p` and `l` exists, and every such path visits each integer point of the
boundary of the rectangle exactly once, ends at `(m, 0)`, and is symmetric under swapping
coordinates.
-/

namespace MetaMathlibExt

@[expose] public section

namespace ArithmeticBilliardsRotatedRectangle

/-- **Boundary points of the tilted rectangle, in integer coordinates.** A point
`q = (x, y)` of `ℤ × ℤ` lies on the boundary of the tilted rectangle when, with
`s = x + y` and `d = x - y`, the inequalities `m ≤ s ≤ p - m` and `-m ≤ d ≤ m` hold
and one of the four equalities `s = m`, `s = p - m`, `d = m`, `d = -m` holds. -/
private def bdry (p m : ℕ) (q : ℤ × ℤ) : Prop :=
  (m : ℤ) ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ (p : ℤ) - m ∧ -(m : ℤ) ≤ q.1 - q.2 ∧
    q.1 - q.2 ≤ (m : ℤ) ∧
    (q.1 + q.2 = (m : ℤ) ∨ q.1 + q.2 = (p : ℤ) - m ∨ q.1 - q.2 = (m : ℤ) ∨
      q.1 - q.2 = -(m : ℤ))

/-- **Horizontal partner on the boundary.** The other boundary point sharing the second
coordinate with `q`: its sum `s' = x' + y` is the other endpoint of the interval of
sums attainable on the horizontal line through `q`. -/
private def horizPartner (p m : ℕ) (q : ℤ × ℤ) : ℤ × ℤ :=
  (max (m : ℤ) (2 * q.2 - m) + min ((p : ℤ) - m) (2 * q.2 + m) - (q.1 + q.2) - q.2, q.2)

/-- **Vertical partner on the boundary.** The other boundary point sharing the first
coordinate with `q`: its sum `s' = x + y'` is the other endpoint of the interval of
sums attainable on the vertical line through `q`. -/
private def vertPartner (p m : ℕ) (q : ℤ × ℤ) : ℤ × ℤ :=
  (q.1, max (m : ℤ) (2 * q.1 - m) + min ((p : ℤ) - m) (2 * q.1 + m) - (q.1 + q.2) - q.1)

/-- **Sign of a boundary point.** The sign is `-1` on the two edges `s = m` and
`d = m` (the left and top edges in `(s, d)` coordinates) and `1` on the other two
edges. -/
private def sgn (m : ℕ) (q : ℤ × ℤ) : ℤ :=
  if q.1 + q.2 = (m : ℤ) ∨ q.1 - q.2 = (m : ℤ) then -1 else 1

/-- The tilted rectangle is the set of points whose `(s, d)` coordinates lie in the
interval rectangle. -/
private theorem convexHull_eq_rectangle (p m : ℕ) (c : ℝ)
    (hm : (0 : ℝ) < (m : ℝ)) (h2m : 2 * (m : ℝ) < (p : ℝ)) (hc : c = (p : ℝ) / 2 - (m : ℝ)) :
    convexHull ℝ ({((0 : ℝ), (m : ℝ)), ((m : ℝ), (0 : ℝ)), ((p : ℝ) / 2, c),
        (c, (p : ℝ) / 2)} : Set (ℝ × ℝ)) =
      {q : ℝ × ℝ | (m : ℝ) ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ (p : ℝ) - m ∧
        -(m : ℝ) ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ (m : ℝ)} := by
  subst hc
  have hden : (0 : ℝ) < (p : ℝ) - 2 * (m : ℝ) := by linarith
  apply le_antisymm
  · apply convexHull_min
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
      obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
      have e1 : (a • x + b • y).1 = a * x.1 + b * y.1 := by simp
      have e2 : (a • x + b • y).2 = a * x.2 + b * y.2 := by simp
      rw [e1, e2]
      have hsum : (a * x.1 + b * y.1) + (a * x.2 + b * y.2)
          = a * (x.1 + x.2) + b * (y.1 + y.2) := by ring
      have hdiff : (a * x.1 + b * y.1) - (a * x.2 + b * y.2)
          = a * (x.1 - x.2) + b * (y.1 - y.2) := by ring
      rw [hsum, hdiff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hab]
  · intro q hq
    simp only [Set.mem_ofPred_eq] at hq
    obtain ⟨hs1, hs2, hd1, hd2⟩ := hq
    set α : ℝ := (q.1 + q.2 - (m : ℝ)) / ((p : ℝ) - 2 * (m : ℝ)) with hαdef
    set β : ℝ := (q.1 - q.2 + (m : ℝ)) / (2 * (m : ℝ)) with hβdef
    have hα0 : 0 ≤ α := by rw [hαdef]; apply div_nonneg <;> linarith
    have hα1 : α ≤ 1 := by rw [hαdef, div_le_one hden]; linarith
    have hβ0 : 0 ≤ β := by rw [hβdef]; apply div_nonneg <;> linarith
    have hβ1 : β ≤ 1 := by rw [hβdef, div_le_one (by linarith)]; linarith
    have hαmul : α * ((p : ℝ) - 2 * (m : ℝ)) = q.1 + q.2 - (m : ℝ) := by
      rw [hαdef, div_mul_cancel₀ _ (ne_of_gt hden)]
    have hβmul : β * (2 * (m : ℝ)) = q.1 - q.2 + (m : ℝ) := by
      rw [hβdef, div_mul_cancel₀ _ (by positivity)]
    have hβm : β * (m : ℝ) = (q.1 - q.2 + (m : ℝ)) / 2 := by
      have h : 2 * (β * (m : ℝ)) = q.1 - q.2 + (m : ℝ) := by rw [← hβmul]; ring
      linarith
    have hαm : α * ((p : ℝ) / 2 - (m : ℝ)) = (q.1 + q.2 - (m : ℝ)) / 2 := by
      have h : 2 * (α * ((p : ℝ) / 2 - (m : ℝ))) = q.1 + q.2 - (m : ℝ) := by
        have hα' := hαmul; nlinarith [hα']
      linarith
    let w : Fin 4 → ℝ := ![ (1 - α) * (1 - β), (1 - α) * β, α * β, α * (1 - β) ]
    let z : Fin 4 → ℝ × ℝ :=
      ![ ((0 : ℝ), (m : ℝ)), ((m : ℝ), (0 : ℝ)), ((p : ℝ) / 2, (p : ℝ) / 2 - (m : ℝ)),
        ((p : ℝ) / 2 - (m : ℝ), (p : ℝ) / 2) ]
    have hw0 : ∀ i ∈ Finset.univ, 0 ≤ w i := by
      intro i _; fin_cases i <;> simp [w] <;> nlinarith
    have hsum : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_four]; ring
    have hz : ∀ i ∈ Finset.univ, z i ∈
        ({((0 : ℝ), (m : ℝ)), ((m : ℝ), (0 : ℝ)), ((p : ℝ) / 2, (p : ℝ) / 2 - (m : ℝ)),
          ((p : ℝ) / 2 - (m : ℝ), (p : ℝ) / 2)} : Set (ℝ × ℝ)) := by
      intro i _; fin_cases i <;> simp [z]
    have hmem := Finset.centerMass_mem_convexHull Finset.univ hw0 (by rw [hsum]; norm_num) hz
    have hcm : Finset.centerMass Finset.univ w z = q := by
      rw [Finset.centerMass_eq_of_sum_1 (hw := hsum), Fin.sum_univ_four]
      simp only [w, z, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
      rw [Prod.ext_iff]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
      constructor
      · have e1 : (1 - α) * (1 - β) * 0 + (1 - α) * β * (m : ℝ) +
            α * β * ((p : ℝ) / 2) + α * (1 - β) * ((p : ℝ) / 2 - (m : ℝ))
              = β * (m : ℝ) + α * ((p : ℝ) / 2 - (m : ℝ)) := by ring
        rw [e1, hβm, hαm]; ring
      · have e2 : (1 - α) * (1 - β) * (m : ℝ) + (1 - α) * β * 0 +
            α * β * ((p : ℝ) / 2 - (m : ℝ)) + α * (1 - β) * ((p : ℝ) / 2)
              = (m : ℝ) - β * (m : ℝ) + α * ((p : ℝ) / 2 - (m : ℝ)) := by ring
        rw [e2, hβm, hαm]; ring
    rw [← hcm]; exact hmem

/-- A point of the rectangle with a boundary equality is not in its interior: a small
ball around it meets points outside the rectangle. -/
private theorem not_mem_interior_of_boundary (p m : ℕ) (c : ℝ)
    (hm : (0 : ℝ) < (m : ℝ)) (h2m : 2 * (m : ℝ) < (p : ℝ)) (hc : c = (p : ℝ) / 2 - (m : ℝ))
    (q : ℝ × ℝ)
    (hbd : q.1 + q.2 = (m : ℝ) ∨ q.1 + q.2 = (p : ℝ) - m ∨ q.1 - q.2 = (m : ℝ) ∨
      q.1 - q.2 = -(m : ℝ)) :
    q ∉ interior (convexHull ℝ ({((0 : ℝ), (m : ℝ)), ((m : ℝ), (0 : ℝ)), ((p : ℝ) / 2, c),
        (c, (p : ℝ) / 2)} : Set (ℝ × ℝ))) := by
  rw [convexHull_eq_rectangle p m c hm h2m hc]
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
  have hball' : ∀ r : ℝ × ℝ, dist r q < ε →
      (m : ℝ) ≤ r.1 + r.2 ∧ r.1 + r.2 ≤ (p : ℝ) - m ∧ -(m : ℝ) ≤ r.1 - r.2 ∧
        r.1 - r.2 ≤ (m : ℝ) := by
    intro r hr
    simpa only [Set.mem_ofPred_eq] using hball (Metric.mem_ball.mpr hr)
  have hshift : ∀ a b : ℝ, |a| < ε → |b| < ε →
      (m : ℝ) ≤ (q.1 + a) + (q.2 + b) ∧ (q.1 + a) + (q.2 + b) ≤ (p : ℝ) - m ∧
        -(m : ℝ) ≤ (q.1 + a) - (q.2 + b) ∧ (q.1 + a) - (q.2 + b) ≤ (m : ℝ) := fun a b ha hb =>
    hball' (q.1 + a, q.2 + b) (by simpa [Prod.dist_eq, Real.dist_eq] using ⟨ha, hb⟩)
  have hpos : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  have hneg : |-(ε / 2)| < ε := by rwa [abs_neg]
  rcases hbd with hs | hs | hd | hd
  · linarith [(hshift _ _ hneg hneg).1]
  · linarith [(hshift _ _ hpos hpos).2.1]
  · linarith [(hshift _ _ hpos hneg).2.2.2]
  · linarith [(hshift _ _ hneg hpos).2.2.1]

/-- Membership in the frontier of the tilted rectangle, in coordinates. -/
private theorem mem_frontier_iff (p m : ℕ) (c : ℝ)
    (hm : (0 : ℝ) < (m : ℝ)) (h2m : 2 * (m : ℝ) < (p : ℝ)) (hc : c = (p : ℝ) / 2 - (m : ℝ))
    (q : ℝ × ℝ) :
    q ∈ frontier (convexHull ℝ ({((0 : ℝ), (m : ℝ)), ((m : ℝ), (0 : ℝ)), ((p : ℝ) / 2, c),
        (c, (p : ℝ) / 2)} : Set (ℝ × ℝ))) ↔
      ((m : ℝ) ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ (p : ℝ) - m ∧ -(m : ℝ) ≤ q.1 - q.2 ∧
        q.1 - q.2 ≤ (m : ℝ) ∧
        (q.1 + q.2 = (m : ℝ) ∨ q.1 + q.2 = (p : ℝ) - m ∨ q.1 - q.2 = (m : ℝ) ∨
          q.1 - q.2 = -(m : ℝ))) := by
  have hclosed : IsClosed (convexHull ℝ ({((0 : ℝ), (m : ℝ)), ((m : ℝ), (0 : ℝ)),
      ((p : ℝ) / 2, c), (c, (p : ℝ) / 2)} : Set (ℝ × ℝ))) :=
    (Set.Finite.insert _ (Set.Finite.insert _
      (Set.Finite.insert _ (Set.finite_singleton _)))).isClosed_convexHull ℝ
  have hrect := convexHull_eq_rectangle p m c hm h2m hc
  have hopen : IsOpen {q : ℝ × ℝ | (m : ℝ) < q.1 + q.2 ∧ q.1 + q.2 < (p : ℝ) - m ∧
      -(m : ℝ) < q.1 - q.2 ∧ q.1 - q.2 < (m : ℝ)} :=
    (isOpen_lt continuous_const (continuous_fst.add continuous_snd)).and <|
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).and <|
        (isOpen_lt continuous_const (continuous_fst.sub continuous_snd)).and
          (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const)
  rw [hclosed.frontier_eq]
  constructor
  · rintro ⟨hq, hnot⟩
    rw [hrect] at hq
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hq
    refine ⟨hb1, hb2, hb3, hb4, by_contra fun hbd => hnot ?_⟩
    simp only [not_or] at hbd
    obtain ⟨hs, hs2, hd, hd2⟩ := hbd
    rw [hrect]
    refine mem_interior.mpr ⟨_, ?_, hopen,
      lt_of_le_of_ne hb1 (Ne.symm hs), lt_of_le_of_ne hb2 hs2,
      lt_of_le_of_ne hb3 (Ne.symm hd2), lt_of_le_of_ne hb4 hd⟩
    rintro r ⟨h1, h2, h3, h4⟩
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  · rintro ⟨hb1, hb2, hb3, hb4, hbd⟩
    exact ⟨hrect ▸ ⟨hb1, hb2, hb3, hb4⟩, not_mem_interior_of_boundary p m c hm h2m hc q hbd⟩

/-- Membership in the frontier for integer points, in integer coordinates. -/
private theorem mem_frontier_int_iff (p m : ℕ) (c : ℝ)
    (hm : (0 : ℝ) < (m : ℝ)) (h2m : 2 * (m : ℝ) < (p : ℝ)) (hc : c = (p : ℝ) / 2 - (m : ℝ))
    (q : ℤ × ℤ) :
    ((q.1 : ℝ), (q.2 : ℝ)) ∈ frontier (convexHull ℝ ({((0 : ℝ), (m : ℝ)), ((m : ℝ), (0 : ℝ)),
        ((p : ℝ) / 2, c), (c, (p : ℝ) / 2)} : Set (ℝ × ℝ))) ↔ bdry p m q := by
  rw [mem_frontier_iff p m c hm h2m hc]
  dsimp only
  unfold bdry
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast h4, by exact_mod_cast h5⟩

/-- Swapping coordinates exchanges boundary points. -/
private theorem bdry_swap (p m : ℕ) (q : ℤ × ℤ) : bdry p m q.swap ↔ bdry p m q := by
  unfold bdry
  simp only [Prod.swap]
  constructor <;> intro h <;> obtain ⟨h1, h2, h3, h4, h5⟩ := h <;>
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Swapping coordinates exchanges the two partners. -/
private theorem swap_horizPartner (p m : ℕ) (q : ℤ × ℤ) :
    (horizPartner p m q).swap = vertPartner p m q.swap := by
  ext <;> simp [horizPartner, vertPartner, Prod.swap, add_comm]

/-- The vertical partner of a boundary point is a boundary point. -/
private theorem vertPartner_bdry (p m : ℕ) (q : ℤ × ℤ) (hq : bdry p m q) :
    bdry p m (vertPartner p m q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have e1 : (vertPartner p m q).1 = q.1 := rfl
  have e2 : (vertPartner p m q).2 =
      max (m : ℤ) (2 * q.1 - m) + min ((p : ℤ) - m) (2 * q.1 + m) - (q.1 + q.2) - q.1 := rfl
  unfold bdry
  simp only [e1, e2]
  constructor <;> omega

/-- The horizontal partner of a boundary point is a boundary point. -/
private theorem horizPartner_bdry (p m : ℕ) (q : ℤ × ℤ) (hq : bdry p m q) :
    bdry p m (horizPartner p m q) := by
  rw [← bdry_swap, swap_horizPartner]
  exact vertPartner_bdry p m _ ((bdry_swap p m q).mpr hq)

/-- A boundary point sharing the first coordinate with `q` is either `q` or its
vertical partner. -/
private theorem vertPartner_or_eq (p m : ℕ) (q r : ℤ × ℤ) (hq : bdry p m q)
    (hr : bdry p m r) (h1 : r.1 = q.1) : r = q ∨ r = vertPartner p m q := by
  obtain ⟨h1', h2, h3, h4, h5⟩ := hq
  obtain ⟨g1, g2, g3, g4, g5⟩ := hr
  have e1 : (vertPartner p m q).1 = q.1 := rfl
  have e2 : (vertPartner p m q).2 =
      max (m : ℤ) (2 * q.1 - m) + min ((p : ℤ) - m) (2 * q.1 + m) - (q.1 + q.2) - q.1 := rfl
  have hendq : q.1 + q.2 = max (m : ℤ) (2 * q.1 - m) ∨
      q.1 + q.2 = min ((p : ℤ) - m) (2 * q.1 + m) := by omega
  have hendr : r.1 + r.2 = max (m : ℤ) (2 * q.1 - m) ∨
      r.1 + r.2 = min ((p : ℤ) - m) (2 * q.1 + m) := by omega
  rcases hendq with hq' | hq' <;> rcases hendr with hr' | hr'
  · left; apply Prod.ext <;> omega
  · right; apply Prod.ext <;> omega
  · right; apply Prod.ext <;> omega
  · left; apply Prod.ext <;> omega

/-- Uniqueness of the vertical partner: any other boundary point sharing the first
coordinate is the vertical partner. -/
private theorem vertPartner_unique (p m : ℕ) (q r : ℤ × ℤ) (hq : bdry p m q)
    (hr : bdry p m r) (h1 : r.1 = q.1) (hne : r ≠ q) : r = vertPartner p m q :=
  (vertPartner_or_eq p m q r hq hr h1).resolve_left hne

/-- Uniqueness of the horizontal partner: any other boundary point sharing the second
coordinate is the horizontal partner. -/
private theorem horizPartner_unique (p m : ℕ) (q r : ℤ × ℤ) (hq : bdry p m q)
    (hr : bdry p m r) (h2 : r.2 = q.2) (hne : r ≠ q) : r = horizPartner p m q :=
  Prod.swap_injective <| by
    rw [swap_horizPartner]
    exact vertPartner_unique p m _ _ ((bdry_swap p m q).mpr hq) ((bdry_swap p m r).mpr hr) h2
      (Prod.swap_injective.ne hne)

/-- The sign is `-1` on the left and top edges. -/
private theorem sgn_eq_neg {m : ℕ} {r : ℤ × ℤ}
    (h : r.1 + r.2 = (m : ℤ) ∨ r.1 - r.2 = (m : ℤ)) : sgn m r = -1 := by
  simp [sgn, h]

/-- The sign is `1` on the bottom and right edges. -/
private theorem sgn_eq_one {m : ℕ} {r : ℤ × ℤ}
    (h : ¬ (r.1 + r.2 = (m : ℤ) ∨ r.1 - r.2 = (m : ℤ))) : sgn m r = 1 := by
  simp [sgn, h]

/-- For every integer point, either it lies on one of the lines `x + y = m` and `x - y = m`
(the left and top edges) and its sign is `-1`, or it lies on neither and its sign is `1`. -/
private theorem sgn_cases_edge (m : ℕ) (r : ℤ × ℤ) :
    ((r.1 + r.2 = (m : ℤ) ∨ r.1 - r.2 = (m : ℤ)) ∧ sgn m r = -1) ∨
      (¬ (r.1 + r.2 = (m : ℤ) ∨ r.1 - r.2 = (m : ℤ)) ∧ sgn m r = 1) := by
  by_cases h : r.1 + r.2 = (m : ℤ) ∨ r.1 - r.2 = (m : ℤ)
  · exact Or.inl ⟨h, sgn_eq_neg h⟩
  · exact Or.inr ⟨h, sgn_eq_one h⟩

/-- The vertical partner flips the signed coordinate: `sgn * x` changes sign. -/
private theorem sgn_vertPartner (p m : ℕ) (hp4 : p % 4 = 1) (hm : 0 < m)
    (q : ℤ × ℤ) (hq : bdry p m q) :
    sgn m (vertPartner p m q) * (vertPartner p m q).1 = -(sgn m q * q.1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  rcases sgn_cases_edge m (vertPartner p m q) with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;>
    rcases sgn_cases_edge m q with ⟨hq, hs'⟩ | ⟨hq, hs'⟩ <;>
    rw [hs, hs'] <;> simp only [vertPartner] at hr ⊢ <;> omega

/-- The horizontal partner shifts the signed coordinate by `-2m` modulo `p`: as integers,
the sum `sgn * x' + sgn * x + 2m` is `0`, `p`, `-p` or `2p`. -/
private theorem horizPartner_sgn_sum (p m : ℕ) (hp4 : p % 4 = 1) (hm : 0 < m)
    (h2m : 2 * m < p) (q : ℤ × ℤ) (hq : bdry p m q) :
    sgn m (horizPartner p m q) * (horizPartner p m q).1 + sgn m q * q.1 + 2 * (m : ℤ) = 0 ∨
      sgn m (horizPartner p m q) * (horizPartner p m q).1 + sgn m q * q.1 + 2 * (m : ℤ) =
        (p : ℤ) ∨
      sgn m (horizPartner p m q) * (horizPartner p m q).1 + sgn m q * q.1 + 2 * (m : ℤ) =
        -(p : ℤ) ∨
      sgn m (horizPartner p m q) * (horizPartner p m q).1 + sgn m q * q.1 + 2 * (m : ℤ) =
        2 * (p : ℤ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  rcases sgn_cases_edge m (horizPartner p m q) with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;>
    rcases sgn_cases_edge m q with ⟨hq, hs'⟩ | ⟨hq, hs'⟩ <;>
    rw [hs, hs'] <;> simp only [horizPartner] at hr ⊢ <;> omega

/-- The signed coordinate of a boundary point, in `ZMod p`: the sign times the first
coordinate, taken modulo `p`. -/
private def kval (p m : ℕ) (q : ℤ × ℤ) : ZMod p := ((sgn m q * q.1 : ℤ) : ZMod p)

/-- The vertical partner negates the signed coordinate. -/
private theorem kval_vertPartner (p m : ℕ) (hp4 : p % 4 = 1) (hm : 0 < m)
    (q : ℤ × ℤ) (hq : bdry p m q) :
    kval p m (vertPartner p m q) = -kval p m q := by
  change ((sgn m (vertPartner p m q) * (vertPartner p m q).1 : ℤ) : ZMod p) =
    -((sgn m q * q.1 : ℤ) : ZMod p)
  rw [sgn_vertPartner p m hp4 hm q hq]
  simp

/-- The horizontal partner shifts the signed coordinate by `-2m` modulo `p`. -/
private theorem kval_horizPartner (p m : ℕ) (hp4 : p % 4 = 1) (hm : 0 < m) (h2m : 2 * m < p)
    (q : ℤ × ℤ) (hq : bdry p m q) :
    kval p m (horizPartner p m q) = -kval p m q - 2 * (m : ZMod p) := by
  have hdisj := horizPartner_sgn_sum p m hp4 hm h2m q hq
  have hA0 : ((sgn m (horizPartner p m q) * (horizPartner p m q).1 + sgn m q * q.1 +
      2 * (m : ℤ) : ℤ) : ZMod p) = 0 := by
    rcases hdisj with h | h | h | h <;> rw [h] <;> simp
  change ((sgn m (horizPartner p m q) * (horizPartner p m q).1 : ℤ) : ZMod p) =
    -((sgn m q * q.1 : ℤ) : ZMod p) - 2 * (m : ZMod p)
  push_cast at hA0 ⊢
  linear_combination hA0

/-- Two billiard steps shift the signed coordinate by `2m` modulo `p`. -/
private theorem kval_twoStep (p m : ℕ) (hp4 : p % 4 = 1) (hm : 0 < m) (h2m : 2 * m < p)
    (q : ℤ × ℤ) (hq : bdry p m q) :
    kval p m (vertPartner p m (horizPartner p m q)) = kval p m q + 2 * (m : ZMod p) := by
  rw [kval_vertPartner p m hp4 hm _ (horizPartner_bdry p m q hq),
    kval_horizPartner p m hp4 hm h2m q hq]
  ring

/-- The billiard path: start at `(0, m)`, then alternate horizontal and vertical
partners. -/
private def billiardPath (p m : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, (m : ℤ))
  | n + 1 => if Even n then horizPartner p m (billiardPath p m n)
      else vertPartner p m (billiardPath p m n)

/-- The first point of the billiard path. -/
private theorem billiardPath_zero (p m : ℕ) : billiardPath p m 0 = (0, (m : ℤ)) := rfl

/-- The successor step of the billiard path. -/
private theorem billiardPath_succ (p m : ℕ) (n : ℕ) :
    billiardPath p m (n + 1) = if Even n then horizPartner p m (billiardPath p m n)
      else vertPartner p m (billiardPath p m n) := rfl

/-- The step from an even index of the billiard path is horizontal. -/
private theorem billiardPath_two_mul_add_one (p m j : ℕ) :
    billiardPath p m (2 * j + 1) = horizPartner p m (billiardPath p m (2 * j)) :=
  ite_eq_left (even_two_mul j)

/-- The step from an odd index of the billiard path is vertical. -/
private theorem billiardPath_two_mul_add_two (p m j : ℕ) :
    billiardPath p m (2 * j + 2) = vertPartner p m (billiardPath p m (2 * j + 1)) :=
  ite_eq_right (Nat.not_even_two_mul_add_one j)

/-- Consecutive points of the billiard path share the second coordinate after an even
index and the first coordinate after an odd index. -/
private theorem billiardPath_coord (p m i : ℕ) :
    if Even i then (billiardPath p m (i + 1)).2 = (billiardPath p m i).2
      else (billiardPath p m (i + 1)).1 = (billiardPath p m i).1 := by
  rw [billiardPath_succ]
  split_ifs <;> rfl

/-- Every point of the billiard path is a boundary point. -/
private theorem billiardPath_bdry (p m : ℕ) (hm : 0 < m) (h2m : 2 * m < p) (n : ℕ) :
    bdry p m (billiardPath p m n) := by
  induction n with
  | zero =>
    rw [billiardPath_zero]
    unfold bdry
    refine ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩
  | succ n ih =>
    rw [billiardPath_succ]
    split_ifs with hEv
    · exact horizPartner_bdry p m _ ih
    · exact vertPartner_bdry p m _ ih

/-- The signed coordinate of the even points of the billiard path. -/
private theorem kval_billiardPath_even (p m : ℕ) (hp4 : p % 4 = 1) (hm : 0 < m)
    (h2m : 2 * m < p) (j : ℕ) :
    kval p m (billiardPath p m (2 * j)) = (j : ZMod p) * (2 * (m : ZMod p)) := by
  induction j with
  | zero =>
    simp [billiardPath_zero, kval]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, billiardPath_two_mul_add_two,
      billiardPath_two_mul_add_one,
      kval_twoStep p m hp4 hm h2m _ (billiardPath_bdry p m hm h2m (2 * j)), ih]
    push_cast
    ring

/-- The signed coordinate of the odd points of the billiard path. -/
private theorem kval_billiardPath_odd (p m : ℕ) (hp4 : p % 4 = 1) (hm : 0 < m)
    (h2m : 2 * m < p) (j : ℕ) :
    kval p m (billiardPath p m (2 * j + 1)) =
      -((j + 1 : ℕ) : ZMod p) * (2 * (m : ZMod p)) := by
  rw [billiardPath_two_mul_add_one,
    kval_horizPartner p m hp4 hm h2m _ (billiardPath_bdry p m hm h2m (2 * j)),
    kval_billiardPath_even p m hp4 hm h2m j]
  push_cast
  ring

/-- If two integers are equal in `ZMod p` and their difference is strictly between `-p`
and `p`, then they are equal. -/
private theorem int_eq_of_zmod_eq {p : ℕ} {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p))
    (hb : -(p : ℤ) < a - b) (hb2 : a - b < (p : ℤ)) : a = b := by
  have hdvd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp h
  have h0 : b - a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
  omega

/-- Bounds on the first coordinate of a boundary point. -/
private theorem bdry_first_bounds (p m : ℕ) (hp4 : p % 4 = 1) (q : ℤ × ℤ) (hq : bdry p m q) :
    0 ≤ q.1 ∧ 2 * q.1 ≤ (p : ℤ) - 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  constructor <;> omega

/-- The sign of a boundary point is `-1` or `1`. -/
private theorem sgn_cases (m : ℕ) (r : ℤ × ℤ) : sgn m r = -1 ∨ sgn m r = 1 :=
  (sgn_cases_edge m r).imp And.right And.right

/-- For `p ≡ 1 (mod 4)`, twice the signed coordinate of a boundary point, as an integer, lies
strictly between `-p` and `p`. -/
private theorem sgn_mul_bounds (p m : ℕ) (hp4 : p % 4 = 1) (q : ℤ × ℤ) (hq : bdry p m q) :
    -(p : ℤ) < 2 * (sgn m q * q.1) ∧ 2 * (sgn m q * q.1) < (p : ℤ) := by
  have hb := bdry_first_bounds p m hp4 q hq
  rcases sgn_cases m q with hs | hs <;> rw [hs] <;> omega

/-- A boundary point whose signed coordinate is `-m` is the final point `(m, 0)`. -/
private theorem eq_of_kval_eq_neg (p m : ℕ) (hp4 : p % 4 = 1) (hm : 0 < m)
    (q : ℤ × ℤ) (hq : bdry p m q) (hqk : kval p m q = -(m : ZMod p)) :
    q = ((m : ℤ), 0) := by
  have hb := sgn_mul_bounds p m hp4 q hq
  have hcast : ((sgn m q * q.1 : ℤ) : ZMod p) = ((-(m : ℤ) : ℤ) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_natCast]
    exact hqk
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hq
  have heq : sgn m q * q.1 = -(m : ℤ) := int_eq_of_zmod_eq hcast (by omega) (by omega)
  rcases sgn_cases_edge m q with ⟨hcond, hs⟩ | ⟨-, hs⟩ <;> rw [hs] at heq
  · apply Prod.ext <;> dsimp only <;> omega
  · omega

/-- A natural number below a prime is nonzero in `ZMod p`. -/
private theorem cast_ne_zero_of_lt (p : ℕ) (a : ℕ) (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd ha0 h) (by omega)

/-- The step `2m` is nonzero in `ZMod p`. -/
private theorem two_mul_cast_ne_zero (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 0 < m) (h2m : 2 * m < p) : (2 : ZMod p) * (m : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by
    have h1 := hp.two_le
    omega
  apply mul_ne_zero
  · simpa using cast_ne_zero_of_lt p 2 (by omega) hp2
  · exact cast_ne_zero_of_lt p m hm (by omega)

/-- The signed index of a step: `j` for step `2 * j` and `-(j + 1)` for step
`2 * j + 1`. -/
private def eIndex (i : ℕ) : ℤ := if Even i then (i / 2 : ℤ) else -(((i + 1) / 2 : ℕ) : ℤ)

/-- The signed index of the even step `2 * j` is `j`. -/
private theorem eIndex_two_mul (j : ℕ) : eIndex (2 * j) = (j : ℤ) := by
  unfold eIndex
  rw [ite_eq_left (even_two_mul j)]
  norm_cast
  omega

/-- The signed index of the odd step `2 * j + 1` is `-(j + 1)`. -/
private theorem eIndex_two_mul_add_one (j : ℕ) : eIndex (2 * j + 1) = -((j + 1 : ℕ) : ℤ) := by
  unfold eIndex
  rw [ite_eq_right (Nat.not_even_two_mul_add_one j)]
  congr 1
  norm_cast
  omega

/-- The signed coordinate of every point of the billiard path. -/
private theorem kval_billiardPath (p m : ℕ) (hp4 : p % 4 = 1) (hm : 0 < m)
    (h2m : 2 * m < p) (i : ℕ) :
    kval p m (billiardPath p m i) =
      (2 * (m : ZMod p)) * ((eIndex i : ℤ) : ZMod p) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [eIndex_two_mul, kval_billiardPath_even p m hp4 hm h2m j]
    push_cast
    ring
  · rw [eIndex_two_mul_add_one, kval_billiardPath_odd p m hp4 hm h2m j]
    push_cast
    ring

/-- The billiard path is injective on indices up to `p - 1`. -/
private theorem billiardPath_injective (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 0 < m) (h2m : 2 * m < p) {i i' : ℕ} (hi : i ≤ p - 1) (hi' : i' ≤ p - 1)
    (h : billiardPath p m i = billiardPath p m i') : i = i' := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have hK : kval p m (billiardPath p m i) = kval p m (billiardPath p m i') := by rw [h]
  rw [kval_billiardPath p m hp4 hm h2m i, kval_billiardPath p m hp4 hm h2m i'] at hK
  have he : ((eIndex i : ℤ) : ZMod p) = ((eIndex i' : ℤ) : ZMod p) :=
    mul_left_cancel₀ (two_mul_cast_ne_zero p m hp hp4 hm h2m) hK
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' i <;>
    obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' i' <;>
    simp only [eIndex_two_mul, eIndex_two_mul_add_one] at he
  all_goals
    have hei := int_eq_of_zmod_eq he (by omega) (by omega)
    omega

/-- The last point of the billiard path is the final point. -/
private theorem billiardPath_final (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 0 < m) (h2m : 2 * m < p) :
    billiardPath p m (p - 1) = ((m : ℤ), 0) := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have hpj : p - 1 = 2 * t := by omega
  rw [hpj]
  apply eq_of_kval_eq_neg p m hp4 hm _ (billiardPath_bdry p m hm h2m (2 * t))
  rw [kval_billiardPath_even p m hp4 hm h2m t]
  have h2t : ((2 * t : ℕ) : ZMod p) = -1 := by
    rw [show (2 * t : ℕ) = p - 1 by omega, Nat.cast_sub (by omega : 1 ≤ p)]
    simp
  have hcast : (t : ZMod p) * (2 * (m : ZMod p)) =
      ((2 * t : ℕ) : ZMod p) * (m : ZMod p) := by
    push_cast
    ring
  rw [hcast, h2t]
  ring

/-- No point of the billiard path before the last is the final point. -/
private theorem billiardPath_ne_final (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 0 < m) (h2m : 2 * m < p) (i : ℕ) (hi : i < p - 1) :
    billiardPath p m i ≠ ((m : ℤ), 0) := by
  intro hEq
  have h := billiardPath_injective p m hp hp4 hm h2m hi.le le_rfl
    (hEq.trans (billiardPath_final p m hp hp4 hm h2m).symm)
  omega

/-- No positive point of the billiard path before the last is the starting point. -/
private theorem billiardPath_ne_start (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 0 < m) (h2m : 2 * m < p) (i : ℕ) (hi0 : 0 < i) (hi : i < p - 1) :
    billiardPath p m i ≠ (0, (m : ℤ)) :=
  fun hEq => hi0.ne' (billiardPath_injective p m hp hp4 hm h2m hi.le (Nat.zero_le _) hEq)

/-- Determinism: any sequence satisfying the billiard step conditions agrees with
the billiard path up to index `p - 1`. -/
private theorem eq_billiardPath_of (p m : ℕ) (_hp4 : p % 4 = 1) (hm : 0 < m)
    (h2m : 2 * m < p) (Q : ℕ → ℤ × ℤ) (h0 : Q 0 = (0, (m : ℤ)))
    (hstep : ∀ i < p - 1, bdry p m (Q (i + 1)) ∧ Q (i + 1) ≠ Q i ∧
      (if Even i then (Q (i + 1)).2 = (Q i).2 else (Q (i + 1)).1 = (Q i).1)) :
    ∀ i ≤ p - 1, Q i = billiardPath p m i := by
  intro i
  induction i with
  | zero => intro _; rw [h0, billiardPath_zero]
  | succ i ih =>
    intro hi
    have hi' : i ≤ p - 1 := by omega
    have hQi := ih hi'
    obtain ⟨hbd, hne, hcoord⟩ := hstep i (by omega)
    have hQbd : bdry p m (Q i) := by rw [hQi]; exact billiardPath_bdry p m hm h2m i
    rw [billiardPath_succ]
    by_cases hEv : Even i
    · have hcoord' : (Q (i + 1)).2 = (Q i).2 := by
        rw [ite_eq_left hEv] at hcoord; exact hcoord
      rw [ite_eq_left hEv, ← hQi]
      exact horizPartner_unique p m (Q i) (Q (i + 1)) hQbd hbd hcoord' hne
    · have hcoord' : (Q (i + 1)).1 = (Q i).1 := by
        rw [ite_eq_right hEv] at hcoord; exact hcoord
      rw [ite_eq_right hEv, ← hQi]
      exact vertPartner_unique p m (Q i) (Q (i + 1)) hQbd hbd hcoord' hne

/-- The billiard path is symmetric under swapping coordinates. -/
private theorem billiardPath_symm (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 0 < m) (h2m : 2 * m < p) (i : ℕ) (hi : i ≤ p - 1) :
    billiardPath p m (p - 1 - i) = (billiardPath p m i).swap := by
  have hdet := eq_billiardPath_of p m hp4 hm h2m
    (fun n => (billiardPath p m (p - 1 - n)).swap)
    (congrArg Prod.swap (billiardPath_final p m hp hp4 hm h2m))
    (by
      intro n hn
      obtain ⟨k, hk⟩ : ∃ k, p - 1 - n = k + 1 := ⟨p - 2 - n, by omega⟩
      have hpar : Even k ↔ ¬ Even n := by
        simp only [Nat.even_iff]
        omega
      have hcoord := billiardPath_coord p m k
      simp only [show p - 1 - (n + 1) = k by omega, hk]
      refine ⟨(bdry_swap p m _).mpr (billiardPath_bdry p m hm h2m k), fun hEq => ?_, ?_⟩
      · have h := billiardPath_injective p m hp hp4 hm h2m (by omega) (by omega)
          (Prod.swap_injective hEq)
        omega
      · by_cases hEv : Even n <;> simp only [hpar, hEv, not_true, not_false_iff, ite_true,
          ite_false] at hcoord ⊢ <;> exact hcoord.symm)
  have h := hdet (p - 1 - i) (by omega)
  change (billiardPath p m (p - 1 - (p - 1 - i))).swap = billiardPath p m (p - 1 - i) at h
  rw [show p - 1 - (p - 1 - i) = i by omega] at h
  exact h.symm

/-- A boundary point whose signed coordinate is zero is the starting point. -/
private theorem eq_start_of_kval_eq_zero (p m : ℕ) (hp4 : p % 4 = 1) (_hm : 0 < m)
    (_h2m : 2 * m < p) (q : ℤ × ℤ) (hq : bdry p m q) (hqk : kval p m q = 0) :
    q = (0, (m : ℤ)) := by
  have hb := sgn_mul_bounds p m hp4 q hq
  have hprod0 : sgn m q * q.1 = 0 :=
    int_eq_of_zmod_eq (hqk.trans Int.cast_zero.symm) (by omega) (by omega)
  have hx0 : q.1 = 0 := by
    rcases sgn_cases m q with hs | hs <;> rw [hs] at hprod0 <;> omega
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hq
  apply Prod.ext hx0
  omega

/-- Two boundary points with the same signed coordinate coincide, unless the first
is the starting point. -/
private theorem eq_of_kval_eq (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (hm : 0 < m)
    (h2m : 2 * m < p) (q r : ℤ × ℤ) (hq : bdry p m q) (hr : bdry p m r)
    (hk : kval p m q = kval p m r) (hqA : q ≠ (0, (m : ℤ))) : q = r := by
  have : Fact p.Prime := ⟨hp⟩
  have hbq := sgn_mul_bounds p m hp4 q hq
  have hbr := sgn_mul_bounds p m hp4 r hr
  have heq : sgn m q * q.1 = sgn m r * r.1 := int_eq_of_zmod_eq hk (by omega) (by omega)
  have hx : q.1 = r.1 := by
    have hq0 := bdry_first_bounds p m hp4 q hq
    have hr0 := bdry_first_bounds p m hp4 r hr
    rcases sgn_cases m q with hs | hs <;> rcases sgn_cases m r with hs' | hs' <;>
      rw [hs, hs'] at heq <;> omega
  refine ((vertPartner_or_eq p m q r hq hr hx.symm).resolve_right fun h' => ?_).symm
  have hkv : kval p m r = -kval p m q := by
    rw [h']
    exact kval_vertPartner p m hp4 hm q hq
  have h2 : (2 : ZMod p) * kval p m q = 0 := by linear_combination hk + hkv
  have h2ne : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul (two_mul_cast_ne_zero p m hp hp4 hm h2m)
  exact hqA (eq_start_of_kval_eq_zero p m hp4 hm h2m q hq
    ((mul_eq_zero.mp h2).resolve_left h2ne))

/-- Every boundary point other than the two corners is visited by the billiard
path before the last index. -/
private theorem billiardPath_surj (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 0 < m) (h2m : 2 * m < p) (q : ℤ × ℤ) (hq : bdry p m q)
    (hqA : q ≠ (0, (m : ℤ))) (hqF : q ≠ ((m : ℤ), 0)) :
    ∃ i, 1 ≤ i ∧ i ≤ p - 2 ∧ billiardPath p m i = q := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have : NeZero p := ⟨by omega⟩
  set a : ZMod p := 2 * (m : ZMod p) with ha_def
  have ha0 : a ≠ 0 := two_mul_cast_ne_zero p m hp hp4 hm h2m
  have hvisit : ∀ i, kval p m (billiardPath p m i) = kval p m q → billiardPath p m i = q :=
    fun i h => (eq_of_kval_eq p m hp hp4 hm h2m q _ hq (billiardPath_bdry p m hm h2m i)
      h.symm hqA).symm
  set j0 : ℕ := (kval p m q * a⁻¹).val with hj0_def
  have hj0lt : j0 < p := ZMod.val_lt _
  have hj0eq : ((j0 : ℕ) : ZMod p) * a = kval p m q := by
    rw [hj0_def, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ha0]
  by_cases hjle : j0 ≤ t
  · have hj := hvisit (2 * j0) ((kval_billiardPath_even p m hp4 hm h2m j0).trans hj0eq)
    have hj0ne : j0 ≠ 0 := fun h0 => hqA (by rw [← hj, h0]; rfl)
    have hjne : 2 * j0 ≠ p - 1 := fun h =>
      hqF (by rw [← hj, h, billiardPath_final p m hp hp4 hm h2m])
    exact ⟨2 * j0, by omega, by omega, hj⟩
  · refine ⟨2 * (p - 1 - j0) + 1, by omega, by omega, hvisit _ ?_⟩
    rw [kval_billiardPath_odd p m hp4 hm h2m, show p - 1 - j0 + 1 = p - j0 by omega,
      Nat.cast_sub hj0lt.le]
    simpa using hj0eq

end ArithmeticBilliardsRotatedRectangle

/-- **Arithmetic billiards in a tilted rectangle.** Let $p$ be a prime with $p \equiv 1 \pmod 4$
and let $l$ be an even natural number with $l + 3 \le p$. Put $m = l + 1$ if $2l + 5 \le p$ and
$m = p - (l + 1)$ otherwise, and let $R \subseteq \mathbb{R}^2$ be the convex hull of the four
points $(0, m)$, $(m, 0)$, $(p/2, p/2 - m)$ and $(p/2 - m, p/2)$. Let $L$ be the set of integer
points on the boundary of $R$ other than $(0, m)$ and $(m, 0)$. Call a sequence $P_0, P_1, \ldots$
of integer points a billiard path if $P_0 = (0, m)$ and, for every $i < p - 1$, the point
$P_{i+1}$ lies on the boundary of $R$, differs from $P_i$, and has the same second coordinate as
$P_i$ when $i$ is even and the same first coordinate as $P_i$ when $i$ is odd. Then a billiard
path exists, and every billiard path $P$ maps $\{1, \ldots, p - 2\}$ bijectively onto $L$,
satisfies $P_{p-1} = (m, 0)$, and satisfies $P_{p-1-i} = (y_i, x_i)$ for every $i \le p - 1$,
where $P_i = (x_i, y_i)$.

Source: Yuh Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel
Sequences*, Journal of Integer Sequences 29 (2026), Article 26.3.8, Lemma 16
(`lem:billiards`). -/
public theorem arithmetic_billiards_rotated_rectangle (p l : ℕ) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hl : Even l) (hlp : l + 3 ≤ p) :
    let m : ℕ := if 2 * l + 5 ≤ p then l + 1 else p - (l + 1)
    let c : ℝ := if 2 * l + 5 ≤ p then (p : ℝ) / 2 - (l + 1) else (l + 1 : ℝ) - p / 2
    let R : Set (ℝ × ℝ) :=
      convexHull ℝ {((0 : ℝ), (m : ℝ)), ((m : ℝ), (0 : ℝ)), ((p : ℝ) / 2, c), (c, (p : ℝ) / 2)}
    let L : Set (ℤ × ℤ) :=
      {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ frontier R} \ {((0 : ℤ), (m : ℤ)), ((m : ℤ), (0 : ℤ))}
    let IsPath : (ℕ → ℤ × ℤ) → Prop := fun P =>
      P 0 = (0, (m : ℤ)) ∧ ∀ i < p - 1,
        (((P (i + 1)).1 : ℝ), ((P (i + 1)).2 : ℝ)) ∈ frontier R ∧ P (i + 1) ≠ P i ∧
          if Even i then (P (i + 1)).2 = (P i).2 else (P (i + 1)).1 = (P i).1
    (∃ P, IsPath P) ∧ ∀ P, IsPath P →
      Set.BijOn P (Set.Icc 1 (p - 2)) L ∧ P (p - 1) = ((m : ℤ), 0) ∧
        ∀ i ≤ p - 1, P (p - 1 - i) = (P i).swap := by
  dsimp only
  have hl2 : l % 2 = 0 := Nat.even_iff.mp hl
  set m : ℕ := if 2 * l + 5 ≤ p then l + 1 else p - (l + 1) with hm_def
  set c : ℝ := if 2 * l + 5 ≤ p then (p : ℝ) / 2 - (l + 1) else (l + 1 : ℝ) - p / 2
    with hc_def
  have hm0 : 0 < m := by
    by_cases h : 2 * l + 5 ≤ p <;> simp only [hm_def, h, ite_true, ite_false] <;> omega
  have h2m : 2 * m < p := by
    by_cases h : 2 * l + 5 ≤ p <;> simp only [hm_def, h, ite_true, ite_false] <;> omega
  have hc : c = (p : ℝ) / 2 - (m : ℝ) := by
    by_cases h : 2 * l + 5 ≤ p
    · simp only [hc_def, hm_def, h, ite_true]
      push_cast
      ring
    · have hle : l + 1 ≤ p := by omega
      simp only [hc_def, hm_def, h, ite_false]
      rw [Nat.cast_sub hle]
      push_cast
      ring
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have h2mR : 2 * (m : ℝ) < (p : ℝ) := by exact_mod_cast h2m
  have hfront : ∀ q : ℤ × ℤ,
      ((q.1 : ℝ), (q.2 : ℝ)) ∈ frontier (convexHull ℝ ({((0 : ℝ), (m : ℝ)),
        ((m : ℝ), (0 : ℝ)), ((p : ℝ) / 2, c), (c, (p : ℝ) / 2)} : Set (ℝ × ℝ))) ↔
        ArithmeticBilliardsRotatedRectangle.bdry p m q :=
    fun q => ArithmeticBilliardsRotatedRectangle.mem_frontier_int_iff p m c hmR h2mR hc q
  constructor
  · refine ⟨ArithmeticBilliardsRotatedRectangle.billiardPath p m,
      ArithmeticBilliardsRotatedRectangle.billiardPath_zero p m, fun i hi => ?_⟩
    refine ⟨(hfront _).mpr
      (ArithmeticBilliardsRotatedRectangle.billiardPath_bdry p m hm0 h2m (i + 1)), ?_, ?_⟩
    · intro hEq
      have h := ArithmeticBilliardsRotatedRectangle.billiardPath_injective p m hp hp4 hm0 h2m
        (by omega) (by omega) hEq
      omega
    · exact ArithmeticBilliardsRotatedRectangle.billiardPath_coord p m i
  · intro P hP
    obtain ⟨hP0, hPstep⟩ := hP
    have hdet : ∀ i ≤ p - 1, P i = ArithmeticBilliardsRotatedRectangle.billiardPath p m i := by
      apply ArithmeticBilliardsRotatedRectangle.eq_billiardPath_of p m hp4 hm0 h2m P hP0
      intro i hi
      obtain ⟨hfr, hne, hcoord⟩ := hPstep i hi
      exact ⟨(hfront _).mp hfr, hne, hcoord⟩
    refine ⟨?_, ?_, ?_⟩
    · have hBij : Set.BijOn (ArithmeticBilliardsRotatedRectangle.billiardPath p m)
        (Set.Icc 1 (p - 2))
        ({z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ frontier (convexHull ℝ
          ({((0 : ℝ), (m : ℝ)), ((m : ℝ), (0 : ℝ)), ((p : ℝ) / 2, c),
            (c, (p : ℝ) / 2)} : Set (ℝ × ℝ)))} \
          {((0 : ℤ), (m : ℤ)), ((m : ℤ), (0 : ℤ))}) := by
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [Set.mem_Icc] at hx
          have hbd := ArithmeticBilliardsRotatedRectangle.billiardPath_bdry p m hm0 h2m x
          have hneA : ArithmeticBilliardsRotatedRectangle.billiardPath p m x ≠ (0, (m : ℤ)) :=
            ArithmeticBilliardsRotatedRectangle.billiardPath_ne_start p m hp hp4 hm0 h2m x
              (by omega) (by omega)
          have hneF : ArithmeticBilliardsRotatedRectangle.billiardPath p m x ≠ ((m : ℤ), 0) :=
            ArithmeticBilliardsRotatedRectangle.billiardPath_ne_final p m hp hp4 hm0 h2m x
              (by omega)
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨(hfront _).mpr hbd, hneA, hneF⟩
        · intro x hx y hy hxy
          simp only [Set.mem_Icc] at hx hy
          exact ArithmeticBilliardsRotatedRectangle.billiardPath_injective p m hp hp4 hm0 h2m
            (by omega) (by omega) hxy
        · intro q hq
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
          obtain ⟨hfr, hneA, hneF⟩ := hq
          have hbd := (hfront q).mp hfr
          obtain ⟨i, hi1, hi2, hiq⟩ :=
            ArithmeticBilliardsRotatedRectangle.billiardPath_surj p m hp hp4 hm0 h2m q hbd
              hneA hneF
          exact ⟨i, Set.mem_Icc.mpr ⟨hi1, hi2⟩, hiq⟩
      exact Set.BijOn.congr hBij (fun x hx => by
        simp only [Set.mem_Icc] at hx
        exact (hdet x (by omega)).symm)
    · rw [hdet (p - 1) le_rfl,
        ArithmeticBilliardsRotatedRectangle.billiardPath_final p m hp hp4 hm0 h2m]
    · intro i hi
      rw [hdet (p - 1 - i) (by omega), hdet i hi,
        ArithmeticBilliardsRotatedRectangle.billiardPath_symm p m hp hp4 hm0 h2m i hi]

end

end MetaMathlibExt
