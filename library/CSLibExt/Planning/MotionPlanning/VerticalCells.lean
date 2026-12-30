/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.ConfigurationSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

@[expose] public section

/-!
Supplied trapezoidal decomposition of open free space in the Euclidean plane:
open trapezoid/triangle 2-cells and open vertical-segment 1-cells (walls),
following LaValle, Planning Algorithms, Sec. 6.2.2 ("Defining the vertical
decomposition" and "General position issues"). Part 1: cell model basics
(nonempty, convex, open carriers), unique cell per point, and wall-in-closure
of incident trapezoids.
-/

namespace Cslib.Planning.MotionPlanning


namespace VerticalCells

/-- An affine endomap of `ℝ` preserves affine combinations. -/
lemma affine_combo (f : ℝ →ᵃ[ℝ] ℝ) (a b u v : ℝ) (hab : a + b = 1) :
    f (a * u + b * v) = a * f u + b * f v := by
  have ha : a = 1 - b := by linarith
  conv_lhs => rw [ha]
  rw [← AffineMap.lineMap_apply_ring, AffineMap.apply_lineMap,
    AffineMap.lineMap_apply_ring, ← ha]

/-- Strict inequalities are preserved under convex combinations in `ℝ`. -/
lemma combo_lt {a b u u' v v' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < u') (hv : v < v') : a * u + b * v < a * u' + b * v' := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]
    simpa using hv
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha1 : a = 1 := by linarith
      rw [ha1]
      simpa using hu
    · exact add_lt_add (mul_lt_mul_of_pos_left hu ha') (mul_lt_mul_of_pos_left hv hb')

/-- Every affine endomap of `ℝ` is continuous. -/
lemma affineContinuous (f : ℝ →ᵃ[ℝ] ℝ) : Continuous f := by
  have h : ∀ t : ℝ, f t = f 0 + t * (f 1 - f 0) := by
    intro t
    have h := affine_combo f (1 - t) t 0 1 (by ring)
    simp only [mul_zero, mul_one, zero_add] at h
    rw [h]
    ring
  have hc : Continuous fun t : ℝ => f 0 + t * (f 1 - f 0) :=
    continuous_const.add (continuous_id.mul continuous_const)
  exact hc.congr (fun t => (h t).symm)

/-- Distance from a point to a `!₂` point sharing its second coordinate. -/
lemma dist_mkPoint (t : ℝ) (q : plane) : dist q (!₂[t, q 1] : plane) = |q 0 - t| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq]
  norm_num [Real.sqrt_sq_eq_abs]

/-- Open trapezoid with vertical sides `x = x₁`, `x = x₂` and lower/upper sides on the
affine lines `bot`, `top`; a triangle when the lines meet at exactly one end.
LaValle, Planning Algorithms, Sec. 6.2.2: 2-cells are such open interiors. -/
structure VTrap where
  x₁ : ℝ
  x₂ : ℝ
  bot : ℝ →ᵃ[ℝ] ℝ
  top : ℝ →ᵃ[ℝ] ℝ
  x₁_lt_x₂ : x₁ < x₂
  bot_le_top₁ : bot x₁ ≤ top x₁
  bot_le_top₂ : bot x₂ ≤ top x₂
  nondegenerate : bot x₁ < top x₁ ∨ bot x₂ < top x₂

/-- The open region of the trapezoid/triangle. -/
def VTrap.carrier (T : VTrap) : Set plane :=
  {p | T.x₁ < p 0 ∧ p 0 < T.x₂ ∧ T.bot (p 0) < p 1 ∧ p 1 < T.top (p 0)}
def VTrap.lowerSide (T : VTrap) : Set plane :=
  {p | T.x₁ ≤ p 0 ∧ p 0 ≤ T.x₂ ∧ p 1 = T.bot (p 0)}
def VTrap.upperSide (T : VTrap) : Set plane :=
  {p | T.x₁ ≤ p 0 ∧ p 0 ≤ T.x₂ ∧ p 1 = T.top (p 0)}

/-- Open vertical segment `{x} × (y₁, y₂)`: a 1-cell (wall).
LaValle, Planning Algorithms, Sec. 6.2.2: 1-cells are such open interiors. -/
structure VSeg where
  x : ℝ
  y₁ : ℝ
  y₂ : ℝ
  y₁_lt_y₂ : y₁ < y₂

def VSeg.carrier (s : VSeg) : Set plane := {p | p 0 = s.x ∧ s.y₁ < p 1 ∧ p 1 < s.y₂}

/-- Wall `s` lies on the closed right side of `T` (`T` is left of the wall). -/
def VTrap.HasOnRight (T : VTrap) (s : VSeg) : Prop :=
  T.x₂ = s.x ∧ T.bot T.x₂ ≤ s.y₁ ∧ s.y₂ ≤ T.top T.x₂
/-- Wall `s` lies on the closed left side of `T`. -/
def VTrap.HasOnLeft (T : VTrap) (s : VSeg) : Prop :=
  T.x₁ = s.x ∧ T.bot T.x₁ ≤ s.y₁ ∧ s.y₂ ≤ T.top T.x₁

/-- A supplied trapezoidal decomposition of `F`: a finite cover by pairwise-disjoint
open 2-cells and 1-cells. Incidence/side facts are PROVED later, not fields.
LaValle, Planning Algorithms, Sec. 6.2.2. -/
structure TrapDecomp (F : Set plane) where
  m : ℕ
  k : ℕ
  trap : Fin m → VTrap
  wall : Fin k → VSeg
  pairwise_disjoint :
    Pairwise (Function.onFun Disjoint
      (Sum.elim (fun i => (trap i).carrier) (fun j => (wall j).carrier)))
  iUnion_eq : (⋃ i, (trap i).carrier) ∪ (⋃ j, (wall j).carrier) = F

/-- Index type of the cells of a decomposition: traps (`inl`) and walls (`inr`). -/
def TrapDecomp.Cell {F : Set plane} (D : TrapDecomp F) : Type := Fin D.m ⊕ Fin D.k

/-- Carrier of a cell, by cases. -/
def TrapDecomp.carrier {F : Set plane} (D : TrapDecomp F) : D.Cell → Set plane
  | .inl i => (D.trap i).carrier
  | .inr j => (D.wall j).carrier

/-- The case-split carrier agrees with the `Sum.elim` carrier in `pairwise_disjoint`. -/
lemma TrapDecomp.carrier_eq_elim {F : Set plane} (D : TrapDecomp F) (c : D.Cell) :
    D.carrier c = Sum.elim (fun i => (D.trap i).carrier)
      (fun j => (D.wall j).carrier) c := by
  cases c <;> rfl

/-- Restatement of `pairwise_disjoint` for the case-split carrier. -/
lemma TrapDecomp.carrier_disjoint {F : Set plane} (D : TrapDecomp F) (c₁ c₂ : D.Cell)
    (hne : c₁ ≠ c₂) : Disjoint (D.carrier c₁) (D.carrier c₂) := by
  rw [D.carrier_eq_elim c₁, D.carrier_eq_elim c₂]
  exact D.pairwise_disjoint hne

theorem VTrap.carrier_nonempty (T : VTrap) : T.carrier.Nonempty := by
  have hxm : (T.x₁ + T.x₂) / 2 = 1 / 2 * T.x₁ + 1 / 2 * T.x₂ := by ring
  have hbot : T.bot ((T.x₁ + T.x₂) / 2) = (T.bot T.x₁ + T.bot T.x₂) / 2 := by
    rw [hxm, affine_combo _ _ _ _ _ (by norm_num)]
    ring
  have htop : T.top ((T.x₁ + T.x₂) / 2) = (T.top T.x₁ + T.top T.x₂) / 2 := by
    rw [hxm, affine_combo _ _ _ _ _ (by norm_num)]
    ring
  have hlt : T.bot ((T.x₁ + T.x₂) / 2) < T.top ((T.x₁ + T.x₂) / 2) := by
    rw [hbot, htop]
    rcases T.nondegenerate with h | h
    · have h' := add_lt_add_of_lt_of_le h T.bot_le_top₂
      linarith
    · have h' := add_lt_add_of_le_of_lt T.bot_le_top₁ h
      linarith
  simp only [VTrap.carrier]
  refine ⟨!₂[(T.x₁ + T.x₂) / 2,
    (T.bot ((T.x₁ + T.x₂) / 2) + T.top ((T.x₁ + T.x₂) / 2)) / 2], ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero]
    linarith [T.x₁_lt_x₂]
  · simp only [Matrix.cons_val_zero]
    linarith [T.x₁_lt_x₂]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hlt]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hlt]

theorem VTrap.convex_carrier (T : VTrap) : Convex ℝ T.carrier := by
  intro x hx y hy a b ha hb hab
  simp only [VTrap.carrier] at hx hy ⊢
  obtain ⟨hx1, hx2, hxb, hxt⟩ := hx
  obtain ⟨hy1, hy2, hyb, hyt⟩ := hy
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]
    have h := (convex_Ioi T.x₁) hx1 hy1 ha hb hab
    simpa [Set.mem_Ioi, smul_eq_mul] using h
  · rw [h0]
    have h := (convex_Iio T.x₂) hx2 hy2 ha hb hab
    simpa [Set.mem_Iio, smul_eq_mul] using h
  · rw [h0, h1, affine_combo T.bot a b _ _ hab]
    exact combo_lt ha hb hab hxb hyb
  · rw [h0, h1, affine_combo T.top a b _ _ hab]
    exact combo_lt ha hb hab hxt hyt

theorem VTrap.isOpen_carrier (T : VTrap) : IsOpen T.carrier := by
  have hc0 : Continuous fun p : plane => p 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun p : plane => p 1 := PiLp.continuous_apply 2 _ 1
  have hbot : Continuous fun p : plane => T.bot (p 0) :=
    (affineContinuous T.bot).comp hc0
  have htop : Continuous fun p : plane => T.top (p 0) :=
    (affineContinuous T.top).comp hc0
  have h1 : IsOpen {p : plane | T.x₁ < p 0} := isOpen_lt continuous_const hc0
  have h2 : IsOpen {p : plane | p 0 < T.x₂} := isOpen_lt hc0 continuous_const
  have h3 : IsOpen {p : plane | T.bot (p 0) < p 1} := isOpen_lt hbot hc1
  have h4 : IsOpen {p : plane | p 1 < T.top (p 0)} := isOpen_lt hc1 htop
  simp only [VTrap.carrier, Set.ofPred_and]
  exact h1.and (h2.and (h3.and h4))

theorem VSeg.carrier_nonempty (s : VSeg) : s.carrier.Nonempty := by
  simp only [VSeg.carrier]
  refine ⟨!₂[s.x, (s.y₁ + s.y₂) / 2], ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [s.y₁_lt_y₂]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [s.y₁_lt_y₂]

theorem VSeg.convex_carrier (s : VSeg) : Convex ℝ s.carrier := by
  intro x hx y hy a b ha hb hab
  simp only [VSeg.carrier] at hx hy ⊢
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, hx0, hy0, ← add_mul, hab, one_mul]
  · rw [h1]
    have h := (convex_Ioi s.y₁) hx1 hy1 ha hb hab
    simpa [Set.mem_Ioi, smul_eq_mul] using h
  · rw [h1]
    have h := (convex_Iio s.y₂) hx2 hy2 ha hb hab
    simpa [Set.mem_Iio, smul_eq_mul] using h

theorem TrapDecomp.existsUnique_cell {F : Set plane} (D : TrapDecomp F) (p : plane) (hp : p ∈ F) :
    ∃! c : D.Cell, p ∈ D.carrier c := by
  have huniq : ∀ {c₁ c₂ : D.Cell}, p ∈ D.carrier c₁ → p ∈ D.carrier c₂ → c₁ = c₂ := by
    intro c₁ c₂ h₁ h₂
    by_contra hne
    have hd := D.carrier_disjoint c₁ c₂ hne
    exact (Set.disjoint_left.mp hd h₁) h₂
  rw [← D.iUnion_eq] at hp
  simp only [Set.mem_union, Set.mem_iUnion] at hp
  obtain (⟨i, hi⟩ | ⟨j, hj⟩) := hp
  · exact ⟨.inl i, hi, fun c hc => huniq hc hi⟩
  · exact ⟨.inr j, hj, fun c hc => huniq hc hj⟩

theorem TrapDecomp.cell_nonempty {F : Set plane} (D : TrapDecomp F) (c : D.Cell) :
    (D.carrier c).Nonempty := by
  cases c with
  | inl i => exact (D.trap i).carrier_nonempty
  | inr j => exact (D.wall j).carrier_nonempty

/-- If `T.bot x₀ < y < T.top x₀`, then `!₂[x, y] ∈ T.carrier` for every `x` in
`(T.x₁, T.x₂)` close enough to `x₀`. -/
private lemma VTrap.eventually_mem_carrier (T : VTrap) {x₀ y : ℝ} (hb : T.bot x₀ < y)
    (ht : y < T.top x₀) :
    ∀ᶠ x in nhdsWithin x₀ (Set.Ioo T.x₁ T.x₂), (!₂[x, y] : plane) ∈ T.carrier := by
  have hbot := (affineContinuous T.bot).continuousAt.eventually_lt continuousAt_const hb
  have htop := continuousAt_const.eventually_lt (affineContinuous T.top).continuousAt ht
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hbot.and htop)] with x hx hxy
  exact ⟨hx.1, hx.2, hxy.1, hxy.2⟩

/-- A point `p` with `T.x₁ ≤ p 0 ≤ T.x₂` and `T.bot (p 0) < p 1 < T.top (p 0)` lies in
the closure of `T.carrier`. -/
private lemma VTrap.mem_closure_carrier (T : VTrap) {p : plane} (h₁ : T.x₁ ≤ p 0) (h₂ : p 0 ≤ T.x₂)
    (hb : T.bot (p 0) < p 1) (ht : p 1 < T.top (p 0)) : p ∈ closure T.carrier := by
  have hne : (nhdsWithin (p 0) (Set.Ioo T.x₁ T.x₂)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo T.x₁_lt_x₂.ne]
    exact ⟨h₁, h₂⟩
  have hp : (!₂[p 0, p 1] : plane) = p := by ext i; fin_cases i <;> rfl
  have hcont : Continuous fun x : ℝ => (!₂[x, p 1] : plane) := by fun_prop
  exact mem_closure_of_tendsto ((hcont.tendsto' (p 0) p hp).mono_left nhdsWithin_le_nhds)
    (T.eventually_mem_carrier hb ht)

theorem TrapDecomp.wall_subset_closure_of_hasOnRight {F : Set plane} (D : TrapDecomp F)
    {i : Fin D.m} {j : Fin D.k} (h : (D.trap i).HasOnRight (D.wall j)) :
    (D.wall j).carrier ⊆ closure (D.trap i).carrier := by
  obtain ⟨hx, hbot, htop⟩ := h
  intro q hq
  simp only [VSeg.carrier] at hq
  obtain ⟨hq0, hqy1, hqy2⟩ := hq
  have hq0' : q 0 = (D.trap i).x₂ := by rw [hq0, hx]
  -- The wall carrier is open, so the endpoint cases `q 1 = s.y₁`/`q 1 = s.y₂` are
  -- excluded: the strict `s.y₁ < q 1 < s.y₂` below leaves a positive buffer to the
  -- trapezoid's lower/upper sides at the wall line.
  rw [← hq0'] at hbot htop
  exact (D.trap i).mem_closure_carrier (by rw [hq0']; exact (D.trap i).x₁_lt_x₂.le)
    hq0'.le (lt_of_le_of_lt hbot hqy1) (lt_of_lt_of_le hqy2 htop)

theorem TrapDecomp.wall_subset_closure_of_hasOnLeft {F : Set plane} (D : TrapDecomp F)
    {i : Fin D.m} {j : Fin D.k} (h : (D.trap i).HasOnLeft (D.wall j)) :
    (D.wall j).carrier ⊆ closure (D.trap i).carrier := by
  obtain ⟨hx, hbot, htop⟩ := h
  intro q hq
  simp only [VSeg.carrier] at hq
  obtain ⟨hq0, hqy1, hqy2⟩ := hq
  have hq0' : q 0 = (D.trap i).x₁ := by rw [hq0, hx]
  -- The wall carrier is open, so the endpoint cases `q 1 = s.y₁`/`q 1 = s.y₂` are
  -- excluded: the strict `s.y₁ < q 1 < s.y₂` below leaves a positive buffer to the
  -- trapezoid's lower/upper sides at the wall line.
  rw [← hq0'] at hbot htop
  exact (D.trap i).mem_closure_carrier hq0'.ge
    (by rw [hq0']; exact (D.trap i).x₁_lt_x₂.le) (lt_of_le_of_lt hbot hqy1)
    (lt_of_lt_of_le hqy2 htop)

/-- On the open `x`-interval the upper side is strictly above the lower side.
LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem VTrap.interior_bot_lt_top (T : VTrap) (x : ℝ) (hx₁ : T.x₁ < x)
    (hx₂ : x < T.x₂) : T.bot x < T.top x := by
  have hw : 0 < T.x₂ - T.x₁ := sub_pos.mpr T.x₁_lt_x₂
  have hwne : T.x₂ - T.x₁ ≠ 0 := ne_of_gt hw
  have ha_pos : 0 < (T.x₂ - x) / (T.x₂ - T.x₁) := div_pos (by linarith) hw
  have hb_pos : 0 < (x - T.x₁) / (T.x₂ - T.x₁) := div_pos (by linarith) hw
  have hab : (T.x₂ - x) / (T.x₂ - T.x₁) + (x - T.x₁) / (T.x₂ - T.x₁) = 1 := by
    rw [← add_div]
    have hnum : T.x₂ - x + (x - T.x₁) = T.x₂ - T.x₁ := by ring
    rw [hnum, div_self hwne]
  have hxeq : (T.x₂ - x) / (T.x₂ - T.x₁) * T.x₁
      + (x - T.x₁) / (T.x₂ - T.x₁) * T.x₂ = x := by
    field_simp
    ring
  have hbot := affine_combo T.bot _ _ T.x₁ T.x₂ hab
  have htop := affine_combo T.top _ _ T.x₁ T.x₂ hab
  rw [hxeq] at hbot htop
  rcases T.nondegenerate with h | h
  · rw [hbot, htop]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha_pos)
      (mul_le_mul_of_nonneg_left T.bot_le_top₂ (le_of_lt hb_pos))
  · rw [hbot, htop]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left T.bot_le_top₁ (le_of_lt ha_pos))
      (mul_lt_mul_of_pos_left h hb_pos)

/-- Distance between `!₂` points sharing the first coordinate. -/
lemma dist_mkPoint_left (x a b : ℝ) :
    dist (!₂[x, a] : plane) (!₂[x, b] : plane) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq]
  norm_num [Real.sqrt_sq_eq_abs]

/-- Distance from a `!₂` point sharing a point's first coordinate. -/
lemma dist_mkPoint_fst (y : ℝ) (q : plane) :
    dist (!₂[q 0, y] : plane) q = |y - q 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq]
  norm_num [Real.sqrt_sq_eq_abs]

/-- A trapezoid carrier is contained in the decomposed set. -/
theorem TrapDecomp.trap_carrier_subset {F : Set plane} (D : TrapDecomp F) (i : Fin D.m) :
    (D.trap i).carrier ⊆ F := by
  intro p hp
  rw [← D.iUnion_eq]
  simp only [Set.mem_union, Set.mem_iUnion]
  exact Or.inl ⟨i, hp⟩

/-- A wall carrier is contained in the decomposed set. -/
theorem TrapDecomp.wall_carrier_subset {F : Set plane} (D : TrapDecomp F) (j : Fin D.k) :
    (D.wall j).carrier ⊆ F := by
  intro p hp
  rw [← D.iUnion_eq]
  simp only [Set.mem_union, Set.mem_iUnion]
  exact Or.inr ⟨j, hp⟩

/-- At an interior abscissa off the walls, neither endpoint of the vertical
section of a trapezoid belongs to the decomposed set. -/
private lemma TrapDecomp.side_generic_not_mem {F : Set plane} (D : TrapDecomp F)
    (i : Fin D.m) (q : plane) (hq : q 1 ∈ ({(D.trap i).bot (q 0), (D.trap i).top (q 0)} : Set ℝ))
    (hx₁ : (D.trap i).x₁ < q 0) (hx₂ : q 0 < (D.trap i).x₂)
    (hwall : ∀ j : Fin D.k, q 0 ≠ (D.wall j).x) : q ∉ F := by
  rw [← frontier_Ioo ((D.trap i).interior_bot_lt_top _ hx₁ hx₂), isOpen_Ioo.frontier_eq] at hq
  intro hF
  obtain ⟨c, hc, -⟩ := D.existsUnique_cell q hF
  cases c with
  | inl i' =>
    have hc' : q ∈ (D.trap i').carrier := hc
    have hne : i ≠ i' := by
      rintro rfl
      exact hq.2 hc'.2.2
    -- The open vertical section of the other trapezoid would meet this one.
    obtain ⟨y, hy', hy⟩ := mem_closure_iff.mp hq.1
      (Set.Ioo ((D.trap i').bot (q 0)) ((D.trap i').top (q 0))) isOpen_Ioo hc'.2.2
    have hd := D.carrier_disjoint (.inl i) (.inl i') (fun h => hne (Sum.inl_injective h))
    exact (Set.disjoint_left.mp hd) (a := !₂[q 0, y]) ⟨hx₁, hx₂, hy⟩ ⟨hc'.1, hc'.2.1, hy'⟩
  | inr j =>
    have hw : q ∈ (D.wall j).carrier := hc
    exact hwall j hw.1

/-- A lower-side point strictly inside the `x`-range and off every wall line is in no
cell, hence outside `F`. LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem TrapDecomp.lowerSide_generic_not_mem {F : Set plane} (D : TrapDecomp F)
    (i : Fin D.m) (q : plane) (hq : q ∈ (D.trap i).lowerSide)
    (hx₁ : (D.trap i).x₁ < q 0) (hx₂ : q 0 < (D.trap i).x₂)
    (hwall : ∀ j : Fin D.k, q 0 ≠ (D.wall j).x) : q ∉ F := by
  exact D.side_generic_not_mem i q (Or.inl hq.2.2) hx₁ hx₂ hwall

/-- On an affine graph over the closed span of `T`, points over the open span
and off all wall lines occur arbitrarily close to any given point. -/
private lemma TrapDecomp.exists_affine_generic_near {F : Set plane} (D : TrapDecomp F)
    (T : VTrap) (f : ℝ →ᵃ[ℝ] ℝ) (p : plane) (hp : T.x₁ ≤ p 0 ∧ p 0 ≤ T.x₂ ∧ p 1 = f (p 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ Set.Ioo T.x₁ T.x₂, dist (!₂[x, f x] : plane) p < δ ∧
      ∀ j : Fin D.k, x ≠ (D.wall j).x := by
  obtain ⟨hp₁, hp₂, hpy⟩ := hp
  have hgraph : Continuous fun x : ℝ => (!₂[x, f x] : plane) := by
    have hf := affineContinuous f
    fun_prop
  have heq : (!₂[p 0, f (p 0)] : plane) = p := by
    rw [← hpy]
    ext i
    fin_cases i <;> rfl
  obtain ⟨ρ, hρ, hdist⟩ := Metric.continuousAt_iff.mp (hgraph.continuousAt (x := p 0)) δ hδ
  have hI : max T.x₁ (p 0 - ρ) < min T.x₂ (p 0 + ρ) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨T.x₁_lt_x₂, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨x, hx, havoid⟩ := (Set.Ioo_infinite hI).exists_notMem_finite
    (Set.finite_range fun j : Fin D.k => (D.wall j).x)
  obtain ⟨hx₁, hlo⟩ := max_lt_iff.mp hx.1
  obtain ⟨hx₂, hhi⟩ := lt_min_iff.mp hx.2
  refine ⟨x, ⟨hx₁, hx₂⟩, ?_, fun j hj => havoid ⟨j, hj.symm⟩⟩
  have hxρ : dist x (p 0) < ρ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  simpa only [heq] using hdist hxρ

/-- Near any lower-side point there are generic lower-side points: strictly inside
the `x`-range and off every wall line. LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem TrapDecomp.exists_lowerSide_generic_near {F : Set plane} (D : TrapDecomp F)
    (i : Fin D.m) (p : plane) (hp : p ∈ (D.trap i).lowerSide) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : plane, q ∈ (D.trap i).lowerSide ∧ dist q p < δ ∧
      (D.trap i).x₁ < q 0 ∧ q 0 < (D.trap i).x₂ ∧ ∀ j : Fin D.k, q 0 ≠ (D.wall j).x := by
  obtain ⟨x, hx, hd, hw⟩ := D.exists_affine_generic_near (D.trap i) (D.trap i).bot p hp hδ
  exact ⟨!₂[x, (D.trap i).bot x], ⟨hx.1.le, hx.2.le, rfl⟩, hd, hx.1, hx.2, hw⟩

theorem TrapDecomp.lowerSide_disjoint {F : Set plane} (D : TrapDecomp F) (hF : IsOpen F)
    (i : Fin D.m) : Disjoint (D.trap i).lowerSide F := by
  rw [Set.disjoint_left]
  intro p hp hpF
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF p hpF
  obtain ⟨q, hqside, hqdist, hqx1, hqx2, hqavoid⟩ :=
    D.exists_lowerSide_generic_near i p hp ε hε
  have hqF : q ∈ F := hball (Metric.mem_ball.mpr hqdist)
  exact (D.lowerSide_generic_not_mem i q hqside hqx1 hqx2 hqavoid) hqF

/-- An upper-side point strictly inside the `x`-range and off every wall line is in no
cell, hence outside `F`. LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem TrapDecomp.upperSide_generic_not_mem {F : Set plane} (D : TrapDecomp F)
    (i : Fin D.m) (q : plane) (hq : q ∈ (D.trap i).upperSide)
    (hx₁ : (D.trap i).x₁ < q 0) (hx₂ : q 0 < (D.trap i).x₂)
    (hwall : ∀ j : Fin D.k, q 0 ≠ (D.wall j).x) : q ∉ F := by
  exact D.side_generic_not_mem i q (Or.inr hq.2.2) hx₁ hx₂ hwall

/-- Near any upper-side point there are generic upper-side points: strictly inside
the `x`-range and off every wall line. LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem TrapDecomp.exists_upperSide_generic_near {F : Set plane} (D : TrapDecomp F)
    (i : Fin D.m) (p : plane) (hp : p ∈ (D.trap i).upperSide) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : plane, q ∈ (D.trap i).upperSide ∧ dist q p < δ ∧
      (D.trap i).x₁ < q 0 ∧ q 0 < (D.trap i).x₂ ∧ ∀ j : Fin D.k, q 0 ≠ (D.wall j).x := by
  obtain ⟨x, hx, hd, hw⟩ := D.exists_affine_generic_near (D.trap i) (D.trap i).top p hp hδ
  exact ⟨!₂[x, (D.trap i).top x], ⟨hx.1.le, hx.2.le, rfl⟩, hd, hx.1, hx.2, hw⟩

theorem TrapDecomp.upperSide_disjoint {F : Set plane} (D : TrapDecomp F) (hF : IsOpen F)
    (i : Fin D.m) : Disjoint (D.trap i).upperSide F := by
  rw [Set.disjoint_left]
  intro p hp hpF
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF p hpF
  obtain ⟨q, hqside, hqdist, hqx1, hqx2, hqavoid⟩ :=
    D.exists_upperSide_generic_near i p hp ε hε
  have hqF : q ∈ F := hball (Metric.mem_ball.mpr hqdist)
  exact (D.upperSide_generic_not_mem i q hqside hqx1 hqx2 hqavoid) hqF

/-- The closure of a trapezoid carrier lies in the closed trapezoid.
LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem TrapDecomp.closure_carrier_subset_closedTrap {F : Set plane} (D : TrapDecomp F)
    (i : Fin D.m) :
    closure (D.trap i).carrier ⊆
      {p | (D.trap i).x₁ ≤ p 0 ∧ p 0 ≤ (D.trap i).x₂ ∧
        (D.trap i).bot (p 0) ≤ p 1 ∧ p 1 ≤ (D.trap i).top (p 0)} := by
  refine closure_minimal ?_ ?_
  · intro p hp
    simp only [VTrap.carrier] at hp
    simp only [Set.mem_ofPred_eq]
    obtain ⟨hx1, hx2, hbot, htop⟩ := hp
    exact ⟨le_of_lt hx1, le_of_lt hx2, le_of_lt hbot, le_of_lt htop⟩
  · have hc0 : Continuous fun p : plane => p 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun p : plane => p 1 := PiLp.continuous_apply 2 _ 1
    have hbot : Continuous fun p : plane => (D.trap i).bot (p 0) :=
      (affineContinuous (D.trap i).bot).comp hc0
    have htop : Continuous fun p : plane => (D.trap i).top (p 0) :=
      (affineContinuous (D.trap i).top).comp hc0
    have h1 : IsClosed {p : plane | (D.trap i).x₁ ≤ p 0} :=
      isClosed_le continuous_const hc0
    have h2 : IsClosed {p : plane | p 0 ≤ (D.trap i).x₂} :=
      isClosed_le hc0 continuous_const
    have h3 : IsClosed {p : plane | (D.trap i).bot (p 0) ≤ p 1} :=
      isClosed_le hbot hc1
    have h4 : IsClosed {p : plane | p 1 ≤ (D.trap i).top (p 0)} :=
      isClosed_le hc1 htop
    exact h1.and (h2.and (h3.and h4))

/-- A point of `F` on the open right side of a trapezoid lies in an incident wall.
LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem TrapDecomp.mem_wall_of_mem_closure_rightSide {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) (i : Fin D.m) (p : plane) (hp0 : p 0 = (D.trap i).x₂)
    (hbot : (D.trap i).bot (p 0) < p 1) (htop : p 1 < (D.trap i).top (p 0))
    (hpF : p ∈ F) :
    ∃ j : Fin D.k, ((D.trap i).HasOnRight (D.wall j) ∨ (D.trap i).HasOnLeft (D.wall j)) ∧
      p ∈ (D.wall j).carrier := by
  have hclos := (D.trap i).mem_closure_carrier
    (by rw [hp0]; exact (D.trap i).x₁_lt_x₂.le) hp0.le hbot htop
  rw [hp0] at hbot htop
  obtain ⟨c, hc, -⟩ := D.existsUnique_cell p hpF
  cases c with
  | inl i' =>
    have hc' : p ∈ (D.trap i').carrier := hc
    exfalso
    obtain ⟨r, hr_mem_i', hr_mem_i⟩ :=
      mem_closure_iff.mp hclos _ (D.trap i').isOpen_carrier hc'
    by_cases heq : i' = i
    · subst heq
      simp only [VTrap.carrier] at hc'
      obtain ⟨_, hpx2', _, _⟩ := hc'
      linarith
    · have hne : (Sum.inl i : D.Cell) ≠ Sum.inl i' := by
        intro h
        simp only [Sum.inl.injEq] at h
        exact heq h.symm
      have hd := D.carrier_disjoint (Sum.inl i) (Sum.inl i') hne
      exact (Set.disjoint_left.mp hd hr_mem_i) hr_mem_i'
  | inr j =>
    have hcmem : p ∈ (D.wall j).carrier := hc
    have hc' : p ∈ (D.wall j).carrier := hc
    simp only [VSeg.carrier] at hc'
    obtain ⟨hq0, hqy1, hqy2⟩ := hc'
    have hwx : (D.wall j).x = (D.trap i).x₂ := by
      rw [← hq0]
      exact hp0
    have hlow : (D.trap i).bot ((D.trap i).x₂) ≤ (D.wall j).y₁ := by
      by_contra hcon
      have hcon : (D.wall j).y₁ < (D.trap i).bot ((D.trap i).x₂) := lt_of_not_ge hcon
      have hcorner_wall : (!₂[(D.trap i).x₂, (D.trap i).bot ((D.trap i).x₂)] : plane) ∈
          (D.wall j).carrier := by
        simp only [VSeg.carrier]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact hwx.symm
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact hcon
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
      have hcorner_side : (!₂[(D.trap i).x₂, (D.trap i).bot ((D.trap i).x₂)] : plane) ∈
          (D.trap i).lowerSide := by
        simp only [VTrap.lowerSide]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact le_of_lt (D.trap i).x₁_lt_x₂
        · simp only [Matrix.cons_val_zero]
          exact le_rfl
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcornerF : (!₂[(D.trap i).x₂, (D.trap i).bot ((D.trap i).x₂)] : plane) ∈ F :=
        D.wall_carrier_subset j hcorner_wall
      exact (Set.disjoint_left.mp (D.lowerSide_disjoint hF i) hcorner_side) hcornerF
    have hhigh : (D.wall j).y₂ ≤ (D.trap i).top ((D.trap i).x₂) := by
      by_contra hcon
      have hcon : (D.trap i).top ((D.trap i).x₂) < (D.wall j).y₂ := lt_of_not_ge hcon
      have hcorner_wall : (!₂[(D.trap i).x₂, (D.trap i).top ((D.trap i).x₂)] : plane) ∈
          (D.wall j).carrier := by
        simp only [VSeg.carrier]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact hwx.symm
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact hcon
      have hcorner_side : (!₂[(D.trap i).x₂, (D.trap i).top ((D.trap i).x₂)] : plane) ∈
          (D.trap i).upperSide := by
        simp only [VTrap.upperSide]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact le_of_lt (D.trap i).x₁_lt_x₂
        · simp only [Matrix.cons_val_zero]
          exact le_rfl
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcornerF : (!₂[(D.trap i).x₂, (D.trap i).top ((D.trap i).x₂)] : plane) ∈ F :=
        D.wall_carrier_subset j hcorner_wall
      exact (Set.disjoint_left.mp (D.upperSide_disjoint hF i) hcorner_side) hcornerF
    exact ⟨j, Or.inl ⟨hwx.symm, hlow, hhigh⟩, hcmem⟩

/-- A point of `F` on the open left side of a trapezoid lies in an incident wall.
LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem TrapDecomp.mem_wall_of_mem_closure_leftSide {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) (i : Fin D.m) (p : plane) (hp0 : p 0 = (D.trap i).x₁)
    (hbot : (D.trap i).bot (p 0) < p 1) (htop : p 1 < (D.trap i).top (p 0))
    (hpF : p ∈ F) :
    ∃ j : Fin D.k, ((D.trap i).HasOnRight (D.wall j) ∨ (D.trap i).HasOnLeft (D.wall j)) ∧
      p ∈ (D.wall j).carrier := by
  have hclos := (D.trap i).mem_closure_carrier
    hp0.ge (by rw [hp0]; exact (D.trap i).x₁_lt_x₂.le) hbot htop
  rw [hp0] at hbot htop
  obtain ⟨c, hc, -⟩ := D.existsUnique_cell p hpF
  cases c with
  | inl i' =>
    have hc' : p ∈ (D.trap i').carrier := hc
    exfalso
    obtain ⟨r, hr_mem_i', hr_mem_i⟩ :=
      mem_closure_iff.mp hclos _ (D.trap i').isOpen_carrier hc'
    by_cases heq : i' = i
    · subst heq
      simp only [VTrap.carrier] at hc'
      obtain ⟨hpx1', _, _, _⟩ := hc'
      linarith
    · have hne : (Sum.inl i : D.Cell) ≠ Sum.inl i' := by
        intro h
        simp only [Sum.inl.injEq] at h
        exact heq h.symm
      have hd := D.carrier_disjoint (Sum.inl i) (Sum.inl i') hne
      exact (Set.disjoint_left.mp hd hr_mem_i) hr_mem_i'
  | inr j =>
    have hcmem : p ∈ (D.wall j).carrier := hc
    have hc' : p ∈ (D.wall j).carrier := hc
    simp only [VSeg.carrier] at hc'
    obtain ⟨hq0, hqy1, hqy2⟩ := hc'
    have hwx : (D.wall j).x = (D.trap i).x₁ := by
      rw [← hq0]
      exact hp0
    have hlow : (D.trap i).bot ((D.trap i).x₁) ≤ (D.wall j).y₁ := by
      by_contra hcon
      have hcon : (D.wall j).y₁ < (D.trap i).bot ((D.trap i).x₁) := lt_of_not_ge hcon
      have hcorner_wall : (!₂[(D.trap i).x₁, (D.trap i).bot ((D.trap i).x₁)] : plane) ∈
          (D.wall j).carrier := by
        simp only [VSeg.carrier]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact hwx.symm
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact hcon
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
      have hcorner_side : (!₂[(D.trap i).x₁, (D.trap i).bot ((D.trap i).x₁)] : plane) ∈
          (D.trap i).lowerSide := by
        simp only [VTrap.lowerSide]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact le_rfl
        · simp only [Matrix.cons_val_zero]
          exact le_of_lt (D.trap i).x₁_lt_x₂
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcornerF : (!₂[(D.trap i).x₁, (D.trap i).bot ((D.trap i).x₁)] : plane) ∈ F :=
        D.wall_carrier_subset j hcorner_wall
      exact (Set.disjoint_left.mp (D.lowerSide_disjoint hF i) hcorner_side) hcornerF
    have hhigh : (D.wall j).y₂ ≤ (D.trap i).top ((D.trap i).x₁) := by
      by_contra hcon
      have hcon : (D.trap i).top ((D.trap i).x₁) < (D.wall j).y₂ := lt_of_not_ge hcon
      have hcorner_wall : (!₂[(D.trap i).x₁, (D.trap i).top ((D.trap i).x₁)] : plane) ∈
          (D.wall j).carrier := by
        simp only [VSeg.carrier]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact hwx.symm
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact hcon
      have hcorner_side : (!₂[(D.trap i).x₁, (D.trap i).top ((D.trap i).x₁)] : plane) ∈
          (D.trap i).upperSide := by
        simp only [VTrap.upperSide]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact le_rfl
        · simp only [Matrix.cons_val_zero]
          exact le_of_lt (D.trap i).x₁_lt_x₂
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcornerF : (!₂[(D.trap i).x₁, (D.trap i).top ((D.trap i).x₁)] : plane) ∈ F :=
        D.wall_carrier_subset j hcorner_wall
      exact (Set.disjoint_left.mp (D.upperSide_disjoint hF i) hcorner_side) hcornerF
    exact ⟨j, Or.inr ⟨hwx.symm, hlow, hhigh⟩, hcmem⟩

theorem TrapDecomp.closure_carrier_inter_subset {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) (i : Fin D.m) :
    closure (D.trap i).carrier ∩ F ⊆ (D.trap i).carrier ∪
      ⋃ (j : Fin D.k) (_ : (D.trap i).HasOnRight (D.wall j) ∨ (D.trap i).HasOnLeft (D.wall j)),
        (D.wall j).carrier := by
  intro p hp
  simp only [Set.mem_inter_iff, Set.mem_union] at hp ⊢
  obtain ⟨hpclo, hpF⟩ := hp
  have hmem := D.closure_carrier_subset_closedTrap i hpclo
  simp only [Set.mem_ofPred_eq] at hmem
  obtain ⟨hpx1, hpx2, hpbot, hptop⟩ := hmem
  rcases lt_or_ge (D.trap i).x₁ (p 0) with hx1lt | hx1le
  · rcases lt_or_ge (p 0) (D.trap i).x₂ with hx2lt | hx2le
    · rcases lt_or_ge ((D.trap i).bot (p 0)) (p 1) with hyblt | hyble
      · rcases lt_or_ge (p 1) ((D.trap i).top (p 0)) with hytlt | hytle
        · exact Or.inl ⟨hx1lt, hx2lt, hyblt, hytlt⟩
        · exfalso
          have heq : p 1 = (D.trap i).top (p 0) := le_antisymm hptop hytle
          have hside : p ∈ (D.trap i).upperSide := ⟨hpx1, hpx2, heq⟩
          exact (Set.disjoint_left.mp (D.upperSide_disjoint hF i) hside) hpF
      · exfalso
        have heq : p 1 = (D.trap i).bot (p 0) := le_antisymm hyble hpbot
        have hside : p ∈ (D.trap i).lowerSide := ⟨hpx1, hpx2, heq⟩
        exact (Set.disjoint_left.mp (D.lowerSide_disjoint hF i) hside) hpF
    · have hp0 : p 0 = (D.trap i).x₂ := le_antisymm hpx2 hx2le
      rcases lt_or_ge ((D.trap i).bot (p 0)) (p 1) with hyblt | hyble
      · rcases lt_or_ge (p 1) ((D.trap i).top (p 0)) with hytlt | hytle
        · right
          simp only [Set.mem_iUnion]
          obtain ⟨j, hj, hmem⟩ :=
            D.mem_wall_of_mem_closure_rightSide hF i p hp0 hyblt hytlt hpF
          exact ⟨j, hj, hmem⟩
        · exfalso
          have heq : p 1 = (D.trap i).top (p 0) := le_antisymm hptop hytle
          have hside : p ∈ (D.trap i).upperSide := ⟨hpx1, hpx2, heq⟩
          exact (Set.disjoint_left.mp (D.upperSide_disjoint hF i) hside) hpF
      · exfalso
        have heq : p 1 = (D.trap i).bot (p 0) := le_antisymm hyble hpbot
        have hside : p ∈ (D.trap i).lowerSide := ⟨hpx1, hpx2, heq⟩
        exact (Set.disjoint_left.mp (D.lowerSide_disjoint hF i) hside) hpF
  · have hp0 : p 0 = (D.trap i).x₁ := le_antisymm hx1le hpx1
    rcases lt_or_ge ((D.trap i).bot (p 0)) (p 1) with hyblt | hyble
    · rcases lt_or_ge (p 1) ((D.trap i).top (p 0)) with hytlt | hytle
      · right
        simp only [Set.mem_iUnion]
        obtain ⟨j, hj, hmem⟩ :=
          D.mem_wall_of_mem_closure_leftSide hF i p hp0 hyblt hytlt hpF
        exact ⟨j, hj, hmem⟩
      · exfalso
        have heq : p 1 = (D.trap i).top (p 0) := le_antisymm hptop hytle
        have hside : p ∈ (D.trap i).upperSide := ⟨hpx1, hpx2, heq⟩
        exact (Set.disjoint_left.mp (D.upperSide_disjoint hF i) hside) hpF
    · exfalso
      have heq : p 1 = (D.trap i).bot (p 0) := le_antisymm hyble hpbot
      have hside : p ∈ (D.trap i).lowerSide := ⟨hpx1, hpx2, heq⟩
      exact (Set.disjoint_left.mp (D.lowerSide_disjoint hF i) hside) hpF

/-- Neither endpoint of a wall can lie in a cell: its open vertical section
would have to meet the wall. -/
private lemma TrapDecomp.wall_endpoint_not_mem {F : Set plane} (D : TrapDecomp F)
    (j : Fin D.k) {y : ℝ} (hy : y ∈ ({(D.wall j).y₁, (D.wall j).y₂} : Set ℝ)) :
    (!₂[(D.wall j).x, y] : plane) ∉ F := by
  rw [← frontier_Ioo (D.wall j).y₁_lt_y₂, isOpen_Ioo.frontier_eq] at hy
  intro hF
  obtain ⟨c, hc, -⟩ := D.existsUnique_cell _ hF
  have hne : Sum.inr j ≠ c := by
    rintro rfl
    have hw : (!₂[(D.wall j).x, y] : plane) ∈ (D.wall j).carrier := hc
    exact hy.2 hw.2
  have hd := D.carrier_disjoint (.inr j) c hne
  cases c with
  | inl i =>
    have hi : (!₂[(D.wall j).x, y] : plane) ∈ (D.trap i).carrier := hc
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hy.1
      (Set.Ioo ((D.trap i).bot (D.wall j).x) ((D.trap i).top (D.wall j).x)) isOpen_Ioo hi.2.2
    exact (Set.disjoint_left.mp hd) (a := !₂[(D.wall j).x, z]) ⟨rfl, hz⟩ ⟨hi.1, hi.2.1, hz'⟩
  | inr j' =>
    have hj' : (!₂[(D.wall j).x, y] : plane) ∈ (D.wall j').carrier := hc
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hy.1
      (Set.Ioo (D.wall j').y₁ (D.wall j').y₂) isOpen_Ioo hj'.2
    exact (Set.disjoint_left.mp hd) (a := !₂[(D.wall j).x, z]) ⟨rfl, hz⟩ ⟨hj'.1, hz'⟩

/-- A wall's lower endpoint is outside `F`.
LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem TrapDecomp.wall_lower_endpoint_not_mem {F : Set plane} (D : TrapDecomp F)
    (j : Fin D.k) :
    (!₂[(D.wall j).x, (D.wall j).y₁] : plane) ∉ F := by
  exact D.wall_endpoint_not_mem j (Or.inl rfl)

/-- A wall's upper endpoint is outside `F`.
LaValle, Planning Algorithms, Sec. 6.2.2. -/
theorem TrapDecomp.wall_upper_endpoint_not_mem {F : Set plane} (D : TrapDecomp F)
    (j : Fin D.k) :
    (!₂[(D.wall j).x, (D.wall j).y₂] : plane) ∉ F := by
  exact D.wall_endpoint_not_mem j (Or.inr rfl)

theorem TrapDecomp.wall_endpoints_not_mem {F : Set plane} (D : TrapDecomp F)
    (j : Fin D.k) :
    (!₂[(D.wall j).x, (D.wall j).y₁] : plane) ∉ F ∧
    (!₂[(D.wall j).x, (D.wall j).y₂] : plane) ∉ F :=
  ⟨D.wall_lower_endpoint_not_mem j, D.wall_upper_endpoint_not_mem j⟩

open scoped Topology

/-- Coordinates of `plane` points are 1-Lipschitz in each component. -/
lemma abs_coord_sub_le_dist (p r : plane) (i : Fin 2) : |p i - r i| ≤ dist p r := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq]
  fin_cases i
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- A `plane` point equals the `!₂` point of its coordinates. -/
lemma mkPoint_eq_self (p : plane) : p = !₂[p 0, p 1] := by
  ext i
  fin_cases i
  · rfl
  · rfl

/-- Membership in `(0, δ)` is eventually true in `𝓝[>] 0`. -/
lemma eventually_Ioo_nhdsWithin_Ioi (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo 0 δ := by
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi (0 : ℝ) :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => ht)
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Iio δ :=
    Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))
      (fun t ht => ht)
  exact (h1.and h2).mono (fun t ht => ⟨ht.1, ht.2⟩)

/-- Near a wall's `x`-coordinate, nearby `x`-coordinates hit no other wall line.
LaValle, Planning Algorithms, Sec. 6.2.2: finitely many 1-cells. -/
lemma TrapDecomp.exists_wall_x_gap {F : Set plane} (D : TrapDecomp F) (j : Fin D.k) :
    ∃ δ₂ > 0, ∀ t : ℝ, 0 < t → t < δ₂ → ∀ j' : Fin D.k,
      (D.wall j).x - t ≠ (D.wall j').x ∧ (D.wall j).x + t ≠ (D.wall j').x := by
  classical
  set S : Finset ℝ := Finset.univ.image (fun j' : Fin D.k =>
    if (D.wall j').x = (D.wall j).x then (1 : ℝ) else |(D.wall j).x - (D.wall j').x|) with hS
  have hSne : S.Nonempty := by
    refine ⟨(fun j' : Fin D.k =>
      if (D.wall j').x = (D.wall j).x then (1 : ℝ) else |(D.wall j).x - (D.wall j').x|) j, ?_⟩
    rw [hS]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hpos : ∀ r ∈ S, 0 < r := by
    intro r hr
    rw [hS, Finset.mem_image] at hr
    obtain ⟨j', -, rfl⟩ := hr
    show 0 < (if (D.wall j').x = (D.wall j).x then (1 : ℝ) else |(D.wall j).x - (D.wall j').x|)
    by_cases h : (D.wall j').x = (D.wall j).x
    · rw [ite_eq_left h]; exact zero_lt_one
    · rw [ite_eq_right h]; exact abs_pos.mpr (sub_ne_zero.mpr (fun he => h he.symm))
  refine ⟨S.min' hSne, hpos _ (Finset.min'_mem S hSne), ?_⟩
  intro t ht0 ht j'
  have hle : S.min' hSne ≤ (fun j' : Fin D.k =>
      if (D.wall j').x = (D.wall j).x then (1 : ℝ) else |(D.wall j).x - (D.wall j').x|) j' :=
    Finset.min'_le S _ (by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j'))
  have hflt : t < (if (D.wall j').x = (D.wall j).x then (1 : ℝ) else |(D.wall j).x - (D.wall j').x|) :=
    lt_of_lt_of_le ht hle
  by_cases h : (D.wall j').x = (D.wall j).x
  · rw [ite_eq_left h] at hflt
    rw [h]
    constructor
    · intro he
      have h0 : t = 0 := by linarith
      linarith
    · intro he
      have h0 : t = 0 := by linarith
      linarith
  · rw [ite_eq_right h] at hflt
    constructor
    · intro he
      have heq : (D.wall j).x - (D.wall j').x = t := by linarith
      rw [heq, abs_of_pos ht0] at hflt
      linarith
    · intro he
      have heq : (D.wall j).x - (D.wall j').x = -t := by linarith
      rw [heq, abs_neg, abs_of_pos ht0] at hflt
      linarith

/-- Accumulation core (LaValle, Planning Algorithms, Sec. 6.2.2): points of `F`
approaching from beside a wall frequently lie in a single trapezoid. -/
lemma TrapDecomp.exists_freq_trap_of_seq {F : Set plane} (D : TrapDecomp F)
    (g : ℝ → plane) (δ : ℝ) (hδ : 0 < δ)
    (hgF : ∀ t ∈ Set.Ioo 0 δ, g t ∈ F)
    (hgwall : ∀ t ∈ Set.Ioo 0 δ, ∀ j : Fin D.k, g t ∉ (D.wall j).carrier) :
    ∃ i : Fin D.m, ∃ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), g t ∈ (D.trap i).carrier := by
  have hIoo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo 0 δ :=
    eventually_Ioo_nhdsWithin_Ioi δ hδ
  have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∃ i : Fin D.m, g t ∈ (D.trap i).carrier := by
    apply hIoo.mono
    intro t ht
    obtain ⟨c, hc, -⟩ := D.existsUnique_cell (g t) (hgF t ht)
    cases c with
    | inl i => exact ⟨i, hc⟩
    | inr j => exact absurd hc (hgwall t ht j)
  by_contra hcon
  rw [not_exists] at hcon
  simp only [Filter.not_frequently] at hcon
  have hnone : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin D.m, g t ∉ (D.trap i).carrier :=
    Filter.eventually_all.mpr hcon
  have hfalse : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), False :=
    (hall.and hnone).mono (fun t ht => by obtain ⟨i, hi⟩ := ht.1; exact ht.2 i hi)
  obtain ⟨t, ht⟩ := hfalse.frequently.exists
  exact ht

/-- A wall meeting the closure of a trapezoid in an open decomposition is incident to it. -/
private lemma TrapDecomp.incident_of_mem_closure {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) {i : Fin D.m} {j : Fin D.k} {q : plane} (hq : q ∈ (D.wall j).carrier)
    (hcl : q ∈ closure (D.trap i).carrier) :
    (D.trap i).HasOnRight (D.wall j) ∨ (D.trap i).HasOnLeft (D.wall j) := by
  have hqF := D.wall_carrier_subset j hq
  rcases D.closure_carrier_inter_subset hF i ⟨hcl, hqF⟩ with hi | hw
  · exact (Set.disjoint_left.mp (D.carrier_disjoint (.inl i) (.inr j) Sum.inl_ne_inr) hi hq).elim
  obtain ⟨j', h⟩ := Set.mem_iUnion.mp hw
  obtain ⟨hinc, hq'⟩ := Set.mem_iUnion.mp h
  have heq : j' = j := by
    apply Sum.inr_injective (α := Fin D.m)
    exact (D.existsUnique_cell q hqF).unique hq' hq
  rwa [heq] at hinc

/-- Approaching a wall point horizontally from either side encounters an incident
trapezoid at some positive distance along the approach. -/
private lemma TrapDecomp.exists_incident_of_horizontal_approach {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) (j : Fin D.k) {q : plane} (hq : q ∈ (D.wall j).carrier) (x : ℝ → ℝ)
    (hx : ∀ t > 0, x t = (D.wall j).x - t ∨ x t = (D.wall j).x + t) :
    ∃ i : Fin D.m, ((D.trap i).HasOnRight (D.wall j) ∨ (D.trap i).HasOnLeft (D.wall j)) ∧
      ∃ t > 0, (!₂[x t, q 1] : plane) ∈ (D.trap i).carrier := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hF q (D.wall_carrier_subset j hq)
  obtain ⟨δ₂, hδ₂, hgap⟩ := D.exists_wall_x_gap j
  have hdist : ∀ t > 0, dist q (!₂[x t, q 1] : plane) = t := by
    intro t ht
    rw [dist_mkPoint, hq.1]
    rcases hx t ht with h | h
    · rw [h, sub_sub_cancel, abs_of_pos ht]
    · rw [h, sub_add_cancel_left, abs_neg, abs_of_pos ht]
  obtain ⟨i, hfreq⟩ := D.exists_freq_trap_of_seq (fun t => !₂[x t, q 1])
    (min δ δ₂) (lt_min hδ hδ₂) (by
      intro t ht
      apply hball
      rw [Metric.mem_ball, dist_comm, hdist t ht.1]
      exact (lt_min_iff.mp ht.2).1) (by
      intro t ht j' hmem
      have hne := hgap t ht.1 (lt_min_iff.mp ht.2).2 j'
      have heq : x t = (D.wall j').x := hmem.1
      rcases hx t ht.1 with h | h
      · exact hne.1 (h.symm.trans heq)
      · exact hne.2 (h.symm.trans heq))
  have hclosure : q ∈ closure (D.trap i).carrier := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, htmem, htε⟩ :=
      (hfreq.and_eventually (eventually_Ioo_nhdsWithin_Ioi ε hε)).exists
    exact ⟨!₂[x t, q 1], htmem, (hdist t htε.1).trans_lt htε.2⟩
  obtain ⟨t, htmem, ht⟩ := (hfreq.and_eventually (eventually_Ioo_nhdsWithin_Ioi δ hδ)).exists
  exact ⟨i, D.incident_of_mem_closure hF hq hclosure, t, ht.1, htmem⟩

/-- Every wall has a trapezoid on its left (LaValle, Planning Algorithms,
Sec. 6.2.2: every 1-cell borders two 2-cells). -/
lemma TrapDecomp.exists_hasOnRight_of_wall {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) (j : Fin D.k) : ∃ i : Fin D.m, (D.trap i).HasOnRight (D.wall j) := by
  obtain ⟨q, hq⟩ := (D.wall j).carrier_nonempty
  obtain ⟨i, hinc, t, ht, hmem⟩ := D.exists_incident_of_horizontal_approach hF j hq
    (fun t => (D.wall j).x - t) (fun _ _ => Or.inl rfl)
  refine ⟨i, hinc.resolve_right fun hleft => ?_⟩
  have hx : (D.trap i).x₁ < (D.wall j).x - t := hmem.1
  rw [hleft.1] at hx
  exact (sub_lt_self _ ht).not_gt hx

/-- Points just left of a wall eventually lie in any trapezoid on its left
(LaValle, Planning Algorithms, Sec. 6.2.2). -/
lemma TrapDecomp.eventually_mem_trap_of_hasOnRight {F : Set plane} (D : TrapDecomp F)
    {i : Fin D.m} {j : Fin D.k} (h : (D.trap i).HasOnRight (D.wall j))
    (q : plane) (hq : q ∈ (D.wall j).carrier) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (fun t : ℝ => !₂[(D.wall j).x - t, q 1] : ℝ → plane) t ∈ (D.trap i).carrier := by
  have hy₁ : (D.wall j).y₁ < q 1 := hq.2.1
  have hy₂ : q 1 < (D.wall j).y₂ := hq.2.2
  obtain ⟨hx₂, hbot, htop⟩ := h
  have hx₁lt : (D.trap i).x₁ < (D.wall j).x := by
    rw [← hx₂]; exact (D.trap i).x₁_lt_x₂
  have hbot0 : (D.trap i).bot (D.wall j).x < q 1 := by
    rw [← hx₂]; exact lt_of_le_of_lt hbot hy₁
  have htop0 : q 1 < (D.trap i).top (D.wall j).x := by
    rw [← hx₂]; exact lt_of_lt_of_le hy₂ htop
  have hxlo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (D.trap i).x₁ < (D.wall j).x - t := by
    have hIoo := eventually_Ioo_nhdsWithin_Ioi ((D.wall j).x - (D.trap i).x₁)
      (by linarith [hx₁lt])
    exact hIoo.mono (fun t ht => by rw [Set.mem_Ioo] at ht; linarith [ht.2])
  have hxhi : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (D.wall j).x - t < (D.trap i).x₂ := by
    have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi (0 : ℝ) :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => ht)
    exact hpos.mono (fun t ht => by rw [hx₂]; have ht0 : (0 : ℝ) < t := ht; linarith)
  have hlim : Filter.Tendsto (fun t : ℝ => (D.wall j).x - t) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin (D.wall j).x (Set.Ioo (D.trap i).x₁ (D.trap i).x₂)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hxlo.and hxhi⟩
    exact ((continuous_const.sub continuous_id).tendsto' 0 (D.wall j).x
      (sub_zero _)).mono_left nhdsWithin_le_nhds
  exact hlim.eventually ((D.trap i).eventually_mem_carrier hbot0 htop0)

theorem TrapDecomp.existsUnique_hasOnRight {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) (j : Fin D.k) :
    ∃! i : Fin D.m, (D.trap i).HasOnRight (D.wall j) := by
  obtain ⟨q, hq⟩ := (D.wall j).carrier_nonempty
  obtain ⟨i, hi⟩ := D.exists_hasOnRight_of_wall hF j
  refine ⟨i, hi, ?_⟩
  intro i' hi'
  have h1 := D.eventually_mem_trap_of_hasOnRight hi q hq
  have h2 := D.eventually_mem_trap_of_hasOnRight hi' q hq
  have hboth := (h1.and h2).frequently
  obtain ⟨t₀, ht₀, ht₀'⟩ := hboth.exists
  by_contra hne
  have hdisj := D.carrier_disjoint (Sum.inl i) (Sum.inl i')
    (fun h => hne (Sum.inl_injective h).symm)
  have hnd : ¬ Disjoint (D.carrier (Sum.inl i)) (D.carrier (Sum.inl i')) :=
    Set.not_disjoint_iff.mpr ⟨_, ht₀, ht₀'⟩
  exact hnd hdisj

/-- Every wall has a trapezoid on its right (LaValle, Planning Algorithms,
Sec. 6.2.2: every 1-cell borders two 2-cells). -/
lemma TrapDecomp.exists_hasOnLeft_of_wall {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) (j : Fin D.k) : ∃ i : Fin D.m, (D.trap i).HasOnLeft (D.wall j) := by
  obtain ⟨q, hq⟩ := (D.wall j).carrier_nonempty
  obtain ⟨i, hinc, t, ht, hmem⟩ := D.exists_incident_of_horizontal_approach hF j hq
    (fun t => (D.wall j).x + t) (fun _ _ => Or.inr rfl)
  refine ⟨i, hinc.resolve_left fun hright => ?_⟩
  have hx : (D.wall j).x + t < (D.trap i).x₂ := hmem.2.1
  rw [hright.1] at hx
  exact (lt_add_of_pos_right _ ht).not_gt hx

/-- Points just right of a wall eventually lie in any trapezoid on its right
(LaValle, Planning Algorithms, Sec. 6.2.2). -/
lemma TrapDecomp.eventually_mem_trap_of_hasOnLeft {F : Set plane} (D : TrapDecomp F)
    {i : Fin D.m} {j : Fin D.k} (h : (D.trap i).HasOnLeft (D.wall j))
    (q : plane) (hq : q ∈ (D.wall j).carrier) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (fun t : ℝ => !₂[(D.wall j).x + t, q 1] : ℝ → plane) t ∈ (D.trap i).carrier := by
  have hy₁ : (D.wall j).y₁ < q 1 := hq.2.1
  have hy₂ : q 1 < (D.wall j).y₂ := hq.2.2
  obtain ⟨hx₁, hbot, htop⟩ := h
  have hx₂gt : (D.wall j).x < (D.trap i).x₂ := by
    rw [← hx₁]; exact (D.trap i).x₁_lt_x₂
  have hbot0 : (D.trap i).bot (D.wall j).x < q 1 := by
    rw [← hx₁]; exact lt_of_le_of_lt hbot hy₁
  have htop0 : q 1 < (D.trap i).top (D.wall j).x := by
    rw [← hx₁]; exact lt_of_lt_of_le hy₂ htop
  have hxhi : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (D.wall j).x + t < (D.trap i).x₂ := by
    have hIoo := eventually_Ioo_nhdsWithin_Ioi ((D.trap i).x₂ - (D.wall j).x)
      (by linarith [hx₂gt])
    exact hIoo.mono (fun t ht => by rw [Set.mem_Ioo] at ht; linarith [ht.2])
  have hxlo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (D.trap i).x₁ < (D.wall j).x + t := by
    have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi (0 : ℝ) :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => ht)
    exact hpos.mono (fun t ht => by rw [hx₁]; have ht0 : (0 : ℝ) < t := ht; linarith)
  have hlim : Filter.Tendsto (fun t : ℝ => (D.wall j).x + t) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin (D.wall j).x (Set.Ioo (D.trap i).x₁ (D.trap i).x₂)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hxlo.and hxhi⟩
    exact ((continuous_const.add continuous_id).tendsto' 0 (D.wall j).x
      (add_zero _)).mono_left nhdsWithin_le_nhds
  exact hlim.eventually ((D.trap i).eventually_mem_carrier hbot0 htop0)

theorem TrapDecomp.existsUnique_hasOnLeft {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) (j : Fin D.k) :
    ∃! i : Fin D.m, (D.trap i).HasOnLeft (D.wall j) := by
  obtain ⟨q, hq⟩ := (D.wall j).carrier_nonempty
  obtain ⟨i, hi⟩ := D.exists_hasOnLeft_of_wall hF j
  refine ⟨i, hi, ?_⟩
  intro i' hi'
  have h1 := D.eventually_mem_trap_of_hasOnLeft hi q hq
  have h2 := D.eventually_mem_trap_of_hasOnLeft hi' q hq
  have hboth := (h1.and h2).frequently
  obtain ⟨t₀, ht₀, ht₀'⟩ := hboth.exists
  by_contra hne
  have hdisj := D.carrier_disjoint (Sum.inl i) (Sum.inl i')
    (fun h => hne (Sum.inl_injective h).symm)
  have hnd : ¬ Disjoint (D.carrier (Sum.inl i)) (D.carrier (Sum.inl i')) :=
    Set.not_disjoint_iff.mpr ⟨_, ht₀, ht₀'⟩
  exact hnd hdisj

theorem TrapDecomp.wall_neighborhood {F : Set plane} (D : TrapDecomp F)
    (hF : IsOpen F) (j : Fin D.k) (p : plane) (hp : p ∈ (D.wall j).carrier) :
    ∃ U ∈ 𝓝 p, U ⊆ (D.wall j).carrier ∪
      ⋃ (i : Fin D.m) (_ : (D.trap i).HasOnRight (D.wall j) ∨ (D.trap i).HasOnLeft (D.wall j)),
        (D.trap i).carrier := by
  classical
  have px : p 0 = (D.wall j).x := hp.1
  have hy₁ : (D.wall j).y₁ < p 1 := hp.2.1
  have hy₂ : p 1 < (D.wall j).y₂ := hp.2.2
  have hpF : p ∈ F := D.wall_carrier_subset j hp
  have hFev : ∀ᶠ r in 𝓝 p, r ∈ F :=
    Filter.eventually_of_mem (hF.mem_nhds hpF) (fun r hr => hr)
  have htrap : ∀ᶠ r in 𝓝 p, ∀ i : Fin D.m,
      r ∈ (D.trap i).carrier →
        (D.trap i).HasOnRight (D.wall j) ∨ (D.trap i).HasOnLeft (D.wall j) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hinc : (D.trap i).HasOnRight (D.wall j) ∨ (D.trap i).HasOnLeft (D.wall j)
    · exact Filter.Eventually.of_forall (fun r _ => hinc)
    · have hnot : p ∉ closure (D.trap i).carrier :=
        fun hcl => hinc (D.incident_of_mem_closure hF hp hcl)
      have hcompl : (closure (D.trap i).carrier)ᶜ ∈ 𝓝 p :=
        IsClosed.compl_mem_nhds isClosed_closure hnot
      exact (Filter.eventually_of_mem hcompl (fun r hr => hr)).mono
        (fun r hr hmem => by rw [Set.mem_compl_iff] at hr; exact (hr (subset_closure hmem)).elim)
  have hwall : ∀ᶠ r in 𝓝 p, ∀ j' : Fin D.k, r ∈ (D.wall j').carrier → j' = j := by
    apply Filter.eventually_all.mpr
    intro j'
    by_cases hjj : j' = j
    · rw [hjj]
      exact Filter.Eventually.of_forall (fun r _ => rfl)
    · by_cases hxx : (D.wall j).x = (D.wall j').x
      · have hdisj := D.carrier_disjoint (Sum.inr j') (Sum.inr j)
          (fun h => hjj (Sum.inr_injective h))
        rw [Set.disjoint_left] at hdisj
        rcases lt_or_ge (p 1) (D.wall j').y₁ with hlt | hle
        · have hη : (0 : ℝ) < (D.wall j').y₁ - p 1 := by linarith [hlt]
          have hballmem : Metric.ball p ((D.wall j').y₁ - p 1) ∈ 𝓝 p :=
            Metric.ball_mem_nhds p hη
          apply Filter.eventually_of_mem hballmem
          intro r hrball hrmem
          exfalso
          obtain ⟨-, hrlo, -⟩ := hrmem
          have hdist : dist r p < (D.wall j').y₁ - p 1 := Metric.mem_ball.mp hrball
          have hcoord := abs_coord_sub_le_dist r p 1
          have hle2 : r 1 - p 1 ≤ |r 1 - p 1| := le_abs_self _
          linarith [hdist, hcoord, hle2, hrlo]
        · have hle' : (D.wall j').y₁ ≤ p 1 := hle
          rcases le_or_gt (p 1) (D.wall j').y₂ with hle2 | hgt2
          · exfalso
            rcases eq_or_lt_of_le hle' with heq | hlt'
            · have hp_eq : p = !₂[(D.wall j').x, (D.wall j').y₁] := by
                rw [mkPoint_eq_self p, px, hxx, ← heq]
              have hne := D.wall_lower_endpoint_not_mem j'
              rw [← hp_eq] at hne
              exact hne hpF
            · rcases eq_or_lt_of_le hle2 with heq2 | hlt2'
              · have hp_eq : p = !₂[(D.wall j').x, (D.wall j').y₂] := by
                  rw [mkPoint_eq_self p, px, hxx, heq2]
                have hne := D.wall_upper_endpoint_not_mem j'
                rw [← hp_eq] at hne
                exact hne hpF
              · have hmem' : p ∈ (D.wall j').carrier := ⟨by rw [px, hxx], hlt', hlt2'⟩
                exact hdisj hmem' hp
          · have hη : (0 : ℝ) < p 1 - (D.wall j').y₂ := by linarith [hgt2]
            have hballmem : Metric.ball p (p 1 - (D.wall j').y₂) ∈ 𝓝 p :=
              Metric.ball_mem_nhds p hη
            apply Filter.eventually_of_mem hballmem
            intro r hrball hrmem
            exfalso
            obtain ⟨-, -, hrhi⟩ := hrmem
            have hdist : dist r p < p 1 - (D.wall j').y₂ := Metric.mem_ball.mp hrball
            have hcoord := abs_coord_sub_le_dist r p 1
            have hle2 : -(r 1 - p 1) ≤ |r 1 - p 1| := neg_le_abs _
            linarith [hdist, hcoord, hle2, hrhi]
      · have hη : (0 : ℝ) < |(D.wall j).x - (D.wall j').x| :=
          abs_pos.mpr (sub_ne_zero.mpr hxx)
        have hballmem : Metric.ball p |(D.wall j).x - (D.wall j').x| ∈ 𝓝 p :=
          Metric.ball_mem_nhds p hη
        apply Filter.eventually_of_mem hballmem
        intro r hrball hrmem
        exfalso
        obtain ⟨hrx, -, -⟩ := hrmem
        have hdist : dist r p < |(D.wall j).x - (D.wall j').x| := Metric.mem_ball.mp hrball
        have hcoord := abs_coord_sub_le_dist r p 0
        have habs : |r 0 - p 0| = |(D.wall j).x - (D.wall j').x| := by
          rw [hrx, px, abs_sub_comm]
        linarith [hdist, hcoord, habs]
  have hkey : ∀ᶠ r in 𝓝 p, r ∈ F ∧
      (∀ i : Fin D.m, r ∈ (D.trap i).carrier →
        (D.trap i).HasOnRight (D.wall j) ∨ (D.trap i).HasOnLeft (D.wall j)) ∧
      (∀ j' : Fin D.k, r ∈ (D.wall j').carrier → j' = j) :=
    ((hFev.and htrap).and hwall).mono (fun r hr => ⟨hr.1.1, hr.1.2, hr.2⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hkey
  refine ⟨Metric.ball p ε, Metric.ball_mem_nhds p hε, ?_⟩
  intro r hr
  have hdist : dist r p < ε := Metric.mem_ball.mp hr
  obtain ⟨hrF, htr, hwl⟩ := hball hdist
  obtain ⟨c, hc, -⟩ := D.existsUnique_cell r hrF
  cases c with
  | inl i =>
      have hinc := htr i hc
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hinc, hc⟩⟩)
  | inr j' =>
      have hjj : j' = j := hwl j' hc
      rw [hjj] at hc
      exact Or.inl hc

end VerticalCells

end Cslib.Planning.MotionPlanning
