/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.SpringPolygonGeometry
public import Mathlib.NumberTheory.Zsqrtd.ToReal

import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Two rings of alveolar cells around a hexagonal airway

The square has half-width 126 so that all coordinates, including the twelve points
where the oblique spokes hit its sides, belong to `ℤ[√3]`. Each sector has four
moving vertices and five boundary vertices. The extra boundary vertices subdivide
straight sides without adding any interior joints.
-/

@[expose] public section

namespace WantedExt.Biology.HexagonalSpringNetworkWanted.Mesh

/-- The nine vertex classes, each indexed by the six sectors. -/
def node (k : Fin 9) (i : Fin 6) : Fin 54 := ⟨6 * k.val + i.val, by omega⟩

/-- The twelve spring classes, each indexed by the six sectors. -/
def edge (k : Fin 12) (i : Fin 6) : Fin 72 := ⟨6 * k.val + i.val, by omega⟩

/-- Sector number, obtained by reducing a vertex or spring index modulo six. -/
def sector {n : ℕ} (i : Fin n) : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩

/-- Directed representatives: wall, radial, three middle ring, two anchor, five rim. -/
def ends (e : Fin 72) : Fin 54 × Fin 54 :=
  let i := sector e
  match e.val / 6 with
  | 0 => (node 0 i, node 0 (next i))
  | 1 => (node 0 i, node 1 i)
  | 2 => (node 1 i, node 2 i)
  | 3 => (node 2 i, node 3 i)
  | 4 => (node 3 i, node 1 (next i))
  | 5 => (node 2 i, node 4 i)
  | 6 => (node 3 i, node 7 i)
  | 7 => (node 4 i, node 5 i)
  | 8 => (node 5 i, node 6 i)
  | 9 => (node 6 i, node 7 i)
  | 10 => (node 7 i, node 8 i)
  | _ => (node 8 i, node 4 (next i))

/-- Counterclockwise vertex lists for the 18 surrounding cells and the central cell `18`. -/
def face (c : Fin 19) : Fin 6 → Fin 54 :=
  let i := sector c
  match c.val / 6 with
  | 0 => ![node 0 i, node 1 i, node 2 i, node 3 i, node 1 (next i), node 0 (next i)]
  | 1 => ![node 2 i, node 4 i, node 5 i, node 6 i, node 7 i, node 3 i]
  | 2 => ![node 3 i, node 7 i, node 8 i, node 4 (next i), node 2 (next i), node 1 (next i)]
  | _ => node 0

/-- Incidence without an orientation. -/
def meets (e : Fin 72) (a b : Fin 54) : Prop := ends e = (a, b) ∨ ends e = (b, a)

private abbrev Quad := Zsqrtd (↑(3 : ℕ))

private abbrev Point := Quad × Quad

private def orient (a b c : Point) : Quad :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private instance instNonsquareThree : Zsqrtd.Nonsquare 3 where
  ns n h := Nat.prime_three.prime.not_isSquare ⟨n, h⟩

private instance instDecidableLTQuad : DecidableLT Quad :=
  fun x y => inferInstanceAs (Decidable (¬ y ≤ x))

private def orbit (x y z : Point) : Fin 6 → Point := ![x, y, z, -x, -y, -z]

private def coords (v : Fin 54) : Point :=
  let i := sector v
  let r : Zsqrtd 3 := ⟨0, 1⟩
  match v.val / 6 with
  | 0 => orbit (6, 0) (3, 3 * r) (-3, 3 * r) i
  | 1 => orbit (36, 0) (18, 18 * r) (-18, 18 * r) i
  | 2 => orbit (49, 11 * r) (8, 30 * r) (-41, 19 * r) i
  | 3 => orbit (41, 19 * r) (-8, 30 * r) (-49, 11 * r) i
  | 4 => orbit (126, 22 * r) (21 * r - 7, 126) (-126, 70 * r) i
  | 5 => orbit (126, 60) (10, 126) (-126, 90) i
  | 6 => orbit (126, 90) (-10, 126) (-126, 60) i
  | 7 => orbit (126, 70 * r) (7 - 21 * r, 126) (-126, 22 * r) i
  | _ => orbit (126, 126) (-126, 126) (-126, 0) i

noncomputable section

private def val : Quad →+* ℝ := Zsqrtd.toReal (by decide)

/-- `Zsqrtd.toReal_injective` for the nonsquare `3`. -/
private lemma val_inj : Function.Injective val :=
  Zsqrtd.toReal_injective _ (fun n h => Int.prime_three.not_isSquare ⟨n, h⟩)

private lemma val_nonneg {q : Quad} (h : 0 ≤ q) : 0 ≤ val q := by
  have hn := Zsqrtd.nonneg_iff_zero_le.mpr h
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨x, y, rfl | rfl | rfl⟩ := Zsqrtd.nonneg_cases hn
  · norm_num [val, Zsqrtd.toReal_apply]
    positivity
  · have ht := Zsqrtd.nonnegg_pos_neg.mp hn
    unfold Zsqrtd.SqLe at ht
    have h' : 3 * (y : ℝ) * y ≤ 1 * (x : ℝ) * x := by exact_mod_cast ht
    norm_num [val, Zsqrtd.toReal_apply]
    have he : ((y : ℝ) * √3) ^ 2 ≤ (x : ℝ) ^ 2 := by rw [mul_pow, hr]; linarith
    nlinarith [show (0 : ℝ) ≤ x by positivity]
  · have ht := Zsqrtd.nonnegg_neg_pos.mp hn
    unfold Zsqrtd.SqLe at ht
    have h' : 1 * (x : ℝ) * x ≤ 3 * (y : ℝ) * y := by exact_mod_cast ht
    norm_num [val, Zsqrtd.toReal_apply]
    have he : (x : ℝ) ^ 2 ≤ ((y : ℝ) * √3) ^ 2 := by rw [mul_pow, hr]; linarith
    nlinarith [show (0 : ℝ) ≤ y * √3 by positivity]

private lemma val_mono : StrictMono val := by
  intro x y h
  have he := val_nonneg (sub_nonneg.mpr h.le)
  rw [map_sub, sub_nonneg] at he
  exact he.lt_of_ne (val_inj.ne h.ne)

private def embed (p : Point) : Plane := !₂[val p.1, val p.2]

private lemma turn_embed (a b c : Point) :
    turn (embed a) (embed b) (embed c) = val (orient a b c) := by
  simp [turn_apply, orient, embed]

/-- The reference configuration. -/
@[no_expose] def start (v : Fin 54) : Plane := embed (coords v)

/-- The six unit radial directions. -/
def axis (i : Fin 6) : Plane := (1 / 6 : ℝ) • start (node 0 i)

/-- Cell vertices in the initial mesh. -/
def corners (c : Fin 19) (i : Fin 6) : Plane := start (face c i)

/-- Outer joints lie on the fixed square. -/
def outer (v : Fin 54) : Prop := ∃ j, |start v j| = 252 / 2

/-- Within each vertex class, distinct sectors give distinct nodes. -/
theorem node_inj (k : Fin 9) : Function.Injective (node k) := by
  intro i j h
  simpa [node, Fin.ext_iff] using h

/-- Distinct nodes have distinct initial positions. -/
theorem start_inj : Function.Injective start := by
  have hc : Function.Injective coords := by unfold Function.Injective; decide +kernel
  intro i j h
  apply hc
  exact Prod.ext (val_inj (congrArg (fun x : Plane => x 0) h))
    (val_inj (congrArg (fun x : Plane => x 1) h))

private lemma mem_bound (v : Fin 54) :
    -126 ≤ (coords v).1 ∧ (coords v).1 ≤ 126 ∧ -126 ≤ (coords v).2 ∧ (coords v).2 ≤ 126 := by
  revert v
  decide +kernel

/-- Every initial node position lies in the centered square of side `252`. -/
theorem start_mem (v : Fin 54) : start v ∈ square 252 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_bound v
  intro j
  rw [abs_le]
  fin_cases j
  · change -(252 / 2) ≤ val (coords v).1 ∧ val (coords v).1 ≤ 252 / 2
    norm_num at *
    simpa [map_ofNat] using And.intro (val_mono.monotone h₁) (val_mono.monotone h₂)
  · change -(252 / 2) ≤ val (coords v).2 ∧ val (coords v).2 ≤ 252 / 2
    norm_num at *
    simpa [map_ofNat] using And.intro (val_mono.monotone h₃) (val_mono.monotone h₄)

/-- A node lies on the outer boundary exactly when its index is at least `24`. -/
theorem outer_iff (v : Fin 54) : outer v ↔ 24 ≤ v.val := by
  have h : ((coords v).1 = 126 ∨ (coords v).1 = -126 ∨
      (coords v).2 = 126 ∨ (coords v).2 = -126) ↔ 24 ≤ v.val := by
    revert v
    decide +kernel
  rw [← h]
  simp only [outer, Fin.exists_fin_two, start, embed, abs_eq (by norm_num : (0 : ℝ) ≤ 252 / 2)]
  norm_num
  simp only [← map_ofNat val 126, ← map_neg, val_inj.eq_iff, or_assoc]

/-- The two endpoints of each spring are distinct. -/
theorem no_loop (e : Fin 72) : (ends e).1 ≠ (ends e).2 := by revert e; decide +kernel

/-- Two springs with the same endpoints in either order are equal. -/
theorem simple (e f : Fin 72) : meets f (ends e).1 (ends e).2 → e = f := by
  revert e f
  unfold meets
  decide +kernel

/-- Every node is an endpoint of at least one spring. -/
theorem incident (v : Fin 54) : ∃ e, (ends e).1 = v ∨ (ends e).2 = v := by
  revert v
  decide +kernel

/-- Each node off the outer boundary is incident to exactly three springs. -/
theorem trivalent (v : Fin 54) (h : ¬ outer v) :
    (Finset.univ.filter (fun e => (ends e).1 = v ∨ (ends e).2 = v)).card = 3 := by
  rw [outer_iff] at h
  revert v
  decide +kernel

/-- The six vertices of each cell are distinct. -/
theorem face_inj (c : Fin 19) : Function.Injective (face c) := by
  revert c
  unfold Function.Injective
  decide +kernel

/-- Each pair of cyclically consecutive vertices of a cell is joined by a spring. -/
theorem face_edges (c : Fin 19) (i : Fin 6) : ∃ e, meets e (face c i) (face c (next i)) := by
  revert c i
  unfold meets
  decide +kernel

/-- Every spring joins two cyclically consecutive vertices of some cell. -/
theorem edge_face (e : Fin 72) : ∃ c i, meets e (face c i) (face c (next i)) := by
  revert e
  unfold meets
  decide +kernel

/-- A spring joins consecutive wall vertices exactly when its index is less than six. -/
theorem wall_iff (e : Fin 72) : (∃ i, meets e (node 0 i) (node 0 (next i))) ↔ e.val < 6 := by
  revert e
  unfold meets
  decide +kernel

private lemma compatible_swap {a b c d : Plane} (h : Compatible a b c d) : Compatible c d a b := by
  intro x hx
  exact (h (And.symm hx)).symm

private lemma compatible_flip {a b c d : Plane} (h : Compatible a b c d) : Compatible b a c d := by
  unfold Compatible
  rw [segment_symm ℝ b a, Set.pair_comm b a]
  exact h

private lemma compatible_flip' {a b c d : Plane} (h : Compatible a b c d) : Compatible a b d c :=
  compatible_swap (compatible_flip (compatible_swap h))

private lemma separated_by_side {a b c d : Plane}
    (ha : 0 < turn c d a) (hb : 0 < turn c d b) : Compatible a b c d := by
  refine compatible_of_separation (f := turn c d) ?_ ha hb ?_ ?_ ?_
  · intro x hx y hy s t hs ht hst
    change 0 < turn c d _
    rw [turn_combo _ _ _ _ hst]
    rcases hs.eq_or_lt with rfl | hs'
    · simpa [show t = 1 by linarith] using (show 0 < turn c d y from hy)
    exact add_pos_of_pos_of_nonneg (mul_pos hs' hx) (mul_nonneg ht (le_of_lt hy))
  · intro x hx y hy s t hs ht hst
    change turn c d _ ≤ 0
    rw [turn_combo _ _ _ _ hst]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx) (mul_nonpos_of_nonneg_of_nonpos ht hy)
  · simp [turn_apply]
  · rw [turn_apply]; exact le_of_eq (by ring)

private lemma separated_by_coord {a b c d : Plane} (i : Fin 2)
    (hac : a i < c i) (had : a i < d i) (hbc : b i < c i) (hbd : b i < d i) :
    Compatible a b c d := by
  let z := min (c i) (d i)
  refine compatible_of_separation (f := fun p => z - p i) ?_ (sub_pos.mpr (lt_min hac had))
    (sub_pos.mpr (lt_min hbc hbd)) ?_ (sub_nonpos.mpr (min_le_left _ _))
    (sub_nonpos.mpr (min_le_right _ _))
  · intro x hx y hy s t hs ht hst
    change 0 < z - _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ux : x i < z := sub_pos.mp hx
    have uy : y i < z := sub_pos.mp hy
    rcases hs.eq_or_lt with rfl | hs'
    · simpa [show t = 1 by linarith] using sub_pos.mpr uy
    nlinarith [mul_lt_mul_of_pos_left ux hs', mul_le_mul_of_nonneg_left uy.le ht,
      congrArg (· * z) hst]
  · intro x hx y hy s t hs ht hst
    change z - _ ≤ 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ux : z ≤ x i := sub_nonpos.mp hx
    have uy : z ≤ y i := sub_nonpos.mp hy
    nlinarith [mul_le_mul_of_nonneg_left ux hs, mul_le_mul_of_nonneg_left uy ht,
      congrArg (· * z) hst]

private def diverge (a b d : Point) : Bool :=
  decide (orient a b d ≠ 0 ∨ (b.1 - a.1) * (d.1 - a.1) < 0 ∨
    (b.2 - a.2) * (d.2 - a.2) < 0)

private lemma diverge_sound {a b d : Point} (h : diverge a b d) :
    Compatible (embed a) (embed b) (embed a) (embed d) := by
  apply compatible_at_vertex
  rw [turn_embed]
  unfold diverge at h
  rcases of_decide_eq_true h with h | h | h
  · exact Or.inl (by simpa only [map_zero] using val_inj.ne h)
  · exact Or.inr ⟨0, by simpa [embed] using val_mono h⟩
  · exact Or.inr ⟨1, by simpa [embed] using val_mono h⟩

private def before (a b c d : Point) : Bool :=
  decide ((a.1 < c.1 ∧ a.1 < d.1 ∧ b.1 < c.1 ∧ b.1 < d.1) ∨
    (a.2 < c.2 ∧ a.2 < d.2 ∧ b.2 < c.2 ∧ b.2 < d.2) ∨
    (0 < orient c d a ∧ 0 < orient c d b) ∨ (0 < orient d c a ∧ 0 < orient d c b))

private lemma before_sound {a b c d : Point} (h : before a b c d) :
    Compatible (embed a) (embed b) (embed c) (embed d) := by
  unfold before at h
  rcases of_decide_eq_true h with ⟨h, i, j, k⟩ | ⟨h, i, j, k⟩ | ⟨h, i⟩ | ⟨h, i⟩
  · exact separated_by_coord 0 (val_mono h) (val_mono i) (val_mono j) (val_mono k)
  · exact separated_by_coord 1 (val_mono h) (val_mono i) (val_mono j) (val_mono k)
  · apply separated_by_side <;> rw [turn_embed] <;>
      first | simpa only [map_zero] using val_mono h | simpa only [map_zero] using val_mono i
  · apply compatible_flip'
    apply separated_by_side <;> rw [turn_embed] <;>
      first | simpa only [map_zero] using val_mono h | simpa only [map_zero] using val_mono i

private def clear (a b c d : Point) : Bool :=
  if a = c then diverge a b d else if a = d then diverge a b c else
  if b = c then diverge b a d else if b = d then diverge b a c else
  before a b c d || before c d a b

private lemma clear_sound {a b c d : Point} (h : clear a b c d) :
    Compatible (embed a) (embed b) (embed c) (embed d) := by
  unfold clear at h
  split at h
  · subst c; exact diverge_sound h
  split at h
  · subst d; exact compatible_flip' (diverge_sound h)
  split at h
  · subst c; exact compatible_flip (diverge_sound h)
  split at h
  · subst d; exact compatible_flip (compatible_flip' (diverge_sound h))
  exact (Bool.or_eq_true_iff.mp h).elim before_sound (fun e => compatible_swap (before_sound e))

private def checkPair (e f : Fin 72) : Bool :=
  clear (coords (ends e).1) (coords (ends e).2) (coords (ends f).1) (coords (ends f).2)

private lemma checked_pairs : ∀ e f : Fin 72, e < f → checkPair e f = true := by
  decide +kernel

/-- In the initial mesh, segments of distinct springs meet only at common endpoints. -/
theorem noncrossing (e f : Fin 72) (h : e ≠ f) :
    Compatible (start (ends e).1) (start (ends e).2) (start (ends f).1) (start (ends f).2) := by
  rcases h.lt_or_gt with h | h
  · exact clear_sound (checked_pairs e f h)
  exact compatible_swap (clear_sound (checked_pairs f e h))

private def vertex (c : Fin 19) (i : Fin 6) : Point := coords (face c i)

private def side (c : Fin 19) (i : Fin 6) := orient (vertex c i) (vertex c (next i))

/-- For each directed side of each cell, all its vertices lie on or to the left of the supporting
line and at least one lies strictly to the left. -/
theorem supported (c : Fin 19) : Supported (corners c) := by
  have hc : ∀ c i, (∀ j, 0 ≤ side c i (vertex c j)) ∧ ∃ j, 0 < side c i (vertex c j) := by
    decide +kernel
  intro i
  obtain ⟨hall, j, hj⟩ := hc c i
  simp only [corners, start, turn_embed]
  refine ⟨fun k => val_nonneg (hall k), j, ?_⟩
  simpa only [map_zero, side, vertex] using val_mono hj

private lemma separated {c d : Fin 19} (h : ∃ i, ∀ j, side c i (vertex d j) ≤ 0) :
    Disjoint (inside (corners c)) (inside (corners d)) := by
  obtain ⟨i, hi⟩ := h
  let f := turn (corners c i) (corners c (next i))
  have hcv : Convex ℝ {x | f x ≤ 0} := by
    intro x hx y hy s t hs ht hst
    change f _ ≤ 0
    dsimp [f]
    rw [turn_combo _ _ _ _ hst]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx) (mul_nonpos_of_nonneg_of_nonpos ht hy)
  have hv (j) : corners d j ∈ {x | f x ≤ 0} := by
    change turn _ _ _ ≤ 0
    simp only [corners, start, turn_embed]
    simpa only [map_zero, side, vertex] using val_mono.monotone (hi j)
  apply Set.disjoint_left.mpr
  intro x hx hy
  have he : f x ≤ 0 := (supported d).tile_subset hcv hv (inside_sub _ hy)
  exact (hx i).not_ge he

/-- Distinct cells have disjoint interiors in the initial mesh. -/
theorem separate (c d : Fin 19) (h : c ≠ d) :
    Disjoint (inside (corners c)) (inside (corners d)) := by
  have hc : ∀ c d, c < d → (∃ i, ∀ j, side c i (vertex d j) ≤ 0) ∨
      (∃ i, ∀ j, side d i (vertex c j) ≤ 0) := by decide +kernel
  rcases lt_or_gt_of_ne h with h | h
  · exact (hc c d h).elim separated (fun e => (separated e).symm)
  exact (hc d c h).elim (fun e => (separated e).symm) separated

private def arc (f : Fin 54 → Fin 54 → ℤ) (i : Fin 6) : ℤ :=
  f (node 4 i) (node 5 i) + f (node 5 i) (node 6 i) + f (node 6 i) (node 7 i) +
    f (node 7 i) (node 8 i) + f (node 8 i) (node 4 (next i))

private lemma cancel (f : Fin 54 → Fin 54 → ℤ) (hs : ∀ a b, f b a = -f a b)
    (hz : ∀ c, ∑ j, f (face c j) (face c (next j)) = 0) : ∑ i, arc f i = 0 := by
  let path := fun i => f (node 0 i) (node 1 i) + f (node 1 i) (node 2 i) + f (node 2 i) (node 4 i)
  have h (i : Fin 6) : arc f i = path (next i) - path i + f (node 0 i) (node 0 (next i)) := by
    have h₀ : f (node 0 i) (node 1 i) + f (node 1 i) (node 2 i) + f (node 2 i) (node 3 i) +
        f (node 3 i) (node 1 (next i)) + f (node 1 (next i)) (node 0 (next i)) +
        f (node 0 (next i)) (node 0 i) = 0 := by
      have eq : face ⟨i.val, by omega⟩ =
          ![node 0 i, node 1 i, node 2 i, node 3 i, node 1 (next i), node 0 (next i)] := by
        funext j
        decide +kernel +revert
      have e := hz ⟨i.val, by omega⟩
      rw [eq, Fin.sum_univ_six] at e
      exact e
    have h₁ : f (node 2 i) (node 4 i) + f (node 4 i) (node 5 i) + f (node 5 i) (node 6 i) +
        f (node 6 i) (node 7 i) + f (node 7 i) (node 3 i) + f (node 3 i) (node 2 i) = 0 := by
      clear h₀
      have eq : face ⟨6 + i.val, by omega⟩ =
          ![node 2 i, node 4 i, node 5 i, node 6 i, node 7 i, node 3 i] := by
        funext j
        decide +kernel +revert
      have e := hz ⟨6 + i.val, by omega⟩
      rw [eq, Fin.sum_univ_six] at e
      exact e
    have h₂ : f (node 3 i) (node 7 i) + f (node 7 i) (node 8 i) + f (node 8 i) (node 4 (next i)) +
        f (node 4 (next i)) (node 2 (next i)) + f (node 2 (next i)) (node 1 (next i)) +
        f (node 1 (next i)) (node 3 i) = 0 := by
      clear h₁ h₀
      have eq : face ⟨12 + i.val, by omega⟩ =
          ![node 3 i, node 7 i, node 8 i, node 4 (next i), node 2 (next i), node 1 (next i)] := by
        funext j
        decide +kernel +revert
      have e := hz ⟨12 + i.val, by omega⟩
      rw [eq, Fin.sum_univ_six] at e
      exact e
    rw [hs (node 0 i) (node 0 (next i)), hs (node 0 (next i)) (node 1 (next i))] at h₀
    rw [hs (node 2 i) (node 3 i), hs (node 3 i) (node 7 i)] at h₁
    rw [hs (node 2 (next i)) (node 4 (next i)), hs (node 1 (next i)) (node 2 (next i)),
      hs (node 3 i) (node 1 (next i))] at h₂
    unfold arc path
    omega
  have h₃ : ∑ i, f (node 0 i) (node 0 (next i)) = 0 := hz 18
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_next, h₃, sub_self, add_zero]

private def rimTest (a b : Point) (k : ℤ) : Bool :=
  decide ((a.1 = 126 ∧ b.1 = 126 ∧ a.2 < b.2 ∧ k = 0) ∨
    (a.1 = -126 ∧ b.1 = -126 ∧ k = 0) ∨
    (a.2 = b.2 ∧ a.1 ≠ 126 ∧ b.1 ≠ 126 ∧ k = 0) ∨
    (a.2 = b.2 ∧ a.1 ≠ 126 ∧ b.2 = -126 ∧ k = 0) ∨
    (a.2 = b.2 ∧ a.1 = 126 ∧ b.1 ≠ 126 ∧ a.2 = 126 ∧ k = 1))

private def level (x a : Plane) : ℤ := if a 0 = 126 ∧ x 1 < a 1 then 1 else 0

private lemma rim_sound {a b : Point} {k : ℤ} {x : Plane} (hx : ∀ j, |x j| < 126)
    (h : rimTest a b k) : crossing x (embed a) (embed b) =
      level x (embed b) - level x (embed a) + k := by
  have h₀ := abs_lt.mp (hx 0)
  have h₁ := abs_lt.mp (hx 1)
  have he (q : Quad) : val q = 126 ↔ q = 126 := by rw [← map_ofNat val 126, val_inj.eq_iff]
  have hm : val (-126) = -126 := by rw [map_neg, map_ofNat]
  have hp : val 126 = 126 := map_ofNat _ _
  unfold rimTest at h
  simp only [crossing, level, turn_apply, embed, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_toLp, he]
  rcases of_decide_eq_true h with ⟨ha, hb, ht, rfl⟩ | ⟨ha, hb, rfl⟩ |
      ⟨hy, ha, hb, rfl⟩ | ⟨hy, ha, hb, rfl⟩ | ⟨hy, ha, hb, ht, rfl⟩
  · have hh : 0 < -(val b.2 - val a.2) * (x 0 - 126) * (val b.2 - val a.2) := by
      have hv := sub_pos.mpr (val_mono ht)
      exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hv) (sub_neg.mpr h₀.2)) hv
    rw [neg_sub] at hh
    simp [ha, hb, hp, ← neg_mul, hh]
    rfl
  · have hh : -(val b.2 - val a.2) * (x 0 - -126) * (val b.2 - val a.2) ≤ 0 := by
      nlinarith [mul_nonneg (sq_nonneg (val b.2 - val a.2)) (sub_nonneg.mpr h₀.1.le)]
    rw [neg_sub, sub_neg_eq_add] at hh
    simp [ha, hb, hm, ← neg_mul, hh.not_gt, show (-126 : Quad) ≠ 126 by decide +kernel]
  · simp [ha, hb, hy]
  · simp [ha, hy, hb, hm, h₁.1.not_gt]
  · simp [ha, hb, ← hy, ht, hp, h₁.2]

private lemma arc_sum {x : Plane} (hx : ∀ j, |x j| < 126) :
    (∑ i, arc (fun a b => crossing x (start a) (start b)) i) = 1 := by
  let h := fun i => level x (start (node 4 i))
  have e (i : Fin 6) : arc (fun a b => crossing x (start a) (start b)) i =
      h (next i) - h i + (if i = 0 then 1 else 0) := by
    have ht : rimTest (coords (node 4 i)) (coords (node 5 i)) 0 ∧
        rimTest (coords (node 5 i)) (coords (node 6 i)) 0 ∧
        rimTest (coords (node 6 i)) (coords (node 7 i)) 0 ∧
        rimTest (coords (node 7 i)) (coords (node 8 i)) 0 ∧
        rimTest (coords (node 8 i)) (coords (node 4 (next i))) (if i = 0 then 1 else 0) := by
      revert i
      decide +kernel
    obtain ⟨ha, hb, hc, hd, he⟩ := ht
    dsimp [arc, start, h]
    rw [rim_sound hx ha, rim_sound hx hb, rim_sound hx hc, rim_sound hx hd, rim_sound hx he]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_next, sub_self]
  simp

/-- Coordinatewise `convex_Icc` for the mesh square. -/
lemma square_convex : Convex ℝ (square 252) := by
  intro x hx y hy s t hs ht hst j
  exact abs_le.mpr (convex_Icc (𝕜 := ℝ) (-(252 / 2 : ℝ)) (252 / 2)
    (abs_le.mp (hx j)) (abs_le.mp (hy j)) hs ht hst)

/-- The union of the closures of all cell interiors is the centered square of side `252`. -/
theorem cover : (⋃ c, closure (inside (corners c))) = square 252 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun c => ?_) ?_
  · rw [(supported c).closure_inside]
    exact (supported c).tile_subset square_convex fun i => start_mem _
  have hi : {x : Plane | ∀ j, |x j| < 126} ⊆ ⋃ c, closure (inside (corners c)) := by
    intro x hx
    by_contra h
    have hh (c : Fin 19) : x ∉ tile (corners c) := by
      rw [← (supported c).closure_inside]
      exact fun e => h (Set.mem_iUnion.mpr ⟨c, e⟩)
    have he := cancel (fun a b => crossing x (start a) (start b))
      (fun _ _ => crossing_swap _ _ _) (fun c => (supported c).crossing_sum (hh c))
    exact zero_ne_one (he.symm.trans (arc_sum hx))
  intro x hx
  have hs : openSegment ℝ x 0 ⊆ {y : Plane | ∀ j, |y j| < 126} := by
    rintro y ⟨s, t, hs, ht, hst, rfl⟩ j
    rw [smul_zero, add_zero, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
    nlinarith [mul_le_mul_of_nonneg_left (hx j) hs.le]
  exact closure_minimal (hs.trans hi) (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
    (segment_subset_closure_openSegment (left_mem_segment ℝ _ _))

/-- Every initial spring segment is disjoint from the interior of cell `18`. -/
theorem avoids (e : Fin 72) :
    Disjoint (segment ℝ (start (ends e).1) (start (ends e).2)) (inside (corners 18)) := by
  obtain ⟨c, i, h⟩ := edge_face e
  have hsub : segment ℝ (start (ends e).1) (start (ends e).2) ⊆ polygonTrace (corners c) := by
    rcases h with h | h
    · rw [h]
      exact Set.subset_iUnion (fun j => segment ℝ (corners c j) (corners c (next j))) i
    rw [h, segment_symm]
    exact Set.subset_iUnion (fun j => segment ℝ (corners c j) (corners c (next j))) i
  rw [← (supported c).polygon.2.2.2, (inside_open _).frontier_eq] at hsub
  by_cases hc : c = 18
  · subst c
    exact Set.disjoint_left.mpr fun _ hx => (hsub hx).2
  exact ((separate c 18 hc).closure_left (inside_open _)).mono_left
    (hsub.trans Set.sdiff_subset)

/-- Each radial direction has norm one. -/
theorem norm_axis (i : Fin 6) : ‖axis i‖ = 1 := by
  have he : ∀ i, (coords (node 0 i)).1 ^ 2 + (coords (node 0 i)).2 ^ 2 = 36 := by
    decide +kernel
  have hh := congrArg val (he i)
  rw [map_add, map_pow, map_pow, map_ofNat] at hh
  rw [axis, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, start, embed]
  change |(1 / 6 : ℝ)| * √(val (coords (node 0 i)).1 ^ 2 + val (coords (node 0 i)).2 ^ 2) = 1
  rw [hh, show √(36 : ℝ) = 6 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr
    (by norm_num)]
  norm_num

private lemma embed_add (a b : Point) : embed (a + b) = embed a + embed b := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [embed]

private lemma embed_neg (a : Point) : embed (-a) = -embed a := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [embed]

private def scale (s : Quad) (p : Point) : Point := (s * p.1, s * p.2)

private lemma embed_scale (s : Quad) (p : Point) : embed (scale s p) = val s • embed p := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [scale, embed]

-- Axial coordinates in the basis consisting of two successive unit radii.
/-- In sector `i`, the wall node starts at `6 • axis i`. -/
theorem start_wall (i : Fin 6) : start (node 0 i) = (6 : ℝ) • axis i := by
  rw [axis, smul_smul]
  norm_num

/-- In sector `i`, the class `1` node starts at `36 • axis i`. -/
theorem start_inner (i : Fin 6) : start (node 1 i) = (36 : ℝ) • axis i := by
  have e : ∀ i, coords (node 1 i) = scale 6 (coords (node 0 i)) := by decide +kernel
  unfold start axis
  rw [e, embed_scale, map_ofNat]
  unfold start
  module

/-- The class `2` node in each sector starts at `38` times its radial direction plus `22` times
the next sector's direction. -/
theorem start_left (i : Fin 6) :
    start (node 2 i) = (38 : ℝ) • axis i + (22 : ℝ) • axis (next i) := by
  have e : ∀ i, scale 6 (coords (node 2 i)) =
      scale 38 (coords (node 0 i)) + scale 22 (coords (node 0 (next i))) := by decide +kernel
  apply smul_right_injective Plane (by norm_num : (6 : ℝ) ≠ 0)
  dsimp only [axis, start]
  rw [← map_ofNat val 6, ← embed_scale, e, embed_add, embed_scale, embed_scale]
  simp only [map_ofNat]
  module

/-- The class `3` node in each sector starts at `22` times its radial direction plus `38` times
the next sector's direction. -/
theorem start_right (i : Fin 6) :
    start (node 3 i) = (22 : ℝ) • axis i + (38 : ℝ) • axis (next i) := by
  have e : ∀ i, scale 6 (coords (node 3 i)) =
      scale 22 (coords (node 0 i)) + scale 38 (coords (node 0 (next i))) := by decide +kernel
  apply smul_right_injective Plane (by norm_num : (6 : ℝ) ≠ 0)
  dsimp only [axis, start]
  rw [← map_ofNat val 6, ← embed_scale, e, embed_add, embed_scale, embed_scale]
  simp only [map_ofNat]
  module

-- Twice the parameters of intersection of the oblique rays with the square.
private def reach (left : Bool) (i : Fin 6) : Quad :=
  let a : Quad := if left then 22 else 34
  let b : Quad := if left then 34 else 22
  let c : Quad := ⟨-15, 21⟩
  ![a, c, b, a, c, b] i

/-- In each sector the initial vector from class `2` to `4` is a multiple of `6 • axis i + 2 •
axis (next i)`, and that from class `3` to `7` is a multiple of `2 • axis i + 6 • axis (next i)`.
Each multiplier exceeds three. -/
theorem anchor (left : Bool) (i : Fin 6) :
    ∃ l : ℝ, 3 < l ∧
      start (node (if left then 4 else 7) i) - start (node (if left then 2 else 3) i) =
        l • ((if left then 6 else 2 : ℝ) • axis i +
          (if left then 2 else 6 : ℝ) • axis (next i)) := by
  have e : ∀ b i, 6 < reach b i ∧
      scale 12 (coords (node (if b then 4 else 7) i) + -coords (node (if b then 2 else 3) i)) =
      scale (reach b i) (scale (if b then 6 else 2) (coords (node 0 i)) +
        scale (if b then 2 else 6) (coords (node 0 (next i)))) := by decide +kernel
  obtain ⟨h, he⟩ := e left i
  have hh := val_mono h
  rw [map_ofNat] at hh
  refine ⟨val (reach left i) / 2, by linarith, ?_⟩
  have he' := congrArg embed he
  simp only [embed_scale, embed_add, embed_neg, map_ofNat] at he'
  apply smul_right_injective Plane (by norm_num : (12 : ℝ) ≠ 0)
  dsimp only [axis, start]
  rw [sub_eq_add_neg, he']
  cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, map_ofNat] <;> module

/-- The sum of two radial directions two sectors apart equals the intervening direction. -/
theorem axis_rec (i : Fin 6) : axis i + axis (next (next i)) = axis (next i) := by
  have he : ∀ j, coords (node 0 j) + coords (node 0 (next (next j))) = coords (node 0 (next j)) :=
    by decide +kernel
  unfold axis start
  rw [← smul_add, ← embed_add, he]

/-- Advancing three sectors negates the radial direction. -/
theorem axis_opposite (i : Fin 6) : axis (i + 3) = -axis i := by
  have he : ∀ j, coords (node 0 (j + 3)) = -coords (node 0 j) := by decide +kernel
  unfold axis start
  rw [he, embed_neg, smul_neg]

end

end WantedExt.Biology.HexagonalSpringNetworkWanted.Mesh
