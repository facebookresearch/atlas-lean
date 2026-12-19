/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationDefs
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial diameter bound for the triangulation flip graph

Internal proof that the flip graph of any point set of `n` points in general position has diameter
at most `n * n` (`exists_walk_le_sq_of_triangulation`, instantiated to `T₁ i` and `T₂ i` in
`exists_walk_le_sq`).

The quadratic upper bound on the flip distance between triangulations of an `n`-point set is due to
C. L. Lawson, *Software for C¹ surface interpolation*, in J. Rice, ed., *Mathematical Software III*,
Academic Press, New York (1977), pp. 161–194 (not read; unverified), as credited by A. Lubiw and
V. Pathak, *Flip Distance Between Two Triangulations of a Point-Set is NP-complete*,
arXiv:1205.2425v1 (2012), §1.2, p. 2. The generic lifting argument below is derived here, lifting
the points to a generic perturbation of the paraboloid `z = x ^ 2 + y ^ 2`:

* affine height interpolation `planeHeight` over noncollinear triangles via barycentric
  coordinates, and the shared-edge comparison formula `planeHeight_sub_of_shared_edge`;
* existence of a generic strictly convex height function `h : Fin n → ℝ` (no four lifted points
  coplanar, and every point of the set strictly inside a triangle of three others lies strictly
  below the lifted plane of that triangle);
* straight-line triangle walk (`walk_emptyTri`) proving both covering of `convexHull ℝ (range pts)`
  by empty triangles and local-to-global convexity of reflex-free triangulations;
* pointwise monotonicity of the piecewise-linear height under reflex-edge flips, giving
  termination in at most `n.choose 2` flips to the unique reflex-free triangulation and a walk of
  length at most `2 * n.choose 2 ≤ n * n` between any two triangulations.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter

open Set
open ConstrainedTriangulation (SegmentsMeetAtEndpoints point)
open Cslib.Algorithms.Lean.Geometry (cross Straddles triangle_mem_iff_edge_signs)
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry

/-! ### Affine height interpolation on triangles -/

-- Affine height function interpolating `h` at the three vertices `pts a, pts b, pts c`.
noncomputable def planeHeight {n : ℕ} (pts : Fin n → ℝ × ℝ) (h : Fin n → ℝ)
    (a b c : Fin n) (x : ℝ × ℝ) : ℝ :=
  bary1 (pts a) (pts b) (pts c) x * h a +
  bary2 (pts a) (pts b) (pts c) x * h b +
  bary3 (pts a) (pts b) (pts c) x * h c

theorem planeHeight_left {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ} {a b c : Fin n}
    (ho : Orient pts a b c ≠ 0) : planeHeight pts h a b c (pts a) = h a := by
  have hb := bary_left ho
  simp [planeHeight, hb.1, hb.2.1, hb.2.2]

theorem planeHeight_mid {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ} {a b c : Fin n}
    (ho : Orient pts a b c ≠ 0) : planeHeight pts h a b c (pts b) = h b := by
  have hb := bary_mid ho
  simp [planeHeight, hb.1, hb.2.1, hb.2.2]

theorem planeHeight_right {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ} {a b c : Fin n}
    (ho : Orient pts a b c ≠ 0) : planeHeight pts h a b c (pts c) = h c := by
  have hb := bary_right ho
  simp [planeHeight, hb.1, hb.2.1, hb.2.2]

theorem planeHeight_affine {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ} {a b c : Fin n}
    {x y : ℝ × ℝ} {r s : ℝ} (hrs : r + s = 1) :
    planeHeight pts h a b c (r • x + s • y) =
      r * planeHeight pts h a b c x + s * planeHeight pts h a b c y := by
  dsimp only [planeHeight]
  rw [bary1_affine hrs, bary2_affine hrs, bary3_affine hrs]
  ring

theorem planeHeight_comb3 {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ} {a b c : Fin n}
    {u v w : ℝ × ℝ} {α β γ : ℝ} (hsum : α + β + γ = 1) :
    planeHeight pts h a b c (α • u + β • v + γ • w) =
      α * planeHeight pts h a b c u + β * planeHeight pts h a b c v +
        γ * planeHeight pts h a b c w := by
  have hcr : ∀ p q : ℝ × ℝ,
      cross p (α • u + β • v + γ • w - q) =
        α * cross p (u - q) + β * cross p (v - q) + γ * cross p (w - q) := by
    intro p q
    have hγ : γ = 1 - α - β := by linarith
    simp only [hγ, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  dsimp only [planeHeight, bary1, bary2, bary3]
  rw [hcr, hcr, hcr]
  ring

-- Evaluation on an edge `a b` depends only on `h a` and `h b`.
theorem planeHeight_on_edge {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ} {a b c : Fin n}
    (ho : Orient pts a b c ≠ 0) (t : ℝ) :
    planeHeight pts h a b c ((1 - t) • pts a + t • pts b) = (1 - t) * h a + t * h b := by
  rw [planeHeight_affine (by ring), planeHeight_left ho, planeHeight_mid ho]

-- Two triangles with the same vertex set define the same affine plane.
theorem planeHeight_eq_of_finset_eq {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ}
    {a b c a' b' c' : Fin n}
    (ho : Orient pts a b c ≠ 0) (ho' : Orient pts a' b' c' ≠ 0)
    (heq : ({a, b, c} : Finset (Fin n)) = {a', b', c'}) (x : ℝ × ℝ) :
    planeHeight pts h a b c x = planeHeight pts h a' b' c' x := by
  have hat : ∀ v : Fin n, v ∈ ({a, b, c} : Finset (Fin n)) →
      planeHeight pts h a b c (pts v) = h v := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact planeHeight_left ho
    · exact planeHeight_mid ho
    · exact planeHeight_right ho
  have ha' : a' ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ by simp
  have hb' : b' ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ by simp
  have hc' : c' ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ by simp
  conv_lhs => rw [← bary_comb ho' x]
  rw [planeHeight_comb3 (bary_sum ho' x), hat a' ha', hat b' hb', hat c' hc']
  rfl

-- Key shared-edge comparison identity: difference of two planes sharing edge `a b`.
theorem planeHeight_sub_of_shared_edge {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ}
    {a b c d : Fin n} (ho1 : Orient pts a b c ≠ 0) (ho2 : Orient pts b a d ≠ 0) (x : ℝ × ℝ) :
    planeHeight pts h b a d x - planeHeight pts h a b c x =
      bary3 (pts b) (pts a) (pts d) x * (h d - planeHeight pts h a b c (pts d)) := by
  have h1 : planeHeight pts h a b c x =
      bary1 (pts b) (pts a) (pts d) x * h b + bary2 (pts b) (pts a) (pts d) x * h a +
        bary3 (pts b) (pts a) (pts d) x * planeHeight pts h a b c (pts d) := by
    conv_lhs => rw [← bary_comb ho2 x]
    rw [planeHeight_comb3 (bary_sum ho2 x), planeHeight_mid ho1, planeHeight_left ho1]
  dsimp only [planeHeight] at h1 ⊢
  linarith

-- `d` lies strictly below the plane of `abc` iff `c` lies strictly below the plane of `bad`.
theorem planeHeight_lt_symm {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ} {a b c d : Fin n}
    (ho1 : 0 < Orient pts a b c) (ho2 : 0 < Orient pts b a d) :
    h d < planeHeight pts h a b c (pts d) ↔ h c < planeHeight pts h b a d (pts c) := by
  have hsub := planeHeight_sub_of_shared_edge (h := h) ho1.ne' ho2.ne' (pts c)
  rw [planeHeight_right ho1.ne'] at hsub
  have hb3_neg : bary3 (pts b) (pts a) (pts d) (pts c) < 0 := by
    dsimp only [bary3]
    have hnum : cross (pts a - pts b) (pts c - pts b) = -Orient pts a b c := by
      simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (by linarith) ho2
  constructor <;> intro hlt <;> nlinarith

-- Symmetry of the coplanarity condition across a shared edge.
theorem planeHeight_eq_symm_cd {n : ℕ} {pts : Fin n → ℝ × ℝ} (hgp : GeneralPosition pts)
    {h : Fin n → ℝ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    planeHeight pts h a b c (pts d) = h d ↔ planeHeight pts h b a d (pts c) = h c := by
  have ho1 : Orient pts a b c ≠ 0 := orient_ne_zero hgp hab hbc hac
  have ho2 : Orient pts b a d ≠ 0 := orient_ne_zero hgp hab.symm had hbd
  have hsub := planeHeight_sub_of_shared_edge (h := h) ho1 ho2 (pts c)
  rw [planeHeight_right ho1] at hsub
  have hb3 : bary3 (pts b) (pts a) (pts d) (pts c) ≠ 0 := by
    dsimp only [bary3]
    exact div_ne_zero (orient_ne_zero hgp hab.symm hac hbc) ho2
  constructor
  · intro he
    have : planeHeight pts h b a d (pts c) - h c = 0 := by rw [hsub, he, sub_self, mul_zero]
    linarith
  · intro he
    have h0 : bary3 (pts b) (pts a) (pts d) (pts c) *
        (h d - planeHeight pts h a b c (pts d)) = 0 := by
      rw [← hsub, he, sub_self]
    have h0' := (mul_eq_zero.mp h0).resolve_left hb3
    linarith

/-! ### Generic strictly convex lifting -/

-- For points in general position, no four lifted points are coplanar.
def GenericHeight {n : ℕ} (pts : Fin n → ℝ × ℝ) (h : Fin n → ℝ) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c →
    planeHeight pts h a b c (pts d) ≠ h d

-- Every vertex strictly inside a triangle lies strictly below the lifted plane of that triangle.
def StrictlyConvexHeight {n : ℕ} (pts : Fin n → ℝ × ℝ) (h : Fin n → ℝ) : Prop :=
  ∀ a b c d : Fin n, 0 < Orient pts a b c →
    pts d ∈ interior (convexHull ℝ {pts a, pts b, pts c}) →
    h d < planeHeight pts h a b c (pts d)

-- Paraboloid strict convexity identity in `ℝ²`.
private theorem paraboloid_gap {a b c d : ℝ × ℝ} {α β γ : ℝ}
    (hsum : α + β + γ = 1) (hd : d = α • a + β • b + γ • c) :
    α * (a.1 ^ 2 + a.2 ^ 2) + β * (b.1 ^ 2 + b.2 ^ 2) + γ * (c.1 ^ 2 + c.2 ^ 2) -
        (d.1 ^ 2 + d.2 ^ 2) =
      α * β * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) +
      β * γ * ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) +
      γ * α * ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) := by
  have hd1 : d.1 = α * a.1 + β * b.1 + γ * c.1 := by rw [hd]; simp
  have hd2 : d.2 = α * a.2 + β * b.2 + γ * c.2 := by rw [hd]; simp
  have hγ : γ = 1 - α - β := by linarith
  rw [hd1, hd2, hγ]
  ring

-- Paraboloid lifting lies strictly below any enclosing triangle plane at an interior vertex.
private theorem paraboloid_strictly_convex {n : ℕ} {pts : Fin n → ℝ × ℝ} {a b c d : Fin n}
    (ho : 0 < Orient pts a b c)
    (hin : pts d ∈ interior (convexHull ℝ {pts a, pts b, pts c})) :
    ((pts d).1 ^ 2 + (pts d).2 ^ 2) <
      planeHeight pts (fun v => (pts v).1 ^ 2 + (pts v).2 ^ 2) a b c (pts d) := by
  have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary ho.ne').2.mp hin
  have hsum := bary_sum ho.ne' (pts d)
  have hcomb := (bary_comb ho.ne' (pts d)).symm
  have hab_ne : pts a ≠ pts b := by
    intro he; apply ho.ne'; simp [Orient, he, cross]
  have hab_sq : 0 < ((pts a).1 - (pts b).1) ^ 2 + ((pts a).2 - (pts b).2) ^ 2 := by
    have hne : (pts a).1 - (pts b).1 ≠ 0 ∨ (pts a).2 - (pts b).2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hab_ne (Prod.ext (by linarith) (by linarith))
    rcases hne with h' | h'
    · nlinarith [sq_pos_of_ne_zero h', sq_nonneg ((pts a).2 - (pts b).2)]
    · nlinarith [sq_pos_of_ne_zero h', sq_nonneg ((pts a).1 - (pts b).1)]
  have hpg := paraboloid_gap hsum hcomb
  have ht1 : 0 < bary1 (pts a) (pts b) (pts c) (pts d) *
      bary2 (pts a) (pts b) (pts c) (pts d) *
      (((pts a).1 - (pts b).1) ^ 2 + ((pts a).2 - (pts b).2) ^ 2) :=
    mul_pos (mul_pos h1 h2) hab_sq
  have ht2 : 0 ≤ bary2 (pts a) (pts b) (pts c) (pts d) *
      bary3 (pts a) (pts b) (pts c) (pts d) *
      (((pts b).1 - (pts c).1) ^ 2 + ((pts b).2 - (pts c).2) ^ 2) :=
    mul_nonneg (mul_nonneg h2.le h3.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have ht3 : 0 ≤ bary3 (pts a) (pts b) (pts c) (pts d) *
      bary1 (pts a) (pts b) (pts c) (pts d) *
      (((pts c).1 - (pts a).1) ^ 2 + ((pts c).2 - (pts a).2) ^ 2) :=
    mul_nonneg (mul_nonneg h3.le h1.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  dsimp only [planeHeight]
  linarith

-- Positive margin around the paraboloid lifting preserving strict convexity on interior vertices.
private theorem exists_strictlyConvex_ball {n : ℕ} (pts : Fin n → ℝ × ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ h : Fin n → ℝ, (∀ v : Fin n, |h v - ((pts v).1 ^ 2 + (pts v).2 ^ 2)| < δ) →
        StrictlyConvexHeight pts h := by
  classical
  cases n with
  | zero => exact ⟨1, zero_lt_one, fun _ _ a => a.elim0⟩
  | succ m =>
    let f : Fin (m + 1) → ℝ := fun v => (pts v).1 ^ 2 + (pts v).2 ^ 2
    let margin (q : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) : ℝ :=
      if 0 < Orient pts q.1 q.2.1 q.2.2.1 ∧
          pts q.2.2.2 ∈ interior (convexHull ℝ {pts q.1, pts q.2.1, pts q.2.2.1}) then
        (planeHeight pts f q.1 q.2.1 q.2.2.1 (pts q.2.2.2) - f q.2.2.2) / 2
      else 1
    have hm_pos : ∀ q, 0 < margin q := by
      intro ⟨a, b, c, d⟩
      dsimp only [margin]
      split_ifs with hq
      · exact half_pos (sub_pos.mpr (paraboloid_strictly_convex hq.1 hq.2))
      · exact zero_lt_one
    have hne : (Finset.univ :
        Finset (Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1))).Nonempty :=
      ⟨(0, 0, 0, 0), Finset.mem_univ _⟩
    obtain ⟨q0, _, hmin⟩ := Finset.univ.exists_min_image margin hne
    refine ⟨margin q0, hm_pos q0, fun h hball a b c d ho hin => ?_⟩
    have hle : margin q0 ≤ margin (a, b, c, d) := hmin _ (Finset.mem_univ _)
    have hmq : margin (a, b, c, d) = (planeHeight pts f a b c (pts d) - f d) / 2 := by
      dsimp only [margin]; simp [ho, hin]
    have hgap : 2 * margin q0 ≤ planeHeight pts f a b c (pts d) - f d := by linarith
    have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary ho.ne').2.mp hin
    have hsum := bary_sum ho.ne' (pts d)
    have ha := (abs_lt.mp (hball a)).1
    have hb := (abs_lt.mp (hball b)).1
    have hc := (abs_lt.mp (hball c)).1
    have hd := (abs_lt.mp (hball d)).2
    have m1 := mul_lt_mul_of_pos_left (show f a - margin q0 < h a by dsimp only [f]; linarith) h1
    have m2 := mul_lt_mul_of_pos_left (show f b - margin q0 < h b by dsimp only [f]; linarith) h2
    have m3 := mul_lt_mul_of_pos_left (show f c - margin q0 < h c by dsimp only [f]; linarith) h3
    have hδsum :
        bary1 (pts a) (pts b) (pts c) (pts d) * margin q0 +
        bary2 (pts a) (pts b) (pts c) (pts d) * margin q0 +
        bary3 (pts a) (pts b) (pts c) (pts d) * margin q0 = margin q0 := by
      rw [← add_mul, ← add_mul, hsum, one_mul]
    dsimp only [planeHeight] at hgap ⊢
    change h d - f d < margin q0 at hd
    linarith

-- Perturb any height function `f` within `δ > 0` to avoid four coplanar lifted points.
private theorem exists_generic_in_ball {n : ℕ} {pts : Fin n → ℝ × ℝ}
    (hgp : GeneralPosition pts) (f : Fin n → ℝ) {δ : ℝ} (hδpos : 0 < δ) :
    ∃ h : Fin n → ℝ, (∀ v : Fin n, |h v - f v| < δ) ∧ GenericHeight pts h := by
  classical
  have hstep : ∀ m : ℕ, m ≤ n →
      ∃ h : Fin n → ℝ,
        (∀ v : Fin n, |h v - f v| < δ) ∧
        (∀ a b c d : Fin n, a.1 < m → b.1 < m → c.1 < m → d.1 < m →
          a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c →
          planeHeight pts h a b c (pts d) ≠ h d) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨f, fun v => by simpa using hδpos, fun a _ _ _ ha => (Nat.not_lt_zero _ ha).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨h, hball, hgen⟩ := ih (Nat.le_of_succ_le hm)
      let km : Fin n := ⟨m, hm⟩
      let bad : Finset ℝ :=
        (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
          t.1.1 < m ∧ t.2.1.1 < m ∧ t.2.2.1 < m ∧
            t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2).image
          fun t => planeHeight pts h t.1 t.2.1 t.2.2 (pts km)
      have hinf : (Set.Ioo (f km - δ) (f km + δ)).Infinite := Set.Ioo_infinite (by linarith)
      obtain ⟨y, hyIoo, hybad⟩ := (hinf.sdiff (bad.finite_toSet)).nonempty
      let h' : Fin n → ℝ := Function.update h km y
      have hh'_self : h' km = y := Function.update_self km y h
      have hh'_lt : ∀ v : Fin n, v.1 < m → h' v = h v := by
        intro v hv
        have hv_ne : v ≠ km := fun he => by subst he; exact Nat.lt_irrefl m hv
        exact Function.update_of_ne hv_ne y h
      have hball' : ∀ v : Fin n, |h' v - f v| < δ := by
        intro v
        by_cases hv : v = km
        · subst hv
          rw [hh'_self, abs_lt]
          exact ⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩
        · dsimp only [h']
          rw [Function.update_of_ne hv]
          exact hball v
      have hgen' : ∀ a b c d : Fin n, a.1 < m + 1 → b.1 < m + 1 → c.1 < m + 1 → d.1 < m + 1 →
          a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c →
          planeHeight pts h' a b c (pts d) ≠ h' d := by
        intro a b c d ha hb hc hd hab hbc hac hda hdb hdc
        have hplane_eq : ∀ u v w : Fin n, u.1 < m → v.1 < m → w.1 < m →
            ∀ x, planeHeight pts h' u v w x = planeHeight pts h u v w x := by
          intro u v w hu hv hw x
          simp only [planeHeight, hh'_lt u hu, hh'_lt v hv, hh'_lt w hw]
        have hnotbad : ∀ u v w : Fin n, u.1 < m → v.1 < m → w.1 < m →
            u ≠ v → v ≠ w → u ≠ w → planeHeight pts h u v w (pts km) ≠ y := by
          intro u v w hu hv hw huv hvw huw he
          apply hybad
          rw [Finset.mem_coe, ← he]
          exact Finset.mem_image.mpr ⟨(u, v, w), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hu, hv, hw, huv, hvw, huw⟩, rfl⟩
        by_cases hd_eq : d = km
        · subst d
          have ha' : a.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha)
            (fun h1 => hda (Fin.ext h1.symm))
          have hb' : b.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb)
            (fun h1 => hdb (Fin.ext h1.symm))
          have hc' : c.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc)
            (fun h1 => hdc (Fin.ext h1.symm))
          rw [hplane_eq a b c ha' hb' hc', hh'_self]
          exact hnotbad a b c ha' hb' hc' hab hbc hac
        · have hd' : d.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hd)
            (fun h1 => hd_eq (Fin.ext h1))
          by_cases ha_eq : a = km
          · subst a
            have hb' : b.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb)
              (fun h1 => hab (Fin.ext h1.symm))
            have hc' : c.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc)
              (fun h1 => hac (Fin.ext h1.symm))
            intro he
            have he1 : planeHeight pts h' b c km (pts d) = h' d := by
              have hperm := planeHeight_eq_of_finset_eq (h := h')
                (orient_ne_zero hgp hab hbc hac) (orient_ne_zero hgp hbc hac.symm hab.symm)
                (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) (pts d)
              linarith
            have he2 :=
              (planeHeight_eq_symm_cd hgp hbc hab.symm hdb.symm hac.symm hdc.symm).mp he1
            rw [hplane_eq c b d hc' hb' hd', hh'_self] at he2
            exact hnotbad c b d hc' hb' hd' hbc.symm hdb.symm hdc.symm he2
          by_cases hb_eq : b = km
          · subst b
            have ha' : a.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha)
              (fun h1 => hab (Fin.ext h1))
            have hc' : c.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc)
              (fun h1 => hbc (Fin.ext h1.symm))
            intro he
            have he1 : planeHeight pts h' c a km (pts d) = h' d := by
              have hperm := planeHeight_eq_of_finset_eq (h := h')
                (orient_ne_zero hgp hab hbc hac) (orient_ne_zero hgp hac.symm hab hbc.symm)
                (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) (pts d)
              linarith
            have he2 :=
              (planeHeight_eq_symm_cd hgp hac.symm hbc.symm hdc.symm hab hda.symm).mp he1
            rw [hplane_eq a c d ha' hc' hd', hh'_self] at he2
            exact hnotbad a c d ha' hc' hd' hac hdc.symm hda.symm he2
          by_cases hc_eq : c = km
          · subst c
            have ha' : a.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha)
              (fun h1 => hac (Fin.ext h1))
            have hb' : b.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb)
              (fun h1 => hbc (Fin.ext h1))
            intro he
            have he2 := (planeHeight_eq_symm_cd hgp hab hac hda.symm hbc hdb.symm).mp he
            rw [hplane_eq b a d hb' ha' hd', hh'_self] at he2
            exact hnotbad b a d hb' ha' hd' hab.symm hda.symm hdb.symm he2
          · have ha' : a.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha)
              (fun h1 => ha_eq (Fin.ext h1))
            have hb' : b.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb)
              (fun h1 => hb_eq (Fin.ext h1))
            have hc' : c.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc)
              (fun h1 => hc_eq (Fin.ext h1))
            rw [hplane_eq a b c ha' hb' hc', hh'_lt d hd']
            exact hgen a b c d ha' hb' hc' hd' hab hbc hac hda hdb hdc
      exact ⟨h', hball', hgen'⟩
  obtain ⟨h, hball, hgen⟩ := hstep n le_rfl
  exact ⟨h, hball, fun a b c d => hgen a b c d a.2 b.2 c.2 d.2⟩

-- Existence of a generic strictly convex height function for any point set in general position.
theorem exists_generic_strictlyConvex_height {n : ℕ} {pts : Fin n → ℝ × ℝ}
    (hgp : GeneralPosition pts) :
    ∃ h : Fin n → ℝ, GenericHeight pts h ∧ StrictlyConvexHeight pts h := by
  obtain ⟨δ, hδpos, hsc⟩ := exists_strictlyConvex_ball pts
  obtain ⟨h, hball, hgen⟩ :=
    exists_generic_in_ball hgp (fun v => (pts v).1 ^ 2 + (pts v).2 ^ 2) hδpos
  exact ⟨h, hgen, hsc h hball⟩

-- Under a strictly convex height function, a reflex interior edge forces a strictly convex quad.
theorem crosses_of_reflex {n : ℕ} {pts : Fin n → ℝ × ℝ} (hgp : GeneralPosition pts)
    {h : Fin n → ℝ} (hsc : StrictlyConvexHeight pts h) {a b c d : Fin n}
    (ho1 : 0 < Orient pts a b c) (ho2 : 0 < Orient pts b a d)
    (href : h d < planeHeight pts h a b c (pts d)) :
    Crosses pts a b c d := by
  have hab : a ≠ b := by rintro rfl; simp [Orient, cross] at ho1
  have hac : a ≠ c := by rintro rfl; simp [Orient, cross] at ho1
  have hbc : b ≠ c := by rintro rfl; simp [Orient, cross] at ho1
  have had : a ≠ d := by rintro rfl; simp [Orient, cross] at ho2
  have hbd : b ≠ d := by rintro rfl; simp [Orient, cross] at ho2
  have hcd : c ≠ d := by
    rintro rfl; rw [orient_swap_ab] at ho2; linarith
  have hba_d : Orient pts a b d < 0 := by rw [orient_swap_ab] at ho2; linarith
  refine ⟨?_, Or.inl ⟨ho1, hba_d⟩⟩
  have hdiff : Orient pts c d b - Orient pts c d a = Orient pts a b c + Orient pts b a d := by
    simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have hca_ne : Orient pts c d a ≠ 0 := orient_ne_zero hgp hcd had.symm hac.symm
  have hcb_ne : Orient pts c d b ≠ 0 := orient_ne_zero hgp hcd hbd.symm hbc.symm
  rcases lt_or_gt_of_ne hca_ne with hca_neg | hca_pos
  · rcases lt_or_gt_of_ne hcb_ne with hcb_neg | hcb_pos
    · -- Both `Orient c d a < 0` and `Orient c d b < 0`: `b ∈ interior △dca`, contradicting `hsc`.
      exfalso
      have hdca : 0 < Orient pts d c a := by rw [orient_swap_ab]; linarith
      have hdcb : 0 < Orient pts d c b := by rw [orient_swap_ab]; linarith
      have hbin : pts b ∈ interior (convexHull ℝ {pts d, pts c, pts a}) := by
        rw [(mem_triangle_iff_bary hdca.ne').2]
        dsimp only [bary1, bary2, bary3]
        have h1 : cross (pts a - pts c) (pts b - pts c) = Orient pts a b c := by
          simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
        have h2 : cross (pts d - pts a) (pts b - pts a) = Orient pts b a d := by
          simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
        exact ⟨by rw [h1]; exact div_pos ho1 hdca,
          by rw [h2]; exact div_pos ho2 hdca,
          div_pos hdcb hdca⟩
      have hlt := hsc d c a b hdca hbin
      have h1 : planeHeight pts h a b c (pts b) =
          bary1 (pts d) (pts c) (pts a) (pts b) * planeHeight pts h a b c (pts d) +
          bary2 (pts d) (pts c) (pts a) (pts b) * h c +
          bary3 (pts d) (pts c) (pts a) (pts b) * h a := by
        conv_lhs => rw [← bary_comb hdca.ne' (pts b)]
        rw [planeHeight_comb3 (bary_sum hdca.ne' (pts b)),
          planeHeight_right ho1.ne', planeHeight_left ho1.ne']
      rw [planeHeight_mid ho1.ne'] at h1
      have hb1_pos : 0 < bary1 (pts d) (pts c) (pts a) (pts b) :=
        ((mem_triangle_iff_bary hdca.ne').2.mp hbin).1
      dsimp only [planeHeight] at hlt
      nlinarith
    · exact Or.inr ⟨hca_neg, hcb_pos⟩
  · -- `0 < Orient c d a`, hence `0 < Orient c d b`: `a ∈ interior △cdb`, contradicting `hsc`.
    exfalso
    have hcdb : 0 < Orient pts c d b := by linarith
    have hain : pts a ∈ interior (convexHull ℝ {pts c, pts d, pts b}) := by
      rw [(mem_triangle_iff_bary hcdb.ne').2]
      dsimp only [bary1, bary2, bary3]
      have h1 : cross (pts b - pts d) (pts a - pts d) = Orient pts b a d := by
        simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
      have h2 : cross (pts c - pts b) (pts a - pts b) = Orient pts a b c := by
        simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
      exact ⟨by rw [h1]; exact div_pos ho2 hcdb,
        by rw [h2]; exact div_pos ho1 hcdb,
        div_pos hca_pos hcdb⟩
    have hlt := hsc c d b a hcdb hain
    have h1 : planeHeight pts h a b c (pts a) =
        bary1 (pts c) (pts d) (pts b) (pts a) * h c +
        bary2 (pts c) (pts d) (pts b) (pts a) * planeHeight pts h a b c (pts d) +
        bary3 (pts c) (pts d) (pts b) (pts a) * h b := by
      conv_lhs => rw [← bary_comb hcdb.ne' (pts a)]
      rw [planeHeight_comb3 (bary_sum hcdb.ne' (pts a)),
        planeHeight_right ho1.ne', planeHeight_mid ho1.ne']
    rw [planeHeight_left ho1.ne'] at h1
    have hb2_pos : 0 < bary2 (pts c) (pts d) (pts b) (pts a) :=
      ((mem_triangle_iff_bary hcdb.ne').2.mp hain).2.1
    dsimp only [planeHeight] at hlt
    nlinarith

/-! ### Straight-line walk across empty triangles, covering, and local-to-global convexity -/

-- For any nonempty open triangle and any point `q`, there is a point `p` in the interior of the
-- triangle whose open segment to `q` avoids all vertices `pts w`.
private theorem exists_generic_start {n : ℕ} {pts : Fin n → ℝ × ℝ} {a b c : Fin n}
    (ho : 0 < Orient pts a b c) (q : ℝ × ℝ) :
    ∃ p ∈ interior (convexHull ℝ {pts a, pts b, pts c}),
      ∀ w : Fin n, pts w ∉ openSegment ℝ p q := by
  classical
  -- Take a short horizontal/edge segment inside `interior △abc` not collinear with `q`.
  let p0 : ℝ × ℝ := ((1 : ℝ) / 3) • pts a + ((1 : ℝ) / 3) • pts b + ((1 : ℝ) / 3) • pts c
  let p1 : ℝ × ℝ := ((1 : ℝ) / 2) • pts a + ((1 : ℝ) / 4) • pts b + ((1 : ℝ) / 4) • pts c
  let p2 : ℝ × ℝ := ((1 : ℝ) / 4) • pts a + ((1 : ℝ) / 2) • pts b + ((1 : ℝ) / 4) • pts c
  have hmem : ∀ u : ℝ × ℝ, (u = p0 ∨ u = p1 ∨ u = p2) →
      u ∈ interior (convexHull ℝ {pts a, pts b, pts c}) := by
    intro u hu
    rw [(mem_triangle_iff_bary ho.ne').2]
    rcases hu with rfl | rfl | rfl
    · have ⟨h1, h2, h3⟩ := bary_unique ho.ne' (α := 1 / 3) (β := 1 / 3) (γ := 1 / 3)
        (by norm_num) rfl
      rw [← h1, ← h2, ← h3]; norm_num
    · have ⟨h1, h2, h3⟩ := bary_unique ho.ne' (α := 1 / 2) (β := 1 / 4) (γ := 1 / 4)
        (by norm_num) rfl
      rw [← h1, ← h2, ← h3]; norm_num
    · have ⟨h1, h2, h3⟩ := bary_unique ho.ne' (α := 1 / 4) (β := 1 / 2) (γ := 1 / 4)
        (by norm_num) rfl
      rw [← h1, ← h2, ← h3]; norm_num
  -- `p0, p1, p2` are noncollinear, so `q` is not collinear with both `(p0, p1)` and `(p0, p2)`.
  have hnoncol : cross (p1 - p0) (p2 - p0) ≠ 0 := by
    have heq : cross (p1 - p0) (p2 - p0) = Orient pts a b c / 48 := by
      dsimp only [p0, p1, p2, Orient, cross]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [heq]; exact div_ne_zero ho.ne' (by norm_num)
  have hseg : ∃ u v : ℝ × ℝ,
      u ∈ interior (convexHull ℝ {pts a, pts b, pts c}) ∧
      v ∈ interior (convexHull ℝ {pts a, pts b, pts c}) ∧
      cross (v - u) (q - u) ≠ 0 := by
    by_cases hq0 : q = p0
    · refine ⟨p1, p2, hmem p1 (Or.inr (Or.inl rfl)), hmem p2 (Or.inr (Or.inr rfl)), ?_⟩
      subst hq0
      have heq : cross (p2 - p1) (p0 - p1) = cross (p1 - p0) (p2 - p0) := by
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq]; exact hnoncol
    · by_cases h1 : cross (p1 - p0) (q - p0) ≠ 0
      · exact ⟨p0, p1, hmem p0 (Or.inl rfl), hmem p1 (Or.inr (Or.inl rfl)), h1⟩
      · push Not at h1
        have h2 : cross (p2 - p0) (q - p0) ≠ 0 := by
          intro h2
          have hne : (q - p0).1 ≠ 0 ∨ (q - p0).2 ≠ 0 := by
            by_contra h0; push Not at h0
            simp only [Prod.fst_sub, Prod.snd_sub] at h0
            exact hq0 (Prod.ext (by linarith) (by linarith))
          simp only [cross] at h1 h2 hnoncol
          rcases hne with hx | hy
          · apply hnoncol
            have hmul : (q - p0).1 *
                ((p1 - p0).1 * (p2 - p0).2 - (p2 - p0).1 * (p1 - p0).2) = 0 := by
              linear_combination -(p1 - p0).1 * h2 + (p2 - p0).1 * h1
            exact (mul_eq_zero.mp hmul).resolve_left hx
          · apply hnoncol
            have hmul : (q - p0).2 *
                ((p1 - p0).1 * (p2 - p0).2 - (p2 - p0).1 * (p1 - p0).2) = 0 := by
              linear_combination -(p1 - p0).2 * h2 + (p2 - p0).2 * h1
            exact (mul_eq_zero.mp hmul).resolve_left hy
        exact ⟨p0, p2, hmem p0 (Or.inl rfl), hmem p2 (Or.inr (Or.inr rfl)), h2⟩
  obtain ⟨u, v, hu, hv, huvq⟩ := hseg
  -- For each `w : Fin n`, `cross (pts w - q) (p(t) - q) = 0` is linear in `t` with at most 1 root.
  let bad : Finset ℝ :=
    Finset.univ.image fun w : Fin n =>
      -cross (pts w - q) (u - q) / cross (pts w - q) (v - u)
  obtain ⟨t, htIoo, htbad⟩ :=
    ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).sdiff bad.finite_toSet).nonempty
  let p := (1 - t) • u + t • v
  have hp_in : p ∈ interior (convexHull ℝ {pts a, pts b, pts c}) := by
    have ⟨hu1, hu2, hu3⟩ := (mem_triangle_iff_bary ho.ne').2.mp hu
    have ⟨hv1, hv2, hv3⟩ := (mem_triangle_iff_bary ho.ne').2.mp hv
    rw [(mem_triangle_iff_bary ho.ne').2]
    dsimp only [p]
    rw [bary1_affine (by ring), bary2_affine (by ring), bary3_affine (by ring)]
    exact ⟨by nlinarith [htIoo.1, htIoo.2], by nlinarith [htIoo.1, htIoo.2],
      by nlinarith [htIoo.1, htIoo.2]⟩
  refine ⟨p, hp_in, fun w hw => ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ, hwc⟩ := hw
  have hcol : cross (pts w - q) (p - q) = 0 := by
    have hα' : α = 1 - β := by linarith
    have heq : pts w - q = (1 - β) • (p - q) := by
      rw [← hwc, hα']; apply Prod.ext <;> simp <;> ring
    rw [heq]; simp [cross]; ring
  have hlin : cross (pts w - q) (p - q) =
      cross (pts w - q) (u - q) + t * cross (pts w - q) (v - u) := by
    dsimp only [p]
    simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  by_cases hden : cross (pts w - q) (v - u) = 0
  · rw [hden, mul_zero, add_zero] at hlin
    have h1 : cross (pts w - q) (u - q) = 0 := by linarith
    have h2 : cross (pts w - q) (v - u) = 0 := hden
    have hwq : pts w ≠ q := by
      intro he
      have h0 : α • (p - q) = 0 := by
        have hβ' : β = 1 - α := by linarith
        have : pts w - q = α • (p - q) := by rw [← hwc, hβ']; apply Prod.ext <;> simp <;> ring
        rw [← this, he, sub_self]
      have hpq : p = q := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hα.ne')
      -- `p = q` contradicts `cross (v - u) (q - u) ≠ 0` since `p` lies on line `uv`!
      apply huvq
      rw [← hpq]; dsimp only [p]
      simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hne : (pts w - q).1 ≠ 0 ∨ (pts w - q).2 ≠ 0 := by
      by_contra h0; push Not at h0
      simp only [Prod.fst_sub, Prod.snd_sub] at h0
      exact hwq (Prod.ext (by linarith) (by linarith))
    simp only [cross] at h1 h2 huvq
    have huvq' : (v - u).1 * (u - q).2 - (u - q).1 * (v - u).2 ≠ 0 := by
      intro he; apply huvq
      simp only [Prod.fst_sub, Prod.snd_sub] at he ⊢; linarith
    rcases hne with hx | hy
    · apply huvq'
      have hmul : (pts w - q).1 * ((v - u).1 * (u - q).2 - (u - q).1 * (v - u).2) = 0 := by
        linear_combination (v - u).1 * h1 - (u - q).1 * h2
      exact (mul_eq_zero.mp hmul).resolve_left hx
    · apply huvq'
      have hmul : (pts w - q).2 * ((v - u).1 * (u - q).2 - (u - q).1 * (v - u).2) = 0 := by
        linear_combination (v - u).2 * h1 - (u - q).2 * h2
      exact (mul_eq_zero.mp hmul).resolve_left hy
  · apply htbad
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨w, Finset.mem_univ _, ?_⟩
    rw [div_eq_iff hden]
    linarith

-- If `q ∈ convexHull ℝ (range pts)` lies strictly on the left of `u → v`, some vertex `w` does too.
private theorem exists_vertex_left_of_convexHull {n : ℕ} {pts : Fin n → ℝ × ℝ} {u v : Fin n}
    {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ (Set.range pts))
    (hpos : 0 < cross (pts v - pts u) (q - pts u)) :
    ∃ w : Fin n, 0 < Orient pts u v w := by
  by_contra hnone
  push Not at hnone
  have hsub : convexHull ℝ (Set.range pts) ⊆ {x | cross (pts v - pts u) (x - pts u) ≤ 0} := by
    apply convexHull_min
    · rintro _ ⟨w, rfl⟩
      exact hnone w
    · intro x hx y hy r s hr hs hrs
      change cross (pts v - pts u) (x - pts u) ≤ 0 at hx
      change cross (pts v - pts u) (y - pts u) ≤ 0 at hy
      change cross (pts v - pts u) (r • x + s • y - pts u) ≤ 0
      have haff : cross (pts v - pts u) (r • x + s • y - pts u) =
          r * cross (pts v - pts u) (x - pts u) + s * cross (pts v - pts u) (y - pts u) := by
        have hs' : s = 1 - r := by linarith
        simp only [hs', cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [haff]; nlinarith
  have hle : cross (pts v - pts u) (q - pts u) ≤ 0 := hsub hq
  linarith

-- Straight-line triangle walk from `p` to `q ∈ convexHull ℝ (range pts)` avoiding all vertices,
-- maintaining any predicate `P` preserved when crossing an interior edge toward `q`.
open Classical in
theorem walk_emptyTri {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {q : ℝ × ℝ}
    (hq : q ∈ convexHull ℝ (Set.range (point (pointSet i))))
    (P : Fin i.1 → Fin i.1 → Fin i.1 → Prop)
    (hP_cyc : ∀ a b c, P a b c → P b c a)
    (hP_step : ∀ u v w w', EmptyTri (point (pointSet i)) T u v w →
      EmptyTri (point (pointSet i)) T v u w' →
      0 < cross (point (pointSet i) u - point (pointSet i) v) (q - point (pointSet i) v) →
      P u v w → P v u w')
    {p : ℝ × ℝ} (havoid : ∀ w : Fin i.1, point (pointSet i) w ∉ openSegment ℝ p q)
    {a₀ b₀ c₀ : Fin i.1} (h0 : EmptyTri (point (pointSet i)) T a₀ b₀ c₀)
    (hp0 : p ∈ interior (convexHull ℝ {point (pointSet i) a₀, point (pointSet i) b₀,
      point (pointSet i) c₀}))
    (hP0 : P a₀ b₀ c₀) :
    ∃ a b c : Fin i.1, EmptyTri (point (pointSet i)) T a b c ∧
      q ∈ convexHull ℝ {point (pointSet i) a, point (pointSet i) b, point (pointSet i) c} ∧
      P a b c := by
  set pts := point (pointSet i)
  let r (t : ℝ) : ℝ × ℝ := (1 - t) • p + t • q
  let rem (t0 : ℝ) : Finset (Finset (Fin i.1)) :=
    Finset.univ.filter fun F =>
      ∃ a b c : Fin i.1, F = {a, b, c} ∧ EmptyTri pts T a b c ∧
        ∃ s : ℝ, t0 < s ∧ s < 1 ∧ r s ∈ interior (convexHull ℝ {pts a, pts b, pts c})
  have hwalk : ∀ (k : ℕ) (t0 : ℝ) (a b c : Fin i.1),
      0 ≤ t0 → t0 < 1 →
      EmptyTri pts T a b c → P a b c →
      (∃ s : ℝ, t0 < s ∧ s < 1 ∧ r s ∈ interior (convexHull ℝ {pts a, pts b, pts c})) →
      (rem t0).card = k →
      ∃ a' b' c' : Fin i.1, EmptyTri pts T a' b' c' ∧
        q ∈ convexHull ℝ {pts a', pts b', pts c'} ∧ P a' b' c' := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t0 a b c ht0_nn ht0_lt1 htri hP ⟨s0, hs0_gt, hs0_lt1, hs0_in⟩ hcard
      by_cases hqin : q ∈ convexHull ℝ {pts a, pts b, pts c}
      · exact ⟨a, b, c, htri, hqin, hP⟩
      · have hq_not_int : q ∉ interior (convexHull ℝ {pts a, pts b, pts c}) :=
          fun hi => hqin (interior_subset hi)
        obtain ⟨u, hu0, hu1, _, hzu, hzb⟩ :=
          segment_exit_from_interior htri.1.ne' hs0_in hq_not_int
        set z := (1 - u) • r s0 + u • q
        have hult1 : u < 1 := by
          rcases eq_or_lt_of_le hu1 with rfl | hlt
          · exfalso; apply hqin; simpa [z] using hzu
          · exact hlt
        set t1 := s0 + u * (1 - s0)
        have ht1_gt : t0 < t1 := by dsimp only [t1]; nlinarith
        have ht1_gt_s0 : s0 < t1 := by dsimp only [t1]; nlinarith
        have ht1_lt1 : t1 < 1 := by dsimp only [t1]; nlinarith
        have hrt1 : r t1 = z := by
          dsimp only [r, z, t1]
          apply Prod.ext <;> simp <;> ring
        have hz_open : z ∈ openSegment ℝ p q :=
          ⟨1 - t1, t1, by linarith, by linarith, by ring, hrt1⟩
        -- Because `z ∈ openSegment ℝ p q` avoids all vertices, `z` hits the open interior of one
        -- of the three edges of `△abc`.
        have hstep_edge : ∀ u1 u2 u3 : Fin i.1,
            EmptyTri pts T u1 u2 u3 → P u1 u2 u3 →
            ({u1, u2, u3} : Finset (Fin i.1)) = {a, b, c} →
            bary3 (pts u1) (pts u2) (pts u3) z = 0 →
            ∃ a' b' c' : Fin i.1, EmptyTri pts T a' b' c' ∧
              q ∈ convexHull ℝ {pts a', pts b', pts c'} ∧ P a' b' c' := by
          intro u1 u2 u3 htri' hP' hfin hz3
          have hset' : ({pts u1, pts u2, pts u3} : Set (ℝ × ℝ)) = {pts a, pts b, pts c} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro (rfl | rfl | rfl)
              · have : u1 ∈ ({a, b, c} : Finset (Fin i.1)) := hfin ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl <;> simp
              · have : u2 ∈ ({a, b, c} : Finset (Fin i.1)) := hfin ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl <;> simp
              · have : u3 ∈ ({a, b, c} : Finset (Fin i.1)) := hfin ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl <;> simp
            · rintro (rfl | rfl | rfl)
              · have : a ∈ ({u1, u2, u3} : Finset (Fin i.1)) := hfin.symm ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl <;> simp
              · have : b ∈ ({u1, u2, u3} : Finset (Fin i.1)) := hfin.symm ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl <;> simp
              · have : c ∈ ({u1, u2, u3} : Finset (Fin i.1)) := hfin.symm ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl <;> simp
          have hs0_in' : r s0 ∈ interior (convexHull ℝ {pts u1, pts u2, pts u3}) := hset' ▸ hs0_in
          have hzu' : z ∈ convexHull ℝ {pts u1, pts u2, pts u3} := hset' ▸ hzu
          have hs0_b3 : 0 < bary3 (pts u1) (pts u2) (pts u3) (r s0) :=
            ((mem_triangle_iff_bary htri'.1.ne').2.mp hs0_in').2.2
          have hzb12 := (mem_triangle_iff_bary htri'.1.ne').1.mp hzu'
          have hsum_z := bary_sum htri'.1.ne' z
          have hcomb_z := bary_comb htri'.1.ne' z
          -- Since `z` avoids `pts u1` and `pts u2`, both `bary1 z > 0` and `bary2 z > 0`.
          have hzb1_pos : 0 < bary1 (pts u1) (pts u2) (pts u3) z := by
            rcases eq_or_lt_of_le hzb12.1 with hb10 | hpos
            · exfalso
              have hb2 : bary2 (pts u1) (pts u2) (pts u3) z = 1 := by linarith
              have hzeq : z = pts u2 := by
                rw [← hcomb_z, ← hb10, hb2, hz3]; simp
              exact havoid u2 (hzeq ▸ hz_open)
            · exact hpos
          have hzb2_pos : 0 < bary2 (pts u1) (pts u2) (pts u3) z := by
            rcases eq_or_lt_of_le hzb12.2.1 with hb20 | hpos
            · exfalso
              have hb1 : bary1 (pts u1) (pts u2) (pts u3) z = 1 := by linarith
              have hzeq : z = pts u1 := by
                rw [← hcomb_z, hb1, ← hb20, hz3]; simp
              exact havoid u1 (hzeq ▸ hz_open)
            · exact hpos
          -- `z = (1 - u) • r s0 + u • q`, `bary3 z = 0`, `bary3 (r s0) > 0` imply `bary3 q < 0`.
          have hqb3_neg : bary3 (pts u1) (pts u2) (pts u3) q < 0 := by
            have haff : bary3 (pts u1) (pts u2) (pts u3) z =
                (1 - u) * bary3 (pts u1) (pts u2) (pts u3) (r s0) +
                  u * bary3 (pts u1) (pts u2) (pts u3) q :=
              bary3_affine (by ring)
            nlinarith
          have hq_left : 0 < cross (pts u1 - pts u2) (q - pts u2) := by
            have hneg : cross (pts u2 - pts u1) (q - pts u1) < 0 := by
              have ho_pos : 0 < cross (pts u2 - pts u1) (pts u3 - pts u1) := htri'.1
              dsimp only [bary3] at hqb3_neg
              exact (div_neg_iff.mp hqb3_neg).resolve_left (fun h' => by linarith) |>.1
            have heq : cross (pts u1 - pts u2) (q - pts u2) =
                -cross (pts u2 - pts u1) (q - pts u1) := by
              simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          obtain ⟨w_pop, hw_pop⟩ := exists_vertex_left_of_convexHull hq hq_left
          obtain ⟨w', htri_next⟩ := exists_emptyTri_left hgp hT htri'.2.1.symm ⟨w_pop, hw_pop⟩
          have hP_next : P u2 u1 w' := hP_step u1 u2 u3 w' htri' htri_next hq_left hP'
          -- For `s` slightly above `t1`, `r s ∈ interior △(u2, u1, w')`.
          have hz_next : bary1 (pts u2) (pts u1) (pts w') z = bary2 (pts u1) (pts u2) (pts u3) z ∧
              bary2 (pts u2) (pts u1) (pts w') z = bary1 (pts u1) (pts u2) (pts u3) z ∧
              bary3 (pts u2) (pts u1) (pts w') z = 0 := by
            have hzc : bary2 (pts u1) (pts u2) (pts u3) z • pts u2 +
                bary1 (pts u1) (pts u2) (pts u3) z • pts u1 + (0 : ℝ) • pts w' = z := by
              rw [zero_smul, add_zero, add_comm]
              conv_rhs => rw [← hcomb_z]
              rw [hz3, zero_smul, add_zero]
            have hbu := bary_unique htri_next.1.ne' (by linarith) hzc
            exact ⟨hbu.1.symm, hbu.2.1.symm, hbu.2.2.symm⟩
          have hq_b3_next : 0 < bary3 (pts u2) (pts u1) (pts w') q := by
            dsimp only [bary3]
            exact div_pos hq_left htri_next.1
          have hex_s1 : ∃ s1 : ℝ, t1 < s1 ∧ s1 < 1 ∧
              r s1 ∈ interior (convexHull ℝ {pts u2, pts u1, pts w'}) := by
            -- `r (t1 + λ * (1 - t1)) = (1 - λ) • z + λ • q` for `λ ∈ (0, 1)`.
            let β1 := bary1 (pts u2) (pts u1) (pts w') z
            let β2 := bary2 (pts u2) (pts u1) (pts w') z
            let γ1 := bary1 (pts u2) (pts u1) (pts w') q
            let γ2 := bary2 (pts u2) (pts u1) (pts w') q
            have hβ1 : 0 < β1 := by dsimp only [β1]; rw [hz_next.1]; exact hzb2_pos
            have hβ2 : 0 < β2 := by dsimp only [β2]; rw [hz_next.2.1]; exact hzb1_pos
            let lam := min (1 / 2) (min (β1 / (2 * (|γ1 - β1| + 1))) (β2 / (2 * (|γ2 - β2| + 1))))
            have hlam0 : 0 < lam := by
              apply lt_min (by norm_num)
              apply lt_min (div_pos hβ1 (by positivity)) (div_pos hβ2 (by positivity))
            have hlam1 : lam < 1 := (min_le_left _ _).trans_lt (by norm_num)
            let s1 := t1 + lam * (1 - t1)
            refine ⟨s1, by dsimp only [s1]; nlinarith, by dsimp only [s1]; nlinarith, ?_⟩
            have hrs1 : r s1 = (1 - lam) • z + lam • q := by
              rw [← hrt1]
              dsimp only [r, s1]
              apply Prod.ext <;> simp <;> ring
            rw [hrs1, (mem_triangle_iff_bary htri_next.1.ne').2,
              bary1_affine (by ring), bary2_affine (by ring), bary3_affine (by ring),
              hz_next.2.2, mul_zero, zero_add]
            have hl1 : lam * (|γ1 - β1| + 1) ≤ β1 / 2 := by
              have hle : lam ≤ β1 / (2 * (|γ1 - β1| + 1)) :=
                (min_le_right _ _).trans (min_le_left _ _)
              have hden : 0 < 2 * (|γ1 - β1| + 1) := by positivity
              have := (le_div_iff₀ hden).mp hle
              linarith
            have hl2 : lam * (|γ2 - β2| + 1) ≤ β2 / 2 := by
              have hle : lam ≤ β2 / (2 * (|γ2 - β2| + 1)) :=
                (min_le_right _ _).trans (min_le_right _ _)
              have hden : 0 < 2 * (|γ2 - β2| + 1) := by positivity
              have := (le_div_iff₀ hden).mp hle
              linarith
            have hdiff1 : -(γ1 - β1) ≤ |γ1 - β1| := neg_le_abs _
            have hdiff2 : -(γ2 - β2) ≤ |γ2 - β2| := neg_le_abs _
            refine ⟨?_, ?_, mul_pos hlam0 hq_b3_next⟩
            · change 0 < (1 - lam) * β1 + lam * γ1; nlinarith
            · change 0 < (1 - lam) * β2 + lam * γ2; nlinarith
          -- Strictly decrease `(rem t).card`: `{a, b, c} ∈ rem t0 \ rem t1`.
          have hssub : rem t1 ⊂ rem t0 := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun F hF => ?_, ?_⟩
            · obtain ⟨x1, x2, x3, hFeq, hxtri, s, hs1, hs2, hsin⟩ := (Finset.mem_filter.mp hF).2
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, x1, x2, x3, hFeq, hxtri, s, ht1_gt.trans hs1, hs2, hsin⟩
            · intro heq
              have hmem0 : ({a, b, c} : Finset (Fin i.1)) ∈ rem t0 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, c, rfl, htri, s0, hs0_gt, hs0_lt1,
                  hs0_in⟩
              have hmem1 : ({a, b, c} : Finset (Fin i.1)) ∈ rem t1 := heq ▸ hmem0
              obtain ⟨x1, x2, x3, hFeq, hxtri, s, hs_gt, hs_lt1, hsin⟩ :=
                (Finset.mem_filter.mp hmem1).2
              -- `r s ∈ interior △(x1,x2,x3) = interior △(u1,u2,u3)`, so `bary3(u1,u2,u3)(r s) > 0`,
              -- contradicting linearity through `r t1 = z` (`bary3 = 0`) and `q` (`bary3 < 0`)!
              have hset_x : ({pts x1, pts x2, pts x3} : Set (ℝ × ℝ)) =
                  {pts u1, pts u2, pts u3} := by
                have hfe : ({x1, x2, x3} : Finset (Fin i.1)) = {u1, u2, u3} :=
                  hFeq.symm.trans hfin.symm
                ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro (rfl | rfl | rfl)
                  · have : x1 ∈ ({u1, u2, u3} : Finset (Fin i.1)) := hfe ▸ by simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl | rfl <;> simp
                  · have : x2 ∈ ({u1, u2, u3} : Finset (Fin i.1)) := hfe ▸ by simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl | rfl <;> simp
                  · have : x3 ∈ ({u1, u2, u3} : Finset (Fin i.1)) := hfe ▸ by simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl | rfl <;> simp
                · rintro (rfl | rfl | rfl)
                  · have : u1 ∈ ({x1, x2, x3} : Finset (Fin i.1)) := hfe.symm ▸ by simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl | rfl <;> simp
                  · have : u2 ∈ ({x1, x2, x3} : Finset (Fin i.1)) := hfe.symm ▸ by simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl | rfl <;> simp
                  · have : u3 ∈ ({x1, x2, x3} : Finset (Fin i.1)) := hfe.symm ▸ by simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl | rfl <;> simp
              rw [hset_x] at hsin
              have hsb3 : 0 < bary3 (pts u1) (pts u2) (pts u3) (r s) :=
                ((mem_triangle_iff_bary htri'.1.ne').2.mp hsin).2.2
              let μ := (s - t1) / (1 - t1)
              have hμ0 : 0 < μ := div_pos (by linarith) (by linarith)
              have hrs_comb : r s = (1 - μ) • z + μ • q := by
                rw [← hrt1]
                dsimp only [r, μ]
                apply Prod.ext <;> simp <;> field_simp [sub_ne_zero.mpr ht1_lt1.ne'] <;> ring
              rw [hrs_comb, bary3_affine (by ring), hz3, mul_zero, zero_add] at hsb3
              nlinarith
          have hlt_card : (rem t1).card < k := hcard ▸ Finset.card_lt_card hssub
          exact ih _ hlt_card t1 u2 u1 w' (by linarith) ht1_lt1 htri_next hP_next hex_s1 rfl
        rcases hzb with hb1 | hb2 | hb3
        · have hb3' : bary3 (pts b) (pts c) (pts a) z = 0 := by
            dsimp only [bary3, bary1] at hb1 ⊢
            have hden : cross (pts c - pts b) (pts a - pts b) = Orient pts a b c :=
              orient_cyclic pts a b c
            rwa [hden]
          exact hstep_edge b c a htri.cyclic (hP_cyc a b c hP)
            (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hb3'
        · have hb3' : bary3 (pts c) (pts a) (pts b) z = 0 := by
            dsimp only [bary3, bary2] at hb2 ⊢
            have hden : cross (pts a - pts c) (pts b - pts c) = Orient pts a b c := by
              simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
            rwa [hden]
          exact hstep_edge c a b htri.cyclic.cyclic (hP_cyc b c a (hP_cyc a b c hP))
            (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hb3'
        · exact hstep_edge a b c htri hP rfl hb3
  -- Start at `t0 = 0`; if `q ∉ △a₀b₀c₀`, pick `s0` slightly above `0` in `interior △a₀b₀c₀`.
  by_cases hqin0 : q ∈ convexHull ℝ {pts a₀, pts b₀, pts c₀}
  · exact ⟨a₀, b₀, c₀, h0, hqin0, hP0⟩
  · have hq_not_int0 : q ∉ interior (convexHull ℝ {pts a₀, pts b₀, pts c₀}) :=
      fun hi => hqin0 (interior_subset hi)
    obtain ⟨u, hu0, hu1, hseg_in, hzu, _⟩ := segment_exit_from_interior h0.1.ne' hp0 hq_not_int0
    have hult1 : u < 1 := by
      rcases eq_or_lt_of_le hu1 with rfl | hlt
      · exfalso; apply hqin0; simpa using hzu
      · exact hlt
    have hs0_in : r (u / 2) ∈ interior (convexHull ℝ {pts a₀, pts b₀, pts c₀}) :=
      hseg_in (u / 2) (by linarith) (by linarith)
    exact hwalk (rem 0).card 0 a₀ b₀ c₀ le_rfl (by norm_num) h0 hP0
      ⟨u / 2, by linarith, by linarith, hs0_in⟩ rfl

-- For `n ≥ 3`, every triangulation has at least one empty triangle.
theorem exists_emptyTri_of_triangulation {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) (hn : 3 ≤ i.1) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) :
    ∃ a b c : Fin i.1, EmptyTri (point (pointSet i)) T a b c := by
  have h01 : (⟨0, by omega⟩ : Fin i.1) ≠ ⟨1, by omega⟩ := by simp
  have hex_edge : ∃ u v : Fin i.1, T.Adj u v := by
    by_cases h : T.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h⟩
    · obtain ⟨x, y, hxy, _⟩ := ((isTriangulation_iff hgp T).mp hT).2 _ _ h01 h
      exact ⟨x, y, hxy⟩
  obtain ⟨u, v, huv⟩ := hex_edge
  rcases exists_emptyTri_of_adj hgp hn hT huv with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨u, v, c, hc⟩
  · exact ⟨v, u, c, hc⟩

-- Covering of `convexHull ℝ (Set.range (point (pointSet i)))` by empty triangles of `T`.
theorem emptyTri_cover {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) (hn : 3 ≤ i.1) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (point (pointSet i)))) :
    ∃ a b c : Fin i.1, EmptyTri (point (pointSet i)) T a b c ∧
      x ∈ convexHull ℝ {point (pointSet i) a, point (pointSet i) b, point (pointSet i) c} := by
  obtain ⟨a₀, b₀, c₀, h0⟩ := exists_emptyTri_of_triangulation hgp hn hT
  obtain ⟨p, hp, havoid⟩ := exists_generic_start h0.1 x
  obtain ⟨a, b, c, htri, hmem, _⟩ :=
    walk_emptyTri hgp hT hx (fun _ _ _ => True) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => trivial) havoid h0 hp trivial
  exact ⟨a, b, c, htri, hmem⟩

/-! ### Piecewise-linear height, flip termination, and uniqueness -/

-- A triangulation is reflex-free with respect to `h` if every interior edge bends upward.
def ReflexFree {n : ℕ} (pts : Fin n → ℝ × ℝ) (h : Fin n → ℝ) (T : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d : Fin n, EmptyTri pts T a b c → EmptyTri pts T b a d →
    planeHeight pts h a b c (pts d) < h d

-- Local-to-global convexity: in a reflex-free triangulation, every empty triangle's lifted plane
-- lies strictly below every other vertex.
theorem reflexFree_global_below {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {h : Fin i.1 → ℝ}
    {T : SimpleGraph (Fin i.1)} (hT : IsTriangulation i T)
    (hrf : ReflexFree (point (pointSet i)) h T)
    {a₀ b₀ c₀ v : Fin i.1} (h0 : EmptyTri (point (pointSet i)) T a₀ b₀ c₀)
    (hva : v ≠ a₀) (hvb : v ≠ b₀) (hvc : v ≠ c₀) :
    planeHeight (point (pointSet i)) h a₀ b₀ c₀ (point (pointSet i) v) < h v := by
  set pts := point (pointSet i)
  let P' (a b c : Fin i.1) : Prop :=
    EmptyTri pts T a b c ∧
      (planeHeight pts h a₀ b₀ c₀ (pts v) < planeHeight pts h a b c (pts v) ∨
        ({a, b, c} : Finset (Fin i.1)) = {a₀, b₀, c₀})
  have hP'_cyc : ∀ a b c, P' a b c → P' b c a := by
    intro a b c ⟨ht, hP⟩
    have hset : ({a, b, c} : Finset (Fin i.1)) = {b, c, a} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    refine ⟨ht.cyclic, ?_⟩
    rcases hP with hlt | heq
    · rw [planeHeight_eq_of_finset_eq ht.1.ne' ht.cyclic.1.ne' hset] at hlt
      exact Or.inl hlt
    · exact Or.inr (hset.symm.trans heq)
  have hP'_step : ∀ u1 u2 w w', EmptyTri pts T u1 u2 w → EmptyTri pts T u2 u1 w' →
      0 < cross (pts u1 - pts u2) (pts v - pts u2) → P' u1 u2 w → P' u2 u1 w' := by
    intro u1 u2 w w' ht1 ht2 hqleft ⟨_, hP⟩
    refine ⟨ht2, Or.inl ?_⟩
    have hstep_lt : planeHeight pts h u1 u2 w (pts v) < planeHeight pts h u2 u1 w' (pts v) := by
      have hsub := planeHeight_sub_of_shared_edge (h := h) ht1.1.ne' ht2.1.ne' (pts v)
      have hb3_pos : 0 < bary3 (pts u2) (pts u1) (pts w') (pts v) :=
        div_pos hqleft ht2.1
      have hdiff_pos : 0 < h w' - planeHeight pts h u1 u2 w (pts w') := by
        linarith [hrf u1 u2 w w' ht1 ht2]
      nlinarith
    rcases hP with hlt | heq
    · exact hlt.trans hstep_lt
    · have heq_val := planeHeight_eq_of_finset_eq (h := h) ht1.1.ne' h0.1.ne' heq (pts v)
      linarith
  obtain ⟨p, hp, havoid⟩ := exists_generic_start h0.1 (pts v)
  have hv_hull : pts v ∈ convexHull ℝ (Set.range pts) :=
    subset_convexHull ℝ _ ⟨v, rfl⟩
  obtain ⟨a, b, c, htri, hvmem, _, hPfin⟩ :=
    walk_emptyTri hgp hT hv_hull P' hP'_cyc hP'_step havoid h0 hp ⟨h0, Or.inr rfl⟩
  have hv_in : v ∈ ({a, b, c} : Finset (Fin i.1)) := by
    by_contra hnot
    have h1 : v ≠ a := fun h => hnot (by subst h; simp)
    have h2 : v ≠ b := fun h => hnot (by subst h; simp)
    have h3 : v ≠ c := fun h => hnot (by subst h; simp)
    exact htri.not_mem_closed_of_ne hgp h1 h2 h3 hvmem
  have hval : planeHeight pts h a b c (pts v) = h v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
    rcases hv_in with rfl | rfl | rfl
    · exact planeHeight_left htri.1.ne'
    · exact planeHeight_mid htri.1.ne'
    · exact planeHeight_right htri.1.ne'
  rcases hPfin with hlt | heq
  · linarith
  · exfalso
    have hv0 : v ∈ ({a₀, b₀, c₀} : Finset (Fin i.1)) := heq ▸ hv_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv0
    rcases hv0 with rfl | rfl | rfl
    · exact hva rfl
    · exact hvb rfl
    · exact hvc rfl

-- Two empty triangles of `T` that both contain `x` assign the same affine height at `x`.
private theorem planeHeight_eq_of_mem_both {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {h : Fin i.1 → ℝ}
    {T : SimpleGraph (Fin i.1)} (hnc : SegmentsMeetAtEndpoints (pointSet i) T)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin i.1} {x : ℝ × ℝ}
    (h1 : EmptyTri (point (pointSet i)) T a₁ b₁ c₁)
    (h2 : EmptyTri (point (pointSet i)) T a₂ b₂ c₂)
    (hx1 : x ∈ convexHull ℝ {point (pointSet i) a₁, point (pointSet i) b₁, point (pointSet i) c₁})
    (hx2 : x ∈ convexHull ℝ {point (pointSet i) a₂, point (pointSet i) b₂, point (pointSet i) c₂}) :
    planeHeight (point (pointSet i)) h a₁ b₁ c₁ x =
      planeHeight (point (pointSet i)) h a₂ b₂ c₂ x := by
  set pts := point (pointSet i)
  by_cases hset : ({a₁, b₁, c₁} : Finset (Fin i.1)) = {a₂, b₂, c₂}
  · exact planeHeight_eq_of_finset_eq h1.1.ne' h2.1.ne' hset x
  · -- `x` cannot lie in the interior of either triangle, so it lies on an edge of each.
    have hon_edge : ∀ {a b c : Fin i.1}, EmptyTri pts T a b c →
        x ∈ convexHull ℝ {pts a, pts b, pts c} →
        x ∉ interior (convexHull ℝ {pts a, pts b, pts c}) →
        ∃ u v : Fin i.1, T.Adj u v ∧ x ∈ segment ℝ (pts u) (pts v) ∧
          (∀ t : ℝ, x = (1 - t) • pts u + t • pts v →
            planeHeight pts h a b c x = (1 - t) * h u + t * h v) := by
      intro a b c ht hx hnotint
      have ⟨hb1, hb2, hb3⟩ := (mem_triangle_iff_bary ht.1.ne').1.mp hx
      have hzero : bary1 (pts a) (pts b) (pts c) x = 0 ∨
          bary2 (pts a) (pts b) (pts c) x = 0 ∨ bary3 (pts a) (pts b) (pts c) x = 0 := by
        by_contra hpos
        push Not at hpos
        exact hnotint ((mem_triangle_iff_bary ht.1.ne').2.mpr
          ⟨lt_of_le_of_ne hb1 (Ne.symm hpos.1), lt_of_le_of_ne hb2 (Ne.symm hpos.2.1),
            lt_of_le_of_ne hb3 (Ne.symm hpos.2.2)⟩)
      have hme := mem_edge_of_bary_zero ht.1.ne' hx
      rcases hzero with hz1 | hz2 | hz3
      · refine ⟨b, c, ht.2.2.1, hme.1 hz1, fun t hxt => ?_⟩
        rw [hxt, planeHeight_affine (by ring), planeHeight_mid ht.1.ne', planeHeight_right ht.1.ne']
      · refine ⟨a, c, ht.2.2.2.1.symm, hme.2.1 hz2, fun t hxt => ?_⟩
        rw [hxt, planeHeight_affine (by ring),
          planeHeight_left ht.1.ne', planeHeight_right ht.1.ne']
      · refine ⟨a, b, ht.2.1, hme.2.2 hz3, fun t hxt => ?_⟩
        rw [hxt, planeHeight_affine (by ring),
          planeHeight_left ht.1.ne', planeHeight_mid ht.1.ne']
    have hnot1 : x ∉ interior (convexHull ℝ {pts a₁, pts b₁, pts c₁}) := by
      intro hin1
      have hnot2 : x ∉ interior (convexHull ℝ {pts a₂, pts b₂, pts c₂}) := fun hin2 =>
        Set.eq_empty_iff_forall_notMem.mp (h1.interior_disjoint hgp hnc h2 hset) x ⟨hin1, hin2⟩
      obtain ⟨u, v, huv, hxu, _⟩ := hon_edge h2 hx2 hnot2
      exact Set.eq_empty_iff_forall_notMem.mp (h1.no_edge_meets_interior hgp hnc huv) x ⟨hxu, hin1⟩
    have hnot2 : x ∉ interior (convexHull ℝ {pts a₂, pts b₂, pts c₂}) := by
      intro hin2
      obtain ⟨u, v, huv, hxu, _⟩ := hon_edge h1 hx1 hnot1
      exact Set.eq_empty_iff_forall_notMem.mp (h2.no_edge_meets_interior hgp hnc huv) x ⟨hxu, hin2⟩
    obtain ⟨u1, v1, hu1v1, hxe1, hval1⟩ := hon_edge h1 hx1 hnot1
    obtain ⟨u2, v2, hu2v2, hxe2, hval2⟩ := hon_edge h2 hx2 hnot2
    by_cases hed : s(u1, v1) = s(u2, v2)
    · obtain ⟨α, β, _, _, hαβ, hxc⟩ := hxe1
      have hα' : α = 1 - β := by linarith
      have hx1' : x = (1 - β) • pts u1 + β • pts v1 := by rw [← hxc, hα']
      rcases Sym2.eq_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hval1 β hx1', hval2 β hx1']
      · have hx2' : x = (1 - (1 - β)) • pts v1 + (1 - β) • pts u1 := by
          rw [hx1', sub_sub_cancel, add_comm]
        rw [hval1 β hx1', hval2 (1 - β) hx2']
        ring
    · have hsub := hnc hu1v1 hu2v2 hed
      rw [segment_eq_segment, segment_eq_segment] at hsub
      have hxend := hsub ⟨hxe1, hxe2⟩
      have heval_end : ∀ {u v : Fin i.1},
          (∀ t : ℝ, x = (1 - t) • pts u + t • pts v →
            planeHeight pts h a₁ b₁ c₁ x = (1 - t) * h u + t * h v) →
          x ∈ ({pts u, pts v} : Set (ℝ × ℝ)) →
          (x = pts u → planeHeight pts h a₁ b₁ c₁ x = h u) ∧
          (x = pts v → planeHeight pts h a₁ b₁ c₁ x = h v) := by
        intro u v hv _
        refine ⟨fun hxu => ?_, fun hxv => ?_⟩
        · have := hv 0 (by simpa using hxu); linarith
        · have := hv 1 (by simpa using hxv); linarith
      have heval_end2 : ∀ {u v : Fin i.1},
          (∀ t : ℝ, x = (1 - t) • pts u + t • pts v →
            planeHeight pts h a₂ b₂ c₂ x = (1 - t) * h u + t * h v) →
          (x = pts u → planeHeight pts h a₂ b₂ c₂ x = h u) ∧
          (x = pts v → planeHeight pts h a₂ b₂ c₂ x = h v) := by
        intro u v hv
        refine ⟨fun hxu => ?_, fun hxv => ?_⟩
        · have := hv 0 (by simpa using hxu); linarith
        · have := hv 1 (by simpa using hxv); linarith
      rcases hxend.1 with h1' | h1' <;> rcases hxend.2 with h2' | h2'
      · have heq_v : u1 = u2 := hgp.1 (h1'.symm.trans h2')
        rw [(heval_end hval1 hxend.1).1 h1', (heval_end2 hval2).1 h2', heq_v]
      · have heq_v : u1 = v2 := hgp.1 (h1'.symm.trans h2')
        rw [(heval_end hval1 hxend.1).1 h1', (heval_end2 hval2).2 h2', heq_v]
      · have heq_v : v1 = u2 := hgp.1 (h1'.symm.trans h2')
        rw [(heval_end hval1 hxend.1).2 h1', (heval_end2 hval2).1 h2', heq_v]
      · have heq_v : v1 = v2 := hgp.1 (h1'.symm.trans h2')
        rw [(heval_end hval1 hxend.1).2 h1', (heval_end2 hval2).2 h2', heq_v]

-- Piecewise-linear lifted surface height of a triangulation `T` at `x`.
open Classical in
noncomputable def triHeight {n : ℕ} (pts : Fin n → ℝ × ℝ) (h : Fin n → ℝ)
    (T : SimpleGraph (Fin n)) (x : ℝ × ℝ) : ℝ :=
  if hex : ∃ t : Fin n × Fin n × Fin n,
      EmptyTri pts T t.1 t.2.1 t.2.2 ∧
        x ∈ convexHull ℝ {pts t.1, pts t.2.1, pts t.2.2} then
    let t := hex.choose
    planeHeight pts h t.1 t.2.1 t.2.2 x
  else 0

theorem triHeight_eq_planeHeight {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {h : Fin i.1 → ℝ}
    {T : SimpleGraph (Fin i.1)} (hnc : SegmentsMeetAtEndpoints (pointSet i) T)
    {a b c : Fin i.1} {x : ℝ × ℝ}
    (htri : EmptyTri (point (pointSet i)) T a b c)
    (hx : x ∈ convexHull ℝ {point (pointSet i) a, point (pointSet i) b, point (pointSet i) c}) :
    triHeight (point (pointSet i)) h T x = planeHeight (point (pointSet i)) h a b c x := by
  have hex : ∃ t : Fin i.1 × Fin i.1 × Fin i.1,
      EmptyTri (point (pointSet i)) T t.1 t.2.1 t.2.2 ∧
        x ∈ convexHull ℝ {point (pointSet i) t.1, point (pointSet i) t.2.1,
          point (pointSet i) t.2.2} := ⟨(a, b, c), htri, hx⟩
  simp only [triHeight, hex, ↓reduceDIte]
  exact planeHeight_eq_of_mem_both hgp hnc hex.choose_spec.1 htri hex.choose_spec.2 hx

theorem triHeight_on_edge {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) (hn : 3 ≤ i.1) {h : Fin i.1 → ℝ}
    {T : SimpleGraph (Fin i.1)} (hT : IsTriangulation i T) {u v : Fin i.1} (huv : T.Adj u v)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    triHeight (point (pointSet i)) h T
        ((1 - t) • point (pointSet i) u + t • point (pointSet i) v) =
      (1 - t) * h u + t * h v := by
  set pts := point (pointSet i)
  rcases exists_emptyTri_of_adj hgp hn hT huv with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hmem : (1 - t) • pts u + t • pts v ∈ convexHull ℝ {pts u, pts v, pts c} :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) ht0 (by ring)
    rw [triHeight_eq_planeHeight hgp hT.prop hc hmem, planeHeight_on_edge hc.1.ne']
  · have hmem : (1 - t) • pts u + t • pts v ∈ convexHull ℝ {pts v, pts u, pts c} :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) ht0 (by ring)
    rw [triHeight_eq_planeHeight hgp hT.prop hc hmem,
      planeHeight_affine (by ring), planeHeight_mid hc.1.ne', planeHeight_left hc.1.ne']

-- Pointwise comparison between two triangles sharing an edge `u v`.
private theorem planeHeight_le_of_shared_edge {n : ℕ} {pts : Fin n → ℝ × ℝ} {h : Fin n → ℝ}
    {u v w z : Fin n} {x : ℝ × ℝ}
    (ho1 : Orient pts u v w ≠ 0) (ho2 : Orient pts v u z ≠ 0)
    (hb3 : 0 ≤ bary3 (pts v) (pts u) (pts z) x)
    (hz : h z ≤ planeHeight pts h u v w (pts z)) :
    planeHeight pts h v u z x ≤ planeHeight pts h u v w x := by
  have hsub := planeHeight_sub_of_shared_edge (h := h) ho1 ho2 x
  have hmul : bary3 (pts v) (pts u) (pts z) x * (h z - planeHeight pts h u v w (pts z)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb3 (by linarith)
  linarith

-- Flipping a reflex edge does not raise `triHeight` pointwise on `convexHull ℝ (range pts)`.
theorem triHeight_flip_le {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) (hn : 3 ≤ i.1) {h : Fin i.1 → ℝ}
    {T : SimpleGraph (Fin i.1)} (hT : IsTriangulation i T) {a b c d : Fin i.1}
    (h1 : EmptyTri (point (pointSet i)) T a b c)
    (h2 : EmptyTri (point (pointSet i)) T b a d)
    (hcr : Crosses (point (pointSet i)) a b c d)
    (href : h d < planeHeight (point (pointSet i)) h a b c (point (pointSet i) d))
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (Set.range (point (pointSet i)))) :
    triHeight (point (pointSet i)) h (flipEdge T a b c d) x ≤
      triHeight (point (pointSet i)) h T x := by
  set pts := point (pointSet i)
  set T' := flipEdge T a b c d
  have hT' := flip_isTriangulation hgp hT h1 h2 hcr
  have ⟨hnew1, hnew2⟩ := flip_emptyTri_new hgp h1 h2 hcr
  obtain ⟨u, v, w, htri', hxu⟩ := emptyTri_cover hgp hn hT' hx
  rw [triHeight_eq_planeHeight hgp hT'.prop htri' hxu]
  rcases (flip_emptyTri_iff hgp hT h1 h2 hcr).mp htri' with ⟨htriT, _, _⟩ | ⟨_, hset⟩
  · rw [triHeight_eq_planeHeight hgp hT.prop htriT hxu]
  · have href_c : h c < planeHeight pts h b a d (pts c) :=
      (planeHeight_lt_symm h1.1 h2.1).mp href
    have hu := quad_union_eq h1.1 h2.1 hcr
    have hset_of_fin : ∀ {p q r p' q' r' : Fin i.1},
        ({p, q, r} : Finset (Fin i.1)) = {p', q', r'} →
        ({pts p, pts q, pts r} : Set (ℝ × ℝ)) = {pts p', pts q', pts r'} := by
      intro p q r p' q' r' hfe
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl)
        · have : p ∈ ({p', q', r'} : Finset (Fin i.1)) := hfe ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> simp
        · have : q ∈ ({p', q', r'} : Finset (Fin i.1)) := hfe ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> simp
        · have : r ∈ ({p', q', r'} : Finset (Fin i.1)) := hfe ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl)
        · have : p' ∈ ({p, q, r} : Finset (Fin i.1)) := hfe.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> simp
        · have : q' ∈ ({p, q, r} : Finset (Fin i.1)) := hfe.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> simp
        · have : r' ∈ ({p, q, r} : Finset (Fin i.1)) := hfe.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> simp
    rcases hset with hEq | hEq
    · have hxc : x ∈ convexHull ℝ {pts c, pts d, pts b} := hset_of_fin hEq ▸ hxu
      have hxold : x ∈ convexHull ℝ {pts a, pts b, pts c} ∪ convexHull ℝ {pts b, pts a, pts d} :=
        hu.symm ▸ Set.mem_union_left _ hxc
      rw [planeHeight_eq_of_finset_eq htri'.1.ne' hnew1.1.ne' hEq]
      rcases hxold with hx1 | hx2
      · -- `△cdb` vs `△abc` (shared edge `b c`).
        rw [triHeight_eq_planeHeight hgp hT.prop h1 hx1]
        have hcba : Orient pts c b a ≠ 0 := by
          rw [orient_swap_ab]; exact neg_ne_zero.mpr h1.cyclic.1.ne'
        have hperm1 := planeHeight_eq_of_finset_eq (h := h) hnew1.1.ne' hnew1.cyclic.cyclic.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) x
        have hpc := planeHeight_eq_of_finset_eq (h := h) hcba h1.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) x
        have hpcd := planeHeight_eq_of_finset_eq (h := h) hcba h1.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) (pts d)
        have hset1 : ({pts c, pts d, pts b} : Set (ℝ × ℝ)) = {pts b, pts c, pts d} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hb3 : 0 ≤ bary3 (pts b) (pts c) (pts d) x :=
          ((mem_triangle_iff_bary hnew1.cyclic.cyclic.1.ne').1.mp (hset1 ▸ hxc)).2.2
        rw [hperm1, ← hpc]
        exact planeHeight_le_of_shared_edge hcba hnew1.cyclic.cyclic.1.ne' hb3 (by linarith)
      · -- `△cdb` vs `△bad` (shared edge `d b`).
        rw [triHeight_eq_planeHeight hgp hT.prop h2 hx2]
        have hbd_ne : Orient pts b d a ≠ 0 := by
          rw [orient_swap_ab]; exact neg_ne_zero.mpr h2.cyclic.cyclic.1.ne'
        have hperm1 := planeHeight_eq_of_finset_eq (h := h) hnew1.1.ne' hnew1.cyclic.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) x
        have hpb := planeHeight_eq_of_finset_eq (h := h) hbd_ne h2.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) x
        have hpbc := planeHeight_eq_of_finset_eq (h := h) hbd_ne h2.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) (pts c)
        have hset1 : ({pts c, pts d, pts b} : Set (ℝ × ℝ)) = {pts d, pts b, pts c} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hb3 : 0 ≤ bary3 (pts d) (pts b) (pts c) x :=
          ((mem_triangle_iff_bary hnew1.cyclic.1.ne').1.mp (hset1 ▸ hxc)).2.2
        rw [hperm1, ← hpb]
        exact planeHeight_le_of_shared_edge hbd_ne hnew1.cyclic.1.ne' hb3 (by linarith)
    · have hxd : x ∈ convexHull ℝ {pts d, pts c, pts a} := hset_of_fin hEq ▸ hxu
      have hxold : x ∈ convexHull ℝ {pts a, pts b, pts c} ∪ convexHull ℝ {pts b, pts a, pts d} :=
        hu.symm ▸ Set.mem_union_right _ hxd
      rw [planeHeight_eq_of_finset_eq htri'.1.ne' hnew2.1.ne' hEq]
      rcases hxold with hx1 | hx2
      · -- `△dca` vs `△abc` (shared edge `c a`).
        rw [triHeight_eq_planeHeight hgp hT.prop h1 hx1]
        have hac_ne : Orient pts a c b ≠ 0 := by
          rw [orient_swap_ab]; exact neg_ne_zero.mpr h1.cyclic.cyclic.1.ne'
        have hperm1 := planeHeight_eq_of_finset_eq (h := h) hnew2.1.ne' hnew2.cyclic.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) x
        have hpa := planeHeight_eq_of_finset_eq (h := h) hac_ne h1.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) x
        have hpad := planeHeight_eq_of_finset_eq (h := h) hac_ne h1.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) (pts d)
        have hset1 : ({pts d, pts c, pts a} : Set (ℝ × ℝ)) = {pts c, pts a, pts d} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hb3 : 0 ≤ bary3 (pts c) (pts a) (pts d) x :=
          ((mem_triangle_iff_bary hnew2.cyclic.1.ne').1.mp (hset1 ▸ hxd)).2.2
        rw [hperm1, ← hpa]
        exact planeHeight_le_of_shared_edge hac_ne hnew2.cyclic.1.ne' hb3 (by linarith)
      · -- `△dca` vs `△bad` (shared edge `a d`).
        rw [triHeight_eq_planeHeight hgp hT.prop h2 hx2]
        have hda_ne : Orient pts d a b ≠ 0 := by
          rw [orient_swap_ab]; exact neg_ne_zero.mpr h2.cyclic.1.ne'
        have hperm1 := planeHeight_eq_of_finset_eq (h := h) hnew2.1.ne' hnew2.cyclic.cyclic.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) x
        have hpd := planeHeight_eq_of_finset_eq (h := h) hda_ne h2.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) x
        have hpdc := planeHeight_eq_of_finset_eq (h := h) hda_ne h2.1.ne'
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) (pts c)
        have hset1 : ({pts d, pts c, pts a} : Set (ℝ × ℝ)) = {pts a, pts d, pts c} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hb3 : 0 ≤ bary3 (pts a) (pts d) (pts c) x :=
          ((mem_triangle_iff_bary hnew2.cyclic.cyclic.1.ne').1.mp (hset1 ▸ hxd)).2.2
        rw [hperm1, ← hpd]
        exact planeHeight_le_of_shared_edge hda_ne hnew2.cyclic.cyclic.1.ne' hb3 (by linarith)

-- Every triangulation reaches a reflex-free triangulation in at most `n.choose 2` flips.
theorem exists_walk_to_reflexFree {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) (hn : 3 ≤ i.1) {h : Fin i.1 → ℝ}
    (hgen : GenericHeight (point (pointSet i)) h)
    (hsc : StrictlyConvexHeight (point (pointSet i)) h)
    {T : SimpleGraph (Fin i.1)} (hT : IsTriangulation i T) :
    ∃ T' : SimpleGraph (Fin i.1), IsTriangulation i T' ∧
      ReflexFree (point (pointSet i)) h T' ∧
      ∃ p : (flipGraph i).Walk T T', p.length ≤ i.1.choose 2 := by
  classical
  set pts := point (pointSet i)
  let nonDiag : Finset (Sym2 (Fin i.1)) := Finset.univ.filter fun e => ¬ e.IsDiag
  have hnonDiag_card : nonDiag.card = i.1.choose 2 := by
    have hcard := Sym2.card_subtype_not_diag (α := Fin i.1)
    rw [Fintype.card_subtype] at hcard
    simpa [nonDiag, Fintype.card_fin] using hcard
  let beaten (G : SimpleGraph (Fin i.1)) : Finset (Sym2 (Fin i.1)) :=
    nonDiag.filter fun e =>
      ∃ u v : Fin i.1, e = s(u, v) ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        triHeight pts h G ((1 - t) • pts u + t • pts v) < (1 - t) * h u + t * h v
  have hbeaten_le : ∀ G, (beaten G).card ≤ i.1.choose 2 := fun G =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hnonDiag_card.le
  have hrec : ∀ (k : ℕ) (G : SimpleGraph (Fin i.1)), IsTriangulation i G →
      i.1.choose 2 - (beaten G).card = k →
      ∃ T' : SimpleGraph (Fin i.1), IsTriangulation i T' ∧
        ReflexFree pts h T' ∧ ∃ p : (flipGraph i).Walk G T', p.length ≤ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro G hG hk
      by_cases hrf : ReflexFree pts h G
      · exact ⟨G, hG, hrf, SimpleGraph.Walk.nil, Nat.zero_le _⟩
      · dsimp only [ReflexFree] at hrf
        push Not at hrf
        obtain ⟨a, b, c, d, h1, h2, hle⟩ := hrf
        have hcd : c ≠ d := by
          rintro rfl
          have h2o := h2.1
          rw [orient_swap_ab] at h2o
          linarith [h1.1]
        have hne_plane : planeHeight pts h a b c (pts d) ≠ h d :=
          hgen a b c d h1.distinct.1 h1.distinct.2.1 h1.distinct.2.2
            h2.distinct.2.1.symm h2.distinct.2.2.symm hcd.symm
        have href : h d < planeHeight pts h a b c (pts d) := lt_of_le_of_ne hle hne_plane.symm
        have hcr := crosses_of_reflex hgp hsc h1.1 h2.1 href
        set G' := flipEdge G a b c d
        have hG' := flip_isTriangulation hgp hG h1 h2 hcr
        have hadj := flip_adj_flipGraph hgp hG h1 h2 hcr
        have hssub : beaten G ⊂ beaten G' := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => ?_, ?_⟩
          · obtain ⟨heND, u, v, rfl, t, ht0, ht1, hlt⟩ := Finset.mem_filter.mp he
            have hx : (1 - t) • pts u + t • pts v ∈ convexHull ℝ (Set.range pts) :=
              (convex_convexHull ℝ _) (subset_convexHull ℝ (Set.range pts) ⟨u, rfl⟩)
                (subset_convexHull ℝ (Set.range pts) ⟨v, rfl⟩) (by linarith) ht0.le (by ring)
            have hle' := triHeight_flip_le hgp hn hG h1 h2 hcr href hx
            exact Finset.mem_filter.mpr ⟨heND, u, v, rfl, t, ht0, ht1, lt_of_le_of_lt hle' hlt⟩
          · intro heq
            have hspec := crossParam_spec hcr.1 hcr.2
            set t := crossParam (pts a) (pts b) (pts c) (pts d)
            set s := crossParam (pts c) (pts d) (pts a) (pts b)
            have hqeq : (1 - t) • pts a + t • pts b = (1 - s) • pts c + s • pts d := hspec.2.2.2.2
            have hab_in' : s(a, b) ∈ beaten G' := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simp [h1.distinct.1]⟩, a, b, rfl, t, hspec.1, hspec.2.1, ?_⟩
              have hcd_adj : G'.Adj c d := ⟨hcd, Or.inr rfl⟩
              rw [hqeq, triHeight_on_edge hgp hn hG' hcd_adj hspec.2.2.1.le hspec.2.2.2.1.le]
              have hlin : (1 - t) * h a + t * h b =
                  (1 - s) * h c + s * planeHeight pts h a b c (pts d) := by
                have h1' := planeHeight_on_edge (h := h) h1.1.ne' t
                rw [hqeq, planeHeight_affine (by ring), planeHeight_right h1.1.ne'] at h1'
                linarith
              nlinarith [hspec.2.2.1]
            have hab_in : s(a, b) ∈ beaten G := heq.symm ▸ hab_in'
            obtain ⟨_, u, v, he, t0, ht0, ht1, hlt⟩ := Finset.mem_filter.mp hab_in
            have huv : G.Adj u v := by
              rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1.2.1
              · exact h1.2.1.symm
            rw [triHeight_on_edge hgp hn hG huv ht0.le ht1.le] at hlt
            exact lt_irrefl _ hlt
        have hlt_card := Finset.card_lt_card hssub
        have hle_G' := hbeaten_le G'
        have hk_lt : i.1.choose 2 - (beaten G').card < k := by omega
        obtain ⟨T', hT', hrf', p, hplen⟩ := ih _ hk_lt G' hG' rfl
        exact ⟨T', hT', hrf', SimpleGraph.Walk.cons hadj p, by simp; omega⟩
  obtain ⟨T', hT', hrf', p, hplen⟩ := hrec (i.1.choose 2 - (beaten T).card) T hT rfl
  exact ⟨T', hT', hrf', p, hplen.trans (Nat.sub_le _ _)⟩

-- Uniqueness of the reflex-free triangulation for `n ≥ 3`.
theorem reflexFree_unique {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) (hn : 3 ≤ i.1) {h : Fin i.1 → ℝ}
    {T₁ T₂ : SimpleGraph (Fin i.1)}
    (hT₁ : IsTriangulation i T₁) (hT₂ : IsTriangulation i T₂)
    (hrf₁ : ReflexFree (point (pointSet i)) h T₁)
    (hrf₂ : ReflexFree (point (pointSet i)) h T₂) : T₁ = T₂ := by
  set pts := point (pointSet i)
  -- First show `T₁` and `T₂` have the exact same empty-triangle vertex sets.
  have hsame : ∀ {A B : SimpleGraph (Fin i.1)},
      IsTriangulation i A → IsTriangulation i B →
      ReflexFree pts h A → ReflexFree pts h B →
      ∀ a b c : Fin i.1, EmptyTri pts A a b c → EmptyTri pts B a b c := by
    intro A B hA hB hrfA hrfB a b c htriA
    obtain ⟨x, hxin⟩ := htriA.interior_nonempty
    have hx_hull : x ∈ convexHull ℝ (Set.range pts) := by
      have hsub : ({pts a, pts b, pts c} : Set (ℝ × ℝ)) ⊆ Set.range pts := by
        rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
      exact convexHull_mono hsub (interior_subset hxin)
    obtain ⟨d, e, f, htriB, hxinB⟩ := emptyTri_cover hgp hn hB hx_hull
    -- Show `{d, e, f} = {a, b, c}`.
    have hfin : ({d, e, f} : Finset (Fin i.1)) = {a, b, c} := by
      by_contra hne
      -- Symmetric bound `planeHeight(d,e,f) x ≤ planeHeight(a,b,c) x`.
      have hle_BA : planeHeight pts h d e f x ≤ planeHeight pts h a b c x := by
        have hle_v : ∀ w : Fin i.1, planeHeight pts h d e f (pts w) ≤ h w := by
          intro w
          by_cases hw1 : w = d
          · subst hw1; rw [planeHeight_left htriB.1.ne']
          by_cases hw2 : w = e
          · subst hw2; rw [planeHeight_mid htriB.1.ne']
          by_cases hw3 : w = f
          · subst hw3; rw [planeHeight_right htriB.1.ne']
          exact (reflexFree_global_below hgp hB hrfB htriB hw1 hw2 hw3).le
        have ⟨hb1, hb2, hb3⟩ := (mem_triangle_iff_bary htriA.1.ne').1.mp (interior_subset hxin)
        conv_lhs => rw [← bary_comb htriA.1.ne' x]
        rw [planeHeight_comb3 (bary_sum htriA.1.ne' x)]
        conv_rhs => dsimp only [planeHeight]
        nlinarith [hle_v a, hle_v b, hle_v c]
      -- Strict inequality `planeHeight(a,b,c) x < planeHeight(d,e,f) x`: at least one of `d, e, f`
      -- with positive barycentric weight in `x` lies outside `{a, b, c}`.
      have hle_v : ∀ w : Fin i.1, planeHeight pts h a b c (pts w) ≤ h w := by
        intro w
        by_cases hw1 : w = a
        · subst hw1; rw [planeHeight_left htriA.1.ne']
        by_cases hw2 : w = b
        · subst hw2; rw [planeHeight_mid htriA.1.ne']
        by_cases hw3 : w = c
        · subst hw3; rw [planeHeight_right htriA.1.ne']
        exact (reflexFree_global_below hgp hA hrfA htriA hw1 hw2 hw3).le
      have ⟨hb1, hb2, hb3⟩ := (mem_triangle_iff_bary htriB.1.ne').1.mp hxinB
      have hsumB := bary_sum htriB.1.ne' x
      have hcombB := bary_comb htriB.1.ne' x
      have hstrict : ∃ w ∈ ({d, e, f} : Finset (Fin i.1)), w ∉ ({a, b, c} : Finset (Fin i.1)) ∧
          ((w = d ∧ 0 < bary1 (pts d) (pts e) (pts f) x) ∨
           (w = e ∧ 0 < bary2 (pts d) (pts e) (pts f) x) ∨
           (w = f ∧ 0 < bary3 (pts d) (pts e) (pts f) x)) := by
        by_contra hnone
        push Not at hnone
        have hpos_in : ∀ w : Fin i.1,
            ((w = d ∧ 0 < bary1 (pts d) (pts e) (pts f) x) ∨
             (w = e ∧ 0 < bary2 (pts d) (pts e) (pts f) x) ∨
             (w = f ∧ 0 < bary3 (pts d) (pts e) (pts f) x)) →
            w ∈ ({a, b, c} : Finset (Fin i.1)) := by
          intro w hw
          by_contra hwa
          have hwB : w ∈ ({d, e, f} : Finset (Fin i.1)) := by
            rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          have hbad := hnone w hwB hwa
          rcases hw with ⟨he, hp⟩ | ⟨he, hp⟩ | ⟨he, hp⟩
          · linarith [hbad.1 he]
          · linarith [hbad.2.1 he]
          · linarith [hbad.2.2 he]
        have hnot_all_pos : ¬ (0 < bary1 (pts d) (pts e) (pts f) x ∧
            0 < bary2 (pts d) (pts e) (pts f) x ∧ 0 < bary3 (pts d) (pts e) (pts f) x) := by
          rintro ⟨hp1, hp2, hp3⟩
          have hsub : ({d, e, f} : Finset (Fin i.1)) ⊆ {a, b, c} := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hwd | hwe | hwf
            · subst w; exact hpos_in d (Or.inl ⟨rfl, hp1⟩)
            · subst w; exact hpos_in e (Or.inr (Or.inl ⟨rfl, hp2⟩))
            · subst w; exact hpos_in f (Or.inr (Or.inr ⟨rfl, hp3⟩))
          have ⟨hab, hbc, hac⟩ := htriA.distinct
          have ⟨hde, hef, hdf⟩ := htriB.distinct
          have hc1 : ({a, b, c} : Finset (Fin i.1)).card = 3 := by
            simp [Finset.card_insert_of_notMem, hab, hbc, hac]
          have hc2 : ({d, e, f} : Finset (Fin i.1)).card = 3 := by
            simp [Finset.card_insert_of_notMem, hde, hef, hdf]
          exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
        have hon_seg : ∃ u v : Fin i.1, u ∈ ({a, b, c} : Finset (Fin i.1)) ∧
            v ∈ ({a, b, c} : Finset (Fin i.1)) ∧ x ∈ segment ℝ (pts u) (pts v) := by
          by_cases h10 : bary1 (pts d) (pts e) (pts f) x = 0
          · by_cases h20 : bary2 (pts d) (pts e) (pts f) x = 0
            · have h31 : bary3 (pts d) (pts e) (pts f) x = 1 := by linarith
              have hf_in := hpos_in f (Or.inr (Or.inr ⟨rfl, by linarith⟩))
              have hxf : x = pts f := by
                rw [← hcombB]; dsimp only [pts] at h10 h20 h31 ⊢; rw [h10, h20, h31]; simp
              exact ⟨f, f, hf_in, hf_in, hxf ▸ left_mem_segment ℝ _ _⟩
            · by_cases h30 : bary3 (pts d) (pts e) (pts f) x = 0
              · have h21 : bary2 (pts d) (pts e) (pts f) x = 1 := by linarith
                have he_in := hpos_in e (Or.inr (Or.inl ⟨rfl, by linarith⟩))
                have hxe : x = pts e := by
                  rw [← hcombB]; dsimp only [pts] at h10 h21 h30 ⊢; rw [h10, h21, h30]; simp
                exact ⟨e, e, he_in, he_in, hxe ▸ left_mem_segment ℝ _ _⟩
              · exact ⟨e, f, hpos_in e (Or.inr (Or.inl ⟨rfl, lt_of_le_of_ne hb2 (Ne.symm h20)⟩)),
                  hpos_in f (Or.inr (Or.inr ⟨rfl, lt_of_le_of_ne hb3 (Ne.symm h30)⟩)),
                  (mem_edge_of_bary_zero htriB.1.ne' hxinB).1 h10⟩
          · by_cases h20 : bary2 (pts d) (pts e) (pts f) x = 0
            · by_cases h30 : bary3 (pts d) (pts e) (pts f) x = 0
              · have h11 : bary1 (pts d) (pts e) (pts f) x = 1 := by linarith
                have hd_in := hpos_in d (Or.inl ⟨rfl, lt_of_le_of_ne hb1 (Ne.symm h10)⟩)
                have hxd : x = pts d := by
                  rw [← hcombB]; dsimp only [pts] at h11 h20 h30 ⊢; rw [h11, h20, h30]; simp
                exact ⟨d, d, hd_in, hd_in, hxd ▸ left_mem_segment ℝ _ _⟩
              · exact ⟨d, f, hpos_in d (Or.inl ⟨rfl, lt_of_le_of_ne hb1 (Ne.symm h10)⟩),
                  hpos_in f (Or.inr (Or.inr ⟨rfl, lt_of_le_of_ne hb3 (Ne.symm h30)⟩)),
                  (mem_edge_of_bary_zero htriB.1.ne' hxinB).2.1 h20⟩
            · have h30 : bary3 (pts d) (pts e) (pts f) x = 0 := by
                by_contra h3ne
                exact hnot_all_pos ⟨lt_of_le_of_ne hb1 (Ne.symm h10),
                  lt_of_le_of_ne hb2 (Ne.symm h20), lt_of_le_of_ne hb3 (Ne.symm h3ne)⟩
              exact ⟨d, e, hpos_in d (Or.inl ⟨rfl, lt_of_le_of_ne hb1 (Ne.symm h10)⟩),
                hpos_in e (Or.inr (Or.inl ⟨rfl, lt_of_le_of_ne hb2 (Ne.symm h20)⟩)),
                (mem_edge_of_bary_zero htriB.1.ne' hxinB).2.2 h30⟩
        obtain ⟨u, v, hu, hv, α, β, hα, hβ, hαβ, hxuv⟩ := hon_seg
        have ⟨hxa, hxb, hxc⟩ := (mem_triangle_iff_bary htriA.1.ne').2.mp hxin
        have hba := bary_left htriA.1.ne'
        have hbb := bary_mid htriA.1.ne'
        have hbc := bary_right htriA.1.ne'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · rw [← hxuv, bary2_affine hαβ, hba.2.1] at hxb; linarith
        · rw [← hxuv, bary3_affine hαβ, hba.2.2, hbb.2.2] at hxc; linarith
        · rw [← hxuv, bary2_affine hαβ, hba.2.1, hbc.2.1] at hxb; linarith
        · rw [← hxuv, bary3_affine hαβ, hbb.2.2, hba.2.2] at hxc; linarith
        · rw [← hxuv, bary1_affine hαβ, hbb.1] at hxa; linarith
        · rw [← hxuv, bary1_affine hαβ, hbb.1, hbc.1] at hxa; linarith
        · rw [← hxuv, bary2_affine hαβ, hbc.2.1, hba.2.1] at hxb; linarith
        · rw [← hxuv, bary1_affine hαβ, hbc.1, hbb.1] at hxa; linarith
        · rw [← hxuv, bary1_affine hαβ, hbc.1] at hxa; linarith
      obtain ⟨w, _, hwA, hpos_w⟩ := hstrict
      have hwa : w ≠ a := fun h => hwA (by subst h; simp)
      have hwb : w ≠ b := fun h => hwA (by subst h; simp)
      have hwc : w ≠ c := fun h => hwA (by subst h; simp)
      have hlt_w : planeHeight pts h a b c (pts w) < h w :=
        reflexFree_global_below hgp hA hrfA htriA hwa hwb hwc
      have hlt_AB : planeHeight pts h a b c x < planeHeight pts h d e f x := by
        change bary1 (pts d) (pts e) (pts f) x • pts d + bary2 (pts d) (pts e) (pts f) x • pts e +
            bary3 (pts d) (pts e) (pts f) x • pts f = x at hcombB
        change bary1 (pts d) (pts e) (pts f) x + bary2 (pts d) (pts e) (pts f) x +
            bary3 (pts d) (pts e) (pts f) x = 1 at hsumB
        change 0 ≤ bary1 (pts d) (pts e) (pts f) x at hb1
        change 0 ≤ bary2 (pts d) (pts e) (pts f) x at hb2
        change 0 ≤ bary3 (pts d) (pts e) (pts f) x at hb3
        conv_lhs => rw [← hcombB]
        rw [planeHeight_comb3 hsumB]
        conv_rhs => dsimp only [planeHeight]
        rcases hpos_w with ⟨rfl, hp1⟩ | ⟨rfl, hp2⟩ | ⟨rfl, hp3⟩
        · nlinarith [hle_v e, hle_v f]
        · nlinarith [hle_v d, hle_v f]
        · nlinarith [hle_v d, hle_v e]
      linarith
    -- Since `{d, e, f} = {a, b, c}` and `EmptyTri pts B d e f`, all edges of `△abc` lie in `B`.
    have hadjB : ∀ u v : Fin i.1, u ∈ ({d, e, f} : Finset (Fin i.1)) →
        v ∈ ({d, e, f} : Finset (Fin i.1)) → u ≠ v → B.Adj u v := by
      intro u v hu hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact htriB.2.1
      · exact htriB.2.2.2.1.symm
      · exact htriB.2.1.symm
      · exact (huv rfl).elim
      · exact htriB.2.2.1
      · exact htriB.2.2.2.1
      · exact htriB.2.2.1.symm
      · exact (huv rfl).elim
    have haB : a ∈ ({d, e, f} : Finset (Fin i.1)) := hfin.symm ▸ by simp
    have hbB : b ∈ ({d, e, f} : Finset (Fin i.1)) := hfin.symm ▸ by simp
    have hcB : c ∈ ({d, e, f} : Finset (Fin i.1)) := hfin.symm ▸ by simp
    exact ⟨htriA.1, hadjB a b haB hbB htriA.distinct.1, hadjB b c hbB hcB htriA.distinct.2.1,
      hadjB c a hcB haB htriA.distinct.2.2.symm, htriA.2.2.2.2⟩
  ext u v
  constructor
  · intro huv
    rcases exists_emptyTri_of_adj hgp hn hT₁ huv with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact (hsame hT₁ hT₂ hrf₁ hrf₂ u v c hc).2.1
    · exact (hsame hT₁ hT₂ hrf₁ hrf₂ v u c hc).2.1.symm
  · intro huv
    rcases exists_emptyTri_of_adj hgp hn hT₂ huv with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact (hsame hT₂ hT₁ hrf₂ hrf₁ u v c hc).2.1
    · exact (hsame hT₂ hT₁ hrf₂ hrf₁ v u c hc).2.1.symm

-- Polynomial diameter bound for `flipGraph i` between any two triangulations in general position.
theorem exists_walk_le_sq_of_triangulation {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T T' : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) (hT' : IsTriangulation i T') :
    ∃ p : (flipGraph i).Walk T T', p.length ≤ i.1 * i.1 := by
  by_cases hn : 3 ≤ i.1
  · obtain ⟨h, hgen, hsc⟩ := exists_generic_strictlyConvex_height hgp
    obtain ⟨R₁, hR₁, hrf₁, p₁, hp₁⟩ := exists_walk_to_reflexFree hgp hn hgen hsc hT
    obtain ⟨R₂, hR₂, hrf₂, p₂, hp₂⟩ := exists_walk_to_reflexFree hgp hn hgen hsc hT'
    have hReq : R₁ = R₂ := reflexFree_unique hgp hn hR₁ hR₂ hrf₁ hrf₂
    subst hReq
    refine ⟨p₁.append p₂.reverse, ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    have hchoose : 2 * i.1.choose 2 ≤ i.1 * i.1 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 * (i.1 * (i.1 - 1) / 2) ≤ i.1 * (i.1 - 1) := Nat.mul_div_le _ 2
      have hle : i.1 * (i.1 - 1) ≤ i.1 * i.1 := Nat.mul_le_mul_left i.1 (Nat.sub_le i.1 1)
      omega
    omega
  · -- For `n < 3`, no two edges can have four distinct endpoints, so every triangulation is `⊤`.
    have heq : T = T' := by
      have hall : ∀ G : SimpleGraph (Fin i.1), IsTriangulation i G →
          ∀ u v : Fin i.1, u ≠ v → G.Adj u v := by
        intro G hG u v huv
        by_contra hna
        obtain ⟨x, y, _, hcr⟩ := ((isTriangulation_iff hgp G).mp hG).2 u v huv hna
        have ⟨_, _, hux, huy, hvx, hvy⟩ := hcr.distinct
        have hsub : ({u, v, x} : Finset (Fin i.1)) ⊆ Finset.univ := Finset.subset_univ _
        have hcard : ({u, v, x} : Finset (Fin i.1)).card = 3 := by
          simp [Finset.card_insert_of_notMem, huv, hux, hvx]
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · simp [hall T hT u v huv, hall T' hT' u v huv]
    subst heq
    exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩

-- Main diameter theorem for well-formed instances: `T₁ i` reaches `T₂ i` in at most `i.1 * i.1`
-- edge flips.
theorem exists_walk_le_sq {i : FlipDistancePointSetTriangulationInstance} (hi : WellFormed i) :
    ∃ p : (flipGraph i).Walk (T₁ i) (T₂ i), p.length ≤ i.1 * i.1 :=
  exists_walk_le_sq_of_triangulation (generalPosition_of_wellFormed hi)
    hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter
