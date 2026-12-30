/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PlanarThreeDimensionalMatchingDefs
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# PLANAR 3-DIMENSIONAL MATCHING is NP-complete

For membership, a certificate gives a matching, a horizontal order of the vertices, and
the oriented faces of a triangulation inside an auxiliary triangle. The verifier checks
incidences and a propagation order. A separation argument realizes the signs over the
reals, so the certificate does not have to store or bound the coordinates of a drawing.

In the reduction from exact hitting set, columns correspond to occurring elements, not to
all numbers below the binary bound. A vertical bit records membership in the hitting set.
Each row counts its selected elements in one horizontal bit, with overflow forbidden.
The two fixed tiles use three-colored lattice triangles. They transfer the two bits or
add the vertical bit to the horizontal one, depending on whether the row contains the element.

## References

The proof here is independent of the cited proofs. The problem and its attribution follow
`PlanarThreeDimensionalMatchingDefs`.

* M. E. Dyer and A. M. Frieze, *Planar 3DM is NP-complete*, Journal of Algorithms 7(2)
  (1986), 174–184, doi:10.1016/0196-6774(86)90002-7 (not read; unverified).
* S. Borgwardt and S. Patterson, *On the computational complexity of finding a sparse
  Wasserstein barycenter*, Journal of Combinatorial Optimization 41(3) (2021),
  arXiv:1910.07568, Section 2.2 (not read; unverified).
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SP1] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarThreeDimensionalMatching

open ExactHittingSet

private def grid (xs : List ℕ) (rows : List (List ℕ)) : Prop :=
  ∃ v h : ℕ → ℕ → Bool, ∀ i, ∀ hi : i < rows.length,
    h i 0 = false ∧ h i xs.length = true ∧ ∀ j, ∀ hj : j < xs.length,
      v (i + 1) j = v i j ∧ (h i (j + 1)).toNat =
        (h i j).toNat + if xs[j] ∈ rows[i] then (v i j).toNat else 0

private def prefixHits (xs row : List ℕ) (W : Finset ℕ) (j : ℕ) : ℕ :=
  ((xs.take j).filter fun x => decide (x ∈ row ∧ x ∈ W)).length

private theorem prefixHits_succ {xs : List ℕ} (row : List ℕ) (W : Finset ℕ)
    {j : ℕ} (hj : j < xs.length) :
    prefixHits xs row W (j + 1) = prefixHits xs row W j +
      if xs[j] ∈ row then (decide (xs[j] ∈ W)).toNat else 0 := by
  unfold prefixHits
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.length_append]
  by_cases hx : xs[j] ∈ row <;> by_cases hw : xs[j] ∈ W <;> simp [hx, hw]

private theorem prefixHits_end {xs row : List ℕ} (hx : xs.Nodup) (hr : row.Nodup)
    (hs : row ⊆ xs) (W : Finset ℕ) :
    prefixHits xs row W xs.length = (row.filter (· ∈ W)).length := by
  unfold prefixHits
  rw [List.take_length]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (hx.filter _) (hr.filter _)).mpr
  intro x
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨hs h.1, h⟩⟩

private theorem grid_iff {I : ExactHittingSetInstance} (hw : ExactHittingSet.WellFormed I)
    {xs : List ℕ} (hx : xs.Nodup) (hm : ∀ x, x ∈ xs ↔ x ∈ I.2.flatten) :
    grid xs I.2 ↔ ExactHittingSetFeasible I := by
  have sub (s : List ℕ) (hs : s ∈ I.2) : s ⊆ xs :=
    fun x h => (hm x).mpr (List.mem_flatten.mpr ⟨s, hs, h⟩)
  constructor
  · rintro ⟨v, h, hc⟩
    let W := xs.toFinset.filter fun x => v 0 (xs.idxOf x) = true
    refine ⟨W, ?_, ?_⟩
    · intro x hmem
      obtain ⟨s, hs, hx'⟩ := List.mem_flatten.mp
        ((hm x).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hmem).1))
      exact (hw s hs).2 x hx'
    · intro s hs
      rw [← prefixHits_end hx (hw s hs).1 (sub s hs) W]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
      obtain ⟨h₀, h₁, step⟩ := hc i hi
      have vert (j : ℕ) (hj : j < xs.length) : decide (xs[j] ∈ W) = v i j := by
        have hv (k : ℕ) (hk : k ≤ i) : v k j = v 0 j := by
          induction k with
          | zero => rfl
          | succ k ih => rw [((hc k (by omega)).2.2 j hj).1, ih (by omega)]
        rw [hv i le_rfl]
        simp [W, List.getElem_mem hj, hx.idxOf_getElem]
      have count (j : ℕ) (hj : j ≤ xs.length) : prefixHits xs I.2[i] W j = (h i j).toNat := by
        induction j with
        | zero => simp [prefixHits, h₀]
        | succ j ih =>
          rw [prefixHits_succ _ _ (by omega), ih (by omega), vert j (by omega),
            (step j (by omega)).2]
      rw [count _ le_rfl, h₁, Bool.toNat_true]
  · rintro ⟨W, _, hwit⟩
    let v (_ j : ℕ) := decide (xs.getD j 0 ∈ W)
    let h (i j : ℕ) := decide (prefixHits xs (I.2.getD i []) W j = 1)
    refine ⟨v, h, fun i hi => ?_⟩
    have hs := List.getElem_mem hi
    have last := (prefixHits_end hx (hw _ hs).1 (sub _ hs) W).trans (hwit _ hs)
    have cnt (j : ℕ) : (h i j).toNat = prefixHits xs I.2[i] W j := by
      have le : prefixHits xs I.2[i] W j ≤ 1 := by
        rw [← last]
        unfold prefixHits
        rw [List.take_length]
        exact ((List.take_sublist j xs).filter _).length_le
      simp only [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rcases Nat.eq_zero_or_pos (prefixHits xs I.2[i] W j) with hz | hp
      · simp [hz]
      · simp [show prefixHits xs I.2[i] W j = 1 by omega]
    refine ⟨by simp [h, prefixHits], Bool.toNat_eq_one.mp ((cnt _).trans last), fun j hj =>
      ⟨rfl, ?_⟩⟩
    rw [cnt, cnt, prefixHits_succ _ _ hj]
    simp only [v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-! ### Realizing oriented faces with prescribed horizontal coordinates -/

section Drawing

variable {V F : Type} [Fintype V] [Fintype F]

-- The two spaces of face values are orthogonal. Fixing two vertex values for the first
-- space and three for the second leaves exactly enough dimensions to span all face values.
private theorem positive_faces (A B : (V → ℝ) →ₗ[ℝ] (F → ℝ)) (l m r : V)
    (hc : Fintype.card F + 5 ≤ 2 * Fintype.card V)
    (ha : ∀ y, y l = 0 → y r = 0 → A y = 0 → y = 0)
    (hb : ∀ z, z l = 0 → z m = 0 → z r = 0 → (∀ t, 0 ≤ B z t) → z = 0)
    (ho : ∀ y z, z l = 0 → z m = 0 → z r = 0 → ∑ t, A y t * B z t = 0) :
    ∃ y, ∀ t, 0 < A y t := by
  classical
  let D : ((V → ℝ) × (V → ℝ)) →ₗ[ℝ] ((F → ℝ) × ℝ × ℝ × ℝ × ℝ × ℝ) :=
    { toFun := fun p => (A p.1 + B p.2, p.1 l, p.1 r, p.2 l, p.2 m, p.2 r)
      map_add' := by intros; simp [add_add_add_comm]
      map_smul' := by intros; simp [smul_add] }
  have orth (y z : V → ℝ) (hl : z l = 0) (hm : z m = 0) (hr : z r = 0)
      (h : ∑ t, A y t * (A y t + B z t) = 0) : A y = 0 := by
    simp only [mul_add, Finset.sum_add_distrib, ho y z hl hm hr, add_zero] at h
    funext t
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_self_nonneg (A y i))).mp h t (Finset.mem_univ t))
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨y, z⟩ h
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at h
    obtain ⟨he, yl, yr, zl, zm, zr⟩ := h
    have hy := orth y z zl zm zr (by
      simp only [← Pi.add_apply, he, Pi.zero_apply, mul_zero, Finset.sum_const_zero])
    rw [hy, zero_add] at he
    exact Prod.ext (ha y yl yr hy) (hb z zl zm zr (by simp [he]))
  have surj : Function.Surjective D := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hinj
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) ?_
    simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
    omega
  -- A separating functional would give a nonzero, nonnegative vector in the second space.
  by_contra h
  let P : Set (F → ℝ) := Set.univ.pi fun _ => Set.Ioi 0
  have hp : ∀ a, a ∈ P ↔ ∀ t, 0 < a t := by simp [P, Set.mem_pi]
  have hop : IsOpen P := by
    rw [show P = ⋂ t : F, {a : F → ℝ | 0 < a t} by ext; simp [hp]]
    exact isOpen_iInter_of_finite fun t => isOpen_lt continuous_const (continuous_apply t)
  have hd : Disjoint P (LinearMap.range A : Set (F → ℝ)) := by
    apply Set.disjoint_left.mpr
    rintro _ hu ⟨y, rfl⟩
    exact h ⟨y, (hp _).mp hu⟩
  obtain ⟨f, b, hlt, hle⟩ := geometric_hahn_banach_open
    (convex_pi (fun _ _ => convex_Ioi 0)) hop (LinearMap.range A).convex hd
  have hz : b ≤ 0 := by simpa using hle _ (LinearMap.range A).zero_mem
  have h1 : f 1 < 0 := (hlt 1 ((hp _).mpr fun _ => zero_lt_one)).trans_le hz
  have hf (y : V → ℝ) : f (A y) = 0 := by
    by_contra hn
    have h' := hle _ (LinearMap.mem_range_self A (((b - 1) / f (A y)) • y))
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at h'
    linarith
  let c (t : F) := -f (Pi.single t 1)
  have hn (t : F) : 0 ≤ c t := by
    by_contra! hn
    have ht : 0 < f (Pi.single t 1) := neg_neg_iff_pos.mp hn
    let a := -f 1 / f (Pi.single t 1)
    have hpos : 0 < a := div_pos (neg_pos.mpr h1) ht
    have h' := hlt (1 + a • Pi.single t 1) ((hp _).mpr (by
      intro i
      by_cases hi : i = t <;> simp [hi]
      linarith))
    rw [map_add, map_smul, smul_eq_mul, show a * f (Pi.single t 1) = -f 1 from
      div_mul_cancel₀ _ ht.ne'] at h'
    linarith
  have eval (x : F → ℝ) : ∑ t, x t * c t = -f x := by
    have he : ∑ t, x t • (Pi.single t 1 : F → ℝ) = x := by
      funext t
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    calc
      _ = -f (∑ t, x t • (Pi.single t 1 : F → ℝ)) := by
        simp [c, map_sum, map_smul, Finset.sum_neg_distrib]
      _ = _ := by rw [he]
  obtain ⟨⟨y, z⟩, he⟩ := surj (c, 0, 0, 0, 0, 0)
  simp only [D, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at he
  obtain ⟨he, _, _, zl, zm, zr⟩ := he
  have hy := orth y z zl zm zr (by simp only [← Pi.add_apply, he, eval, hf, neg_zero])
  rw [hy, zero_add] at he
  have hzero := hb z zl zm zr (fun t => he.symm ▸ hn t)
  rw [hzero, map_zero] at he
  have := eval 1
  rw [← he] at this
  exact h1.ne (by simpa using this.symm)

-- A face is listed in increasing horizontal order. The sign says which of its two
-- orientations is counterclockwise. Summing oriented boundaries cancels the inner edges.
private structure Sheet (V F : Type) [Fintype F] where
  x : V → ℝ
  l : V
  m : V
  r : V
  a : F → V
  b : F → V
  c : F → V
  pos : F → Bool
  ordered : ∀ t, x (a t) < x (b t) ∧ x (b t) < x (c t)
  boundary : ∀ g : V → V → ℝ, (∀ i j, g i j = -g j i) →
    ∑ t, (if pos t then (1 : ℝ) else -1) *
      (g (a t) (b t) + g (b t) (c t) + g (c t) (a t)) = g l r + g r m + g m l

namespace Sheet

variable (s : Sheet V F)

private noncomputable def bend : (V → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun y t := (s.x (s.c t) - s.x (s.b t)) * (y (s.a t) - y (s.b t)) +
    (s.x (s.b t) - s.x (s.a t)) * (y (s.c t) - y (s.b t))
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp; ring

private noncomputable def oriented : (V → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun y t := (if s.pos t then (1 : ℝ) else -1) * s.bend y t
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp

private noncomputable def scaled : (V → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun y t := s.bend y t / ((s.x (s.b t) - s.x (s.a t)) *
    (s.x (s.c t) - s.x (s.b t)) * (s.x (s.c t) - s.x (s.a t)))
  map_add' := by intros; ext; simp [add_div]
  map_smul' := by intros; ext; simp [mul_div_assoc]

private noncomputable def current (y z : V → ℝ) (i j : V) : ℝ :=
  (y j - y i) * (z j - z i) / (s.x j - s.x i)

omit [Fintype V] in
private theorem energy (y z : V → ℝ) :
    ∑ t, s.oriented y t * s.scaled z t =
      s.current y z s.l s.r + s.current y z s.r s.m + s.current y z s.m s.l := by
  have skew (i j : V) : s.current y z i j = -s.current y z j i := by
    unfold current
    rw [← neg_sub (y i), ← neg_sub (z i), ← neg_sub (s.x i), neg_mul_neg, div_neg]
  rw [← s.boundary _ skew]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨hab, hbc⟩ := s.ordered t
  have h₁ := sub_ne_zero.mpr hab.ne'
  have h₂ := sub_ne_zero.mpr hbc.ne'
  have h₃ := sub_ne_zero.mpr (hab.trans hbc).ne'
  simp only [oriented, scaled, bend, LinearMap.coe_mk, AddHom.coe_mk, current, mul_assoc]
  rw [← neg_sub (s.x (s.c t)) (s.x (s.a t))]
  field_simp
  ring

omit [Fintype V] in
private theorem at_max (z : V → ℝ) (t : F) (hz : 0 ≤ s.bend z t)
    (ha : z (s.a t) ≤ z (s.b t)) (hc : z (s.c t) ≤ z (s.b t)) :
    z (s.a t) = z (s.b t) ∧ z (s.c t) = z (s.b t) := by
  obtain ⟨hab, hbc⟩ := s.ordered t
  simp only [bend, LinearMap.coe_mk, AddHom.coe_mk] at hz
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbc.le) (sub_nonpos.mpr ha)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) (sub_nonpos.mpr hc)
  exact ⟨ha.antisymm (by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hbc) (sub_neg.mpr h)]),
    hc.antisymm (by
      by_contra! h
      linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr h)])⟩

-- A positive maximum away from the extreme vertices would have to propagate strictly left.
omit [Fintype V] in
private theorem max_principle [Finite V]
    (middle : ∀ v, v ≠ s.l → v ≠ s.r → ∃ t, s.b t = v)
    (z : V → ℝ) (hl : z s.l = 0) (hr : z s.r = 0) (hz : ∀ t, 0 ≤ s.bend z t) :
    ∀ v, z v ≤ 0 := by
  classical
  let _ := Fintype.ofFinite V
  intro v
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ z ⟨v, Finset.mem_univ _⟩
  let S := Finset.univ.filter fun w => z w = z u
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image S s.x ⟨u, by simp [S]⟩
  have he := (Finset.mem_filter.mp hw).2
  have high (a : V) : z a ≤ z w := (hu a (Finset.mem_univ a)).trans_eq he.symm
  apply (high v).trans
  by_contra! h
  obtain ⟨t, rfl⟩ := middle w (fun hh => h.ne (by rw [hh, hl]))
    (fun hh => h.ne (by rw [hh, hr]))
  have ha := (s.at_max z t (hz t) (high _) (high _)).1
  exact (s.ordered t).1.not_ge (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans he⟩))

private theorem realize (hc : Fintype.card F + 5 ≤ 2 * Fintype.card V)
    (middle : ∀ v, v ≠ s.l → v ≠ s.r → ∃ t, s.b t = v)
    (rank : V → ℕ) (reach : ∀ v, v ≠ s.l → v ≠ s.m → v ≠ s.r →
      ∃ t, (s.a t = v ∨ s.c t = v) ∧ rank (s.b t) < rank v) :
    ∃ y, ∀ t, 0 < s.oriented y t := by
  apply positive_faces s.oriented s.scaled s.l s.m s.r hc
  · intro y hl hr he
    have hz : s.bend y = 0 := by
      funext t
      have ht := congrFun he t
      simp only [oriented, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at ht
      split at ht <;> simpa using ht
    have h₁ := s.max_principle middle y hl hr (by simp [hz])
    have h₂ := s.max_principle middle (-y) (by simp [hl]) (by simp [hr]) (by simp [hz])
    funext v
    exact (h₁ v).antisymm (neg_nonpos.mp (h₂ v))
  · intro z hl hm hr h
    have hz (t : F) : 0 ≤ s.bend z t := by
      obtain ⟨hab, hbc⟩ := s.ordered t
      have hd := mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc))
        (sub_pos.mpr (hab.trans hbc))
      have ht := h t
      simp only [scaled, LinearMap.coe_mk, AddHom.coe_mk, le_div_iff₀ hd, zero_mul] at ht
      exact ht
    have high := s.max_principle middle z hl hr hz
    funext v
    change z v = 0
    induction v using WellFounded.induction (measure rank).wf with
    | h v ih =>
      by_cases hl' : v = s.l
      · exact hl'.symm ▸ hl
      by_cases hm' : v = s.m
      · exact hm'.symm ▸ hm
      by_cases hr' : v = s.r
      · exact hr'.symm ▸ hr
      obtain ⟨t, hv, ht⟩ := reach v hl' hm' hr'
      have hb := ih (s.b t) ht
      obtain ⟨ha, hc⟩ := s.at_max z t (hz t) ((high _).trans_eq hb.symm)
        ((high _).trans_eq hb.symm)
      rcases hv with rfl | rfl
      · exact ha.trans hb
      · exact hc.trans hb
  · intro y z hl hm hr
    rw [s.energy]
    simp [current, hl, hm, hr]

omit [Fintype V] in
private theorem scaled_pos_iff (z : V → ℝ) (t : F) : 0 < s.scaled z t ↔ 0 < s.bend z t := by
  obtain ⟨hab, hbc⟩ := s.ordered t
  have hd := mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc))
    (sub_pos.mpr (hab.trans hbc))
  simp only [scaled, LinearMap.coe_mk, AddHom.coe_mk, lt_div_iff₀ hd, zero_mul]

omit [Fintype V] in
private theorem energy_pos (y z : V → ℝ) (hy : ∀ t, 0 < s.oriented y t)
    (hn : ∀ t, z (s.b t) ≤ z (s.a t) ∧ z (s.b t) ≤ z (s.c t))
    (hp : ∃ t, z (s.b t) < z (s.a t) ∨ z (s.b t) < z (s.c t)) :
    0 < s.current y z s.l s.r + s.current y z s.r s.m + s.current y z s.m s.l := by
  rw [← s.energy]
  have nn (t : F) : 0 ≤ s.bend z t := by
    obtain ⟨hab, hbc⟩ := s.ordered t
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr (hn t).1))
      (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr (hn t).2))
  apply Finset.sum_pos'
  · intro t _
    refine mul_nonneg (hy t).le ?_
    obtain ⟨hab, hbc⟩ := s.ordered t
    exact div_nonneg (nn t) (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le)
      (sub_nonneg.mpr hbc.le)) (sub_nonneg.mpr (hab.trans hbc).le))
  · obtain ⟨t, ht⟩ := hp
    refine ⟨t, Finset.mem_univ _, mul_pos (hy t) ((s.scaled_pos_iff _ _).mpr ?_)⟩
    obtain ⟨hab, hbc⟩ := s.ordered t
    rcases ht with ha | hc
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hbc) (sub_pos.mpr ha))
        (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr (hn t).2))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr (hn t).1))
        (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hc))

omit [Fintype V] in
private theorem centers (y : V → ℝ) (hy : ∀ t, 0 < s.oriented y t)
    (hl : y s.l = 0) (hr : y s.r = 0) (hm : 0 < y s.m)
    (h₁ : s.x s.l < s.x s.m) (h₂ : s.x s.m < s.x s.r)
    (hinc : ∀ v, v ≠ s.l → v ≠ s.r → ∃ t, s.a t = v ∨ s.b t = v ∨ s.c t = v)
    (v : V) (vl : v ≠ s.l) (vr : v ≠ s.r) : ∃ t, s.b t = v := by
  classical
  by_contra! hn
  let z : V → ℝ := fun w => if w = v then 1 else 0
  have hb (t : F) : z (s.b t) = 0 := ite_eq_right (hn t)
  have hz (w : V) : 0 ≤ z w := by unfold z; split <;> norm_num
  obtain ⟨t, ht⟩ := hinc v vl vr
  have hp := s.energy_pos y z hy (fun i => by rw [hb]; exact ⟨hz _, hz _⟩) (by
    refine ⟨t, ?_⟩
    rw [hb]
    rcases ht with ha | h | hc
    · exact Or.inl (by simp [ha, z])
    · exact (hn _ h).elim
    · exact Or.inr (by simp [hc, z]))
  have zl : z s.l = 0 := ite_eq_right vl.symm
  have zr : z s.r = 0 := ite_eq_right vr.symm
  simp only [current, hl, hr, zl, zr, sub_zero, zero_mul, zero_div, zero_add, zero_sub,
    neg_mul_neg] at hp
  exact (not_lt_of_ge (add_nonpos
    (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hm.le (hz _)) (sub_nonpos.mpr h₂.le))
    (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hm.le (hz _)) (sub_nonpos.mpr h₁.le)))) hp

-- Marking the vertices that are not yet reached gives a test potential. If no face
-- left the reached part, every summand in the energy would be nonnegative, and the
-- leftmost unmarked vertex would give a positive summand.
omit [Fintype V] in
private theorem enter (y : V → ℝ) (hy : ∀ t, 0 < s.oriented y t)
    (middle : ∀ v, v ≠ s.l → v ≠ s.r → ∃ t, s.b t = v)
    (U : Finset V) (hl : s.l ∉ U) (hm : s.m ∉ U) (hr : s.r ∉ U) (hu : U.Nonempty) :
    ∃ t, (s.a t ∈ U ∨ s.c t ∈ U) ∧ s.b t ∉ U := by
  classical
  by_contra! hn
  let z : V → ℝ := fun w => if w ∈ U then -1 else 0
  have le (t : F) : z (s.b t) ≤ z (s.a t) ∧ z (s.b t) ≤ z (s.c t) := by
    by_cases hb : s.b t ∈ U
    · unfold z
      rw [ite_eq_left hb]
      split_ifs <;> norm_num
    · have h := mt (hn t) hb
      rw [not_or] at h
      simp [z, hb, h]
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image U s.x hu
  obtain ⟨t, rfl⟩ := middle w (ne_of_mem_of_not_mem hw hl) (ne_of_mem_of_not_mem hw hr)
  have ha : s.a t ∉ U := fun h => (s.ordered t).1.not_ge (hmin _ h)
  have hp := s.energy_pos y z hy le ⟨t, Or.inl (by simp [z, hw, ha])⟩
  simp [current, z, hl, hm, hr] at hp

private theorem ranks (y : V → ℝ) (hy : ∀ t, 0 < s.oriented y t)
    (middle : ∀ v, v ≠ s.l → v ≠ s.r → ∃ t, s.b t = v) :
    ∃ rank : V → ℕ, (∀ v, rank v ≤ Fintype.card V) ∧
      ∀ v, v ≠ s.l → v ≠ s.m → v ≠ s.r →
        ∃ t, (s.a t = v ∨ s.c t = v) ∧ rank (s.b t) < rank v := by
  classical
  have aux (U : Finset V) (hl : s.l ∉ U) (hm : s.m ∉ U) (hr : s.r ∉ U) :
      ∃ r : V → ℕ, (∀ v, r v ≤ U.card) ∧ (∀ v ∉ U, r v = 0) ∧
        ∀ v ∈ U, ∃ t, (s.a t = v ∨ s.c t = v) ∧ r (s.b t) < r v := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      rcases U.eq_empty_or_nonempty with rfl | hu
      · exact ⟨fun _ => 0, by simp⟩
      obtain ⟨t, ht, hbt⟩ := s.enter y hy middle U hl hm hr hu
      obtain ⟨v, hv, hv'⟩ : ∃ v ∈ U, s.a t = v ∨ s.c t = v :=
        ht.elim (fun h => ⟨_, h, Or.inl rfl⟩) (fun h => ⟨_, h, Or.inr rfl⟩)
      obtain ⟨r, hr₁, hr₂, hr₃⟩ := ih (U.erase v) (Finset.erase_ssubset hv)
        (by simp [hl]) (by simp [hm]) (by simp [hr])
      let r' (w : V) := if w ∈ U then r w + 1 else 0
      refine ⟨r', ?_, fun w hw => ite_eq_right hw, ?_⟩
      · intro w
        unfold r'
        split
        · exact (Nat.add_le_add_right (hr₁ w) 1).trans_eq (Finset.card_erase_add_one hv)
        · exact Nat.zero_le _
      · intro w hw
        by_cases he : w = v
        · subst w
          exact ⟨t, hv', by simp [r', hbt, hv]⟩
        obtain ⟨i, hi, hi'⟩ := hr₃ w (Finset.mem_erase.mpr ⟨he, hw⟩)
        exact ⟨i, hi, by unfold r'; rw [ite_eq_left hw]; split <;> omega⟩
  let U := Finset.univ.filter fun v => v ≠ s.l ∧ v ≠ s.m ∧ v ≠ s.r
  obtain ⟨r, hr, _, hs⟩ := aux U (by simp [U]) (by simp [U]) (by simp [U])
  exact ⟨r, fun v => (hr v).trans U.card_le_univ, fun v hl hm hh => hs v (by simp [U, hl, hm, hh])⟩

open Filter Topology

private noncomputable def detAt (x y : V → ℝ) (p : ℝ × ℝ) (a b : V) : ℝ :=
  (x b - x a) * (p.2 - y a) - (p.1 - x a) * (y b - y a)

private def General (x y : V → ℝ) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → detAt x y (x k, y k) i j ≠ 0

-- A small parabolic perturbation preserves all the strict signs and separates collinear
-- triples. In particular, a vertex cannot lie in the interior of an unrelated edge.
omit [Fintype V] [Fintype F] in
private theorem perturb [Finite V] {x : V → ℝ} (hx : Function.Injective x) (y : V → ℝ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, General x (fun i => y i + e * x i ^ 2) := by
  unfold General
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  let d (e : ℝ) := detAt x (fun i => y i + e * x i ^ 2) (x k, y k + e * x k ^ 2) i j
  by_cases h : d 0 = 0
  · filter_upwards [eventually_mem_nhdsWithin] with e he hij hjk hik
    change d e ≠ 0
    have hd : d e = d 0 + e * (x j - x i) * (x k - x j) * (x k - x i) := by
      simp only [d, detAt]; ring
    rw [hd, h, zero_add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (Set.mem_Ioi.mp he))
      (sub_ne_zero.mpr (hx.ne hij.symm))) (sub_ne_zero.mpr (hx.ne hjk.symm)))
      (sub_ne_zero.mpr (hx.ne hik.symm))
  · have hc : ContinuousAt d 0 := by unfold d detAt; fun_prop
    filter_upwards [(hc.eventually_ne h).filter_mono nhdsWithin_le_nhds] with e he _ _ _
    exact he

omit [Fintype V] in
private theorem in_general_position [Finite V] (hx : Function.Injective s.x) (y : V → ℝ)
    (hy : ∀ t, 0 < s.oriented y t) : ∃ z, General s.x z ∧ ∀ t, 0 < s.oriented z t := by
  let f (e : ℝ) (v : V) := y v + e * s.x v ^ 2
  have h : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ t, 0 < s.oriented (f e) t := by
    refine eventually_all.mpr fun t => ?_
    have hc : ContinuousAt (fun e => s.oriented (f e) t) 0 := by
      simp only [oriented, bend, LinearMap.coe_mk, AddHom.coe_mk, f]
      fun_prop
    exact continuousAt_const.eventually_lt hc (by simpa [f] using hy t)
  obtain ⟨e, he, he'⟩ := ((perturb hx y).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨f e, he, he'⟩

-- On a vertical line the two active sides of a triangle have a definite order. A
-- half-open interval convention counts the short sides only once at their joint.
private noncomputable def pick (x y : V → ℝ) (p : ℝ × ℝ) (i j : V) : ℝ :=
  if x i ≤ p.1 ∧ p.1 < x j ∧ 0 ≤ detAt x y p i j then 1 else 0

private noncomputable def cut (x y : V → ℝ) (p : ℝ × ℝ) (i j : V) : ℝ :=
  pick x y p i j - pick x y p j i

private noncomputable def slice (y : V → ℝ) (p : ℝ × ℝ) (t : F) : ℝ :=
  (if s.pos t then (1 : ℝ) else -1) * (cut s.x y p (s.a t) (s.b t) +
    cut s.x y p (s.b t) (s.c t) + cut s.x y p (s.c t) (s.a t))

private def lowerSide (t : F) (i j : V) : Prop :=
  if s.pos t then (s.a t = i ∧ s.b t = j) ∨ (s.b t = i ∧ s.c t = j)
  else s.a t = i ∧ s.c t = j

omit [Fintype V] [Fintype F] in
private theorem forward_cut {x : V → ℝ} (y : V → ℝ) (p : ℝ × ℝ) {i j : V}
    (h : x i < x j) : cut x y p i j = pick x y p i j := by
  have hn : ¬ (x j ≤ p.1 ∧ p.1 < x i ∧ 0 ≤ detAt x y p j i) :=
    fun hz => h.not_ge (hz.1.trans hz.2.1.le)
  simp only [cut, pick, hn, ↓reduceIte, sub_zero]

omit [Fintype V] [Fintype F] in
private theorem cut_swap (x y : V → ℝ) (p : ℝ × ℝ) (i j : V) :
    cut x y p i j = -cut x y p j i := by simp [cut]

omit [Fintype V] [Fintype F] in
private theorem compare_cuts {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b * u ≤ a * v) :
    (if 0 ≤ u then (1 : ℝ) else 0) ≤ (if 0 ≤ v then 1 else 0) := by
  split_ifs with hu hv
  · exact le_rfl
  · exact ((not_lt_of_ge ((mul_nonneg hb.le hu).trans h))
      (mul_neg_of_pos_of_neg ha (lt_of_not_ge hv))).elim
  · exact zero_le_one
  · exact le_rfl

omit [Fintype V] in
private theorem slice_formula (y : V → ℝ) (p : ℝ × ℝ) (t : F) :
    s.slice y p t = (if s.pos t then (1 : ℝ) else -1) *
      (pick s.x y p (s.a t) (s.b t) + pick s.x y p (s.b t) (s.c t) -
        pick s.x y p (s.a t) (s.c t)) := by
  obtain ⟨h₁, h₂⟩ := s.ordered t
  rw [slice, forward_cut _ _ h₁, forward_cut _ _ h₂, cut_swap _ _ _ (s.c t),
    forward_cut _ _ (h₁.trans h₂), sub_eq_add_neg]

omit [Fintype V] in
private theorem left_identity (y : V → ℝ) (p : ℝ × ℝ) (t : F) :
    (s.x (s.c t) - s.x (s.a t)) * detAt s.x y p (s.a t) (s.b t) -
      (s.x (s.b t) - s.x (s.a t)) * detAt s.x y p (s.a t) (s.c t) =
        (p.1 - s.x (s.a t)) * s.bend y t := by
  simp only [detAt, bend, LinearMap.coe_mk, AddHom.coe_mk]; ring

omit [Fintype V] in
private theorem right_identity (y : V → ℝ) (p : ℝ × ℝ) (t : F) :
    (s.x (s.c t) - s.x (s.a t)) * detAt s.x y p (s.b t) (s.c t) -
      (s.x (s.c t) - s.x (s.b t)) * detAt s.x y p (s.a t) (s.c t) =
        (s.x (s.c t) - p.1) * s.bend y t := by
  simp only [detAt, bend, LinearMap.coe_mk, AddHom.coe_mk]; ring

omit [Fintype V] in
private theorem slice_nonneg (y : V → ℝ) (p : ℝ × ℝ) (t : F) (hy : 0 < s.oriented y t) :
    0 ≤ s.slice y p t := by
  obtain ⟨h₁, h₂⟩ := s.ordered t
  have h₃ := h₁.trans h₂
  rw [slice_formula]
  simp only [oriented, LinearMap.coe_mk, AddHom.coe_mk] at hy
  by_cases hl : s.x (s.a t) ≤ p.1
  · by_cases hr : p.1 < s.x (s.c t)
    · rcases lt_or_ge p.1 (s.x (s.b t)) with h | h
      · simp only [pick, hl, hr, h, h.not_ge, false_and, true_and, ↓reduceIte, add_zero]
        split at hy <;> rename_i hpos <;> simp only [hpos, ↓reduceIte, one_mul, neg_mul,
          Bool.false_eq_true, neg_sub, sub_nonneg] at hy ⊢
        · apply compare_cuts (sub_pos.mpr h₃) (sub_pos.mpr h₁)
          exact sub_nonneg.mp ((s.left_identity y p t).symm ▸
            mul_nonneg (sub_nonneg.mpr hl) hy.le)
        · apply compare_cuts (sub_pos.mpr h₁) (sub_pos.mpr h₃)
          apply sub_nonpos.mp
          rw [s.left_identity]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (by linarith)
      · simp only [pick, hl, hr, h, not_lt.mpr h, and_false, false_and, true_and, ↓reduceIte,
          zero_add]
        split at hy <;> rename_i hpos <;> simp only [hpos, ↓reduceIte, one_mul, neg_mul,
          Bool.false_eq_true, neg_sub, sub_nonneg] at hy ⊢
        · apply compare_cuts (sub_pos.mpr h₃) (sub_pos.mpr h₂)
          apply sub_nonneg.mp
          rw [s.right_identity]
          exact mul_nonneg (sub_nonneg.mpr hr.le) hy.le
        · apply compare_cuts (sub_pos.mpr h₂) (sub_pos.mpr h₃)
          apply sub_nonpos.mp
          rw [s.right_identity]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.le) (by linarith)
    · simp [pick, hr, not_lt.mpr (h₂.le.trans (le_of_not_gt hr))]
  · simp [pick, hl, (lt_of_not_ge hl |>.trans h₁).not_ge]

omit [Fintype V] in
private theorem slice_one (y : V → ℝ) (p : ℝ × ℝ) (t : F) (hy : 0 < s.oriented y t)
    {i j : V} (h : s.lowerSide t i j) (hi : s.x i < p.1) (hj : p.1 < s.x j)
    (he : detAt s.x y p i j = 0) : s.slice y p t = 1 := by
  obtain ⟨h₁, h₂⟩ := s.ordered t
  rw [s.slice_formula]
  unfold lowerSide at h
  simp only [oriented, LinearMap.coe_mk, AddHom.coe_mk] at hy
  have hL := s.left_identity y p t
  have hR := s.right_identity y p t
  split at h <;> rename_i hp
  · rw [ite_eq_left hp, one_mul] at hy ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [he, mul_zero] at hL
      have h' : detAt s.x y p (s.a t) (s.c t) < 0 := by
        by_contra! hn
        linarith only [hL, mul_nonneg (sub_nonneg.mpr h₁.le) hn, mul_pos (sub_pos.mpr hi) hy]
      simp [pick, hi.le, hj, hj.not_ge, he, h'.not_ge]
    · rw [he, mul_zero] at hR
      have h' : detAt s.x y p (s.a t) (s.c t) < 0 := by
        by_contra! hn
        linarith only [hR, mul_nonneg (sub_nonneg.mpr h₂.le) hn, mul_pos (sub_pos.mpr hj) hy]
      simp [pick, hi.le, hj, hi.not_gt, he, h'.not_ge]
  · rw [ite_eq_right hp, neg_one_mul] at hy ⊢
    obtain ⟨rfl, rfl⟩ := h
    rw [he, mul_zero, sub_zero] at hL hR
    have hn : s.bend y t < 0 := by linarith
    have h₃ := h₁.trans h₂
    have hL' : detAt s.x y p (s.a t) (s.b t) < 0 := by
      by_contra! hh
      linarith only [hL, mul_nonneg (sub_nonneg.mpr h₃.le) hh,
        mul_neg_of_pos_of_neg (sub_pos.mpr hi) hn]
    have hR' : detAt s.x y p (s.b t) (s.c t) < 0 := by
      by_contra! hh
      linarith only [hR, mul_nonneg (sub_nonneg.mpr h₃.le) hh,
        mul_neg_of_pos_of_neg (sub_pos.mpr hj) hn]
    simp [pick, hi.le, hj, he, hL'.not_ge, hR'.not_ge]

omit [Fintype V] in
private theorem slice_total (y : V → ℝ) (p : ℝ × ℝ) (hl : s.x s.l < s.x s.m)
    (hr : s.x s.m < s.x s.r) : ∑ t, s.slice y p t ≤ 1 := by
  unfold slice
  rw [s.boundary _ (cut_swap _ _ _), cut_swap _ _ _ s.r, cut_swap _ _ _ s.m s.l,
    forward_cut _ _ (hl.trans hr), forward_cut _ _ hr, forward_cut _ _ hl]
  unfold pick
  split_ifs <;> norm_num

omit [Fintype V] in
private theorem unique_hit (y : V → ℝ) (hy : ∀ t, 0 < s.oriented y t) (p : ℝ × ℝ)
    (hl : s.x s.l < s.x s.m) (hr : s.x s.m < s.x s.r)
    {i j k l : V} (h₁ : ∃ t, s.lowerSide t i j) (h₂ : ∃ t, s.lowerSide t k l)
    (hi : s.x i < p.1) (hj : p.1 < s.x j) (hk : s.x k < p.1) (hl' : p.1 < s.x l)
    (hij : detAt s.x y p i j = 0) (hkl : detAt s.x y p k l = 0) : i = k ∧ j = l := by
  classical
  obtain ⟨t, ht⟩ := h₁
  obtain ⟨u, hu⟩ := h₂
  have he : t = u := by
    by_contra hne
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({t, u} : Finset F) ⊆ Finset.univ from Finset.subset_univ _)
      (fun w _ _ => s.slice_nonneg y p w (hy w))
    rw [Finset.sum_pair hne, s.slice_one y p t (hy t) ht hi hj hij,
      s.slice_one y p u (hy u) hu hk hl' hkl] at h
    linarith [s.slice_total y p hl hr]
  subst u
  unfold lowerSide at ht hu
  split at ht <;> rename_i hpos
  · rw [ite_eq_left hpos] at hu
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (lt_asymm hj hk).elim
    · exact (lt_asymm hi hl').elim
    · exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hpos] at hu
    exact ⟨ht.1.symm.trans hu.1, ht.2.symm.trans hu.2⟩

omit [Fintype V] [Fintype F] in
private theorem on_segment {a b p : ℝ × ℝ} (hp : p ∈ SimpleGraph.Segment a b) :
    p ∈ SimpleGraph.Segment b a := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hp
  refine ⟨1 - t, sub_nonneg.mpr ht', sub_le_self _ ht, ?_, ?_⟩
  · rw [hx]; ring
  · rw [hy]; ring

omit [Fintype V] [Fintype F] in
private theorem between {x y : V → ℝ} {i j : V} {p : ℝ × ℝ}
    (hx : x i < x j) (hp : p ∈ SimpleGraph.Segment (x i, y i) (x j, y j)) :
    detAt x y p i j = 0 ∧ (p = (x i, y i) ∨ p = (x j, y j) ∨ x i < p.1 ∧ p.1 < x j) := by
  obtain ⟨t, ht, ht', hx', hy'⟩ := hp
  simp only at hx' hy'
  constructor
  · unfold detAt; rw [hx', hy']; ring
  rcases ht.eq_or_lt with h | h
  · left; subst t; exact Prod.ext (by simpa using hx') (by simpa using hy')
  rcases ht'.eq_or_lt with h' | h'
  · right; left; subst t; exact Prod.ext (by simpa using hx') (by simpa using hy')
  right; right
  rw [hx']
  constructor <;> linarith [mul_pos h (sub_pos.mpr hx),
    mul_pos (sub_pos.mpr h') (sub_pos.mpr hx)]

omit [Fintype V] in
private theorem planar {W : Type} {G : SimpleGraph W} (hx : Function.Injective s.x)
    (hl : s.x s.l < s.x s.m) (hr : s.x s.m < s.x s.r)
    (f : W → V) (hf : Function.Injective f)
    (he : ∀ i j, G.Adj i j → s.x (f i) < s.x (f j) → ∃ t, s.lowerSide t (f i) (f j))
    (y : V → ℝ) (hg : General s.x y) (hy : ∀ t, 0 < s.oriented y t) : G.IsPlanar := by
  let q (i : W) := (s.x (f i), y (f i))
  have hi : Function.Injective q := fun _ _ h => hf (hx (congrArg Prod.fst h))
  refine Or.inr ⟨q, hi, fun _ _ h => hi.ne h.ne, ?_⟩
  intro i j k l hij hkl hne p hp
  have endpoint {u v w : W} (h : G.Adj v w) (hm : q u ∈ SimpleGraph.Segment (q v) (q w)) :
      q u ∈ ({q v, q w} : Set (ℝ × ℝ)) := by
    by_cases huv : u = v
    · simp [huv]
    by_cases huw : u = w
    · simp [huw]
    rcases (hx.ne (hf.ne h.ne)).lt_or_gt with h' | h'
    · exact (hg _ _ _ (hf.ne h.ne) (hf.ne (Ne.symm huw)) (hf.ne (Ne.symm huv))
        (between h' hm).1).elim
    · exact (hg _ _ _ (hf.ne h.ne.symm) (hf.ne (Ne.symm huv)) (hf.ne (Ne.symm huw))
        (between h' (on_segment hm)).1).elim
  have ord {u v : W} (h : G.Adj u v) (hm : p ∈ SimpleGraph.Segment (q u) (q v)) :
      p = q u ∨ p = q v ∨ ∃ a b, ({u, v} : Set W) = {a, b} ∧
        (∃ t, s.lowerSide t (f a) (f b)) ∧ s.x (f a) < p.1 ∧ p.1 < s.x (f b) ∧
          detAt s.x y p (f a) (f b) = 0 := by
    rcases (hx.ne (hf.ne h.ne)).lt_or_gt with h' | h'
    · obtain ⟨hd, h₁ | h₂ | ⟨hu, hv⟩⟩ := between h' hm
      · exact Or.inl h₁
      · exact Or.inr (Or.inl h₂)
      · exact Or.inr (Or.inr ⟨u, v, rfl, he u v h h', hu, hv, hd⟩)
    · obtain ⟨hd, h₁ | h₂ | ⟨hu, hv⟩⟩ := between h' (on_segment hm)
      · exact Or.inr (Or.inl h₁)
      · exact Or.inl h₂
      · exact Or.inr (Or.inr ⟨v, u, Set.pair_comm _ _, he v u h.symm h', hu, hv, hd⟩)
  rcases ord hij hp.1 with rfl | rfl | ⟨a, b, hab, ht, ha, hb, hab'⟩
  · exact ⟨by simp, endpoint hkl hp.2⟩
  · exact ⟨by simp, endpoint hkl hp.2⟩
  rcases ord hkl hp.2 with rfl | rfl | ⟨c, d, hcd, hu, hc, hd, hcd'⟩
  · exact ⟨endpoint hij hp.1, by simp⟩
  · exact ⟨endpoint hij hp.1, by simp⟩
  obtain ⟨he₁, he₂⟩ := s.unique_hit y hy p hl hr ht hu ha hb hc hd hab' hcd'
  exact (hne (by rw [hab, hcd, hf he₁, hf he₂])).elim

end Sheet

/-! ### Obtaining the faces from an arbitrary drawing -/

open Filter Topology
open FlipDistancePointSetTriangulation
open FlipDistancePointSetTriangulation.Internal.Geometry
open ConstrainedTriangulation (point coord SegmentsMeetAtEndpoints)
open Cslib.Algorithms.Lean.Geometry (cross Straddles)

private abbrev XY := ℝ × ℝ

-- The two interpolation parameters lie in a compact square. Projection therefore
-- preserves closedness of the set of drawings in which two fixed segments meet.
private def clear {W : Type} (p : W → XY) (u v a b : W) : Prop :=
  ∀ q, q ∈ SimpleGraph.Segment (p u) (p v) → q ∈ SimpleGraph.Segment (p a) (p b) → False

private theorem clear_near {W : Type} {p : W → XY} {u v a b : W} (hp : clear p u v a b) :
    ∀ᶠ q in 𝓝 p, clear q u v a b := by
  let I := Set.Icc (0 : ℝ) 1
  let seg (f : W → XY) (s t : W) (r : ℝ) : XY :=
    ((f s).1 + r * ((f t).1 - (f s).1), (f s).2 + r * ((f t).2 - (f s).2))
  let S := {z : (W → XY) × I × I | seg z.1 u v z.2.1 = seg z.1 a b z.2.2}
  have hs : IsClosed S := isClosed_eq (by unfold seg; fun_prop) (by unfold seg; fun_prop)
  have mem (f : W → XY) : f ∈ (Prod.fst '' S)ᶜ ↔ clear f u v a b := by
    constructor
    · rintro h q ⟨s, hs₀, hs₁, hx, hy⟩ ⟨t, ht₀, ht₁, hx', hy'⟩
      exact h ⟨(f, ⟨s, hs₀, hs₁⟩, ⟨t, ht₀, ht₁⟩),
        Prod.ext (hx.symm.trans hx') (hy.symm.trans hy'), rfl⟩
    · rintro h ⟨⟨g, s, t⟩, he, rfl⟩
      change seg g u v s = seg g a b t at he
      exact h (seg g u v s) ⟨s, s.2.1, s.2.2, rfl, rfl⟩
        ⟨t, t.2.1, t.2.2, congrArg Prod.fst he, congrArg Prod.snd he⟩
  exact ((isClosedMap_fst_of_compactSpace _ hs).isOpen_compl.eventually_mem
    ((mem p).mpr hp)).mono fun f h => (mem f).mp h

variable {n : ℕ}

private abbrev old (i : Fin n) : Fin (n + 3) := i.castAdd 3
private abbrev west (n : ℕ) : Fin (n + 3) := ⟨n, by omega⟩
private abbrev north (n : ℕ) : Fin (n + 3) := ⟨n + 1, by omega⟩
private abbrev east (n : ℕ) : Fin (n + 3) := ⟨n + 2, by omega⟩

private theorem cases_frame (v : Fin (n + 3)) :
    (∃ i : Fin n, v = old i) ∨ v = west n ∨ v = north n ∨ v = east n := by
  by_cases h : v.val < n
  · exact Or.inl ⟨⟨v.val, h⟩, rfl⟩
  right
  simp only [Fin.ext_iff, west, north, east]
  omega

private def outside (l m r : V) (a b : V) : Prop :=
  (a = l ∧ b = m) ∨ (a = m ∧ b = r) ∨ (a = r ∧ b = l)

private structure Framed (G : SimpleGraph (Fin n)) (p : Fin (n + 3) → XY) : Prop where
  inj : Function.Injective fun i => (p i).1
  lm : (p (west n)).1 < (p (north n)).1
  mr : (p (north n)).1 < (p (east n)).1
  roof : 0 < Orient p (west n) (east n) (north n)
  hull : ∀ a b, outside (west n) (north n) (east n) a b →
    ∀ c, c ≠ a → c ≠ b → Orient p a b c < 0
  disjoint : ∀ i j k l, G.Adj i j → G.Adj k l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    clear p (old i) (old j) (old k) (old l)

private theorem framed_near {G : SimpleGraph (Fin n)} {p : Fin (n + 3) → XY}
    (hp : Framed G p) : ∀ᶠ q in 𝓝 p, Framed G q := by
  have cont (a b c : Fin (n + 3)) : ContinuousAt (fun f => Orient f a b c) p := by
    simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; fun_prop
  have cx (i : Fin (n + 3)) : ContinuousAt (fun f => (f i).1) p :=
    (continuous_apply i).continuousAt.fst
  have hi : ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j → (q i).1 ≠ (q j).1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    have h' := ((cx i).sub (cx j)).eventually_ne (sub_ne_zero.mpr (hp.inj.ne h))
    exact h'.mono fun _ he _ => sub_ne_zero.mp he
  have hh : ∀ᶠ q in 𝓝 p, ∀ a b c, outside (west n) (north n) (east n) a b →
      c ≠ a → c ≠ b → Orient q a b c < 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c => ?_
    by_cases h : outside (west n) (north n) (east n) a b ∧ c ≠ a ∧ c ≠ b
    · exact ((cont a b c).eventually_lt continuousAt_const
        (hp.hull a b h.1 c h.2.1 h.2.2)).mono fun _ e _ _ _ => e
    · exact Eventually.of_forall fun _ ha hb hc => (h ⟨ha, hb, hc⟩).elim
  have hd : ∀ᶠ q in 𝓝 p, ∀ i j k l, G.Adj i j → G.Adj k l → i ≠ k → i ≠ l → j ≠ k →
      j ≠ l → clear q (old i) (old j) (old k) (old l) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
    by_cases h : G.Adj i j ∧ G.Adj k l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
    · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
      exact (clear_near (hp.disjoint i j k l h₁ h₂ h₃ h₄ h₅ h₆)).mono
        fun _ e _ _ _ _ _ _ => e
    · exact Eventually.of_forall fun _ a b c d e f => (h ⟨a, b, c, d, e, f⟩).elim
  filter_upwards [hi, hh, hd, (cx _).eventually_lt (cx _) hp.lm,
    (cx _).eventually_lt (cx _) hp.mr, continuousAt_const.eventually_lt (cont _ _ _) hp.roof]
    with q h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨fun i j h => Classical.byContradiction fun hn => h₁ i j hn h, h₄, h₅, h₆,
    fun a b h c => h₂ a b c h, h₃⟩

private theorem frame {G : SimpleGraph (Fin n)} (h : G.IsPlanar) :
    ∃ p, Framed G p := by
  classical
  obtain ⟨D⟩ : Nonempty (MetaMathlibExt.FiveColor.Drawing G) := by
    rcases isEmpty_or_nonempty (Fin n) with he | he
    · exact ⟨⟨isEmptyElim, fun i => isEmptyElim i, fun {i} => isEmptyElim i⟩⟩
    · exact MetaMathlibExt.FiveColor.drawing_of_planar h
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i => max |D.x i| |D.y i|)).bddAbove
  let B := |b| + 1
  have bpos : 0 < B := by unfold B; positivity
  have small (i : Fin n) : -B < (D.point i).1 ∧ (D.point i).1 < B ∧
      -B < (D.point i).2 ∧ (D.point i).2 < B := by
    have hlt : max |D.x i| |D.y i| < B :=
      (hb (Set.mem_range_self i)).trans_lt ((le_abs_self b).trans_lt (lt_add_one _))
    exact ⟨(abs_lt.mp (max_lt_iff.mp hlt).1).1, (abs_lt.mp (max_lt_iff.mp hlt).1).2,
      abs_lt.mp (max_lt_iff.mp hlt).2⟩
  let p (v : Fin (n + 3)) : XY := if hv : v.val < n then D.point ⟨v.val, hv⟩ else
    if v.val = n then (-2 * B, -2 * B) else
    if v.val = n + 1 then (2 * B, 10 * B) else (3 * B, -2 * B)
  have pold (i : Fin n) : p (old i) = D.point i := by simp [p, old]
  have pl : p (west n) = (-2 * B, -2 * B) := by simp [p, west]
  have pm : p (north n) = (2 * B, 10 * B) := by simp [p, north]
  have pr : p (east n) = (3 * B, -2 * B) := by simp [p, east]
  refine ⟨p, ?_, by rw [pl, pm]; dsimp; linarith, by rw [pm, pr]; dsimp; linarith, ?_, ?_, ?_⟩
  · intro v w he
    rcases cases_frame v with ⟨i, rfl⟩ | rfl | rfl | rfl <;>
      rcases cases_frame w with ⟨j, rfl⟩ | rfl | rfl | rfl <;>
      simp only [pold, pl, pm, pr] at he
    · exact congrArg old (D.xinj he)
    all_goals first | rfl | linarith [small i] | linarith [small j] | linarith
  · simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub, pl, pm, pr]
    nlinarith [sq_pos_of_pos bpos]
  · rintro a d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) c hca hcd <;>
      rcases cases_frame c with ⟨i, rfl⟩ | rfl | rfl | rfl <;>
      first | contradiction
            | simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub, pold, pl, pm, pr]
    all_goals first | nlinarith [small i] | nlinarith [sq_pos_of_pos bpos]
  · intro i j k l hij hkl hik hil hjk hjl
    rw [clear, pold, pold, pold, pold]
    intro q hq hq'
    have hne : ({i, j} : Set (Fin n)) ≠ {k, l} := by
      intro he
      have hi : i ∈ ({k, l} : Set (Fin n)) := he ▸ Set.mem_insert i _
      simp [hik, hil] at hi
    have hi := D.meet hij hkl hne ⟨hq, hq'⟩
    have inj : Function.Injective D.point := fun _ _ he => D.xinj (congrArg Prod.fst he)
    rcases hi.1 with rfl | hh
    · simpa [inj.eq_iff, hik, hil] using hi.2
    · have he : q = D.point j := hh
      simpa [he, inj.eq_iff, hjk, hjl] using hi.2

private def noncollinear {k : ℕ} (p : Fin k → XY) : Prop :=
  ∀ i j l, i ≠ j → j ≠ l → i ≠ l → Orient p i j l ≠ 0

private theorem regular_frame {G : SimpleGraph (Fin n)} (h : G.IsPlanar) :
    ∃ p, Framed G p ∧ noncollinear p := by
  obtain ⟨p, hp⟩ := frame h
  let q (e : ℝ) (i : Fin (n + 3)) := ((p i).1, (p i).2 + e * (p i).1 ^ 2)
  have ht : Tendsto q (𝓝[>] 0) (𝓝 p) := by
    have h₀ : q 0 = p := by ext <;> simp [q]
    rw [← h₀]
    exact (show ContinuousAt q 0 by unfold q; fun_prop).continuousWithinAt
  obtain ⟨e, hq, hg⟩ := ((ht.eventually (framed_near hp)).and
    (Sheet.perturb hp.inj (fun i => (p i).2))).exists
  refine ⟨q e, hq, fun i j l hij hjl hil => ?_⟩
  simpa only [Orient, cross, Prod.fst_sub, Prod.snd_sub, q, Sheet.detAt, mul_comm]
    using hg i j l hij hjl hil

private noncomputable def approx (x : ℝ) (k : ℕ) : ℕ × ℕ :=
  (⌊max x 0 * k⌋₊, ⌊max (-x) 0 * k⌋₊)

private noncomputable def value (a : ℕ × ℕ) : ℝ := ((a.1 : ℤ) - a.2 : ℤ)

private theorem approx_tendsto (x : ℝ) :
    Tendsto (fun k : ℕ => value (approx x k) / k) atTop (𝓝 x) := by
  have h (u : ℝ) : Tendsto (fun k : ℕ => (⌊max u 0 * (k : ℝ)⌋₊ : ℝ) / k) atTop
      (𝓝 (max u 0)) := (tendsto_nat_floor_mul_div_atTop (le_max_right u 0)).comp
        tendsto_natCast_atTop_atTop
  have he : max x 0 - max (-x) 0 = x := by rcases le_total x 0 with h | h <;>
    simp [max_def] <;> split_ifs <;> linarith
  simpa only [value, approx, Int.cast_sub, Int.cast_natCast, sub_div, he] using (h x).sub (h (-x))

private theorem framed_integer {G : SimpleGraph (Fin n)} (h : G.IsPlanar) :
    ∃ coords : List ((ℕ × ℕ) × (ℕ × ℕ)),
      let p := point (n + 3, [], coords)
      Framed G p ∧ GeneralPosition p := by
  obtain ⟨p, hp, hgp⟩ := regular_frame h
  let A (k : ℕ) (i : Fin (n + 3)) := (approx (p i).1 k, approx (p i).2 k)
  let q (k : ℕ) (i : Fin (n + 3)) := (value (A k i).1 / k, value (A k i).2 / k)
  have ht : Tendsto q atTop (𝓝 p) := tendsto_pi_nhds.mpr fun i =>
    (approx_tendsto _).prodMk_nhds (approx_tendsto _)
  have hg : ∀ᶠ f in 𝓝 p, noncollinear f := by
    unfold noncollinear
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases hh : i ≠ j ∧ j ≠ l ∧ i ≠ l
    · have hc : ContinuousAt (fun f => Orient f i j l) p := by
        simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; fun_prop
      exact (hc.eventually_ne (hgp i j l hh.1 hh.2.1 hh.2.2)).mono fun _ e _ _ _ => e
    · exact Eventually.of_forall fun _ a b c => (hh ⟨a, b, c⟩).elim
  obtain ⟨k, hk, hfr, hnc⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually ((framed_near hp).and hg))).exists
  let P := point (n + 3, [], List.ofFn (A k))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hP (i : Fin (n + 3)) : P i = ((k : ℝ) * (q k i).1, (k : ℝ) * (q k i).2) := by
    have he : (List.ofFn (A k)).getD i.val ((0, 0), (0, 0)) = A k i := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
        Option.getD_some, List.getElem_ofFn]
    simp only [P, point, coord, he, q, value, mul_div_cancel₀ _ hk'.ne']
  have hx : Function.Injective (fun i => (P i).1) := by
    intro i j he
    simp only [hP] at he
    exact hfr.inj (mul_left_cancel₀ hk'.ne' he)
  have ho (i j l : Fin (n + 3)) : Orient P i j l = (k : ℝ) ^ 2 * Orient (q k) i j l := by
    simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub, hP]; ring
  refine ⟨List.ofFn (A k), ?_⟩
  change Framed G P ∧ GeneralPosition P
  constructor
  · refine ⟨hx, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hP, hP]; exact mul_lt_mul_of_pos_left hfr.lm hk'
    · rw [hP, hP]; exact mul_lt_mul_of_pos_left hfr.mr hk'
    · rw [ho]; exact mul_pos (sq_pos_of_pos hk') hfr.roof
    · intro a b hab c ha hb
      rw [ho]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hk') (hfr.hull a b hab c ha hb)
    · have scale (i j : Fin (n + 3)) (p : XY) (he : p ∈ SimpleGraph.Segment (P i) (P j)) :
          (p.1 / k, p.2 / k) ∈ SimpleGraph.Segment (q k i) (q k j) := by
        rw [hP, hP] at he
        obtain ⟨t, ht₀, ht₁, he₁, he₂⟩ := he
        refine ⟨t, ht₀, ht₁, ?_, ?_⟩ <;> simp only [he₁, he₂] <;> field_simp
      intro i j a b hij hab hia hib hja hjb z hz hz'
      exact hfr.disjoint i j a b hij hab hia hib hja hjb _ (scale _ _ _ hz) (scale _ _ _ hz')
  · refine ⟨fun _ _ he => hx (congrArg Prod.fst he), fun i j l hij hjl hil => ?_⟩
    rw [collinear_iff_cross_eq_zero]
    change Orient P i j l ≠ 0
    rw [ho]
    exact mul_ne_zero (pow_ne_zero 2 hk'.ne') (hnc i j l hij hjl hil)

-- No directed segment from an interior point can have the whole frame on one side.
private theorem interior_left {G : SimpleGraph (Fin n)} {p : Fin (n + 3) → XY}
    (hp : Framed G p) (hg : GeneralPosition p) {a b : Fin (n + 3)} (hab : a ≠ b)
    (v : Fin (n + 3)) (hv : v = a ∨ v = b) (hl : v ≠ west n)
    (hm : v ≠ north n) (hr : v ≠ east n) : ∃ c, 0 < Orient p a b c := by
  by_contra! hn
  have h₁ := hp.hull _ _ (Or.inl ⟨rfl, rfl⟩) v hl hm
  have h₂ := hp.hull _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) v hm hr
  have h₃ := hp.hull _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) v hr hl
  have e : Orient p (west n) (north n) v * Orient p a b (east n) +
      Orient p (north n) (east n) v * Orient p a b (west n) +
      Orient p (east n) (west n) v * Orient p a b (north n) = 0 := by
    rcases hv with rfl | rfl <;> simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub] <;> ring
  have nz : Orient p a b (west n) ≠ 0 ∨ Orient p a b (north n) ≠ 0 := by
    rcases hv with rfl | rfl
    · by_cases h : b = west n
      · exact Or.inr (orient_ne_zero hg hab (by rw [h]; simp [west, north, Fin.ext_iff]) hm)
      · exact Or.inl (orient_ne_zero hg hab h hl)
    · by_cases h : a = west n
      · exact Or.inr (orient_ne_zero hg hab hm (by rw [h]; simp [west, north, Fin.ext_iff]))
      · exact Or.inl (orient_ne_zero hg hab hl h)
  have prod (c : Fin (n + 3)) {d : ℝ} (hd : d < 0) :=
    mul_nonneg_of_nonpos_of_nonpos hd.le (hn c)
  rcases nz with h | h
  · linarith only [e, prod (east n) h₁, prod (north n) h₃,
      mul_pos_of_neg_of_neg h₂ ((hn _).lt_of_ne h)]
  · linarith only [e, prod (east n) h₁, prod (west n) h₂,
      mul_pos_of_neg_of_neg h₃ ((hn _).lt_of_ne h)]

private theorem occupied_side {G : SimpleGraph (Fin n)} {p : Fin (n + 3) → XY}
    (hp : Framed G p) (hg : GeneralPosition p) {a b : Fin (n + 3)} (hab : a ≠ b)
    (hout : ¬ outside (west n) (north n) (east n) a b) : ∃ c, 0 < Orient p a b c := by
  have interior (i : Fin n) (h : old i = a ∨ old i = b) : ∃ c, 0 < Orient p a b c :=
    interior_left hp hg hab (old i) h (by simp [old, west, Fin.ext_iff]; omega)
      (by simp [old, north, Fin.ext_iff]; omega) (by simp [old, east, Fin.ext_iff]; omega)
  rcases cases_frame a with ⟨i, rfl⟩ | ha
  · exact interior i (Or.inl rfl)
  rcases cases_frame b with ⟨i, rfl⟩ | hb
  · exact interior i (Or.inr rfl)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> try contradiction
  · exact (hout (Or.inl ⟨rfl, rfl⟩)).elim
  · exact ⟨_, hp.roof⟩
  · exact ⟨east n, by rw [orient_cyclic, orient_cyclic]; exact hp.roof⟩
  · exact (hout (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
  · exact (hout (Or.inr (Or.inr ⟨rfl, rfl⟩))).elim
  · exact ⟨west n, by rw [orient_cyclic]; exact hp.roof⟩

private theorem triangulate {G : SimpleGraph (Fin n)}
    {coords : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hp : Framed G (point (n + 3, [], coords))) (hg : GeneralPosition (point (n + 3, [], coords))) :
    ∃ T : SimpleGraph (Fin (n + 3)), G.map (Fin.castAddEmb 3) ≤ T ∧
      IsTriangulation (n + 3, coords, [], [], 0) T := by
  classical
  let I : FlipDistancePointSetTriangulationInstance := (n + 3, coords, [], [], 0)
  have h : SegmentsMeetAtEndpoints (pointSet I) (G.map (Fin.castAddEmb 3)) := by
    apply (segmentsMeetAtEndpoints_iff_not_crosses (i := I) hg _).mpr
    intro u v x y huv hxy hc
    obtain ⟨i, j, hij, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hxy
    obtain ⟨_, _, hia, hib, hja, hjb⟩ := hc.distinct
    obtain ⟨q, hq, hq'⟩ :=
      (segment_inter_nonempty_iff_crosses hg hia hib hja hjb).mpr hc
    exact hp.disjoint i j a b hij hab (fun he => hia (he ▸ rfl)) (fun he => hib (he ▸ rfl))
      (fun he => hja (he ▸ rfl)) (fun he => hjb (he ▸ rfl)) q
      (by rw [segment_eq_segment]; exact hq) (by rw [segment_eq_segment]; exact hq')
  exact Finite.exists_le_maximal h

/-! ### Darts and the certificate -/

private abbrev Face (W : Type) := W × W × W

private def darts {W : Type} (f : Face W) : List (W × W) :=
  [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]

private def ledger {W : Type} (l m r : W) (fs : List (Face W)) : List (W × W) :=
  fs.flatMap darts ++ darts (l, m, r)

private def balanced {W : Type} (es : List (W × W)) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.swap ∈ es

private theorem balanced_zero {W : Type} {es : List (W × W)} (h : balanced es)
    (g : W → W → ℝ) (hg : ∀ i j, g i j = -g j i) : (es.map (Function.uncurry g)).sum = 0 := by
  have hp : es.Perm (es.map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup h.1 (h.1.map Prod.swap_injective)).mpr
    intro e
    constructor
    · exact fun he => List.mem_map.mpr ⟨_, h.2 e he, Prod.swap_swap e⟩
    · intro he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact h.2 a ha
  have he := (hp.map (Function.uncurry g)).sum_eq
  have hh : Function.uncurry g ∘ Prod.swap = (fun x => -x) ∘ Function.uncurry g := by
    funext e; exact hg _ _
  rw [List.map_map, hh, ← List.map_map, ← List.sum_neg] at he
  linarith

private def canonical {W : Type} (x : W → ℝ) (f : Face W) : Prop :=
  x f.1 < x f.2.1 ∧ x f.1 < x f.2.2 ∧ x f.2.1 ≠ x f.2.2

private noncomputable def turnUp {W : Type} (x : W → ℝ) (f : Face W) : Bool :=
  decide (x f.2.1 < x f.2.2)

private noncomputable def mid {W : Type} (x : W → ℝ) (f : Face W) : W :=
  if turnUp x f then f.2.1 else f.2.2

private noncomputable def last {W : Type} (x : W → ℝ) (f : Face W) : W :=
  if turnUp x f then f.2.2 else f.2.1

private theorem boundary_sum {W : Type} {l m r : W} {fs : List (Face W)}
    (hb : balanced (ledger l m r fs)) (g : W → W → ℝ) (hg : ∀ i j, g i j = -g j i) :
    ∑ t : Fin fs.length, (g (fs.get t).1 (fs.get t).2.1 + g (fs.get t).2.1 (fs.get t).2.2 +
      g (fs.get t).2.2 (fs.get t).1) = g l r + g r m + g m l := by
  let val (f : Face W) := g f.1 f.2.1 + g f.2.1 f.2.2 + g f.2.2 f.1
  have flat (L : List (Face W)) : ((L.flatMap darts).map (Function.uncurry g)).sum =
      (L.map val).sum := by
    induction L with
    | nil => rfl
    | cons f L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp [val, darts, add_assoc, Function.uncurry]
  have coe : (fs.map val).sum = ∑ t : Fin fs.length, val (fs.get t) := by
    rw [← List.sum_ofFn, show (fun t => val (fs.get t)) = val ∘ fs.get from rfl,
      ← List.map_ofFn, List.ofFn_get]
  have h := balanced_zero hb g hg
  rw [ledger, List.map_append, List.sum_append, flat, coe] at h
  change ∑ t, val (fs.get t) = _
  simp only [darts, List.map_cons, Function.uncurry_apply_pair, List.map_nil, List.sum_cons,
    List.sum_nil] at h
  linarith [hg l m, hg m r, hg r l]

private noncomputable def toSheet {W : Type} (l m r : W) (x : W → ℝ) (fs : List (Face W))
    (ho : ∀ t ∈ fs, canonical x t) (hb : balanced (ledger l m r fs)) :
    Sheet W (Fin fs.length) where
  x := x
  l := l
  m := m
  r := r
  a t := (fs.get t).1
  b t := mid x (fs.get t)
  c t := last x (fs.get t)
  pos t := turnUp x (fs.get t)
  ordered t := by
    obtain ⟨ha, hb', hc⟩ := ho _ (fs.get_mem t)
    rcases hc.lt_or_gt with h | h
    · simp only [mid, last, turnUp, decide_eq_true_eq, ite_eq_left h]
      exact ⟨ha, h⟩
    · simp only [mid, last, turnUp, decide_eq_true_eq, ite_eq_right h.not_gt]
      exact ⟨hb', h⟩
  boundary g hg := by
    rw [← boundary_sum hb g hg]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : turnUp x (fs.get t) = true
    · simp only [mid, last, ite_eq_left h, one_mul]
    · simp only [mid, last, ite_eq_right h, neg_one_mul]
      generalize fs.get t = f
      linarith [hg f.1 f.2.1, hg f.2.1 f.2.2, hg f.2.2 f.1]

private def listed {k : ℕ} (p : Fin k → XY) (T : SimpleGraph (Fin k)) (f : Face (Fin k)) :=
  EmptyTri p T f.1 f.2.1 f.2.2 ∧ canonical (fun i => (p i).1) f

private theorem dart_spec {k : ℕ} {p : Fin k → XY} {T : SimpleGraph (Fin k)}
    {f : Face (Fin k)} (hf : listed p T f) {i j : Fin k} (he : (i, j) ∈ darts f) :
    ∃ u, EmptyTri p T i j u ∧ (f = (i, j, u) ∨ f = (j, u, i) ∨ f = (u, i, j)) := by
  rcases f with ⟨a, b, c⟩
  simp only [darts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, hf.1, Or.inl rfl⟩
  · exact ⟨_, hf.1.cyclic, Or.inr (Or.inr rfl)⟩
  · exact ⟨_, hf.1.cyclic.cyclic, Or.inr (Or.inl rfl)⟩

private theorem face_unique {I : FlipDistancePointSetTriangulationInstance}
    {T : SimpleGraph (Fin I.1)} (hg : GeneralPosition (point (pointSet I)))
    (hT : IsTriangulation I T) {f g : Face (Fin I.1)} (hf : listed (point (pointSet I)) T f)
    (hg' : listed (point (pointSet I)) T g) {i j : Fin I.1}
    (he : (i, j) ∈ darts f) (he' : (i, j) ∈ darts g) : f = g := by
  obtain ⟨u, hu, h₁⟩ := dart_spec hf he
  obtain ⟨v, hv, h₂⟩ := dart_spec hg' he'
  obtain rfl := EmptyTri.unique_left hg hT.prop hu hv
  have h₃ := hf.2
  have h₄ := hg'.2
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    simp only [canonical] at h₃ h₄ <;> first | rfl | linarith

private theorem listed_dart {k : ℕ} {p : Fin k → XY} {T : SimpleGraph (Fin k)}
    (hx : Function.Injective fun i => (p i).1) {i j u : Fin k} (h : EmptyTri p T i j u) :
    ∃ f, listed p T f ∧ (i, j) ∈ darts f := by
  obtain ⟨hij, hju, hiu⟩ := h.distinct
  have e₁ : (p i).1 ≠ (p j).1 := hx.ne hij
  have e₂ : (p j).1 ≠ (p u).1 := hx.ne hju
  have e₃ : (p i).1 ≠ (p u).1 := hx.ne hiu
  rcases e₁.lt_or_gt with h₁ | h₁
  · rcases e₃.lt_or_gt with h₂ | h₂
    · exact ⟨(i, j, u), ⟨h, h₁, h₂, e₂⟩, by simp [darts]⟩
    · exact ⟨(u, i, j), ⟨h.cyclic.cyclic, h₂, h₂.trans h₁, e₁⟩, by simp [darts]⟩
  · rcases e₂.lt_or_gt with h₂ | h₂
    · exact ⟨(j, u, i), ⟨h.cyclic, h₂, h₁, e₃.symm⟩, by simp [darts]⟩
    · exact ⟨(u, i, j), ⟨h.cyclic.cyclic, h₂.trans h₁, h₂, e₁⟩, by simp [darts]⟩

private theorem outer_mem {W : Type} {l m r i j : W} :
    (i, j) ∈ darts (l, m, r) ↔ outside l m r i j := by simp [darts, outside]

private theorem num_darts {W : Type} (l m r : W) (fs : List (Face W)) :
    (ledger l m r fs).length = 3 * fs.length + 3 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [ledger, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have : (darts f).length = 3 := rfl
    omega

private theorem of_triangulation {G : SimpleGraph (Fin n)}
    {coords : List ((ℕ × ℕ) × (ℕ × ℕ))} (hp : Framed G (point (n + 3, [], coords)))
    (hg : GeneralPosition (point (n + 3, [], coords))) {T : SimpleGraph (Fin (n + 3))}
    (hT : IsTriangulation (n + 3, coords, [], [], 0) T) :
    ∃ fs : List (Face (Fin (n + 3))),
      (∀ f ∈ fs, listed (point (n + 3, [], coords)) T f) ∧
      balanced (ledger (west n) (north n) (east n) fs) ∧ fs.length + 5 ≤ 2 * (n + 3) ∧
      T.Adj (north n) (west n) ∧
      ∀ i j, T.Adj i j → ¬ outside (west n) (north n) (east n) i j →
        (i, j) ∈ fs.flatMap darts := by
  classical
  let I : FlipDistancePointSetTriangulationInstance := (n + 3, coords, [], [], 0)
  let p := point (n + 3, [], coords)
  let fs := (Finset.univ.filter (listed p T)).toList
  have mem (f) : f ∈ fs ↔ listed p T f := by simp [fs]
  let es := ledger (west n) (north n) (east n) fs
  have spec {i j} (h : (i, j) ∈ fs.flatMap darts) :
      T.Adj i j ∧ ¬ outside (west n) (north n) (east n) i j := by
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp h
    obtain ⟨u, hu, _⟩ := dart_spec ((mem _).mp hf) he
    exact ⟨hu.2.1, fun h' => hu.1.not_ge (hp.hull _ _ h' u hu.distinct.2.2.symm
      hu.distinct.2.1.symm).le⟩
  have mk {i j} (h : T.Adj i j) (ho : ¬ outside (west n) (north n) (east n) i j) :
      (i, j) ∈ fs.flatMap darts := by
    obtain ⟨k, he⟩ := exists_emptyTri_left (i := I) hg hT h (occupied_side hp hg h.ne ho)
    obtain ⟨f, hf, hd⟩ := listed_dart hp.inj he
    exact List.mem_flatMap.mpr ⟨f, (mem _).mpr hf, hd⟩
  have adj (i j) : (i, j) ∈ es ↔ T.Adj i j := by
    unfold es ledger
    rw [List.mem_append, outer_mem]
    constructor
    · rintro (h | h)
      · exact (spec h).1
      have hij : i ≠ j := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [west, north, east, Fin.ext_iff]
      by_contra hn
      obtain ⟨a, b, _, hc⟩ := ((isTriangulation_iff (i := I) hg T).mp hT).2 i j hij hn
      obtain ⟨_, _, hia, hib, hja, hjb⟩ := hc.distinct
      have ha := hp.hull i j h a hia.symm hja.symm
      have hb := hp.hull i j h b hib.symm hjb.symm
      rcases hc.2 with h' | h' <;> linarith
    · intro h
      by_cases ho : outside (west n) (north n) (east n) i j
      · exact Or.inr ho
      · exact Or.inl (mk h ho)
  have nd : es.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨a, b, c⟩ h
      obtain ⟨h₁, h₂, h₃⟩ := ((mem _).mp h).1.distinct
      simp [darts, h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₃]
    · have hf : fs.Nodup := Finset.nodup_toList _
      refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ hf
      intro f g hf hg' hne
      apply List.disjoint_left.mpr
      rintro ⟨i, j⟩ he he'
      exact hne (face_unique (I := I) hg hT ((mem _).mp hf) ((mem _).mp hg') he he')
    · simp [darts, west, north, east, Fin.ext_iff]
    · rintro ⟨i, j⟩ hi _ hj rfl
      exact (spec hi).2 (outer_mem.mp hj)
  have hw : T.Adj (west n) (north n) := (adj _ _).mp (List.mem_append.mpr
    (Or.inr (outer_mem.mpr (Or.inl ⟨rfl, rfl⟩))))
  refine ⟨fs, fun f hf => (mem f).mp hf, ⟨nd, ?_⟩, ?_, hw.symm, fun _ _ h ha => mk h ha⟩
  · rintro ⟨i, j⟩ h
    exact (adj _ _).mpr ((adj _ _).mp h).symm
  · have hplan : T.IsPlanar := by
      refine Or.inr ⟨p, hg.1, fun _ _ h => hg.1.ne h.ne, ?_⟩
      intro i j k l hij hkl hne
      apply hT.prop hij hkl
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hne (Set.pair_comm _ _)
    let d (j : Fin es.length) : T.Dart := ⟨es.get j, (adj _ _).mp (es.get_mem j)⟩
    have hi : Function.Injective d := fun _ _ h =>
      List.nodup_iff_injective_get.mp nd (congrArg SimpleGraph.Dart.toProd h)
    have hc := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin, T.dart_card_eq_sum_degrees] at hc
    have hs := hc.trans (SimpleGraph.IsPlanar.degree_sum_bounds T hplan
      (by rw [Fintype.card_fin]; omega)).1
    unfold es at hs
    rw [num_darts, Fintype.card_fin] at hs
    omega

private structure Record (G : SimpleGraph (Fin n)) (x : Fin (n + 3) → ℝ)
    (r : Fin (n + 3) → ℕ) (fs : List (Face (Fin (n + 3)))) : Prop where
  distinct : Function.Injective x
  lm : x (west n) < x (north n)
  mr : x (north n) < x (east n)
  canon : ∀ f ∈ fs, canonical x f
  balanced : balanced (ledger (west n) (north n) (east n) fs)
  size : fs.length + 5 ≤ 2 * (n + 3)
  centers : ∀ v, v ≠ west n → v ≠ east n → ∃ t ∈ fs, mid x t = v
  reach : ∀ v, v ≠ west n → v ≠ north n → v ≠ east n →
    ∃ t ∈ fs, (t.1 = v ∨ last x t = v) ∧ r (mid x t) < r v
  edges : ∀ i j, G.Adj i j → (old i, old j) ∈ fs.flatMap darts

private theorem Record.planar {G : SimpleGraph (Fin n)} {x r fs} (h : Record G x r fs) :
    G.IsPlanar := by
  let s := toSheet _ _ _ x fs h.canon h.balanced
  obtain ⟨y, hy⟩ := s.realize (by simpa using h.size) (by
    intro v hl hr
    obtain ⟨t, ht, he⟩ := h.centers v hl hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨i, he⟩) r (by
    intro v hl hm hr
    obtain ⟨t, ht, he⟩ := h.reach v hl hm hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨i, he⟩)
  obtain ⟨z, hg, hz⟩ := s.in_general_position h.distinct y hy
  refine s.planar h.distinct h.lm h.mr old (Fin.castAddEmb 3).injective ?_ z hg hz
  intro i j hij hx
  change x (old i) < x (old j) at hx
  obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp (h.edges i j hij)
  obtain ⟨u, rfl⟩ := List.mem_iff_get.mp ht
  refine ⟨u, ?_⟩
  simp only [Sheet.lowerSide, s, toSheet]
  have hc := h.canon _ (fs.get_mem u)
  generalize fs.get u = f at he hc ⊢
  obtain ⟨a, b, c⟩ := f
  simp only [darts, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  simp only [canonical] at hc
  rcases he with ⟨ha, hb⟩ | ⟨hb, hc'⟩ | ⟨hc', ha⟩
  · subst a b
    rcases hc.2.2.lt_or_gt with h₁ | h₁
    · simp [mid, last, turnUp, h₁]
    · simp [last, turnUp, h₁.not_gt]
  · subst b c; simp [mid, last, turnUp, hx]
  · subst c a; exact (lt_asymm hx hc.2.1).elim

private theorem x_rank (x : V → ℝ) : ∃ X : V → ℕ,
    (∀ v, X v ≤ Fintype.card V) ∧ ∀ v w, (X v : ℝ) < X w ↔ x v < x w := by
  classical
  let T (v : V) := Finset.univ.filter fun i => x i < x v
  refine ⟨fun v => (T v).card, fun v => Finset.card_le_univ _, fun v w => ?_⟩
  simp only [Nat.cast_lt]
  have sub (a b : V) (hab : x a ≤ x b) : T a ⊆ T b := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2.trans_le hab)⟩
  constructor
  · exact fun h => lt_of_not_ge fun hn => h.not_ge (Finset.card_le_card (sub w v hn))
  · intro h
    exact Finset.card_lt_card ⟨sub v w h.le, fun he =>
      lt_irrefl (x v) (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2⟩

private theorem Record.relabel {G : SimpleGraph (Fin n)} {x r fs} (h : Record G x r fs)
    (x' : Fin (n + 3) → ℝ) (he : ∀ i j, x' i < x' j ↔ x i < x j) : Record G x' r fs := by
  have eq (a b) : x' a = x' b ↔ x a = x b := by
    simp only [le_antisymm_iff, ← not_lt, he]
  have ht : turnUp x' = turnUp x := by funext f; simp [turnUp, he]
  have hm : mid x' = mid x := by funext f; simp [mid, ht]
  have hl : last x' = last x := by funext f; simp [last, ht]
  refine ⟨fun i j hij => h.distinct ((eq _ _).mp hij), (he _ _).mpr h.lm, (he _ _).mpr h.mr,
    ?_, h.balanced, h.size, ?_, ?_, h.edges⟩
  · simpa only [canonical, he, ne_eq, eq] using h.canon
  · rw [hm]; exact h.centers
  · rw [hm, hl]; exact h.reach

private theorem planar_iff_record (G : SimpleGraph (Fin n)) (hi : ∀ i, ∃ j, G.Adj i j) :
    G.IsPlanar ↔ ∃ (X r : Fin (n + 3) → ℕ) (fs : List (Face (Fin (n + 3)))),
      (∀ v, X v ≤ n + 3) ∧ (∀ v, r v ≤ n + 3) ∧ Record G (fun v => X v) r fs := by
  classical
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, _, hc⟩ => hc.planar⟩
  obtain ⟨coords, hp, hg⟩ := framed_integer h
  obtain ⟨T, hG, hT⟩ := triangulate hp hg
  obtain ⟨fs, hf, hb, hsize, hw, hed⟩ := of_triangulation hp hg hT
  let p := point (n + 3, [], coords)
  let x (v : Fin (n + 3)) := (p v).1
  let y (v : Fin (n + 3)) := Orient p (west n) (east n) v
  have hcan : ∀ f ∈ fs, canonical x f := fun f h => (hf f h).2
  let s := toSheet _ _ _ x fs hcan hb
  have hy (t : Fin fs.length) : 0 < s.oriented y t := by
    have he : s.oriented y t = (x (east n) - x (west n)) *
        Orient p (fs.get t).1 (fs.get t).2.1 (fs.get t).2.2 := by
      simp only [Sheet.oriented, Sheet.bend, s, toSheet, LinearMap.coe_mk, AddHom.coe_mk, mid, last]
      split <;> simp only [x, y, Orient, cross, Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [he]
    exact mul_pos (sub_pos.mpr (hp.lm.trans hp.mr)) (hf _ (fs.get_mem t)).1.1
  have edge (i j : Fin n) (hij : G.Adj i j) : (old i, old j) ∈ fs.flatMap darts := by
    apply hed _ _ (hG (SimpleGraph.map_adj_apply.mpr hij))
    change ¬ outside (west n) (north n) (east n) (old i) (old j)
    simp only [outside, old, west, north, east, Fin.ext_iff, Fin.val_castAdd]
    omega
  have hm := s.centers y hy (orient_self_right _ _ _) (orient_self_mid _ _ _) hp.roof
    hp.lm hp.mr (by
      intro v hl hr
      obtain ⟨u, hu⟩ : ∃ u, (v, u) ∈ fs.flatMap darts := by
        change v ≠ west n at hl
        change v ≠ east n at hr
        rcases cases_frame v with ⟨i, rfl⟩ | rfl | rfl | rfl
        · obtain ⟨j, h⟩ := hi i
          exact ⟨_, edge i j h⟩
        · contradiction
        · exact ⟨_, hed _ _ hw (by simp [outside, west, north, east, Fin.ext_iff])⟩
        · contradiction
      obtain ⟨f, hmem, hd⟩ := List.mem_flatMap.mp hu
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
      refine ⟨i, ?_⟩
      simp only [darts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
      simp only [s, toSheet, mid, last]
      split <;> rcases hd with h | h | h <;> first
        | exact Or.inl h.1.symm | exact Or.inr (Or.inl h.1.symm) | exact Or.inr (Or.inr h.1.symm))
  obtain ⟨r, hr, rh⟩ := s.ranks y hy hm
  have recd : Record G x r fs := by
    refine ⟨hp.inj, hp.lm, hp.mr, hcan, hb, hsize, ?_, ?_, edge⟩
    · intro v hl hv
      obtain ⟨i, he⟩ := hm v hl hv
      exact ⟨_, fs.get_mem i, he⟩
    · intro v hl hn hv
      obtain ⟨i, he⟩ := rh v hl hn hv
      exact ⟨_, fs.get_mem i, he⟩
  obtain ⟨X, hx, hor⟩ := x_rank x
  exact ⟨X, r, fs, by simpa using hx, by simpa using hr, recd.relabel _ hor⟩

end Drawing

/-! ### Polynomial-time operations used by the verifier and the reduction -/

open BitstringEncoding ComplexityTheory ThreeDimensionalMatching
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Instance := ThreeDimensionalMatchingInstance

section Raw

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Checks (P : A → Prop) : Prop :=
  ∃ b : A → Bool, PolyRaw b ∧ ∀ a, b a = true ↔ P a

variable {P Q : A → Prop} {u v : A → ℕ} {xs : A → List B}

private theorem Checks.congr (h : Checks P) (he : ∀ a, P a ↔ Q a) : Checks Q := by
  obtain ⟨b, hb, e⟩ := h
  exact ⟨b, hb, fun a => (e a).trans (he a)⟩

private theorem Checks.not (h : Checks P) : Checks fun a => ¬ P a := by
  obtain ⟨b, hb, e⟩ := h
  exact ⟨_, PolyRaw.ite hb (PolyRaw.const false) (PolyRaw.const true), fun a => by
    simp [← e a]⟩

private theorem Checks.and (h : Checks P) (k : Checks Q) : Checks fun a => P a ∧ Q a := by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨c, hc, e'⟩ := k
  exact ⟨_, PolyRaw.boolOp Bool.and hb hc, fun a => by simp [e, e']⟩

private theorem Checks.or (h : Checks P) (k : Checks Q) : Checks fun a => P a ∨ Q a := by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨c, hc, e'⟩ := k
  exact ⟨_, PolyRaw.boolOp Bool.or hb hc, fun a => by simp [e, e']⟩

private theorem Checks.imp (h : Checks P) (k : Checks Q) : Checks fun a => P a → Q a :=
  (h.not.or k).congr fun _ => imp_iff_not_or.symm

private theorem rawIf {f g : A → B} [DecidablePred P] (hp : Checks P)
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => if P a then f a else g a := by
  obtain ⟨b, hb, e⟩ := hp
  exact (PolyRaw.ite hb hf hg).congr fun a => by simp only [e]

private theorem rawDecide [DecidablePred P] (hp : Checks P) : PolyRaw fun a => decide (P a) := by
  obtain ⟨b, hb, e⟩ := hp
  exact hb.congr fun a => Bool.eq_iff_iff.mpr ((e a).trans decide_eq_true_iff.symm)

private theorem checkEq (hu : PolyRaw u) (hv : PolyRaw v) : Checks fun a => u a = v a :=
  ⟨_, (hu.pair hv).comp PolyRaw.natEq, fun _ => decide_eq_true_iff⟩

private theorem checkLt (hu : PolyRaw u) (hv : PolyRaw v) : Checks fun a => u a < v a :=
  ⟨_, (hu.pair hv).comp PolyRaw.natLt, fun _ => decide_eq_true_iff⟩

private theorem checkLe (hu : PolyRaw u) (hv : PolyRaw v) : Checks fun a => u a ≤ v a :=
  (checkLt hv hu).not.congr fun _ => not_lt

omit [BitstringEncoding B] [BitstringEncoding C] in
private theorem checkPair {f g : A → B × C}
    (h : Checks fun a => (f a).1 = (g a).1) (k : Checks fun a => (f a).2 = (g a).2) :
    Checks fun a => f a = g a :=
  (h.and k).congr fun _ => Prod.ext_iff.symm

private theorem rawFilter {f : A → B → Bool} (hl : PolyRaw xs)
    (hp : PolyRaw fun p : A × B => f p.1 p.2) :
    PolyRaw fun a => (xs a).filter (f a) := by
  refine (hl.listFlatMap (f := fun a b => if f a b then [b] else [])
    (hp.ite (.singleton .snd) .nil)).congr fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b l ih => by_cases h : f a b = true <;> simp [ih, h]

private theorem checkAny {R : A → B → Prop} (hl : PolyRaw xs)
    (h : Checks fun p : A × B => R p.1 p.2) : Checks fun a => ∃ b ∈ xs a, R a b := by
  obtain ⟨c, hc, e⟩ := h
  have hf := rawFilter (f := fun a b => c (a, b)) hl hc
  exact (checkLt (.const 0) (hf.comp .length)).congr fun a => by
    simp only [List.length_filter_pos_iff, e]

private theorem checkAll {R : A → B → Prop} (hl : PolyRaw xs)
    (h : Checks fun p : A × B => R p.1 p.2) : Checks fun a => ∀ b ∈ xs a, R a b :=
  (checkAny (R := fun a b => ¬R a b) hl h.not).not.congr fun _ => by simp

private theorem checkMem {f : A → B} (hl : PolyRaw xs)
    (he : Checks fun p : A × B => f p.1 = p.2) : Checks fun a => f a ∈ xs a :=
  (checkAny (R := fun a b => f a = b) hl he).congr fun _ => by simp

private theorem checkNodup (hl : PolyRaw xs)
    (he : Checks fun p : (A × (B × ℕ)) × (B × ℕ) => p.1.2.1 = p.2.1) :
    Checks fun a => (xs a).Nodup := by
  have hz := hl.comp PolyRaw.zipIdx
  have e := checkEq (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))
    (PolyRaw.snd.comp PolyRaw.snd) (A := (A × (B × ℕ)) × (B × ℕ))
  refine (checkAll (R := fun a p => ∀ q ∈ (xs a).zipIdx, p.1 = q.1 → p.2 = q.2) hz
    (checkAll (R := fun (p : A × (B × ℕ)) (q : B × ℕ) => p.2.1 = q.1 → p.2.2 = q.2)
      (PolyRaw.fst.comp hz)
      (he.imp e))).congr fun a => ?_
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j hij
    apply Fin.ext
    exact h ((xs a).get i, i.val) (List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem i.isLt)) ((xs a).get j, j.val)
        (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.isLt)) hij
  · rintro hi ⟨b, i⟩ hb ⟨c, j⟩ hc h
    obtain ⟨hi', hi₁⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hb)
    obtain ⟨hj', hj₁⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hc)
    have eq : (xs a).get ⟨i, hi'⟩ = (xs a).get ⟨j, hj'⟩ := hi₁.trans (h.trans hj₁.symm)
    exact congrArg Fin.val (hi eq)

private theorem rawGet (d : B) (hl : PolyRaw xs) (hu : PolyRaw u) :
    PolyRaw fun a => (xs a).getD (u a) d := by
  have h := PolyRaw.foldl (PolyRaw.snd (α := B) (β := B)) Polynomial.X (by
    intro c l
    rw [Polynomial.eval_X]
    induction l generalizing c with
    | nil => simp [PolyRaw.encode_pair, length_delimit]; omega
    | cons b l ih =>
      specialize ih b
      simp only [List.foldl_cons, PolyRaw.encode_pair, PolyRaw.encode_cons, List.length_append,
        length_delimit] at ih ⊢
      omega)
  refine (((PolyRaw.const d).pair ((hl.pair hu).comp PolyRaw.dropTakeOne)).comp h).congr
    fun a => ?_
  rw [List.getD_eq_getElem?_getD, List.take_one, List.head?_drop]
  cases (xs a)[u a]? <;> rfl

private theorem rawFst {f : A → B × C} (hf : PolyRaw f) : PolyRaw fun a => (f a).1 := hf.comp .fst
private theorem rawSnd {f : A → B × C} (hf : PolyRaw f) : PolyRaw fun a => (f a).2 := hf.comp .snd
private theorem rawLen (hl : PolyRaw xs) : PolyRaw fun a => (xs a).length := hl.comp .length
private theorem rawRange (hl : PolyRaw xs) : PolyRaw fun a => List.range (xs a).length :=
  hl.comp .rangeLength
private theorem rawZip (hl : PolyRaw xs) : PolyRaw fun a => (xs a).zipIdx := hl.comp .zipIdx

omit [BitstringEncoding B] in
private theorem checkNe {f g : A → B} (h : Checks fun a => f a = g a) :
    Checks fun a => f a ≠ g a := h.not

private theorem rawDarts {f : A → Triple} (h : PolyRaw f) : PolyRaw fun a => darts (f a) :=
  .cons (.pair (rawFst h) (rawFst (rawSnd h)))
    (.cons (rawSnd h) (.singleton (.pair (rawSnd (rawSnd h)) (rawFst h))))

private theorem rawDartList {fs : A → List Triple} (h : PolyRaw fs) :
    PolyRaw fun a => (fs a).flatMap darts := h.listFlatMap (f := fun _ => darts) (rawDarts .snd)

private theorem rawLedger {l m r : A → ℕ} {fs : A → List Triple} (hl : PolyRaw l) (hm : PolyRaw m)
    (hr : PolyRaw r) (hf : PolyRaw fs) : PolyRaw fun a => ledger (l a) (m a) (r a) (fs a) :=
  (rawDartList hf).append (rawDarts (hl.pair (hm.pair hr)))

end Raw

-- Each rule either discharges an input or removes a single operation or bounded quantifier.
local macro "raw_check" : tactic => `(tactic|
  with_reducible repeat' first
    | assumption
    | exact PolyRaw.id
    | apply PolyRaw.const
    | apply Checks.and
    | apply Checks.or
    | apply checkAll
    | apply checkAny
    | apply checkNodup
    | apply checkMem
    | apply checkEq
    | apply checkLt
    | apply checkLe
    | apply checkPair
    | apply checkNe
    | apply Checks.not
    | apply Checks.imp
    | apply rawFst
    | apply rawSnd
    | apply PolyRaw.pair
    | apply rawGet
    | apply rawLen
    | apply rawRange
    | apply rawZip
    | apply rawLedger
    | apply rawDartList
    | apply PolyRaw.natAdd
    | apply PolyRaw.natMul
    | apply PolyRaw.natSub
    | apply PolyRaw.natDiv
    | apply rawIf
    | apply rawDecide
    | apply rawFilter
    | apply PolyRaw.append
    | apply PolyRaw.cons
    | apply PolyRaw.listMap
    | apply PolyRaw.listFlatMap)

private abbrev Layout := List ℕ × List ℕ × List Triple

private def rel (I : Instance) (i j : ℕ) : Prop :=
  ∃ t ∈ I.2.zipIdx, i = 3 * I.1 + t.2 ∧
    (j = t.1.1 ∨ j = I.1 + t.1.2.1 ∨ j = 2 * I.1 + t.1.2.2)

private def linked (I : Instance) (i j : ℕ) : Prop := i ≠ j ∧ (rel I i j ∨ rel I j i)

private def validFaces (n : ℕ) (X R : List ℕ) (fs : List Triple) : Prop :=
  let x := fun i => X.getD i 0
  let b := fun t : Triple => if x t.2.1 < x t.2.2 then t.2.1 else t.2.2
  let c := fun t : Triple => if x t.2.1 < x t.2.2 then t.2.2 else t.2.1
  X.length = n + 3 ∧
  (∀ i ∈ List.range X.length, ∀ j ∈ List.range X.length, x i = x j → i = j) ∧
  x n < x (n + 1) ∧ x (n + 1) < x (n + 2) ∧
  (∀ t ∈ fs, t.1 < n + 3 ∧ t.2.1 < n + 3 ∧ t.2.2 < n + 3 ∧
    x t.1 < x t.2.1 ∧ x t.1 < x t.2.2 ∧ x t.2.1 ≠ x t.2.2) ∧
  balanced (ledger n (n + 1) (n + 2) fs) ∧ fs.length + 5 ≤ 2 * (n + 3) ∧
  (∀ v ∈ List.range X.length, v ≠ n → v ≠ n + 2 → ∃ t ∈ fs, b t = v) ∧
  ∀ v ∈ List.range X.length, v ≠ n → v ≠ n + 1 → v ≠ n + 2 →
    ∃ t ∈ fs, (t.1 = v ∨ c t = v) ∧ R.getD (b t) 0 < R.getD v 0

private def layoutOK (I : Instance) (L : Layout) : Prop :=
  let N := 3 * I.1 + I.2.length
  validFaces N L.1 L.2.1 L.2.2 ∧ ∀ i ∈ List.range L.1.length, i < N →
    ∀ j ∈ List.range L.1.length, j < N → linked I i j → (i, j) ∈ L.2.2.flatMap darts

private theorem rel_iff (I : Instance) (i j : ℕ) :
    rel I i j ↔ ∃ k < I.2.length, i = 3 * I.1 + k ∧
      (j = (I.2.getD k (0, 0, 0)).1 ∨ j = I.1 + (I.2.getD k (0, 0, 0)).2.1 ∨
        j = 2 * I.1 + (I.2.getD k (0, 0, 0)).2.2) := by
  constructor
  · rintro ⟨⟨t, k⟩, ht, hk, he⟩
    have e : I.2[k]? = some t := List.mem_zipIdx_iff_getElem?.mp ht
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact ⟨k, hlt, hk, by simpa only [List.getD_eq_getElem?_getD, e, Option.getD_some] using he⟩
  · rintro ⟨k, hk, h, he⟩
    exact ⟨(I.2[k], k), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk), h,
      by simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        using he⟩

private theorem linked_iff (I : Instance) (i j : Fin (3 * I.1 + I.2.length)) :
    linked I i j ↔ (incidenceGraph I).Adj i j := by
  simp only [linked, incidenceGraph, SimpleGraph.fromRel_adj, rel_iff, ne_eq, Fin.ext_iff]

set_option maxHeartbeats 2000000 in
-- The nested scans generate a separate polynomial-time proof for each projection.
private theorem checksFaces : Checks fun a : ℕ × Layout =>
    validFaces a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  unfold validFaces balanced
  simp only [Prod.swap]
  raw_check

set_option maxHeartbeats 2000000 in
-- The nested scans generate a separate polynomial-time proof for each projection.
private theorem checksLayout : Checks fun a : Instance × Layout => layoutOK a.1 a.2 := by
  unfold layoutOK
  apply Checks.and
  · obtain ⟨b, hb, e⟩ := checksFaces
    refine ⟨_, PolyRaw.comp (f := fun a : Instance × Layout =>
      (3 * a.1.1 + a.1.2.length, a.2)) ?_ hb, fun a => e _⟩
    raw_check
  · unfold linked rel
    raw_check

private def codes {m : ℕ} (t : Face (Fin m)) : Triple := (t.1.val, t.2.1.val, t.2.2.val)
private def ends {m : ℕ} (e : Fin m × Fin m) : ℕ × ℕ := (e.1.val, e.2.val)

private theorem ends_inj {m : ℕ} : Function.Injective (ends (m := m)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem map_darts {m : ℕ} (fs : List (Face (Fin m))) :
    (fs.map codes).flatMap darts = (fs.flatMap darts).map ends := by
  rw [List.flatMap_map, List.map_flatMap]
  rfl

private theorem map_balanced {n : ℕ} (fs : List (Face (Fin (n + 3)))) :
    balanced (ledger n (n + 1) (n + 2) (fs.map codes)) ↔
      balanced (ledger (west n) (north n) (east n) fs) := by
  let es := ledger (west n) (north n) (east n) fs
  have he : ledger n (n + 1) (n + 2) (fs.map codes) = es.map ends := by
    unfold es ledger
    rw [List.map_append, map_darts]
    rfl
  rw [he, balanced, balanced, List.nodup_map_iff ends_inj]
  apply and_congr_right
  intro _
  constructor
  · intro h e hmem
    obtain ⟨a, ha, ha'⟩ := List.mem_map.mp (h _ (List.mem_map_of_mem hmem))
    exact (show a = e.swap from ends_inj ha') ▸ ha
  · intro h e hmem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
    exact List.mem_map.mpr ⟨a.swap, h _ ha, rfl⟩

private theorem lift_faces {m : ℕ} (ts : List Triple)
    (hb : ∀ t ∈ ts, t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m) :
    ∃ fs : List (Face (Fin m)), fs.map codes = ts := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    obtain ⟨ha, hc, hd⟩ := hb t (by simp)
    obtain ⟨fs, he⟩ := ih fun u hu => hb u (List.mem_cons_of_mem t hu)
    exact ⟨(⟨t.1, ha⟩, ⟨t.2.1, hc⟩, ⟨t.2.2, hd⟩) :: fs, by rw [List.map_cons, he]; rfl⟩

private abbrev vertices (I : Instance) := 3 * I.1 + I.2.length

private theorem layout_bridge (I : Instance) (X R : List ℕ)
    (fs : List (Face (Fin (vertices I + 3)))) (hlen : X.length = vertices I + 3) :
    layoutOK I (X, R, fs.map codes) ↔ Record (incidenceGraph I)
      (fun v => X.getD v.val 0) (fun v => R.getD v.val 0) fs := by
  let x (i : ℕ) := X.getD i 0
  let x' (v : Fin (vertices I + 3)) := (x v.val : ℝ)
  let b (t : Triple) := if x t.2.1 < x t.2.2 then t.2.1 else t.2.2
  let c (t : Triple) := if x t.2.1 < x t.2.2 then t.2.2 else t.2.1
  have hmid (t : Face (Fin (vertices I + 3))) : b (codes t) = (mid x' t).val := by
    simp [mid, b, turnUp, x', codes, apply_ite Fin.val]
  have hlast (t : Face (Fin (vertices I + 3))) : c (codes t) = (last x' t).val := by
    simp [last, c, turnUp, x', codes, apply_ite Fin.val]
  have canon (t : Face (Fin (vertices I + 3))) :
      (x (codes t).1 < x (codes t).2.1 ∧ x (codes t).1 < x (codes t).2.2 ∧
        x (codes t).2.1 ≠ x (codes t).2.2) ↔ canonical x' t := by
    simp [canonical, x', codes]
  have edge (i j : Fin (vertices I)) : (i.val, j.val) ∈ (fs.map codes).flatMap darts ↔
      (old i, old j) ∈ fs.flatMap darts := by
    rw [map_darts]
    exact List.mem_map_of_injective (f := ends) (a := (old i, old j)) ends_inj
  have bound (i : Fin (vertices I + 3)) : i.val ∈ List.range X.length :=
    List.mem_range.mpr (hlen.symm ▸ i.isLt)
  constructor
  · rintro ⟨⟨_, hinj, hl, hr, hf, hb, hs, hm, ht⟩, he⟩
    refine ⟨?_, Nat.cast_lt.mpr hl, Nat.cast_lt.mpr hr, ?_, (map_balanced _).mp hb,
      by simpa only [List.length_map] using hs, ?_, ?_, ?_⟩
    · intro i j h
      exact Fin.ext (hinj _ (bound i) _ (bound j) (Nat.cast_injective (R := ℝ) h))
    · intro f h
      exact (canon f).mp (hf _ (List.mem_map_of_mem h)).2.2.2
    · intro v hv hv'
      obtain ⟨t, hmem, h⟩ := hm _ (bound v) (fun h => hv (Fin.ext h)) (fun h => hv' (Fin.ext h))
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hmem
      exact ⟨f, hf', Fin.ext ((hmid f).symm.trans h)⟩
    · intro v h₁ h₂ h₃
      obtain ⟨t, hmem, h, hh⟩ := ht _ (bound v) (fun h => h₁ (Fin.ext h))
        (fun h => h₂ (Fin.ext h)) (fun h => h₃ (Fin.ext h))
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hmem
      refine ⟨f, hf', h.imp Fin.ext (fun e => Fin.ext ((hlast f).symm.trans e)), ?_⟩
      change R.getD (b (codes f)) 0 < R.getD v.val 0 at hh
      rw [hmid] at hh
      exact hh
    · intro i j h
      exact (edge i j).mp (he i.val (bound (old i)) i.isLt j.val (bound (old j)) j.isLt
        ((linked_iff I i j).mpr h))
  · intro h
    refine ⟨⟨hlen, ?_, Nat.cast_lt.mp h.lm, Nat.cast_lt.mp h.mr, ?_,
      (map_balanced _).mpr h.balanced, by rw [List.length_map]; exact h.size, ?_, ?_⟩, ?_⟩
    · intro i hi j hj hij
      rw [List.mem_range, hlen] at hi hj
      exact congrArg Fin.val (h.distinct (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (congrArg Nat.cast hij))
    · rintro t hmem
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
      exact ⟨f.1.isLt, f.2.1.isLt, f.2.2.isLt, (canon f).mpr (h.canon f hf)⟩
    · intro v hv h₁ h₂
      rw [List.mem_range, hlen] at hv
      obtain ⟨t, ht, he⟩ := h.centers ⟨v, hv⟩ (fun e => h₁ (congrArg Fin.val e))
        (fun e => h₂ (congrArg Fin.val e))
      exact ⟨_, List.mem_map_of_mem ht, (hmid t).trans (congrArg Fin.val he)⟩
    · intro v hv h₁ h₂ h₃
      rw [List.mem_range, hlen] at hv
      obtain ⟨t, ht, he, hr⟩ := h.reach ⟨v, hv⟩ (fun e => h₁ (congrArg Fin.val e))
        (fun e => h₂ (congrArg Fin.val e)) (fun e => h₃ (congrArg Fin.val e))
      refine ⟨_, List.mem_map_of_mem ht, he.imp (congrArg Fin.val)
        (fun e => (hlast t).trans (congrArg Fin.val e)), ?_⟩
      change R.getD (b (codes t)) 0 < R.getD v 0
      rw [hmid]
      exact hr
    · intro i _ hi j _ hj e
      exact (edge ⟨i, hi⟩ ⟨j, hj⟩).mpr (h.edges _ _ ((linked_iff I _ _).mp e))

private def chosen (I : Instance) (M : List Triple) : List Triple :=
  I.2.filter fun t => decide (t ∈ M)

private def axis (L : List Triple) (q : Triple → ℕ) : Prop :=
  ∀ i ∈ List.range L.length, ∃ t ∈ L, q t = i ∧ ∀ u ∈ L, q u = i → u = t

private def choiceOK (I : Instance) (M : List Triple) : Prop :=
  let L := chosen I M
  (∀ t ∈ I.2, t.1 < I.1 ∧ t.2.1 < I.1 ∧ t.2.2 < I.1) ∧ I.2.Nodup ∧
  L.length = I.1 ∧ axis L Prod.fst ∧ axis L (·.2.1) ∧ axis L (·.2.2)

private theorem axis_iff {L : List Triple} {k : ℕ} (q : Triple → ℕ) (hl : L.length = k) :
    axis L q ↔ ∀ i < k, ∃! t ∈ L, q t = i := by
  simp only [axis, List.mem_range, hl, ExistsUnique, and_imp, and_assoc]

private theorem choice_sound {I : Instance} {M : List Triple} (hm : choiceOK I M) :
    ThreeDimensionalMatching.WellFormed I ∧ I.2.Nodup ∧ ThreeDimensionalMatchingFeasible I := by
  obtain ⟨hw, hn, hc, ha, hb, hd⟩ := hm
  exact ⟨hw, hn, chosen I M, List.filter_sublist, hc, (axis_iff _ hc).mp ha,
    (axis_iff _ hc).mp hb, (axis_iff _ hc).mp hd⟩

private theorem choice_complete {I : Instance} (hw : ThreeDimensionalMatching.WellFormed I)
    (hn : I.2.Nodup) (h : ThreeDimensionalMatchingFeasible I) :
    ∃ M, choiceOK I M ∧ M.Sublist I.2 ∧ M.length = I.1 := by
  obtain ⟨M, hs, hl, ha, hb, hc⟩ := h
  have hmem (t : Triple) : t ∈ chosen I M ↔ t ∈ M := by
    simp only [chosen, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun he => ⟨hs.subset he, he⟩⟩
  have hp : (chosen I M).Perm M :=
    (List.perm_ext_iff_of_nodup (hn.filter _) (hn.sublist hs)).mpr hmem
  have he : M.Sublist (chosen I M) := by
    have ht := hs.filter (fun t => decide (t ∈ M))
    rw [List.filter_eq_self.mpr (by simp)] at ht
    exact ht
  refine ⟨M, ?_, hs, hl⟩
  unfold choiceOK
  rw [← he.eq_of_length hp.length_eq.symm]
  exact ⟨hw, hn, hl, (axis_iff _ hl).mpr ha, (axis_iff _ hl).mpr hb, (axis_iff _ hl).mpr hc⟩

private theorem incident (I : Instance) (hw : ThreeDimensionalMatching.WellFormed I)
    (hm : ThreeDimensionalMatchingFeasible I) (i : Fin (vertices I)) :
    ∃ j, (incidenceGraph I).Adj i j := by
  obtain ⟨M, hs, _, ha, hb, hc⟩ := hm
  have use (t : Triple) (ht : t ∈ M)
      (he : i.val = t.1 ∨ i.val = I.1 + t.2.1 ∨ i.val = 2 * I.1 + t.2.2)
      (hi : i.val < 3 * I.1) : ∃ j, (incidenceGraph I).Adj i j := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hs.subset ht)
    let j : Fin (vertices I) := ⟨3 * I.1 + k, by unfold vertices; omega⟩
    refine ⟨j, (linked_iff I i j).mp ⟨by dsimp [j]; omega, Or.inr ?_⟩⟩
    exact ⟨(I.2[k], k), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk), rfl, he⟩
  by_cases hi : i.val < 3 * I.1
  · by_cases h₁ : i.val < I.1
    · obtain ⟨t, ⟨ht, he⟩, _⟩ := ha _ h₁
      exact use t ht (Or.inl he.symm) hi
    by_cases h₂ : i.val < 2 * I.1
    · obtain ⟨t, ⟨ht, he⟩, _⟩ := hb (i.val - I.1) (by omega)
      exact use t ht (Or.inr (Or.inl (by omega))) hi
    obtain ⟨t, ⟨ht, he⟩, _⟩ := hc (i.val - 2 * I.1) (by omega)
    exact use t ht (Or.inr (Or.inr (by omega))) hi
  · let k := i.val - 3 * I.1
    have hk : k < I.2.length := by have := i.isLt; unfold vertices at this; unfold k; omega
    have ht := (hw _ (List.getElem_mem hk)).1
    let j : Fin (vertices I) := ⟨I.2[k].1, by unfold vertices; omega⟩
    refine ⟨j, (linked_iff I i j).mp ⟨by dsimp [j]; omega, Or.inl ?_⟩⟩
    exact ⟨(I.2[k], k), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk),
      by dsimp [k]; omega, Or.inl rfl⟩

private abbrev Cert := List Triple × Layout

private def accepts (I : Instance) (c : Cert) : Prop := choiceOK I c.1 ∧ layoutOK I c.2

private theorem rawChosen {A : Type} [BitstringEncoding A] {i : A → Instance} {m : A → List Triple}
    (hi : PolyRaw i) (hm : PolyRaw m) : PolyRaw fun a => chosen (i a) (m a) := by
  unfold chosen
  raw_check
  exact PolyRaw.fst.comp hm

set_option maxHeartbeats 2000000 in
-- The nested scans generate a separate polynomial-time proof for each projection.
private theorem checksChoice : Checks fun p : Instance × List Triple => choiceOK p.1 p.2 := by
  unfold choiceOK axis
  have h := rawChosen (A := Instance × List Triple) (i := Prod.fst) (m := Prod.snd) .fst .snd
  raw_check
  all_goals first | exact PolyRaw.fst.comp h | exact PolyRaw.fst.comp (PolyRaw.fst.comp h)

private theorem checksAccepts : Checks fun p : Instance × Cert => accepts p.1 p.2 := by
  obtain ⟨b, hb, he⟩ := checksChoice
  obtain ⟨c, hc, hf⟩ := checksLayout
  apply Checks.and
  · exact ⟨_, (PolyRaw.fst.pair (PolyRaw.snd.comp PolyRaw.fst)).comp hb,
      fun a => he (a.1, a.2.1)⟩
  · exact ⟨_, (PolyRaw.fst.pair (PolyRaw.snd.comp PolyRaw.snd)).comp hc,
      fun a => hf (a.1, a.2.2)⟩

private theorem accepts_sound (I : Instance) (c : Cert) (h : accepts I c) :
    WellFormed I ∧ PlanarThreeDimensionalMatchingFeasible I := by
  obtain ⟨M, X, R, fs⟩ := c
  obtain ⟨hc, hf⟩ := h
  obtain ⟨hw, hn, hm⟩ := choice_sound hc
  refine ⟨⟨hw, hn, ?_⟩, hm⟩
  obtain ⟨ts, rfl⟩ := lift_faces (m := vertices I + 3) fs (fun t ht =>
    let a := hf.1.2.2.2.2.1 t ht
    ⟨a.1, a.2.1, a.2.2.1⟩)
  exact ((layout_bridge I X R ts hf.1.1).mp hf).planar

private noncomputable def witnessBound : Polynomial ℕ :=
  let B := Polynomial.C 4 * Polynomial.X + Polynomial.C 3
  Polynomial.C 8 * (Polynomial.C 2 * B * (Polynomial.C 10 * B + Polynomial.C 5) + 1)

private theorem cert_length {k : ℕ} {M : List Triple} {X R : List ℕ} {fs : List Triple}
    (hm : M.length ≤ 4 * k + 3)
    (hb : ∀ t ∈ M, t.1 ≤ 4 * k + 3 ∧ t.2.1 ≤ 4 * k + 3 ∧ t.2.2 ≤ 4 * k + 3)
    (hx : X.length ≤ 4 * k + 3) (hc : ∀ a ∈ X, a ≤ 4 * k + 3)
    (hr : R.length ≤ 4 * k + 3) (hd : ∀ a ∈ R, a ≤ 4 * k + 3)
    (hf : fs.length ≤ 2 * (4 * k + 3))
    (he : ∀ t ∈ fs, t.1 ≤ 4 * k + 3 ∧ t.2.1 ≤ 4 * k + 3 ∧ t.2.2 ≤ 4 * k + 3) :
    (bitEncode (M, X, R, fs)).length ≤ witnessBound.eval k := by
  let B := 4 * k + 3
  let K := 2 * B * (10 * B + 5)
  have nat (a : ℕ) (ha : a ≤ B) : (bitEncode a).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
    exact ha.trans_lt Nat.lt_two_pow_self
  have ns (L : List ℕ) (hl : L.length ≤ B) (hu : ∀ a ∈ L, a ≤ B) :
      (bitEncode L).length ≤ K :=
    (MinimumEquivalentDigraph.length_encode_list_le L B (fun a h => nat a (hu a h))).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have ts (L : List Triple) (hl : L.length ≤ 2 * B)
      (hu : ∀ t ∈ L, t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2 ≤ B) : (bitEncode L).length ≤ K := by
    apply le_trans (MinimumEquivalentDigraph.length_encode_list_le L (5 * B + 2) ?_)
    · exact Nat.mul_le_mul hl (by omega)
    · rintro ⟨a, b, c⟩ ht
      obtain ⟨ha, hb', hc'⟩ := hu _ ht
      have := nat a ha
      have := nat b hb'
      have := nat c hc'
      simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
      omega
  have hM := ts M (by omega) hb
  have hX := ns X hx hc
  have hR := ns R hr hd
  have hF := ts fs hf he
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, witnessBound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  change _ ≤ 8 * (K + 1)
  omega

private theorem accepts_complete (x : List Bool) (I : Instance) (hx : bitDecode x = some I)
    (h : WellFormed I ∧ PlanarThreeDimensionalMatchingFeasible I) :
    ∃ c, accepts I c ∧ (bitEncode c).length ≤ witnessBound.eval x.length := by
  obtain ⟨⟨hw, hn, hp⟩, hm⟩ := h
  obtain ⟨M, hc, hs, hl⟩ := choice_complete hw hn hm
  obtain ⟨X, R, fs, hX, hR, hr⟩ := (planar_iff_record _ (incident I hw hm)).mp hp
  let N := vertices I + 3
  have len : I.2.length ≤ x.length := decoded_snd_list_length_le (a := I.1) (bs := I.2) hx
  have hsize : N ≤ 4 * x.length + 3 := by
    have := hs.length_le
    unfold N vertices
    omega
  refine ⟨(M, List.ofFn X, List.ofFn R, fs.map codes), ⟨hc, ?_⟩, ?_⟩
  · apply (layout_bridge I _ _ fs (by simp [vertices])).mpr
    have eq (f : Fin N → ℕ) (i : Fin N) : (List.ofFn f).getD i.val 0 = f i := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
        Option.getD_some, List.getElem_ofFn]
    simpa only [eq] using hr
  · have bound (g : Fin N → ℕ) (hg : ∀ v, g v ≤ N) :
        ∀ a ∈ List.ofFn g, a ≤ 4 * x.length + 3 := by
      intro a ha
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      exact (hg v).trans hsize
    have hml := hs.length_le
    refine cert_length (by omega) ?_ (by rw [List.length_ofFn]; exact hsize) (bound X hX)
      (by rw [List.length_ofFn]; exact hsize) (bound R hR) ?_ ?_
    · intro t ht
      obtain ⟨ha, hb, hc'⟩ := hw _ (hs.subset ht)
      omega
    · rw [List.length_map]
      have hh : fs.length + 5 ≤ 2 * N := hr.size
      omega
    · intro t ht
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨f.1.isLt.le.trans hsize, f.2.1.isLt.le.trans hsize, f.2.2.isLt.le.trans hsize⟩

private theorem membership : planarThreeDimensionalMatchingDec ∈ NP := by
  obtain ⟨b, hb, he⟩ := checksAccepts
  have hc : PolyCanonical (Instance × Cert) := by
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  have hI : PolyDecodable Instance := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have hC : PolyDecodable Cert := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  let R (x w : List Bool) := (bitDecode (α := Instance × Cert) (delimit x ++ w)).elim false b
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun I => WellFormed I ∧ PlanarThreeDimensionalMatchingFeasible I)
    (check := fun I c => b (I, c)) (R := R) ?_ ?_ hI hC ?_ witnessBound ?_ ?_
  · intro x
    simp only [planarThreeDimensionalMatchingDec]
    cases hx : bitDecode (α := Instance) x <;> simp
  · intro x w I c hx hw
    unfold R
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hx, hw]
  · intro X W hX hW
    exact (polyPack hX hW).comp (PolyRaw.decodeElim hc (polyDecodable_prod hI hC) hb false)
  · exact fun I c h => accepts_sound I c ((he _).mp h)
  · intro x I hx h
    obtain ⟨c, h₁, h₂⟩ := accepts_complete x I hx h
    exact ⟨c, (he _).mpr h₁, h₂⟩

/-! ### The two triangular lattice tiles

Both tiles use the same sites. Slots 0–7 are the north, west, south and east pairs, in
that order. The remaining sites are in lexicographic order. The tables give triples by
site index, covers by triple index and dual weights by site index. All the local identities
below are checked over the given tables.
-/

private def passTile : List Triple :=
  [(21,20,8), (10,9,22), (24,23,11), (13,12,25), (27,26,14), (16,15,28), (30,29,2),
  (30,17,31), (18,17,31), (18,32,3), (33,19,34), (43,29,44), (46,32,47), (50,36,35),
  (37,52,51), (37,52,38), (53,39,38), (53,39,54), (40,39,54), (40,55,54), (40,55,41),
  (56,55,41), (56,42,41), (56,42,57), (43,42,57), (43,58,57), (59,45,44), (46,45,60),
  (62,61,47), (49,48,63), (65,0,51), (53,67,66), (71,58,57), (71,58,72), (59,58,72),
  (59,73,72), (74,61,60), (62,76,75), (77,64,78), (65,80,79), (81,67,66), (68,83,82),
  (84,70,69), (71,86,85), (87,73,72), (87,73,88), (74,73,88), (74,89,88), (90,76,75),
  (94,80,79), (81,96,95), (100,99,85), (100,86,85), (87,86,101), (87,102,101), (103,89,88),
  (103,89,104), (90,105,104), (90,105,91), (106,105,91), (106,92,91), (93,92,107), (93,4,107),
  (94,1,95), (108,96,95), (108,96,109), (97,110,109), (97,110,98), (111,99,98), (100,99,112),
  (100,113,112), (114,102,101), (114,102,115), (103,116,104), (117,105,118), (106,119,118),
  (108,123,122), (111,126,125), (111,126,112), (127,113,112), (127,113,128), (114,129,115),
  (130,129,115), (117,116,131), (133,132,118), (120,119,134), (120,135,121), (136,135,121),
  (137,123,122), (124,139,138), (124,139,125), (140,126,141), (127,126,141), (143,142,128),
  (130,129,144), (130,145,144), (146,145,131), (133,132,147), (149,148,134), (136,5,150),
  (137,151,138), (152,151,138), (140,154,153), (140,154,141), (155,142,141), (155,142,156),
  (143,157,156), (143,157,144), (158,157,144), (158,145,159), (146,145,159), (146,160,147),
  (161,148,162), (149,163,150), (164,5,165), (152,151,166), (152,167,166), (168,167,153),
  (168,154,153), (155,170,169), (155,170,156), (171,157,156), (158,173,159), (174,160,175),
  (161,176,162), (177,163,178), (164,179,165), (181,167,166), (168,183,182), (184,183,169),
  (184,170,169), (171,170,185), (171,186,185), (171,186,172), (187,186,172), (187,173,172),
  (174,173,188), (174,189,188), (190,189,175), (190,176,175), (177,176,191), (177,192,191),
  (193,192,178), (193,179,178), (180,195,194), (181,196,182), (184,199,185), (200,199,185),
  (187,202,188), (203,189,188), (190,189,204), (190,205,191), (193,192,207), (197,196,6),
  (197,211,198), (212,211,198), (212,199,7), (200,213,201), (214,213,201), (214,202,215),
  (203,216,215), (203,216,204), (217,216,204), (217,205,218), (206,219,218), (206,219,207),
  (220,208,221), (209,222,210)]

private def passCover0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 15, 18, 21, 24, 26, 29, 30, 31, 33, 36, 37, 38, 41, 42,
  45, 49, 50, 52, 56, 58, 61, 66, 68, 71, 75, 76, 79, 82, 83, 86, 90, 91, 93, 97, 98, 99, 100,
  108, 110, 116, 118, 120, 123, 124, 125, 126, 129, 132, 135, 144, 145, 149, 151, 152, 154,
  156, 157, 159, 162, 164, 166, 167]

private def passCover1 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 15, 17, 20, 23, 27, 28, 29, 30, 34, 38, 40, 41, 42, 43,
  46, 48, 49, 54, 56, 59, 61, 64, 66, 68, 70, 81, 83, 84, 85, 87, 88, 90, 92, 93, 95, 101,
  102, 111, 112, 113, 114, 119, 121, 122, 127, 128, 134, 137, 139, 141, 143, 144, 146, 153,
  155, 157, 159, 161, 163, 165, 166, 167]

private def passCover2 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 16, 19, 22, 25, 26, 29, 36, 37, 38, 39, 40, 41, 42,
  43, 44, 55, 57, 60, 62, 63, 65, 67, 69, 71, 77, 80, 82, 83, 84, 85, 87, 88, 89, 103, 105,
  107, 109, 111, 112, 113, 115, 117, 126, 129, 131, 134, 136, 138, 140, 142, 144, 145, 154,
  156, 157, 159, 161, 163, 165, 166, 167]

private def passCover3 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 16, 19, 22, 27, 28, 29, 32, 35, 38, 39, 40, 41, 42,
  47, 48, 51, 53, 60, 62, 63, 65, 67, 72, 73, 74, 78, 80, 85, 87, 88, 90, 94, 96, 97, 101,
  102, 104, 106, 112, 113, 122, 123, 126, 127, 128, 130, 133, 140, 142, 144, 147, 148, 150,
  153, 155, 158, 160, 163, 165, 166, 167]

private def passWeight0 : List ℤ :=
  [0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  -1, 1, 0, 1, 0, 0, 0, 0, 2, -2, 1, 1, -2, 1, 1, 0, 0, 0, -1, 0, 0, 0, -2, 0, 1, -2, 1, 1,
  -2, 1, 0, 0, 0, 1, 0, 0, 2, -1, 0, 0, 0, 0, 1, -1, 1, 0, -1, 0, 0, 0, -2, 0, 1, 0, 0, 0, -1,
  0, 0, -1, 1, 1, -1, 0, 0, 2, -2, 1, 2, -2, 0, 1, 0, 0, 0, -1, 0, 1, 0, 1, -2, 0, 2, -1, 0,
  0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 1, -1, -1, 1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 1, -1, 0, 1, 0,
  0, 1, 0, 0, 1, 0, 0, -1, 0, 0, 1, 1, -1, 0, 0, -1, 1, -1, -1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0,
  1, -1, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, -1, 1,
  0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

private def passWeight1 : List ℤ :=
  [0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, -1, 0, 0, 0, 0, -1, 1, -1, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, -1, 0, 1, -1,
  0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  -1, -1, 1, 0, 0, -1, 1, -1, -1, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0, -1,
  0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0,
  -1, 0, 0, 1, 0, 0, 0, -1, 1, 0, 0, 1, -1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0,
  -1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 1, 0,
  -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]

private def passWeight2 : List ℤ :=
  [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0,
  0, 0, 0, -1, 1, -1, -1, 1, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -1, 0, 1, 0, -1, 1,
  -1, 1, -1, 0, 0, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, 0, 1, 0, 1, 0, 0, 1, -1, 0, 1, -1, 0,
  1, -1, 1, 0, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0,
  1, -1, 1, 0, -1, 0, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, -1, -1, 0, 0,
  -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

private def passWeight3 : List ℤ :=
  [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0,
  0, 0, 0, 0, -1, 1, 1, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, 0, -1, 0, 1, -1,
  1, -1, 1, 0, 0, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 0, -1, 0, -1, 0, 0, -1, 1, 0, -1, 1, 0,
  -1, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, -1, 0, 1, -1, 0, -1, 1, 0, -1, 1, 0, -1, 1,
  0, -1, 1, -1, 0, 1, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 1, 1, 0, 0,
  1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]

private def passWeight4 : List ℤ :=
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0]

private def passWeight5 : List ℤ :=
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, 0, -1, 1,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0,
  -1, 1, 0, -1, 1, -1, 1, -1, 1, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 0, -1, 0, 0, -1, 1, 0,
  -1, 1, 0, -1, 1, -1, 1, 0, 0, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 0, -1, 0, -1, 0, 0, -1, 1,
  0, -1, 1, 0, -1, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, -1, 0, 1, -1, 0, -1, 1, 0, -1,
  1, 0, -1, 1, 0, -1, 1, -1, 0, 1, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1,
  1, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]

private def passWeight6 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0]

private def addTile : List Triple :=
  [(21,20,8), (10,9,22), (24,23,11), (13,12,25), (27,26,14), (27,15,14), (16,15,28),
  (16,29,2), (30,29,2), (18,17,31), (33,19,3), (33,19,34), (40,26,41), (43,42,28), (30,29,44),
  (30,45,44), (46,32,47), (49,48,34), (50,36,35), (37,52,51), (37,52,38), (53,39,38),
  (53,39,54), (40,55,41), (56,42,57), (43,42,57), (43,58,44), (59,45,60), (49,48,63),
  (65,0,51), (68,55,54), (56,70,69), (71,58,57), (71,58,72), (59,73,72), (74,61,60),
  (62,61,75), (62,76,75), (77,64,63), (77,64,78), (65,80,79), (81,67,66), (68,83,82),
  (84,70,69), (71,86,85), (87,73,72), (74,73,88), (74,89,88), (90,76,91), (93,92,78),
  (94,80,79), (97,96,82), (84,83,98), (84,99,98), (100,86,85), (87,102,101), (87,102,88),
  (103,89,104), (90,89,104), (106,92,91), (93,92,107), (93,4,107), (94,1,95), (108,96,95),
  (97,110,109), (111,99,98), (111,99,112), (100,113,101), (114,113,101), (103,102,115),
  (103,116,115), (117,116,104), (117,105,118), (106,105,118), (106,119,107), (108,123,122),
  (124,110,109), (111,126,125), (127,126,112), (127,113,112), (114,129,128), (130,116,115),
  (120,119,134), (120,135,121), (136,135,121), (137,123,122), (124,139,138), (124,139,125),
  (140,126,125), (127,142,128), (130,129,144), (130,145,131), (146,145,131), (133,132,147),
  (149,148,134), (136,5,150), (137,151,138), (152,151,138), (152,139,153), (140,154,153),
  (140,154,141), (155,154,141), (155,142,141), (155,142,156), (143,157,156), (143,157,144),
  (146,160,159), (161,148,162), (149,163,150), (164,5,165), (152,151,166), (168,167,153),
  (171,170,156), (158,173,172), (158,173,159), (174,160,175), (161,176,162), (177,163,178),
  (164,179,165), (181,167,166), (168,183,182), (168,183,169), (184,183,169), (184,170,169),
  (171,170,185), (171,186,172), (187,186,172), (174,189,188), (190,176,175), (177,176,191),
  (177,192,191), (193,192,178), (193,179,178), (180,195,194), (181,196,182), (197,196,182),
  (184,199,185), (200,199,185), (187,186,201), (187,202,188), (203,189,188), (190,189,204),
  (190,205,191), (193,192,207), (197,196,6), (197,211,6), (212,211,198), (212,199,198),
  (200,213,7), (200,213,201), (214,213,201), (214,202,215), (203,216,215), (203,216,204),
  (217,216,204), (217,205,218), (206,219,218), (206,219,207), (220,208,221), (209,222,210)]

private def addCover0 : List ℕ :=
  [0, 1, 2, 3, 4, 6, 8, 9, 11, 16, 18, 20, 22, 23, 24, 26, 27, 28, 29, 36, 39, 41, 42, 43, 44,
  45, 47, 48, 50, 60, 63, 64, 65, 67, 69, 71, 73, 78, 80, 82, 84, 85, 87, 91, 93, 97, 99, 102,
  105, 106, 107, 108, 109, 112, 113, 119, 121, 127, 128, 130, 132, 133, 135, 136, 138, 146,
  148, 151, 153, 155, 157, 158, 159]

private def addCover1 : List ℕ :=
  [0, 1, 2, 3, 4, 6, 9, 10, 14, 16, 17, 18, 20, 22, 23, 25, 27, 29, 31, 33, 36, 38, 41, 42,
  46, 48, 49, 50, 53, 54, 55, 57, 63, 64, 72, 74, 77, 79, 80, 81, 83, 85, 86, 92, 93, 94, 95,
  100, 103, 105, 110, 111, 114, 115, 116, 117, 118, 122, 124, 126, 133, 134, 140, 142, 143,
  145, 147, 149, 151, 154, 156, 158, 159]

private def addCover2 : List ℕ :=
  [0, 1, 2, 3, 5, 7, 9, 11, 12, 13, 15, 16, 18, 19, 21, 28, 30, 31, 32, 34, 35, 37, 39, 40,
  41, 51, 52, 54, 56, 58, 59, 61, 62, 66, 68, 70, 72, 75, 76, 82, 84, 88, 89, 90, 92, 93, 96,
  98, 101, 104, 107, 108, 114, 115, 118, 119, 120, 123, 125, 129, 131, 133, 137, 139, 141,
  144, 146, 150, 152, 155, 157, 158, 159]

private def addWeight0 : List ℤ :=
  [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1,
  0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, 0, -1,
  0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1,
  -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
  1, 0, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  -1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def addWeight1 : List ℤ :=
  [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -1, 0, 1, 0,
  -1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1,
  1, 0, -1, 1, 0, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0,
  -1, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def addWeight2 : List ℤ :=
  [0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
  -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
  0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0,
  1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1,
  -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def addWeight3 : List ℤ :=
  [0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1,
  1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1,
  0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -1, 1, 0,
  -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def addWeight4 : List ℤ :=
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
  -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1,
  0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1,
  0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0,
  -1, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def addWeight5 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1,
  1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 0, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1,
  1, 0, -1, 0, 0, 0, 0, 0, -1, 1, -1, 0, 1, 0, 0, -1, -1, 1, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, 1,
  0, -1, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, -1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 1, 0, 0, 1, 0, 0, 1, -1, 1, 1, 0, 0, 1, 0,
  -1, 0, 0, 0, -1, 1, -1, 0, 0, -2, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def lattice : List (ℕ × ℕ) :=
  [(4,0), (7,0), (0,10), (0,13), (6,14), (9,14), (14,0), (14,3), (0,1), (0,2), (0,3), (0,4),
  (0,5), (0,6), (0,7), (0,8), (0,9), (0,11), (0,12), (0,14), (1,0), (1,1), (1,2), (1,3),
  (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (2,0),
  (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12),
  (2,13), (2,14), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (3,8), (3,9),
  (3,10), (3,11), (3,12), (3,13), (3,14), (4,1), (4,2), (4,3), (4,4), (4,5), (4,6), (4,7),
  (4,8), (4,9), (4,10), (4,11), (4,12), (4,13), (4,14), (5,0), (5,1), (5,2), (5,3), (5,4),
  (5,5), (5,6), (5,7), (5,8), (5,9), (5,10), (5,11), (5,12), (5,13), (5,14), (6,0), (6,1),
  (6,2), (6,3), (6,4), (6,5), (6,6), (6,7), (6,8), (6,9), (6,10), (6,11), (6,12), (6,13),
  (7,1), (7,2), (7,3), (7,4), (7,5), (7,6), (7,7), (7,8), (7,9), (7,10), (7,11), (7,12),
  (7,13), (7,14), (8,0), (8,1), (8,2), (8,3), (8,4), (8,5), (8,6), (8,7), (8,8), (8,9),
  (8,10), (8,11), (8,12), (8,13), (8,14), (9,0), (9,1), (9,2), (9,3), (9,4), (9,5), (9,6),
  (9,7), (9,8), (9,9), (9,10), (9,11), (9,12), (9,13), (10,0), (10,1), (10,2), (10,3), (10,4),
  (10,5), (10,6), (10,7), (10,8), (10,9), (10,10), (10,11), (10,12), (10,13), (10,14), (11,0),
  (11,1), (11,2), (11,3), (11,4), (11,5), (11,6), (11,7), (11,8), (11,9), (11,10), (11,11),
  (11,12), (11,13), (11,14), (12,0), (12,1), (12,2), (12,3), (12,4), (12,5), (12,6), (12,7),
  (12,8), (12,9), (12,10), (12,11), (12,12), (12,13), (12,14), (13,0), (13,1), (13,2), (13,3),
  (13,4), (13,5), (13,6), (13,7), (13,8), (13,9), (13,10), (13,11), (13,12), (13,13), (13,14),
  (14,1), (14,2), (14,4), (14,5), (14,6), (14,7), (14,8), (14,9), (14,10), (14,11), (14,12),
  (14,13)]

private def tile (hit : Bool) := if hit then addTile else passTile

private def sites {A : Type} (t : A × A × A) : List A := [t.1, t.2.1, t.2.2]

private def inner := List.range' 8 215

private def tally (M : List Triple) (k : ℕ) := (M.flatMap sites).count k

private def filled (M : List Triple) : Prop := ∀ k ∈ inner, tally M k = 1

private def signals (h : Bool) (n w e : ℕ) (M : List Triple) : Prop :=
  tally M 0 + n = 1 ∧ tally M 1 = n ∧ tally M 2 + w = 1 ∧ tally M 3 = w ∧
  tally M 4 = n ∧ tally M 5 + n = 1 ∧ tally M 6 = e ∧ tally M 7 + e = 1 ∧
  e = w + if h then n else 0

-- A zero weight on every triple supplies an equality on the eight terminals. The
-- passing tile also needs two nonnegative weights, which give opposite inequalities
-- once the terminal counts are known to be integral.
private def weight (z : List ℤ) (t : Triple) : ℤ :=
  z.getD t.1 0 + z.getD t.2.1 0 + z.getD t.2.2 0

private abbrev Weights := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def coeff (z : List ℤ) : Weights :=
  (z.getD 0 0, z.getD 1 0, z.getD 2 0, z.getD 3 0, z.getD 4 0, z.getD 5 0,
    z.getD 6 0, z.getD 7 0, (inner.map fun k => z.getD k 0).sum)

private def charge (M : List Triple) : Weights → ℤ
  | (a, b, c, d, e, f, g, h, k) => a * tally M 0 + b * tally M 1 + c * tally M 2 +
      d * tally M 3 + e * tally M 4 + f * tally M 5 + g * tally M 6 + h * tally M 7 + k

private theorem tile_slots (h : Bool) :
    ∀ t ∈ tile h, 8 ≤ t.1 ∧ t.1 < 223 ∧ t.2.1 < 223 ∧ t.2.2 < 223 := by
  cases h <;> decide +kernel

private theorem charge_eq {M : List Triple} {h : Bool} (ht : M ⊆ tile h) (hm : filled M)
    (z : List ℤ) : charge M (coeff z) = (M.map (weight z)).sum := by
  let vals := [0, 1, 2, 3, 4, 5, 6, 7] ++ inner
  have hv : vals.Nodup := by decide +kernel
  have hs (k : ℕ) (hk : k < 223) : k ∈ vals := by
    simp only [vals, inner, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_range', one_mul]
    by_cases hh : 8 ≤ k
    · exact Or.inr ⟨k - 8, by omega, by omega⟩
    · omega
  let w (k : ℕ) := z.getD k 0
  have sum (l : List ℕ) (hl : l ⊆ vals) :
      (vals.map fun k => w k * (l.count k : ℤ)).sum = (l.map w).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := hl List.mem_cons_self
      have eq (k : ℕ) : w k * ((a :: l).count k : ℤ) =
          w k * (l.count k : ℤ) + if k = a then w k else 0 := by
        by_cases he : k = a <;> simp [he, Ne.symm, mul_add]
      simp only [eq, List.sum_map_add, List.map_cons, List.sum_cons]
      rw [ih (fun _ h => hl (List.mem_cons_of_mem _ h)),
        List.sum_map_ite_eq vals w (fun _ => 0) a, List.count_eq_one_of_mem hv ha]
      simp [add_comm]
  have incl : M.flatMap sites ⊆ vals := by
    intro k hk
    obtain ⟨t, ht', he⟩ := List.mem_flatMap.mp hk
    obtain ⟨_, ha, hb, hc⟩ := tile_slots h t (ht ht')
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact hs _ (by assumption)
  have innerEq : (inner.map fun k => w k * (tally M k : ℤ)) = inner.map w :=
    List.map_congr_left fun k hk => by rw [hm k hk]; simp
  have terms (L : List Triple) : ((L.flatMap sites).map w).sum = (L.map (weight z)).sum := by
    induction L with
    | nil => rfl
    | cons t L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp [sites, w, weight, add_assoc]
  rw [← terms, ← sum _ incl]
  change _ = (vals.map fun k => w k * (tally M k : ℤ)).sum
  rw [show vals = [0, 1, 2, 3, 4, 5, 6, 7] ++ inner from rfl, List.map_append,
    List.sum_append, innerEq]
  simp [charge, coeff, w, add_assoc]

private theorem zero_charge {M : List Triple} {h : Bool} (ht : M ⊆ tile h) (hm : filled M)
    (z : List ℤ) (c : Weights) (hc : coeff z = c ∧ ∀ t ∈ tile h, weight z t = 0) :
    charge M c = 0 := by
  rw [← hc.1, charge_eq ht hm]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨t, he, rfl⟩ := List.mem_map.mp ha
  exact hc.2 _ (ht he)

private theorem pos_charge {M : List Triple} (ht : M ⊆ tile false) (hm : filled M)
    (z : List ℤ) (c : Weights) (hc : coeff z = c ∧ ∀ t ∈ tile false, 0 ≤ weight z t) :
    0 ≤ charge M c := by
  rw [← hc.1, charge_eq ht hm]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, he, rfl⟩ := List.mem_map.mp ha
  exact hc.2 _ (ht he)

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
-- Each finite coefficient certificate sums the weights over all 215 interior sites.
private theorem tile_sound {M : List Triple} {h : Bool} (ht : M ⊆ tile h) (hm : filled M) :
    signals h (tally M 1) (tally M 3) (tally M 6) M := by
  cases h
  · have h₀ := pos_charge ht hm passWeight0 (0,0,0,-2,0,0,0,-2,3) (by decide +kernel)
    have h₁ := pos_charge ht hm passWeight1 (0,0,0,1,0,0,0,2,-1) (by decide +kernel)
    have h₂ := zero_charge ht hm passWeight2 (1,0,0,0,0,-1,0,0,0) (by decide +kernel)
    have h₃ := zero_charge ht hm passWeight3 (0,1,0,0,0,1,0,0,-1) (by decide +kernel)
    have h₄ := zero_charge ht hm passWeight4 (0,0,1,1,0,0,0,0,-1) (by decide +kernel)
    have h₅ := zero_charge ht hm passWeight5 (0,0,0,0,1,1,0,0,-1) (by decide +kernel)
    have h₆ := zero_charge ht hm passWeight6 (0,0,0,0,0,0,1,1,-1) (by decide +kernel)
    simp only [charge] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
    simp only [signals, Bool.false_eq_true, ↓reduceIte, add_zero]
    repeat' first | constructor | omega
  · have h₀ := zero_charge ht hm addWeight0 (1,0,0,0,0,-1,0,0,0) (by decide +kernel)
    have h₁ := zero_charge ht hm addWeight1 (0,1,0,0,0,1,0,0,-1) (by decide +kernel)
    have h₂ := zero_charge ht hm addWeight2 (0,0,1,0,0,1,0,-1,-1) (by decide +kernel)
    have h₃ := zero_charge ht hm addWeight3 (0,0,0,1,0,-1,0,1,0) (by decide +kernel)
    have h₄ := zero_charge ht hm addWeight4 (0,0,0,0,1,1,0,0,-1) (by decide +kernel)
    have h₅ := zero_charge ht hm addWeight5 (0,0,0,0,0,0,1,1,-1) (by decide +kernel)
    simp only [charge] at h₀ h₁ h₂ h₃ h₄ h₅
    simp only [signals, ↓reduceIte]
    repeat' first | constructor | omega

private def pickCover (h n w : Bool) : List Triple :=
  let indices := if h then
      if n then addCover2 else if w then addCover1 else addCover0
    else if n then (if w then passCover3 else passCover2) else if w then passCover1 else passCover0
  indices.map fun i => (tile h).getD i (0, 0, 0)

private def wantedSites (n w e : Bool) :=
  n.toNat :: (2 + w.toNat) :: (5 - n.toNat) :: (7 - e.toNat) :: inner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
-- Check the seven valid combinations against the complete lists of sites and triples.
private theorem cover_table (h n w e : Bool)
    (he : e.toNat = w.toNat + if h then n.toNat else 0) :
    (∀ t ∈ pickCover h n w, t ∈ tile h) ∧
      ((pickCover h n w).flatMap sites).Perm (wantedSites n w e) := by
  cases h <;> cases n <;> cases w <;> cases e <;> first | contradiction | decide +kernel

/-! ### Joining the tiles -/

private abbrev Tag := ℕ × ℕ × ℕ
private abbrev Piece := Tag × Tag × Tag
private abbrev Board := ℕ → ℕ → List Triple

-- Index a shared site by the cell south or east of it. The four incoming slots
-- and all the private sites are therefore named by their own cell.
private def place (i j k : ℕ) : Tag :=
  if 4 ≤ k ∧ k < 6 then (i + 1, j, k - 4)
  else if 6 ≤ k ∧ k < 8 then (i, j + 1, k - 4) else (i, j, k)

private def piece (i j : ℕ) (t : Triple) : Piece :=
  (place i j t.1, place i j t.2.1, place i j t.2.2)

private def assemble (m n : ℕ) (P : Board) : List Piece :=
  (List.range (m + 2)).flatMap fun i => (List.range (n + 2)).flatMap fun j =>
    (P i j).map (piece i j)

private def times (m n : ℕ) (P : Board) (a b k : ℕ) :=
  ((assemble m n P).flatMap sites).count (a, b, k)

private theorem assemble_mem {m n : ℕ} {P : Board} {p : Piece} :
    p ∈ assemble m n P ↔ ∃ i < m + 2, ∃ j < n + 2, ∃ t ∈ P i j, piece i j t = p := by
  simp only [assemble, List.mem_flatMap, List.mem_range, List.mem_map]

private theorem flat_count {A B : Type} [DecidableEq B] (n : ℕ) (x : B)
    (f : ℕ → List A) (g : A → List B) :
    ((List.range n).flatMap f |>.flatMap g).count x =
      ∑ i ∈ Finset.range n, ((f i).flatMap g).count x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
      List.count_append, Finset.sum_range_succ, ih]

private theorem times_sum (m n : ℕ) (P : Board) (a b k : ℕ) :
    times m n P a b k = ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (n + 2),
      (((P i j).flatMap sites).map (place i j)).count (a, b, k) := by
  unfold times assemble
  rw [flat_count]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flat_count]
  apply Finset.sum_congr rfl
  intro j _
  rw [List.flatMap_map, List.map_flatMap]
  rfl

private def here (i j a b : ℕ) (v : ℕ) := if i = a then if j = b then v else 0 else 0

private theorem sum_here {m n a b : ℕ} (ha : a < m) (hb : b < n) (f : ℕ → ℕ → ℕ) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, here i j a b (f i j) = f a b := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr ha)]
  · simp [here, hb]
  · intro i _ hi
    simp [here, hi]

private theorem count_at {a b k : ℕ} (hk : 8 ≤ k) (i j : ℕ) (L : List ℕ) :
    (L.map (place i j)).count (a, b, k) = here i j a b (L.count k) := by
  have he (v : ℕ) : place i j v = (a, b, k) ↔ i = a ∧ j = b ∧ v = k := by
    unfold place
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  induction L with
  | nil => simp [here]
  | cons v L ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    simp only [beq_iff_eq, he, here]
    split_ifs <;> omega

private theorem count_vertical {a b k : ℕ} (hk : k < 2) (i j : ℕ) (L : List ℕ) :
    (L.map (place i j)).count (a + 1, b, k) =
      here i j (a + 1) b (L.count k) + here i j a b (L.count (k + 4)) := by
  have he (v : ℕ) : place i j v = (a + 1, b, k) ↔
      (i = a + 1 ∧ j = b ∧ v = k) ∨ (i = a ∧ j = b ∧ v = k + 4) := by
    unfold place
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  induction L with
  | nil => simp [here]
  | cons v L ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq, he, ih, here]
    split_ifs <;> omega

private theorem count_horizontal {a b k : ℕ} (hk : 2 ≤ k) (hk' : k < 4) (i j : ℕ)
    (L : List ℕ) : (L.map (place i j)).count (a, b + 1, k) =
      here i j a (b + 1) (L.count k) + here i j a b (L.count (k + 4)) := by
  have he (v : ℕ) : place i j v = (a, b + 1, k) ↔
      (i = a ∧ j = b + 1 ∧ v = k) ∨ (i = a ∧ j = b ∧ v = k + 4) := by
    unfold place
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  induction L with
  | nil => simp [here]
  | cons v L ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq, he, ih, here]
    split_ifs <;> omega

private theorem at_core {m n i j k : ℕ} (P : Board) (hi : i < m + 2) (hj : j < n + 2)
    (hk : 8 ≤ k) : times m n P i j k = tally (P i j) k := by
  rw [times_sum]
  simp only [count_at hk]
  exact sum_here hi hj _

private theorem at_vertical {m n i j k : ℕ} (P : Board) (hi : i ≤ m) (hj : j < n + 2)
    (hk : k < 2) : times m n P (i + 1) j k =
      tally (P (i + 1) j) k + tally (P i j) (k + 4) := by
  rw [times_sum]
  simp only [count_vertical hk, Finset.sum_add_distrib]
  rw [sum_here (by omega : i + 1 < m + 2) hj, sum_here (by omega : i < m + 2) hj]
  rfl

private theorem at_horizontal {m n i j k : ℕ} (P : Board) (hi : i < m + 2) (hj : j ≤ n)
    (hk : 2 ≤ k) (hk' : k < 4) : times m n P i (j + 1) k =
      tally (P i (j + 1)) k + tally (P i j) (k + 4) := by
  rw [times_sum]
  simp only [count_horizontal hk hk', Finset.sum_add_distrib]
  rw [sum_here hi (by omega : j + 1 < n + 2), sum_here hi (by omega : j < n + 2)]
  rfl

private def Caps (m n : ℕ) (T : Board) (top bottom : ℕ → List Triple)
    (left right : List Triple) : Board := fun i j =>
  if 0 < j ∧ j ≤ n then
    if i = 0 then top (j - 1) else if i = m + 1 then bottom (j - 1) else T (i - 1) (j - 1)
  else if 0 < i ∧ i ≤ m then (if j = 0 then left else right) else []

private def topPin (b : Bool) : Triple := (223, 5 - b.toNat, 224)
private def bottomPin (b : Bool) : Triple := (223, b.toNat, 224)
private def leftPin : Triple := (223, 225, 7)
private def rightPin : Triple := (223, 225, 3)

private def tiles (m n : ℕ) (hit : ℕ → ℕ → Bool) : Board :=
  Caps m n (fun i j => tile (hit i j)) (fun _ => [topPin false, topPin true])
    (fun _ => [bottomPin false, bottomPin true]) [leftPin] [rightPin]

private def cellCover (m n : ℕ) (T M : Board) : Prop :=
  ∀ i < m + 2, ∀ j < n + 2, M i j ⊆ T i j ∧ ∀ k ∈ (T i j).flatMap sites,
    ((assemble m n M).flatMap sites).count (place i j k) = 1

private theorem main_tile {m n i j : ℕ} (h : ℕ → ℕ → Bool) (hi : i < m) (hj : j < n) :
    tiles m n h (i + 1) (j + 1) = tile (h i j) := by
  simp [tiles, Caps, hj, hi.ne]

private theorem list_one {A : Type} [DecidableEq A] {x : A} (M : List A)
    (hs : M ⊆ [x]) (h : M.count x = 1) : M = [x] := by
  cases M with
  | nil => simp at h
  | cons y l =>
    obtain rfl : y = x := List.mem_singleton.mp (hs List.mem_cons_self)
    cases l with
    | nil => rfl
    | cons a l =>
      obtain rfl : a = y := List.mem_singleton.mp (hs (by simp))
      simp at h

private theorem forced {m n i j : ℕ} {T M : Board} (h : cellCover m n T M)
    (hi : i < m + 2) (hj : j < n + 2) {a b : ℕ} (ha : a ≠ 223) (hb : b ≠ 223)
    (he : T i j = [(223, a, b)]) : M i j = [(223, a, b)] := by
  obtain ⟨hsub, hc⟩ := h i hi j hj
  rw [he] at hsub hc
  have hcnt : times m n M i j 223 = 1 := hc 223 (by simp [sites])
  rw [at_core M hi hj (by decide)] at hcnt
  have eq (l : List Triple) (hl : l ⊆ [(223, a, b)]) :
      tally l 223 = l.count (223, a, b) := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      have ht := List.mem_singleton.mp (hl List.mem_cons_self)
      subst t
      specialize ih fun _ hx => hl (List.mem_cons_of_mem _ hx)
      unfold tally at ih ⊢
      simp [sites, ha, hb, ih]
  exact list_one _ hsub ((eq _ hsub).symm.trans hcnt)

private theorem tile_present (b : Bool) (k : ℕ) (hk : k < 223) :
    k ∈ (tile b).flatMap sites := by
  by_cases h : k < 8
  · have hp : ∀ d ∈ List.range 8, d ∈ (tile b).flatMap sites := by
      cases b <;> decide +kernel
    exact hp k (List.mem_range.mpr h)
  obtain ⟨ht, hp⟩ := cover_table b false false false (by cases b <;> decide)
  have hi : k ∈ inner := List.mem_range'.mpr ⟨k - 8, by omega, by omega⟩
  have hm : k ∈ (pickCover b false false).flatMap sites := hp.mem_iff.mpr (by
    simp [wantedSites, hi])
  obtain ⟨t, hm, he⟩ := List.mem_flatMap.mp hm
  exact List.mem_flatMap.mpr ⟨t, ht t hm, he⟩

private def switches (xs : List ℕ) (rows : List (List ℕ)) (i j : ℕ) : Bool :=
  decide (xs.getD j 0 ∈ rows.getD i [])

private theorem switches_at {xs : List ℕ} {rows : List (List ℕ)} {i j : ℕ}
    (hi : i < rows.length) (hj : j < xs.length) :
    switches xs rows i j = true ↔ xs[j] ∈ rows[i] := by
  simp [switches, List.getD_eq_getElem?_getD, hi, hj]

private theorem read_grid {xs : List ℕ} {rows : List (List ℕ)} (hn : 0 < xs.length)
    {M : Board} (hc : cellCover rows.length xs.length
      (tiles rows.length xs.length (switches xs rows)) M) : grid xs rows := by
  let m := rows.length
  let n := xs.length
  let T := tiles m n (switches xs rows)
  let bit (i j k : ℕ) := decide (tally (M (i + 1) (j + 1)) k = 1)
  refine ⟨fun i j => bit i j 1, fun i j => bit i j 3, fun i hi => ?_⟩
  change i < m at hi
  have hl : M (i + 1) 0 = [leftPin] := forced hc (by omega) (by omega) (by decide) (by decide)
    (show T (i + 1) 0 = [(223, 225, 7)] by simp [T, tiles, Caps, leftPin, hi])
  have hr : M (i + 1) (n + 1) = [rightPin] := forced hc (by omega) (by omega) (by decide)
    (by decide) (show T (i + 1) (n + 1) = [(223, 225, 3)] by
      simp [T, tiles, Caps, rightPin, hi])
  have he (j : ℕ) (hj : j < n) : M (i + 1) (j + 1) ⊆ tile (switches xs rows i j) ∧
      ∀ k < 223, ((assemble m n M).flatMap sites).count (place (i + 1) (j + 1) k) = 1 := by
    obtain ⟨hsub, hh⟩ := hc (i + 1) (by omega) (j + 1) (by omega)
    rw [main_tile _ hi hj] at hsub hh
    exact ⟨hsub, fun k hk => hh k (tile_present _ k hk)⟩
  have h0 : times m n M (i + 1) (0 + 1) 3 = 1 := (he 0 hn).2 3 (by decide)
  rw [at_horizontal M (by omega) (by omega) (by decide) (by decide), hl] at h0
  have hleft : tally [leftPin] (3 + 4) = 1 := by decide
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · simp only [bit, decide_eq_false_iff_not]; omega
  · change decide (tally (M (i + 1) (n + 1)) 3 = 1) = true
    rw [hr]; decide
  · change j < n at hj
    obtain ⟨hs, cover⟩ := he j hj
    have full : filled (M (i + 1) (j + 1)) := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := List.mem_range'.mp hk
      have e := cover (8 + 1 * a) (by omega)
      rw [← at_core (m := m) (n := n) M (by omega) (by omega) (by omega)]
      have he : place (i + 1) (j + 1) (8 + 1 * a) = (i + 1, j + 1, 8 + 1 * a) := by
        unfold place; split_ifs <;> first | rfl | omega
      rw [he] at e
      exact e
    have hv : times m n M (i + 1 + 1) (j + 1) 1 = 1 := cover 5 (by decide)
    have hh : times m n M (i + 1) (j + 1 + 1) 3 = 1 := cover 7 (by decide)
    rw [at_vertical M (by omega) (by omega) (by decide)] at hv
    rw [at_horizontal M (by omega) (by omega) (by decide) (by decide)] at hh
    have hsig := tile_sound hs full
    simp only [signals, switches_at hi hj] at hsig
    norm_num only at hv hh
    have conv (k : ℕ) (hk : k ≤ 1) : (decide (k = 1)).toNat = k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · simp [show k = 1 by omega]
    constructor
    · have eq : tally (M (i + 1 + 1) (j + 1)) 1 = tally (M (i + 1) (j + 1)) 1 := by omega
      simp only [bit, eq]
    · change (decide (tally (M (i + 1) (j + 1 + 1)) 3 = 1)).toNat =
        (decide (tally (M (i + 1) (j + 1)) 3 = 1)).toNat +
          if xs[j] ∈ rows[i] then (decide (tally (M (i + 1) (j + 1)) 1 = 1)).toNat else 0
      rw [conv _ (by omega), conv _ (by omega), conv _ (by omega)]
      split_ifs at hsig ⊢ <;> omega

private theorem block_cases {m n i j : ℕ} (hi : i < m + 2) (hj : j < n + 2) :
    (i = 0 ∨ i = m + 1) ∧ (j = 0 ∨ j = n + 1) ∨
    (∃ b < n, j = b + 1 ∧ (i = 0 ∨ i = m + 1)) ∨
    (∃ a < m, i = a + 1 ∧ (j = 0 ∨ j = n + 1)) ∨
    (∃ a < m, ∃ b < n, i = a + 1 ∧ j = b + 1) := by
  by_cases ha : i = 0 ∨ i = m + 1
  · by_cases hb : j = 0 ∨ j = n + 1
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inl ⟨j - 1, by omega, by omega, ha⟩)
  · by_cases hb : j = 0 ∨ j = n + 1
    · exact Or.inr (Or.inr (Or.inl ⟨i - 1, by omega, by omega, hb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i - 1, by omega, j - 1, by omega, by omega, by omega⟩))

private theorem tile_range {b : Bool} {k : ℕ} (h : k ∈ (tile b).flatMap sites) : k < 223 := by
  obtain ⟨t, ht, hk⟩ := List.mem_flatMap.mp h
  obtain ⟨_, ha, hb, hc⟩ := tile_slots b t ht
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> assumption

private theorem caps_main {m n i j : ℕ} {T : Board} {u d l r} (hi : i < m) (hj : j < n) :
    Caps m n T u d l r (i + 1) (j + 1) = T i j := by simp [Caps, hj, hi.ne]

private theorem caps_top {m n j : ℕ} {T : Board} {u d l r} (hj : j < n) :
    Caps m n T u d l r 0 (j + 1) = u j := by simp [Caps, hj]

private theorem caps_bottom {m n j : ℕ} {T : Board} {u d l r} (hj : j < n) :
    Caps m n T u d l r (m + 1) (j + 1) = d j := by simp [Caps, hj]

private theorem caps_left {m n i : ℕ} {T : Board} {u d l r} (hi : i < m) :
    Caps m n T u d l r (i + 1) 0 = l := by simp [Caps, hi]

private theorem caps_right {m n i : ℕ} {T : Board} {u d l r} (hi : i < m) :
    Caps m n T u d l r (i + 1) (n + 1) = r := by simp [Caps, hi]

private def pickGrid (m n : ℕ) (hit : ℕ → ℕ → Bool) (v w : ℕ → ℕ → Bool) : Board :=
  Caps m n (fun i j => pickCover (hit i j) (v i j) (w i j))
    (fun j => [topPin (v 0 j)]) (fun j => [bottomPin (v m j)]) [leftPin] [rightPin]

private theorem pick_valid (h n w e : Bool) (he : e.toNat = w.toNat + if h then n.toNat else 0) :
    pickCover h n w ⊆ tile h ∧ filled (pickCover h n w) ∧
      signals h n.toNat w.toNat e.toNat (pickCover h n w) := by
  obtain ⟨ht, hp⟩ := cover_table h n w e he
  let M := pickCover h n w
  refine ⟨fun _ => ht _, ?_, ?_⟩
  · intro k hk
    have h₁ : 8 ≤ k := by
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hk
      omega
    unfold tally
    rw [hp.count_eq]
    unfold wantedSites
    rw [List.count_cons_of_ne (by have := n.toNat_le; omega),
      List.count_cons_of_ne (by have := w.toNat_le; omega),
      List.count_cons_of_ne (by omega), List.count_cons_of_ne (by omega)]
    exact List.count_eq_one_of_mem (List.nodup_range' _ (by decide)) hk
  · have eq (i : ℕ) (hi : i < 8) : tally M i =
        [n.toNat, 2 + w.toNat, 5 - n.toNat, 7 - e.toNat].count i := by
      unfold tally M
      rw [hp.count_eq]
      have hz : i ∉ inner := by
        intro hmem
        obtain ⟨a, _, ha⟩ := List.mem_range'.mp hmem
        omega
      simp only [wantedSites, List.count_cons, List.count_eq_zero_of_not_mem hz, List.count_nil]
    change signals h n.toNat w.toNat e.toNat M
    simp only [signals, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
      eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide), he]
    cases h <;> cases n <;> cases w <;> cases e <;> first | contradiction | decide

private theorem write_grid {xs : List ℕ} {rows : List (List ℕ)} (hg : grid xs rows) :
    ∃ M, cellCover rows.length xs.length (tiles rows.length xs.length (switches xs rows)) M := by
  obtain ⟨v, w, hw⟩ := hg
  let m := rows.length
  let n := xs.length
  let H := switches xs rows
  let M := pickGrid m n H v w
  have act (i j : ℕ) (hi : i < m) (hj : j < n) :
      M (i+1) (j+1) ⊆ tile (H i j) ∧ filled (M (i+1) (j+1)) ∧
      signals (H i j) (v i j).toNat (w i j).toNat (w i (j+1)).toNat (M (i+1) (j+1)) := by
    unfold M pickGrid
    rw [caps_main hi hj]
    exact pick_valid _ _ _ _ (by simp only [H, switches_at hi hj]; exact ((hw i hi).2.2 j hj).2)
  have vert (i j : ℕ) (hi : i ≤ m) (hj : j < n) :
      times m n M (i+1) (j+1) 0 = 1 ∧ times m n M (i+1) (j+1) 1 = 1 := by
    have up : tally (M i (j+1)) 4 = (v i j).toNat ∧
        tally (M i (j+1)) 5 + (v i j).toNat = 1 := by
      cases i with
      | zero =>
        unfold M pickGrid
        rw [caps_top hj]
        cases v 0 j <;> decide
      | succ i =>
        have hs := (act i j (by omega) hj).2.2
        rw [((hw i (by omega)).2.2 j hj).1]
        unfold signals at hs
        exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
    have dn : tally (M (i+1) (j+1)) 0 + (v i j).toNat = 1 ∧
        tally (M (i+1) (j+1)) 1 = (v i j).toNat := by
      rcases hi.eq_or_lt with rfl | h
      · unfold M pickGrid
        rw [caps_bottom hj]
        cases v m j <;> decide
      · exact ⟨(act i j h hj).2.2.1, (act i j h hj).2.2.2.1⟩
    rw [at_vertical M hi (by omega) (by decide), at_vertical M hi (by omega) (by decide)]
    norm_num only
    omega
  have horiz (i j : ℕ) (hi : i < m) (hj : j ≤ n) :
      times m n M (i+1) (j+1) 2 = 1 ∧ times m n M (i+1) (j+1) 3 = 1 := by
    have le : tally (M (i+1) j) 6 = (w i j).toNat ∧ tally (M (i+1) j) 7 + (w i j).toNat = 1 := by
      cases j with
      | zero => unfold M pickGrid; rw [caps_left hi, (hw i hi).1]; decide
      | succ j =>
        have hs := (act i j hi (by omega)).2.2
        exact ⟨hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩
    have ri : tally (M (i+1) (j+1)) 2 + (w i j).toNat = 1 ∧
        tally (M (i+1) (j+1)) 3 = (w i j).toNat := by
      rcases hj.eq_or_lt with rfl | h
      · unfold M pickGrid
        rw [caps_right hi]
        have h₁ : w i n = true := (hw i hi).2.1
        rw [h₁]; decide
      · exact ⟨(act i j hi h).2.2.2.2.1, (act i j hi h).2.2.2.2.2.1⟩
    rw [at_horizontal M (by omega) hj (by decide) (by decide),
      at_horizontal M (by omega) hj (by decide) (by decide)]
    norm_num only
    omega
  refine ⟨M, ?_⟩
  intro i hi j hj
  change i < m + 2 at hi
  change j < n + 2 at hj
  change M i j ⊆ tiles m n H i j ∧ ∀ k ∈ (tiles m n H i j).flatMap sites,
    ((assemble m n M).flatMap sites).count (place i j k) = 1
  have core (k : ℕ) (hk : 8 ≤ k) (ht : tally (M i j) k = 1) :
      ((assemble m n M).flatMap sites).count (place i j k) = 1 := by
    have he : place i j k = (i, j, k) := by unfold place; split_ifs <;> first | rfl | omega
    rw [he]; exact (at_core M hi hj hk).trans ht
  rcases block_cases hi hj with ⟨h₁,h₂⟩ | ⟨b,hb,rfl,h₁⟩ | ⟨a,ha,rfl,h₁⟩ | ⟨a,ha,b,hb,rfl,rfl⟩
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [M, pickGrid, Caps, tiles]
  · rcases h₁ with rfl | rfl
    · have hM : M 0 (b+1) = [topPin (v 0 b)] := caps_top hb
      rw [tiles, caps_top hb]
      refine ⟨by rw [hM]; cases v 0 b <;> simp, ?_⟩
      intro k hk
      have e : k = 223 ∨ k = 224 ∨ k = 4 ∨ k = 5 := by
        simp [topPin, sites] at hk; omega
      rcases e with rfl | rfl | rfl | rfl
      · exact core _ (by decide) (by rw [hM]; cases v 0 b <;> decide)
      · exact core _ (by decide) (by rw [hM]; cases v 0 b <;> decide)
      · exact (vert 0 b (by omega) hb).1
      · exact (vert 0 b (by omega) hb).2
    · have hM : M (m+1) (b+1) = [bottomPin (v m b)] := caps_bottom hb
      rw [tiles, caps_bottom hb]
      refine ⟨by rw [hM]; cases v m b <;> simp, ?_⟩
      intro k hk
      have e : k = 223 ∨ k = 224 ∨ k = 0 ∨ k = 1 := by
        simp [bottomPin, sites] at hk; omega
      rcases e with rfl | rfl | rfl | rfl
      · exact core _ (by decide) (by rw [hM]; cases v m b <;> decide)
      · exact core _ (by decide) (by rw [hM]; cases v m b <;> decide)
      · exact (vert m b le_rfl hb).1
      · exact (vert m b le_rfl hb).2
  · rcases h₁ with rfl | rfl
    · have hM : M (a+1) 0 = [leftPin] := caps_left ha
      rw [tiles, caps_left ha]
      refine ⟨by rw [hM], ?_⟩
      intro k hk
      simp only [List.flatMap_singleton, sites, leftPin, List.mem_cons, List.not_mem_nil,
        or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact core _ (by decide) (by rw [hM]; decide)
      · exact core _ (by decide) (by rw [hM]; decide)
      · exact (horiz a 0 ha (by omega)).2
    · have hM : M (a+1) (n+1) = [rightPin] := caps_right ha
      rw [tiles, caps_right ha]
      refine ⟨by rw [hM], ?_⟩
      intro k hk
      simp only [List.flatMap_singleton, sites, rightPin, List.mem_cons, List.not_mem_nil,
        or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact core _ (by decide) (by rw [hM]; decide)
      · exact core _ (by decide) (by rw [hM]; decide)
      · exact (horiz a n ha le_rfl).2
  · rw [main_tile H ha hb]
    refine ⟨(act a b ha hb).1, ?_⟩
    intro k hk
    by_cases h : 8 ≤ k
    · exact core k h ((act a b ha hb).2.1 k (List.mem_range'.mpr
        ⟨k - 8, by have := tile_range hk; omega, by omega⟩))
    have hv := vert a b ha.le hb
    have hh := horiz a b ha hb.le
    have hv' := vert (a+1) b ha hb
    have hh' := horiz a (b+1) ha hb
    interval_cases k
    exacts [hv.1, hv.2, hh.1, hh.2, hv'.1, hv'.2, hh'.1, hh'.2]

/-! ### Three color classes and exact covers -/

private def shade (k : ℕ) : ℕ :=
  if k = 223 then 0 else if k = 224 then 2 else if k = 225 then 1 else
    let p := lattice.getD k (0, 0)
    (p.1 + 15 - p.2) % 3

private def color (v : Tag) := shade v.2.2

private def colored {A : Type} (f : A → ℕ) (t : A × A × A) :=
  f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2

private theorem local_facts {m n : ℕ} (hit : ℕ → ℕ → Bool) (i j : ℕ) :
    (tiles m n hit i j).Nodup ∧ ∀ t ∈ tiles m n hit i j, 8 ≤ t.1 ∧ colored shade t := by
  have localTile (b : Bool) : (tile b).Nodup ∧ ∀ t ∈ tile b, 8 ≤ t.1 ∧ colored shade t := by
    unfold colored
    cases b <;> decide +kernel
  unfold tiles Caps
  split_ifs <;> first | exact localTile _ | (simp only [colored]; decide +kernel)

private theorem place_shade (i j k : ℕ) : color (place i j k) = shade k := by
  by_cases h : k < 8
  · interval_cases k <;> norm_num [color, place] <;> decide +kernel
  · unfold place
    split_ifs <;> first | rfl | omega

private theorem place_inj (i j : ℕ) : Function.Injective (place i j) := by
  intro a b he
  unfold place at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

private theorem piece_inj (i j : ℕ) : Function.Injective (piece i j) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa only [piece, Prod.mk.injEq, (place_inj i j).eq_iff] using h

private theorem piece_owner {i j : ℕ} {t : Triple} (h : 8 ≤ t.1) :
    (piece i j t).1 = (i, j, t.1) := by
  unfold piece place
  split_ifs <;> first | rfl | omega

private theorem assemble_colored {m n : ℕ} (h : ℕ → ℕ → Bool) :
    ∀ p ∈ assemble m n (tiles m n h), colored color p := by
  intro p hp
  obtain ⟨i, _, j, _, t, ht, rfl⟩ := assemble_mem.mp hp
  simpa only [colored, piece, place_shade] using
    ((local_facts (m := m) (n := n) h i j).2 t ht).2

private theorem assemble_nodup (m n : ℕ) (h : ℕ → ℕ → Bool) :
    (assemble m n (tiles m n h)).Nodup := by
  let T := tiles m n h
  let L (i j : ℕ) := (T i j).map (piece i j)
  have owner {p : Piece} {i j : ℕ} (hp : p ∈ L i j) : p.1.1 = i ∧ p.1.2.1 = j := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    rw [piece_owner ((local_facts (m := m) (n := n) h i j).2 _ ht).1]
    exact ⟨rfl, rfl⟩
  have row (i : ℕ) : ((List.range (n + 2)).flatMap (L i)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun j _ => ((local_facts h i j).1.map (piece_inj i j)), ?_⟩
    refine List.Pairwise.imp (R := (· ≠ ·)) ?_ List.nodup_range
    intro j k hjk
    exact List.disjoint_left.mpr fun _ hp hq => hjk ((owner hp).2.symm.trans (owner hq).2)
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => row i, List.Pairwise.imp (R := (· ≠ ·)) ?_ List.nodup_range⟩
  intro i j hij
  apply List.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hq
  exact hij ((owner ha).1.symm.trans (owner hb).1)

private def covers (P Q : List Piece) : Prop :=
  Q ⊆ P ∧ ∀ v ∈ P.flatMap sites, (Q.flatMap sites).count v = 1

private theorem piece_sites (i j : ℕ) (t : Triple) :
    sites (piece i j t) = (sites t).map (place i j) := rfl

private theorem global_cover {m n : ℕ} {T M : Board} (h : cellCover m n T M) :
    covers (assemble m n T) (assemble m n M) := by
  constructor
  · intro p hp
    obtain ⟨i, hi, j, hj, t, ht, rfl⟩ := assemble_mem.mp hp
    exact assemble_mem.mpr ⟨i, hi, j, hj, t, (h i hi j hj).1 ht, rfl⟩
  · intro v hv
    obtain ⟨p, hp, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨i, hi, j, hj, t, ht, rfl⟩ := assemble_mem.mp hp
    rw [piece_sites] at hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    exact (h i hi j hj).2 k (List.mem_flatMap.mpr ⟨t, ht, hk⟩)

private theorem filter_perm {A : Type} [DecidableEq A] {P Q : List A} (hs : Q ⊆ P)
    (hp : P.Nodup) (hq : Q.Nodup) : (P.filter (· ∈ Q)).Perm Q := by
  refine (List.perm_ext_iff_of_nodup (hp.filter _) hq).mpr fun a => ?_
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨hs h, h⟩⟩

private theorem local_cover {m n : ℕ} {T : Board} {Q : List Piece}
    (hp : (assemble m n T).Nodup) (hq : Q.Nodup) (hc : covers (assemble m n T) Q) :
    ∃ M, cellCover m n T M := by
  let M (i j : ℕ) := (T i j).filter fun t => decide (piece i j t ∈ Q)
  have eq : assemble m n M = (assemble m n T).filter (· ∈ Q) := by
    simp only [assemble, List.filter_flatMap, List.filter_map, M, Function.comp_def]
  have perm := (eq ▸ filter_perm hc.1 hp hq : (assemble m n M).Perm Q)
  refine ⟨M, fun i hi j hj => ⟨List.filter_sublist.subset, ?_⟩⟩
  intro k hk
  obtain ⟨t, ht, hk⟩ := List.mem_flatMap.mp hk
  rw [(perm.flatMap_right sites).count_eq]
  exact hc.2 _ (List.mem_flatMap.mpr ⟨piece i j t,
    assemble_mem.mpr ⟨i, hi, j, hj, t, ht, rfl⟩, by rw [piece_sites]; exact List.mem_map_of_mem hk⟩)

private abbrev red (p : Piece) := p.1
private abbrev green (p : Piece) := p.2.1
private abbrev blue (p : Piece) := p.2.2

private def names (P : List Piece) (f : Piece → Tag) := (P.map f).dedup

private def number (P : List Piece) (p : Piece) : Triple :=
  ((names P red).idxOf p.1, (names P green).idxOf p.2.1, (names P blue).idxOf p.2.2)

private def equalParts (P : List Piece) : Prop :=
  (names P green).length = (names P red).length ∧ (names P blue).length = (names P red).length

private def numbered (P : List Piece) : Instance := ((names P red).length, P.map (number P))

private theorem mem_names {P : List Piece} {p : Piece} (hp : p ∈ P) (f : Piece → Tag) :
    f p ∈ names P f := List.mem_dedup.mpr (List.mem_map_of_mem hp)

private theorem numbered_ok {P : List Piece} (hd : P.Nodup) (he : equalParts P) :
    ThreeDimensionalMatching.WellFormed (numbered P) ∧ (numbered P).2.Nodup := by
  constructor
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    have h (f : Piece → Tag) := List.idxOf_lt_length_of_mem (mem_names hp f)
    exact ⟨h red, (h green).trans_eq he.1, (h blue).trans_eq he.2⟩
  · refine (List.nodup_map_iff_inj_on hd).mpr ?_
    intro p hp q _ h
    simp only [number, Prod.mk.injEq] at h
    exact Prod.ext ((List.idxOf_inj (mem_names hp red)).mp h.1)
      (Prod.ext ((List.idxOf_inj (mem_names hp green)).mp h.2.1)
        ((List.idxOf_inj (mem_names hp blue)).mp h.2.2))

private theorem numbered_perm {K L : List Tag} (hK : K.Nodup) (hs : L ⊆ K) :
    L.Perm K ↔ (L.map K.idxOf).Perm (List.range K.length) := by
  have hi : (K.map K.idxOf).Perm (List.range K.length) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_map_iff_inj_on hK).mpr ?_)
      List.nodup_range).mpr
    · intro a
      rw [List.mem_range]
      constructor
      · intro ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact List.idxOf_lt_length_of_mem hb
      · intro ha
        exact List.mem_map.mpr ⟨K[a], List.getElem_mem ha, hK.idxOf_getElem a ha⟩
    · exact fun _ h _ _ => (List.idxOf_inj h).mp
  refine ⟨fun h => (h.map _).trans hi, fun h => ?_⟩
  let g (i : ℕ) := K.getD i (0,0,0)
  have hg (U : List Tag) (hu : U ⊆ K) : (U.map K.idxOf).map g = U := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id U)
    intro a ha
    have hk := List.idxOf_lt_length_of_mem (hu ha)
    simp only [g, Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some, List.getElem_idxOf hk, id_eq]
  have hh := (h.trans hi.symm).map g
  rwa [hg L hs, hg K (fun _ he => he)] at hh

private theorem coordinate_iff {M : List Triple} {n : ℕ} (f : Triple → ℕ) (hd : M.Nodup)
    (hb : ∀ t ∈ M, f t < n) : (∀ i < n, ∃! t ∈ M, f t = i) ↔ (M.map f).Perm (List.range n) := by
  constructor
  · intro h
    apply (List.perm_ext_iff_of_nodup ((List.nodup_map_iff_inj_on hd).mpr ?_)
      List.nodup_range).mpr
    · intro i
      rw [List.mem_range, List.mem_map]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact hb t ht
      · exact fun hi => (h i hi).exists
    · intro t ht u hu he
      exact (h _ (hb u hu)).unique ⟨ht, he⟩ ⟨hu, rfl⟩
  · intro h i hi
    obtain ⟨t, ht, he⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_range.mpr hi))
    refine ⟨t, ⟨ht, he⟩, fun u hu => ?_⟩
    exact (List.nodup_map_iff_inj_on hd).mp (h.nodup_iff.mpr List.nodup_range)
      u hu.1 t ht (hu.2.trans he.symm)

private def partPerm (P Q : List Piece) : Prop :=
  (Q.map red).Perm (names P red) ∧ (Q.map green).Perm (names P green) ∧
    (Q.map blue).Perm (names P blue)

private theorem parts_match {P Q : List Piece} (hd : P.Nodup) (he : equalParts P)
    (hs : Q.Sublist P) : partPerm P Q ↔
    ((Q.map (number P)).length = (numbered P).1 ∧
    (∀ i < (numbered P).1, ∃! t ∈ Q.map (number P), t.1 = i) ∧
    (∀ i < (numbered P).1, ∃! t ∈ Q.map (number P), t.2.1 = i) ∧
    ∀ i < (numbered P).1, ∃! t ∈ Q.map (number P), t.2.2 = i) := by
  obtain ⟨hw, hn⟩ := numbered_ok hd he
  have hm := hs.map (number P)
  have hd' := hn.sublist hm
  have coord (f : Piece → Tag) (g : Triple → ℕ)
      (hg : ∀ p, g (number P p) = (names P f).idxOf (f p))
      (hc : (names P f).length = (numbered P).1) :
      (Q.map f).Perm (names P f) ↔
        ((Q.map (number P)).map g).Perm (List.range (numbered P).1) := by
    have sub : Q.map f ⊆ names P f := by
      intro a h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      exact mem_names (hs.subset ht) f
    rw [numbered_perm (K := names P f) (List.nodup_dedup _) sub, hc, List.map_map, List.map_map]
    simp only [Function.comp_def, hg]
  rw [coordinate_iff _ hd' (fun t ht => (hw t (hm.subset ht)).1),
      coordinate_iff _ hd' (fun t ht => (hw t (hm.subset ht)).2.1),
      coordinate_iff _ hd' (fun t ht => (hw t (hm.subset ht)).2.2),
      ← coord red Prod.fst (fun _ => rfl) rfl,
      ← coord green (·.2.1) (fun _ => rfl) he.1, ← coord blue (·.2.2) (fun _ => rfl) he.2]
  exact ⟨fun h => ⟨by simpa [numbered] using h.1.length_eq, h⟩, And.right⟩

private theorem parts_cover {P Q : List Piece} (hc : ∀ p ∈ P, colored color p)
    (hs : Q ⊆ P) : partPerm P Q ↔ covers P Q := by
  have axisCount (f : Piece → Tag) (k : ℕ) (h : ∀ p ∈ P, color (f p) = k)
      (hf : ∀ p ∈ P, (sites p).filter (fun x => decide (color x = k)) = [f p]) :
      (Q.map f).Perm (names P f) ↔ ∀ p ∈ P, (Q.flatMap sites).count (f p) = 1 := by
    have eq (L : List Piece) (hl : L ⊆ P) :
        (L.flatMap sites).filter (fun x => decide (color x = k)) = L.map f := by
      induction L with
      | nil => rfl
      | cons t L ih =>
        rw [List.flatMap_cons, List.filter_append, hf t (hl List.mem_cons_self),
          ih (fun _ hm => hl (List.mem_cons_of_mem _ hm))]
        rfl
    have cnt (p : Piece) (hp : p ∈ P) : (Q.map f).count (f p) = (Q.flatMap sites).count (f p) := by
      rw [← eq Q hs, List.count_filter (p := fun x => decide (color x = k)) (a := f p)
        (decide_eq_true (h p hp))]
    have nd : (names P f).Nodup := List.nodup_dedup _
    constructor
    · intro hq p hp
      rw [← cnt _ hp, hq.count_eq, List.count_eq_one_of_mem nd (mem_names hp _)]
    · intro hq
      apply List.perm_iff_count.mpr
      intro a
      by_cases ha : a ∈ names P f
      · rw [List.count_eq_one_of_mem nd ha]
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ha)
        rw [cnt p hp, hq p hp]
      · rw [List.count_eq_zero_of_not_mem ha, List.count_eq_zero_of_not_mem]
        intro he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact ha (mem_names (hs hp) _)
  have colors (p : Piece) (hp : p ∈ P) := hc p hp
  unfold partPerm
  rw [axisCount red 0 (fun p hp => (hc p hp).1) (by
      intro p hp; obtain ⟨a,b,c⟩ := colors p hp; simp [sites, a,b,c,red]),
    axisCount green 1 (fun p hp => (hc p hp).2.1) (by
      intro p hp; obtain ⟨a,b,c⟩ := colors p hp; simp [sites, a,b,c,green]),
    axisCount blue 2 (fun p hp => (hc p hp).2.2) (by
      intro p hp; obtain ⟨a,b,c⟩ := colors p hp; simp [sites, a,b,c,blue])]
  constructor
  · rintro ⟨ha,hb,hd⟩
    refine ⟨hs, fun v hv => ?_⟩
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp hv
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    exacts [ha p hp, hb p hp, hd p hp]
  · intro h
    exact ⟨fun p hp => h.2 _ (List.mem_flatMap.mpr ⟨p, hp, by simp [red, sites]⟩),
      fun p hp => h.2 _ (List.mem_flatMap.mpr ⟨p, hp, by simp [green, sites]⟩),
      fun p hp => h.2 _ (List.mem_flatMap.mpr ⟨p, hp, by simp [blue, sites]⟩)⟩

private def panels (xs : List ℕ) (rows : List (List ℕ)) :=
  assemble rows.length xs.length (tiles rows.length xs.length (switches xs rows))

private theorem grid_matching {xs : List ℕ} {rows : List (List ℕ)} (hn : 0 < xs.length) :
    grid xs rows ↔ equalParts (panels xs rows) ∧
      ThreeDimensionalMatchingFeasible (numbered (panels xs rows)) := by
  let P := panels xs rows
  have hd : P.Nodup := assemble_nodup _ _ _
  have hc : ∀ p ∈ P, colored color p := assemble_colored _
  constructor
  · intro hg
    obtain ⟨M, hm⟩ := write_grid hg
    let Q := assemble rows.length xs.length M
    have hcov : covers P Q := global_cover hm
    have hp := (parts_cover hc hcov.1).mpr hcov
    have eq : equalParts P := by
      have hr : Q.length = (names P red).length := by simpa using hp.1.length_eq
      have h₁ : Q.length = (names P green).length := by simpa using hp.2.1.length_eq
      have h₂ : Q.length = (names P blue).length := by simpa using hp.2.2.length_eq
      exact ⟨h₁.symm.trans hr, h₂.symm.trans hr⟩
    have hq : Q.Nodup := List.Nodup.of_map red (hp.1.nodup_iff.mpr (List.nodup_dedup _))
    have hperm := filter_perm hcov.1 hd hq
    let S := P.filter (· ∈ Q)
    have hS : S.Sublist P := List.filter_sublist
    have ps : partPerm P S := ⟨(hperm.map red).trans hp.1, (hperm.map green).trans hp.2.1,
      (hperm.map blue).trans hp.2.2⟩
    exact ⟨eq, S.map (number P), hS.map _, (parts_match hd eq hS).mp ps⟩
  · rintro ⟨he, L, hs, hl⟩
    obtain ⟨Q, hQ, rfl⟩ := List.sublist_map_iff.mp hs
    have hcov := (parts_cover hc hQ.subset).mp ((parts_match hd he hQ).mpr hl)
    obtain ⟨M, hM⟩ := local_cover (T := tiles rows.length xs.length (switches xs rows))
      (m := rows.length) (n := xs.length) hd (hd.sublist hQ) hcov
    exact read_grid hn hM

/-! ### Straight-line incidence drawing

Each tile lies in its own square of side 45400. Only the port sites lie on the boundary.
The centers of the triples in the two main tiles are computed on the original triangular
lattice, before the eight ports move to the interface between squares.
-/

private abbrev LPoint := ℕ × ℕ

private def rawPoint (k : ℕ) : LPoint :=
  let p := lattice.getD k (0,0)
  (20600 + 300 * p.1, 20600 + 300 * p.2)

private def site (k : ℕ) : LPoint :=
  match k with
  | 0 => (22100,0)
  | 1 => (23000,0)
  | 2 => (0,22100)
  | 3 => (0,23000)
  | 4 => (22100,45400)
  | 5 => (23000,45400)
  | 6 => (45400,22100)
  | 7 => (45400,23000)
  | 223 => (22500,22200)
  | 224 => (22500,23200)
  | 225 => (22500,23201)
  | k => rawPoint k

private def pole (t : Triple) : LPoint :=
  if t.1 = 223 then (if t.2.1 % 2 = 0 then 22100 else 23000, 22700) else
  let a := rawPoint t.1
  let b := rawPoint t.2.1
  let c := rawPoint t.2.2
  ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)

private def area (a b c : LPoint) : ℤ :=
  (b.1 - (a.1 : ℤ)) * (c.2 - (a.2 : ℤ)) - (c.1 - (a.1 : ℤ)) * (b.2 - (a.2 : ℤ))

private def apart (a b c d : LPoint) : Bool :=
  max a.1 b.1 < min c.1 d.1 || max a.2 b.2 < min c.2 d.2

private def beside (a b c d : LPoint) : Bool := 0 < area a b c * area a b d

private def fork (o a b : LPoint) : Bool :=
  area o a b ≠ 0 || (a.1 - (o.1 : ℤ)) * (b.1 - (o.1 : ℤ)) < 0 ||
    (a.2 - (o.2 : ℤ)) * (b.2 - (o.2 : ℤ)) < 0

private def cuts (t u : Triple) (k l : ℕ) : Bool :=
  if t = u then if k = l then decide (pole t ≠ site k) else fork (pole t) (site k) (site l)
  else if k = l then fork (site k) (pole t) (pole u)
  else apart (pole t) (site k) (pole u) (site l) || apart (pole u) (site l) (pole t) (site k) ||
    beside (pole t) (site k) (pole u) (site l) || beside (pole u) (site l) (pole t) (site k)

private def tidy (T : List Triple) : Bool :=
  T.all fun t => (0 < (pole t).1 && (pole t).1 < 45400 &&
    0 < (pole t).2 && (pole t).2 < 45400) &&
      (sites t).all fun k => k < 226 && T.all fun u => (sites u).all fun l => cuts t u k l

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
-- The kernel checks all pairs of incident segments, including those in the same star.
private theorem tidy_pass : tidy passTile = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
-- The addition tile uses a different set of stars on the same lattice.
private theorem tidy_add : tidy addTile = true := by decide +kernel

private theorem tidy_tiles (m n : ℕ) (h : ℕ → ℕ → Bool) (i j : ℕ) :
    tidy (tiles m n h i j) = true := by
  have ht (b : Bool) : tidy (tile b) = true := by
    cases b
    · exact tidy_pass
    · exact tidy_add
  unfold tiles Caps
  split_ifs <;> first | exact ht _ | (dsimp only; decide +kernel) | decide +kernel

private def offset (i j : ℕ) (p : LPoint) : XY :=
  ((45400 : ℝ) * j + p.1, (45400 : ℝ) * i + p.2)

private def det (a b c : XY) := (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

private theorem area_offset (i j : ℕ) (a b c : LPoint) :
    det (offset i j a) (offset i j b) (offset i j c) = (area a b c : ℝ) := by
  simp only [det, offset, area, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; ring

private theorem det_along {a b q : XY} (h : q ∈ SimpleGraph.Segment a b) (c d : XY) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, det c d q = (1 - t) * det c d a + t * det c d b := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  refine ⟨t, ⟨ht, ht'⟩, ?_⟩
  unfold det
  rw [hx, hy]
  ring

private theorem det_zero {a b q : XY} (h : q ∈ SimpleGraph.Segment a b) : det a b q = 0 := by
  obtain ⟨t, _, ht⟩ := det_along h a b
  simp [ht, show det a b a = 0 by simp [det], show det a b b = 0 by simp [det]]

private theorem mix_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 - t) * x + t * y := by
  rcases ht.2.eq_or_lt with rfl | h
  · simpa
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hx) (mul_nonneg ht.1 hy.le)

private theorem no_side {i j : ℕ} {a b c d : LPoint} {q : XY}
    (h₁ : q ∈ SimpleGraph.Segment (offset i j a) (offset i j b))
    (h₂ : q ∈ SimpleGraph.Segment (offset i j c) (offset i j d)) (h : beside a b c d) : False := by
  obtain ⟨t, ht, he⟩ := det_along h₂ (offset i j a) (offset i j b)
  rw [det_zero h₁, area_offset, area_offset] at he
  have hs : 0 < (area a b c : ℝ) * (area a b d : ℝ) := by
    exact_mod_cast (of_decide_eq_true h : 0 < area a b c * area a b d)
  rcases mul_pos_iff.mp hs with ⟨hp, hp'⟩ | ⟨hn, hn'⟩
  · exact (mix_pos hp hp' ht).ne he
  · linarith only [mix_pos (neg_pos.mpr hn) (neg_pos.mpr hn') ht, he]

private theorem no_box {i j : ℕ} {a b c d : LPoint} {q : XY}
    (h₁ : q ∈ SimpleGraph.Segment (offset i j a) (offset i j b))
    (h₂ : q ∈ SimpleGraph.Segment (offset i j c) (offset i j d)) (h : apart a b c d) : False := by
  have sep {x y z w u v : ℝ} (h : max x y < min z w) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (hv : v ∈ Set.Icc (0 : ℝ) 1) : x + u * (y - x) < z + v * (w - z) := by
    have h₁ : x + u * (y - x) ≤ max x y := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]; nlinarith [hu.2]
      · rw [max_eq_left h]; nlinarith [hu.1]
    have h₂ : min z w ≤ z + v * (w - z) := by
      rcases le_total z w with h | h
      · rw [min_eq_left h]; nlinarith [hv.1]
      · rw [min_eq_right h]; nlinarith [hv.2]
    exact h₁.trans_lt (h.trans_le h₂)
  obtain ⟨u, hu, hu', hx, hy⟩ := h₁
  obtain ⟨v, hv, hv', hx', hy'⟩ := h₂
  simp only [offset] at hx hy hx' hy'
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have hh : max (a.1 : ℝ) b.1 < min (c.1 : ℝ) d.1 := by exact_mod_cast h
    linarith only [hx, hx', sep hh ⟨hu, hu'⟩ ⟨hv, hv'⟩]
  · have hh : max (a.2 : ℝ) b.2 < min (c.2 : ℝ) d.2 := by exact_mod_cast h
    linarith only [hy, hy', sep hh ⟨hu, hu'⟩ ⟨hv, hv'⟩]

private theorem shared {i j : ℕ} {o a b : LPoint} {q : XY}
    (h₁ : q ∈ SimpleGraph.Segment (offset i j o) (offset i j a))
    (h₂ : q ∈ SimpleGraph.Segment (offset i j o) (offset i j b)) (h : fork o a b) :
    q = offset i j o := by
  have hdet := det_zero h₁
  obtain ⟨s, hs, _, hx, hy⟩ := h₁
  obtain ⟨t, ht, _, hx', hy'⟩ := h₂
  rcases hs.eq_or_lt with h₀ | hs
  · subst s; exact Prod.ext (by simpa using hx) (by simpa using hy)
  rcases ht.eq_or_lt with h₀ | ht
  · subst t; exact Prod.ext (by simpa using hx') (by simpa using hy')
  have opposite {x y : ℝ} (he : s * x = t * y) (hn : x * y < 0) : False := by
    rcases mul_neg_iff.mp hn with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · linarith only [he, mul_pos hs h₀, mul_neg_of_pos_of_neg ht h₁]
    · linarith only [he, mul_neg_of_pos_of_neg hs h₀, mul_pos ht h₁]
  simp only [fork, Bool.or_eq_true, decide_eq_true_eq] at h
  exfalso
  rcases h with (ha | hb) | hc
  · have eq : det (offset i j o) (offset i j a) q = t * (area o a b : ℝ) := by
      rw [← area_offset i j]
      unfold det; rw [hx', hy']; ring
    exact mul_ne_zero ht.ne' (by exact_mod_cast ha) (eq.symm.trans hdet)
  · simp only [offset] at hx hx'
    apply opposite (x := (a.1 : ℝ) - o.1) (y := (b.1 : ℝ) - o.1) (by linarith only [hx, hx'])
    exact_mod_cast hb
  · simp only [offset] at hy hy'
    apply opposite (x := (a.2 : ℝ) - o.2) (y := (b.2 : ℝ) - o.2) (by linarith only [hy, hy'])
    exact_mod_cast hc

private def dotPos (v : Tag) := offset v.1 v.2.1 (site v.2.2)

private def back (i j : ℕ) (v : Tag) :=
  if i = v.1 ∧ j = v.2.1 then v.2.2 else v.2.2 + 4

private def hubPos (p : Piece) : XY :=
  let i := p.1.1
  let j := p.1.2.1
  offset i j (pole (back i j p.1, back i j p.2.1, back i j p.2.2))

private theorem back_place (i j k : ℕ) : back i j (place i j k) = k := by
  unfold place
  split_ifs <;> simp [back] <;> omega

private theorem hub_piece (i j : ℕ) (t : Triple) (h : 8 ≤ t.1) :
    hubPos (piece i j t) = offset i j (pole t) := by
  have h₁ := congrArg Prod.fst (piece_owner (i := i) (j := j) h)
  have h₂ := congrArg (fun p : Tag => p.2.1) (piece_owner (i := i) (j := j) h)
  change (piece i j t).1.2.1 = j at h₂
  change (piece i j t).1.1 = i at h₁
  simp only [hubPos, h₁, h₂]
  simp only [piece, back_place]

private theorem dot_place (i j k : ℕ) : dotPos (place i j k) = offset i j (site k) := by
  by_cases hk : k < 8
  · interval_cases k <;> norm_num [place, dotPos, offset, site] <;> ring
  · unfold place; split_ifs <;> first | rfl | omega

private theorem in_square {i j : ℕ} {a b : LPoint} {q : XY}
    (ha : 0 < a.1 ∧ a.1 < 45400 ∧ 0 < a.2 ∧ a.2 < 45400)
    (hb : b.1 ≤ 45400 ∧ b.2 ≤ 45400)
    (hp : q ∈ SimpleGraph.Segment (offset i j a) (offset i j b)) :
    ((45400 : ℝ) * j ≤ q.1 ∧ q.1 ≤ 45400 * j + 45400 ∧ 45400 * i ≤ q.2 ∧
      q.2 ≤ 45400 * i + 45400) ∧ (q ≠ offset i j b → 45400 * j < q.1 ∧
      q.1 < 45400 * j + 45400 ∧ 45400 * i < q.2 ∧ q.2 < 45400 * i + 45400) := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hp
  have bound {a b : ℕ} (u : ℝ) (h₁ : 0 < a) (h₂ : a < 45400) (h₃ : b ≤ 45400) :
      let y := u + a + t * (u + b - (u + a))
      (u ≤ y ∧ y ≤ u + 45400) ∧ (t < 1 → u < y ∧ y < u + 45400) := by
    have lo : (0 : ℝ) < a := by exact_mod_cast h₁
    have hi : (a : ℝ) < 45400 := by exact_mod_cast h₂
    have he : (b : ℝ) ≤ 45400 := by exact_mod_cast h₃
    have hn : (0 : ℝ) ≤ b := by positivity
    dsimp only
    have strict (h : t < 1) : u < u + a + t * (u + b - (u + a)) ∧
        u + a + t * (u + b - (u + a)) < u + 45400 := by
      constructor
      · linarith only [mul_pos (sub_pos.mpr h) lo, mul_nonneg ht hn]
      · linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hi),
          mul_nonneg ht (sub_nonneg.mpr he)]
    refine ⟨?_, strict⟩
    rcases ht'.eq_or_lt with e | h
    · rw [e]; constructor <;> linarith
    · exact ⟨(strict h).1.le, (strict h).2.le⟩
  obtain ⟨a₁, a₂, a₃, a₄⟩ := ha
  have f := bound (45400 * j) a₁ a₂ hb.1
  have g := bound (45400 * i) a₃ a₄ hb.2
  refine ⟨?_, fun he => ?_⟩
  · rw [hx, hy]; exact ⟨f.1.1, f.1.2, g.1⟩
  · have h : t < 1 := ht'.lt_of_ne fun h => he (Prod.ext (by simpa [h] using hx)
        (by simpa [h] using hy))
    rw [hx, hy]; exact ⟨(f.2 h).1, (f.2 h).2, g.2 h⟩

private theorem square_owner {i j u v : ℕ} {p : XY}
    (h : 45400 * j < p.1 ∧ p.1 < 45400 * j + 45400 ∧
      45400 * i < p.2 ∧ p.2 < 45400 * i + 45400)
    (h' : 45400 * v ≤ p.1 ∧ p.1 ≤ 45400 * v + 45400 ∧
      45400 * u ≤ p.2 ∧ p.2 ≤ 45400 * u + 45400) : i = u ∧ j = v := by
  have eq {a b : ℕ} {x : ℝ} (ha : 45400 * a < x) (ha' : x < 45400 * a + 45400)
      (hb : 45400 * b ≤ x) (hb' : x ≤ 45400 * b + 45400) : a = b := by
    rcases lt_trichotomy a b with e | e | e
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast e
      linarith
    · exact e
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast e
      linarith
  exact ⟨eq h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2, eq h.1 h.2.1 h'.1 h'.2.1⟩

private theorem site_bound {k : ℕ} (hk : k < 226) :
    (site k).1 ≤ 45400 ∧ (site k).2 ≤ 45400 := by
  have h : ∀ l ∈ List.range 226, (site l).1 ≤ 45400 ∧ (site l).2 ≤ 45400 := by decide +kernel
  exact h k (List.mem_range.mpr hk)

private theorem tidy_info {T : List Triple} (h : tidy T) {t : Triple} (ht : t ∈ T)
    {k : ℕ} (hk : k ∈ sites t) :
    (0 < (pole t).1 ∧ (pole t).1 < 45400 ∧ 0 < (pole t).2 ∧ (pole t).2 < 45400) ∧
    k < 226 ∧ ∀ u ∈ T, ∀ l ∈ sites u, cuts t u k l := by
  simp only [tidy, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩, hh⟩ := h t ht
  exact ⟨⟨h₁,h₂,h₃,h₄⟩, hh k hk⟩

private theorem cell_meet {T : List Triple} (h : tidy T) {t u : Triple} (ht : t ∈ T) (hu : u ∈ T)
    {k l : ℕ} (hk : k ∈ sites t) (hl : l ∈ sites u) {i j : ℕ} {q : XY}
    (h₁ : q ∈ SimpleGraph.Segment (offset i j (pole t)) (offset i j (site k)))
    (h₂ : q ∈ SimpleGraph.Segment (offset i j (pole u)) (offset i j (site l)))
    (hne : t ≠ u ∨ k ≠ l) :
    (t = u ∧ q = offset i j (pole t)) ∨ (k = l ∧ q = offset i j (site k)) := by
  have he := (tidy_info h ht hk).2.2 u hu l hl
  unfold cuts at he
  split at he <;> rename_i eq
  · subst u
    rw [ite_eq_right (hne.resolve_left (by simp))] at he
    exact Or.inl ⟨rfl, shared h₁ h₂ he⟩
  split at he <;> rename_i hh
  · subst l
    exact Or.inr ⟨rfl, shared (Sheet.on_segment h₁) (Sheet.on_segment h₂) he⟩
  simp only [Bool.or_eq_true] at he
  exfalso
  rcases he with ((he | he) | he) | he
  exacts [no_box h₁ h₂ he, no_box h₂ h₁ he, no_side h₁ h₂ he, no_side h₂ h₁ he]

private structure Diagram (P : List Piece) : Prop where
  separated : ∀ t ∈ P, ∀ a ∈ sites t, hubPos t ≠ dotPos a
  meet : ∀ t ∈ P, ∀ a ∈ sites t, ∀ u ∈ P, ∀ b ∈ sites u, t ≠ u ∨ a ≠ b →
    ∀ q, q ∈ SimpleGraph.Segment (hubPos t) (dotPos a) →
      q ∈ SimpleGraph.Segment (hubPos u) (dotPos b) →
      (t = u ∧ q = hubPos t) ∨ (a = b ∧ q = dotPos a)

private theorem dot_inj {i j u v k l : ℕ} (hk : k < 226) (hl : l < 226)
    (he : offset i j (site k) = offset u v (site l)) : place i j k = place u v l := by
  let good (a : Tag) := a.2.2 < 226 ∧ (a.2.2 < 4 ∨ 8 ≤ a.2.2)
  have ok (i j k : ℕ) (hk : k < 226) : good (place i j k) := by
    unfold good place; split_ifs <;> dsimp only <;> omega
  have bound : ∀ k ∈ List.range 226, (k < 4 ∨ 8 ≤ k) →
      (site k).1 < 45400 ∧ (site k).2 < 45400 := by decide +kernel
  have key (a b : Tag) (ha : good a) (hb : good b) (h : dotPos a = dotPos b) : a = b := by
    have i₁ := List.mem_range.mpr ha.1
    have i₂ := List.mem_range.mpr hb.1
    obtain ⟨x₁, y₁⟩ := bound _ i₁ ha.2
    obtain ⟨x₂, y₂⟩ := bound _ i₂ hb.2
    have ex : 45400 * a.2.1 + (site a.2.2).1 = 45400 * b.2.1 + (site b.2.2).1 := by
      have e := congrArg Prod.fst h
      simp only [dotPos, offset] at e
      exact_mod_cast e
    have ey : 45400 * a.1 + (site a.2.2).2 = 45400 * b.1 + (site b.2.2).2 := by
      have e := congrArg Prod.snd h
      simp only [dotPos, offset] at e
      exact_mod_cast e
    have nd : ((List.range 226).map site).Nodup := by decide +kernel
    exact Prod.ext (by omega) (Prod.ext (by omega)
      ((List.nodup_map_iff_inj_on List.nodup_range).mp nd _ i₁ _ i₂
        (Prod.ext (by omega) (by omega))))
  exact key _ _ (ok i j k hk) (ok u v l hl) (by rw [dot_place, dot_place, he])

private theorem drawn (m n : ℕ) (h : ℕ → ℕ → Bool) : Diagram (assemble m n (tiles m n h)) := by
  let T := tiles m n h
  have hp {i j : ℕ} {t : Triple} (ht : t ∈ T i j) :
      hubPos (piece i j t) = offset i j (pole t) :=
    hub_piece i j t ((local_facts (m := m) (n := n) h i j).2 t ht).1
  constructor
  · intro p hmem a ha
    obtain ⟨i, _, j, _, t, ht, rfl⟩ := assemble_mem.mp hmem
    rw [piece_sites] at ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    rw [hp ht, dot_place]
    have hc := (tidy_info (tidy_tiles m n h i j) ht hk).2.2 t ht k hk
    simp only [cuts, ↓reduceIte, decide_eq_true_eq] at hc
    intro he
    simp only [offset, Prod.mk.injEq, add_right_inj, Nat.cast_inj] at he
    exact hc (Prod.ext he.1 he.2)
  · intro p hmem a ha r hr b hb hn q hq hq'
    obtain ⟨i, _, j, _, t, ht, rfl⟩ := assemble_mem.mp hmem
    obtain ⟨u, _, v, _, s, hs, rfl⟩ := assemble_mem.mp hr
    rw [piece_sites] at ha hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
    rw [hp ht, dot_place] at hq
    rw [hp hs, dot_place] at hq'
    rw [hp ht, dot_place]
    by_cases he : i = u ∧ j = v
    · obtain ⟨rfl, rfl⟩ := he
      have ne : t ≠ s ∨ k ≠ l := by
        by_contra! hc
        obtain ⟨rfl, rfl⟩ := hc
        simp at hn
      exact (cell_meet (tidy_tiles m n h i j) ht hs hk hl hq hq' ne).imp
        (fun a => ⟨congrArg _ a.1, a.2⟩) (fun a => ⟨congrArg _ a.1, a.2⟩)
    · obtain ⟨h₁, h₂, _⟩ := tidy_info (tidy_tiles m n h i j) ht hk
      obtain ⟨h₃, h₄, _⟩ := tidy_info (tidy_tiles m n h u v) hs hl
      obtain ⟨r₁, r₂⟩ := in_square h₁ (site_bound h₂) hq
      obtain ⟨r₃, r₄⟩ := in_square h₃ (site_bound h₄) hq'
      have qa : q = offset i j (site k) := by
        by_contra h'
        exact he (square_owner (r₂ h') r₃)
      have qb : q = offset u v (site l) := by
        by_contra h'
        obtain ⟨e, f⟩ := square_owner (r₄ h') r₁
        exact he ⟨e.symm, f.symm⟩
      exact Or.inr ⟨dot_inj h₂ h₄ (qa.symm.trans qb), qa⟩

private def hubId (P : List Piece) (p : Piece) := 3 * (names P red).length + P.idxOf p

private def dotId (P : List Piece) (a : Tag) :=
  let q := (names P red).length
  if color a = 0 then (names P red).idxOf a
  else if color a = 1 then q + (names P green).idxOf a else 2 * q + (names P blue).idxOf a

private def locate (P : List Piece) (i : ℕ) : XY :=
  let q := (names P red).length
  if i < q then dotPos ((names P red).getD i default)
  else if i < 2 * q then dotPos ((names P green).getD (i - q) default)
  else if i < 3 * q then dotPos ((names P blue).getD (i - 2 * q) default)
  else hubPos (P.getD (i - 3 * q) default)

private theorem read_index {A : Type} [DecidableEq A] [Inhabited A] {L : List A} {a : A}
    (ha : a ∈ L) : L.getD (L.idxOf a) default = a := by
  have h := List.idxOf_lt_length_of_mem ha
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some,
    List.getElem_idxOf h]

private theorem locate_hub {P : List Piece} {p : Piece} (hp : p ∈ P) :
    locate P (hubId P p) = hubPos p := by
  unfold hubId locate
  dsimp only
  split_ifs <;> first | omega | simp only [Nat.add_sub_cancel_left, read_index hp]

private theorem locate_dot {P : List Piece} (he : equalParts P)
    (hc : ∀ p ∈ P, colored color p) {p : Piece} (hp : p ∈ P) {a : Tag} (ha : a ∈ sites p) :
    locate P (dotId P a) = dotPos a := by
  obtain ⟨h₀, h₁, h₂⟩ := hc p hp
  obtain ⟨hg, hb⟩ := he
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · have h := List.idxOf_lt_length_of_mem (mem_names hp red)
    simp only [dotId, h₀, ↓reduceIte, locate]
    rw [ite_eq_left h, read_index (mem_names hp red)]
  · have h := (List.idxOf_lt_length_of_mem (mem_names hp green)).trans_eq hg
    change (names P green).idxOf p.2.1 < _ at h
    simp only [dotId, h₁, one_ne_zero, ↓reduceIte, locate]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      read_index (mem_names hp green)]
  · have h := (List.idxOf_lt_length_of_mem (mem_names hp blue)).trans_eq hb
    change (names P blue).idxOf p.2.2 < _ at h
    simp only [dotId, h₂, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, locate]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, read_index (mem_names hp blue)]

private theorem represent {P : List Piece} (hd : P.Nodup) (hc : ∀ p ∈ P, colored color p)
    {i j : ℕ} (h : rel (numbered P) i j) :
    ∃ p ∈ P, ∃ a ∈ sites p, i = hubId P p ∧ j = dotId P a := by
  obtain ⟨k, hk, hi, hj⟩ := (rel_iff _ _ _).mp h
  change k < (P.map (number P)).length at hk
  have hk' : k < P.length := by simpa using hk
  have hp := List.getElem_mem hk'
  obtain ⟨h₀,h₁,h₂⟩ := hc _ hp
  have hh : i = hubId P P[k] := by rw [hubId, hd.idxOf_getElem k hk']; exact hi
  simp only [numbered, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some, List.getElem_map, number] at hj
  rcases hj with h | h | h
  · exact ⟨_, hp, P[k].1, by simp [sites], hh, by simpa [dotId, h₀] using h⟩
  · exact ⟨_, hp, P[k].2.1, by simp [sites], hh, by simpa [dotId, h₁] using h⟩
  · exact ⟨_, hp, P[k].2.2, by simp [sites], hh, by simpa [dotId, h₂] using h⟩

private theorem endpoint_mem {p a q : XY} (h : q = p ∨ q = a) : q ∈ SimpleGraph.Segment p a := by
  rcases h with rfl | rfl
  · exact ⟨0, le_rfl, zero_le_one, by simp, by simp⟩
  · exact ⟨1, zero_le_one, le_rfl, by simp, by simp⟩

private theorem Diagram.planar {P : List Piece} (D : Diagram P)
    (hc : ∀ p ∈ P, colored color p) (hd : P.Nodup) (he : equalParts P)
    (hm : ThreeDimensionalMatchingFeasible (numbered P)) :
    (incidenceGraph (numbered P)).IsPlanar := by
  let V := Fin (vertices (numbered P))
  let f (v : V) := locate P v.val
  let G := incidenceGraph (numbered P)
  have arc (v w : V) (h : G.Adj v w) :
      ∃ p ∈ P, ∃ a ∈ sites p, (v.val = hubId P p ∧ w.val = dotId P a) ∨
        (w.val = hubId P p ∧ v.val = dotId P a) := by
    rcases ((linked_iff _ _ _).mpr h).2 with h | h
    · obtain ⟨p,hp,a,ha,h⟩ := represent hd hc h
      exact ⟨p,hp,a,ha,Or.inl h⟩
    · obtain ⟨p,hp,a,ha,h⟩ := represent hd hc h
      exact ⟨p,hp,a,ha,Or.inr h⟩
  have node (v : V) : ∃ p ∈ P, ∃ a ∈ sites p,
      (v.val = hubId P p ∧ f v = hubPos p) ∨ (v.val = dotId P a ∧ f v = dotPos a) := by
    obtain ⟨w,hw⟩ := incident _ (numbered_ok hd he).1 hm v
    obtain ⟨p,hp,a,ha,h⟩ := arc v w hw
    refine ⟨p,hp,a,ha,?_⟩
    rcases h with h | h
    · exact Or.inl ⟨h.1, by unfold f; rw [h.1, locate_hub hp]⟩
    · exact Or.inr ⟨h.2, by unfold f; rw [h.2, locate_dot he hc hp ha]⟩
  have inj : Function.Injective f := by
    intro v w hvw
    obtain ⟨p,hp,a,ha,hv⟩ := node v
    obtain ⟨u,hu,b,hb,hw⟩ := node w
    have pv : f v ∈ SimpleGraph.Segment (hubPos p) (dotPos a) :=
      endpoint_mem (hv.imp And.right And.right)
    have pw : f v ∈ SimpleGraph.Segment (hubPos u) (dotPos b) :=
      hvw.symm ▸ endpoint_mem (hw.imp And.right And.right)
    have n₁ := D.separated _ hp _ ha
    have n₂ := D.separated _ hu _ hb
    apply Fin.ext
    by_cases e : p = u ∧ a = b
    · obtain ⟨rfl,rfl⟩ := e
      rcases hv with hv | hv <;> rcases hw with hw | hw <;> grind
    have hit := D.meet _ hp _ ha _ hu _ hb (not_and_or.mp e) _ pv pw
    rcases hit with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rcases hv with hv | hv <;>
      rcases hw with hw | hw <;> grind
  have segment (v w : V) (h : G.Adj v w) : ∃ p ∈ P, ∃ a ∈ sites p,
      SimpleGraph.Segment (f v) (f w) = SimpleGraph.Segment (hubPos p) (dotPos a) ∧
      ({f v, f w} : Set XY) = {hubPos p, dotPos a} := by
    obtain ⟨p,hp,a,ha,h⟩ := arc v w h
    refine ⟨p,hp,a,ha,?_⟩
    unfold f
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂,locate_hub hp, locate_dot he hc hp ha]
    · exact ⟨rfl, rfl⟩
    · exact ⟨Set.Subset.antisymm (fun _ => Sheet.on_segment) (fun _ => Sheet.on_segment),
        Set.pair_comm _ _⟩
  refine Or.inr ⟨f, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  intro v w x y h₁ h₂ hne
  obtain ⟨p,hp,a,ha,sp,ep⟩ := segment _ _ h₁
  obtain ⟨u,hu,b,hb,su,eu⟩ := segment _ _ h₂
  rw [sp, su, ep, eu]
  have ne : p ≠ u ∨ a ≠ b := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    apply hne
    ext i
    have eq : f i ∈ ({f v, f w} : Set XY) ↔ f i ∈ ({f x, f y} : Set XY) := by rw [ep, eu]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, inj.eq_iff] using eq
  intro q hq
  rcases D.meet _ hp _ ha _ hu _ hb ne q hq.1 hq.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

private theorem grid_planar {xs : List ℕ} {rows : List (List ℕ)}
    (he : equalParts (panels xs rows))
    (hm : ThreeDimensionalMatchingFeasible (numbered (panels xs rows))) :
    (incidenceGraph (numbered (panels xs rows))).IsPlanar :=
  (drawn _ _ _).planar (assemble_colored _) (assemble_nodup _ _ _) he hm

/-! ### The bitstring reduction -/

private def yesCase : Instance := (0, [])
private def noCase : Instance := (1, [])

open Classical in
private noncomputable def emit (P : List Piece) : Instance :=
  if equalParts P then numbered P else noCase

open Classical in
private noncomputable def compileGrid (I : ExactHittingSetInstance) : Instance :=
  let xs := I.2.flatten.dedup
  if ExactHittingSet.WellFormed I then
    if I.2.length = 0 then yesCase
    else if xs.length = 0 then noCase
    else emit (panels xs I.2)
  else noCase

private def accepted (I : Instance) := WellFormed I ∧ PlanarThreeDimensionalMatchingFeasible I

private theorem noCase_false : ¬accepted noCase := by
  rintro ⟨_, M, hs, hl, _⟩
  have h := hs.length_le
  simp only [noCase, List.length_nil] at h hl
  omega

private theorem yesCase_true : accepted yesCase := by
  have hp : (incidenceGraph yesCase).IsPlanar := Or.inl (by
    rintro ⟨i⟩
    exact Fin.elim0 (show Fin 0 from i))
  exact ⟨⟨by simp [ThreeDimensionalMatching.WellFormed, yesCase], by simp [yesCase], hp⟩,
    [], List.Sublist.refl _, rfl, by simp [yesCase]⟩

private theorem emit_iff {xs : List ℕ} {rows : List (List ℕ)} (hn : 0 < xs.length) :
    accepted (emit (panels xs rows)) ↔ grid xs rows := by
  rw [grid_matching hn]
  unfold emit
  split
  · rename_i he
    refine ⟨fun h => ⟨he, h.2⟩, fun h => ?_⟩
    obtain ⟨hw, hn⟩ := numbered_ok (assemble_nodup _ _ _) he
    exact ⟨⟨hw, hn, grid_planar he h.2⟩, h.2⟩
  · rename_i h
    exact iff_of_false noCase_false (fun e => h e.1)

private theorem compile_iff (I : ExactHittingSetInstance) :
    accepted (compileGrid I) ↔ ExactHittingSet.WellFormed I ∧ ExactHittingSetFeasible I := by
  by_cases hw : ExactHittingSet.WellFormed I
  · simp only [compileGrid, hw, ↓reduceIte, true_and]
    split
    · rename_i he
      have hempty := List.length_eq_zero_iff.mp he
      exact iff_of_true yesCase_true ⟨∅, by simp, by simp [hempty]⟩
    · rename_i hn
      rw [← grid_iff hw (List.nodup_dedup _) (fun _ => List.mem_dedup)]
      split
      · rename_i he
        refine iff_of_false noCase_false ?_
        rintro ⟨v, w, h⟩
        obtain ⟨h₀, h₁, _⟩ := h 0 (Nat.pos_of_ne_zero hn)
        rw [he, h₀] at h₁
        contradiction
      · exact emit_iff (Nat.pos_of_ne_zero (by assumption))
  · simp [compileGrid, hw, noCase_false]

section Compiler

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

-- In all three folds the state is at most the old state plus the latest encoded item.
private theorem listFold (f : List B × B → List B) (hf : PolyRaw f)
    (hle : ∀ c a, (bitEncode (f (c, a))).length ≤ (bitEncode (a :: c)).length) :
    PolyRaw fun p : List B × List B => p.2.foldl (fun c a => f (c, a)) p.1 := by
  refine PolyRaw.foldl hf Polynomial.X fun c l => ?_
  have bound (l c : List B) : (bitEncode (l.foldl (fun c a => f (c, a)) c)).length ≤
      (bitEncode c).length + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp
    | cons b l ih =>
      have h := hle c b
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      simp only [PolyRaw.encode_cons, List.length_append] at h ⊢
      omega
  rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
  exact (bound l c).trans (by omega)

private theorem rawReverse : PolyRaw fun l : List B => l.reverse := by
  have h := listFold (fun p : List B × B => p.2 :: p.1) (.cons .snd .fst) (fun _ _ => le_rfl)
  refine ((PolyRaw.nil.pair PolyRaw.id).comp h).congr fun l => ?_
  have rev (l a : List B) : l.foldl (fun c b => b :: c) a = l.reverse ++ a := by
    induction l generalizing a <;> simp_all [List.reverse_cons, List.append_assoc]
  simp only [rev, List.append_nil]

private theorem rawDedup [DecidableEq B]
    (he : Checks fun p : (List B × B) × B => p.1.2 = p.2) :
    PolyRaw fun l : List B => l.dedup := by
  let f (p : List B × B) := if p.2 ∈ p.1 then p.1 else p.2 :: p.1
  have hp : PolyRaw f := rawIf (checkMem .fst he) .fst (.cons .snd .fst)
  have h := listFold f hp (by
    intro c a
    unfold f
    split
    · change (bitEncode c).length ≤ _
      rw [PolyRaw.encode_cons, List.length_append]; omega
    · exact le_rfl)
  refine ((PolyRaw.nil.pair rawReverse).comp h).congr fun l => ?_
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, List.dedup_cons']

private theorem rawIndex : PolyRaw fun p : List Tag × Tag => p.1.idxOf p.2 := by
  let f (p : List Bool × Bool) := if p.2 then [] else false :: p.1
  have hf : PolyRaw f := PolyRaw.ite .snd .nil (.cons (.const false) .fst)
  have h := listFold f hf (by
    intro c a
    cases a <;> simp [f, PolyRaw.encode_cons, PolyRaw.encode_nil, PolyRaw.encode_bool])
  have mark : PolyRaw fun p : List Tag × Tag => p.1.map fun t => decide (t = p.2) := by
    raw_check
  refine (((PolyRaw.nil.pair (mark.comp rawReverse)).comp h).comp PolyRaw.length).congr ?_
  rintro ⟨l, t⟩
  simp only [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, List.idxOf_cons]
    by_cases he : a = t <;> simp [f, he, ih, beq_iff_eq]

private theorem rawNames {P : A → List Piece} {f : Piece → Tag} (hp : PolyRaw P) (hf : PolyRaw f) :
    PolyRaw fun a => names (P a) f := by
  have hd : PolyRaw (fun l : List Tag => l.dedup) := rawDedup (by raw_check)
  exact (hp.listMap (f := fun _ => f) (PolyRaw.snd.comp hf)).comp hd

private theorem rawNumbered : PolyRaw numbered := by
  have hr := rawNames (A := List Piece) (P := id) (f := red) PolyRaw.id .fst
  have hg := rawNames (A := List Piece) (P := id) (f := green) PolyRaw.id .snd_fst
  have hb := rawNames (A := List Piece) (P := id) (f := blue) PolyRaw.id .snd_snd
  refine (hr.comp .length).pair (PolyRaw.listMap (f := number) PolyRaw.id ?_)
  exact (((PolyRaw.fst.comp hr).pair (PolyRaw.snd.comp .fst)).comp rawIndex).pair
    ((((PolyRaw.fst.comp hg).pair (PolyRaw.snd.comp .snd_fst)).comp rawIndex).pair
      (((PolyRaw.fst.comp hb).pair (PolyRaw.snd.comp .snd_snd)).comp rawIndex))

private theorem rawEmit : PolyRaw emit := by
  have hr := rawNames (A := List Piece) (P := id) (f := red) PolyRaw.id .fst
  have hg := rawNames (A := List Piece) (P := id) (f := green) PolyRaw.id .snd_fst
  have hb := rawNames (A := List Piece) (P := id) (f := blue) PolyRaw.id .snd_snd
  have he : Checks equalParts := (checkEq (rawLen hg) (rawLen hr)).and
    (checkEq (rawLen hb) (rawLen hr))
  classical
  exact rawIf he rawNumbered (PolyRaw.const noCase)

private theorem rawRangeTwo {L : A → List B} (hl : PolyRaw L) :
    PolyRaw fun a => List.range ((L a).length + 2) := by
  simp only [List.range_succ]
  exact ((rawRange hl).append (.singleton (rawLen hl))).append
    (.singleton ((rawLen hl).comp .succ))

private abbrev MatrixInput := List ℕ × List (List ℕ)

private theorem rawTile : PolyRaw fun p : MatrixInput × ℕ × ℕ =>
    tiles p.1.2.length p.1.1.length (switches p.1.1 p.1.2) p.2.1 p.2.2 := by
  unfold tiles Caps tile switches
  simp only [decide_eq_true_eq]
  raw_check

private theorem rawPlace : PolyRaw fun p : (ℕ × ℕ) × ℕ => place p.1.1 p.1.2 p.2 := by
  have i : PolyRaw fun p : (ℕ × ℕ) × ℕ => p.1.1 := rawFst .fst
  have j : PolyRaw fun p : (ℕ × ℕ) × ℕ => p.1.2 := rawSnd .fst
  have k : PolyRaw fun p : (ℕ × ℕ) × ℕ => p.2 := .snd
  have tag := k.natSub (.const 4)
  exact rawIf ((checkLe (.const 4) k).and (checkLt k (.const 6)))
    ((i.comp .succ).pair (j.pair tag))
    (rawIf ((checkLe (.const 6) k).and (checkLt k (.const 8)))
      (i.pair ((j.comp .succ).pair tag)) (i.pair (j.pair k)))

private theorem rawPiece : PolyRaw fun p : (ℕ × ℕ) × Triple => piece p.1.1 p.1.2 p.2 := by
  exact ((PolyRaw.fst.pair (PolyRaw.snd.comp .fst)).comp rawPlace).pair
    (((PolyRaw.fst.pair (PolyRaw.snd.comp .snd_fst)).comp rawPlace).pair
      ((PolyRaw.fst.pair (PolyRaw.snd.comp .snd_snd)).comp rawPlace))

private theorem rawPanels : PolyRaw fun p : MatrixInput => panels p.1 p.2 := by
  let cell (p : MatrixInput) (i j : ℕ) :=
    tiles p.2.length p.1.length (switches p.1 p.2) i j
  refine PolyRaw.listFlatMap (h := fun p : MatrixInput => List.range (p.2.length + 2))
    (f := fun p i => (List.range (p.1.length + 2)).flatMap fun j =>
      (cell p i j).map (piece i j)) (rawRangeTwo .snd) ?_
  refine PolyRaw.listFlatMap (h := fun p : MatrixInput × ℕ => List.range (p.1.1.length + 2))
    (f := fun p j => (cell p.1 p.2 j).map (piece p.2 j)) (rawRangeTwo (rawFst .fst)) ?_
  refine PolyRaw.listMap (h := fun p : (MatrixInput × ℕ) × ℕ => cell p.1.1 p.1.2 p.2)
    (f := fun p => piece p.1.2 p.2) ?_ ?_
  · exact (PolyRaw.pair (rawFst .fst) ((rawSnd .fst).pair .snd)).comp rawTile
  · exact (PolyRaw.pair ((rawSnd (rawFst .fst)).pair (rawSnd .fst)) .snd).comp rawPiece

private theorem rawGrid : PolyRaw compileGrid := by
  classical
  have wf : Checks ExactHittingSet.WellFormed := by
    unfold ExactHittingSet.WellFormed
    raw_check
  have flat : PolyRaw fun i : ExactHittingSetInstance => i.2.flatten.dedup :=
    (PolyRaw.snd.comp .flatten).comp (rawDedup (by raw_check))
  unfold compileGrid
  exact rawIf wf (rawIf (checkEq (rawLen .snd) (.const 0)) (.const yesCase)
    (rawIf (checkEq (rawLen flat) (.const 0)) (.const noCase)
      (((flat.pair .snd).comp rawPanels).comp rawEmit))) (.const noCase)

end Compiler

private theorem reduction :
    Cslib.Complexity.PolyManyOneRed exactHittingSetDec planarThreeDimensionalMatchingDec := by
  have hc : PolyCanonical ExactHittingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd : PolyDecodable ExactHittingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  refine ⟨_, (PolyRaw.decodeElim hc hd rawGrid noCase).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro x
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, exactHittingSetDec, planarThreeDimensionalMatchingDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  cases h : bitDecode (α := ExactHittingSetInstance) x with
  | none => exact iff_of_false (by decide) noCase_false
  | some I =>
    simp only [decide_eq_true_eq]
    exact (compile_iff I).symm

/-- **PLANAR 3-DIMENSIONAL MATCHING is NP-complete.** Source: Dyer and Frieze (1986). -/
public theorem planarThreeDimensionalMatching_npComplete :
    planarThreeDimensionalMatchingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L planarThreeDimensionalMatchingDec := by
  have hard : Cslib.Complexity.NPHard Cslib.CookLevin.satDec :=
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
  exact Cslib.Complexity.NPComplete.mk membership
    (hard.of_polyManyOneRed (satDec_polyManyOneRed_exactHittingSet.trans reduction))

end MetaMathlibExt.Complexity.NPComplete.PlanarThreeDimensionalMatching
