/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cover-decomposability of planar convex sets (Oberwolfach Reports 44/2008)

Oberwolfach workshop Discrete Geometry (2008), G. Tóth (with D. Pálvölgyi), Pach's conjecture: every
planar convex set `P` is cover-decomposable, i.e. for some `k` every `k`-fold covering of the plane
by translates of `P` splits into two coverings.

For the counterexample, construct two kinds of marked points, a unit above or below their
respective base points. In every two-colouring of the disks, some upper mark sees only the first
colour or some lower mark sees only the second. We can cover all unmarked points separately
without changing the disks seen by any mark.
-/

@[expose] public section

namespace MathlibExt.Geometry.ConvexCoverDecomposabilityOWR2090Problem017Wanted

/-!
Source: G. Tóth (with D. Pálvölgyi), in Discrete Geometry, Oberwolfach Reports 5 (2008), no. 44, pp.
2533-2534, Conjecture (J. Pach), DOI 10.4171/OWR/2008/44. UnsolvedMath record UM-30001064
(`OWR-2090-017`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A covering is an indexed family of translates `P + t_i` (repetitions allowed, any index type in
`Type`); `k`-fold means every point lies in at least `k` members counted by index; it splits into
two coverings if some set of indices and its complement both cover the plane. The source's Theorem
A(ii) lists the open unit disc as cover-decomposable after an unpublished manuscript of
Mani-Levitska and Pach; Pach and Pálvölgyi later proved the opposite.
-/

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The translates `P + t i` (`i ∈ ι`) form a `k`-fold covering of the plane: every point lies in
at least `k` of them, counted by index. -/
def IsMultipleCovering (P : Set Plane) (k : ℕ) {ι : Type} (t : ι → Plane) : Prop :=
  ∀ x : Plane, (k : ℕ∞) ≤ {i | x - t i ∈ P}.encard

/-- The translates `P + t i` with `i ∈ s` cover the plane. -/
def CoversPlane (P : Set Plane) {ι : Type} (t : ι → Plane) (s : Set ι) : Prop :=
  ∀ x : Plane, ∃ i ∈ s, x - t i ∈ P

/-- `P` is cover-decomposable: for some `k`, every `k`-fold covering of the plane by translates of
`P` splits into two coverings. -/
def IsCoverDecomposable (P : Set Plane) : Prop :=
  ∃ k : ℕ, ∀ (ι : Type) (t : ι → Plane), IsMultipleCovering P k t →
    ∃ s : Set ι, CoversPlane P t s ∧ CoversPlane P t sᶜ

/-- Pach's conjecture (Oberwolfach Report 44/2008, pp. 2533-2534): every planar convex set is
cover-decomposable. -/
def convexCoverDecomposable : Prop :=
  ∀ P : Set Plane, Convex ℝ P → IsCoverDecomposable P

open Set Metric Filter Topology

private noncomputable def up : Plane := !₂[0, 1]

private noncomputable def mark (w : Plane × Bool) : Plane :=
  if w.2 then w.1 + up else w.1 - up

private lemma plane_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private lemma mark_dist (w : Plane × Bool) : dist (mark w) w.1 = 1 := by
  have h : dist (mark w) w.1 ^ 2 = 1 := by
    rcases w with ⟨x, b⟩
    rw [plane_sq]
    cases b <;> simp [mark, up]
  nlinarith [dist_nonneg (x := mark w) (y := w.1)]

-- The disk at p sees the upper marks on the left and lower marks on the right.
-- The last two inequalities keep either cluster's disks away from the other's marks.
private def Split (p x y : Plane) : Prop :=
  dist (x + up) p < 1 ∧ 1 < dist (x - up) p ∧
  dist (y - up) p < 1 ∧ 1 < dist (y + up) p ∧
  1 < dist (x + up) y ∧ 1 < dist (y + up) x

private lemma split_points (p : Plane) (U : Set Plane) (hU : U ∈ 𝓝 p) :
    ∃ x ∈ U, ∃ y ∈ U, Split p x y := by
  let v := fun t : ℝ ↦ t • (!₂[1, 0] : Plane) + (3 / 4 * t ^ 2) • up
  have hv : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous v := by unfold v; fun_prop
    simpa [v] using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hl : Tendsto (fun t ↦ p - v t) (𝓝[>] 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).sub hv
  have hr : Tendsto (fun t ↦ p + v t) (𝓝[>] 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add hv
  obtain ⟨t, ht, ht', h₁, h₂⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (((eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono
        nhdsWithin_le_nhds).and ((hl.eventually hU).and (hr.eventually hU)))).exists
  refine ⟨p - v t, h₁, p + v t, h₂, ?_⟩
  have hpos := sq_pos_of_pos ht
  have hsmall : t ^ 2 < 1 / 4 := by nlinarith
  have hbound := mul_lt_mul_of_pos_left hsmall hpos
  unfold Split
  simp only [← sq_lt_sq₀ dist_nonneg zero_le_one, ← sq_lt_sq₀ zero_le_one dist_nonneg,
    plane_sq]
  have vx : v t 0 = t := by simp [v, up]
  have vy : v t 1 = 3 / 4 * t ^ 2 := by simp [v, up]
  simp only [PiLp.add_apply, PiLp.sub_apply, vx, vy, show up 0 = 0 from rfl,
    show up 1 = 1 from rfl, one_pow]
  repeat' first | constructor | linarith only [hpos, hbound, sq_nonneg (t ^ 2)]

private lemma split_open (p : Plane) : IsOpen {z : Plane × Plane | Split p z.1 z.2} := by
  simp only [Split, ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop

private lemma split_nhds (p : Plane) {U : Set Plane} (hU : U ∈ 𝓝 p) :
    ∃ (q : Bool → Plane) (V : Bool → Set Plane),
      (∀ b, V b ∈ 𝓝 (q b)) ∧ (∀ b, V b ⊆ U) ∧
      (∀ b, ∀ x ∈ V b, ∀ d, dist (mark (x, d)) p < 1 ↔ d = b) ∧
      ∀ b c, b ≠ c → ∀ x ∈ V b, ∀ y ∈ V c, ∀ d, 1 < dist (mark (x, d)) y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := split_points p (interior U) (interior_mem_nhds.mpr hU)
  have hs := (split_open p).mem_nhds (x := (x, y)) hxy
  rw [nhds_prod_eq, mem_prod_iff] at hs
  obtain ⟨L, hL, R, hR, sep⟩ := hs
  have h : ∀ a ∈ L, ∀ b ∈ R, Split p a b := fun a ha b hb ↦ sep (a := (a, b)) ⟨ha, hb⟩
  refine ⟨(fun b ↦ if b then x else y), (fun b ↦ (if b then L else R) ∩ U),
    ?_, fun _ ↦ inter_subset_right, ?_, ?_⟩
  · rintro (_ | _)
    · exact inter_mem hR (mem_interior_iff_mem_nhds.mp hy)
    · exact inter_mem hL (mem_interior_iff_mem_nhds.mp hx)
  · rintro (_ | _) a ⟨ha, -⟩ d
    · obtain ⟨-, -, h₁, h₂, -⟩ := h x (mem_of_mem_nhds hL) a ha
      cases d <;> simp only [mark, Bool.false_eq_true, ↓reduceIte, h₁, h₂.not_gt,
        Bool.true_eq_false]
    · obtain ⟨h₁, h₂, -⟩ := h a ha y (mem_of_mem_nhds hR)
      cases d <;> simp only [mark, Bool.false_eq_true, ↓reduceIte, h₁, h₂.not_gt]
  · rintro (_ | _) (_ | _) hne a ⟨ha, -⟩ b ⟨hb, -⟩ d
    · exact (hne rfl).elim
    · obtain ⟨-, -, -, -, h₁, h₂⟩ := h b hb a ha
      cases d
      · change 1 < dist (a - up) b
        rwa [dist_comm, dist_sub_eq_dist_add_right]
      · exact h₂
    · obtain ⟨-, -, -, -, h₁, h₂⟩ := h a ha b hb
      cases d
      · change 1 < dist (a - up) b
        rwa [dist_comm, dist_sub_eq_dist_add_right]
      · exact h₁
    · exact (hne rfl).elim

-- `n` prescribes the two multiplicities separately. The separation condition lets us later
-- cover points other than the marks without changing any of these incidences.
private structure Configuration (n : Bool → ℕ) (U C : Set Plane) (W : Set (Plane × Bool)) :
    Prop where
  finite : W.Finite
  centres : C ⊆ U
  bases : ∀ w ∈ W, w.1 ∈ U
  separated : ∀ w ∈ W, ∀ v ∈ W, w ≠ v → 1 < dist (mark w) v.1
  depth : ∀ w ∈ W, (n w.2 : ℕ∞) ≤ {c ∈ C | dist (mark w) c < 1}.encard
  mono : ∀ f : Plane → Bool, ∃ w ∈ W, ∀ c ∈ C, dist (mark w) c < 1 → f c = w.2

private lemma configuration (n : Bool → ℕ) (p : Plane) {U : Set Plane} (hU : U ∈ 𝓝 p) :
    ∃ C W, Configuration n U C W := by
  classical
  by_cases hz : ∃ b, n b = 0
  · obtain ⟨b, hb⟩ := hz
    refine ⟨∅, {(p, b)}, finite_singleton _, empty_subset _, ?_, ?_, ?_, ?_⟩
    · simpa using mem_of_mem_nhds hU
    · simp
    · simp [hb]
    · exact fun _ ↦ ⟨(p, b), rfl, by simp⟩
  push Not at hz
  obtain ⟨q, V, hV, sub, hit, sep⟩ := split_nhds p hU
  -- In branch b we need one fewer disk at each mark of type b: the disk at p
  -- supplies it. After colouring, follow the branch indexed by the colour of p.
  let m := fun b d ↦ if d = b then n d - 1 else n d
  have recStep (b : Bool) : ∃ C W, Configuration (m b) (V b) C W :=
    configuration (m b) (q b) (hV b)
  choose C W h using recStep
  refine ⟨insert p (⋃ b, C b), ⋃ b, W b, finite_iUnion (fun b ↦ (h b).finite),
    insert_subset (mem_of_mem_nhds hU) (iUnion_subset fun b ↦ (h b).centres.trans (sub b)),
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨b, hb⟩ := mem_iUnion.mp hw
    exact sub b ((h b).bases w hb)
  · intro w hw v hv hne
    obtain ⟨b, hb⟩ := mem_iUnion.mp hw
    obtain ⟨d, hd⟩ := mem_iUnion.mp hv
    by_cases e : b = d
    · subst d
      exact (h b).separated w hb v hd hne
    exact sep b d e _ ((h b).bases w hb) _ ((h d).bases v hd) w.2
  · intro w hw
    obtain ⟨b, hb⟩ := mem_iUnion.mp hw
    have smaller := (h b).depth w hb
    have subC : C b ⊆ ⋃ d, C d := subset_iUnion C b
    by_cases e : w.2 = b
    · have hp : p ∉ C b := by
        intro hpc
        have hlt := (hit b p ((h b).centres hpc) b).mpr rfl
        exact hlt.ne (mark_dist (p, b))
      have hnot : p ∉ {c ∈ C b | dist (mark w) c < 1} := fun hc ↦ hp hc.1
      have he : n w.2 = m b w.2 + 1 := by
        simp [m, e, Nat.sub_add_cancel (Nat.pos_of_ne_zero (hz b))]
      rw [he, Nat.cast_add, Nat.cast_one]
      apply (add_le_add_left smaller (1 : ℕ∞)).trans
      rw [← encard_insert_of_notMem hnot]
      apply encard_mono
      exact insert_subset ⟨mem_insert _ _, (hit b w.1 ((h b).bases w hb) w.2).mpr e⟩
        (fun c hc ↦ ⟨mem_insert_of_mem _ (subC hc.1), hc.2⟩)
    · simp [m, e] at smaller
      exact smaller.trans (encard_mono fun c hc ↦ ⟨mem_insert_of_mem _ (subC hc.1), hc.2⟩)
  · intro f
    obtain ⟨w, hw, hmono⟩ := (h (f p)).mono f
    have base := (h (f p)).bases w hw
    refine ⟨w, mem_iUnion.mpr ⟨f p, hw⟩, ?_⟩
    rintro c (rfl | hc) hlt
    · exact ((hit (f c) w.1 base w.2).mp hlt).symm
    obtain ⟨d, hd⟩ := mem_iUnion.mp hc
    by_cases e : f p = d
    · subst d
      exact hmono c hd hlt
    exact (hlt.not_ge (sep _ _ e _ base _ ((h d).centres hd) w.2).le).elim
termination_by n true + n false
decreasing_by
  simp_wf
  push Not at hz
  have ht := hz true
  have hf := hz false
  cases b <;> simp <;> omega

-- When x and y are distinct and y is on the boundary of the unit disk at p, moving the
-- centre slightly in the direction x - y puts x strictly inside and y strictly outside.
private lemma shift_sq (x y p : Plane) (t : ℝ) :
    dist x (p + t • (x - y)) ^ 2 = (1 - t) * dist x p ^ 2 + t * dist y p ^ 2 -
      t * (1 - t) * dist x y ^ 2 := by
  simp only [plane_sq]
  simp
  ring

private lemma shift_disk {x y p : Plane} (h : dist x p ≤ 1) (hy : dist y p = 1)
    (hne : x ≠ y) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    dist x (p + t • (x - y)) < 1 ∧ 1 < dist y (p + t • (x - y)) := by
  have hsq := (sq_le_sq₀ dist_nonneg zero_le_one).mpr h
  have hpos := sq_pos_of_pos (dist_pos.mpr hne)
  constructor
  · rw [← sq_lt_sq₀ dist_nonneg zero_le_one, shift_sq, hy]
    have ht₁ := sub_pos.mpr ht'
    linarith only [mul_le_mul_of_nonneg_left hsq ht₁.le,
      mul_pos (mul_pos ht ht₁) hpos]
  · have e : t • (x - y) = (-t) • (y - x) := by rw [neg_smul, ← smul_neg, neg_sub]
    rw [← sq_lt_sq₀ zero_le_one dist_nonneg, e, shift_sq, hy, dist_comm y x]
    linarith only [mul_le_mul_of_nonneg_left hsq ht.le,
      mul_pos (mul_pos ht (show 0 < 1 + t by positivity)) hpos]

-- If x lies outside all the closed unit disks at the bases, take a tangent disk on the
-- side away from the horizontal axis. It misses even the marks of the opposite sign.
private lemma tangent {x p : Plane} (hp : p ∈ ball (0 : Plane) 1) (h : 1 < dist x p)
    (b : Bool) : 1 < dist (mark (p, b)) (mark (x, decide (0 ≤ x 1))) := by
  have ha := (PiLp.dist_apply_le p 0 1).trans_lt (mem_ball.mp hp)
  simp [abs_lt] at ha
  by_cases e : 0 ≤ x 1
  · cases b
    · rw [← sq_lt_sq₀ zero_le_one dist_nonneg, plane_sq]
      simp [mark, up, e]
      nlinarith [sq_nonneg (p 0 - x 0)]
    · simpa [mark, e, dist_comm] using h
  · cases b
    · simpa [mark, e, dist_comm] using h
    · rw [← sq_lt_sq₀ zero_le_one dist_nonneg, plane_sq]
      simp [mark, up, e]
      nlinarith [sq_nonneg (p 0 - x 0)]

private lemma filler {n : Bool → ℕ} {C : Set Plane} {W : Set (Plane × Bool)}
    (cfg : Configuration n (ball 0 1) C W) (x : Plane) (hx : ∀ w ∈ W, x ≠ mark w) :
    ∃ c : Plane, dist x c < 1 ∧ ∀ w ∈ W, 1 < dist (mark w) c := by
  by_cases h : ∃ w ∈ W, dist x w.1 ≤ 1
  · obtain ⟨w, hw, hdist⟩ := h
    let c := fun t : ℝ ↦ w.1 + t • (x - mark w)
    have avoid : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v ∈ W, 1 < dist (mark v) (c t) := by
      rw [cfg.finite.eventually_all]
      intro v hv
      by_cases he : v = w
      · subst v
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht'
        exact (shift_disk hdist (mark_dist w) (hx w hw) ht ht').2
      · apply Eventually.filter_mono nhdsWithin_le_nhds
        apply ContinuousAt.eventually_lt
        · fun_prop
        · unfold c; fun_prop
        · simpa [c] using cfg.separated v hv w hw he
    have inside : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist x (c t) < 1 := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht'
      exact (shift_disk hdist (mark_dist w) (hx w hw) ht ht').1
    obtain ⟨t, hi, ho⟩ := (inside.and avoid).exists
    exact ⟨c t, hi, ho⟩
  push Not at h
  let z := mark (x, decide (0 ≤ x 1))
  have ht : z ∈ closure (ball x 1) := by
    rw [closure_ball x one_ne_zero]
    exact (mark_dist (x, decide (0 ≤ x 1))).le
  have ha : ∀ᶠ c in 𝓝 z, ∀ v ∈ W, 1 < dist (mark v) c := by
    rw [cfg.finite.eventually_all]
    intro v hv
    apply ContinuousAt.eventually_lt
    · fun_prop
    · fun_prop
    · exact tangent (cfg.bases v hv) (h v hv) v.2
  obtain ⟨c, hi, ho⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually ha).exists
  exact ⟨c, by rwa [dist_comm, ← mem_ball], ho⟩

private lemma disk_not_decomposable : ¬ IsCoverDecomposable (ball (0 : Plane) 1) := by
  classical
  rintro ⟨k, split⟩
  obtain ⟨C, W, cfg⟩ := configuration (fun _ ↦ k) 0 (ball_mem_nhds _ zero_lt_one)
  -- Use each original centre once and every filler centre countably often.
  let F := {c : Plane | ∀ w ∈ W, 1 < dist (mark w) c}
  let I := C ⊕ (F × ℕ)
  let t : I → Plane := Sum.elim Subtype.val (fun i ↦ i.1.val)
  have mem (x : Plane) (i : I) : x - t i ∈ ball (0 : Plane) 1 ↔ dist x (t i) < 1 := by
    rw [mem_ball, dist_zero_right, dist_eq_norm]
  have cover : IsMultipleCovering (ball (0 : Plane) 1) k t := by
    intro x
    by_cases h : ∃ w ∈ W, x = mark w
    · obtain ⟨w, hw, rfl⟩ := h
      apply (cfg.depth w hw).trans
      apply le_trans _ (encard_image_le t _)
      apply encard_mono
      intro c hc
      exact ⟨Sum.inl ⟨c, hc.1⟩, (mem _ _).mpr hc.2, rfl⟩
    push Not at h
    obtain ⟨c, hc, hf⟩ := filler cfg x h
    let g : ℕ → I := fun j ↦ Sum.inr (⟨c, hf⟩, j)
    have inj : Function.Injective g := fun _ _ e ↦ congrArg Prod.snd (Sum.inr.inj e)
    have sub : range g ⊆ {i | x - t i ∈ ball (0 : Plane) 1} := by
      rintro _ ⟨j, rfl⟩
      exact (mem _ _).mpr hc
    rw [((infinite_range_of_injective inj).mono sub).encard_eq]
    exact le_top
  obtain ⟨s, hs, hs'⟩ := split I t cover
  let f := fun c : Plane ↦ if hc : c ∈ C then decide ((Sum.inl ⟨c, hc⟩ : I) ∈ s) else false
  obtain ⟨w, hw, mono⟩ := cfg.mono f
  have same : ∀ i : I, mark w - t i ∈ ball (0 : Plane) 1 → (i ∈ s ↔ w.2 = true) := by
    rintro (c | ⟨c, j⟩) hi
    · have e := mono c.val c.property ((mem (mark w) (.inl c)).mp hi)
      rw [← e]
      simp [f, c.property]
    · exact (c.property w hw).not_ge ((mem (mark w) (.inr (c, j))).mp hi).le |>.elim
  obtain ⟨i, hi, hxi⟩ := hs (mark w)
  obtain ⟨j, hj, hxj⟩ := hs' (mark w)
  exact hj ((same j hxj).mpr ((same i hxi).mp hi))

/--
Resolved false: Pach and Pálvölgyi proved (Theorem 2) that for every `m` some `m`-fold covering of
the plane by open unit disks cannot be split into two coverings, so the open unit disk, a convex
set, is not cover-decomposable. Source: G. Tóth (with D. Pálvölgyi), in Discrete Geometry,
Oberwolfach Reports 5 (2008), no. 44, pp. 2533-2534, Conjecture (J. Pach), DOI 10.4171/OWR/2008/44;
resolution: J. Pach and D. Pálvölgyi, Unsplittable coverings in the plane, Adv. Math. 302 (2016),
arXiv:1310.6900, Theorem 2: for every positive integer m there is an m-fold covering of the plane
with open unit disks that cannot be split into 2 coverings; Theorem 3 extends this to open convex
sets with positive curvature at the tangency points of two parallel supporting lines,
https://arxiv.org/abs/1310.6900.
-/
theorem convexCoverDecomposable_refuted : ¬ convexCoverDecomposable :=
  fun h ↦ disk_not_decomposable (h _ (convex_ball 0 1))

end MathlibExt.Geometry.ConvexCoverDecomposabilityOWR2090Problem017Wanted
