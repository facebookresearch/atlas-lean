/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic

/-! # Disks attached to a common circle by powers -/
public noncomputable section
open Set Function Topology Metric
namespace CyclicDiskBook
local notation "I" => unitInterval
local notation "Disk" => (Metric.closedBall (0 : ℂ) 1)
local notation "rotate" =>
  @SMul.smul Circle Disk (inferInstance : SMul (Metric.sphere (0 : ℂ) 1) Disk)

private lemma small (z : Disk) : ‖z.val‖ ≤ 1 := Complex.UnitClosedDisc.norm_le_one z

private abbrev diskOf := Complex.UnitClosedDisc.mk

/-- A point $z$ of the unit circle, viewed as a boundary point of the closed unit disk. -/
@[expose]
def edge (z : Circle) : Disk :=
  Set.inclusion sphere_subset_closedBall z

private def radius (z : Disk) : I :=
  ⟨‖z.val‖, norm_nonneg _, small z⟩

private def ray (z : Circle) (r : I) : Disk :=
  diskOf ((r.val : ℂ) * z.val)
    (by
      rw [norm_mul, z.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg r.property.1]
      exact r.property.2)

private lemma rayC : Continuous (Function.uncurry ray) :=
  ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst)).subtype_mk
    _

private lemma ray_norm (z : Circle) (r : I) : ‖(ray z r).val‖ = r.val := by
  change ‖(r.val : ℂ) * z.val‖ = _
  rw [norm_mul, z.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg r.property.1]

private lemma ray_one (z : Circle) : ray z 1 = edge z := by
  apply Subtype.ext
  change (1 : ℂ) * _ = _; rw [one_mul]; rfl

private lemma phase_exists (p : Disk) : ∃ z : Circle, ray z (radius p) = p := by
  obtain ⟨c, hc, h⟩ := Complex.exists_norm_mul_eq_self p.val
  exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc⟩, Subtype.ext ((mul_comm _ _).trans h)⟩

private lemma circlePowerSurj (k : ℕ) [NeZero k] : Surjective (fun z : Circle ↦ z ^ k) :=
  (Circle.isQuotientCoveringMap_npow k).surjective

private lemma rotateC (g : Circle) : Continuous (rotate g) :=
  continuous_const_smul (show sphere (0 : ℂ) 1 from g)

private lemma rot_norm (g : Circle) (z : Disk) : ‖(rotate g z).val‖ = ‖z.val‖ := by
  change ‖g.val * z.val‖ = _; rw [norm_mul, g.norm_coe, one_mul]

variable (d k : ℕ) [NeZero d]

local notation "Idx" => ZMod d
-- Off the rim the nonzero coordinate tag records both the page and the point.
-- On the rim every tag vanishes, leaving just the attaching-circle coordinate.
private def stamp (j : Idx) (z : Disk) (i : Idx) : ℝ × ℂ :=
  if i = j then (1 - ‖z.val‖, ((1 - ‖z.val‖ : ℝ) : ℂ) * z.val) else (0, 0)

private def ins (p : Idx × Disk) : ℂ × (Idx → ℝ × ℂ) :=
  ((ZMod.toCircle p.1 : ℂ) * p.2.val ^ k, stamp d p.1 p.2)

private lemma insC : Continuous (ins d k) := by
  apply continuous_prod_of_discrete_left.mpr; intro j; unfold ins
  apply
    Continuous.prodMk (f := fun z : Disk ↦ (ZMod.toCircle j : ℂ) * z.val ^ k)
      (continuous_const.mul (continuous_subtype_val.pow k))
  apply continuous_pi; intro i; by_cases h : i = j
  · subst i; simp only [stamp]
    exact
      (continuous_const.sub continuous_subtype_val.norm).prodMk
        ((Complex.continuous_ofReal.comp
              (continuous_const.sub continuous_subtype_val.norm)).mul
          continuous_subtype_val)
  · change Continuous (fun z : Disk ↦ if i = j then _ else _); simp only [ite_eq_right h]
    exact continuous_const

/-- **The coordinate model of $d$ disks attached to a circle by the $k$th power.**

The image of the map sending a page label $j\in\mathbb Z/d$ and a point $z$ of the closed unit
disk to the pair whose first coordinate is `ZMod.toCircle j` times $z^k$ and whose second
coordinate is the tag family: at the label $j$ it is $(1-|z|,(1-|z|)z)$, and at every other
label it is $(0,0)$. `quotient` and `page_eq` describe its topology and identifications. -/
def carrier : Set (ℂ × (Idx → ℝ × ℂ)) :=
  Set.range (ins d k)

/-- The subspace `carrier d k` with its subspace topology. `quotient`, `page_eq` and `disk_rim`
identify it with $d$ closed disks whose boundaries are attached to one circle by the $k$th power
map. -/
abbrev Space :=
  carrier d k

/-- The point of `Space d k` given by the point $z$ of the closed disk on the page labelled $j$. -/
def page (j : Idx) (z : Disk) : Space d k :=
  ⟨ins d k (j, z), ⟨(j, z), rfl⟩⟩

/-- The continuous map from labelled closed disks onto `Space d k` sending $(j,z)$ to
`page d k j z`. -/
@[expose]
def pages : C(Idx × Disk, Space d k) :=
  ⟨Function.uncurry (page d k), by exact (insC d k).subtype_mk _⟩

lemma quotient : IsQuotientMap (pages d k) :=
  .of_surjective_continuous (by rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩)
    (pages d k).continuous

instance compact : CompactSpace (Space d k) :=
  (quotient d k).surjective.compactSpace (pages d k).continuous

omit [NeZero d] in
private lemma stamp_rim (j : Idx) {z : Disk} (h : ‖z.val‖ = 1) : stamp d j z = 0 := by
  funext i; by_cases e : i = j <;> simp [stamp, e, h]

lemma page_eq (i j : Idx) (z w : Disk) :
    page d k i z = page d k j w ↔
      (i = j ∧ z = w) ∨
        ‖z.val‖ = 1 ∧
          ‖w.val‖ = 1 ∧
            (ZMod.toCircle i : ℂ) * z.val ^ k = (ZMod.toCircle j : ℂ) * w.val ^ k := by
  constructor
  · intro h
    have v : stamp d i z = stamp d j w := congrArg (fun a : Space d k ↦ a.val.2) h
    have e : (ZMod.toCircle i : ℂ) * z.val ^ k = (ZMod.toCircle j : ℂ) * w.val ^ k :=
      congrArg (fun a : Space d k ↦ a.val.1) h
    by_cases hz : ‖z.val‖ = 1
    · right; refine ⟨hz, ?_, e⟩; rw [stamp_rim d i hz] at v
      have g := congrArg (fun f : Idx → ℝ × ℂ ↦ (f j).1) v
      change 0 = (stamp d j w j).1 at g; simp [stamp] at g; linarith
    · left
      have ij : i = j := by
        by_contra ne
        have g := congrArg (fun f : Idx → ℝ × ℂ ↦ (f i).1) v; simp [stamp, ne] at g
        exact hz (by linarith)
      subst j; refine ⟨rfl, Subtype.ext ?_⟩
      have g := congrArg (fun f : Idx → ℝ × ℂ ↦ f i) v
      simp only [stamp, ↓reduceIte, Prod.ext_iff, sub_right_inj, Complex.ofReal_sub,
        Complex.ofReal_one] at g
      have nz : (1 - (‖z.val‖ : ℂ)) ≠ 0 := by
        exact sub_ne_zero.mpr (fun e ↦ hz (by exact_mod_cast e.symm))
      have e2 := g.2; rw [← g.1] at e2; exact mul_left_cancel₀ nz e2
  · rintro (⟨rfl, rfl⟩ | ⟨a, b, c⟩)
    · rfl
    · apply Subtype.ext
      exact Prod.ext c ((stamp_rim d i a).trans (stamp_rim d j b).symm)

lemma pageC (i : Idx) : Continuous (page d k i) :=
  (pages d k).continuous.comp (f := fun z : Disk ↦ (i, z))
    (continuous_const.prodMk continuous_id)

private def circlePoint [NeZero k] (z : Circle) : Space d k :=
  ⟨(z.val, 0), by
    obtain ⟨w, hw⟩ := circlePowerSurj k z
    refine ⟨(0, edge w), Prod.ext ?_ (stamp_rim d _ w.norm_coe)⟩
    change (ZMod.toCircle (0 : Idx) : ℂ) * w.val ^ k = z.val
    simp [← Circle.coe_pow, hw]⟩

/-- The continuous map from the unit circle to the common circle of `Space d k`: it sends $z$
to the point with first coordinate $z$ and all tags zero. -/
def rim [NeZero k] : C(Circle, Space d k) :=
  ⟨circlePoint d k, (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

lemma rim_embed [NeZero k] : IsEmbedding (rim d k) :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap (rim d k).continuous
      (fun _ _ h ↦ Subtype.ext (congrArg (fun a : Space d k ↦ a.val.1) h))
      (rim d k).continuous.isClosedMap).isEmbedding

lemma rim_page [NeZero k] (i : Idx) (z : Circle) :
    page d k i (edge z) = rim d k (ZMod.toCircle i * z ^ k) :=
  Subtype.ext
    (Prod.ext (by rfl) (stamp_rim d i z.norm_coe))

-- Undo the phase of a page label so that every attaching map is literally the same power.
private def offset [NeZero k] (i : Idx) : Circle :=
  if i = 0 then 1 else (circlePowerSurj k (ZMod.toCircle i)).choose

private lemma offset_pow [NeZero k] (i : Idx) : offset d k i ^ k = ZMod.toCircle i := by
  by_cases h : i = 0
  · subst i; simp [offset]
  · simpa [offset, h] using (circlePowerSurj k (ZMod.toCircle i)).choose_spec

/-- The point $z$ of the $i$th disk in physical coordinates: `page d k i` applied to $z$ rotated
by the inverse of a chosen $k$th root of `ZMod.toCircle i` (the root $1$ when $i=0$). -/
def disk [NeZero k] (i : Idx) (z : Disk) :=
  page d k i (rotate (offset d k i)⁻¹ z)

/-- **The disks of an intermediate cyclic cover attach by the same circle power.**

In the model with $d$ disks and boundary degree $k$, the boundary point $z$ of any marked disk
maps to the common rim point $z^k$, independently of the disk label.

Source: Derived here for the intermediate covers of the disk book in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
lemma disk_rim [NeZero k] (i : Idx) (z : Circle) :
    disk d k i (edge z) = rim d k (z ^ k) := by
  change page d k i (edge ((offset d k i)⁻¹ * z)) = _
  rw [rim_page, mul_pow, inv_pow, offset_pow, mul_inv_cancel_left]

private lemma rot_one (z : Disk) : rotate 1 z = z :=
  Subtype.ext (one_mul _)

private lemma rot_mul (a b : Circle) (z : Disk) :
    rotate (a * b) z = rotate a (rotate b z) :=
  Subtype.ext (mul_assoc ..)

private lemma rot_cancel (a : Circle) (z : Disk) : rotate a⁻¹ (rotate a z) = z := by
  rw [← rot_mul, inv_mul_cancel, rot_one]

lemma diskC [NeZero k] (i : Idx) : Continuous (disk d k i) :=
  (pageC d k i).comp (rotateC _)

lemma disks_quotient [NeZero k] : IsQuotientMap (Function.uncurry (disk d k)) := by
  apply
    IsQuotientMap.of_surjective_continuous _
      (continuous_prod_of_discrete_left.mpr (diskC d k))
  intro q; obtain ⟨⟨i, z⟩, rfl⟩ := (quotient d k).surjective q
  refine ⟨(i, rotate (offset d k i) z), ?_⟩; unfold Function.uncurry disk
  rw [rot_cancel]; rfl

lemma disk_eq [NeZero k] (i j : Idx) (z w : Disk) :
    disk d k i z = disk d k j w ↔
      (i = j ∧ z = w) ∨ ‖z.val‖ = 1 ∧ ‖w.val‖ = 1 ∧ z.val ^ k = w.val ^ k := by
  unfold disk; rw [page_eq, rot_norm, rot_norm]
  have sim (i : Idx) (z : Disk) :
    (ZMod.toCircle i : ℂ) * (rotate (offset d k i)⁻¹ z).val ^ k = z.val ^ k := by
    change (ZMod.toCircle i : ℂ) * ((((offset d k i)⁻¹ : Circle).val) * z.val) ^ k = _
    rw [mul_pow, ← Circle.coe_pow, inv_pow, offset_pow, Circle.coe_inv,
      mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
  rw [sim, sim]; apply or_congr_left; constructor
  · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩
    exact Subtype.ext (mul_left_cancel₀ (Circle.coe_ne_zero _) (congrArg Subtype.val h))
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

lemma attach [NeZero k] {Y : Type*} [TopologicalSpace Y] (f : C(Circle, Y))
    (g : Idx → C(Disk, Y)) (h : ∀ i z, g i (edge z) = f (z ^ k)) :
    ∃! F : C(Space d k, Y),
      (∀ i z, F (disk d k i z) = g i z) ∧ ∀ z, F (rim d k z) = f z := by
  let a : C(Idx × Disk, Space d k) := ⟨_, (disks_quotient d k).continuous⟩
  let b : C(Idx × Disk, Y) :=
    ⟨fun x ↦ g x.1 x.2, continuous_prod_of_discrete_left.mpr (fun i ↦ (g i).continuous)⟩
  have fac : FactorsThrough b a := by
    rintro ⟨i, z⟩ ⟨j, w⟩ eq
    rcases (disk_eq d k ..).mp eq with ⟨rfl, rfl⟩ | ⟨hz, hw, e⟩
    · rfl
    · let u : Circle := ⟨z.val, by change dist z.val 0 = 1; rw [dist_zero_right, hz]⟩
      let v : Circle := ⟨w.val, by change dist w.val 0 = 1; rw [dist_zero_right, hw]⟩
      change g i (edge u) = g j (edge v); rw [h, h, show u ^ k = v ^ k from Subtype.ext e]
  let F := (disks_quotient d k).lift (f := a) b fac
  have ed (i : Idx) (z : Disk) : F (disk d k i z) = g i z :=
    DFunLike.congr_fun ((disks_quotient d k).lift_comp (f := a) b fac) (i, z)
  refine ⟨F, ⟨ed, ?_⟩, ?_⟩
  · intro z; obtain ⟨u, rfl⟩ := circlePowerSurj k z; rw [← disk_rim d k (0 : Idx), ed, h]
  · rintro L ⟨e, _⟩; apply ContinuousMap.ext; intro q
    obtain ⟨⟨i, z⟩, rfl⟩ := (disks_quotient d k).surjective q
    exact (e i z).trans (ed i z).symm

private lemma book_eq (i j : Idx) (z w : Disk) :
    disk d 1 i z = disk d 1 j w ↔ z = w ∧ (i = j ∨ ‖z.val‖ = 1) := by
  rw [disk_eq]
  simp only [pow_one, ← Subtype.ext_iff]; aesop

private def pos (q : Space d 1) : Disk :=
  diskOf q.val.1
    (by
      obtain ⟨⟨i, z⟩, rfl⟩ := (quotient d 1).surjective q
      change ‖(ZMod.toCircle i : ℂ) * z.val ^ 1‖ ≤ 1
      rw [pow_one, norm_mul, Circle.norm_coe, one_mul]; exact small z)

private lemma posC : Continuous (pos d) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

private lemma pos_disk (i : Idx) (z : Disk) : pos d (disk d 1 i z) = z := by
  apply Subtype.ext
  change (ZMod.toCircle i : ℂ) * (((offset d 1 i)⁻¹ : Circle).val * z.val) ^ 1 = z.val
  rw [pow_one,
    show offset d 1 i = ZMod.toCircle i from (pow_one _).symm.trans (offset_pow ..),
    Circle.coe_inv, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

-- A patch keeps its whole page and the outer annuli of every other page.
private def neighborhood (i : Idx) : TopologicalSpace.Opens (Space d 1) :=
  ⟨{x | (1 / 2 : ℝ) < ‖(pos d x).val‖ ∨ 0 < (x.val.2 i).1},
    (isOpen_lt continuous_const ((continuous_subtype_val.comp (posC d)).norm)).union
      (isOpen_lt continuous_const
        (continuous_fst.comp
          ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))))⟩

private lemma disk_in (i j : Idx) (z : Disk) :
    disk d 1 j z ∈ neighborhood d i ↔ i = j ∨ (1 / 2 : ℝ) < ‖z.val‖ := by
  change
    (1 / 2 : ℝ) < ‖(pos d (disk d 1 j z)).val‖ ∨ 0 < (stamp d j (rotate _ z) i).1 ↔ _
  rw [pos_disk]; by_cases eq : i = j
  · subst j; simp only [stamp, ite_true, rot_norm, true_or, iff_true]
    by_cases h : ‖z.val‖ = 1
    · left; rw [h]; norm_num
    · right
      exact sub_pos.mpr (lt_of_le_of_ne (small z) h)
  · simp [stamp, eq]

private def base : Space d 1 :=
  rim d 1 1

private lemma base_in (i : Idx) : base d ∈ neighborhood d i := by
  change rim d 1 1 ∈ _
  rw [show (1 : Circle) = 1 ^ 1 by simp, ← disk_rim d 1 i, disk_in]; exact .inl rfl

private lemma openCover : TopologicalSpace.IsOpenCover (neighborhood d) := by
  apply TopologicalSpace.IsOpenCover.mk; apply top_unique; intro q _
  obtain ⟨⟨i, z⟩, rfl⟩ := (disks_quotient d 1).surjective q
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, (disk_in d i i z).mpr (.inl rfl)⟩

private def rimWalk (u : Circle) :=
  (PathConnectedSpace.somePath (1 : Circle) u).map (rim d 1).continuous

private lemma rim_in (u : Circle) (i : Idx) : rim d 1 u ∈ neighborhood d i := by
  rw [← pow_one u, ← disk_rim d 1 i, disk_in]; exact .inl rfl

private def spoke (u : Circle) (r : I) : Path (edge u) (ray u r) where
  toFun t := ray u (Set.Icc.convexComb 1 r t)
  continuous_toFun := rayC.comp (continuous_const.prodMk
    (Set.Icc.continuous_convexComb_prod.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
  source' := by rw [Set.Icc.convexComb_zero, ray_one]
  target' := by rw [Set.Icc.convexComb_one]

private lemma intersects (i j : Idx) :
    IsPathConnected ((neighborhood d i : Set (Space d 1)) ∩ neighborhood d j) := by
  refine ⟨base d, ⟨base_in .., base_in ..⟩, ?_⟩; intro q hq
  obtain ⟨⟨l, z⟩, rfl⟩ := (disks_quotient d 1).surjective q
  obtain ⟨u, hu⟩ := phase_exists z; let r := radius z
  have e : disk d 1 l (edge u) = rim d 1 u := by rw [disk_rim, pow_one]
  let P : Path (base d) (disk d 1 l z) :=
    (rimWalk d u).trans
      (((spoke u r).map (diskC d 1 l)).cast e.symm (congrArg (disk d 1 l) hu).symm)
  refine ⟨P, ?_⟩; intro t; change ((rimWalk d u).trans _) t ∈ _; rw [Path.trans_apply]
  split_ifs
  · exact ⟨rim_in .., rim_in ..⟩
  · rename_i ht
    let w : I :=
      ⟨2 * t.val - 1, by constructor <;> linarith [t.property.2, not_le.mp ht]⟩
    have keep (v : Idx) (hv : disk d 1 l z ∈ neighborhood d v) :
      disk d 1 l (ray u (Set.Icc.convexComb 1 r w)) ∈ neighborhood d v := by
      rw [disk_in] at hv ⊢
      rcases hv with hl | h
      · exact .inl hl
      · right; rw [ray_norm]
        change _ < (1 - w.val) * 1 + w.val * ‖z.val‖
        nlinarith [mul_nonneg (sub_nonneg.mpr w.property.2) (sub_nonneg.mpr (small z))]
    exact ⟨keep i hq.1, keep j hq.2⟩

-- Capping the denominator makes radial expansion continuous even at the centers.
private def cap (z : Disk) : ℝ :=
  max (1 / 2) ‖z.val‖

private lemma cap_pos (z : Disk) : 0 < cap z :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left ..)

private lemma cap_le (z : Disk) : cap z ≤ 1 :=
  max_le (by norm_num) (small z)

private lemma capC : Continuous cap :=
  continuous_const.max continuous_subtype_val.norm

private def factor (t : I) (z : Disk) : ℝ :=
  1 - t.val + t.val / cap z

private lemma factor_big (t : I) (z : Disk) : 1 ≤ factor t z := by
  have h : t.val ≤ t.val / cap z :=
    (le_div_iff₀ (cap_pos z)).mpr
      (by nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr (cap_le z))])
  dsimp [factor]; linarith

private lemma factor_small (t : I) (z : Disk) : factor t z * ‖z.val‖ ≤ 1 := by
  have v : ‖z.val‖ / cap z ≤ 1 := (div_le_one (cap_pos z)).mpr (le_max_right ..)
  have eq : factor t z * ‖z.val‖ = (1 - t.val) * ‖z.val‖ + t.val * (‖z.val‖ / cap z) :=
    by unfold factor; ring
  rw [eq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (small z)),
    mul_nonneg t.property.1 (sub_nonneg.mpr v)]

private def push (t : I) (z : Disk) : Disk :=
  diskOf ((factor t z : ℂ) * z.val)
    (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [factor_big t z])]
      exact factor_small t z)

private lemma pushC : Continuous (Function.uncurry push) := by
  have f : Continuous (Function.uncurry factor) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).div (capC.comp continuous_snd)
        (fun p ↦ (cap_pos p.2).ne'))
  exact
    ((Complex.continuous_ofReal.comp f).mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk
      _

private lemma push0 (z : Disk) : push 0 z = z := by
  apply Subtype.ext
  change ((1 - (0 : ℝ) + 0 / cap z : ℝ) : ℂ) * z.val = z.val; simp

private lemma pushRim (t : I) {z : Disk} (h : ‖z.val‖ = 1) : push t z = z := by
  apply Subtype.ext
  change ((1 - t.val + t.val / max (1 / 2) ‖z.val‖ : ℝ) : ℂ) * z.val = _
  rw [h, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one, sub_add_cancel]; simp

private lemma push_norm (t : I) (z : Disk) : ‖(push t z).val‖ = factor t z * ‖z.val‖ :=
  by
  change ‖(factor t z : ℂ) * z.val‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [factor_big t z])]

private lemma push_end {z : Disk} (h : (1 / 2 : ℝ) < ‖z.val‖) : ‖(push 1 z).val‖ = 1 :=
  by
  rw [push_norm]; change (1 - (1 : ℝ) + 1 / max (1 / 2) ‖z.val‖) * _ = 1
  rw [max_eq_right h.le]; field_simp [show ‖z.val‖ ≠ 0 by linarith]; ring

private def physical : C(Idx × Disk, Space d 1) :=
  ⟨_, (disks_quotient d 1).continuous⟩

private def bump (i j : Idx) (t : I) (z : Disk) : Disk :=
  if j = i then z else push t z

omit [NeZero d] in
private lemma bumpC (i j : Idx) : Continuous (Function.uncurry (bump d i j)) := by
  by_cases e : j = i
  · change Continuous (fun p : I × Disk ↦ if j = i then p.2 else push p.1 p.2)
    simp only [ite_eq_left e]; exact continuous_snd
  · simpa only [bump, ite_eq_right e, Function.uncurry_def] using pushC

private def row (i : Idx) (t : I) : C(Idx × Disk, Space d 1) :=
  ⟨fun p ↦ disk d 1 p.1 (bump d i p.1 t p.2),
    continuous_prod_of_discrete_left.mpr
      (fun j ↦
        (diskC d 1 j).comp ((bumpC d i j).comp (continuous_const.prodMk continuous_id)))⟩

private lemma row_ok (i : Idx) (t : I) : FactorsThrough (row d i t) (physical d) := by
  rintro ⟨j, z⟩ ⟨l, w⟩ h; rcases (book_eq d ..).mp h with ⟨rfl, rfl | hz⟩
  · rfl
  · apply (book_eq d ..).mpr; simp [bump, pushRim t hz, hz]

private def move (i : Idx) (t : I) : C(Space d 1, Space d 1) :=
  (disks_quotient d 1).lift (f := physical d) (row d i t) (row_ok d i t)

private lemma move_at (i j : Idx) (t : I) (z : Disk) :
    move d i t (disk d 1 j z) = disk d 1 j (bump d i j t z) :=
  DFunLike.congr_fun
    ((disks_quotient d 1).lift_comp (f := physical d) (row d i t) (row_ok d i t)) (j, z)

private lemma moveC (i : Idx) : Continuous (fun p : I × Space d 1 ↦ move d i p.1 p.2) :=
  by
  apply (disks_quotient d 1).continuous_lift_prod_right
  let f (p : Idx × (I × Disk)) := disk d 1 p.1 (bump d i p.1 p.2.1 p.2.2)
  have c : Continuous f :=
    continuous_prod_of_discrete_left.mpr (fun j ↦ (diskC d 1 j).comp (bumpC d i j))
  have e :
    ∀ p : I × (Idx × Disk),
      move d i p.1 (disk d 1 p.2.1 p.2.2) = f (p.2.1, p.1, p.2.2) :=
    fun p ↦ move_at ..
  change Continuous (fun p : I × (Idx × Disk) ↦ move d i p.1 (disk d 1 p.2.1 p.2.2))
  simp only [e]
  exact
    c.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

private lemma move_mem (i : Idx) (t : I) (x : neighborhood d i) :
    move d i t x.val ∈ neighborhood d i := by
  obtain ⟨q, h⟩ := x
  obtain ⟨⟨j, z⟩, rfl⟩ := (disks_quotient d 1).surjective q
  change move d i t (disk d 1 j z) ∈ _; rw [move_at, disk_in]
  rcases (disk_in d i j z).mp h with e | e
  · exact .inl e
  · by_cases v : j = i
    · exact .inl v.symm
    · right; rw [bump, ite_eq_right v, push_norm]
      nlinarith [mul_nonneg (sub_nonneg.mpr (factor_big t z)) (norm_nonneg z.val)]

private lemma move_start (i : Idx) (q : Space d 1) : move d i 0 q = q := by
  obtain ⟨⟨j, z⟩, rfl⟩ := (disks_quotient d 1).surjective q
  change move d i 0 (disk d 1 j z) = _; rw [move_at]; simp [bump, push0]

private lemma move_finish (i : Idx) (x : neighborhood d i) :
    move d i 1 x.val = disk d 1 i (pos d (move d i 1 x.val)) := by
  obtain ⟨q, h⟩ := x
  obtain ⟨⟨j, z⟩, rfl⟩ := (disks_quotient d 1).surjective q
  change move d i 1 (disk d 1 j z) = disk d 1 i (pos d (move d i 1 (disk d 1 j z)))
  rw [move_at, pos_disk, book_eq]; refine ⟨rfl, ?_⟩; by_cases e : j = i
  · exact .inl e
  · right; rw [bump, ite_eq_right e]
    exact push_end ((disk_in d i j z).mp h |>.resolve_left (Ne.symm e))

private lemma patch_contract (i : Idx) : ContractibleSpace (neighborhood d i) := by
  let f : C(neighborhood d i, Disk) :=
    (⟨pos d, posC d⟩ : C(Space d 1, Disk)).comp
      ((move d i 1).comp (ContinuousMap.subtypeVal _))
  let g : C(Disk, neighborhood d i) :=
    ⟨fun z ↦ ⟨disk d 1 i z, (disk_in d i i z).mpr (.inl rfl)⟩,
      (diskC d 1 i).subtype_mk _⟩
  let H : (ContinuousMap.id (neighborhood d i)).Homotopy (g.comp f) :=
    { toFun := fun p ↦ ⟨move d i p.1 p.2.val, move_mem d i p.1 p.2⟩,
      continuous_toFun :=
        ((moveC d i).comp
              (continuous_fst.prodMk
                (continuous_subtype_val.comp continuous_snd))).subtype_mk
          _,
      map_zero_left := fun x ↦ Subtype.ext (move_start d i x.val),
      map_one_left := fun x ↦ Subtype.ext (move_finish d i x) }
  have : ContractibleSpace Disk :=
    Metric.contractibleSpace_closedBall zero_le_one
  obtain ⟨z, ⟨K⟩⟩ := (contractible_iff_id_nullhomotopic Disk).mp this
  let J : (g.comp f).Homotopy (.const _ (g z)) :=
    { toFun := fun p ↦ g (K (p.1, f p.2)),
      continuous_toFun :=
        g.continuous.comp
          (K.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))),
      map_zero_left := fun x ↦ congrArg g (K.map_zero_left _),
      map_one_left := fun x ↦ congrArg g (K.map_one_left _) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨H.trans J⟩⟩

-- Every patch loop dies after radial expansion and contraction of its retained disk.
-- Van Kampen surjectivity therefore kills every based loop in the whole book.
private lemma based_trivial (p : Path (base d) (base d)) :
    FundamentalGroup.fromPath (.mk p) = 1 := by
  obtain ⟨w, e⟩ :=
    FundamentalGroup.exists_prod_loops_of_openCover (neighborhood d) (base_in d)
      (openCover d) (fun i j _ => intersects d i j) p
  rw [← e]; apply List.prod_eq_one; intro z hz
  obtain ⟨⟨i, l⟩, _, rfl⟩ := List.mem_map.mp hz; let _ := patch_contract d i
  rw [show FundamentalGroup.fromPath (.mk l) = 1 from Subsingleton.elim .., map_one]; rfl

instance connected [NeZero k] : PathConnectedSpace (Space d k) := by
  have joined (q : Space d k) : Joined (rim d k 1) q :=
    by
    obtain ⟨⟨i, z⟩, rfl⟩ := (disks_quotient d k).surjective q
    have e : disk d k i (edge 1) = rim d k 1 := by rw [disk_rim, one_pow]
    let _ : ContractibleSpace Disk :=
      Metric.contractibleSpace_closedBall zero_le_one
    exact ⟨((PathConnectedSpace.somePath (edge 1) z).map (diskC d k i)).cast e.symm rfl⟩
  exact ⟨⟨rim d k 1⟩, fun u v ↦ (joined u).symm.trans (joined v)⟩

instance bookSC : SimplyConnectedSpace (Space d 1) := by
  have all (g : FundamentalGroup (Space d 1) (base d)) : g = 1 := by
    obtain ⟨p, h⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    exact (congrArg FundamentalGroup.fromPath h).symm.trans (based_trivial d p)
  apply simply_connected_iff_loops_nullhomotopic.mpr; refine ⟨inferInstance, ?_⟩
  intro x p
  let E :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x (base d))
  have e : FundamentalGroup.fromPath (.mk p) = 1 :=
    E.injective ((all _).trans (map_one E).symm)
  exact Quotient.exact (congrArg CategoryTheory.End.asHom e)

lemma disk_one_chart (i : Idx) (z : Disk) :
    disk d 1 i z = page d 1 i (rotate (ZMod.toCircle i)⁻¹ z) := by
  change page d 1 i (rotate (offset d 1 i)⁻¹ z) = _
  rw [show offset d 1 i = ZMod.toCircle i from (pow_one _).symm.trans (offset_pow ..)]

lemma first_chart [NeZero k] (z : Disk) : disk d k 0 z = page d k 0 z := by
  unfold disk
  rw [show offset d k 0 = 1 by simp [offset], inv_one, rot_one]

/-- **The pages of a cyclic disk book meet exactly along their common boundary.**

Points on pages $i$ and $j$ are equal precisely when their disk coordinates agree and either
the labels agree or the common coordinate has norm one. In particular, separate page interiors
remain distinct.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition (PDF dated October 2022), §1.3, Example 1.47, printed p. 78. -/
lemma book_contact (i j : Idx) (z w : Disk) :
    disk d 1 i z = disk d 1 j w ↔ z = w ∧ (i = j ∨ ‖z.val‖ = 1) :=
  book_eq ..

end CyclicDiskBook
