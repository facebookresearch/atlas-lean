/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import MathlibExt.LinearAlgebra.Matrix.AutonneTakagi

/-!
# A compact group action on `ℝ⁶` that is not linear in any coordinates

`ScottishBookProblem183Claim` is this library's formalization of Bogolyubov's Problem 183 of the
Scottish Book, that a compact, connected, locally connected group acting continuously on `ℝⁿ`
acts linearly in suitable coordinates. The theorem `bogolyubov183_refuted` refutes this
formalization. The group is the product of the unit quaternions and the circle, and it acts on `ℝ⁶`.

The result agrees with the known negative answer of P. E. Conner and D. Montgomery, *An example for
SO(3)*, Proc. Nat. Acad. Sci. U.S.A. 48 (1962), 1918–1922 (not read; unverified).
-/

@[expose] public section

open Complex Function Metric Topology
open scoped ComplexConjugate Quaternion

namespace MathlibExt.Topology.ScottishBook183Wanted

/-- **Bogolyubov's linearization claim (Scottish Book Problem 183).** The claim that for every
$n \in \mathbb{N}$ and every compact, connected, locally connected topological group $G$ acting
on $\mathbb{R}^n$ with continuous action map $G \times \mathbb{R}^n \to \mathbb{R}^n$, there is a
homeomorphism $\varphi$ of $\mathbb{R}^n$ such that for every $g \in G$ there is a linear map
$L_g \colon \mathbb{R}^n \to \mathbb{R}^n$ with $\varphi(g \cdot x) = L_g(\varphi(x))$ for all
$x \in \mathbb{R}^n$.

This is Bogolyubov's problem in its original form: coordinates can be introduced in which every
transformation of the group is linear. -/
def ScottishBookProblem183Claim : Prop :=
  ∀ (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [CompactSpace G] [ConnectedSpace G] [LocallyConnectedSpace G]
    [IsTopologicalGroup G]
    [MulAction G (Fin n → ℝ)] [ContinuousSMul G (Fin n → ℝ)],
    ∃ φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), ∀ g : G,
      ∃ L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ x, φ (g • x) = L (φ x)

/-! ### Two facts about group actions -/

/-- If `s` commutes with `a` and `b` and has only the point `o` as a common fixed point with either,
then in a linearizable action `a` and `b` agree on the fixed points of `s` on which both square to
the identity. -/
private theorem smul_eq_smul_of_linearizable {G X V : Type*} [Monoid G] [MulAction G X]
    [AddCommGroup V] [Module ℝ V] {φ : X → V} (hφ : Bijective φ)
    (hlin : ∀ g : G, ∃ L : V →ₗ[ℝ] V, ∀ x, φ (g • x) = L (φ x)) {s a b : G} {x o : X}
    (hx : s • x = x) (hsa : Commute s a) (hsb : Commute s b) (ha : a • a • x = x)
    (hb : b • b • x = x) (hao : ∀ y, s • y = y → a • y = y → y = o)
    (hbo : ∀ y, s • y = y → b • y = y → y = o) : a • x = b • x := by
  have key (g : G) (hsg : Commute s g) (hg : g • g • x = x)
      (hgo : ∀ y, s • y = y → g • y = y → y = o) : φ x + φ (g • x) = φ o := by
    obtain ⟨y, hy⟩ := hφ.2 (φ x + φ (g • x))
    obtain ⟨S, hS⟩ := hlin s
    obtain ⟨L, hL⟩ := hlin g
    have hsy : s • y = y := hφ.1 <| by
      rw [hS, hy, map_add, ← hS, ← hS, hx, smul_smul, hsg.eq, ← smul_smul, hx]
    have hgy : g • y = y := hφ.1 <| by rw [hL, hy, map_add, ← hL, ← hL, hg, add_comm]
    rw [← hy, hgo y hsy hgy]
  exact hφ.1 (add_left_cancel ((key a hsa ha hao).trans (key b hsb hb hbo).symm))

/-- A continuous action on `X` descends along a proper surjection `f` when `f (g x)` depends only
on `g` and `f x`. -/
private theorem exists_mulAction_of_isProperMap {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsProperMap f)
    (hs : Surjective f) (m : G → X → X) (hm : Continuous fun q : G × X ↦ m q.1 q.2)
    (hone : ∀ x, m 1 x = x) (hmul : ∀ g h x, m (g * h) x = m g (m h x))
    (hcongr : ∀ g x x', f x = f x' → f (m g x) = f (m g x')) :
    ∃ _ : MulAction G Y, ContinuousSMul G Y ∧ ∀ (g : G) (x : X), g • f x = f (m g x) := by
  let T : G → Y → Y := fun g y ↦ f (m g (surjInv hs y))
  have hT (g : G) (x : X) : T g (f x) = f (m g x) := hcongr g _ _ (surjInv_eq hs (f x))
  let A : MulAction G Y :=
    { smul := T
      one_smul := hs.forall.mpr fun x ↦ (hT 1 x).trans (congrArg f (hone x))
      mul_smul := fun g h ↦ hs.forall.mpr fun x ↦ by
        change T (g * h) (f x) = T g (T h (f x))
        rw [hT (g * h), hT h, hT g, hmul] }
  have hq : IsQuotientMap (Prod.map (id : G → G) f) :=
    (isProperMap_id.prodMap hf).isClosedMap.isQuotientMap
      (continuous_id.prodMap hf.continuous) (surjective_id.prodMap hs)
  exact ⟨A, ⟨hq.continuous_iff.mpr ((hf.continuous.comp hm).congr fun q ↦ (hT q.1 q.2).symm)⟩, hT⟩

/-! ### The action on the parameter space -/

/-- The parameters: two complex numbers and a point of the closed unit disc. -/
private abbrev Params := (ℂ × ℂ) × closedBall (0 : ℂ) 1

/-- The height of the upper unit hemisphere over a point of the disc, as a complex number. -/
private noncomputable def height (z : closedBall (0 : ℂ) 1) : ℂ := (√(1 - ‖(z : ℂ)‖ ^ 2) : ℝ)

private theorem norm_le_one (z : closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp z.2

private theorem conj_height (z : closedBall (0 : ℂ) 1) : conj (height z) = height z :=
  conj_ofReal _

private theorem mul_conj_add_height_sq (z : closedBall (0 : ℂ) 1) :
    (z : ℂ) * conj (z : ℂ) + height z ^ 2 = 1 := by
  rw [mul_conj', height]
  norm_cast
  rw [Real.sq_sqrt (by nlinarith [norm_le_one z, norm_nonneg (z : ℂ)])]
  ring

private theorem mul_conj_circle (s : Circle) : (s : ℂ) * conj (s : ℂ) = 1 := by
  simp [mul_conj']

/-- The action of the circle on the parameters. It rotates the disc with weight four. -/
private noncomputable def twist (s : Circle) (v : Params) : Params :=
  ((s * (v.1.1 - height v.2 * (1 - (s : ℂ) ^ 2) * (height v.2 * v.1.1 + v.2 * conj v.1.2)),
    s * (v.1.2 - height v.2 * (1 - (s : ℂ) ^ 2) * (height v.2 * v.1.2 - v.2 * conj v.1.1))),
    ⟨(s : ℂ) ^ 4 * v.2, by simp [norm_le_one v.2]⟩)

private theorem height_twist (s : Circle) (v : Params) : height (twist s v).2 = height v.2 := by
  simp [height, twist]

private theorem twist_one (v : Params) : twist 1 v = v := by
  simp [twist]

private theorem twist_twist (r s : Circle) (v : Params) :
    twist r (twist s v) = twist (r * s) v := by
  have hs := mul_conj_circle s
  have hz := mul_conj_add_height_sq v.2
  refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
  · rw [twist, height_twist]
    simp only [twist, map_mul, map_sub, map_one, map_pow, conj_conj, conj_height, Circle.coe_mul]
    grind
  · rw [twist, height_twist]
    simp only [twist, map_mul, map_add, map_sub, map_one, map_pow, conj_conj, conj_height,
      Circle.coe_mul]
    grind
  · simp only [twist, Circle.coe_mul]
    ring

/-- The action of the quaternions on the parameters. It fixes the disc, and the unit quaternions act
on the first two coordinates as the special unitary group. -/
private noncomputable def rotate (q : ℍ) (v : Params) : Params :=
  (((⟨q.re, q.imI⟩ : ℂ) * v.1.1 - conj (⟨q.imJ, -q.imK⟩ : ℂ) * v.1.2,
    (⟨q.imJ, -q.imK⟩ : ℂ) * v.1.1 + conj (⟨q.re, q.imI⟩ : ℂ) * v.1.2), v.2)

private theorem rotate_one (v : Params) : rotate 1 v = v := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> apply Complex.ext <;> simp [rotate]

private theorem rotate_rotate (p q : ℍ) (v : Params) :
    rotate p (rotate q v) = rotate (p * q) v := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> apply Complex.ext <;> simp [rotate] <;> ring

private theorem twist_rotate (s : Circle) (q : ℍ) (v : Params) :
    twist s (rotate q v) = rotate q (twist s v) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    simp only [twist, rotate, map_mul, map_add, map_sub, conj_conj] <;> ring

private theorem norm_sq_twist (s : Circle) (v : Params) :
    ‖(twist s v).1.1‖ ^ 2 + ‖(twist s v).1.2‖ ^ 2 = ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 := by
  have hs := mul_conj_circle s
  have hz := mul_conj_add_height_sq v.2
  rw [← ofReal_inj]
  push_cast
  simp only [twist, ← mul_conj', map_mul, map_add, map_sub, map_one, map_pow, conj_conj,
    conj_height]
  grind

private theorem continuous_twist : Continuous fun q : Circle × Params ↦ twist q.1 q.2 := by
  unfold twist height
  fun_prop

private theorem continuous_rotate : Continuous fun q : ℍ × Params ↦ rotate q.1 q.2 := by
  have ha : Continuous fun q : ℍ × Params ↦ (⟨q.1.re, q.1.imI⟩ : ℂ) :=
    (equivRealProdCLM.symm.continuous.comp
      (Quaternion.continuous_re.prodMk Quaternion.continuous_imI)).comp continuous_fst
  have hb : Continuous fun q : ℍ × Params ↦ (⟨q.1.imJ, -q.1.imK⟩ : ℂ) :=
    (equivRealProdCLM.symm.continuous.comp
      (Quaternion.continuous_imJ.prodMk Quaternion.continuous_imK.neg)).comp continuous_fst
  exact (((ha.mul (by fun_prop)).sub ((continuous_conj.comp hb).mul (by fun_prop))).prodMk
    ((hb.mul (by fun_prop)).add ((continuous_conj.comp ha).mul (by fun_prop)))).prodMk
    (by fun_prop)

/-! ### The map from the parameters onto `ℂ³` -/

/-- The map along which the action on the parameters descends to `ℂ³`. -/
private def proj (v : Params) : ℂ × ℂ × ℂ :=
  (v.1.1 ^ 2 + v.2 * conj v.1.2 ^ 2, v.1.1 * v.1.2 - v.2 * conj v.1.1 * conj v.1.2,
    v.1.2 ^ 2 + v.2 * conj v.1.1 ^ 2)

private theorem disc_proj (v : Params) :
    (proj v).1 * (proj v).2.2 - (proj v).2.1 ^ 2 =
      v.2 * ((‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  push_cast
  simp only [← mul_conj', proj]
  ring

private theorem norm_sq_proj (v : Params) :
    ‖(proj v).1‖ ^ 2 + 2 * ‖(proj v).2.1‖ ^ 2 + ‖(proj v).2.2‖ ^ 2 =
      (1 + ‖(v.2 : ℂ)‖ ^ 2) * (‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2) ^ 2 := by
  rw [← ofReal_inj]
  push_cast
  simp only [← mul_conj', proj, map_mul, map_add, map_sub, map_pow, conj_conj]
  ring

private theorem eq_zero_of_norm_sq_add {x y : ℂ} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0) : x = 0 ∧ y = 0 := by
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h
  simpa using h

/-- The norm of the first two coordinates depends only on the image under `proj`. -/
private theorem norm_sq_eq_of_proj_eq {v w : Params} (h : proj v = proj w) :
    ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 = ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 := by
  have h₁ := congrArg norm ((disc_proj v).symm.trans (h ▸ disc_proj w))
  have h₂ := (norm_sq_proj v).symm.trans (h ▸ norm_sq_proj w)
  simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs] at h₁
  have hv := norm_le_one v.2
  have hw := norm_le_one w.2
  have h₃ : ((‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2) ^ 2 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2) ^ 2) *
      (1 - ‖(v.2 : ℂ)‖ * ‖(w.2 : ℂ)‖) = 0 := by
    linear_combination h₂ - (‖(v.2 : ℂ)‖ + ‖(w.2 : ℂ)‖) * h₁
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rcases mul_eq_zero.mp h₃ with h₃ | h₃
  · exact sub_eq_zero.mp h₃
  · have hv' : ‖(v.2 : ℂ)‖ = 1 := by nlinarith [norm_nonneg (v.2 : ℂ), norm_nonneg (w.2 : ℂ)]
    have hw' : ‖(w.2 : ℂ)‖ = 1 := by nlinarith [norm_nonneg (v.2 : ℂ), norm_nonneg (w.2 : ℂ)]
    simpa [hv', hw'] using h₁

private theorem proj_rotate_congr (q : ℍ) {v w : Params} (h : proj v = proj w) :
    proj (rotate q v) = proj (rotate q w) := by
  let a : ℂ := ⟨q.re, q.imI⟩
  let b : ℂ := ⟨q.imJ, -q.imK⟩
  have key (v : Params) : proj (rotate q v) =
      (a ^ 2 * (proj v).1 - 2 * a * conj b * (proj v).2.1 + conj b ^ 2 * (proj v).2.2,
        a * b * (proj v).1 + (a * conj a - b * conj b) * (proj v).2.1 -
          conj a * conj b * (proj v).2.2,
        b ^ 2 * (proj v).1 + 2 * conj a * b * (proj v).2.1 + conj a ^ 2 * (proj v).2.2) := by
    simp only [proj, rotate, map_sub, map_add, map_mul, conj_conj, a, b]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  rw [key, key, h]

private theorem rotate_neg_one (x y : ℂ) (z : closedBall (0 : ℂ) 1) :
    rotate (-1) ((x, y), z) = ((-x, -y), z) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> apply Complex.ext <;> simp [rotate]

private theorem proj_neg (x y : ℂ) (z : closedBall (0 : ℂ) 1) :
    proj ((-x, -y), z) = proj ((x, y), z) := by
  simp [proj]

private theorem proj_rotate_i (v : Params) :
    proj (rotate ⟨0, 1, 0, 0⟩ v) = (-(proj v).1, (proj v).2.1, -(proj v).2.2) := by
  have h : rotate ⟨0, 1, 0, 0⟩ v = ((I * v.1.1, -(I * v.1.2)), v.2) := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> apply Complex.ext <;> simp [rotate]
  rw [h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [proj] <;> grind [I_sq]

private theorem proj_rotate_j (v : Params) :
    proj (rotate ⟨0, 0, 1, 0⟩ v) = ((proj v).2.2, -(proj v).2.1, (proj v).1) := by
  have h : rotate ⟨0, 0, 1, 0⟩ v = ((-v.1.2, v.1.1), v.2) := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> apply Complex.ext <;> simp [rotate]
  rw [h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [proj]
  ring

private theorem eq_zero_of_eq_mul_conj {e z : ℂ} (hz : ‖z‖ < 1) (h : e = z * conj e) : e = 0 := by
  have h' := congrArg norm h
  rw [norm_mul, norm_conj] at h'
  by_contra he
  nlinarith [norm_pos_iff.mpr he]

/-- Over an interior point of the disc, `proj` is injective up to a common sign of the first two
coordinates. -/
private theorem eq_or_eq_neg_of_proj_eq {x y x' y' : ℂ} {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) (h : proj ((x, y), z) = proj ((x', y'), z)) :
    (x' = x ∧ y' = y) ∨ (x' = -x ∧ y' = -y) := by
  simp only [proj, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hz' : 1 - (z : ℂ) * conj (z : ℂ) ≠ 0 := by
    rw [mul_conj']
    norm_cast
    nlinarith [norm_nonneg (z : ℂ)]
  have h₁' := congrArg conj h₁
  have h₃' := congrArg conj h₃
  simp only [map_add, map_mul, map_pow, conj_conj] at h₁' h₃'
  have hx : x' ^ 2 = x ^ 2 := mul_left_cancel₀ hz' (by linear_combination z * h₃' - h₁)
  have hy : y' ^ 2 = y ^ 2 := mul_left_cancel₀ hz' (by linear_combination z * h₁' - h₃)
  have hxy : x * y - x' * y' = 0 := eq_zero_of_eq_mul_conj hz <| by
    simp only [map_sub, map_mul]
    linear_combination h₂
  by_cases hx₀ : x = 0
  · have hx₀' : x' = 0 := by simpa [hx₀] using hx
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hy).imp (⟨hx₀'.trans hx₀.symm, ·⟩)
      (⟨by rw [hx₀, hx₀', neg_zero], ·⟩)
  · refine (sq_eq_sq_iff_eq_or_eq_neg.mp hx).imp (fun h ↦ ⟨h, mul_left_cancel₀ hx₀ ?_⟩)
      (fun h ↦ ⟨h, mul_left_cancel₀ hx₀ ?_⟩)
    · linear_combination -hxy - y' * h
    · linear_combination hxy + y' * h

private theorem proj_twist_congr (s : Circle) {v w : Params} (h : proj v = proj w) :
    proj (twist s v) = proj (twist s w) := by
  have hn := norm_sq_eq_of_proj_eq h
  have hd := (disc_proj v).symm.trans (h ▸ disc_proj w)
  obtain ⟨⟨x, y⟩, z⟩ := v
  obtain ⟨⟨x', y'⟩, z'⟩ := w
  simp only at hn hd
  rw [← hn] at hd
  by_cases h₀ : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_norm_sq_add h₀
    obtain ⟨rfl, rfl⟩ := eq_zero_of_norm_sq_add (hn.symm.trans h₀)
    simp [twist, proj]
  obtain rfl : z = z' := Subtype.ext (mul_right_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.mpr h₀)) hd)
  rcases (norm_le_one z).lt_or_eq with hz | hz
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := eq_or_eq_neg_of_proj_eq hz h
    · rfl
    · rw [← rotate_neg_one, twist_rotate, rotate_neg_one, proj_neg]
  · have hs := mul_conj_circle s
    have key (x y : ℂ) : proj (twist s ((x, y), z)) = (s : ℂ) ^ 2 • proj ((x, y), z) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [proj, twist, height, hz] <;> grind
    rw [key, key, h]

private theorem continuous_proj : Continuous proj := by
  unfold proj
  fun_prop

private theorem isProperMap_proj : IsProperMap proj := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_proj, fun K hK ↦ ?_⟩
  obtain ⟨C, hC⟩ := (hK.image (f := fun w : ℂ × ℂ × ℂ ↦
    ‖w.1‖ ^ 2 + 2 * ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2) (by fun_prop)).bddAbove
  refine ((isCompact_closedBall (0 : ℂ × ℂ) (C + 1)).prod isCompact_univ).of_isClosed_subset
    (hK.isClosed.preimage continuous_proj) fun v hv ↦ ?_
  have h : (1 + ‖(v.2 : ℂ)‖ ^ 2) * (‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2) ^ 2 ≤ C :=
    (norm_sq_proj v).symm.trans_le (hC ⟨_, hv, rfl⟩)
  have h' : (‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2) ^ 2 ≤ C := by
    nlinarith [mul_nonneg (sq_nonneg ‖(v.2 : ℂ)‖) (sq_nonneg (‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2))]
  refine ⟨mem_closedBall_zero_iff.mpr (max_le ?_ ?_), trivial⟩ <;>
    nlinarith [sq_nonneg (‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 - 1), sq_nonneg (‖v.1.1‖ - 1),
      sq_nonneg (‖v.1.2‖ - 1), sq_nonneg ‖v.1.1‖, sq_nonneg ‖v.1.2‖]

private theorem surjective_proj : Surjective proj := by
  rintro ⟨p, q, r⟩
  -- Read a preimage off the Autonne–Takagi factorization of the symmetric matrix of `(p, q, r)`.
  obtain ⟨⟨U, hU⟩, hUA⟩ := Matrix.exists_autonne_takagi !![p, q; q, r]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  let T := Matrix.toEuclideanLin !![p, q; q, r]
  let σ := T.singularValues 0
  let τ := T.singularValues 1
  have hτσ : τ ≤ σ := T.singularValues_antitone zero_le_one
  have hτ₀ : 0 ≤ τ := T.singularValues_nonneg 1
  have hσ₀ : 0 ≤ σ := hτ₀.trans hτσ
  have hentry (i j : Fin 2) : !![p, q; q, r] i j =
      U i 0 * σ * U j 0 + U i 1 * τ * U j 1 := by
    rw [hUA]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, σ, τ, T]
  -- The second column of `U` is determined by the first column and the determinant.
  have hadj : U.adjugate = U.det • star U := by
    rw [← mul_one U.adjugate, ← Matrix.mem_unitaryGroup_iff.mp hU, ← mul_assoc,
      Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  have h₀₁ : U 0 1 = -(U.det * conj (U 1 0)) := by
    simpa [Matrix.adjugate_fin_two, neg_eq_iff_eq_neg] using congrFun₂ hadj 0 1
  have h₁₁ : U 1 1 = U.det * conj (U 0 0) := by
    simpa [Matrix.adjugate_fin_two] using congrFun₂ hadj 0 0
  have hdet : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
  obtain ⟨k, hk₀, hk₁, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ (k : ℂ) * σ = τ :=
    ⟨τ / σ, div_nonneg hτ₀ hσ₀, div_le_one_of_le₀ hτσ hσ₀, by
      rw [← ofReal_mul, div_mul_cancel_of_imp fun h ↦ le_antisymm (h ▸ hτσ) hτ₀]⟩
  have hsqrt : ((√σ : ℝ) : ℂ) ^ 2 = σ := by rw [← ofReal_pow, Real.sq_sqrt hσ₀]
  refine ⟨((√σ * U 0 0, √σ * U 1 0), ⟨U.det ^ 2 * k, ?_⟩), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simpa [hdet, abs_of_nonneg hk₀] using hk₁
  · refine Eq.trans ?_ (hentry 0 0).symm
    simp only [proj, map_mul, conj_ofReal]
    grind
  · refine Eq.trans ?_ (hentry 0 1).symm
    simp only [proj, map_mul, conj_ofReal]
    grind
  · refine Eq.trans ?_ (hentry 1 1).symm
    simp only [proj, map_mul, conj_ofReal]
    grind

/-! ### The counterexample -/

/-- If a nontrivial cube root of unity fixes a point of `ℂ³`, the terms of `proj` that involve the
disc vanish at its preimages. -/
private theorem proj_eq_of_proj_twist_eq {s : Circle} (h₃ : (s : ℂ) ^ 3 = 1) (h₁ : (s : ℂ) ≠ 1)
    {v : Params} (h : proj (twist s v) = proj v) :
    proj v = (v.1.1 ^ 2, v.1.1 * v.1.2, v.1.2 ^ 2) := by
  have hd := (disc_proj (twist s v)).symm.trans (h ▸ disc_proj v)
  rw [norm_sq_twist] at hd
  have hd' : ((s : ℂ) - 1) * (v.2 * ((‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 : ℝ) : ℂ) ^ 2) = 0 := by
    simp only [twist] at hd
    linear_combination hd - s * v.2 * ((‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 : ℝ) : ℂ) ^ 2 * h₃
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hd').resolve_left (sub_ne_zero.mpr h₁)) with hz | hv
  · simp [proj, hz]
  · obtain ⟨hx, hy⟩ :=
      eq_zero_of_norm_sq_add (ofReal_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hv))
    simp [proj, hx, hy]

/-- The product of the unit quaternions and the circle acts continuously on `ℝ⁶` in such a way that
no bijection of `ℝ⁶` makes every transformation of the group linear. -/
private theorem exists_nonlinearizable_action :
    ∃ _ : MulAction (sphere (0 : ℍ) 1 × Circle) (Fin 6 → ℝ),
      ContinuousSMul (sphere (0 : ℍ) 1 × Circle) (Fin 6 → ℝ) ∧
      ∀ φ : (Fin 6 → ℝ) → Fin 6 → ℝ, Bijective φ → ¬ ∀ g : sphere (0 : ℍ) 1 × Circle,
        ∃ L : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ), ∀ x, φ (g • x) = L (φ x) := by
  let e : (ℂ × ℂ × ℂ) ≃L[ℝ] (Fin 6 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let act (g : sphere (0 : ℍ) 1 × Circle) (v : Params) : Params := rotate g.1 (twist g.2 v)
  have hsurj : Surjective (e ∘ proj) := e.surjective.comp surjective_proj
  obtain ⟨A, hA, hact⟩ := exists_mulAction_of_isProperMap (f := e ∘ proj)
    (e.toHomeomorph.isProperMap.comp isProperMap_proj) hsurj act
    (continuous_rotate.comp (Continuous.prodMk (by fun_prop)
      (continuous_twist.comp (Continuous.prodMk (by fun_prop) (by fun_prop)))))
    (fun v ↦ by simp [act, twist_one, rotate_one])
    (fun g h v ↦ by simp [act, twist_rotate, rotate_rotate, twist_twist])
    (fun g v w h ↦ congrArg e (proj_rotate_congr _ (proj_twist_congr _ (e.injective h))))
  refine ⟨A, hA, fun φ hφ hlin ↦ ?_⟩
  -- Compare the quaternions `i` and `j` on the fixed points of a primitive cube root of unity `s`.
  have hroot := Complex.isPrimitiveRoot_exp 3 three_ne_zero
  let s : Circle := ⟨_, mem_sphere_zero_iff_norm.mpr (hroot.norm'_eq_one three_ne_zero)⟩
  have hnorm (q : ℍ) (h : Quaternion.normSq q = 1) : q ∈ sphere (0 : ℍ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
      ← Quaternion.normSq_eq_norm_mul_self, h, one_pow]
  let i : sphere (0 : ℍ) 1 := ⟨⟨0, 1, 0, 0⟩, hnorm _ (by simp [Quaternion.normSq_def'])⟩
  let j : sphere (0 : ℍ) 1 := ⟨⟨0, 0, 1, 0⟩, hnorm _ (by simp [Quaternion.normSq_def'])⟩
  have hi (v : Params) : proj (act (i, 1) v) = (-(proj v).1, (proj v).2.1, -(proj v).2.2) := by
    simp [act, i, twist_one, proj_rotate_i]
  have hj (v : Params) : proj (act (j, 1) v) = ((proj v).2.2, -(proj v).2.1, (proj v).1) := by
    simp [act, j, twist_one, proj_rotate_j]
  have hfix {g : sphere (0 : ℍ) 1 × Circle} {v : Params}
      (h : g • (e ∘ proj) v = (e ∘ proj) v) : proj (act g v) = proj v :=
    e.injective ((hact g v).symm.trans h)
  have hs {v : Params} (h : ((1, s) : sphere (0 : ℍ) 1 × Circle) • (e ∘ proj) v = (e ∘ proj) v) :
      proj v = (v.1.1 ^ 2, v.1.1 * v.1.2, v.1.2 ^ 2) :=
    proj_eq_of_proj_twist_eq hroot.pow_eq_one (hroot.ne_one (by norm_num))
      (by simpa [act, rotate_one] using hfix h)
  let v : Params := ((1, 0), ⟨0, by simp⟩)
  have hv : proj v = (1, 0, 0) := by simp [proj, v]
  have hsv : act (1, s) v = v := by
    have : (s : ℂ) * (s : ℂ) ^ 2 = 1 := (pow_succ' _ _).symm.trans hroot.pow_eq_one
    simp [act, rotate_one, twist, v, height, this]
  have hij := smul_eq_smul_of_linearizable hφ hlin (s := (1, s)) (a := (i, 1)) (b := (j, 1))
    (x := (e ∘ proj) v) (o := 0) (by rw [hact, hsv])
    (Prod.ext (Commute.one_left i) (Commute.one_right s))
    (Prod.ext (Commute.one_left j) (Commute.one_right s))
    (by rw [hact, hact]; exact congrArg e (by simp [hi]))
    (by rw [hact, hact]; exact congrArg e (by simp [hj]))
    (hsurj.forall.mpr fun u hu hu' ↦ by
      have h := hfix hu'
      rw [hi, hs hu] at h
      simp only [Prod.mk.injEq, neg_eq_self, pow_eq_zero_iff two_ne_zero, true_and] at h
      exact e.map_eq_zero_iff.mpr (by simp [hs hu, h]))
    (hsurj.forall.mpr fun u hu hu' ↦ by
      have h := hfix hu'
      rw [hj, hs hu] at h
      simp only [Prod.mk.injEq, neg_eq_self, mul_eq_zero] at h
      have h' : u.1.1 = 0 ∧ u.1.2 = 0 := by
        obtain ⟨h₁, h | h, -⟩ := h
        · exact ⟨h, by simpa [h] using h₁⟩
        · exact ⟨by simpa [h] using h₁.symm, h⟩
      exact e.map_eq_zero_iff.mpr (by simp [hs hu, h']))
  rw [hact, hact] at hij
  have h := e.injective hij
  simp [hi, hj, hv] at h

/--
**Negation of Bogolyubov's Problem 183.**
The statement that it is not the case that for every $n \in \mathbb{N}$ and every compact,
connected, locally connected topological group $G$ acting continuously on $\mathbb{R}^n$ there is a
homeomorphism $\varphi$ of $\mathbb{R}^n$ such that every map $\varphi \circ g \circ \varphi^{-1}$,
for $g \in G$, is linear.

This refutes `ScottishBookProblem183Claim`, the form in which this library formalizes Problem 183 of
the Scottish Book. It agrees with the known negative answer of P. E. Conner and D. Montgomery
(not read; unverified).

Source: N. N. Bogolyubov,
Problem 183 of the Scottish Book; see the commentary in R. D. Mauldin
(ed.), The Scottish Book, 2nd ed. (Birkhäuser, 2015).

Source: P. E. Conner and D. Montgomery, *An example for SO(3)*, Proc. Nat. Acad. Sci. U.S.A. 48
(1962), 1918–1922 (not read; unverified).
-/
theorem bogolyubov183_refuted : ¬ ScottishBookProblem183Claim := by
  intro hclaim
  have : ConnectedSpace (sphere (0 : ℍ) 1) :=
    isConnected_iff_connectedSpace.mp <| isConnected_sphere
      (by rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]; norm_num) _ zero_le_one
  have : Fact (Module.finrank ℝ ℍ = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  have : LocallyConnectedSpace (sphere (0 : ℍ) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨_, _, hnot⟩ := exists_nonlinearizable_action
  obtain ⟨φ, hφ⟩ := hclaim 6 (sphere (0 : ℍ) 1 × Circle)
  exact hnot φ φ.bijective hφ

end MathlibExt.Topology.ScottishBook183Wanted
