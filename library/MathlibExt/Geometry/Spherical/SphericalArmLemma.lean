/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.SphericalArm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Cauchy's spherical arm lemma

The three-vertex comparison turns angle inequalities into inequalities of inner products
across two successive links. Write `Dᵢ` for the difference of the two inner products from
the initial vertex to vertex `i`. In a fan of nondegenerate triangles, four consecutive fan
vectors have a linear dependence. The squared norm of the same linear combination in the
other arm bounds a second difference of the `Dᵢ`. Dividing by a positive linear height
above the initial vertex makes the resulting sequence nondecreasing.

For a flat corner the linear dependence expresses that corner as a positive combination
of its neighbors. This lets us remove the corner and lift equality back to the longer arm.
We use only the open edges of the comparison polygon in the induction: when an endpoint
of the reference polygon is flat, the corresponding endpoint need not be flat.
-/

@[expose] public section

open InnerProductGeometry
open scoped InnerProductSpace

namespace MetaMathlibExt.SphericalArm

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Point" => Metric.sphere (0 : E) 1
local notation "arc" =>
  @Dist.dist Point (@PseudoMetricSpace.toDist Point
    (@MetricSpace.toPseudoMetricSpace Point (sphereAngleMetricSpace E)))

private theorem arc_mem {n : ℕ} {x : Fin (n + 3) → Point} (hx : IsConvexSphericalPolygon x)
    {i j : Fin (n + 3)} (hij : i ≠ j) : arc (x i) (x j) ∈ Set.Ioo 0 Real.pi := by
  rw [sphereAngleMetricSpace_dist]
  constructor
  · refine (angle_nonneg _ _).lt_of_ne fun h ↦ hij (hx.1 (Subtype.ext ?_))
    exact eq_of_angle_eq_zero_of_norm_eq h.symm (by simp)
  · refine (angle_le_pi _ _).lt_of_ne fun hp ↦ ?_
    obtain ⟨w, hw⟩ := hx.2.1
    obtain ⟨_, r, hr, he⟩ := angle_eq_pi_iff.mp hp
    have hn := hw j
    rw [he, real_inner_smul_right] at hn
    exact (mul_neg_of_neg_of_pos hr (hw i)).not_gt hn

private theorem arc_comm (p q : Point) : arc p q = arc q p := angle_comm _ _

private theorem two_links {n : ℕ} {x y : Fin (n + 3) → Point} (hx : IsConvexSphericalPolygon x)
    (hs : ∀ i : Fin (n + 2), arc (x i.castSucc) (x i.succ) = arc (y i.castSucc) (y i.succ))
    (i : Fin (n + 1)) :
    (arc (x i.castSucc.castSucc) (x i.succ.succ) ≤ arc (y i.castSucc.castSucc) (y i.succ.succ) ↔
      sphericalAngle (x i.succ.castSucc) (x i.castSucc.castSucc) (x i.succ.succ) ≤
        sphericalAngle (y i.succ.castSucc) (y i.castSucc.castSucc) (y i.succ.succ)) ∧
    (arc (x i.castSucc.castSucc) (x i.succ.succ) = arc (y i.castSucc.castSucc) (y i.succ.succ) ↔
      sphericalAngle (x i.succ.castSucc) (x i.castSucc.castSucc) (x i.succ.succ) =
        sphericalAngle (y i.succ.castSucc) (y i.castSucc.castSucc) (y i.succ.succ)) := by
  have h₁ := arc_mem hx (i := i.castSucc.castSucc) (j := i.succ.castSucc)
    (fun h ↦ by have := congrArg Fin.val h; simp at this)
  have h₂ := arc_mem hx (i := i.succ.succ) (j := i.succ.castSucc)
    (fun h ↦ by have := congrArg Fin.val h; simp at this)
  have h₂' := (arc_comm _ _).trans ((hs i.succ).trans (arc_comm _ _))
  exact ⟨dist_le_iff_sphericalAngle_le _ _ _ _ _ _ h₁ h₂ (hs i.castSucc) h₂',
    dist_eq_iff_sphericalAngle_eq _ _ _ _ _ _ h₁ h₂ (hs i.castSucc) h₂'⟩

private noncomputable def g (p q : Point) : ℝ := ⟪(p : E), (q : E)⟫_ℝ
private noncomputable def vol (a b u : Point) : ℝ :=
  ⟪EuclideanSpace.cross (a : E) (b : E), (u : E)⟫_ℝ

private theorem g_self (p : Point) : g p p = 1 := by simp [g]

private theorem g_eq_cos (p q : Point) : g p q = Real.cos (arc p q) :=
  inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere p) (norm_eq_of_mem_sphere q)

private theorem arc_eq_iff_g_eq {p q p' q' : Point} : arc p q = arc p' q' ↔ g p q = g p' q' := by
  rw [g_eq_cos, g_eq_cos]
  exact ⟨congrArg Real.cos, Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩⟩

private theorem gram_expand (a b u v : Point) :
    (1 - g a b ^ 2) * g u v = g a u * g a v + g b u * g b v -
      g a b * (g a u * g b v + g b u * g a v) + vol a b u * vol a b v := by
  have alg (A B U V : E) :
      (⟪A, A⟫_ℝ * ⟪B, B⟫_ℝ - ⟪A, B⟫_ℝ ^ 2) * ⟪U, V⟫_ℝ =
      ⟪B, B⟫_ℝ * ⟪A, U⟫_ℝ * ⟪A, V⟫_ℝ + ⟪A, A⟫_ℝ * ⟪B, U⟫_ℝ * ⟪B, V⟫_ℝ
        - ⟪A, B⟫_ℝ * (⟪A, U⟫_ℝ * ⟪B, V⟫_ℝ + ⟪B, U⟫_ℝ * ⟪A, V⟫_ℝ) +
      ⟪EuclideanSpace.cross A B, U⟫_ℝ * ⟪EuclideanSpace.cross A B, V⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_ofLp_dotProduct, EuclideanSpace.ofLp_cross, dotProduct,
      Fin.sum_univ_three, cross_apply]
    simp
    ring
  simpa only [g, vol, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_mul]
    using alg a b u v
private theorem same_side_hinge (a b u v a' b' u' v' : Point)
    (hab : arc a b ∈ Set.Ioo 0 Real.pi) (e : g a b = g a' b')
    (p : g a u = g a' u') (q : g b u = g b' u')
    (r : g a v = g a' v') (s : g b v = g b' v')
    (h : 0 ≤ vol a b u * vol a b v) (h' : 0 ≤ vol a' b' u' * vol a' b' v') :
    g u v = g u' v' := by
  have sq (w w' : Point) (f : g a w = g a' w') (k : g b w = g b' w') :
      vol a b w ^ 2 = vol a' b' w' ^ 2 := by
    have h₁ := gram_expand a b w w
    have h₂ := gram_expand a' b' w' w'
    rw [g_self, e, f, k] at h₁
    rw [g_self] at h₂
    nlinarith only [h₁, h₂]
  have prod : vol a b u * vol a b v = vol a' b' u' * vol a' b' v' := by
    apply (sq_eq_sq₀ h h').mp
    rw [mul_pow, mul_pow, sq u u' p q, sq v v' r s]
  have hd : 0 < 1 - g a b ^ 2 := by
    rw [g_eq_cos]
    nlinarith [Real.sin_sq_add_cos_sq (arc a b),
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hab.1 hab.2)]
  apply mul_left_cancel₀ hd.ne'
  rw [gram_expand, e, p, q, r, s, prod, ← gram_expand, ← e]
private noncomputable def lin4 (A B C D : ℝ) (p u v w : Point) : E :=
  A • (p : E) - B • (u : E) + C • (v : E) - D • (w : E)

private theorem circuit (s : ℝ) (p u v w : Point) :
    lin4 (s * vol u v w) (s * vol p v w) (s * vol p u w) (s * vol p u v) p u v w = 0 := by
  ext i
  fin_cases i <;>
    simp [lin4, vol, EuclideanSpace.inner_eq_ofLp_dotProduct, EuclideanSpace.ofLp_cross,
      cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem expand_lin4 (A B C D : ℝ) (p u v w : Point) : let z := lin4 A B C D p u v w
    ⟪z, z⟫_ℝ = A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 + 2 *
      (-A * B * g p u + A * C * g p v - A * D * g p w
      - B * C * g u v + B * D * g u w - C * D * g v w) := by
    dsimp only
    simp only [lin4, g, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
      real_inner_comm (u : E) (p : E),
      real_inner_comm (v : E) (p : E), real_inner_comm (w : E) (p : E),
      real_inner_comm (v : E) (u : E), real_inner_comm (w : E) (u : E),
      real_inner_comm (w : E) (v : E)]
    ring

private theorem local_stress (A B C D : ℝ) (p u v w p' u' v' w' : Point)
    (h : lin4 A B C D p u v w = 0) (e : g u v = g u' v') (f : g v w = g v' w') :
    B * D * (g u w - g u' w') ≤ A * (B * (g p u - g p' u') - C * (g p v - g p' v')
      + D * (g p w - g p' w')) := by
  have h₁ := expand_lin4 A B C D p u v w
  dsimp only at h₁
  rw [h, inner_zero_left, e, f] at h₁
  have h₂ : 0 ≤ ⟪lin4 A B C D p' u' v' w', lin4 A B C D p' u' v' w'⟫_ℝ := real_inner_self_nonneg
  rw [expand_lin4] at h₂
  linarith only [h₁, h₂]

private theorem flat_transfer (b c d : ℝ) (p u v w p' u' v' w' : Point)
    (hb : 0 < b) (hd : 0 < d) (hc : lin4 0 b c d p u v w = 0)
    (e : g u v = g u' v') (f : g v w = g v' w') (hgap : g u' w' ≤ g u w) :
    lin4 0 b c d p' u' v' w' = 0 := by
  have h := local_stress 0 b c d p u v w p' u' v' w' hc e f
  rw [zero_mul] at h
  have hw := le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right h (mul_pos hb hd))) hgap
  have h₁ := expand_lin4 0 b c d p u v w
  dsimp only at h₁
  rw [hc, inner_zero_left, e, f, hw] at h₁
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [expand_lin4]
  simpa only [neg_zero, zero_mul, add_zero, zero_add] using h₁.symm

private theorem dot_flat (p u v w : Point) (b c d : ℝ) (hc : lin4 0 b c d p u v w = 0) :
    b * g p u - c * g p v + d * g p w = 0 := by
  have h := congrArg (fun t : E ↦ ⟪(p : E), t⟫_ℝ) hc
  simp only [lin4, inner_sub_right, inner_add_right, real_inner_smul_right, zero_mul,
    inner_zero_right] at h
  unfold g
  linarith

private theorem stress_rec_nonneg (a b c d : ℝ) (p u v w p' u' v' w' : Point)
    (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d) (hc : lin4 a b c d p u v w = 0)
    (e : g u v = g u' v') (f : g v w = g v' w') (hg : g u' w' ≤ g u w) :
    0 ≤ b * (g p u - g p' u') - c * (g p v - g p' v') + d * (g p w - g p' w') := by
  rcases ha.eq_or_lt with he | he
  · subst a
    have hc' := flat_transfer b c d p u v w p' u' v' w' hb hd hc e f hg
    linarith only [dot_flat p u v w b c d hc, dot_flat p' u' v' w' b c d hc']
  · exact nonneg_of_mul_nonneg_right ((mul_nonneg (mul_pos hb hd).le (sub_nonneg.mpr hg)).trans
      (local_stress a b c d p u v w p' u' v' w' hc e f)) he

private theorem height_circuit (z : E) (a b c d : ℝ) (p u v w : Point)
    (hc : lin4 a b c d p u v w = 0) (hz : ⟪z, (p : E)⟫_ℝ = 0) :
    b * ⟪z, (u : E)⟫_ℝ - c * ⟪z, (v : E)⟫_ℝ + d * ⟪z, (w : E)⟫_ℝ = 0 := by
  have h := congrArg (fun t : E ↦ ⟪z, t⟫_ℝ) hc
  simp only [lin4, inner_sub_right, inner_add_right, real_inner_smul_right, hz,
    mul_zero, inner_zero_right] at h
  linarith

private theorem wronskian_step {b c d u v w h k l : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hk : 0 < k) (hrec : 0 ≤ b * u - c * v + d * w)
    (height : b * h - c * k + d * l = 0) (prev : 0 ≤ v * h - u * k) :
    0 ≤ w * k - v * l := by
  have eq : d * (w * k - v * l) = (b * u - c * v + d * w) * k + b * (v * h - u * k) := by
    linear_combination - v * height
  apply nonneg_of_mul_nonneg_right _ hd
  rw [eq]
  exact add_nonneg (mul_nonneg hrec hk.le) (mul_nonneg hb.le prev)

-- With positive signed minors and a separating height, the endpoint comparison follows
-- by a scalar second-order recurrence. The comparison polygon needs no convexity here.
private theorem strict_fan_comparison {N : ℕ} (hN : 2 ≤ N) (x y : ℕ → Point) (s : ℝ) (z : E)
    (hz : ⟪z, (x 0 : E)⟫_ℝ = 0) (hzpos : ∀ i, 1 ≤ i → i ≤ N → 0 < ⟪z, (x i : E)⟫_ℝ)
    (hs : ∀ i, i < N → g (x i) (x (i + 1)) = g (y i) (y (i + 1)))
    (hg : ∀ i, i + 2 ≤ N → g (y i) (y (i + 2)) ≤ g (x i) (x (i + 2)))
    (hfan : ∀ i, 1 ≤ i → i < N → 0 < s * vol (x 0) (x i) (x (i + 1)))
    (hturn : ∀ i, i + 2 ≤ N → 0 ≤ s * vol (x i) (x (i + 1)) (x (i + 2))) :
    g (y 0) (y N) ≤ g (x 0) (x N) ∧ (g (x 0) (x N) = g (y 0) (y N) →
      ∀ i, i + 2 ≤ N → g (x i) (x (i + 2)) = g (y i) (y (i + 2))) := by
  let H (i : ℕ) := ⟪z, (x i : E)⟫_ℝ
  let delta (i : ℕ) := g (x 0) (x i) - g (y 0) (y i)
  have d1 : delta 1 = 0 := sub_eq_zero.mpr (hs 0 (by omega))
  have d2 : 0 ≤ delta 2 := sub_nonneg.mpr (hg 0 hN)
  have W (j : ℕ) (hj : j + 2 ≤ N) : 0 ≤ delta (j + 2) * H (j + 1) - delta (j + 1) * H (j + 2) := by
    induction j with
    | zero => simpa [d1] using mul_nonneg d2 (hzpos 1 (by omega) (by omega)).le
    | succ k ih =>
      let i := k + 1
      have hi : i + 2 ≤ N := hj
      have hc := circuit s (x 0) (x i) (x (i + 1)) (x (i + 2))
      have hb := hfan (i + 1) (by omega) (by omega)
      have hd := hfan i (by dsimp [i]; omega) (by omega)
      exact wronskian_step hb hd (hzpos (i + 1) (by omega) (by omega))
        (stress_rec_nonneg _ _ _ _ _ _ _ _ (y 0) (y i) (y (i + 1)) (y (i + 2)) (hturn i hi)
          hb hd hc (hs i (by omega)) (hs (i + 1) (by omega)) (hg i hi))
        (height_circuit z _ _ _ _ _ _ _ _ hc hz) (ih (by omega))
  have mono (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
      delta i / H i ≤ delta j / H j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      apply (ih (by omega)).trans
      apply (div_le_div_iff₀ (hzpos _ (by omega) (by omega)) (hzpos _ (by omega) hj)).mpr
      linarith only [W l hj]
  have m (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i ≤ N) : 0 ≤ delta i / H i := by
    simpa [d1] using mono 1 i le_rfl h₁ h₂
  have hfinal : 0 ≤ delta N := by
    have ht := (le_div_iff₀ (hzpos N (by omega) le_rfl)).mp (m N (by omega) le_rfl)
    simpa only [zero_mul] using ht
  refine ⟨sub_nonneg.mp hfinal, ?_⟩
  intro he i hi
  have eq (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ N) : delta k = 0 := by
    have t := mono k N h₁ h₂ le_rfl
    rw [show delta N = 0 from sub_eq_zero.mpr he, zero_div] at t
    exact (div_eq_zero_iff.mp (le_antisymm t (m k h₁ h₂))).resolve_right (hzpos _ h₁ h₂).ne'
  cases i with
  | zero => exact sub_eq_zero.mp (eq 2 (by omega) hi)
  | succ k =>
    let i := k + 1
    have hs' := local_stress _ _ _ _ _ _ _ _ (y 0) (y i) (y (i + 1)) (y (i + 2))
      (circuit s (x 0) (x i) (x (i + 1)) (x (i + 2))) (hs i (by dsimp [i]; omega))
      (hs (i + 1) (by dsimp [i]; omega))
    change _ ≤ _ * (_ * delta i - _ * delta (i + 1) + _ * delta (i + 2)) at hs'
    have hi₀ : 1 ≤ i := Nat.succ_pos _
    have hi₂ : i + 2 ≤ N := hi
    rw [eq i hi₀ (by omega), eq (i + 1) (by omega) (by omega), eq (i + 2) (by omega) hi₂] at hs'
    simp only [mul_zero, sub_zero, add_zero] at hs'
    have hbd := mul_pos (hfan (i + 1) (by omega) (by omega)) (hfan i hi₀ (by omega))
    have hle := nonpos_of_mul_nonpos_right hs' hbd
    exact le_antisymm (sub_nonpos.mp hle) (hg i hi₂)

private def idx (n i : ℕ) : Fin (n + 3) := ⟨min i (n + 2), by omega⟩

private theorem idx_val (n i : ℕ) (hi : i ≤ n + 2) : (idx n i).val = i := Nat.min_eq_left hi

private theorem idx_next {n i : ℕ} (hi : i < n + 2) : idx n i + 1 = idx n (i + 1) := by
  apply Fin.ext
  change ((idx n i).val + 1 % (n + 3)) % (n + 3) = (idx n (i + 1)).val
  rw [idx_val n i hi.le, idx_val n (i + 1) (by omega), Nat.mod_eq_of_lt (show 1 < n + 3 by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem idx_ne {n i j : ℕ} (hi : i ≤ n + 2) (hj : j ≤ n + 2) (h : i ≠ j) :
    idx n i ≠ idx n j := fun e ↦ h ((idx_val _ _ hi).symm.trans
      ((congrArg Fin.val e).trans (idx_val _ _ hj)))

private theorem vol_cycle (p q r : Point) : vol p q r = vol q r p := by
  unfold vol
  exact (real_inner_comm (r : E) _).trans ((EuclideanSpace.inner_cross_permutation r p q).trans
    (real_inner_comm _ (p : E)))

private theorem g_le_iff {p q r t : Point} : g r t ≤ g p q ↔ arc p q ≤ arc r t := by
  rw [g_eq_cos, g_eq_cos]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩

-- A witness for strict support on every edge is the normalized sum of all vertices.
private theorem edge_witness {n : ℕ} {x : Fin (n + 3) → Point} (hx : IsConvexSphericalPolygon x)
    {s : ℝ} (sn : s ≠ 0) (hs : ∀ i j, 0 ≤ s * vol (x i) (x (i + 1)) (x j)) :
    ∃ p : Point, ∀ i, 0 < s * vol p (x i) (x (i + 1)) := by
  have some_pos (i : Fin (n + 3)) : ∃ j, 0 < s * vol (x i) (x (i + 1)) (x j) := by
    by_contra! hn
    let z := EuclideanSpace.cross (x i : E) (x (i + 1) : E)
    have hi : i ≠ i + 1 := by
      intro he
      have h := congrArg (fun j : Fin (n + 3) ↦ j - i) he
      simp at h
    obtain ⟨h₁, h₂⟩ := arc_mem hx hi
    rw [sphereAngleMetricSpace_dist] at h₁ h₂
    have hnorm : 0 < ‖z‖ := by
      simpa only [z, EuclideanSpace.norm_cross, norm_eq_of_mem_sphere, one_mul] using
        Real.sin_pos_of_pos_of_lt_pi h₁ h₂
    let w : Point := ⟨NormedSpace.normalize z, by
      simpa only [Metric.mem_sphere, dist_zero_right] using
        NormedSpace.norm_normalize (norm_pos_iff.mp hnorm)⟩
    have hw (j : Fin (n + 3)) : ⟪(w : E), (x j : E)⟫_ℝ = 0 := by
      have hz := (mul_eq_zero.mp (le_antisymm (hn j) (hs i j))).resolve_left sn
      change ⟪‖z‖⁻¹ • z, (x j : E)⟫_ℝ = 0
      rw [real_inner_smul_left, show ⟪z, (x j : E)⟫_ℝ = 0 from hz, mul_zero]
    obtain ⟨a, b, c, hdet⟩ := hx.2.2.2
    have hc := congrArg (fun v : E ↦ ⟪(w : E), v⟫_ℝ) (circuit 1 (x a) (x b) (x c) w)
    simp only [lin4, inner_sub_right, inner_add_right, real_inner_smul_right, hw,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_mul, mul_one,
      mul_zero, sub_zero, add_zero, zero_sub, inner_zero_right, neg_eq_zero] at hc
    exact hdet hc
  let z : E := ∑ i, (x i : E)
  obtain ⟨h, hh⟩ := hx.2.1
  have hpos : 0 < ⟪h, z⟫_ℝ := by
    simpa only [z, inner_sum] using Finset.sum_pos (fun i (_ : i ∈ Finset.univ) ↦ hh i)
      Finset.univ_nonempty
  have hn : z ≠ 0 := by intro he; simp [he] at hpos
  let p : Point := ⟨NormedSpace.normalize z, by
    simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hn⟩
  refine ⟨p, fun i ↦ ?_⟩
  rw [vol_cycle]
  obtain ⟨j, hj⟩ := some_pos i
  have hsum := Finset.sum_pos' (fun k (_ : k ∈ Finset.univ) ↦ hs i k)
    ⟨j, Finset.mem_univ _, hj⟩
  change 0 < s * ⟪_, ‖z‖⁻¹ • z⟫_ℝ
  rw [real_inner_smul_right, mul_left_comm, show ⟪EuclideanSpace.cross (x i : E) (x (i + 1) : E),
    z⟫_ℝ = ∑ j, vol (x i) (x (i + 1)) (x j) by simp [z, vol, inner_sum], Finset.mul_sum]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hsum


private def edge (N i j : ℕ) : Prop := (i < N ∧ j = i + 1) ∨ (i = N ∧ j = 0)
private def before (N k : ℕ) := if k = 0 then N else k - 1
private def afterV (N k : ℕ) := if k = N then 0 else k + 1
private def skip (k i : ℕ) := if i < k then i else i + 1
private noncomputable def gap (x y : ℕ → Point) (i j : ℕ) := g (x i) (x j) - g (y i) (y j)
private def blend (x : ℕ → Point) (u k v : ℕ) (a b : ℝ) :=
  (x k : E) = a • (x u : E) + b • (x v : E)

private theorem gap_symm (x y : ℕ → Point) (i j : ℕ) : gap x y i j = gap x y j i := by
  unfold gap g
  rw [real_inner_comm (x i : E) (x j : E), real_inner_comm (y i : E) (y j : E)]

private theorem gap_diag (x y : ℕ → Point) (i : ℕ) : gap x y i i = 0 := by simp [gap, g_self]

private theorem blend_gap {x y : ℕ → Point} {u k v : ℕ} {a b : ℝ}
    (ex : blend x u k v a b) (ey : blend y u k v a b) (i : ℕ) :
    gap x y i k = a * gap x y i u + b * gap x y i v := by
  unfold blend at ex ey
  simp only [gap, g, ex, ey, inner_add_right, real_inner_smul_right]
  ring

private theorem blend_balance {x y : ℕ → Point} {u k v : ℕ} {a b : ℝ}
    (ex : blend x u k v a b) :
    let S := a * gap x y u k + b * gap x y k v - a * b * gap x y u v
    0 ≤ S ∧ (S = 0 → blend y u k v a b) := by
  dsimp only
  let R (t : ℕ → Point) := lin4 0 a 1 b (t k) (t u) (t k) (t v)
  have iffR (t : ℕ → Point) : R t = 0 ↔ blend t u k v a b := by
    unfold R lin4 blend
    simp only [zero_smul, zero_sub, one_smul]
    constructor <;> intro h <;> linear_combination (norm := module) h
  have hx := expand_lin4 0 a 1 b (x k) (x u) (x k) (x v)
  have hy := expand_lin4 0 a 1 b (y k) (y u) (y k) (y v)
  change ⟪R x, R x⟫_ℝ = _ at hx
  change ⟪R y, R y⟫_ℝ = _ at hy
  rw [(iffR x).mpr ex, inner_zero_left] at hx
  have he : ⟪R y, R y⟫_ℝ = 2 * (a * gap x y u k + b * gap x y k v - a * b * gap x y u v) := by
    unfold gap
    linear_combination hy - hx
  have hn : 0 ≤ ⟪R y, R y⟫_ℝ := real_inner_self_nonneg
  refine ⟨by linarith only [he, hn], fun h ↦ (iffR y).mp ?_⟩
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [he, h, mul_zero])

-- The comparison polygon only needs supporting open edges. This is important when a
-- straight endpoint of the reference arm is removed but the other endpoint is not straight.
private structure Arm (N : ℕ) (x y : ℕ → Point) (s r : ℝ) (p : Point) (z : E) : Prop where
  arc_mem : ∀ i j, i ≤ N → j ≤ N → i ≠ j → arc (x i) (x j) ∈ Set.Ioo 0 Real.pi
  hemi : ∀ i, i ≤ N → 0 < ⟪z, (x i : E)⟫_ℝ
  side : ∀ i j, edge N i j → ∀ k, k ≤ N → 0 ≤ s * vol (x i) (x j) (x k)
  inside : ∀ i j, edge N i j → 0 < s * vol p (x i) (x j)
  other : ∀ i, i < N → ∀ k, k ≤ N → 0 ≤ r * vol (y i) (y (i + 1)) (y k)
  lengths : ∀ i, i < N → gap x y i (i + 1) = 0
  hinges : ∀ i, i + 2 ≤ N → 0 ≤ gap x y i (i + 2)

private theorem blend_side (t : ℕ → Point) {u k v : ℕ} {a b : ℝ} (ex : blend t u k v a b)
    (s : ℝ) (w : Point) : s * vol (t u) (t k) w = b * (s * vol (t u) (t v) w) := by
  unfold blend at ex
  simp only [vol, ex, map_add, map_smul, EuclideanSpace.cross_self, smul_zero, zero_add,
    real_inner_smul_left]
  ring

private def exposed (N : ℕ) (x : ℕ → Point) (i : ℕ) :=
  ∃ h : E, ⟪h, (x i : E)⟫_ℝ = 0 ∧ ∀ j, j ≤ N → i ≠ j → 0 < ⟪h, (x j : E)⟫_ℝ

private theorem repeated_first (a b : Point) : vol a b a = 0 :=
  (real_inner_comm (a : E) _).trans (EuclideanSpace.inner_self_cross _ _)

private theorem repeated_last (a b : Point) : vol a b b = 0 :=
  (real_inner_comm (b : E) _).trans (EuclideanSpace.inner_cross_self _ _)

private theorem expose_or_flat {N : ℕ} {x y : ℕ → Point} {s r : ℝ} {p : Point} {z : E}
    (h : Arm N x y s r p z) (k : ℕ) (hk : k ≤ N) : exposed N x k ∨
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ blend x (before N k) k (afterV N k) a b := by
  let u := before N k
  let v := afterV N k
  have eu : edge N u k := by dsimp [u, before, edge]; split <;> omega
  have ev : edge N k v := by dsimp [v, afterV, edge]; split <;> omega
  have hu : u ≤ N := by dsimp [u, before]; split <;> omega
  have hv : v ≤ N := by dsimp [v, afterV]; split <;> omega
  have hd := h.inside u k eu
  have hb := h.inside k v ev
  by_cases ht : vol (x u) (x k) (x v) = 0
  · right
    let B := s * vol p (x k) (x v)
    let C := s * vol p (x u) (x v)
    let D := s * vol p (x u) (x k)
    have hc := circuit s p (x u) (x k) (x v)
    rw [ht, mul_zero] at hc
    change lin4 0 B C D p (x u) (x k) (x v) = 0 at hc
    have ex : C • (x k : E) = B • (x u : E) + D • (x v : E) := by
      simp only [lin4, zero_smul, zero_sub] at hc
      linear_combination (norm := module) hc
    have e := congrArg (fun q : E ↦ ⟪z, q⟫_ℝ) ex
    simp only [real_inner_smul_right, inner_add_right] at e
    have hcpos : 0 < C * ⟪z, (x k : E)⟫_ℝ := e ▸ add_pos (mul_pos hb (h.hemi u hu))
      (mul_pos hd (h.hemi v hv))
    have hp := pos_of_mul_pos_left hcpos (h.hemi k hk).le
    refine ⟨C⁻¹ * B, C⁻¹ * D, mul_pos (inv_pos.mpr hp) hb, mul_pos (inv_pos.mpr hp) hd, ?_⟩
    simpa only [blend, smul_smul, smul_add, inv_mul_cancel₀ hp.ne', one_smul] using
      congrArg (fun q : E ↦ C⁻¹ • q) ex
  · left
    let l := s • EuclideanSpace.cross (x u : E) (x k : E)
      + s • EuclideanSpace.cross (x k : E) (x v : E)
    have hl (j) : ⟪l, (x j : E)⟫_ℝ = s * vol (x u) (x k) (x j) + s * vol (x k) (x v) (x j) := by
      simp only [l, vol, inner_add_left, real_inner_smul_left]
    refine ⟨l, by rw [hl, repeated_last, repeated_first, mul_zero, add_zero], fun j hj hkj ↦ ?_⟩
    have h₁ := h.side u k eu j hj
    have h₂ := h.side k v ev j hj
    rw [hl]
    apply lt_of_le_of_ne (add_nonneg h₁ h₂)
    intro eq
    have sn : s ≠ 0 := fun es ↦ by simp [es] at hd
    have ez := (mul_eq_zero.mp (le_antisymm (by linarith only [eq, h₂]) h₁)).resolve_left sn
    have fz := (mul_eq_zero.mp (le_antisymm (by linarith only [eq, h₁]) h₂)).resolve_left sn
    have cir := circuit 1 (x u) (x k) (x v) (x j)
    simp only [lin4, ez, fz, one_mul, zero_smul, zero_sub, add_zero] at cir
    have dot (w : Point) := congrArg (fun q : E ↦ ⟪(w : E), q⟫_ℝ) cir
    have e := dot (x k)
    have f := dot (x j)
    simp only [inner_sub_right, inner_neg_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one,
      real_inner_comm (x j : E) (x k : E)] at e f
    have hsin := h.arc_mem k j hk hj hkj
    have hpos : 0 < 1 - g (x k) (x j) ^ 2 := by
      rw [g_eq_cos]
      nlinarith [Real.sin_sq_add_cos_sq (arc (x k) (x j)),
        sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hsin.1 hsin.2)]
    apply ht
    apply (mul_eq_zero.mp (show
      vol (x u) (x k) (x v) * (1 - g (x k) (x j) ^ 2) = 0 from ?_)).resolve_right hpos.ne'
    dsimp only [g]
    rw [real_inner_comm (x j : E) (x k : E)]
    linear_combination ⟪(x j : E), (x k : E)⟫_ℝ * e - f

private theorem pos_of_exposed {N : ℕ} {x y : ℕ → Point} {s r : ℝ} {p : Point} {z : E}
    (h : Arm N x y s r p z) (hex : ∀ k, k ≤ N → exposed N x k) {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i < N) :
    0 < s * vol (x 0) (x i) (x (i + 1)) := by
  have e : edge N i (i + 1) := Or.inl ⟨h₂, rfl⟩
  rw [vol_cycle]
  apply lt_of_le_of_ne (h.side _ _ e 0 (by omega))
  intro ez
  have sn : s ≠ 0 := fun es ↦ by have := h.inside _ _ e; simp [es] at this
  have ht := (mul_eq_zero.mp ez.symm).resolve_left sn
  let B := s * vol p (x (i + 1)) (x 0)
  let C := s * vol p (x i) (x 0)
  let D := s * vol p (x i) (x (i + 1))
  have hd : 0 < D := h.inside _ _ e
  have hc := circuit s p (x i) (x (i + 1)) (x 0)
  rw [ht, mul_zero] at hc
  change lin4 0 B C D p (x i) (x (i + 1)) (x 0) = 0 at hc
  have ev (w : E) : B * ⟪w, (x i : E)⟫_ℝ - C * ⟪w, (x (i + 1) : E)⟫_ℝ
    + D * ⟪w, (x 0 : E)⟫_ℝ = 0 := by
    have e := congrArg (fun t : E ↦ ⟪w, t⟫_ℝ) hc
    simp only [lin4, inner_sub_right, inner_add_right, real_inner_smul_right, zero_mul,
      inner_zero_right] at e
    linarith
  obtain ⟨w, hw, hw'⟩ := hex i (by omega)
  obtain ⟨v, hv, hv'⟩ := hex (i + 1) (by omega)
  obtain ⟨t, ht₀, ht'⟩ := hex 0 (by omega)
  have cpos : 0 < C := by
    have epos := ev w
    rw [hw, mul_zero] at epos
    exact pos_of_mul_pos_left (by linarith only [epos, mul_pos hd (hw' 0 (by omega) (by omega))])
      (hw' (i + 1) (by omega) (by omega)).le
  have bneg : B < 0 := by
    have eneg := ev v
    rw [hv, mul_zero] at eneg
    exact neg_of_mul_neg_left (by linarith only [eneg, mul_pos hd (hv' 0 (by omega) (by omega))])
      (hv' i (by omega) (by omega)).le
  have econ := ev t
  rw [ht₀, mul_zero] at econ
  linarith only [econ, mul_neg_of_neg_of_pos bneg (ht' i (by omega) (by omega)),
    mul_pos cpos (ht' (i + 1) (by omega) (by omega))]

private theorem skip_le {N i : ℕ} (k : ℕ) (hi : i ≤ N) : skip k i ≤ N + 1 := by
  unfold skip; split <;> omega

private theorem skip_inj (k : ℕ) : Function.Injective (skip k) := by
  intro i j h
  unfold skip at h
  split_ifs at h <;> omega

private theorem skip_surj {N k i : ℕ} (hk : k ≤ N + 1) (hi : i ≤ N + 1) (hik : i ≠ k) :
    ∃ j ≤ N, skip k j = i := by
  by_cases hl : i < k
  · exact ⟨i, by omega, ite_eq_left hl⟩
  · exact ⟨i - 1, by omega, by simp [skip, show ¬ i - 1 < k by omega]; omega⟩

-- The image of a surviving edge is either an old edge or the pair across the removed corner.
private theorem skip_edge {N i j k : ℕ} (hk : k ≤ N + 1) (e : edge N i j) :
    edge (N + 1) (skip k i) (skip k j) ∨
      skip k i = before (N + 1) k ∧ skip k j = afterV (N + 1) k := by
  rcases e with ⟨hi, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold edge skip before afterV <;> split_ifs <;> omega

private theorem skip_link {N i k : ℕ} (hi : i < N) :
    skip k (i + 1) = skip k i + 1 ∨
      0 < k ∧ k < N + 1 ∧ skip k i = before (N + 1) k ∧ skip k (i + 1) = afterV (N + 1) k := by
  unfold skip before afterV
  split_ifs <;> omega

private theorem cut_data {N k : ℕ} {x y : ℕ → Point} {s r a b : ℝ} {p : Point} {z : E}
    (h : Arm (N + 1) x y s r p z) (hk : k ≤ N + 1) (ha : 0 < a) (hb : 0 < b)
    (ex : blend x (before (N + 1) k) k (afterV (N + 1) k) a b) :
    Arm N (x ∘ skip k) (y ∘ skip k) s r p z := by
  let u := before (N + 1) k
  let v := afterV (N + 1) k
  have eu : edge (N + 1) u k := by dsimp [u, before, edge]; split <;> omega
  have interior (h₁ : 0 < k) (h₂ : k < N + 1) :
      gap x y u v = 0 ∧ blend y u k v a b := by
    have uk : u + 1 = k := by simp [u, before, h₁.ne']; omega
    have kv : v = k + 1 := ite_eq_right h₂.ne
    have h₃ : gap x y u k = 0 := uk ▸ h.lengths u (by omega)
    have h₄ : gap x y k v = 0 := kv ▸ h.lengths k h₂
    have h₅ : 0 ≤ gap x y u v := by
      rw [show v = u + 2 by omega]
      exact h.hinges u (by omega)
    obtain ⟨m, hm⟩ := blend_balance ex
    change 0 ≤ a * gap x y u k + b * gap x y k v - a * b * gap x y u v at m
    have eg : gap x y u v = 0 := by
      simp only [h₃, h₄, mul_zero, add_zero, zero_sub, neg_nonneg] at m
      exact le_antisymm (nonpos_of_mul_nonpos_right m (mul_pos ha hb)) h₅
    exact ⟨eg, hm (by rw [h₃, h₄, eg]; ring)⟩
  refine ⟨fun i j hi hj hij ↦ h.arc_mem _ _ (skip_le k hi) (skip_le k hj)
    (fun eq ↦ hij (skip_inj k eq)), fun i hi ↦ h.hemi _ (skip_le k hi), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j e t ht
    rcases skip_edge hk e with ho | ⟨hu, hv⟩
    · exact h.side _ _ ho _ (skip_le k ht)
    · change 0 ≤ s * vol (x (skip k i)) (x (skip k j)) (x (skip k t))
      rw [hu, hv]
      exact nonneg_of_mul_nonneg_right
        ((blend_side x ex s _).symm ▸ h.side u k eu _ (skip_le k ht)) hb
  · intro i j e
    rcases skip_edge hk e with ho | ⟨hu, hv⟩
    · exact h.inside _ _ ho
    · change 0 < s * vol p (x (skip k i)) (x (skip k j))
      rw [hu, hv, vol_cycle]
      have hp := h.inside u k eu
      rw [vol_cycle, blend_side x ex s] at hp
      exact pos_of_mul_pos_right hp hb.le
  · intro i hi j hj
    change 0 ≤ r * vol (y (skip k i)) (y (skip k (i + 1))) (y (skip k j))
    rcases skip_link (k := k) hi with ho | ⟨h₁, h₂, hu, hv⟩
    · rw [ho]
      exact h.other _ (by unfold skip; split <;> omega) _
        (skip_le k hj)
    · rw [hu, hv]
      have uk : u + 1 = k := by simp [u, before, h₁.ne']; omega
      have hgood := h.other u (by omega) _ (skip_le k hj)
      rw [uk, blend_side y (interior h₁ h₂).2 r] at hgood
      exact nonneg_of_mul_nonneg_right hgood hb
  · intro i hi
    change gap x y (skip k i) (skip k (i + 1)) = 0
    rcases skip_link (k := k) hi with ho | ⟨h₁, h₂, hu, hv⟩
    · rw [ho]
      exact h.lengths _ (by unfold skip; split <;> omega)
    · rw [hu, hv]
      exact (interior h₁ h₂).1
  · intro i hi
    change 0 ≤ gap x y (skip k i) (skip k (i + 2))
    by_cases h₁ : k = i + 1
    · subst k
      have ye := (interior (by omega) (by omega)).2
      have w := blend_gap ex ye (i + 3)
      have hu : before (N + 1) (i + 1) = i := by simp [before]
      have hv : afterV (N + 1) (i + 1) = i + 2 := ite_eq_right (by omega)
      rw [hu, hv, gap_symm _ _ (i + 3) (i + 1), gap_symm _ _ (i + 3) i,
        gap_symm _ _ (i + 3) (i + 2), h.lengths (i + 2) (by omega), mul_zero, add_zero] at w
      have hgap := h.hinges (i + 1) (by omega)
      simp only [skip, ite_eq_left (show i < i + 1 by omega),
        ite_eq_right (show ¬ i + 2 < i + 1 by omega)]
      exact nonneg_of_mul_nonneg_right (w ▸ hgap) ha
    by_cases h₂ : k = i + 2
    · subst k
      have ye := (interior (by omega) (by omega)).2
      have w := blend_gap ex ye i
      have hu : before (N + 1) (i + 2) = i + 1 := by simp [before]
      have hv : afterV (N + 1) (i + 2) = i + 3 := ite_eq_right (by omega)
      rw [hu, hv, h.lengths i (by omega), mul_zero, zero_add] at w
      simp only [skip, ite_eq_left (show i < i + 2 by omega), ite_eq_right (lt_irrefl _)]
      exact nonneg_of_mul_nonneg_right (w ▸ h.hinges i (by omega)) hb
    have eq : skip k (i + 2) = skip k i + 2 := by unfold skip; split_ifs <;> omega
    rw [eq]
    exact h.hinges _ (by unfold skip; split <;> omega)

private theorem all_gram {N : ℕ} {x y : ℕ → Point} {s r : ℝ} {p : Point} {z : E}
    (h : Arm N x y s r p z) (ss : s = 1 ∨ s = -1) (rr : r = 1 ∨ r = -1)
    (hg : ∀ i, i + 2 ≤ N → gap x y i (i + 2) = 0) : ∀ i j, i ≤ N → j ≤ N → gap x y i j = 0 := by
  have nonneg {r e f : ℝ} (hr : r = 1 ∨ r = -1) (h₁ : 0 ≤ r * e) (h₂ : 0 ≤ r * f) : 0 ≤ e * f := by
    rcases hr with rfl | rfl <;> simpa using mul_nonneg h₁ h₂
  have eq (d : ℕ) : ∀ i, i + d ≤ N → gap x y i (i + d) = 0 := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      match d with
      | 0 => exact gap_diag _ _ _
      | 1 => exact h.lengths _ (by omega)
      | k + 2 =>
        let j := i + k
        have hj : j + 2 ≤ N := hi
        have eg : edge N j (j + 1) := Or.inl ⟨by omega, rfl⟩
        have h₁ := ih k (by omega) i (by omega)
        have h₂ := ih (k + 1) (by omega) i (by omega)
        change gap x y i j = 0 at h₁
        change gap x y i (j + 1) = 0 at h₂
        rw [gap_symm] at h₁ h₂
        apply sub_eq_zero.mpr
        apply same_side_hinge (x j) (x (j + 1)) _ _ (y j) (y (j + 1))
        · exact h.arc_mem _ _ (by omega) (by omega) (by omega)
        · exact sub_eq_zero.mp (h.lengths j (by omega))
        · exact sub_eq_zero.mp h₁
        · exact sub_eq_zero.mp h₂
        · exact sub_eq_zero.mp (hg j hj)
        · exact sub_eq_zero.mp (h.lengths (j + 1) (by omega))
        · exact nonneg ss (h.side _ _ eg i (by omega)) (h.side _ _ eg _ hi)
        · exact nonneg rr (h.other j (by omega) i (by omega)) (h.other j (by omega) _ hi)
  intro i j hi hj
  rcases le_total i j with hij | hij
  · simpa only [Nat.add_sub_of_le hij] using eq (j - i) i (by omega)
  · rw [gap_symm]
    simpa only [Nat.add_sub_of_le hij] using eq (i - j) j (by omega)

-- If the putatively larger arm closes at least as tightly, every Gram entry agrees.
-- This stronger conclusion lets the induction put a removed endpoint back, even when
-- only the reference endpoint was known beforehand to be straight.
private theorem rigidity_of_closing {s r : ℝ} {p : Point} {z : E}
    (ss : s = 1 ∨ s = -1) (rr : r = 1 ∨ r = -1) (N : ℕ) :
    ∀ x y : ℕ → Point, Arm N x y s r p z → gap x y 0 N ≤ 0 →
      ∀ i j, i ≤ N → j ≤ N → gap x y i j = 0 := by
  induction N with
  | zero =>
    intro x y h _
    exact all_gram h ss rr (fun i hi ↦ by omega)
  | succ N ih =>
    intro x y h hclose
    by_cases hsmall : N + 1 ≤ 2
    · apply all_gram h ss rr
      intro i hi
      have e : i = 0 := by omega
      subst i
      have f : N + 1 = 2 := by omega
      have h₂ : gap x y 0 2 ≤ 0 := by simpa only [f] using hclose
      exact le_antisymm h₂ (h.hinges 0 hi)
    by_cases hex : ∀ k, k ≤ N + 1 → exposed (N + 1) x k
    · obtain ⟨t, ht, ht'⟩ := hex 0 (by omega)
      obtain ⟨hc, heq⟩ := strict_fan_comparison (N := N + 1) (by omega) x y s t ht
        (fun i hi hi' ↦ ht' i hi' (by omega))
        (fun i hi ↦ sub_eq_zero.mp (h.lengths i hi)) (fun i hi ↦ sub_nonneg.mp (h.hinges i hi))
        (fun _ h₁ h₂ ↦ pos_of_exposed h hex h₁ h₂)
        (fun i hi ↦ h.side i (i + 1) (Or.inl ⟨by omega, rfl⟩) (i + 2) hi)
      apply all_gram h ss rr
      exact fun i hi ↦ sub_eq_zero.mpr (heq (le_antisymm (sub_nonpos.mp hclose) hc) i hi)
    · push Not at hex
      obtain ⟨k, hk, hnot⟩ := hex
      obtain ⟨a, b, ha, hb, ex⟩ := (expose_or_flat h k hk).resolve_left hnot
      let u := before (N + 1) k
      let v := afterV (N + 1) k
      have eu : edge (N + 1) u k := by dsimp [u, before, edge]; split <;> omega
      have ev : edge (N + 1) k v := by dsimp [v, afterV, edge]; split <;> omega
      have closed (i j : ℕ) (e : edge (N + 1) i j) : gap x y i j ≤ 0 := by
        rcases e with ⟨hi, rfl⟩ | ⟨rfl, rfl⟩
        · exact (h.lengths i hi).le
        · rwa [gap_symm]
      have hn := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (closed _ _ eu))
        (mul_nonpos_of_nonneg_of_nonpos hb.le (closed _ _ ev))
      obtain ⟨m, hblend⟩ := blend_balance ex
      change 0 ≤ a * gap x y u k + b * gap x y k v - a * b * gap x y u v at m
      have huv : gap x y u v ≤ 0 :=
        nonpos_of_mul_nonpos_right ((sub_nonneg.mp m).trans hn) (mul_pos ha hb)
      have short := cut_data h hk ha hb ex
      have eg : gap (x ∘ skip k) (y ∘ skip k) 0 N ≤ 0 := by
        change gap x y (skip k 0) (skip k N) ≤ 0
        rw [gap_symm]
        rcases skip_edge hk (show edge N N 0 from Or.inr ⟨rfl, rfl⟩) with e | ⟨hu, hv⟩
        · exact closed _ _ e
        · rwa [hu, hv]
      have eshort := ih _ _ short eg
      have keep (i j : ℕ) (hi : i ≤ N + 1) (hj : j ≤ N + 1) (ei : i ≠ k) (ej : j ≠ k) :
          gap x y i j = 0 := by
        obtain ⟨i', hi', rfl⟩ := skip_surj hk hi ei
        obtain ⟨j', hj', rfl⟩ := skip_surj hk hj ej
        exact eshort i' j' hi' hj'
      have hu : u ≤ N + 1 ∧ u ≠ k := by dsimp [u, before]; split <;> omega
      have hv : v ≤ N + 1 ∧ v ≠ k := by dsimp [v, afterV]; split <;> omega
      have he := keep u v hu.1 hv.1 hu.2 hv.2
      have ey : blend y u k v a b := by
        apply hblend
        change _ - _ * gap x y u v = 0
        rw [he, mul_zero, sub_zero] at m ⊢
        exact le_antisymm hn m
      have row (i : ℕ) (hi : i ≤ N + 1) (ei : i ≠ k) : gap x y i k = 0 := by
        rw [blend_gap ex ey, keep i u hi hu.1 ei hu.2, keep i v hi hv.1 ei hv.2]
        ring
      intro i j hi hj
      by_cases ei : i = k
      · subst i
        by_cases ej : j = k
        · subst j
          exact gap_diag _ _ _
        · exact (gap_symm x y k j).trans (row j hj ej)
      · by_cases ej : j = k
        · subst j
          exact row i hi ei
        · exact keep i j hi hj ei ej

private theorem comparison_gram {n : ℕ} (x y : Fin (n + 3) → Point)
    (hx : IsConvexSphericalPolygon x) (hy : IsConvexSphericalPolygon y)
    (hs : ∀ i : Fin (n + 2), arc (x i.castSucc) (x i.succ) = arc (y i.castSucc) (y i.succ))
    (ha : ∀ i : Fin (n + 1),
      sphericalAngle (x i.succ.castSucc) (x i.castSucc.castSucc) (x i.succ.succ) ≤
        sphericalAngle (y i.succ.castSucc) (y i.castSucc.castSucc) (y i.succ.succ)) :
    let X (i : ℕ) := x (idx n i)
    let Y (i : ℕ) := y (idx n i)
    0 ≤ gap X Y 0 (n + 2) ∧ (gap X Y 0 (n + 2) = 0 ↔
      ∀ i, i + 2 ≤ n + 2 → gap X Y i (i + 2) = 0) := by
  intro X Y
  obtain ⟨s, ss, sup⟩ := hx.2.2.1
  obtain ⟨r, rr, oth⟩ := hy.2.2.1
  obtain ⟨z, hz⟩ := hx.2.1
  obtain ⟨p, hp⟩ := edge_witness hx (s := s) (by rcases ss with rfl | rfl <;> norm_num) sup
  have I0 : idx n 0 = 0 := rfl
  have IN : idx n (n + 2) = Fin.last (n + 2) := Fin.ext (idx_val _ _ le_rfl)
  have cyc {i j : ℕ} (e : edge (n + 2) i j) : idx n i + 1 = idx n j := by
    rcases e with ⟨hi, rfl⟩ | ⟨rfl, rfl⟩
    · exact idx_next hi
    · simp [IN, I0]
  have hc₁ (j : Fin (n + 2)) : idx n j.val = j.castSucc := Fin.ext (idx_val _ _ (by omega))
  have hc₂ (j : Fin (n + 2)) : idx n (j.val + 1) = j.succ := Fin.ext (idx_val _ _ (by omega))
  have hc₀ (j : Fin (n + 1)) : idx n j.val = j.castSucc.castSucc := Fin.ext (idx_val _ _ (by omega))
  have hc₃ (j : Fin (n + 1)) : idx n (j.val + 2) = j.succ.succ := Fin.ext (idx_val _ _ (by omega))
  have h : Arm (n + 2) X Y s r p z := by
    refine ⟨fun i j hi hj e ↦ arc_mem hx (idx_ne hi hj e),
      fun i _ ↦ hz (idx n i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j e k _
      dsimp only [X]
      rw [← cyc e]
      exact sup _ _
    · intro i j e
      dsimp only [X]
      rw [← cyc e]
      exact hp _
    · intro i hi k _
      dsimp only [Y]
      rw [← idx_next hi]
      exact oth _ _
    · intro i hi
      let j : Fin (n + 2) := ⟨i, hi⟩
      apply sub_eq_zero.mpr
      change g (x (idx n j.val)) (x (idx n (j.val + 1)))
        = g (y (idx n j.val)) (y (idx n (j.val + 1)))
      rw [hc₁, hc₂]
      exact arc_eq_iff_g_eq.mp (hs j)
    · intro i hi
      let j : Fin (n + 1) := ⟨i, by omega⟩
      apply sub_nonneg.mpr
      change g (y (idx n j.val)) (y (idx n (j.val + 2)))
        ≤ g (x (idx n j.val)) (x (idx n (j.val + 2)))
      rw [hc₀, hc₃]
      exact g_le_iff.mpr ((two_links hx hs j).1.mpr (ha j))
  have rigid := rigidity_of_closing ss rr (n + 2) X Y h
  refine ⟨le_of_not_gt (fun hl ↦ hl.ne (rigid hl.le 0 (n + 2) (by omega) le_rfl)),
    fun he i hi ↦ rigid he.le i (i + 2) (by omega) hi,
    fun hg ↦ all_gram h ss rr hg 0 (n + 2) (by omega) le_rfl⟩

/-- **Spherical arm lemma.** Let `x` and `y` be convex spherical polygons, each contained in an
open hemisphere, with `n + 3` cyclically ordered vertices. Consecutive vertices may lie on a
common great circle, allowing an interior angle of `π`. Suppose their successive sides have
pairwise equal angular lengths, excluding the closing side, and each interior angle along the arm
of `x` is at most its counterpart in `y`. Then the angular distance from the first to the last
vertex of `x` is at most the corresponding distance in `y`. These distances are equal exactly
when all the compared angles are equal.

Source: I. Pak, *Lectures on Discrete and Polyhedral Geometry*,
<https://www.math.ucla.edu/~pak/geompol8.pdf>, Lemma 22.3 and §22.5.
The last distance in the printed conclusion is a misprint; the proof in
§22.5 compares the two endpoint distances. Pak §22.8 attributes the lemma to Legendre, its use
in the rigidity proof to Cauchy, and the correction to Steinitz. The proof in §22.5 is due to
I. J. Schoenberg and S. C. Zaremba, *On Cauchy's lemma concerning convex polygons*,
Canad. J. Math. 19 (1967), 1062–1071. -/
theorem spherical_arm_comparison {n : ℕ} (x y : Fin (n + 3) → Point)
    (hx : IsConvexSphericalPolygon x) (hy : IsConvexSphericalPolygon y)
    (hs : ∀ i : Fin (n + 2), arc (x i.castSucc) (x i.succ) = arc (y i.castSucc) (y i.succ))
    (ha : ∀ i : Fin (n + 1),
      sphericalAngle (x i.succ.castSucc) (x i.castSucc.castSucc) (x i.succ.succ) ≤
        sphericalAngle (y i.succ.castSucc) (y i.castSucc.castSucc) (y i.succ.succ)) :
    arc (x 0) (x (Fin.last (n + 2))) ≤ arc (y 0) (y (Fin.last (n + 2))) ∧
    (arc (x 0) (x (Fin.last (n + 2))) = arc (y 0) (y (Fin.last (n + 2))) ↔
      ∀ i : Fin (n + 1),
        sphericalAngle (x i.succ.castSucc) (x i.castSucc.castSucc) (x i.succ.succ) =
          sphericalAngle (y i.succ.castSucc) (y i.castSucc.castSucc) (y i.succ.succ)) := by
  obtain ⟨hcmp, hrig⟩ := comparison_gram x y hx hy hs ha
  have eqN : idx n (n + 2) = Fin.last (n + 2) := Fin.ext (idx_val _ _ le_rfl)
  have eq0 : idx n 0 = 0 := rfl
  have left (i : Fin (n + 1)) : idx n i.val = i.castSucc.castSucc :=
    Fin.ext (idx_val _ _ (by omega))
  have right (i : Fin (n + 1)) : idx n (i.val + 2) = i.succ.succ := Fin.ext (idx_val _ _ (by omega))
  simp only [gap, eqN, eq0] at hcmp hrig
  refine ⟨g_le_iff.mp (sub_nonneg.mp hcmp), ?_⟩
  rw [arc_eq_iff_g_eq, ← sub_eq_zero, hrig]
  constructor
  · intro h i
    apply (two_links hx hs i).2.mp
    apply arc_eq_iff_g_eq.mpr
    simpa only [left i, right i] using sub_eq_zero.mp (h i.val (by omega))
  · intro h k hk
    let i : Fin (n + 1) := ⟨k, by omega⟩
    change g (x (idx n i.val)) (x (idx n (i.val + 2)))
      - g (y (idx n i.val)) (y (idx n (i.val + 2))) = 0
    rw [left, right, sub_eq_zero]
    exact arc_eq_iff_g_eq.mp ((two_links hx hs i).2.mpr (h i))

end MetaMathlibExt.SphericalArm

end
