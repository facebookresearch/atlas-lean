/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.FlagDifferential

/-!
# Multiplication on the flag complex

These are the ordinary, untwisted actions of a function and of a one-form.
The sign in the latter moves the form past the flag degree. The two Leibniz
identities are used for the difference of lifts and the divided differential,
respectively.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie.Raw

open _root_.AlgebraicGeometry PrimeFieldDeRham FrobeniusGeometry
open KaehlerDifferential ExteriorAlgebra

attribute [local instance] sectionAlgebra

variable {p : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p}
    {S : LiftedBasis p X} {U V T : X.left.Opens} {q n : ℕ}

def scale (a : sections X U) (z : Raw S U) : Raw S U :=
  fun _ _ f => res X f.le a • z _ _ f

def wedge (ω : OneForms X U) (z : Raw S U) : Raw S U :=
  fun T q f => (-1 : sections X T) ^ q • (ι _ (pull X f.le ω) * z _ _ f)

variable (hV : V ∈ S.opens) (i : V ≤ U) (a b : sections X U)
    (ω η : OneForms X U) (z y : Raw S U)

theorem head_scale : head hV i (scale a z) = res X i a • head hV i z := rfl

theorem tail_scale : tail hV i (scale a z) = scale (res X i a) (tail hV i z) := by
  funext T q f
  simp only [scale, res_res]
  rfl

theorem restrict_scale : restrict i (scale a z) = scale (res X i a) (restrict i z) := by
  funext T q f
  simp only [scale, res_res]
  rfl

theorem head_wedge :
    head hV i (wedge ω z) = ι _ (pull X i ω) * head hV i z := by
  change (-1 : sections X V) ^ 0 • (_ : Omega X V) = _
  rw [pow_zero, one_smul]
  rfl

theorem tail_wedge : tail hV i (wedge ω z) = -wedge (pull X i ω) (tail hV i z) := by
  funext T q f
  change (-1 : sections X T) ^ (q + 1) • (_ : Omega X T) = _
  simp only [wedge, pull_pull, Pi.neg_apply, pow_succ, mul_neg_one, neg_smul]
  rfl

theorem restrict_wedge : restrict i (wedge ω z) = wedge (pull X i ω) (restrict i z) := by
  funext T q f
  simp only [wedge, pull_pull]
  rfl

theorem scale_aug (t : Omega X U) : scale a (aug S t) = aug S (a • t) := by
  apply ext
  · intros; simp [head_scale, rest, mapₛₗ_smul]
  · intros; rw [tail_scale, tail_aug, tail_aug]; funext T q f; simp [scale]

theorem wedge_aug (t : Omega X U) : wedge ω (aug S t) = aug S (ι _ ω * t) := by
  apply ext
  · intros; simp [head_wedge, rest, mapₛₗ_ι]
  · intros; rw [tail_wedge, tail_aug, tail_aug]; funext T q f; simp [wedge]

theorem scale_add : scale a (z + y) = scale a z + scale a y := by
  funext T q f; simp [scale, smul_add]

theorem scale_sub : scale a (z - y) = scale a z - scale a y := by
  funext T q f; simp [scale, smul_sub]

theorem add_scale : scale (a + b) z = scale a z + scale b z := by
  funext T q f; simp [scale, add_smul]

theorem scale_smul : scale a (b • z) = b • scale a z := by
  funext T q f; simp only [scale, smul_apply, smul_comm (res X _ a)]

theorem pow_scale : scale (a ^ p * b) z = a • scale b z := by
  funext T q f; simp [scale, smul_apply, mul_smul]

theorem wedge_add : wedge ω (z + y) = wedge ω z + wedge ω y := by
  funext T q f; simp [wedge, mul_add, smul_add]

theorem wedge_sub : wedge ω (z - y) = wedge ω z - wedge ω y := by
  funext T q f; simp [wedge, mul_sub, smul_sub]

theorem add_wedge : wedge (ω + η) z = wedge ω z + wedge η z := by
  funext T q f; simp [wedge, add_mul, smul_add]

theorem sub_wedge : wedge (ω - η) z = wedge ω z - wedge η z := by
  funext T q f; simp [wedge, sub_mul, smul_sub]

theorem wedge_smul : wedge ω (a • z) = a • wedge ω z := by
  funext T q f
  simp only [wedge, smul_apply, mul_smul_comm, smul_comm ((-1 : sections X T) ^ q)]

theorem pow_wedge : wedge (a ^ p • ω) z = a • wedge ω z := by
  funext T q f
  simp only [wedge, smul_apply, LinearMap.map_smulₛₗ, map_smul, map_pow, smul_mul_assoc,
    smul_comm ((-1 : sections X T) ^ q)]

theorem scale_mem (hz : z ∈ space S U n) : scale a z ∈ space S U n :=
  fun T q f => Submodule.smul_mem _ (res X f.le a) (hz T q f)

theorem wedge_mem (hz : z ∈ space S U n) : wedge ω z ∈ space S U (n + 1) := by
  intro T q f
  have h := hz T q f
  by_cases e : q ≤ n
  · rw [ite_eq_left e] at h
    rw [ite_eq_left (Nat.le_succ_of_le e), show n + 1 - q = 1 + (n - q) by omega]
    exact Submodule.smul_mem _ _ (mul_mem_exteriorPower (ι_mem_exteriorPower _) h)
  · rw [ite_eq_right e, Submodule.mem_bot] at h
    simp only [wedge, h, mul_zero, smul_zero, Submodule.zero_mem]

theorem delta_neg : delta (-z) = -delta z := by
  simpa using delta_sub (0 : Raw S U) z

theorem delta_scale :
    delta (scale a z) = wedge (D (ZMod p) _ a) z + scale a (delta z) := by
  funext T q f
  induction f with
  | single h i =>
    change head h i (delta (scale a z)) = head h i (_ + _)
    rw [head_delta, head_scale, deRham_smul, map_add, head_wedge, pull_D, head_scale, head_delta]
  | cons h i f ih =>
    change tail h i (delta (scale a z)) _ _ f = tail h i (_ + _) _ _ f
    rw [tail_delta, restrict_scale, head_scale, ← scale_aug, tail_scale, map_add, tail_wedge,
      pull_D, tail_scale, tail_delta, scale_sub, scale_sub]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ih (res X i a) (tail h i z)]
    abel

theorem delta_wedge (hω : deRham (ZMod p) _ (ι _ ω) = 0) :
    delta (wedge ω z) = -wedge ω (delta z) := by
  have h' {V : X.left.Opens} (i : V ≤ U) :
      deRham (ZMod p) _ (ι _ (pull X i ω)) = 0 := by
    rw [← mapₛₗ_ι, ← rest_d, hω, map_zero]
  clear hω
  funext T q f
  induction f with
  | single h i =>
    change head h i (delta (wedge ω z)) = head h i (-wedge ω (delta z))
    rw [head_delta, head_wedge, deRham_mul, h' i, zero_mul, zero_add, map_neg,
      head_wedge, head_delta, ← neg_mul]
    exact congrArg (· * _) (CliffordAlgebra.involute_ι (Q := 0) _)
  | cons h i f ih =>
    change tail h i (delta (wedge ω z)) _ _ f = tail h i (-wedge ω (delta z)) _ _ f
    rw [tail_delta, restrict_wedge, head_wedge, ← wedge_aug, tail_wedge, delta_neg,
      map_neg, tail_wedge, neg_neg, tail_delta, wedge_sub, wedge_sub]
    have e := ih (pull X i ω) (tail h i z) (fun j => by rw [pull_pull]; exact h' _)
    simp only [Pi.sub_apply, Pi.neg_apply, e, neg_neg]

end MathlibExt.AlgebraicGeometry.DeligneIllusie.Raw
