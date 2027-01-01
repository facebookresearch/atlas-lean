/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Plane
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Enlarging an alternating map with isotropic tests

Evaluate a tuple at position zero in the original group. At each isotropic covector evaluate
the tuple in the determinant plane by two linear forms. The extra central coordinates keep
all of these determinants, so the enlarged group embeds into the required product.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis.Twist

local notation "𝔽" => ZMod 3

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

/-- **Isotropic tests.** A test is a covector $s$ of square length zero together with two
linear forms on the original vector space. -/
abbrev Probe (V : Type) [AddCommGroup V] [Module 𝔽 V] (d : ℕ) :=
  {s : Fin (d + 1) → 𝔽 // ∑ j, s j ^ 2 = 0} × (V →ₗ[𝔽] 𝔽) × (V →ₗ[𝔽] 𝔽)

/-- **Tuple evaluation.** A covector $s$ maps a tuple $x$ to $\sum_j s_j x_j$. -/
def atCovector {d : ℕ} (s : Fin (d + 1) → 𝔽) : (Fin (d + 1) → V) →ₗ[𝔽] V :=
  ∑ j, s j • LinearMap.proj j

/-- **Evaluation formula.** At a covector $s$ the value of a tuple $x$ is $\sum_j s_j x_j$. -/
theorem atCovector_apply {d : ℕ} (s : Fin (d + 1) → 𝔽) (x : Fin (d + 1) → V) :
    atCovector s x = ∑ j, s j • x j := by
  change (∑ j, s j • LinearMap.proj j) x = _
  simp [LinearMap.sum_apply]

/-- **Planar evaluation.** The two forms of a test are applied after evaluation at its covector. -/
def planarEval {d : ℕ} (t : Probe V d) : (Fin (d + 1) → V) →ₗ[𝔽] 𝔽 × 𝔽 :=
  (t.2.1.prod t.2.2).comp (atCovector t.1.val)

/-- **Amplified alternating map.** The vector coordinates are tuples $x$. The central part is a
pair consisting of an original central coordinate and a scalar for each test. The alternating
term of two tuples is the original alternating term at position zero together with their planar
determinant at every test. -/
def amplify (B : Twist V W) (d : ℕ) : Twist (Fin (d + 1) → V) (W × (Probe V d → 𝔽)) where
  op := LinearMap.mk₂ 𝔽 (fun x y => (B.op (x 0) (y 0), fun t => plane.op (planarEval t x)
    (planarEval t y)))
    (by intro x y z; apply Prod.ext; · simp
        exact funext fun t => by simp)
    (by intro c x y; apply Prod.ext; · simp
        exact funext fun t => by simp)
    (by intro x y z; apply Prod.ext; · simp
        exact funext fun t => by simp)
    (by intro c x y; apply Prod.ext; · simp
        exact funext fun t => by simp)
  alt x := Prod.ext (B.alt _) (funext fun t => plane.alt (planarEval t x))

/-- **Original-coordinate projection.** Keeping position zero and the first central component
maps the enlarged group to the original one. -/
def originalProjection (B : Twist V W) (d : ℕ) : (B.amplify d).Space →* B.Space :=
  map _ _ (LinearMap.proj 0) (LinearMap.fst ..) (fun _ _ => rfl)

/-- **Test-coordinate projection.** Each planar evaluation and the corresponding central
coordinate together define a homomorphism to the determinant plane group. -/
def probeProjection (B : Twist V W) {d : ℕ} (t : Probe V d) : (B.amplify d).Space →* plane.Space :=
  map _ _ (planarEval t) ((LinearMap.proj t).comp (LinearMap.snd ..)) (fun _ _ => rfl)

/-- **Character of a vector coordinate.** A linear functional of the top coordinate defines a
homomorphism from the twisted group into the center of the plane group. -/
def vectorChar (B : Twist V W) (l : V →ₗ[𝔽] 𝔽) : B.Space →* plane.Space :=
  centralChar (MonoidHom.mk' (fun h : B.Space => Multiplicative.ofAdd (l h.top)) fun x y =>
    congrArg Multiplicative.ofAdd (l.map_add x.top y.top))

/-- **Separation by the two types of projections.** If an element of the enlarged group is killed
by the original-coordinate projection and by all homomorphisms to the plane group, it is trivial. -/
theorem eq_one_of_projections (B : Twist V W) (d : ℕ) (h : (B.amplify d).Space)
    (hk : B.originalProjection d h = 1) (ht : ∀ f : (B.amplify d).Space →* plane.Space, f h = 1) :
    h = 1 := by
  obtain ⟨x, w, u⟩ := h
  have hx : x = 0 := (Module.forall_dual_apply_eq_zero_iff 𝔽 x).1 fun l =>
    congrArg Space.bot (ht ((B.amplify d).vectorChar l))
  have hw : w = 0 := congrArg Space.bot hk
  have hu : u = 0 := funext fun t => congrArg Space.bot (ht (B.probeProjection t))
  subst x w u
  rfl

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis.Twist
