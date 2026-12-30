/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Poisson manifolds and Hamiltonian vector fields

Poisson brackets on the algebra of smooth real functions on a manifold, the Hamiltonian vector
fields they define, acting on smooth functions as derivations, and Casimir functions. A function is
a Casimir function exactly when its Hamiltonian vector field vanishes, and the commutator of the
Hamiltonian vector fields of two functions is minus the Hamiltonian vector field of their bracket.
The canonical bracket on the phase space of positions and momenta is a Poisson bracket, and its
Hamiltonian vector fields act on the coordinates as Hamilton's equations prescribe.
-/

public section

namespace MathlibExt.Physics.PoissonManifold

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

-- Main's other Poisson brackets are not reused: the structure
-- MathlibExt.Algebra.Lie.PoissonBracket.PoissonBracket is an interface over commutative
-- ℂ-algebras in `Type`, so it cannot host the real algebra C^∞(P, ℝ); the bracket of
-- MathlibExt.Geometry.LiouvilleArnold is a formula for arbitrary functions on Euclidean space with
-- the opposite sign; and the bracket of Domains.Biology.Epidemiology.CompartmentalHamiltonian is
-- given by a structure matrix.
/-- **Poisson manifold.** Let $P$ be a manifold and let $C^\infty(P)$ be the algebra of smooth real
functions on $P$. A Poisson bracket on $P$ is an $\mathbb R$-bilinear map
$\{\cdot, \cdot\} : C^\infty(P) \times C^\infty(P) \to C^\infty(P)$ such that, for all
$f, g, h \in C^\infty(P)$,

$$
\{f, g\} = -\{g, f\}, \qquad \{f, \{g, h\}\} + \{g, \{h, f\}\} + \{h, \{f, g\}\} = 0, \qquad
\{fg, h\} = f\{g, h\} + \{f, h\}g,
$$

that is, the bracket is skew-symmetric, satisfies the Jacobi identity and satisfies the Leibniz
rule. A Poisson manifold is a manifold together with a Poisson bracket.

The definition does not require the page's assumptions that $P$ is finite-dimensional, that its
charts are smoothly compatible, and that it has no boundary or corners.

Source: as defined on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
structure PoissonBracket (I : ModelWithCorners ℝ E H) (P : Type*) [TopologicalSpace P]
    [ChartedSpace H P] where
  /-- The bracket $\{f, g\}$ of two smooth functions, bilinear over the reals. -/
  bracket : C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯
  /-- Skew-symmetry: $\{f, g\} = -\{g, f\}$. -/
  skew (f g : C^∞⟮I, P; ℝ⟯) : bracket f g = -bracket g f
  /-- The Jacobi identity. -/
  jacobi (f g h : C^∞⟮I, P; ℝ⟯) :
    bracket f (bracket g h) + bracket g (bracket h f) + bracket h (bracket f g) = 0
  /-- The Leibniz rule: $\{fg, h\} = f\{g, h\} + \{f, h\}g$. -/
  leibniz (f g h : C^∞⟮I, P; ℝ⟯) : bracket (f * g) h = f * bracket g h + bracket f h * g

namespace PoissonBracket

variable {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]

/-- **Hamiltonian vector field.** Let $P$ be a manifold with a Poisson bracket $\{\cdot, \cdot\}$
on the algebra $C^\infty(P)$ of smooth real functions on $P$, and let $h \in C^\infty(P)$. The
Hamiltonian vector field $X_h$ of $h$ acts on smooth functions by

$$
X_h(f) = \{f, h\} \qquad (f \in C^\infty(P)).
$$

Encoding $X_h$ as the derivation $f \mapsto \{f, h\}$ of $C^\infty(P)$, that is, by its action on
smooth functions, is introduced here.

Source: as defined on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
noncomputable def hamiltonianVectorField (B : PoissonBracket I P) (h : C^∞⟮I, P; ℝ⟯) :
    Derivation ℝ C^∞⟮I, P; ℝ⟯ C^∞⟮I, P; ℝ⟯ :=
  Derivation.mk' (B.bracket.flip h) fun f g => by
    simp only [LinearMap.flip_apply, B.leibniz, smul_eq_mul]
    ring

/-- **Casimir function.** Let $P$ be a manifold with a Poisson bracket $\{\cdot, \cdot\}$ on the
algebra $C^\infty(P)$ of smooth real functions on $P$. A function $C \in C^\infty(P)$ is a Casimir
function if $\{C, f\} = 0$ for every $f \in C^\infty(P)$.

Source: as defined on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
def IsCasimir (B : PoissonBracket I P) (C : C^∞⟮I, P; ℝ⟯) : Prop :=
  ∀ f, B.bracket C f = 0

-- The Hamiltonian vector field on a function, for use outside this module.
theorem hamiltonianVectorField_apply (B : PoissonBracket I P) (h f : C^∞⟮I, P; ℝ⟯) :
    B.hamiltonianVectorField h f = B.bracket f h := by
  rw [hamiltonianVectorField]
  rfl

-- The Casimir condition, for use outside this module.
theorem isCasimir_iff_forall (B : PoissonBracket I P) (C : C^∞⟮I, P; ℝ⟯) :
    B.IsCasimir C ↔ ∀ f, B.bracket C f = 0 :=
  Iff.rfl

/-- **Casimir functions are those with vanishing Hamiltonian vector field.** Let $P$ be a manifold
with a Poisson bracket $\{\cdot, \cdot\}$ on the algebra $C^\infty(P)$ of smooth real functions on
$P$, and let $X_h$ be the Hamiltonian vector field of $h \in C^\infty(P)$, with
$X_h(f) = \{f, h\}$. A function $C \in C^\infty(P)$ is a Casimir function, that is, $\{C, f\} = 0$
for every $f \in C^\infty(P)$, if and only if $X_C = 0$.

Source: as stated on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
theorem isCasimir_iff_hamiltonianVectorField_eq_zero (B : PoissonBracket I P)
    (C : C^∞⟮I, P; ℝ⟯) : B.IsCasimir C ↔ B.hamiltonianVectorField C = 0 := by
  constructor
  · intro hC
    ext f : 1
    rw [hamiltonianVectorField_apply, B.skew, hC f, neg_zero, zero_apply]
  · intro h f
    have hf := DFunLike.congr_fun h f
    rw [hamiltonianVectorField_apply, zero_apply, B.skew, neg_eq_zero] at hf
    exact hf

/-- **The commutator of Hamiltonian vector fields.** Let $P$ be a manifold with a Poisson bracket
$\{\cdot, \cdot\}$ on the algebra $C^\infty(P)$ of smooth real functions on $P$, and let $X_h$ be
the Hamiltonian vector field of $h \in C^\infty(P)$, with $X_h(k) = \{k, h\}$. For all
$f, g \in C^\infty(P)$, the Jacobi identity gives

$$
[X_f, X_g] = -X_{\{f, g\}},
$$

where $[X_f, X_g] = X_f X_g - X_g X_f$ is the commutator.

Source: as stated on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
theorem lie_hamiltonianVectorField (B : PoissonBracket I P) (f g : C^∞⟮I, P; ℝ⟯) :
    ⁅B.hamiltonianVectorField f, B.hamiltonianVectorField g⁆ =
      -B.hamiltonianVectorField (B.bracket f g) := by
  ext k : 1
  rw [Derivation.commutator_apply, neg_apply]
  simp only [hamiltonianVectorField_apply]
  have hJ := B.jacobi k g f
  have h1 := B.skew (B.bracket k g) f
  have h2 := B.skew (B.bracket k f) g
  have h3 : B.bracket g (B.bracket k f) = -B.bracket g (B.bracket f k) := by
    rw [B.skew k f, map_neg]
  have h4 : B.bracket k (B.bracket g f) = -B.bracket k (B.bracket f g) := by
    rw [B.skew g f, map_neg]
  linear_combination h1 - h2 + h3 + h4 - hJ

end PoissonBracket

/-! ### The canonical bracket on phase space -/

/-- **Phase space.** The phase space $\mathbb R^{2n}$ of the canonical bracket, whose points are
pairs $(q, p)$ of a position vector $q = (q^1, \dots, q^n)$ and a momentum vector
$p = (p_1, \dots, p_n)$. Writing $\mathbb R^{2n}$ as the product $\mathbb R^n \times \mathbb R^n$ of
positions and momenta is introduced here.

Source: as defined on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
abbrev PhaseSpace (n : ℕ) : Type := (Fin n → ℝ) × (Fin n → ℝ)

variable {n : ℕ}

-- The partial derivative of `f` along the position coordinate `q^i` at `x`.
private noncomputable def dq (i : Fin n) (f : PhaseSpace n → ℝ) (x : PhaseSpace n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1, 0)

-- The partial derivative of `f` along the momentum coordinate `p_i` at `x`.
private noncomputable def dp (i : Fin n) (f : PhaseSpace n → ℝ) (x : PhaseSpace n) : ℝ :=
  fderiv ℝ f x (0, Pi.single i 1)

-- The canonical bracket of two functions on phase space.
private noncomputable def bracketFun (f g : PhaseSpace n → ℝ) (x : PhaseSpace n) : ℝ :=
  ∑ i, (dq i f x * dp i g x - dp i f x * dq i g x)

-- The canonical bracket of two smooth functions is smooth.
private theorem contDiff_bracketFun {f g : PhaseSpace n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (bracketFun f g) := by
  have hf' := (contDiff_infty_iff_fderiv.1 hf).2
  have hg' := (contDiff_infty_iff_fderiv.1 hg).2
  unfold bracketFun dq dp
  exact ContDiff.sum fun i _ =>
    ((hf'.clm_apply contDiff_const).mul (hg'.clm_apply contDiff_const)).sub
      ((hf'.clm_apply contDiff_const).mul (hg'.clm_apply contDiff_const))

-- The canonical bracket of smooth maps.
private noncomputable def bracketMap (f g : C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯ :=
  ⟨bracketFun f g, contMDiff_iff_contDiff.2 (contDiff_bracketFun
    (contMDiff_iff_contDiff.1 f.contMDiff) (contMDiff_iff_contDiff.1 g.contMDiff))⟩

private theorem coe_bracketMap (f g : C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯) :
    ⇑(bracketMap f g) = bracketFun f g :=
  rfl

-- The canonical bracket as a bilinear map.
private noncomputable def bracketLin (n : ℕ) :
    C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯ :=
  LinearMap.mk₂ ℝ bracketMap
    (fun f₁ f₂ g => ContMDiffMap.ext fun x => by
      simp only [coe_bracketMap, ContMDiffMap.coe_add, Pi.add_apply, bracketFun, dq, dp]
      rw [fderiv_add ((contMDiff_iff_contDiff.1 f₁.contMDiff).differentiable (by simp) x)
        ((contMDiff_iff_contDiff.1 f₂.contMDiff).differentiable (by simp) x)]
      simp only [add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c f g => ContMDiffMap.ext fun x => by
      simp only [coe_bracketMap, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, bracketFun, dq,
        dp]
      rw [fderiv_const_smul ((contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp) x)]
      simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun f g₁ g₂ => ContMDiffMap.ext fun x => by
      simp only [coe_bracketMap, ContMDiffMap.coe_add, Pi.add_apply, bracketFun, dq, dp]
      rw [fderiv_add ((contMDiff_iff_contDiff.1 g₁.contMDiff).differentiable (by simp) x)
        ((contMDiff_iff_contDiff.1 g₂.contMDiff).differentiable (by simp) x)]
      simp only [add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c f g => ContMDiffMap.ext fun x => by
      simp only [coe_bracketMap, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, bracketFun, dq,
        dp]
      rw [fderiv_const_smul ((contMDiff_iff_contDiff.1 g.contMDiff).differentiable (by simp) x)]
      simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

private theorem bracketLin_apply (f g : C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯) :
    ⇑(bracketLin n f g) = bracketFun f g :=
  rfl

-- The directional derivative of the canonical bracket.
private theorem fderiv_bracketFun_apply {g h : PhaseSpace n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (x u : PhaseSpace n) :
    fderiv ℝ (bracketFun g h) x u = ∑ i,
      (dq i g x * fderiv ℝ (fderiv ℝ h) x u (0, Pi.single i 1) +
        dp i h x * fderiv ℝ (fderiv ℝ g) x u (Pi.single i 1, 0) -
        (dp i g x * fderiv ℝ (fderiv ℝ h) x u (Pi.single i 1, 0) +
          dq i h x * fderiv ℝ (fderiv ℝ g) x u (0, Pi.single i 1))) := by
  have hg2 := ((contDiff_infty_iff_fderiv.1 hg).2.differentiable (by simp) x).hasFDerivAt
  have hh2 := ((contDiff_infty_iff_fderiv.1 hh).2.differentiable (by simp) x).hasFDerivAt
  have hd : HasFDerivAt (bracketFun g h) (∑ i,
      ((dq i g x • (fderiv ℝ (fderiv ℝ h) x).flip (0, Pi.single i 1) +
        dp i h x • (fderiv ℝ (fderiv ℝ g) x).flip (Pi.single i 1, 0)) -
      (dp i g x • (fderiv ℝ (fderiv ℝ h) x).flip (Pi.single i 1, 0) +
        dq i h x • (fderiv ℝ (fderiv ℝ g) x).flip (0, Pi.single i 1)))) x := by
    unfold bracketFun dq dp
    refine (HasFDerivAt.fun_sum fun i _ =>
      ((hg2.clm_apply (hasFDerivAt_const _ x)).fun_mul
        (hh2.clm_apply (hasFDerivAt_const _ x))).fun_sub
        ((hg2.clm_apply (hasFDerivAt_const _ x)).fun_mul
          (hh2.clm_apply (hasFDerivAt_const _ x)))).congr_fderiv ?_
    simp
  rw [hd.fderiv]
  simp [dq, dp]

-- The canonical bracket at a point.
private theorem bracketFun_apply (f g : PhaseSpace n → ℝ) (x : PhaseSpace n) :
    bracketFun f g x = ∑ i, (dq i f x * dp i g x - dp i f x * dq i g x) :=
  rfl

-- A double sum of a kernel that changes sign when its indices are swapped vanishes.
private theorem sum_sum_eq_zero_of_add_swap {U : Fin n → Fin n → ℝ}
    (h : ∀ i j, U i j + U j i = 0) : ∑ i, ∑ j, U i j = 0 := by
  have hc : ∑ i, ∑ j, U i j = ∑ i, ∑ j, U j i := Finset.sum_comm
  have h2 : ∑ i, ∑ j, U i j + ∑ i, ∑ j, U j i = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => h i j
  linarith

-- The Jacobi identity of the canonical bracket at a point: the second derivatives of smooth
-- functions are symmetric, so the terms of the double sum cancel in pairs.
private theorem bracketFun_jacobi {f g h : PhaseSpace n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (x : PhaseSpace n) :
    bracketFun f (bracketFun g h) x + bracketFun g (bracketFun h f) x +
      bracketFun h (bracketFun f g) x = 0 := by
  have sf := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  have sg := hg.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  have sh := hh.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  simp only [bracketFun_apply f, bracketFun_apply g, bracketFun_apply h, dq, dp,
    fderiv_bracketFun_apply hg hh, fderiv_bracketFun_apply hh hf, fderiv_bracketFun_apply hf hg,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine sum_sum_eq_zero_of_add_swap fun j i => ?_
  simp only [sf (Pi.single j 1, 0) (Pi.single i 1, 0), sg (Pi.single j 1, 0) (Pi.single i 1, 0),
    sh (Pi.single j 1, 0) (Pi.single i 1, 0), sf (0, Pi.single j 1) (0, Pi.single i 1),
    sg (0, Pi.single j 1) (0, Pi.single i 1), sh (0, Pi.single j 1) (0, Pi.single i 1),
    sf (0, Pi.single i 1) (Pi.single j 1, 0), sg (0, Pi.single i 1) (Pi.single j 1, 0),
    sh (0, Pi.single i 1) (Pi.single j 1, 0), sf (0, Pi.single j 1) (Pi.single i 1, 0),
    sg (0, Pi.single j 1) (Pi.single i 1, 0), sh (0, Pi.single j 1) (Pi.single i 1, 0)]
  ring

/-- **The canonical Poisson bracket.** On the phase space $\mathbb R^{2n}$ with positions
$q = (q^1, \dots, q^n)$ and momenta $p = (p_1, \dots, p_n)$, the canonical bracket of smooth real
functions $f$ and $g$ is

$$
\{f, g\} = \sum_{i=1}^n \left( \frac{\partial f}{\partial q^i} \frac{\partial g}{\partial p_i} -
  \frac{\partial f}{\partial p_i} \frac{\partial g}{\partial q^i} \right),
$$

a Poisson bracket: it is bilinear and skew-symmetric, it satisfies the Leibniz rule, and it
satisfies the Jacobi identity. The page takes this bracket with the symplectic form
$\omega_0 = \sum_i dq^i \wedge dp_i$ and notes that authors adopting the opposite sign
$\omega_0 = \sum_i dp_i \wedge dq^i$ reverse the sign of the bracket.

Source: as defined on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
noncomputable def canonicalBracket (n : ℕ) : PoissonBracket 𝓘(ℝ, PhaseSpace n) (PhaseSpace n) where
  bracket := bracketLin n
  skew f g := ContMDiffMap.ext fun x => by
    simp only [bracketLin_apply, ContMDiffMap.coe_neg, Pi.neg_apply, bracketFun_apply,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- The Jacobi identity holds because second derivatives of smooth functions are symmetric.
  jacobi f g h := ContMDiffMap.ext fun x => by
    simp only [ContMDiffMap.coe_add, Pi.add_apply, bracketLin_apply, ContMDiffMap.coe_zero,
      Pi.zero_apply]
    exact bracketFun_jacobi (contMDiff_iff_contDiff.1 f.contMDiff)
      (contMDiff_iff_contDiff.1 g.contMDiff) (contMDiff_iff_contDiff.1 h.contMDiff) x
  leibniz f g h := ContMDiffMap.ext fun x => by
    simp only [bracketLin_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.mul_apply, bracketFun_apply, dq, dp]
    rw [fderiv_mul ((contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp) x)
      ((contMDiff_iff_contDiff.1 g.contMDiff).differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

-- The canonical bracket at a point, for use outside this module.
theorem canonicalBracket_apply (f g : C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯)
    (x : PhaseSpace n) : (canonicalBracket n).bracket f g x = ∑ i,
      (fderiv ℝ f x (Pi.single i 1, 0) * fderiv ℝ g x (0, Pi.single i 1) -
        fderiv ℝ f x (0, Pi.single i 1) * fderiv ℝ g x (Pi.single i 1, 0)) := by
  rw [canonicalBracket]
  rfl

/-- **Position coordinate.** On the phase space $\mathbb R^{2n}$ of positions
$q = (q^1, \dots, q^n)$ and momenta $p = (p_1, \dots, p_n)$, the position coordinate $q^i$ is the
smooth function $(q, p) \mapsto q^i$.

Source: as defined on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
noncomputable def positionCoord (i : Fin n) : C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯ :=
  ⟨fun x => x.1 i, contMDiff_iff_contDiff.2 (by fun_prop)⟩

/-- **Momentum coordinate.** On the phase space $\mathbb R^{2n}$ of positions
$q = (q^1, \dots, q^n)$ and momenta $p = (p_1, \dots, p_n)$, the momentum coordinate $p_i$ is the
smooth function $(q, p) \mapsto p_i$.

Source: as defined on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
noncomputable def momentumCoord (i : Fin n) : C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯ :=
  ⟨fun x => x.2 i, contMDiff_iff_contDiff.2 (by fun_prop)⟩

-- The position coordinate as a function, for use outside this module.
theorem coe_positionCoord (i : Fin n) : ⇑(positionCoord i) = fun x : PhaseSpace n => x.1 i := by
  rw [positionCoord]
  rfl

-- The momentum coordinate as a function, for use outside this module.
theorem coe_momentumCoord (i : Fin n) : ⇑(momentumCoord i) = fun x : PhaseSpace n => x.2 i := by
  rw [momentumCoord]
  rfl

/-- **Hamilton's equation for the positions.** On the phase space $\mathbb R^{2n}$ with positions
$q = (q^1, \dots, q^n)$, momenta $p = (p_1, \dots, p_n)$ and the canonical bracket
$\{f, g\} = \sum_i (\partial_{q^i} f\, \partial_{p_i} g - \partial_{p_i} f\, \partial_{q^i} g)$,
let $X_H$ be the Hamiltonian vector field of a smooth function $H$, with $X_H(f) = \{f, H\}$. Then
$X_H$ acts on the position coordinate $q^i$ as Hamilton's equation
$\dot q^i = \partial H / \partial p_i$ prescribes:

$$
X_H(q^i) = \{q^i, H\} = \frac{\partial H}{\partial p_i}.
$$

Source: as stated on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
theorem hamiltonianVectorField_positionCoord (H : C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯)
    (i : Fin n) (x : PhaseSpace n) :
    (canonicalBracket n).hamiltonianVectorField H (positionCoord i) x =
      fderiv ℝ H x (0, Pi.single i 1) := by
  have hd : HasFDerivAt (fun y : PhaseSpace n => y.1 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) x :=
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt
  rw [PoissonBracket.hamiltonianVectorField_apply, canonicalBracket_apply, coe_positionCoord,
    hd.fderiv]
  simp [Pi.single_apply]

/-- **Hamilton's equation for the momenta.** On the phase space $\mathbb R^{2n}$ with positions
$q = (q^1, \dots, q^n)$, momenta $p = (p_1, \dots, p_n)$ and the canonical bracket
$\{f, g\} = \sum_i (\partial_{q^i} f\, \partial_{p_i} g - \partial_{p_i} f\, \partial_{q^i} g)$,
let $X_H$ be the Hamiltonian vector field of a smooth function $H$, with $X_H(f) = \{f, H\}$. Then
$X_H$ acts on the momentum coordinate $p_i$ as Hamilton's equation
$\dot p_i = -\partial H / \partial q^i$ prescribes:

$$
X_H(p_i) = \{p_i, H\} = -\frac{\partial H}{\partial q^i}.
$$

Source: as stated on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
theorem hamiltonianVectorField_momentumCoord (H : C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯)
    (i : Fin n) (x : PhaseSpace n) :
    (canonicalBracket n).hamiltonianVectorField H (momentumCoord i) x =
      -fderiv ℝ H x (Pi.single i 1, 0) := by
  have hd : HasFDerivAt (fun y : PhaseSpace n => y.2 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) x :=
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt
  rw [PoissonBracket.hamiltonianVectorField_apply, canonicalBracket_apply, coe_momentumCoord,
    hd.fderiv]
  simp [Pi.single_apply]

-- A linear form on phase space in terms of its values on the coordinate vectors.
private theorem clm_apply_eq_sum (L : PhaseSpace n →L[ℝ] ℝ) (v : PhaseSpace n) :
    L v = ∑ i, (v.1 i * L (Pi.single i 1, 0) + v.2 i * L (0, Pi.single i 1)) := by
  have h1 : ((v.1, 0) : PhaseSpace n) = ∑ i, v.1 i • ((Pi.single i 1, 0) : PhaseSpace n) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have h2 : ((0, v.2) : PhaseSpace n) = ∑ i, v.2 i • ((0, Pi.single i 1) : PhaseSpace n) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hv : v = ((v.1, 0) : PhaseSpace n) + ((0, v.2) : PhaseSpace n) := by
    ext j <;> simp
  conv_lhs => rw [hv, map_add, h1, h2, map_sum, map_sum, ← Finset.sum_add_distrib]
  simp only [map_smul, smul_eq_mul]

/-- **Evolution along Hamilton's equations.** On the phase space $\mathbb R^{2n}$ with positions
$q = (q^1, \dots, q^n)$, momenta $p = (p_1, \dots, p_n)$ and the canonical bracket
$\{f, g\} = \sum_i (\partial_{q^i} f\, \partial_{p_i} g - \partial_{p_i} f\, \partial_{q^i} g)$,
let $H$ be a smooth function and let $\gamma(t) = (q(t), p(t))$ be a curve that solves Hamilton's
equations

$$
\dot q^i = \frac{\partial H}{\partial p_i}, \qquad \dot p_i = -\frac{\partial H}{\partial q^i}
$$

at a time $t$. Then every smooth function $f$ satisfies $\dot f = \{f, H\}$ along $\gamma$ at $t$:
the derivative of $s \mapsto f(\gamma(s))$ at $t$ is $\{f, H\}(\gamma(t))$.

Source: as stated on the repository page [Poisson manifolds and Hamiltonian vector
fields](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/poisson-manifold-and-hamiltonian-vector-fields.md),
which credits [J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry* (Chapter 10,
§§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir
functions))][marsden1999introduction] (not read; unverified) and [A. Weinstein, *The local
structure of Poisson manifolds* (§1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector
fields))][weinstein1983local] (not read; unverified). -/
theorem hasDerivAt_comp_of_hamilton (f H : C^∞⟮𝓘(ℝ, PhaseSpace n), PhaseSpace n; ℝ⟯)
    {γ : ℝ → PhaseSpace n} {t : ℝ}
    (hγ : HasDerivAt γ ((fun i => fderiv ℝ H (γ t) (0, Pi.single i 1)),
      (fun i => -fderiv ℝ H (γ t) (Pi.single i 1, 0))) t) :
    HasDerivAt (fun s => f (γ s)) ((canonicalBracket n).bracket f H (γ t)) t := by
  refine (((contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp)
    (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
  rw [canonicalBracket_apply, clm_apply_eq_sum (fderiv ℝ f (γ t))]
  exact Finset.sum_congr rfl fun i _ => by ring

end MathlibExt.Physics.PoissonManifold
