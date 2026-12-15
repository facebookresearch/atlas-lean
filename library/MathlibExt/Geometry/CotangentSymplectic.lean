/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LiouvilleArnold

/-!
# The canonical symplectic structure of $T^*\mathbb{R}^n$ and Hamilton vector fields

The cotangent bundle $T^*\mathbb{R}^n = \mathbb{R}^n \times \mathbb{R}^n$, in canonical coordinates
$(x, \xi)$, where $(x, \xi)$ stands for the covector $\sum_j \xi_j\,dx_j$ at $x$. Its points are
those of the model space `E n` $= \mathbb{R}^{2n}$ of `MathlibExt.Geometry.LiouvilleArnold`, with
$\xi_i = p_i$ (coordinate `idxP i`) and $x_i = q_i$ (coordinate `idxQ i`), so that the standard
Poisson bracket `poissonBracket` there is the canonical Poisson bracket of $T^*\mathbb{R}^n$.

* `liouvilleForm`: the tautological $1$-form $\alpha_\rho(v) = \rho(d\pi_\rho(v))$, with
  $\pi(x, \xi) = x$; `liouvilleForm_apply` gives $\alpha = \sum_j \xi_j\,dx_j$.
* `canonicalForm`: $\omega = d\alpha$; `canonicalForm_apply` gives
  $\omega = \sum_j d\xi_j \wedge dx_j$. It is smooth, closed and non-degenerate.
* `hamiltonVectorField`: $H_f = \sum_j (\partial_{\xi_j} f\,\partial_{x_j} -
  \partial_{x_j} f\,\partial_{\xi_j})$, the unique vector field with $\iota_{H_f}\omega = -df$.
* `poissonBracket_eq_fderiv_hamiltonVectorField` and `poissonBracket_eq_canonicalForm`:
  $\{f, g\} = H_f(g) = \omega(H_f, H_g)$.
* Hamilton's equations along integral curves of $H_f$, and conservation of differentiable $f$
  along an integral curve defined on an open interval of times.

Only the model $T^*\mathbb{R}^n$ is treated: the cotangent bundle of a smooth manifold, and the
invariance of these objects under changes of coordinates, are not formalized here. Nor are the
invariance of $\omega$ under the flow of $H_f$ and the homogeneity of the integral curves of $H_f$
when $f$ is positively homogeneous of degree $1$ in $\xi$.

## References

* [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
  §E.1.3, (E.1.12)–(E.1.13), p. 549, and (A.2.1), p. 484)][dyatlov2019resonances]
-/

@[expose] public section

open scoped ContDiff

namespace MathlibExt.Geometry.CotangentSymplectic

open MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold
  (E idxP idxQ poissonBracket)

variable {n : ℕ}

/-- **The bundle projection $\pi \colon T^*\mathbb{R}^n \to \mathbb{R}^n$.** In canonical
coordinates, $\pi(x, \xi) = x$: a point $z$ of $\mathbb{R}^{2n}$ is sent to its coordinates
$x_i = z_{q_i}$.

Source: derived here. -/
noncomputable def basePoint (n : ℕ) : E n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => EuclideanSpace.proj (idxQ i)

/-- **The covector of a point of $T^*\mathbb{R}^n$.** A point $(x, \xi)$ of $T^*\mathbb{R}^n$ is
the covector $\sum_j \xi_j\,dx_j$ at $x$; this is that covector, the linear form
$w \mapsto \sum_j \xi_j w_j$ on $\mathbb{R}^n$, where $\xi_i = z_{p_i}$.

Source: derived here. -/
noncomputable def covector (z : E n) : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  ∑ i, z (idxP i) • EuclideanSpace.proj i

/-- **The tautological $1$-form.** The Liouville $1$-form $\alpha$ on $T^*\mathbb{R}^n$ is
$\alpha_\rho(v) = \rho(d\pi_\rho(v))$ for $\rho \in T^*\mathbb{R}^n$ and a tangent vector $v$ at
$\rho$, where $\pi$ is the bundle projection (`basePoint`) and $\rho$ is read as the covector
`covector ρ`.

Source: [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
§E.1.3, p. 549)][dyatlov2019resonances], for the cotangent bundle of a manifold. -/
noncomputable def liouvilleForm (n : ℕ) (z : E n) : E n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (E n) ℝ (0 : Fin 1)
    ((covector z).comp (fderiv ℝ (basePoint n) z))

/-- **The canonical symplectic form.** The canonical $2$-form of $T^*\mathbb{R}^n$ is the exterior
derivative $\omega = d\alpha$ of the tautological $1$-form $\alpha$ (`liouvilleForm`).

Source: [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
§E.1.3, (E.1.12), p. 549)][dyatlov2019resonances], for the cotangent bundle of a manifold. -/
noncomputable def canonicalForm (n : ℕ) : E n → E n [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (liouvilleForm n)

/-- **The Hamilton vector field.** For $f \colon T^*\mathbb{R}^n \to \mathbb{R}$, the Hamilton
vector field of $f$ is
$$H_f = \sum_{j=1}^n \left( \frac{\partial f}{\partial \xi_j} \frac{\partial}{\partial x_j} -
\frac{\partial f}{\partial x_j} \frac{\partial}{\partial \xi_j} \right).$$
Partial derivatives are read off the Fréchet derivative, which is taken to be zero where $f$ is
not differentiable.

Source: [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
§E.1.3, p. 549)][dyatlov2019resonances], the local-coordinate formula. -/
noncomputable def hamiltonVectorField (n : ℕ) (f : E n → ℝ) (z : E n) : E n :=
  ∑ i, (fderiv ℝ f z (EuclideanSpace.single (idxP i) 1) • EuclideanSpace.single (idxQ i) 1 -
    fderiv ℝ f z (EuclideanSpace.single (idxQ i) 1) • EuclideanSpace.single (idxP i) 1)

-- A continuous linear form on `E n` through its values on the coordinate vectors.
private theorem apply_eq_sum (L : E n →L[ℝ] ℝ) (w : E n) :
    L w = ∑ k, w k * L (EuclideanSpace.single k 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).sum_repr w]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_repr]

-- `idxP` and `idxQ` enumerate the coordinates of `E n` once each.
private theorem sum_idx (g : Fin (2 * n) → ℝ) :
    ∑ k, g k = ∑ i, g (idxP i) + ∑ i, g (idxQ i) := by
  rw [← (finCongr (two_mul n)).symm.sum_comp, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg g (Fin.ext ?_)
  simp only [finCongr_symm_apply, Fin.val_cast, Fin.val_natAdd]
  exact Nat.add_comm _ _

private theorem idxP_injective : Function.Injective (idxP (n := n)) := fun i j h =>
  Fin.ext (by simpa [idxP] using congrArg Fin.val h)

private theorem idxQ_injective : Function.Injective (idxQ (n := n)) := fun i j h =>
  Fin.ext (by simpa [idxQ] using congrArg Fin.val h)

private theorem idxP_ne_idxQ (i j : Fin n) : idxP i ≠ idxQ j := fun h => by
  have := congrArg Fin.val h
  simp only [idxP, idxQ] at this
  omega

-- The vector with `x`-coordinates `a` and `ξ`-coordinates `-b`.
private noncomputable def vec (a b : Fin n → ℝ) : E n :=
  ∑ i, (a i • EuclideanSpace.single (idxQ i) 1 - b i • EuclideanSpace.single (idxP i) 1)

private theorem vec_apply_idxP (a b : Fin n → ℝ) (j : Fin n) : vec a b (idxP j) = -b j := by
  simp [vec, idxP_ne_idxQ, Pi.single_apply, idxP_injective.eq_iff]

private theorem vec_apply_idxQ (a b : Fin n → ℝ) (j : Fin n) : vec a b (idxQ j) = a j := by
  simp [vec, (idxP_ne_idxQ _ _).symm, Pi.single_apply, idxQ_injective.eq_iff]

/-- **The bundle projection in coordinates.** For a point $z$ of $T^*\mathbb{R}^n$, the $i$-th
coordinate of $\pi(z)$ is $x_i = z_{q_i}$.

Source: derived here. -/
@[simp]
theorem basePoint_apply (z : E n) (i : Fin n) : basePoint n z i = z (idxQ i) := by
  simp [basePoint]

/-- **The covector of a point in coordinates.** For a point $z = (x, \xi)$ of $T^*\mathbb{R}^n$
and $w \in \mathbb{R}^n$, the covector of $z$ takes the value $\sum_i \xi_i w_i$ on $w$.

Source: derived here. -/
@[simp]
theorem covector_apply (z : E n) (w : EuclideanSpace ℝ (Fin n)) :
    covector z w = ∑ i, z (idxP i) * w i := by
  simp [covector]

/-- **The tautological form in canonical coordinates.** At a point $z = (x, \xi)$ of
$T^*\mathbb{R}^n$, the tautological $1$-form is $\alpha = \sum_{j=1}^n \xi_j\,dx_j$: on a tangent
vector $v$ it takes the value $\sum_j \xi_j v_{x_j}$, where $v_{x_j}$ is the $x_j$-component of $v$.

Source: [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
§E.1.3, p. 549)][dyatlov2019resonances]. -/
theorem liouvilleForm_apply (z : E n) (v : Fin 1 → E n) :
    liouvilleForm n z v = ∑ i, z (idxP i) * v 0 (idxQ i) := by
  simp [liouvilleForm, (basePoint n).fderiv, covector_apply, basePoint_apply]

-- The tautological form as a continuous linear map of the point.
private noncomputable def liouvilleCLM (n : ℕ) : E n →L[ℝ] E n [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E n) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ∑ i, (EuclideanSpace.proj (idxP i)).smulRight (EuclideanSpace.proj (idxQ i))

private theorem liouvilleForm_eq_clm : liouvilleForm n = liouvilleCLM n := by
  funext z
  ext v
  rw [liouvilleForm_apply]
  simp [liouvilleCLM]

private theorem canonicalForm_eq_const :
    canonicalForm n = fun _ => ContinuousAlternatingMap.alternatizeUncurryFin (liouvilleCLM n) := by
  funext z
  rw [canonicalForm, liouvilleForm_eq_clm, extDeriv, ContinuousLinearMap.fderiv]

/-- **The canonical symplectic form in canonical coordinates.** At every point of
$T^*\mathbb{R}^n$, the canonical form is $\omega = d\alpha = \sum_{j=1}^n d\xi_j \wedge dx_j$: on
tangent vectors $u$ and $w$,
$$\omega(u, w) = \sum_{j=1}^n (u_{\xi_j} w_{x_j} - u_{x_j} w_{\xi_j}),$$
where $u_{x_j}$ and $u_{\xi_j}$ are the $x_j$- and $\xi_j$-components of $u$.

Source: [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
§E.1.3, p. 549)][dyatlov2019resonances]. -/
theorem canonicalForm_apply (z : E n) (v : Fin 2 → E n) :
    canonicalForm n z v = ∑ i, (v 0 (idxP i) * v 1 (idxQ i) - v 0 (idxQ i) * v 1 (idxP i)) := by
  have hL (w : E n) (u : Fin 1 → E n) :
      liouvilleCLM n w u = ∑ i, w (idxP i) * u 0 (idxQ i) := by
    rw [← liouvilleForm_eq_clm, liouvilleForm_apply]
  have e0 : Fin.removeNth 0 v 0 = v 1 := rfl
  have e1 : Fin.removeNth 1 v 0 = v 0 := rfl
  rw [canonicalForm_eq_const, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, hL, hL, e0, e1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The canonical form is smooth.** The canonical form $\omega$ of $T^*\mathbb{R}^n$ is a
$C^\infty$ field of $2$-forms.

Source: derived here. -/
theorem contDiff_canonicalForm : ContDiff ℝ ∞ (canonicalForm n) := by
  rw [canonicalForm_eq_const]
  exact contDiff_const

/-- **The canonical form is closed.** The exterior derivative of the canonical form $\omega$ of
$T^*\mathbb{R}^n$ vanishes: $d\omega = 0$.

Source: derived here. -/
theorem extDeriv_canonicalForm : extDeriv (canonicalForm n) = 0 := by
  funext z
  rw [canonicalForm_eq_const, extDeriv, fderiv_const_apply]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- **The canonical form is non-degenerate.** At every point $z$ of $T^*\mathbb{R}^n$ and for every
nonzero tangent vector $v$ there is a tangent vector $w$ with $\omega_z(v, w) \ne 0$.

Source: derived here. -/
theorem canonicalForm_nondegenerate (z : E n) {v : E n} (hv : v ≠ 0) :
    ∃ w : E n, canonicalForm n z ![v, w] ≠ 0 := by
  refine ⟨vec (fun i => v (idxP i)) (fun i => v (idxQ i)), ?_⟩
  rw [canonicalForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec_apply_idxP, vec_apply_idxQ]
  have hsum : ∑ i, (v (idxP i) * v (idxP i) - v (idxQ i) * -v (idxQ i)) = ∑ k, v k * v k := by
    rw [sum_idx, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (PiLp.ext h)
  exact (Finset.sum_pos' (fun k _ => mul_self_nonneg (v k))
    ⟨k, Finset.mem_univ _, mul_self_pos.mpr hk⟩).ne'

private theorem hamiltonVectorField_eq_vec (f : E n → ℝ) (z : E n) :
    hamiltonVectorField n f z = vec (fun i => fderiv ℝ f z (EuclideanSpace.single (idxP i) 1))
      (fun i => fderiv ℝ f z (EuclideanSpace.single (idxQ i) 1)) :=
  rfl

/-- **Coordinates of the Hamilton vector field.** For $f \colon T^*\mathbb{R}^n \to \mathbb{R}$, the
$x_j$-component of $H_f$ is $\partial f / \partial \xi_j$ and its $\xi_j$-component is
$-\partial f / \partial x_j$.

Source: [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
§E.1.3, p. 549)][dyatlov2019resonances]. -/
theorem hamiltonVectorField_apply_idx (f : E n → ℝ) (z : E n) (j : Fin n) :
    hamiltonVectorField n f z (idxQ j) = fderiv ℝ f z (EuclideanSpace.single (idxP j) 1) ∧
      hamiltonVectorField n f z (idxP j) = -fderiv ℝ f z (EuclideanSpace.single (idxQ j) 1) :=
  ⟨by rw [hamiltonVectorField_eq_vec, vec_apply_idxQ],
    by rw [hamiltonVectorField_eq_vec, vec_apply_idxP]⟩

/-- **The Hamilton vector field contracts the canonical form to $-df$.** For
$f \colon T^*\mathbb{R}^n \to \mathbb{R}$, $\iota_{H_f}\omega = -df$: at every point $z$ and for
every tangent vector $w$, $\omega_z(H_f(z), w) = -df_z(w)$.

Source: [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
§E.1.3, (E.1.13), p. 549)][dyatlov2019resonances], which defines $H_p$ by
$\omega(W, H_p) = dp(W)$; by the antisymmetry of $\omega$ this is the identity stated here. -/
theorem canonicalForm_hamiltonVectorField (f : E n → ℝ) (z w : E n) :
    canonicalForm n z ![hamiltonVectorField n f z, w] = -fderiv ℝ f z w := by
  rw [canonicalForm_apply, apply_eq_sum (fderiv ℝ f z) w, sum_idx, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hamiltonVectorField_eq_vec,
    vec_apply_idxP, vec_apply_idxQ]
  ring

/-- **The Hamilton vector field is uniquely determined.** For
$f \colon T^*\mathbb{R}^n \to \mathbb{R}$ and a point $z$, a tangent vector $V$ at $z$ satisfies
$\omega_z(V, w) = -df_z(w)$ for every tangent vector $w$ if and only if $V = H_f(z)$.

Source: [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
§E.1.3, (E.1.13), p. 549)][dyatlov2019resonances], which defines $H_p$ by this property; that it
determines $H_p$ is derived here. -/
theorem forall_canonicalForm_eq_neg_fderiv_iff (f : E n → ℝ) (z V : E n) :
    (∀ w, canonicalForm n z ![V, w] = -fderiv ℝ f z w) ↔ V = hamiltonVectorField n f z := by
  refine ⟨fun h => ?_, fun h w => h ▸ canonicalForm_hamiltonVectorField f z w⟩
  by_contra hne
  obtain ⟨w, hw⟩ := canonicalForm_nondegenerate z (sub_ne_zero.mpr hne)
  apply hw
  have hsub : canonicalForm n z ![V - hamiltonVectorField n f z, w] =
      canonicalForm n z ![V, w] - canonicalForm n z ![hamiltonVectorField n f z, w] := by
    simp only [canonicalForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsub, h w, canonicalForm_hamiltonVectorField, sub_self]

/-- **The Poisson bracket is $H_f(g)$.** For $f, g \colon T^*\mathbb{R}^n \to \mathbb{R}$, the
Poisson bracket
$\{f, g\} = \sum_j (\partial_{\xi_j} f\,\partial_{x_j} g - \partial_{x_j} f\,\partial_{\xi_j} g)$
(`poissonBracket`, with $\xi_j = p_j$ and $x_j = q_j$) is the totalized Fréchet differential of $g$
applied to $H_f$:
$\{f, g\}(z) = dg_z(H_f(z))$.

Source: [S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances* (version 1.0,
§E.1.3, p. 549, and (A.2.1), p. 484)][dyatlov2019resonances]. -/
theorem poissonBracket_eq_fderiv_hamiltonVectorField (f g : E n → ℝ) (z : E n) :
    poissonBracket f g z = fderiv ℝ g z (hamiltonVectorField n f z) := by
  rw [apply_eq_sum (fderiv ℝ g z), sum_idx, poissonBracket, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hamiltonVectorField_eq_vec, vec_apply_idxP, vec_apply_idxQ]
  ring

/-- **The Poisson bracket is antisymmetric.** For $f, g \colon T^*\mathbb{R}^n \to \mathbb{R}$,
$\{f, g\} = -\{g, f\}$.

Source: derived here. -/
theorem poissonBracket_antisymm (f g : E n → ℝ) (z : E n) :
    poissonBracket f g z = -poissonBracket g f z := by
  simp only [poissonBracket, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Poisson bracket of a function with itself vanishes.** For
$f \colon T^*\mathbb{R}^n \to \mathbb{R}$, $\{f, f\} = 0$.

Source: derived here. -/
theorem poissonBracket_self (f : E n → ℝ) (z : E n) : poissonBracket f f z = 0 := by
  have := poissonBracket_antisymm f f z
  linarith

/-- **The totalized Fréchet derivative of $f$ annihilates $H_f$.** For
$f \colon T^*\mathbb{R}^n \to \mathbb{R}$ and every point $z$, $H_f(f)(z) = df_z(H_f(z)) = 0$.

Source: derived here. -/
theorem fderiv_hamiltonVectorField_self (f : E n → ℝ) (z : E n) :
    fderiv ℝ f z (hamiltonVectorField n f z) = 0 := by
  rw [← poissonBracket_eq_fderiv_hamiltonVectorField, poissonBracket_self]

/-- **The Poisson bracket is $\omega(H_f, H_g)$.** For $f, g \colon T^*\mathbb{R}^n \to \mathbb{R}$,
$\{f, g\}(z) = \omega_z(H_f(z), H_g(z))$.

Source: derived here. -/
theorem poissonBracket_eq_canonicalForm (f g : E n → ℝ) (z : E n) :
    poissonBracket f g z =
      canonicalForm n z ![hamiltonVectorField n f z, hamiltonVectorField n g z] := by
  rw [canonicalForm_hamiltonVectorField, ← poissonBracket_eq_fderiv_hamiltonVectorField]
  exact poissonBracket_antisymm f g z

/-- **Hamilton's equations.** Let $f \colon T^*\mathbb{R}^n \to \mathbb{R}$, let
$\gamma(s) = (x(s), \xi(s))$ be a curve in $T^*\mathbb{R}^n$ and $t$ a time at which $\gamma$ has
derivative $H_f(\gamma(t))$. Then at $t$, $\dot x_j = \partial f / \partial \xi_j$ and
$\dot \xi_j = -\partial f / \partial x_j$ for every $j$.

Source: derived here. -/
theorem hamilton_equations {f : E n → ℝ} {γ : ℝ → E n} {t : ℝ}
    (hγ : HasDerivAt γ (hamiltonVectorField n f (γ t)) t) (j : Fin n) :
    HasDerivAt (fun s => γ s (idxQ j))
        (fderiv ℝ f (γ t) (EuclideanSpace.single (idxP j) 1)) t ∧
      HasDerivAt (fun s => γ s (idxP j))
        (-fderiv ℝ f (γ t) (EuclideanSpace.single (idxQ j) 1)) t := by
  obtain ⟨hq, hp⟩ := hamiltonVectorField_apply_idx f (γ t) j
  constructor
  · have := (EuclideanSpace.proj (𝕜 := ℝ) (idxQ j)).hasFDerivAt.comp_hasDerivAt t hγ
    exact this.congr_deriv (by simp [hq])
  · have := (EuclideanSpace.proj (𝕜 := ℝ) (idxP j)).hasFDerivAt.comp_hasDerivAt t hγ
    exact this.congr_deriv (by simp [hp])

/-- **Integral curves of $H_f$ preserve $f$.** Let $f \colon T^*\mathbb{R}^n \to \mathbb{R}$ be
differentiable, let $s \subseteq \mathbb{R}$ be an open preconnected set of times (an open
interval), and let $\gamma$ be an integral curve of $H_f$ on $s$: at every $t \in s$, $\gamma$ has
derivative $H_f(\gamma(t))$. Then $f$ is constant along $\gamma$ on $s$:
$f(\gamma(t)) = f(\gamma(t_0))$ for all $t, t_0 \in s$.

Source: derived here. -/
theorem apply_integralCurve_eq {f : E n → ℝ} (hf : Differentiable ℝ f) {γ : ℝ → E n}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (hamiltonVectorField n f (γ t)) t) {t t₀ : ℝ} (ht : t ∈ s)
    (ht₀ : t₀ ∈ s) : f (γ t) = f (γ t₀) := by
  have hd : ∀ u ∈ s, HasDerivAt (f ∘ γ) 0 u := fun u hu => by
    have := (hf (γ u)).hasFDerivAt.comp_hasDerivAt u (hγ u hu)
    rwa [fderiv_hamiltonVectorField_self] at this
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hd u hu).deriv)
    ht ht₀

end MathlibExt.Geometry.CotangentSymplectic
