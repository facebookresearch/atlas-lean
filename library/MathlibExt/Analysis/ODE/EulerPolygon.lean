/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Euler polygon of an initial value problem

For a field $f$ on an open set $U \subseteq \mathbb{R} \times \mathbb{R}^n$, the equation
$x' = f(t, x)$, initial data $(a, z)$ in a set $D \subseteq U$ on which $f$ is continuous, and a
step size $h > 0$, put $t_j = a + jh$ for $j = 0, 1, \dots$. The Euler polygon $P_h$ starts at
$P_h(a) = z$ and, from each mesh point $(t_j, P_h(t_j))$ in $D$, continues by the straight segment
$P_h(t_j + u) = P_h(t_j) + u f(t_j, P_h(t_j))$ for $0 \le u \le h$.

## Main definitions

* `MathlibExt.Analysis.ODE.EulerPolygon.eulerMeshValue`: the values $P_h(t_j)$ at the mesh points.
* `MathlibExt.Analysis.ODE.EulerPolygon.eulerPolygon`: the polygon through them, a function of
  every real time.
* `MathlibExt.Analysis.ODE.EulerPolygon.eulerPolygonDomain`: the times at which the Euler polygon
  is defined, those reached by continuing from mesh points in $D$.

## Main statements

* `MathlibExt.Analysis.ODE.EulerPolygon.eulerPolygon_start`: $P_h(a) = z$.
* `MathlibExt.Analysis.ODE.EulerPolygon.eulerPolygon_mesh`: the polygon passes through the mesh
  values.
* `MathlibExt.Analysis.ODE.EulerPolygon.eulerPolygon_segment`: the straight segment
  $P_h(t_j + u) = P_h(t_j) + u f(t_j, P_h(t_j))$ for $0 \le u \le h$.

## Implementation notes

Points of $\mathbb{R}^n$ are those of
`MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.E n`, which is
`EuclideanSpace ℝ (Fin n)`, and the field is a function
$f(t, x)$ of every real $t$ and point $x$; the definitions read it only at the mesh points. The
mesh values follow the segments: $P_h(t_0) = z$ and $P_h(t_{j+1}) = P_h(t_j) + h f(t_j, P_h(t_j))$.
The polygon is defined at every real time by the segment through the mesh point $t_j$ with
$j = \lfloor (t - a)/h \rfloor$ (the greatest natural number at most $(t - a)/h$), and the domain
records where the page's polygon is defined: $t$ lies in it if $t_j \le t \le t_{j+1}$ for some $j$
such that the mesh points $(t_k, P_h(t_k))$ with $k \le j$ all lie in $D$. The page's standing
assumptions ($U$ open, $D \subseteq U$, $f$ continuous on $D$, $(a, z) \in D$ and $h > 0$) are not
needed to define these objects and enter only the results that use them, so the definitions take
every field, set and real step size. For $h > 0$ they are exactly the page's notions:
`eulerPolygon_start`, `eulerPolygon_mesh` and `eulerPolygon_segment` give the page's construction
on every segment.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.7, (2.69) and the
  interpolation immediately following it, p. 54; §2.2, (2.10), p. 36)][teschl2012ode]
  (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.EulerPolygon

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ}

/-- **Mesh values of an Euler polygon.** For a field $f(t, x)$ on $\mathbb{R} \times \mathbb{R}^n$,
initial data $(a, z)$ and a step size $h$, with mesh points $t_j = a + jh$, the mesh values are
$y_0 = z$ and $y_{j+1} = y_j + h f(t_j, y_j)$: the values $P_h(t_j)$ of the Euler polygon at its
mesh points.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.7, (2.69) and the
interpolation immediately following it, p. 54; §2.2, (2.10), p. 36)][teschl2012ode] (not read;
unverified). -/
noncomputable def eulerMeshValue (f : ℝ → E n → E n) (a : ℝ) (z : E n) (h : ℝ) : ℕ → E n
  | 0 => z
  | j + 1 => eulerMeshValue f a z h j + h • f (a + j * h) (eulerMeshValue f a z h j)

/-- **Euler polygon of an initial value problem.** For a field $f(t, x)$ on
$\mathbb{R} \times \mathbb{R}^n$, initial data $(a, z)$ and a step size $h$, with mesh points
$t_j = a + jh$ and mesh values $y_j$, the Euler polygon at a real time $t$ is
$P_h(t) = y_j + (t - t_j) f(t_j, y_j)$, where $j$ is the greatest natural number at most
$(t - a)/h$. For $h > 0$ it starts at $P_h(a) = z$, passes through the mesh values, and on each
segment satisfies $P_h(t_j + u) = P_h(t_j) + u f(t_j, P_h(t_j))$ for $0 \le u \le h$ (proved
below). The times at which the Euler polygon is defined, by continuing from the mesh points in a
set $D$, form its domain (defined below).

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.7, (2.69) and the
interpolation immediately following it, p. 54; §2.2, (2.10), p. 36)][teschl2012ode] (not read;
unverified). -/
noncomputable def eulerPolygon (f : ℝ → E n → E n) (a : ℝ) (z : E n) (h t : ℝ) : E n :=
  eulerMeshValue f a z h ⌊(t - a) / h⌋₊ +
    (t - (a + ⌊(t - a) / h⌋₊ * h)) •
      f (a + ⌊(t - a) / h⌋₊ * h) (eulerMeshValue f a z h ⌊(t - a) / h⌋₊)

/-- **Domain of an Euler polygon.** For a field $f(t, x)$ on $\mathbb{R} \times \mathbb{R}^n$, a
set $D$ of pairs $(t, x)$, initial data $(a, z)$ and a step size $h$, with mesh points
$t_j = a + jh$ and mesh values $y_j$, the Euler polygon is defined at the times $t$ with
$t_j \le t \le t_{j+1}$ for some $j$ such that the mesh points $(t_k, y_k)$ with $k \le j$ all lie
in $D$: starting from $P_h(a) = z$, the polygon continues by a straight segment from each mesh
point in $D$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.7, (2.69) and the
interpolation immediately following it, p. 54; §2.2, (2.10), p. 36)][teschl2012ode] (not read;
unverified). -/
def eulerPolygonDomain (f : ℝ → E n → E n) (D : Set (ℝ × E n)) (a : ℝ) (z : E n) (h : ℝ) :
    Set ℝ :=
  {t | ∃ j : ℕ, (∀ k ≤ j, (a + k * h, eulerMeshValue f a z h k) ∈ D) ∧
    a + j * h ≤ t ∧ t ≤ a + (j + 1) * h}

/-- **The Euler polygon starts at the initial value.** For a field $f(t, x)$ on
$\mathbb{R} \times \mathbb{R}^n$, initial data $(a, z)$ and a step size $h$, the Euler polygon
satisfies $P_h(a) = z$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.7, (2.69) and the
interpolation immediately following it, p. 54; §2.2, (2.10), p. 36)][teschl2012ode] (not read;
unverified). The proof is derived here. -/
theorem eulerPolygon_start (f : ℝ → E n → E n) (a : ℝ) (z : E n) (h : ℝ) :
    eulerPolygon f a z h a = z := by
  simp [eulerPolygon, eulerMeshValue]

/-- **The Euler polygon passes through its mesh values.** For a field $f(t, x)$ on
$\mathbb{R} \times \mathbb{R}^n$, initial data $(a, z)$, a step size $h > 0$ and a natural number
$j$, the Euler polygon at the mesh point $t_j = a + jh$ is the mesh value $y_j$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.7, (2.69) and the
interpolation immediately following it, p. 54; §2.2, (2.10), p. 36)][teschl2012ode] (not read;
unverified). The proof is derived here. -/
theorem eulerPolygon_mesh (f : ℝ → E n → E n) (a : ℝ) (z : E n) {h : ℝ} (hh : 0 < h) (j : ℕ) :
    eulerPolygon f a z h (a + j * h) = eulerMeshValue f a z h j := by
  have hj : ⌊(a + j * h - a) / h⌋₊ = j := by
    rw [show (a + j * h - a) / h = j by field_simp; ring, Nat.floor_natCast]
  unfold eulerPolygon
  rw [hj]
  simp

/-- **Straight segments of the Euler polygon.** For a field $f(t, x)$ on
$\mathbb{R} \times \mathbb{R}^n$, initial data $(a, z)$, a step size $h > 0$, a natural number $j$
and $0 \le u \le h$, the Euler polygon satisfies
$P_h(t_j + u) = P_h(t_j) + u f(t_j, P_h(t_j))$ with $t_j = a + jh$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.7, (2.69) and the
interpolation immediately following it, p. 54; §2.2, (2.10), p. 36)][teschl2012ode] (not read;
unverified). The proof is derived here. -/
theorem eulerPolygon_segment (f : ℝ → E n → E n) (a : ℝ) (z : E n) {h : ℝ} (hh : 0 < h) (j : ℕ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ h) :
    eulerPolygon f a z h (a + j * h + u) =
      eulerPolygon f a z h (a + j * h) + u • f (a + j * h) (eulerPolygon f a z h (a + j * h)) := by
  rw [eulerPolygon_mesh f a z hh j]
  rcases hu.lt_or_eq with hlt | heq
  · have hj : ⌊(a + j * h + u - a) / h⌋₊ = j := by
      have hq : (a + j * h + u - a) / h = j + u / h := by field_simp; ring
      rw [hq, Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg j) (div_nonneg hu0 hh.le))]
      have h1 : 0 ≤ u / h := div_nonneg hu0 hh.le
      have h2 : u / h < 1 := (div_lt_one hh).2 hlt
      constructor <;> linarith
    unfold eulerPolygon
    rw [hj]
    congr 2
    ring
  · rw [heq, show a + j * h + h = a + ((j + 1 : ℕ) : ℝ) * h by push_cast; ring,
      eulerPolygon_mesh f a z hh (j + 1)]
    simp [eulerMeshValue]

end MathlibExt.Analysis.ODE.EulerPolygon
