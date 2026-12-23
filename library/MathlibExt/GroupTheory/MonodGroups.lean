/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Finset.Basic

import Mathlib.NumberTheory.Real.GoldenRatio
import MathlibExt.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph

/-!
# Monod's groups of piecewise projective homeomorphisms

For every subring `A` of `ℝ`, the orientation-preserving homeomorphisms of the real projective line
that are projectively piecewise over `A` form a group `G(A)`, and the strictly increasing
homeomorphisms of `ℝ` that are real-piecewise over `A` and compatible at infinity form a group
`H(A)`. Restriction to `ℝ` is an isomorphism from the stabilizer of infinity in `G(A)` onto `H(A)`.

## Main definitions

* `ProjectivelyPiecewise`: the projectively piecewise homeomorphisms of the real projective line.
* `RealPiecewise`, `CompatibleAtInfinity`: the conditions on the homeomorphisms of the real line.
* `MonodGroups`: the groups `G(A)` and `H(A)` and the restriction isomorphisms, as a structure.
* `monodGroups`: the construction of these groups and isomorphisms.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MonodGroupsWanted

noncomputable section

/-- **The real projective line.** The projectivization $\mathbb{P}^1(\mathbb{R})$ of $\mathbb{R}^2$,
whose points are the lines through the origin, written $[x : y]$ for $(x, y) \ne (0, 0)$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
abbrev RealProjectiveLine := Projectivization ℝ (Fin 2 → ℝ)

/-- **Finite points of the real projective line.** For $t \in \mathbb{R}$, the point $[t : 1]$, the
class of the nonzero vector $(t, 1)$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def finitePoint (t : ℝ) : RealProjectiveLine :=
  Projectivization.mk ℝ ![t, 1] (by
    intro h
    have := congrFun h 1
    simp at this)

/-- **The point at infinity of the real projective line.** The point $\infty = [1 : 0]$, the class
of the nonzero vector $(1, 0)$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def infinity : RealProjectiveLine :=
  Projectivization.mk ℝ ![1, 0] (by
    intro h
    have := congrFun h 0
    simp at this)

/-- **Projective action of SL₂(A) on the real projective line.**


For a subring $A$ of $\mathbb{R}$, a matrix $m \in \mathrm{SL}_2(A)$ and a point $p$ of the real
projective line $\mathbb{P}^1(\mathbb{R})$, the image of $p$ under $m$ with its entries read in
$\mathbb{R}$: the class of $m$ in $\mathrm{PSL}_2(\mathbb{R})$ acts on homogeneous coordinates by
$[v] \mapsto [mv]$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def projectiveMap (A : Subring ℝ) (m : Matrix.SpecialLinearGroup (Fin 2) A)
    (p : RealProjectiveLine) : RealProjectiveLine :=
  (Matrix.SpecialLinearGroup.map A.subtype m :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p

/-- **Hyperbolic fixed points of PSL₂(A) on the real projective line.**


For a subring $A$ of $\mathbb{R}$, the set of points $p$ of the real projective line with
$m \cdot p = p$ for some $m \in \mathrm{SL}_2(A)$ whose trace, read in $\mathbb{R}$, satisfies
$2 < |m_{00} + m_{11}|$, where $m \cdot p$ is the projective action of $m$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def hyperbolicFixedPoints (A : Subring ℝ) : Set RealProjectiveLine :=
  {p | ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
    2 < |(m 0 0 : ℝ) + (m 1 1 : ℝ)| ∧ projectiveMap A m p = p}

/-- **Determinant of two plane vectors.** For $v, w \in \mathbb{R}^2$, the determinant
$\det(v, w) = v_0 w_1 - v_1 w_0$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def detPair (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- **Positive cyclic order on the real projective line.**


For points $x, y, z$ of the real projective line with chosen representatives
$\hat x, \hat y, \hat z \in \mathbb{R}^2 \setminus \{0\}$, the triple $(x, y, z)$ is positively
ordered when $0 < \det(\hat x, \hat y)\,\det(\hat y, \hat z)\,\det(\hat z, \hat x)$, where
$\det(v, w) = v_0 w_1 - v_1 w_0$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def PositivelyOrdered (x y z : RealProjectiveLine) : Prop :=
  0 < detPair x.rep y.rep * detPair y.rep z.rep * detPair z.rep x.rep

/-- **Orientation-preserving homeomorphisms of the real projective line.** A homeomorphism $g$ of
the real projective line preserves orientation when, for all points $x, y, z$, if $(x, y, z)$ is
positively ordered then so is $(g(x), g(y), g(z))$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def PreservesOrientation (g : RealProjectiveLine ≃ₜ RealProjectiveLine) : Prop :=
  ∀ x y z, PositivelyOrdered x y z → PositivelyOrdered (g x) (g y) (g z)

/-- **Closed arcs of the real projective line.** For points $a, b$ of the real projective line, the
set of the points $x$ with $x = a$, $x = b$ or $(a, x, b)$ positively ordered.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def closedArc (a b : RealProjectiveLine) : Set RealProjectiveLine :=
  {x | x = a ∨ x = b ∨ PositivelyOrdered a x b}

/-- **Projectively piecewise homeomorphisms of the real projective line.**


For a subring $A$ of $\mathbb{R}$, a homeomorphism $g$ of the real projective line is projectively
piecewise over $A$ when either $g(x) = m \cdot x$ for every $x$, for some $m \in \mathrm{SL}_2(A)$,
or there are $n$ and points $a_i \ne b_i$ for $i < n$, all hyperbolic fixed points of $A$, such
that: the closed arcs consisting of $a_i$, $b_i$ and the points $x$ with $(a_i, x, b_i)$ positively
ordered cover the line; no point $x$ has both $(a_i, x, b_i)$ and $(a_j, x, b_j)$ positively ordered
for $i \ne j$; and on each closed arc $g$ agrees with $x \mapsto m \cdot x$ for some
$m \in \mathrm{SL}_2(A)$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def ProjectivelyPiecewise (A : Subring ℝ)
    (g : RealProjectiveLine ≃ₜ RealProjectiveLine) : Prop :=
  (∃ m : Matrix.SpecialLinearGroup (Fin 2) A, ∀ x, g x = projectiveMap A m x) ∨
  ∃ (n : ℕ) (a b : Fin n → RealProjectiveLine),
    (∀ i, a i ≠ b i ∧ a i ∈ hyperbolicFixedPoints A ∧ b i ∈ hyperbolicFixedPoints A) ∧
    (∀ x, ∃ i, x ∈ closedArc (a i) (b i)) ∧
    (∀ i j, i ≠ j → ∀ x,
      ¬ (PositivelyOrdered (a i) x (b i) ∧ PositivelyOrdered (a j) x (b j))) ∧
    (∀ i, ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
      ∀ x ∈ closedArc (a i) (b i), g x = projectiveMap A m x)

/-- **Points in the same piece of the real line cut at a finite set.**


For a finite set $B$ of reals and reals $x, y$, the points $x$ and $y$ lie in the same piece when
$x < b$ if and only if $y < b$, for every $b \in B$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def SameRealPiece (B : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ b ∈ B, (x < b ↔ y < b)

/-- **Piecewise projective homeomorphisms of the real line.**


For a subring $A$ of $\mathbb{R}$, a homeomorphism $h$ of $\mathbb{R}$ is real-piecewise over $A$
when there is a finite set $B$ of reals such that $[b : 1]$ is a hyperbolic fixed point of $A$ for
every $b \in B$, and for every $x \notin B$ there is $m \in \mathrm{SL}_2(A)$ with
$[h(y) : 1] = m \cdot [y : 1]$ for every $y \notin B$ in the same piece as $x$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def RealPiecewise (A : Subring ℝ) (h : ℝ ≃ₜ ℝ) : Prop :=
  ∃ B : Finset ℝ,
    (∀ b ∈ B, finitePoint b ∈ hyperbolicFixedPoints A) ∧
    ∀ x, x ∉ B → ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
      ∀ y, y ∉ B → SameRealPiece B x y →
        finitePoint (h y) = projectiveMap A m (finitePoint y)

/-- **Compatibility at infinity of a real-line homeomorphism.**


For a subring $A$ of $\mathbb{R}$, a homeomorphism $h$ of $\mathbb{R}$ is compatible at infinity
when, if $[1 : 0]$ is not a hyperbolic fixed point of $A$, there are $m \in \mathrm{SL}_2(A)$
and $R > 0$ with $[h(t) : 1] = m \cdot [t : 1]$ for every real $t$ with $R < |t|$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def CompatibleAtInfinity (A : Subring ℝ) (h : ℝ ≃ₜ ℝ) : Prop :=
  infinity ∉ hyperbolicFixedPoints A →
    ∃ (m : Matrix.SpecialLinearGroup (Fin 2) A) (R : ℝ), 0 < R ∧
      ∀ t, R < |t| → finitePoint (h t) = projectiveMap A m (finitePoint t)

/-- **Stabilizer of infinity in a group of homeomorphisms.**


For a subgroup $G$ of the homeomorphisms of the real projective line, the subgroup of the elements
$g \in G$ with $g([1 : 0]) = [1 : 0]$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def infinityStabilizer (G : Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine)) :
    Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine) :=
  G ⊓ MulAction.stabilizer (RealProjectiveLine ≃ₜ RealProjectiveLine) infinity

/-- **Monod's groups as a bundle.**


For each subring $A$ of $\mathbb{R}$, a subgroup $G(A)$ of the homeomorphisms of the real projective
line, a subgroup $H(A)$ of the homeomorphisms of $\mathbb{R}$, and a group isomorphism $\rho_A$ from
the stabilizer of $[1 : 0]$ in $G(A)$ onto $H(A)$, such that: $g \in G(A)$ exactly when $g$
preserves orientation (for all $x, y, z$, if $(x, y, z)$ is positively ordered then so is
$(g(x), g(y), g(z))$) and $g$ is projectively piecewise over $A$; $h \in H(A)$ exactly when $h$ is
strictly increasing, real-piecewise over $A$ and compatible at infinity;
$[\rho_A(g)(t) : 1] = g([t : 1])$ for every $g$ and every real $t$; and $h \in H(\mathbb{R})$
exactly when $h$ is strictly increasing and real-piecewise over $\mathbb{R}$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
structure MonodGroups where
  G : Subring ℝ → Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine)
  mem_G : ∀ (A : Subring ℝ) (g : RealProjectiveLine ≃ₜ RealProjectiveLine),
    g ∈ G A ↔ PreservesOrientation g ∧ ProjectivelyPiecewise A g
  H : Subring ℝ → Subgroup (ℝ ≃ₜ ℝ)
  mem_H : ∀ (A : Subring ℝ) (h : ℝ ≃ₜ ℝ),
    h ∈ H A ↔ StrictMono h ∧ RealPiecewise A h ∧ CompatibleAtInfinity A h
  restriction : ∀ A : Subring ℝ, infinityStabilizer (G A) ≃* H A
  restriction_apply : ∀ (A : Subring ℝ) (g : infinityStabilizer (G A)) (t : ℝ),
    finitePoint ((restriction A g : ℝ ≃ₜ ℝ) t) =
      (g : RealProjectiveLine ≃ₜ RealProjectiveLine) (finitePoint t)
  mem_ambient : ∀ h : ℝ ≃ₜ ℝ,
    h ∈ H ⊤ ↔ StrictMono h ∧ RealPiecewise ⊤ h

/-- **The ambient group of Monod's groups.** For a bundle of Monod's groups, its group
$H(\mathbb{R})$, which by the bundle's conditions consists exactly of the strictly increasing
homeomorphisms of $\mathbb{R}$ that are real-piecewise over $\mathbb{R}$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
abbrev ambientH (groups : MonodGroups) : Subgroup (ℝ ≃ₜ ℝ) := groups.H ⊤

/-! ### Homogeneous coordinates and the cyclic order -/

open Filter Set Topology

private theorem sq_add_sq_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    exact hv (funext (Fin.forall_fin_two.2 h))
  rcases h with h | h <;> positivity

/-- Two nonzero vectors span the same line exactly when their determinant vanishes. -/
private theorem mk_eq_mk_iff_detPair {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk ℝ v hv = Projectivization.mk ℝ w hw ↔ detPair v w = 0 := by
  rw [Projectivization.mk_eq_mk_iff', detPair]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    refine ⟨(v 0 * w 0 + v 1 * w 1) / (w 0 ^ 2 + w 1 ^ 2), funext (Fin.forall_fin_two.2 ?_)⟩
    simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (sq_add_sq_pos hw).ne']
    exact ⟨by linear_combination -w 1 * h, by linear_combination w 0 * h⟩

/-- The cyclic order can be read off any homogeneous coordinates. -/
private theorem positivelyOrdered_mk {u v w : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    PositivelyOrdered (.mk ℝ u hu) (.mk ℝ v hv) (.mk ℝ w hw) ↔
      0 < detPair u v * detPair v w * detPair w u := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ w hw
  have h : detPair (a • u) (b • v) * detPair (b • v) (c • w) * detPair (c • w) (a • u) =
      ((a : ℝ) * b * c) ^ 2 * (detPair u v * detPair v w * detPair w u) := by
    simp only [detPair, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  have habc : (a : ℝ) * b * c ≠ 0 := by simp
  rw [PositivelyOrdered, ← ha, ← hb, ← hc, h]
  exact mul_pos_iff_of_pos_left (by positivity)

variable {x y z a : RealProjectiveLine}

private theorem detPair_rep_eq_zero_iff : detPair x.rep y.rep = 0 ↔ x = y := by
  conv_rhs => rw [← x.mk_rep, ← y.mk_rep]
  exact (mk_eq_mk_iff_detPair x.rep_ne_zero y.rep_ne_zero).symm

private theorem PositivelyOrdered.rotate (h : PositivelyOrdered x y z) :
    PositivelyOrdered y z x := by
  unfold PositivelyOrdered at *
  linarith

private theorem PositivelyOrdered.not_swap (h : PositivelyOrdered x y z) :
    ¬ PositivelyOrdered x z y := by
  unfold PositivelyOrdered detPair at *
  linarith

private theorem PositivelyOrdered.ne (h : PositivelyOrdered x y z) : x ≠ y := by
  rintro rfl
  rw [PositivelyOrdered, detPair_rep_eq_zero_iff.2 rfl, zero_mul, zero_mul] at h
  exact h.false

private theorem positivelyOrdered_or_swap (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    PositivelyOrdered x y z ∨ PositivelyOrdered x z y := by
  have h : detPair x.rep y.rep * detPair y.rep z.rep * detPair z.rep x.rep ≠ 0 := by
    simp [detPair_rep_eq_zero_iff, hxy, hyz, hzx]
  refine h.lt_or_gt.symm.imp id fun h ↦ ?_
  unfold PositivelyOrdered detPair at *
  linarith

/-- The real line parametrises the points other than `a` of the projective line, so that `s < t`
exactly when `a`, `c s` and `c t` are positively ordered. -/
private theorem exists_chart (a : RealProjectiveLine) :
    ∃ c : ℝ → RealProjectiveLine, Continuous c ∧ (∀ x, x ≠ a → ∃ t, c t = x) ∧
      ∀ s t, PositivelyOrdered a (c s) (c t) ↔ s < t := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, ∃ hu : u ≠ 0, .mk ℝ u hu = a := ⟨a.rep, a.rep_ne_zero, a.mk_rep⟩
  have hn := sq_add_sq_pos hu
  let w (t : ℝ) : Fin 2 → ℝ := ![t * u 0 - u 1, t * u 1 + u 0]
  have hdet (t : ℝ) : detPair u (w t) = u 0 ^ 2 + u 1 ^ 2 := by
    simp only [detPair, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hw (t : ℝ) : w t ≠ 0 := fun h ↦ by simp [← hdet t, h, detPair] at hn
  refine ⟨fun t ↦ .mk ℝ (w t) (hw t), Projectivization.continuous_mk (by fun_prop) _,
    fun x hx ↦ ?_, fun s t ↦ ?_⟩
  · induction x using Projectivization.ind with | h v hv =>
    have ht := div_mul_cancel₀ (u 0 * v 0 + u 1 * v 1)
      (fun h ↦ hx ((mk_eq_mk_iff_detPair hu hv).2 h).symm)
    refine ⟨(u 0 * v 0 + u 1 * v 1) / detPair u v, (mk_eq_mk_iff_detPair _ hv).2 ?_⟩
    generalize (u 0 * v 0 + u 1 * v 1) / detPair u v = t at ht
    simp only [detPair, w, Matrix.cons_val_zero, Matrix.cons_val_one] at ht ⊢
    linear_combination ht
  · have h : (u 0 ^ 2 + u 1 ^ 2) * detPair (w s) (w t) * detPair (w t) u =
        (u 0 ^ 2 + u 1 ^ 2) ^ 3 * (t - s) := by
      simp only [detPair, w, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [positivelyOrdered_mk, hdet, h, mul_pos_iff_of_pos_left (by positivity), sub_pos]

private theorem PositivelyOrdered.trans (h₁ : PositivelyOrdered a x y)
    (h₂ : PositivelyOrdered a y z) : PositivelyOrdered a x z := by
  obtain ⟨c, -, hc, hlt⟩ := exists_chart a
  obtain ⟨r, rfl⟩ := hc x h₁.ne.symm
  obtain ⟨s, rfl⟩ := hc y h₂.ne.symm
  obtain ⟨t, rfl⟩ := hc z h₂.rotate.rotate.ne
  rw [hlt] at *
  exact h₁.trans h₂

/-- Among finitely many points other than `a`, one comes first after `a` in the cyclic order, and
one comes last. -/
private theorem exists_first_and_last (a : RealProjectiveLine) {S : Finset RealProjectiveLine}
    (hS : S.Nonempty) (ha : a ∉ S) :
    (∃ b ∈ S, ∀ x ∈ S, x ≠ b → PositivelyOrdered a b x) ∧
      ∃ b ∈ S, ∀ x ∈ S, x ≠ b → PositivelyOrdered a x b := by
  obtain ⟨c, -, hsurj, hlt⟩ := exists_chart a
  choose! τ hτ using hsurj
  have key {x y} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (h : τ x ≤ τ y) :
      PositivelyOrdered a x y := by
    have hx := hτ x (ne_of_mem_of_not_mem hx ha)
    have hy := hτ y (ne_of_mem_of_not_mem hy ha)
    rw [← hx, ← hy, hlt]
    exact h.lt_of_ne fun h ↦ hxy (by rw [← hx, ← hy, h])
  obtain ⟨b, hb, hmin⟩ := S.exists_min_image τ hS
  obtain ⟨b', hb', hmax⟩ := S.exists_max_image τ hS
  exact ⟨⟨b, hb, fun x hx h ↦ key hb hx h.symm (hmin x hx)⟩,
    b', hb', fun x hx h ↦ key hx hb' h (hmax x hx)⟩

/-! ### Arcs -/

private theorem isOpen_openArc (a b : RealProjectiveLine) :
    IsOpen {x | PositivelyOrdered a x b} := by
  rw [← (Projectivization.isQuotientMap_mk' (K := ℝ) (V := Fin 2 → ℝ)).isOpen_preimage]
  have h : Projectivization.mk' ℝ ⁻¹' {x | PositivelyOrdered a x b} =
      {w | 0 < detPair a.rep w.1 * detPair w.1 b.rep * detPair b.rep a.rep} := by
    ext w
    have := positivelyOrdered_mk a.rep_ne_zero w.2 b.rep_ne_zero
    rwa [a.mk_rep, b.mk_rep] at this
  have hc : Continuous fun w : Fin 2 → ℝ ↦
      detPair a.rep w * detPair w b.rep * detPair b.rep a.rep := by
    unfold detPair
    fun_prop
  rw [h]
  exact isOpen_lt continuous_const (hc.comp continuous_subtype_val)

private theorem isPreconnected_openArc {a b : RealProjectiveLine} (hab : a ≠ b) :
    IsPreconnected {x | PositivelyOrdered a x b} := by
  obtain ⟨c, hc, hsurj, hlt⟩ := exists_chart a
  obtain ⟨t, rfl⟩ := hsurj b hab.symm
  have h : {x | PositivelyOrdered a x (c t)} = c '' Iio t := by
    ext x
    refine ⟨fun hx ↦ ?_, fun ⟨s, hs, hx⟩ ↦ hx ▸ (hlt s t).2 hs⟩
    obtain ⟨s, rfl⟩ := hsurj x hx.ne.symm
    exact ⟨s, (hlt s t).1 hx, rfl⟩
  exact h ▸ isPreconnected_Iio.image c hc.continuousOn

private theorem closedArc_subset_closure {a b : RealProjectiveLine} (hab : a ≠ b) :
    closedArc a b ⊆ closure {x | PositivelyOrdered a x b} := by
  rintro x (rfl | rfl | hx)
  · obtain ⟨c, hc, hsurj, hlt⟩ := exists_chart b
    obtain ⟨t, rfl⟩ := hsurj x hab
    exact map_mem_closure hc (by simp : t ∈ closure (Ioi t)) fun s hs ↦ ((hlt t s).2 hs).rotate
  · obtain ⟨c, hc, hsurj, hlt⟩ := exists_chart a
    obtain ⟨t, rfl⟩ := hsurj x hab.symm
    exact map_mem_closure hc (by simp : t ∈ closure (Iio t)) fun s hs ↦ (hlt s t).2 hs
  · exact subset_closure hx

/-! ### Finite points and the point at infinity -/

private theorem homeomorphProjectivization_coe (t : ℝ) :
    OnePoint.homeomorphProjectivization ℝ t = finitePoint t :=
  rfl

private theorem homeomorphProjectivization_infty :
    OnePoint.homeomorphProjectivization ℝ OnePoint.infty = infinity :=
  rfl

private theorem isOpenEmbedding_finitePoint : IsOpenEmbedding finitePoint :=
  (OnePoint.homeomorphProjectivization ℝ).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

private theorem finitePoint_ne_infinity (t : ℝ) : finitePoint t ≠ infinity :=
  (OnePoint.homeomorphProjectivization ℝ).injective.ne (OnePoint.coe_ne_infty t)

private theorem exists_eq_finitePoint (hx : x ≠ infinity) : ∃ t, finitePoint t = x := by
  obtain ⟨p, rfl⟩ := (OnePoint.homeomorphProjectivization ℝ).surjective x
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe t => exact ⟨t, rfl⟩

private theorem eventually_nhds_finitePoint {p : RealProjectiveLine → Prop} {t : ℝ} :
    (∀ᶠ x in 𝓝 (finitePoint t), p x) ↔ ∀ᶠ s in 𝓝 t, p (finitePoint s) := by
  rw [← isOpenEmbedding_finitePoint.map_nhds_eq, eventually_map]

private theorem eventually_nhds_infinity {p : RealProjectiveLine → Prop} :
    (∀ᶠ x in 𝓝 infinity, p x) ↔ (∃ R > 0, ∀ t : ℝ, R < |t| → p (finitePoint t)) ∧ p infinity := by
  rw [← homeomorphProjectivization_infty, ← Homeomorph.map_nhds_eq, eventually_map,
    OnePoint.nhds_infty_eq, eventually_sup, eventually_map, eventually_pure,
    coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    hasBasis_cobounded_norm.eventually_iff]
  refine and_congr_left' ⟨fun ⟨R, _, hR⟩ ↦ ⟨max R 1, by positivity, fun t ht ↦ ?_⟩,
    fun ⟨R, _, hR⟩ ↦ ⟨R + 1, trivial, fun t ht ↦ hR t ((lt_add_one R).trans_le ht)⟩⟩
  exact hR ((le_max_left R 1).trans ht.le)

private theorem positivelyOrdered_finitePoint {r s t : ℝ} :
    PositivelyOrdered (finitePoint r) (finitePoint s) (finitePoint t) ↔
      0 < (r - s) * (s - t) * (t - r) := by
  simp [finitePoint, positivelyOrdered_mk, detPair]

private theorem positivelyOrdered_infinity {s t : ℝ} :
    PositivelyOrdered infinity (finitePoint s) (finitePoint t) ↔ s < t := by
  simp [finitePoint, infinity, positivelyOrdered_mk, detPair]

/-! ### The projective action -/

variable {A : Subring ℝ} {m k : Matrix.SpecialLinearGroup (Fin 2) A}

private theorem projectiveMap_eq_smul (m : Matrix.SpecialLinearGroup (Fin 2) A)
    (x : RealProjectiveLine) :
    projectiveMap A m x = Matrix.SpecialLinearGroup.map A.subtype m • x :=
  rfl

private theorem projectiveMap_one (x : RealProjectiveLine) : projectiveMap A 1 x = x := by
  rw [projectiveMap_eq_smul, map_one, one_smul]

private theorem projectiveMap_mul (m k : Matrix.SpecialLinearGroup (Fin 2) A)
    (x : RealProjectiveLine) :
    projectiveMap A (m * k) x = projectiveMap A m (projectiveMap A k x) := by
  simp only [projectiveMap_eq_smul, map_mul, mul_smul]

private theorem projectiveMap_inv (m : Matrix.SpecialLinearGroup (Fin 2) A)
    (x : RealProjectiveLine) : projectiveMap A m⁻¹ (projectiveMap A m x) = x := by
  rw [← projectiveMap_mul, inv_mul_cancel, projectiveMap_one]

private theorem smul_apply (m : Matrix.SpecialLinearGroup (Fin 2) A) (v : Fin 2 → ℝ) (i : Fin 2) :
    (Matrix.SpecialLinearGroup.map A.subtype m • v) i = (m i 0 : ℝ) * v 0 + m i 1 * v 1 := by
  simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct]

private theorem continuous_projectiveMap (m : Matrix.SpecialLinearGroup (Fin 2) A) :
    Continuous (projectiveMap A m) := by
  refine Projectivization.continuous_map
    (DistribMulAction.toLinearEquiv ℝ _ (Matrix.SpecialLinearGroup.map A.subtype m)).injective
    (continuous_pi fun i ↦ ?_)
  change Continuous fun v : Fin 2 → ℝ ↦ (Matrix.SpecialLinearGroup.map A.subtype m • v) i
  simp only [smul_apply]
  fun_prop

/-- Two projective maps agree at `[v]` exactly when a quadratic form in `v` vanishes. -/
private theorem projectiveMap_mk_eq_iff {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    projectiveMap A m (.mk ℝ v hv) = projectiveMap A k (.mk ℝ v hv) ↔
      ((m 0 0 : ℝ) * k 1 0 - m 1 0 * k 0 0) * v 0 ^ 2 +
        ((m 0 0 : ℝ) * k 1 1 + m 0 1 * k 1 0 - m 1 0 * k 0 1 - m 1 1 * k 0 0) * (v 0 * v 1) +
          ((m 0 1 : ℝ) * k 1 1 - m 1 1 * k 0 1) * v 1 ^ 2 = 0 := by
  rw [projectiveMap_eq_smul, projectiveMap_eq_smul, Projectivization.smul_mk,
    Projectivization.smul_mk, mk_eq_mk_iff_detPair]
  simp only [detPair, smul_apply]
  constructor <;> intro h <;> linear_combination h

/-- Two projective maps that agree near one point agree everywhere. -/
private theorem projectiveMap_eq_of_eventually
    (h : ∀ᶠ y in 𝓝 x, projectiveMap A m y = projectiveMap A k y) :
    projectiveMap A m = projectiveMap A k := by
  let P (t : ℝ) : Prop := projectiveMap A m (finitePoint t) = projectiveMap A k (finitePoint t)
  obtain ⟨t, δ, hδ, h0, h1, h2⟩ : ∃ t δ : ℝ, δ ≠ 0 ∧ P t ∧ P (t + δ) ∧ P (t + 2 * δ) := by
    by_cases hx : x = infinity
    · subst hx
      obtain ⟨⟨R, hR, h⟩, -⟩ := eventually_nhds_infinity.1 h
      refine ⟨R + 1, 1, one_ne_zero, h _ ?_, h _ ?_, h _ ?_⟩ <;> rw [abs_of_pos] <;> linarith
    · obtain ⟨t, rfl⟩ := exists_eq_finitePoint hx
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhds_finitePoint.1 h)
      refine ⟨t, ε / 3, by positivity, h ?_, h ?_, h ?_⟩ <;> rw [Real.dist_eq, abs_lt] <;>
        constructor <;> linarith
  funext x
  induction x using Projectivization.ind with | h v hv =>
  simp only [P, finitePoint, projectiveMap_mk_eq_iff] at h0 h1 h2 ⊢
  generalize (m 0 0 : ℝ) * k 1 0 - m 1 0 * k 0 0 = α at *
  generalize (m 0 0 : ℝ) * k 1 1 + m 0 1 * k 1 0 - m 1 0 * k 0 1 - m 1 1 * k 0 0 = β at *
  generalize (m 0 1 : ℝ) * k 1 1 - m 1 1 * k 0 1 = γ at *
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_pow] at h0 h1 h2
  obtain rfl : α = 0 := by
    have : α * (2 * δ ^ 2) = 0 := by linear_combination h0 - 2 * h1 + h2
    simpa [hδ] using this
  obtain rfl : β = 0 := by
    have : β * δ = 0 := by linear_combination h1 - h0
    simpa [hδ] using this
  obtain rfl : γ = 0 := by linear_combination h0
  ring

/-! ### Hyperbolic fixed points -/

private theorem mk_mem_hyperbolicFixedPoints {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (m : Matrix.SpecialLinearGroup (Fin 2) A) (hm : 2 < |(m 0 0 : ℝ) + m 1 1|)
    (h : -(m 1 0 : ℝ) * v 0 ^ 2 + ((m 0 0 : ℝ) - m 1 1) * (v 0 * v 1) + m 0 1 * v 1 ^ 2 = 0) :
    Projectivization.mk ℝ v hv ∈ hyperbolicFixedPoints A := by
  refine ⟨m, hm, ?_⟩
  conv_rhs => rw [← projectiveMap_one (A := A) (Projectivization.mk ℝ v hv)]
  simpa [projectiveMap_mk_eq_iff] using h

/-- The golden ratio and its conjugate are hyperbolic fixed points of every subring. -/
private theorem nontrivial_hyperbolicFixedPoints (A : Subring ℝ) :
    (hyperbolicFixedPoints A).Nontrivial := by
  have h2 : ((2 : A) : ℝ) = 2 := map_ofNat A.subtype 2
  have h (t : ℝ) (ht : t ^ 2 = t + 1) : finitePoint t ∈ hyperbolicFixedPoints A := by
    refine mk_mem_hyperbolicFixedPoints _ ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two]⟩ ?_ ?_
    · norm_num [h2, abs_of_pos]
    · simp [h2]
      linear_combination -ht
  refine ⟨_, h _ Real.goldenRatio_sq, _, h _ Real.goldenConj_sq, fun hne ↦ ?_⟩
  have := isOpenEmbedding_finitePoint.injective hne
  linarith [Real.goldenRatio_pos, Real.goldenConj_neg]

private theorem infinity_mem_hyperbolicFixedPoints_top :
    infinity ∈ hyperbolicFixedPoints ⊤ := by
  refine mk_mem_hyperbolicFixedPoints _ ⟨!![⟨2, trivial⟩, 0; 0, ⟨1 / 2, trivial⟩], ?_⟩ ?_ ?_
  · ext
    simp [Matrix.det_fin_two]
  · norm_num [abs_of_pos]
  · simp

private theorem projectiveMap_mem_hyperbolicFixedPoints (hx : x ∈ hyperbolicFixedPoints A)
    (m : Matrix.SpecialLinearGroup (Fin 2) A) :
    projectiveMap A m x ∈ hyperbolicFixedPoints A := by
  obtain ⟨k, hk, hkx⟩ := hx
  refine ⟨m * k * m⁻¹, ?_, ?_⟩
  · have h : (m * k * m⁻¹) 0 0 + (m * k * m⁻¹) 1 1 = k 0 0 + k 1 1 := by
      rw [← Matrix.trace_fin_two, ← Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel,
        one_mul]
    rwa [← Subring.coe_add, h, Subring.coe_add]
  · rw [projectiveMap_mul, projectiveMap_inv, projectiveMap_mul, hkx]

/-! ### Homeomorphisms that are locally projective away from a finite set -/

/-- Near `x`, the map `g` is the projective action of one element of `SL₂(A)`. -/
private def LocallyProjectiveAt (A : Subring ℝ) (g : RealProjectiveLine → RealProjectiveLine)
    (x : RealProjectiveLine) : Prop :=
  ∃ m : Matrix.SpecialLinearGroup (Fin 2) A, ∀ᶠ y in 𝓝 x, g y = projectiveMap A m y

/-- A map that is locally projective on a connected set is projective on it. -/
private theorem exists_eqOn_of_isPreconnected {g : RealProjectiveLine → RealProjectiveLine}
    {J : Set RealProjectiveLine} (hJ : IsPreconnected J)
    (h : ∀ x ∈ J, LocallyProjectiveAt A g x) :
    ∃ m : Matrix.SpecialLinearGroup (Fin 2) A, EqOn g (projectiveMap A m) J := by
  obtain rfl | ⟨x₀, hx₀⟩ := J.eq_empty_or_nonempty
  · exact ⟨1, eqOn_empty _ _⟩
  choose! m hm using h
  refine ⟨m x₀, fun x hx ↦ ?_⟩
  have key : projectiveMap A (m x₀) = projectiveMap A (m x) := by
    refine hJ.induction₂ (fun y z ↦ projectiveMap A (m y) = projectiveMap A (m z)) (fun y hy ↦ ?_)
      (fun _ _ _ _ _ _ ↦ Eq.trans) (fun _ _ _ _ ↦ Eq.symm) hx₀ hx
    filter_upwards [nhdsWithin_le_nhds (hm y hy).eventually_nhds, self_mem_nhdsWithin]
      with z hz hzJ
    refine projectiveMap_eq_of_eventually (x := z) ?_
    filter_upwards [hz, hm z hzJ] with w h₁ h₂
    exact h₁.symm.trans h₂
  rw [key]
  exact (hm x hx).self_of_nhds

variable {g g' : RealProjectiveLine ≃ₜ RealProjectiveLine}

/-- A projectively piecewise homeomorphism is locally projective away from finitely many hyperbolic
fixed points. -/
private theorem ProjectivelyPiecewise.exists_finite (hg : ProjectivelyPiecewise A g) :
    ∃ F : Set RealProjectiveLine, F.Finite ∧ F ⊆ hyperbolicFixedPoints A ∧
      ∀ x ∉ F, LocallyProjectiveAt A g x := by
  rcases hg with ⟨m, hm⟩ | ⟨n, a, b, hab, hcov, -, hm⟩
  · exact ⟨∅, finite_empty, empty_subset _, fun x _ ↦ ⟨m, .of_forall hm⟩⟩
  refine ⟨range a ∪ range b, (finite_range a).union (finite_range b), ?_, fun x hx ↦ ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(hab i).2.1, (hab i).2.2]
  · obtain ⟨i, rfl | rfl | hi⟩ := hcov x
    · exact absurd (.inl ⟨i, rfl⟩) hx
    · exact absurd (.inr ⟨i, rfl⟩) hx
    · refine (hm i).imp fun m hm ↦ ?_
      filter_upwards [(isOpen_openArc _ _).mem_nhds hi] with y hy
      exact hm y (.inr (.inr hy))

/-- A homeomorphism that is locally projective away from finitely many hyperbolic fixed points is
projectively piecewise. -/
private theorem ProjectivelyPiecewise.of_finite {F : Set RealProjectiveLine} (hF : F.Finite)
    (hFA : F ⊆ hyperbolicFixedPoints A) (hloc : ∀ x ∉ F, LocallyProjectiveAt A g x) :
    ProjectivelyPiecewise A g := by
  classical
  obtain ⟨p, hp, q, hq, hpq⟩ := nontrivial_hyperbolicFixedPoints A
  obtain ⟨S, hSA, hS, hnt⟩ : ∃ S : Finset RealProjectiveLine,
      (∀ x ∈ S, x ∈ hyperbolicFixedPoints A) ∧ (∀ x ∉ S, LocallyProjectiveAt A g x) ∧
        S.Nontrivial := by
    refine ⟨hF.toFinset ∪ {p, q}, ?_, fun x hx ↦ hloc x ?_, p, by simp, q, by simp, hpq⟩
    · simp only [Finset.mem_union, Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      rintro x (hx | rfl | rfl)
      exacts [hFA hx, hp, hq]
    · simp_all
  -- `next a` is the point of `S` that follows `a` in the cyclic order.
  have hnext (a) (ha : a ∈ S) :
      ∃ b ∈ S, b ≠ a ∧ ∀ c ∈ S, c ≠ a → c ≠ b → PositivelyOrdered a b c := by
    obtain ⟨b, hb, hfirst⟩ :=
      (exists_first_and_last a (hnt.erase_nonempty (a := a)) (S.notMem_erase a)).1
    rw [Finset.mem_erase] at hb
    exact ⟨b, hb.2, hb.1, fun c hc hca hcb ↦ hfirst c (Finset.mem_erase.2 ⟨hca, hc⟩) hcb⟩
  choose! next hmem hne hnext using hnext
  have harc {a a' x} (ha : a ∈ S) (ha' : a' ∈ S) (hne : a' ≠ a)
      (hx : PositivelyOrdered a x (next a)) : PositivelyOrdered a x a' := by
    by_cases h : a' = next a
    · exact h ▸ hx
    · exact hx.trans (hnext a ha a' ha' hne h)
  let e := S.equivFin.symm
  refine .inr ⟨S.card, fun i ↦ e i, fun i ↦ next (e i), fun i ↦ ⟨(hne _ (e i).2).symm,
    hSA _ (e i).2, hSA _ (hmem _ (e i).2)⟩, fun x ↦ ?_, fun i j hij x ⟨hi, hj⟩ ↦ ?_, fun i ↦ ?_⟩
  · by_cases hx : x ∈ S
    · exact ⟨e.symm ⟨x, hx⟩, .inl (by simp)⟩
    · obtain ⟨a, ha, hlast⟩ := (exists_first_and_last x hnt.nonempty hx).2
      refine ⟨e.symm ⟨a, ha⟩, .inr (.inr ?_)⟩
      simpa using (hlast _ (hmem a ha) (hne a ha)).rotate.rotate
  · have hij : (e i : RealProjectiveLine) ≠ e j := fun h ↦ hij (e.injective (Subtype.ext h))
    exact (harc (e i).2 (e j).2 hij.symm hi).not_swap
      (harc (e j).2 (e i).2 hij hj).rotate.rotate
  · have hab := (hne _ (e i).2).symm
    obtain ⟨m, hm⟩ := exists_eqOn_of_isPreconnected (isPreconnected_openArc hab)
      fun x hx ↦ hS x fun hxS ↦ (harc (e i).2 hxS hx.ne.symm hx).rotate.ne rfl
    exact ⟨m, fun x hx ↦ closure_minimal hm
      (isClosed_eq g.continuous (continuous_projectiveMap m)) (closedArc_subset_closure hab hx)⟩

/-! ### The groups on the projective line -/

/-- A projectively piecewise homeomorphism preserves and reflects hyperbolic fixed points. -/
private theorem ProjectivelyPiecewise.apply_mem_iff (hg : ProjectivelyPiecewise A g) :
    g x ∈ hyperbolicFixedPoints A ↔ x ∈ hyperbolicFixedPoints A := by
  obtain ⟨m, hm⟩ : ∃ m : Matrix.SpecialLinearGroup (Fin 2) A, g x = projectiveMap A m x := by
    rcases hg with ⟨m, hm⟩ | ⟨n, a, b, -, hcov, -, hm⟩
    · exact ⟨m, hm x⟩
    · obtain ⟨i, hi⟩ := hcov x
      exact (hm i).imp fun m hm ↦ hm x hi
  rw [hm]
  refine ⟨fun h ↦ ?_, fun h ↦ projectiveMap_mem_hyperbolicFixedPoints h m⟩
  simpa only [projectiveMap_inv] using projectiveMap_mem_hyperbolicFixedPoints h m⁻¹

private theorem ProjectivelyPiecewise.mul (hg : ProjectivelyPiecewise A g)
    (hg' : ProjectivelyPiecewise A g') : ProjectivelyPiecewise A (g * g') := by
  obtain ⟨F, hF, hFA, hloc⟩ := hg.exists_finite
  obtain ⟨F', hF', hFA', hloc'⟩ := hg'.exists_finite
  refine .of_finite (hF'.union (hF.preimage g'.injective.injOn)) ?_ fun x hx ↦ ?_
  · rintro x (hx | hx)
    exacts [hFA' hx, hg'.apply_mem_iff.1 (hFA hx)]
  · rw [mem_union, not_or] at hx
    obtain ⟨m, hm⟩ := hloc (g' x) hx.2
    obtain ⟨m', hm'⟩ := hloc' x hx.1
    refine ⟨m * m', ?_⟩
    filter_upwards [hm', g'.continuous.continuousAt.eventually hm] with y hy' hy
    rw [Homeomorph.mul_apply, hy, hy', projectiveMap_mul]

private theorem ProjectivelyPiecewise.inv (hg : ProjectivelyPiecewise A g) :
    ProjectivelyPiecewise A g⁻¹ := by
  obtain ⟨F, hF, hFA, hloc⟩ := hg.exists_finite
  refine .of_finite (hF.preimage g⁻¹.injective.injOn) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · simpa using hg.apply_mem_iff.2 (hFA hx)
  · obtain ⟨m, hm⟩ := hloc (g⁻¹ x) hx
    refine ⟨m⁻¹, ?_⟩
    filter_upwards [g⁻¹.continuous.continuousAt.eventually hm] with y hy
    rw [← projectiveMap_inv m (g⁻¹ y), ← hy]
    simp

private theorem PreservesOrientation.inv (hg : PreservesOrientation g) :
    PreservesOrientation g⁻¹ := by
  intro x y z hxyz
  have hne {a b} (hab : a ≠ b) : g⁻¹ a ≠ g⁻¹ b := g⁻¹.injective.ne hab
  refine (positivelyOrdered_or_swap (hne hxyz.ne) (hne hxyz.rotate.ne)
    (hne hxyz.rotate.rotate.ne)).resolve_right fun h ↦ hxyz.not_swap ?_
  simpa using hg _ _ _ h

/-- Monod's group `G(A)`. -/
private def projectiveLineGroup (A : Subring ℝ) :
    Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine) where
  carrier := {g | PreservesOrientation g ∧ ProjectivelyPiecewise A g}
  mul_mem' hg hg' := ⟨fun x y z h ↦ hg.1 _ _ _ (hg'.1 x y z h), hg.2.mul hg'.2⟩
  one_mem' := ⟨fun _ _ _ h ↦ h, .inl ⟨1, fun x ↦ (projectiveMap_one x).symm⟩⟩
  inv_mem' hg := ⟨hg.1.inv, hg.2.inv⟩

/-! ### Homeomorphisms of the real line -/

private theorem homeomorph_ext (hinf : g infinity = g' infinity)
    (hfin : ∀ t, g (finitePoint t) = g' (finitePoint t)) : g = g' := by
  ext x : 1
  by_cases hx : x = infinity
  · rw [hx, hinf]
  · obtain ⟨t, rfl⟩ := exists_eq_finitePoint hx
    exact hfin t

variable {f : ℝ ≃ₜ ℝ}

/-- The extension of homeomorphisms of the real line to the projective line, fixing infinity. -/
private def extend : (ℝ ≃ₜ ℝ) →* (RealProjectiveLine ≃ₜ RealProjectiveLine) where
  toFun f := (OnePoint.homeomorphProjectivization ℝ).symm.trans
    (f.onePointCongr.trans (OnePoint.homeomorphProjectivization ℝ))
  map_one' := Homeomorph.ext fun x ↦ by
    change OnePoint.homeomorphProjectivization ℝ (OnePoint.map id _) = x
    rw [OnePoint.map_id]
    exact Homeomorph.apply_symm_apply _ x
  map_mul' f f' := Homeomorph.ext fun x ↦ by
    simp only [Homeomorph.mul_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Homeomorph.onePointCongr_apply]
    exact congrArg _ (congrFun (OnePoint.map_comp f f') _)

private theorem extend_apply (f : ℝ ≃ₜ ℝ) (p : OnePoint ℝ) :
    extend f (OnePoint.homeomorphProjectivization ℝ p) =
      OnePoint.homeomorphProjectivization ℝ (p.map f) :=
  congrArg (fun q ↦ OnePoint.homeomorphProjectivization ℝ (OnePoint.map f q))
    (Homeomorph.symm_apply_apply _ p)

private theorem extend_finitePoint (f : ℝ ≃ₜ ℝ) (t : ℝ) :
    extend f (finitePoint t) = finitePoint (f t) :=
  extend_apply f t

private theorem extend_infinity (f : ℝ ≃ₜ ℝ) : extend f infinity = infinity :=
  extend_apply f .infty

private theorem extend_injective : Function.Injective extend := by
  intro f f' h
  ext t
  apply isOpenEmbedding_finitePoint.injective
  rw [← extend_finitePoint, ← extend_finitePoint, h]

private theorem exists_extend_eq (hg : g infinity = infinity) : ∃ f, extend f = g := by
  have hr (x : RealProjectiveLine) : x ∈ range finitePoint ↔ x ≠ infinity :=
    ⟨fun ⟨t, ht⟩ ↦ ht ▸ finitePoint_ne_infinity t, exists_eq_finitePoint⟩
  have hgr (x : RealProjectiveLine) : x ∈ range finitePoint ↔ g x ∈ range finitePoint := by
    rw [hr, hr, ne_eq, ne_eq, ← g.injective.eq_iff (b := infinity), hg]
  let e := isOpenEmbedding_finitePoint.isEmbedding.toHomeomorph
  let f : ℝ ≃ₜ ℝ := e.trans ((g.subtype hgr).trans e.symm)
  refine ⟨f, homeomorph_ext ((extend_infinity f).trans hg.symm) fun t ↦ ?_⟩
  have key : (e (f t) : RealProjectiveLine) = g (e t) := by simp [f]
  exact (extend_finitePoint f t).trans key

private theorem range_extend :
    extend.range = MulAction.stabilizer (RealProjectiveLine ≃ₜ RealProjectiveLine) infinity := by
  ext g
  exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ extend_infinity f, exists_extend_eq⟩

private theorem preservesOrientation_extend : PreservesOrientation (extend f) ↔ StrictMono f := by
  refine ⟨fun hf s t hst ↦ ?_, fun hf ↦ ?_⟩
  · have := hf _ _ _ (positivelyOrdered_infinity.2 hst)
    rwa [extend_infinity, extend_finitePoint, extend_finitePoint, positivelyOrdered_infinity]
      at this
  have hinf {y z} (hyz : PositivelyOrdered infinity y z) :
      PositivelyOrdered (extend f infinity) (extend f y) (extend f z) := by
    obtain ⟨s, rfl⟩ := exists_eq_finitePoint hyz.ne.symm
    obtain ⟨t, rfl⟩ := exists_eq_finitePoint hyz.rotate.rotate.ne
    rw [extend_infinity, extend_finitePoint, extend_finitePoint, positivelyOrdered_infinity]
    exact hf (positivelyOrdered_infinity.1 hyz)
  intro x y z hxyz
  by_cases hx : x = infinity
  · subst hx
    exact hinf hxyz
  by_cases hy : y = infinity
  · subst hy
    exact (hinf hxyz.rotate).rotate.rotate
  by_cases hz : z = infinity
  · subst hz
    exact (hinf hxyz.rotate.rotate).rotate
  obtain ⟨r, rfl⟩ := exists_eq_finitePoint hx
  obtain ⟨s, rfl⟩ := exists_eq_finitePoint hy
  obtain ⟨t, rfl⟩ := exists_eq_finitePoint hz
  have hsign (a b : ℝ) : SignType.sign (f a - f b) = SignType.sign (a - b) := by
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [sign_neg (sub_neg.2 (hf hab)), sign_neg (sub_neg.2 hab)]
    · simp
    · rw [sign_pos (sub_pos.2 (hf hab)), sign_pos (sub_pos.2 hab)]
  rw [positivelyOrdered_finitePoint, ← sign_eq_one_iff] at hxyz
  rw [extend_finitePoint, extend_finitePoint, extend_finitePoint, positivelyOrdered_finitePoint,
    ← sign_eq_one_iff, sign_mul, sign_mul, hsign, hsign, hsign, ← sign_mul, ← sign_mul, hxyz]

private theorem ProjectivelyPiecewise.realPiecewise (hf : ProjectivelyPiecewise A (extend f)) :
    RealPiecewise A f := by
  obtain ⟨F, hF, hFA, hloc⟩ := hf.exists_finite
  have hB := hF.preimage isOpenEmbedding_finitePoint.injective.injOn
  refine ⟨hB.toFinset, fun b hb ↦ hFA (hB.mem_toFinset.1 hb), fun x hx ↦ ?_⟩
  have hJ : IsPreconnected {y | y ∉ hB.toFinset ∧ SameRealPiece hB.toFinset x y} := by
    refine OrdConnected.isPreconnected ⟨fun y₁ h₁ y₂ h₂ z hz ↦ ⟨fun hzB ↦ ?_, fun b hb ↦ ?_⟩⟩
    · have hy₁ : y₁ < z := hz.1.lt_of_ne (ne_of_mem_of_not_mem hzB h₁.1).symm
      exact hz.2.not_gt ((h₂.2 z hzB).1 ((h₁.2 z hzB).2 hy₁))
    · exact ⟨fun h ↦ hz.2.trans_lt ((h₂.2 b hb).1 h), fun h ↦ (h₁.2 b hb).2 (hz.1.trans_lt h)⟩
  obtain ⟨m, hm⟩ := exists_eqOn_of_isPreconnected
    (hJ.image finitePoint isOpenEmbedding_finitePoint.continuous.continuousOn)
    (forall_mem_image.2 fun y hy ↦ hloc _ fun hyF ↦ hy.1 (hB.mem_toFinset.2 hyF))
  refine ⟨m, fun y hy hxy ↦ ?_⟩
  rw [← extend_finitePoint]
  exact hm (mem_image_of_mem _ ⟨hy, hxy⟩)

private theorem ProjectivelyPiecewise.compatibleAtInfinity
    (hf : ProjectivelyPiecewise A (extend f)) : CompatibleAtInfinity A f := by
  intro hinf
  obtain ⟨F, -, hFA, hloc⟩ := hf.exists_finite
  obtain ⟨m, hm⟩ := hloc infinity fun h ↦ hinf (hFA h)
  obtain ⟨⟨R, hR, hm⟩, -⟩ := eventually_nhds_infinity.1 hm
  exact ⟨m, R, hR, fun t ht ↦ by rw [← extend_finitePoint, hm t ht]⟩

private theorem locallyProjectiveAt_infinity (hf : CompatibleAtInfinity A f)
    (hinf : infinity ∉ hyperbolicFixedPoints A) : LocallyProjectiveAt A (extend f) infinity := by
  obtain ⟨m, R, hR, hm⟩ := hf hinf
  have h (t : ℝ) (ht : R < |t|) : extend f (finitePoint t) = projectiveMap A m (finitePoint t) := by
    rw [extend_finitePoint, hm t ht]
  refine ⟨m, eventually_nhds_infinity.2 ⟨⟨R, hR, h⟩, ?_⟩⟩
  by_contra hne
  rw [← ne_eq, (extend f).continuous.continuousAt.ne_iff_eventually_ne
    (continuous_projectiveMap m).continuousAt, eventually_nhds_infinity] at hne
  obtain ⟨⟨R', -, hne⟩, -⟩ := hne
  have ht : max R R' < |max R R' + 1| := (lt_add_one _).trans_le (le_abs_self _)
  exact hne _ ((le_max_right _ _).trans_lt ht) (h _ ((le_max_left _ _).trans_lt ht))

private theorem projectivelyPiecewise_extend :
    ProjectivelyPiecewise A (extend f) ↔ RealPiecewise A f ∧ CompatibleAtInfinity A f := by
  refine ⟨fun hf ↦ ⟨hf.realPiecewise, hf.compatibleAtInfinity⟩, fun ⟨⟨B, hBA, hB⟩, hinf⟩ ↦ ?_⟩
  refine .of_finite (F := finitePoint '' B ∪ ({infinity} ∩ hyperbolicFixedPoints A))
    ((B.finite_toSet.image _).union ((finite_singleton _).inter_of_left _)) ?_ fun x hx ↦ ?_
  · rintro _ (⟨b, hb, rfl⟩ | hx)
    exacts [hBA b hb, hx.2]
  rw [mem_union, not_or] at hx
  by_cases hxinf : x = infinity
  · subst hxinf
    exact locallyProjectiveAt_infinity hinf fun h ↦ hx.2 ⟨rfl, h⟩
  obtain ⟨s, rfl⟩ := exists_eq_finitePoint hxinf
  have hs : s ∉ B := fun hs ↦ hx.1 (mem_image_of_mem _ hs)
  obtain ⟨m, hm⟩ := hB s hs
  refine ⟨m, eventually_nhds_finitePoint.2 ?_⟩
  have hev : ∀ᶠ y in 𝓝 s, ∀ b ∈ B, y ≠ b ∧ (s < b ↔ y < b) := by
    rw [B.eventually_all]
    intro b hb
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hb hs) with h | h
    · filter_upwards [Ioi_mem_nhds h] with y hy
      exact ⟨hy.ne', iff_of_false h.not_gt (not_lt.2 (le_of_lt hy))⟩
    · filter_upwards [Iio_mem_nhds h] with y hy
      exact ⟨hy.ne, iff_of_true h hy⟩
  filter_upwards [hev] with y hy
  rw [extend_finitePoint, hm y (fun hyB ↦ (hy y hyB).1 rfl) fun b hb ↦ (hy b hb).2]

/-! ### The construction -/

private theorem mem_comap_extend : f ∈ (projectiveLineGroup A).comap extend ↔
    StrictMono f ∧ RealPiecewise A f ∧ CompatibleAtInfinity A f :=
  and_congr preservesOrientation_extend projectivelyPiecewise_extend

private theorem map_comap_extend (A : Subring ℝ) :
    ((projectiveLineGroup A).comap extend).map extend =
      infinityStabilizer (projectiveLineGroup A) := by
  rw [Subgroup.map_comap_eq, range_extend, infinityStabilizer, inf_comm]

/-- Restriction to the real line, the inverse of `extend`. -/
private def restrictionEquiv (A : Subring ℝ) :
    infinityStabilizer (projectiveLineGroup A) ≃* (projectiveLineGroup A).comap extend :=
  ((Subgroup.equivMapOfInjective _ extend extend_injective).trans
    (MulEquiv.subgroupCongr (map_comap_extend A))).symm

private theorem extend_restrictionEquiv (g : infinityStabilizer (projectiveLineGroup A)) :
    extend (restrictionEquiv A g) = g :=
  congrArg Subtype.val ((restrictionEquiv A).symm_apply_apply g)

/-- **Monod's groups of piecewise projective homeomorphisms.** For every unital subring
A of ℝ, G(A) consists exactly of the orientation-preserving homeomorphisms of the real
projective line that are PSL₂(A) on a finite interval partition with endpoints at hyperbolic
fixed points. H(A) is its infinity stabilizer, identified by restriction with a subgroup of
orientation-preserving real-line homeomorphisms having finitely many permitted breakpoints.
The notation H means H(ℝ).

SL representatives are mapped into ℝ before applying Mathlib's PSL action; hyperbolicity
means absolute trace greater than 2. The empty-breakpoint case is a global projective map.
The real-line description includes the infinity convention from the projective definition:
when infinity is not a hyperbolic fixed point, the two tails must share one PSL₂(A) formula.
For A = ℝ this condition is unnecessary, as stated by `mem_ambient`.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction".
https://doi.org/10.1073/pnas.1218426110; https://arxiv.org/abs/1209.5229v2. -/
@[no_expose]
def monodGroups : MonodGroups where
  G := projectiveLineGroup
  mem_G _ _ := Iff.rfl
  H A := (projectiveLineGroup A).comap extend
  mem_H _ _ := mem_comap_extend
  restriction := restrictionEquiv
  restriction_apply A g t := by rw [← extend_finitePoint, extend_restrictionEquiv]
  mem_ambient f := by
    rw [mem_comap_extend, and_congr_right_iff, and_iff_left_iff_imp]
    exact fun _ _ hinf ↦ absurd infinity_mem_hyperbolicFixedPoints_top hinf

end

end MathlibExt.GroupTheory.MonodGroupsWanted
