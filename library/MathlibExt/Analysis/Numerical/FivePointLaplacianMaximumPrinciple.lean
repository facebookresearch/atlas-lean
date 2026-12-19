/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.FivePointLaplacian
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete maximum principle for the five-point Laplacian

For the five-point Laplacian on the meshes of the unit square (`FivePointLaplacian`), a mesh
function whose discrete Laplacian is nonnegative on the interior mesh has its largest interior
value at most its largest boundary value, with equality exactly for constant functions; the
minimum principle follows by applying this to `-v`. As a consequence, the discrete Dirichlet
problem has exactly one solution for all interior and boundary data.

The proof walks from a point where the maximum over the closed mesh is attained: at an interior
maximum all four neighbors share the maximal value, so the maximum spreads along the row and
the column of that point, reaches the boundary, and, when it is attained in the interior, fills
the whole closed mesh. Uniqueness for the Dirichlet problem follows by applying the maximum
principle to the difference of two solutions and to its negative, and existence then follows
because the problem is a linear map between spaces of the same finite dimension.

## References

* [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential
  Equations* (Ch. 2, §2, p. 10)][arnold2018numerical]
-/

namespace MathlibExt.Analysis.Numerical.FivePointLaplacian

/-- At an interior index where a function attains an upper bound of its closed-mesh values and
its stencil numerator is nonnegative, the four neighbors attain the same bound. -/
private theorem neighbors_eq {N : ℕ} {w : ℤ × ℤ → ℝ} {M : ℝ}
    (hM : ∀ q ∈ closedMesh N, w q ≤ M)
    (hΔ : ∀ a b, (a, b) ∈ interiorMesh N →
      0 ≤ w (a + 1, b) + w (a - 1, b) + w (a, b + 1) + w (a, b - 1) - 4 * w (a, b))
    {a b : ℤ} (hab : (a, b) ∈ interiorMesh N) (h : w (a, b) = M) :
    w (a + 1, b) = M ∧ w (a - 1, b) = M ∧ w (a, b + 1) = M ∧ w (a, b - 1) = M := by
  have hab' := (mem_interiorMesh_iff N (a, b)).mp hab
  simp only at hab'
  have mem : ∀ c d : ℤ, 0 ≤ c → c ≤ N → 0 ≤ d → d ≤ N →
      (1 ≤ c ∧ c ≤ (N : ℤ) - 1 ∨ 1 ≤ d ∧ d ≤ (N : ℤ) - 1) → (c, d) ∈ closedMesh N := by
    intro c d hc hc' hd hd' hcd
    simp only [mem_closedMesh_iff, mem_interiorMesh_iff, mem_boundaryMesh_iff]
    omega
  have h1 := hM _ (mem (a + 1) b (by omega) (by omega) (by omega) (by omega) (by omega))
  have h2 := hM _ (mem (a - 1) b (by omega) (by omega) (by omega) (by omega) (by omega))
  have h3 := hM _ (mem a (b + 1) (by omega) (by omega) (by omega) (by omega) (by omega))
  have h4 := hM _ (mem a (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega))
  have h0 := hΔ a b hab
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The maximal value at an interior index spreads along its whole row of the closed square. -/
private theorem row_eq {N : ℕ} {w : ℤ × ℤ → ℝ} {M : ℝ}
    (hM : ∀ q ∈ closedMesh N, w q ≤ M)
    (hΔ : ∀ a b, (a, b) ∈ interiorMesh N →
      0 ≤ w (a + 1, b) + w (a - 1, b) + w (a, b + 1) + w (a, b - 1) - 4 * w (a, b))
    {a b : ℤ} (hab : (a, b) ∈ interiorMesh N) (h : w (a, b) = M) :
    ∀ k : ℤ, 0 ≤ k → k ≤ N → w (k, b) = M := by
  have hab' := (mem_interiorMesh_iff N (a, b)).mp hab
  simp only at hab'
  have up : ∀ n : ℕ, a + n ≤ N → w (a + n, b) = M := by
    intro n
    induction n with
    | zero => intro _; simpa using h
    | succ n ih =>
      intro hn'
      have hmem : (a + n, b) ∈ interiorMesh N := by
        rw [mem_interiorMesh_iff]; simp only; omega
      have := (neighbors_eq hM hΔ hmem (ih (by omega))).1
      rwa [Nat.cast_succ, ← add_assoc]
  have down : ∀ n : ℕ, 0 ≤ a - n → w (a - n, b) = M := by
    intro n
    induction n with
    | zero => intro _; simpa using h
    | succ n ih =>
      intro hn'
      have hmem : (a - n, b) ∈ interiorMesh N := by
        rw [mem_interiorMesh_iff]; simp only; omega
      have := (neighbors_eq hM hΔ hmem (ih (by omega))).2.1
      rwa [Nat.cast_succ, ← sub_sub]
  intro k hk0 hkN
  rcases le_total a k with hak | hka
  · have := up (k - a).toNat (by omega)
    rwa [show a + ((k - a).toNat : ℤ) = k by omega] at this
  · have := down (a - k).toNat (by omega)
    rwa [show a - ((a - k).toNat : ℤ) = k by omega] at this

/-- The maximal value at an interior index spreads along its whole column of the closed
square. -/
private theorem column_eq {N : ℕ} {w : ℤ × ℤ → ℝ} {M : ℝ}
    (hM : ∀ q ∈ closedMesh N, w q ≤ M)
    (hΔ : ∀ a b, (a, b) ∈ interiorMesh N →
      0 ≤ w (a + 1, b) + w (a - 1, b) + w (a, b + 1) + w (a, b - 1) - 4 * w (a, b))
    {a b : ℤ} (hab : (a, b) ∈ interiorMesh N) (h : w (a, b) = M) :
    ∀ k : ℤ, 0 ≤ k → k ≤ N → w (a, k) = M := by
  have hab' := (mem_interiorMesh_iff N (a, b)).mp hab
  simp only at hab'
  have up : ∀ n : ℕ, b + n ≤ N → w (a, b + n) = M := by
    intro n
    induction n with
    | zero => intro _; simpa using h
    | succ n ih =>
      intro hn'
      have hmem : (a, b + n) ∈ interiorMesh N := by
        rw [mem_interiorMesh_iff]; simp only; omega
      have := (neighbors_eq hM hΔ hmem (ih (by omega))).2.2.1
      rwa [Nat.cast_succ, ← add_assoc]
  have down : ∀ n : ℕ, 0 ≤ b - n → w (a, b - n) = M := by
    intro n
    induction n with
    | zero => intro _; simpa using h
    | succ n ih =>
      intro hn'
      have hmem : (a, b - n) ∈ interiorMesh N := by
        rw [mem_interiorMesh_iff]; simp only; omega
      have := (neighbors_eq hM hΔ hmem (ih (by omega))).2.2.2
      rwa [Nat.cast_succ, ← sub_sub]
  intro k hk0 hkN
  rcases le_total b k with hbk | hkb
  · have := up (k - b).toNat (by omega)
    rwa [show b + ((k - b).toNat : ℤ) = k by omega] at this
  · have := down (b - k).toNat (by omega)
    rwa [show b - ((b - k).toNat : ℤ) = k by omega] at this

/-- For a function on integer indices that restricts to a closed-mesh function, the stencil
numerator is nonnegative where the discrete Laplacian of the restriction is. -/
private theorem numerator_nonneg {N : ℕ} {v : ↥(closedMesh N) → ℝ} {w : ℤ × ℤ → ℝ}
    (hw : ∀ x : ↥(closedMesh N), w x.val = v x) (hv : ∀ p, 0 ≤ fivePointLaplacian N v p) :
    ∀ a b, (a, b) ∈ interiorMesh N →
      0 ≤ w (a + 1, b) + w (a - 1, b) + w (a, b + 1) + w (a, b - 1) - 4 * w (a, b) := by
  intro a b hab
  have hab' := (mem_interiorMesh_iff N (a, b)).mp hab
  simp only at hab'
  have hN : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hd : (0 : ℝ) < (1 / (N : ℝ)) ^ 2 := by positivity
  have h := hv ⟨(a, b), hab⟩
  rw [← (funext hw : (fun x : ↥(closedMesh N) => w x.val) = v),
    fivePointLaplacian_apply_restrict] at h
  exact (div_nonneg_iff.mp h).elim (fun h' => h'.1)
    (fun h' => absurd h'.2 (not_le.mpr hd))

/-- If the discrete Laplacian is nonnegative, a maximum over the closed mesh is also attained
at a boundary index. -/
private theorem exists_boundary_eq_max {N : ℕ} {v : ↥(closedMesh N) → ℝ}
    (hv : ∀ p, 0 ≤ fivePointLaplacian N v p) (x₀ : ↥(closedMesh N))
    (hx₀ : ∀ x, v x ≤ v x₀) :
    ∃ q : ↥(boundaryMesh N),
      v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩ = v x₀ := by
  obtain ⟨w, hw⟩ : ∃ w : ℤ × ℤ → ℝ, ∀ x : ↥(closedMesh N), w x.val = v x :=
    ⟨Function.extend Subtype.val v 0, Subtype.val_injective.extend_apply v 0⟩
  have hM : ∀ q ∈ closedMesh N, w q ≤ v x₀ := fun q hq => (hw ⟨q, hq⟩).le.trans (hx₀ _)
  rcases (mem_closedMesh_iff N x₀.val).mp x₀.property with hin | hbd
  · have hrow := row_eq hM (numerator_nonneg hw hv) (a := x₀.val.1) (b := x₀.val.2) hin
      (hw x₀) N (by omega) le_rfl
    have hin' := (mem_interiorMesh_iff N x₀.val).mp hin
    have hNb : ((N : ℤ), x₀.val.2) ∈ boundaryMesh N := by
      rw [mem_boundaryMesh_iff]
      exact Or.inl ⟨Or.inr rfl, hin'.2.2.1, hin'.2.2.2⟩
    refine ⟨⟨_, hNb⟩, ?_⟩
    rw [← hw]
    exact hrow
  · exact ⟨⟨x₀.val, hbd⟩, rfl⟩

/-- If the discrete Laplacian is nonnegative and an interior index carries a maximum over the
closed mesh, the function is constant. -/
private theorem eq_of_interior_eq_max {N : ℕ} {v : ↥(closedMesh N) → ℝ}
    (hv : ∀ p, 0 ≤ fivePointLaplacian N v p) (p : ↥(interiorMesh N))
    (hp : ∀ x, v x ≤ v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩) :
    ∀ x, v x = v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩ := by
  set M := v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩ with hMdef
  obtain ⟨w, hw⟩ : ∃ w : ℤ × ℤ → ℝ, ∀ x : ↥(closedMesh N), w x.val = v x :=
    ⟨Function.extend Subtype.val v 0, Subtype.val_injective.extend_apply v 0⟩
  have hM : ∀ q ∈ closedMesh N, w q ≤ M := fun q hq => (hw ⟨q, hq⟩).le.trans (hp _)
  have hΔ := numerator_nonneg hw hv
  have hpM : w (p.val.1, p.val.2) = M :=
    hw ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩
  have hp' := (mem_interiorMesh_iff N p.val).mp p.property
  intro x
  rw [← hw x]
  have hx := (mem_closedMesh_iff N x.val).mp x.property
  rw [mem_interiorMesh_iff, mem_boundaryMesh_iff] at hx
  have hx' : (1 ≤ x.val.1 ∧ x.val.1 ≤ (N : ℤ) - 1 ∧ 0 ≤ x.val.2 ∧ x.val.2 ≤ N) ∨
      (1 ≤ x.val.2 ∧ x.val.2 ≤ (N : ℤ) - 1 ∧ 0 ≤ x.val.1 ∧ x.val.1 ≤ N) := by omega
  rcases hx' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- the column of `x` meets the row of `p` at an interior index
    have hrow := row_eq hM hΔ (p.property : (p.val.1, p.val.2) ∈ interiorMesh N) hpM
      x.val.1 (by omega) (by omega)
    have hmem : (x.val.1, p.val.2) ∈ interiorMesh N := by
      rw [mem_interiorMesh_iff]; simp only; omega
    exact column_eq hM hΔ hmem hrow x.val.2 h3 h4
  · -- the row of `x` meets the column of `p` at an interior index
    have hcol := column_eq hM hΔ (p.property : (p.val.1, p.val.2) ∈ interiorMesh N) hpM
      x.val.2 (by omega) (by omega)
    have hmem : (p.val.1, x.val.2) ∈ interiorMesh N := by
      rw [mem_interiorMesh_iff]; simp only; omega
    exact row_eq hM hΔ hmem hcol x.val.1 h3 h4

/-- The two pointwise forms of the maximum principle: every interior value is bounded by some
boundary value, and a function whose boundary values are bounded by one interior value is
constant. -/
private theorem maximum_principle_pointwise {N : ℕ} {v : ↥(closedMesh N) → ℝ}
    (hv : ∀ p, 0 ≤ fivePointLaplacian N v p) :
    (∀ p : ↥(interiorMesh N), ∃ q : ↥(boundaryMesh N),
      v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩ ≤
        v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩) ∧
    ((∃ p : ↥(interiorMesh N), ∀ q : ↥(boundaryMesh N),
      v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩ ≤
        v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩) →
      ∃ c, ∀ x, v x = c) := by
  constructor
  · intro p
    have : Nonempty ↥(closedMesh N) :=
      ⟨⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩⟩
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max v
    obtain ⟨q, hq⟩ := exists_boundary_eq_max hv x₀ hx₀
    exact ⟨q, (hx₀ _).trans hq.ge⟩
  · rintro ⟨p, hp⟩
    have : Nonempty ↥(closedMesh N) :=
      ⟨⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩⟩
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max v
    obtain ⟨q, hq⟩ := exists_boundary_eq_max hv x₀ hx₀
    exact ⟨_, eq_of_interior_eq_max hv p fun x => (hx₀ x).trans (hq.symm.le.trans (hp q))⟩

private theorem fivePointLaplacian_neg {N : ℕ} (v : ↥(closedMesh N) → ℝ)
    (p : ↥(interiorMesh N)) :
    fivePointLaplacian N (fun x => -v x) p = -fivePointLaplacian N v p := by
  simp only [fivePointLaplacian_apply]
  ring

private theorem fivePointLaplacian_sub {N : ℕ} (u₁ u₂ : ↥(closedMesh N) → ℝ)
    (p : ↥(interiorMesh N)) :
    fivePointLaplacian N (fun x => u₁ x - u₂ x) p =
      fivePointLaplacian N u₁ p - fivePointLaplacian N u₂ p := by
  simp only [fivePointLaplacian_apply]
  ring

/-- Two solutions of the same discrete Dirichlet problem coincide. -/
private theorem eq_of_isDiscreteDirichletSolution {N : ℕ} {f : ↥(interiorMesh N) → ℝ}
    {g : ↥(boundaryMesh N) → ℝ} {u₁ u₂ : ↥(closedMesh N) → ℝ}
    (h₁ : IsDiscreteDirichletSolution N f g u₁) (h₂ : IsDiscreteDirichletSolution N f g u₂) :
    u₁ = u₂ := by
  have le : ∀ {u u' : ↥(closedMesh N) → ℝ}, IsDiscreteDirichletSolution N f g u →
      IsDiscreteDirichletSolution N f g u' → ∀ p : ↥(interiorMesh N),
        u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩ ≤
          u' ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩ := by
    intro u u' hu hu' p
    rw [isDiscreteDirichletSolution_iff] at hu hu'
    have hd : ∀ p, 0 ≤ fivePointLaplacian N (fun x => u x - u' x) p := fun p => by
      rw [fivePointLaplacian_sub, hu.1 p, hu'.1 p, sub_self]
    obtain ⟨q, hq⟩ := (maximum_principle_pointwise hd).1 p
    have hb : u ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩ -
        u' ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩ = 0 := by
      rw [hu.2 q, hu'.2 q, sub_self]
    have hq' := hq.trans hb.le
    linarith
  funext x
  rcases (mem_closedMesh_iff N x.val).mp x.property with hin | hbd
  · exact le_antisymm (le h₁ h₂ ⟨x.val, hin⟩) (le h₂ h₁ ⟨x.val, hin⟩)
  · rw [isDiscreteDirichletSolution_iff] at h₁ h₂
    exact (h₁.2 ⟨x.val, hbd⟩).trans (h₂.2 ⟨x.val, hbd⟩).symm

/-- The discrete Dirichlet problem as a linear map from closed-mesh functions to interior and
boundary data. -/
private noncomputable def dirichletMap (N : ℕ) :
    (↥(closedMesh N) → ℝ) →ₗ[ℝ] (↥(interiorMesh N) → ℝ) × (↥(boundaryMesh N) → ℝ) where
  toFun u := (fivePointLaplacian N u,
    fun p => u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩)
  map_add' u u' := by
    refine Prod.ext (funext fun p => ?_) rfl
    simp only [Prod.fst_add, Pi.add_apply, fivePointLaplacian_apply]
    ring
  map_smul' c u := by
    refine Prod.ext (funext fun p => ?_) rfl
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      fivePointLaplacian_apply]
    ring

private theorem isDiscreteDirichletSolution_of_dirichletMap {N : ℕ} {u : ↥(closedMesh N) → ℝ}
    {d : (↥(interiorMesh N) → ℝ) × (↥(boundaryMesh N) → ℝ)} (h : dirichletMap N u = d) :
    IsDiscreteDirichletSolution N d.1 d.2 u :=
  (isDiscreteDirichletSolution_iff N d.1 d.2 u).mpr
    ⟨fun p => congrFun (congrArg Prod.fst h) p, fun p => congrFun (congrArg Prod.snd h) p⟩

/-- **Discrete maximum principle for the five-point Laplacian.** Let $N \ge 2$, $h = 1/N$, and
let $\Delta_h$ be `fivePointLaplacian N`, the five-point Laplacian on the closed mesh
$\bar\Omega_h = \Omega_h \cup \Gamma_h$ of the unit square, where the interior mesh $\Omega_h$
consists of the indices $(m, n)$ with $1 \le m, n \le N - 1$ and the boundary mesh $\Gamma_h$ of
the noncorner boundary indices. Both meshes are nonempty because $N \ge 2$, and the maxima and
minima over them are written as suprema and infima.

1. If $v : \bar\Omega_h \to \mathbb{R}$ satisfies $\Delta_h v \ge 0$ at every index of
   $\Omega_h$, then $\max_{\Omega_h} v \le \max_{\Gamma_h} v$, with equality if and only if $v$ is
   constant on $\bar\Omega_h$.
2. If $\Delta_h v \le 0$ at every index of $\Omega_h$, then
   $\min_{\Omega_h} v \ge \min_{\Gamma_h} v$, with equality if and only if $v$ is constant on
   $\bar\Omega_h$.
3. For all $f : \Omega_h \to \mathbb{R}$ and $g : \Gamma_h \to \mathbb{R}$, the discrete Dirichlet
   problem $\Delta_h u = f$ on $\Omega_h$, $u = g$ on $\Gamma_h$, has exactly one solution
   $u : \bar\Omega_h \to \mathbb{R}$.

Sources: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Ch. 2, §2, p. 10)][arnold2018numerical]: Theorem 2.2 for part 1, Remark 1 after its proof for
part 2, and Theorem 2.3 for part 3. -/
public theorem discrete_maximum_principle (N : ℕ) (hN : 2 ≤ N) :
    (∀ v : ↥(closedMesh N) → ℝ, (∀ p, 0 ≤ fivePointLaplacian N v p) →
      (⨆ p : ↥(interiorMesh N),
          v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩) ≤
        (⨆ q : ↥(boundaryMesh N),
          v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩) ∧
      ((⨆ p : ↥(interiorMesh N),
          v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩) =
        (⨆ q : ↥(boundaryMesh N),
          v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩) ↔
        ∃ c, ∀ x, v x = c)) ∧
    (∀ v : ↥(closedMesh N) → ℝ, (∀ p, fivePointLaplacian N v p ≤ 0) →
      (⨅ q : ↥(boundaryMesh N),
          v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩) ≤
        (⨅ p : ↥(interiorMesh N),
          v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩) ∧
      ((⨅ p : ↥(interiorMesh N),
          v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩) =
        (⨅ q : ↥(boundaryMesh N),
          v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩) ↔
        ∃ c, ∀ x, v x = c)) ∧
    ∀ (f : ↥(interiorMesh N) → ℝ) (g : ↥(boundaryMesh N) → ℝ),
      ∃! u, IsDiscreteDirichletSolution N f g u := by
  have : Nonempty ↥(interiorMesh N) :=
    ⟨⟨(1, 1), by rw [mem_interiorMesh_iff]; omega⟩⟩
  have : Nonempty ↥(boundaryMesh N) :=
    ⟨⟨(0, 1), by rw [mem_boundaryMesh_iff]; omega⟩⟩
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun f g => ?_⟩
  · obtain ⟨h₁, h₂⟩ := maximum_principle_pointwise hv
    refine ⟨ciSup_le fun p => ?_, ⟨fun heq => h₂ ?_, ?_⟩⟩
    · obtain ⟨q, hq⟩ := h₁ p
      exact hq.trans (le_ciSup (f := fun q : ↥(boundaryMesh N) =>
          v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩)
        (Set.finite_range _).bddAbove q)
    · obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : ↥(interiorMesh N) =>
        v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩)
      refine ⟨p, fun q => ?_⟩
      rw [show v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩ = _ from hp, heq]
      exact le_ciSup (f := fun q : ↥(boundaryMesh N) =>
          v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩)
        (Set.finite_range _).bddAbove q
    · rintro ⟨c, hc⟩
      simp only [hc, ciSup_const]
  · have hv' : ∀ p, 0 ≤ fivePointLaplacian N (fun x => -v x) p := fun p => by
      rw [fivePointLaplacian_neg]
      exact neg_nonneg.mpr (hv p)
    obtain ⟨h₁, h₂⟩ := maximum_principle_pointwise hv'
    refine ⟨le_ciInf fun p => ?_, ⟨fun heq => ?_, ?_⟩⟩
    · obtain ⟨q, hq⟩ := h₁ p
      exact (ciInf_le (f := fun q : ↥(boundaryMesh N) =>
          v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩)
        (Set.finite_range _).bddBelow q).trans (neg_le_neg_iff.mp hq)
    · obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite (f := fun p : ↥(interiorMesh N) =>
        v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩)
      have key : ∀ q : ↥(boundaryMesh N),
          -v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩ ≤
            -v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩ := fun q => by
        refine neg_le_neg ?_
        rw [show v ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩ = _ from hp, heq]
        exact ciInf_le (f := fun q : ↥(boundaryMesh N) =>
            v ⟨q.val, (mem_closedMesh_iff N q.val).mpr (.inr q.property)⟩)
          (Set.finite_range _).bddBelow q
      obtain ⟨c, hc⟩ := h₂ ⟨p, key⟩
      exact ⟨-c, fun x => by rw [← hc x, neg_neg]⟩
    · rintro ⟨c, hc⟩
      simp only [hc, ciInf_const]
  · have hdisj : Disjoint (interiorMesh N) (boundaryMesh N) :=
      Finset.disjoint_left.mpr fun q hi hb => by
        rw [mem_interiorMesh_iff] at hi
        rw [mem_boundaryMesh_iff] at hb
        omega
    have hclosed : closedMesh N = interiorMesh N ∪ boundaryMesh N :=
      Finset.ext fun q => by rw [mem_closedMesh_iff, Finset.mem_union]
    have hrank : Module.finrank ℝ (↥(closedMesh N) → ℝ) =
        Module.finrank ℝ ((↥(interiorMesh N) → ℝ) × (↥(boundaryMesh N) → ℝ)) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hclosed,
        Finset.card_union_of_disjoint hdisj]
    have hinj : Function.Injective (dirichletMap N) := fun u u' h =>
      eq_of_isDiscreteDirichletSolution (isDiscreteDirichletSolution_of_dirichletMap rfl)
        (isDiscreteDirichletSolution_of_dirichletMap h.symm)
    obtain ⟨u, hu⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj (f, g)
    exact ⟨u, isDiscreteDirichletSolution_of_dirichletMap hu,
      fun u' hu' => eq_of_isDiscreteDirichletSolution hu'
        (isDiscreteDirichletSolution_of_dirichletMap hu)⟩

end MathlibExt.Analysis.Numerical.FivePointLaplacian
