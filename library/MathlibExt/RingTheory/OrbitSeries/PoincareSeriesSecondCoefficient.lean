/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.BlockSeries
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The second Laurent coefficient of the modular invariant ring

For a matrix subgroup of order `r` over the prime field in positive dimension `n`, clear
the pole at one by multiplying the Hilbert series by `(1 - X)^n`. Write `a, b` for the resulting
constant and linear coefficients in `1 - X`. For a frame of degree sum `D`, the quotient
by its invariant span gives `1 = r a` and has second coefficient `e = D a - r b`.
The quotient by the corresponding polynomial columns gives `D = r e + q`, where the
hyperplane calculation gives `q` as `r / 2` times the hyperplane sum. Eliminating `D` and
`e` gives the formula without dividing by the group order in the prime field.
-/

namespace MathlibExt.GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

open MathlibExt.OrbitSeries MvPolynomial

variable {p n : ℕ} [Fact p.Prime]

private theorem zero_series (G : Subgroup (GL (Fin 0) (ZMod p))) : poincareSeries G = 1 := by
  ext m
  rw [poincareSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst m
    have he : invariantComponent G 0 = ⊤ := by
      apply top_unique
      intro f _
      apply mem_invariantComponent.mpr
      refine ⟨isHomogeneous_of_isEmpty _ _ _, fun g => ?_⟩
      rw [Subsingleton.elim g 1, one_smul]
    rw [he, finrank_top, (isEmptyAlgEquiv (ZMod p) (Fin 0)).toLinearEquiv.finrank_eq,
      Module.finrank_self, Nat.cast_one, ite_eq_left rfl]
  · have he : invariantComponent G m = ⊥ := by
      apply bot_unique
      intro f hf
      rw [Submodule.mem_bot]
      by_contra hn
      exact hm ((mem_invariantComponent.mp hf).1.inj_right (isHomogeneous_of_isEmpty _ _ f) hn)
    rw [he, ite_eq_right hm]
    simp

private theorem defect (G : Subgroup (GL (Fin (n + 1)) (ZMod p))) [Fintype G] :
    PoleJet (hilbert (rowPiece G) - hilbert (columnPiece G)) (n + 1) 0
      (Fintype.card G * hyperplaneSum G / 2) := by
  classical
  let _ := Fintype.ofFinite (Plane p (n + 1))
  have he : hyperplaneSum G = ∑ W : Plane p (n + 1), hyperplaneTerm G W.val := by
    unfold hyperplaneSum
    rw [← finsum_subtype_eq_finsum_cond]
    exact finsum_eq_sum_of_fintype _
  rw [he, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply sum_hyperplanes (poly_data p n)
  intro W
  rw [← div_eq_mul_inv]
  exact W.split_jet _ (polynomial_jet p n)

private theorem second_coefficient (r k e D a b : ℚ) (hr : r ≠ 0) (h₀ : 1 - r * a = 0)
    (h₁ : 0 - (r * b - D * a) = e) (hq : 0 - (r * e + (0 - D)) = r * k / 2) :
    b = k / (2 * r) := by
  have h : r * (r * b - k / 2) = 0 := by
    linear_combination -D * h₀ - r * h₁ + hq
  have he := (mul_eq_zero.mp h).resolve_left hr
  field_simp
  linarith

private theorem positive_dimension (G : Subgroup (GL (Fin (n + 1)) (ZMod p))) :
    ∃ a, PoleJet (poincareSeries G) (n + 1) a (hyperplaneSum G / (2 * Nat.card G)) := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨u, d, hu, hd⟩ := exists_orbit_basis G
  let c : Frame G := ⟨u, d, hu, hd⟩
  obtain ⟨e, he, hl⟩ := c.comparison (fixed_data G)
  obtain ⟨a, b, ht⟩ := invariant_poleBound G
  have hs := polynomial_jet p n
  have h₁ := (hs.sub (ht.shifts c.d)).unique he
  have hr := hs.shifts (0 : G → ℕ)
  rw [← hilbert_shiftedPi _ (fun m => poly_finite p (n + 1) m)] at hr
  have hc := hl.add (hs.shifts c.d)
  rw [sub_add_cancel] at hc
  have h₂ := ((hr.sub hc).unique (defect G)).2
  simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_one, mul_zero,
    sub_zero] at h₂
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have eq := second_coefficient _ _ _ _ _ _ hn h₁.1 h₁.2 h₂
  rw [Nat.card_eq_fintype_card, ← eq]
  exact ⟨a, ht⟩

/-- **Benson–Crawley-Boevey hyperplane formula (Kourovka 12.36).** For every prime $p$, every
$n \in \mathbb{N}$ and every subgroup $G$ of $\mathrm{GL}_n(\mathbb{F}_p)$, with $P(t)$ the
Poincaré series of the invariant ring of $G$ and $r$ the hyperplane sum of $G$, there are
polynomials $A, B \in \mathbb{Q}[t]$ with $B(1) \ne 0$ and $B(t) (1 - t)^n P(t) = A(t)$ in
$\mathbb{Q}[[t]]$ such that
$$\frac{A(1) B'(1) - A'(1) B(1)}{B(1)^2} = \frac{r}{2 |G|}.$$
That is, the Carlisle–Kropholler conjecture on the second Laurent coefficient holds: the
coefficient $a_{-n+1}$ in the expansion $P(t) = \sum_{i \ge -n} a_i (1 - t)^i$ equals
$r / (2 |G|)$.

Resolved true: the Kourovka Archive records the conjecture as proved by Benson and Crawley-Boevey
(Bull. London Math. Soc. 27 (1995)), with a second proof by Neeman (Comment. Math. Helv. 70 (1995))
based on the Grothendieck-Riemann-Roch theorem. Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 12.36 (D. Carlisle, P. H. Kropholler); resolution: D. J. Benson
and W. W. Crawley-Boevey, Bull. London Math. Soc. 27 (1995), no. 5, 435-440; A. Neeman, Comment.
Math. Helv. 70 (1995), no. 3, 339-349, Kourovka Archive, Problem 12.36: the conjecture is proved.
-/
public theorem poincareSeriesSecondCoefficient_holds : poincareSeriesSecondCoefficient := by
  intro p hp n G
  let _ : Fact p.Prime := ⟨hp⟩
  cases n with
  | zero =>
    have hi : IsEmpty (Plane p 0) := ⟨fun W => W.property.ne_top (Subsingleton.elim _ _)⟩
    have he : hyperplaneSum G = 0 := by
      unfold hyperplaneSum
      rw [← finsum_subtype_eq_finsum_cond]
      exact finsum_of_isEmpty (fun W : Plane p 0 => hyperplaneTerm G W.val)
    exact ⟨1, 1, by simp, by simp [zero_series], by simp [he]⟩
  | succ n =>
    obtain ⟨a, h⟩ := positive_dimension G
    obtain ⟨A, B, hb, he, _, hd⟩ := h.witness
    exact ⟨A, B, hb, he, hd⟩

end MathlibExt.GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted
