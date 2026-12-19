/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import MathlibExt.NumberTheory.ReverseMinkowski.Voronoi
import MathlibExt.NumberTheory.ReverseMinkowski.VoronoiGradient
import MathlibExt.NumberTheory.ReverseMinkowski.Sublattice
import MathlibExt.NumberTheory.ReverseMinkowski.DetFinite
import MathlibExt.NumberTheory.ReverseMinkowski.LatticeDet
import MathlibExt.NumberTheory.ReverseMinkowski.LatticeMass
import MathlibExt.NumberTheory.ReverseMinkowski.Stability
import MathlibExt.NumberTheory.ReverseMinkowski.Extremal
import MathlibExt.Probability.GaussianConvexDilation
import MathlibExt.Analysis.Convex.GaussianIsotropicPosition
import MathlibExt.Analysis.Convex.GaussianGoodPosition
import MathlibExt.Analysis.Convex.EllEllStar
import MathlibExt.NumberTheory.ReverseMinkowski.GaussianWeight

/-!
# The reverse Minkowski bound for stable lattices

This file assembles the proof of the reverse Minkowski theorem of Regev and Stephens-Davidowitz
from its ingredients, among them the `ℓℓ*` theorem
`MathlibExt.ConvexGeometry.exists_ellNorm_mul_ellNorm_innerPolar_le`, as stated in O. Regev and
N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199 (2024);
arXiv:1611.05979v6, Theorem 4.7 (not read; unverified).

* `gaussMass_voronoiCell_ge_of_isStable`: for a stable full-rank lattice `L` of an `n`-dimensional
  space, the Voronoi cell of `L` has Gaussian measure at least `2/3` at the parameter
  `1 / (10 (log n + 2))`, as shown in O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski
  theorem*, Annals of Mathematics 199 (2024); arXiv:1611.05979v6, Section 4.2, proof of Proposition
  4.14 (not read; unverified). The proof here is by strong induction on `n`: a stable lattice
  minimizing the Voronoi mass either is a local minimum among determinant-one lattices, so that its
  Voronoi cell is in isotropic Gaussian position and the isotropic-position bound and the good
  position bound apply, or splits along a primitive sublattice of determinant one, where the two
  smaller Voronoi cells are handled by induction and the Gaussian dilation bound.
* `latticeMass_le_three_halves`: the reverse Minkowski bound
  `ρ_{1/t}(L) ≤ 3/2`, `t = 10 (log n + 2)`, for every full-rank lattice `L` all of whose
  sublattices have determinant at least one.

In the boundary case the source uses a concentration bound that rests on the Gaussian
isoperimetric inequality, and a numerical claim: O. Regev and N. Stephens-Davidowitz, *A reverse
Minkowski theorem*, Annals of Mathematics 199 (2024); arXiv:1611.05979v6,
Lemma 4.11, Theorem 4.10 and Claim 4.13 (not read; unverified). Here the dilation bound
`1 - e^{-2 r τ} / 3` of `MathlibExt.GaussianMeasure.gaussMass_dilate_ge` suffices, because
the two deficits are at most `(d/n)¹⁰/3` and `((n-d)/n)¹⁰/3`.

## References

* O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199
  (2024); arXiv:1611.05979v6, Theorem 1.2, Theorems 4.7 and 4.10, Lemma 4.11, Claim 4.13 and
  Proposition 4.14 (not read; unverified).
-/

@[expose] public section

open Module Real Filter Topology MeasureTheory Submodule

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

/-- **Positivity of the parameter.** For every natural number $n$, the number
$t_n = 10(\log n + 2)$, with the natural logarithm and the convention $\log 0 = 0$, is positive. -/
theorem revMinkParam_pos (n : ℕ) : 0 < revMinkParam n := by
  unfold revMinkParam
  have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  positivity

/-- **Monotonicity of the parameter.** For natural numbers $1 \le m \le n$, $t_m \le t_n$, where
$t_k = 10(\log k + 2)$ with the natural logarithm. -/
theorem revMinkParam_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : revMinkParam m ≤ revMinkParam n := by
  unfold revMinkParam
  have : Real.log m ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)
  linarith

/-- **The estimate for a split lattice.** Let $d$ and $n$ be natural numbers with $0 < d < n$, and
write $t_k = 10(\log k + 2)$ with the natural logarithm. If real numbers $a$ and $b$ satisfy
$a \ge 1 - e^{-(t_n - t_d)}/3$ and $b \ge 1 - e^{-(t_n - t_{n-d})}/3$, then $ab \ge 2/3$. -/
theorem two_thirds_le_mul_of_boundary {n d : ℕ} (hd : 0 < d) (hdn : d < n) {a b : ℝ}
    (ha : 1 - Real.exp (-(revMinkParam n - revMinkParam d)) / 3 ≤ a)
    (hb : 1 - Real.exp (-(revMinkParam n - revMinkParam (n - d))) / 3 ≤ b) :
    2 / 3 ≤ a * b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.trans hdn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hnd : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdn
  have hsum : (d : ℝ) + ((n - d : ℕ) : ℝ) = n := by
    rw [Nat.cast_sub hdn.le]; ring
  have key : ∀ k : ℝ, 0 < k → k ≤ n →
      Real.exp (-(10 * (Real.log n + 2) - 10 * (Real.log k + 2))) ≤ k / n := by
    intro k hk hkn
    have hl : Real.log k ≤ Real.log n := Real.log_le_log hk hkn
    have h1 : Real.log (k / n) = Real.log k - Real.log n := Real.log_div hk.ne' hn.ne'
    calc Real.exp (-(10 * (Real.log n + 2) - 10 * (Real.log k + 2)))
        ≤ Real.exp (Real.log (k / n)) := by
          apply Real.exp_le_exp.mpr
          rw [h1]; nlinarith
      _ = k / n := Real.exp_log (div_pos hk hn)
  have ea := key d hd' (by exact_mod_cast hdn.le)
  have eb := key ((n - d : ℕ) : ℝ) hnd (by rw [Nat.cast_sub hdn.le]; linarith)
  simp only [revMinkParam] at ha hb
  have hfrac : (d : ℝ) / n + ((n - d : ℕ) : ℝ) / n = 1 := by
    rw [← add_div, hsum, div_self hn.ne']
  have ha0 : 0 ≤ Real.exp (-(10 * (Real.log n + 2) - 10 * (Real.log d + 2))) :=
    (Real.exp_pos _).le
  have hb0 : 0 ≤ Real.exp (-(10 * (Real.log n + 2) -
      10 * (Real.log ((n - d : ℕ) : ℝ) + 2))) := (Real.exp_pos _).le
  nlinarith

/-- **Voronoi cells in dimension zero.** Let $E$ be a real inner product space of dimension $0$ and
$L$ a $\mathbb{Z}$-submodule of $E$. Then the Voronoi cell
$V(L) = \{x \in E : \langle x, y \rangle \le \|y\|^2/2 \text{ for all } y \in L\}$ is all of $E$. -/
theorem voronoiCell_eq_univ_of_finrank_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (h : finrank ℝ E = 0)
    (L : Submodule ℤ E) : voronoiCell L = Set.univ := by
  have : Subsingleton E := Module.finrank_zero_iff.mp h
  ext x
  simp only [voronoiCell, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro y _
  simp [Subsingleton.elim y 0]

/-- **Gaussian measure of the Voronoi cell of a stable lattice.** Let $E$ be a real inner product
space of finite dimension $n$, let $L \subseteq E$ be a full-rank lattice, that is, a discrete
$\mathbb{Z}$-submodule of $E$ whose real span is $E$, and suppose $L$ is stable: $\det(L) = 1$ and
$\det(L') \ge 1$ for every subgroup $L' \subseteq L$. Let $t = 10(\log n + 2)$, with the natural
logarithm and the convention $\log 0 = 0$. Then the Voronoi cell
$V(L) = \{x \in E : \langle x, y \rangle \le \|y\|^2/2 \text{ for all } y \in L\}$ satisfies
$\gamma_{1/t}(V(L)) \ge 2/3$.

The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis $b_1, \dots, b_k$ is
$\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has determinant $1$), and a
$\mathbb{Z}$-submodule that is not discrete is given determinant $0$. The Gaussian measure of a set
$S \subseteq E$ with parameter $s > 0$ is $\gamma_s(S) = s^{-n} \int_S e^{-\pi \|x\|^2/s^2}\,dx$,
for the Lebesgue measure that the inner product of $E$ defines and $n = \dim E$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 4.2, proof of Proposition 4.14 (not read; unverified). -/
theorem gaussMass_voronoiCell_ge_of_isStable :
    ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], finrank ℝ E = n →
      ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], IsStable L →
        2 / 3 ≤ gaussMass (1 / revMinkParam n) (voronoiCell L) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ _ _ hE L _ _ hL
  have hs : 0 < 1 / revMinkParam n := one_div_pos.mpr (revMinkParam_pos n)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [voronoiCell_eq_univ_of_finrank_eq_zero hE, gaussMass_univ hs]
    norm_num
  have hn1 : 1 ≤ finrank ℝ E := hE ▸ hpos
  obtain ⟨Ls, _, _, hLs, hmin, hcase⟩ := exists_isStable_gaussMass_voronoiCell_min hs hn1
  refine le_trans ?_ (hmin L hL)
  have hball : Metric.closedBall (0 : E) (1 / 2) ⊆ voronoiCell Ls :=
    closedBall_subset_voronoiCell fun _ hy h0 ↦ one_le_norm_of_isStable hLs hy h0
  have hsymm : ∀ x ∈ voronoiCell Ls, -x ∈ voronoiCell Ls := fun _ hx ↦ neg_mem_voronoiCell hx
  rcases hcase with hloc | ⟨L', hp, hd0, hdn, hdet⟩
  · -- interior case: a local minimum is in isotropic Gaussian position
    have hiso := isGaussIsotropic_of_isLocalMin Ls hs hloc
    have hint : (0 : E) ∈ interior (voronoiCell Ls) := by
      have hb : Metric.ball (0 : E) (1 / 2) ⊆ voronoiCell Ls :=
        Metric.ball_subset_closedBall.trans hball
      exact interior_maximal hb Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
    have hvol : volume (voronoiCell Ls) = 1 := by
      rw [volume_voronoiCell, ← latticeDet_eq_covolume, hLs.1, ENNReal.ofReal_one]
    obtain ⟨A, hA, hge⟩ := MathlibExt.ConvexGeometry.exists_position_gaussMass_ge _
      (convex_voronoiCell Ls) (isCompact_voronoiCell Ls) hsymm hint hvol hn1
      (MathlibExt.ConvexGeometry.exists_ellNorm_mul_ellNorm_innerPolar_le _
        (convex_voronoiCell Ls) (isCompact_voronoiCell Ls) hsymm hint hn1)
    rw [hE] at hge
    exact hge.trans (gaussMass_image_le_of_isGaussIsotropic _ (convex_voronoiCell Ls)
      (isCompact_voronoiCell Ls) hsymm ⟨0, hint⟩ hs hiso A hA)
  · -- boundary case: split along a primitive sublattice of determinant one
    set W := span ℝ (L' : Set E) with hW
    have hL'd : DiscreteTopology L' := discreteTopology_of_le hp.1
    set L₁ := L'.comap (W.subtype.restrictScalars ℤ) with hL₁
    set L₂ := (quotLattice Ls L').comap (Wᗮ.subtype.restrictScalars ℤ) with hL₂
    have : DiscreteTopology L₁ := discreteTopology_comap_subtype _ L'
    have : IsZLattice ℝ L₁ := isZLattice_comap_span L'
    have : DiscreteTopology (quotLattice Ls L') := discreteTopology_quotLattice hp
    have : DiscreteTopology L₂ := discreteTopology_comap_subtype _ _
    have : IsZLattice ℝ L₂ := isZLattice_comap_quotLattice hp
    have hst₁ : IsStable L₁ := IsStable.comap_span hLs hp.1 hdet
    have hst₂ : IsStable L₂ := IsStable.comap_quotLattice hLs hp hdet
    have hdimW : finrank ℝ W = finrank ℤ L' := (finrank_eq_finrank_span L').symm
    have hdimWp : finrank ℝ Wᗮ = n - finrank ℤ L' := by
      have := Submodule.finrank_add_finrank_orthogonal W
      omega
    set d := finrank ℤ L' with hd
    have hdn' : d < n := hE ▸ hdn
    have h₁ := ih d hdn' W hdimW L₁ hst₁
    have h₂ := ih (n - d) (by omega) Wᗮ hdimWp L₂ hst₂
    have hb₁ : Metric.closedBall (0 : W) (1 / 2) ⊆ voronoiCell L₁ :=
      closedBall_subset_voronoiCell fun _ hy h0 ↦ one_le_norm_of_isStable hst₁ hy h0
    have hb₂ : Metric.closedBall (0 : Wᗮ) (1 / 2) ⊆ voronoiCell L₂ :=
      closedBall_subset_voronoiCell fun _ hy h0 ↦ one_le_norm_of_isStable hst₂ hy h0
    have g₁ := MathlibExt.GaussianMeasure.gaussMass_dilate_ge (voronoiCell L₁)
      (convex_voronoiCell L₁) (isClosed_voronoiCell L₁) (by norm_num : (0 : ℝ) < 1 / 2) hb₁
      (revMinkParam_pos d) (sub_nonneg.mpr (revMinkParam_le hd0 hdn'.le)) h₁
    have g₂ := MathlibExt.GaussianMeasure.gaussMass_dilate_ge (voronoiCell L₂)
      (convex_voronoiCell L₂) (isClosed_voronoiCell L₂) (by norm_num : (0 : ℝ) < 1 / 2) hb₂
      (revMinkParam_pos (n - d))
      (sub_nonneg.mpr (revMinkParam_le (Nat.sub_pos_of_lt hdn') (Nat.sub_le n d))) h₂
    have e2 : ∀ x : ℝ, 2 * (1 / 2) * x = x := fun x ↦ by ring
    rw [add_sub_cancel, e2] at g₁ g₂
    exact (two_thirds_le_mul_of_boundary hd0 hdn' g₁ g₂).trans
      (gaussMass_voronoiCell_mul_le Ls L' hp hs)

/-- **Reverse Minkowski theorem in an inner product space.** Let $E$ be a real inner product space
of finite dimension $n$ and $L \subseteq E$ a full-rank lattice, that is, a discrete
$\mathbb{Z}$-submodule of $E$ whose real span is $E$, such that every subgroup $L' \subseteq L$ has
determinant $\det(L') \ge 1$. Let $t = 10(\log n + 2)$, with the natural logarithm and the
convention $\log 0 = 0$. Then $\rho_{1/t}(L) = \sum_{y \in L} e^{-\pi t^2 \|y\|^2} \le 3/2$, where a
sum that does not converge is given the value $0$.

The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis $b_1, \dots, b_k$ is
$\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has determinant $1$), and a
$\mathbb{Z}$-submodule that is not discrete is given determinant $0$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Theorem 1.2 (not read; unverified). -/
theorem latticeMass_le_three_halves (n : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = n)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : ∀ L' : Submodule ℤ E, L' ≤ L → 1 ≤ latticeDet L') :
    latticeMass (1 / revMinkParam n) L ≤ 3 / 2 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hs : 0 < 1 / revMinkParam n := one_div_pos.mpr (revMinkParam_pos n)
  obtain ⟨M, _, _, hM, hLM⟩ := exists_isStable_latticeMass_le L h hs
  have hg := gaussMass_voronoiCell_ge_of_isStable n E hE M hM
  have hc := latticeMass_mul_gaussMass_voronoiCell_le M hs
  have hm : 0 ≤ latticeMass (1 / revMinkParam n) M :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  refine hLM.trans ?_
  nlinarith

end MathlibExt.GeometryOfNumbers
