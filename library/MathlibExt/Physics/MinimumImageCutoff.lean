/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Cut-off restriction of the minimum image convention

For a discrete full-rank lattice `Λ` in Euclidean `d`-space with `d ≥ 1`, the first
minimum `ZLattice.firstMinimum Λ` is positive and is attained by a nonzero lattice vector.
For a cut-off radius `r_c` with `0 < r_c < λ / 2`, at most one periodic image `y + v`
with `v ∈ Λ` lies in the closed ball of radius `r_c` about `x`, and any such image is
strictly closer to `x` than every other image, so it is the unique nearest image. For a
rectangular box with positive edge lengths `L i`, the first minimum equals
`sInf (Set.range L)`. For `0 < r_c < sInf (Set.range L) / 2`, at most one image lies
in the closed cut-off ball, and any such image is strictly the nearest.

## Main results

- `MathlibExt.Physics.minimumImage_cutoffRestriction`: the general and rectangular cut-off
  restrictions stated above.

## References

- H. Bennett and C. Peikert, *Hardness of Bounded Distance Decoding on Lattices in ℓₚ
  Norms*, CCC 2020, LIPIcs 169, Article 36, Section 1, p. 36:2,
  doi:10.4230/LIPIcs.CCC.2020.36.
- GROMACS development team, *GROMACS Reference Manual*, version 2026.4, Algorithms,
  “Periodic boundary conditions”, “Cut-off restrictions”.
-/

namespace MathlibExt.Physics.MinimumImageCutoff

/-- Uniqueness of a periodic image in the cut-off ball: if every nonzero vector of `Λ`
has norm at least `lam` and `2 * r_c < lam`, then two images in the closed `r_c`-ball
about `x` coincide, since their difference is a lattice vector shorter than `lam`. -/
private theorem image_unique_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    (Λ : Submodule ℤ E) (r_c lam : ℝ)
    (hlow : ∀ v ∈ Λ, v ≠ 0 → lam ≤ ‖v‖) (hr : 2 * r_c < lam)
    (x y : E) (v : E) (hv : v ∈ Λ) (w : E) (hw : w ∈ Λ)
    (h1 : dist x (y + v) ≤ r_c) (h2 : dist x (y + w) ≤ r_c) : v = w := by
  by_contra hne
  have hvw : v - w ∈ Λ := Λ.sub_mem hv hw
  have hne' : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hle := hlow _ hvw hne'
  have hdist : dist (y + v) (y + w) ≤ 2 * r_c := by
    calc dist (y + v) (y + w) ≤ dist (y + v) x + dist x (y + w) := dist_triangle _ _ _
      _ = dist x (y + v) + dist x (y + w) := by rw [dist_comm (y + v) x]
      _ ≤ r_c + r_c := add_le_add h1 h2
      _ = 2 * r_c := (two_mul _).symm
  have heq : dist (y + v) (y + w) = ‖v - w‖ := by
    rw [dist_eq_norm, add_sub_add_comm, sub_self, zero_add]
  rw [heq] at hdist
  linarith

/-- Strict closeness of the image in the cut-off ball: under the hypotheses of
`MathlibExt.Physics.MinimumImageCutoff.image_unique_of_mem_ball`, an image in the ball
is nearer to `x` than every other image, since a nearer-or-equal image would also lie
in the ball and hence coincide with it. -/
private theorem image_strict_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    (Λ : Submodule ℤ E) (r_c lam : ℝ)
    (hlow : ∀ v ∈ Λ, v ≠ 0 → lam ≤ ‖v‖) (hr : 2 * r_c < lam)
    (x y : E) (v : E) (hv : v ∈ Λ) (h1 : dist x (y + v) ≤ r_c)
    (w : E) (hw : w ∈ Λ) (hne : w ≠ v) : dist x (y + v) < dist x (y + w) := by
  refine lt_of_not_ge fun hcon => hne ?_
  exact image_unique_of_mem_ball Λ r_c lam hlow hr x y w hw v hv (le_trans hcon h1) h1

/-- A nonzero coordinate vector is a nonzero element of Euclidean space. -/
private theorem toLp_single_ne_zero (d : ℕ) (i : Fin d) (c : ℝ) (hc : c ≠ 0) :
    WithLp.toLp 2 (Pi.single i c) ≠ (0 : EuclideanSpace ℝ (Fin d)) := by
  intro h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i) h
  rw [PiLp.toLp_apply, Pi.single_eq_same, PiLp.zero_apply] at h2
  exact hc h2

/-- A lattice spanning a positive-dimensional space contains a nonzero vector: otherwise
it is `⊥`, but its real span is `⊤`, and the two cannot agree on a nonzero vector. -/
private theorem exists_ne_zero_mem (d : ℕ) (hd : 0 < d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : ∃ v ∈ Λ, v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hbot : Λ = ⊥ := (Submodule.eq_bot_iff Λ).mpr hcon
  have hspan := IsZLattice.span_top (K := ℝ) (L := Λ)
  rw [hbot] at hspan
  have hbotspan : Submodule.span ℝ
      (↑(⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) = ⊥ := by
    have h0 : (↑(⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) = {0} := by
      ext x
      simp
    rw [h0]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  rw [hbotspan] at hspan
  have hw : WithLp.toLp 2 (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) ≠
      (0 : EuclideanSpace ℝ (Fin d)) :=
    toLp_single_ne_zero d ⟨0, hd⟩ 1 one_ne_zero
  have hwmem : WithLp.toLp 2 (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) ∈
      (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    rw [hspan]
    exact Submodule.mem_top
  exact hw ((Submodule.mem_bot ℝ).mp hwmem)

/-- Positivity of the first minimum: discreteness isolates `0` in `Λ` by some radius
`ε > 0`, so `ε` lower-bounds the norms of nonzero lattice vectors and hence the infimum. -/
private theorem firstMinimum_pos (d : ℕ) (hd : 0 < d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : 0 < ZLattice.firstMinimum Λ := by
  obtain ⟨U, hUopen, hUeq⟩ :=
    isOpen_induced_iff.mp (isOpen_discrete ({(0 : Λ)} : Set Λ))
  have h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := by
    have hmem : (0 : Λ) ∈ (Subtype.val ⁻¹' U) := by
      rw [hUeq]
      rfl
    exact hmem
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hUopen _ h0U
  have hlow : ∀ v ∈ Λ, v ≠ 0 → ε ≤ ‖v‖ := by
    intro v hv hne
    by_contra hlt
    push Not at hlt
    have hmem : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hlt
    have hvU : v ∈ U := hball hmem
    have hsing : (⟨v, hv⟩ : Λ) ∈ ({(0 : Λ)} : Set Λ) := by
      rw [← hUeq]
      exact hvU
    have hsing2 : v = 0 :=
      congrArg Subtype.val (Set.mem_singleton_iff.mp hsing)
    exact hne hsing2
  have hTne : ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ''
      {x | x ∈ Λ ∧ x ≠ 0}).Nonempty := by
    obtain ⟨v, hv, hne⟩ := exists_ne_zero_mem d hd Λ
    exact ⟨‖v‖, v, ⟨hv, hne⟩, rfl⟩
  have hle : ε ≤ ZLattice.firstMinimum Λ := by
    unfold ZLattice.firstMinimum
    refine le_csInf hTne ?_
    rintro b ⟨v, ⟨hv, hne⟩, rfl⟩
    exact hlow v hv hne
  linarith

/-- The first minimum is attained: the nonzero lattice vectors in the closed ball of
radius `λ + 1` form a finite nonempty set, and a norm-minimizer there has norm `λ`,
since any smaller value would come from a yet smaller vector in the set. -/
private theorem firstMinimum_attained (d : ℕ) (hd : 0 < d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = ZLattice.firstMinimum Λ := by
  set lam : ℝ := ZLattice.firstMinimum Λ
  set T : Set ℝ := (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ''
    {x | x ∈ Λ ∧ x ≠ 0} with hTdef
  have hbdd : BddBelow T := by
    rw [hTdef]
    exact ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩
  have hTne : T.Nonempty := by
    rw [hTdef]
    obtain ⟨v, hv, hne⟩ := exists_ne_zero_mem d hd Λ
    exact ⟨‖v‖, v, ⟨hv, hne⟩, rfl⟩
  obtain ⟨b, hbT, hb⟩ := (csInf_lt_iff hbdd hTne).mp (lt_add_one lam)
  rw [hTdef] at hbT
  obtain ⟨v₀, ⟨hv₀Λ, hv₀ne⟩, rfl⟩ := hbT
  have hb' : ‖v₀‖ < lam + 1 := hb
  have : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
  have hΛclosed : IsClosed (↑Λ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  have : DiscreteTopology (↑Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (DiscreteTopology Λ)
  have hdiscΛ : IsDiscrete (↑Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  have := FiniteDimensional.proper_real (EuclideanSpace ℝ (Fin d))
  have hfin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (lam + 1) ∩ ↑Λ).Finite :=
    Metric.finite_isBounded_inter_isClosed hdiscΛ Metric.isBounded_closedBall hΛclosed
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (lam + 1) ∩ ↑Λ) \ {0} with hSdef
  have hSfin : S.Finite := by
    rw [hSdef]
    refine hfin.subset ?_
    intro x hx
    exact hx.1
  have hv₀S : v₀ ∈ S := by
    rw [hSdef]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, hv₀Λ⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt hb'
    · simpa using hv₀ne
  have hSne : S.Nonempty := ⟨v₀, hv₀S⟩
  obtain ⟨v₁, hv₁S, hmin⟩ := Set.exists_min_image S (fun x => ‖x‖) hSfin hSne
  have hv₁ne : v₁ ≠ 0 := by
    have h2mem : v₁ ∈ S := hv₁S
    rw [hSdef] at h2mem
    simpa using h2mem.2
  have hv₁Λ : v₁ ∈ Λ := by
    have h2mem : v₁ ∈ S := hv₁S
    rw [hSdef] at h2mem
    exact h2mem.1.2
  have hv₁T : ‖v₁‖ ∈ T := by
    rw [hTdef]
    exact ⟨v₁, ⟨hv₁Λ, hv₁ne⟩, rfl⟩
  have h1 : lam ≤ ‖v₁‖ := csInf_le hbdd hv₁T
  have h2 : ‖v₁‖ ≤ lam := by
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hbT, hb⟩ := (csInf_lt_iff hbdd hTne).mp hlt
    rw [hTdef] at hbT
    obtain ⟨v, ⟨hvΛ, hvne⟩, rfl⟩ := hbT
    have hb'' : ‖v‖ < ‖v₁‖ := hb
    have hvS : v ∈ S := by
      rw [hSdef]
      refine ⟨?_, ?_⟩
      · refine ⟨?_, hvΛ⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hb''.trans_le ((hmin v₀ hv₀S).trans hb'.le)).le
      · simpa using hvne
    have hle : ‖v₁‖ ≤ ‖v‖ := hmin v hvS
    linarith
  exact ⟨v₁, hv₁Λ, hv₁ne, le_antisymm h2 h1⟩

/-- Coordinates of a rectangular-lattice vector: the `j`-th coordinate of
`∑ i, c i • g i` is `(c j : ℝ) * L j`, since only the `j`-th generator can
have a nonzero `j`-th coordinate. -/
private theorem rect_coord (d : ℕ) (L : Fin d → ℝ) (c : Fin d → ℤ) (j : Fin d) :
    (∑ i, c i • WithLp.toLp 2 (Pi.single i (L i))).ofLp j = (c j : ℝ) * L j := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  have h1 : ∀ b ∈ Finset.univ, b ≠ j →
      ((c b • WithLp.toLp 2 (Pi.single (M := fun _ : Fin d => ℝ) b (L b))).ofLp j) = 0 := by
    intro b _ hbne
    have h0 : Pi.single (M := fun _ : Fin d => ℝ) b (L b) j = (0 : ℝ) :=
      Pi.single_eq_of_ne (Ne.symm hbne) _
    rw [PiLp.smul_apply, PiLp.toLp_apply, h0]
    simp
  have hsum : (∑ i, ((c i • WithLp.toLp 2 (Pi.single i (L i))).ofLp j)) =
      ((c j • WithLp.toLp 2 (Pi.single (M := fun _ : Fin d => ℝ) j (L j))).ofLp j) :=
    Finset.sum_eq_single j h1 (fun hj => absurd (Finset.mem_univ j) hj)
  rw [hsum, PiLp.smul_apply, PiLp.toLp_apply, Pi.single_eq_same]
  exact zsmul_eq_mul _ _

/-- A Euclidean norm bounds each coordinate. -/
private theorem norm_ge_coord (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ‖v.ofLp j‖ ≤ ‖v‖ := by
  have hle : ‖v.ofLp j‖ ^ 2 ≤ ∑ i, ‖v.ofLp i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (‖v.ofLp i‖)) (Finset.mem_univ j)
  have hsqrt : ‖v.ofLp j‖ ≤ √(∑ i, ‖v.ofLp i‖ ^ 2) := by
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  rw [EuclideanSpace.norm_eq]
  exact hsqrt

/-- Every nonzero vector of a rectangular lattice is at least as long as the least edge:
a nonzero vector has a nonzero coordinate `(c j : ℝ) * L j` with `c j ≠ 0`, hence
`|c j| ≥ 1`, and the norm bounds that coordinate. -/
private theorem rect_mem_lower_bound (d : ℕ) (L : Fin d → ℝ)
    (hL : ∀ i, 0 < L i) (v : EuclideanSpace ℝ (Fin d))
    (hv : v ∈ Submodule.span ℤ
      (Set.range (fun i : Fin d => WithLp.toLp 2 (Pi.single i (L i)))))
    (hne : v ≠ 0) : sInf (Set.range L) ≤ ‖v‖ := by
  have hbddL : BddBelow (Set.range L) := ⟨0, by rintro _ ⟨i, rfl⟩; exact (hL i).le⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  have hex : ∃ j, v.ofLp j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    have h1 : v.ofLp = (0 : Fin d → ℝ) := funext hcon
    calc v = WithLp.toLp 2 v.ofLp := (WithLp.toLp_ofLp 2 v).symm
      _ = WithLp.toLp 2 (0 : Fin d → ℝ) := by rw [h1]
      _ = 0 := WithLp.toLp_zero 2
  obtain ⟨j, hj⟩ := hex
  have hcoord : v.ofLp j = (c j : ℝ) * L j := by
    have h := rect_coord d L c j
    rw [hc] at h
    exact h
  have hcj : c j ≠ 0 := by
    intro hcon
    apply hj
    rw [hcoord, hcon]
    simp
  have habs : (1 : ℝ) ≤ |(c j : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |c j| := Int.one_le_abs hcj
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|c j| : ℤ) : ℝ) := by exact_mod_cast h1
    rw [Int.cast_abs] at h2
    simpa using h2
  have hLj : sInf (Set.range L) ≤ L j := csInf_le hbddL (Set.mem_range_self j)
  have hnorm1 : |(c j : ℝ)| * L j ≤ ‖v‖ := by
    have h1 : ‖v.ofLp j‖ ≤ ‖v‖ := norm_ge_coord d v j
    rw [Real.norm_eq_abs, hcoord, abs_mul, abs_of_nonneg (hL j).le] at h1
    exact h1
  calc sInf (Set.range L) ≤ L j := hLj
    _ = 1 * L j := (one_mul _).symm
    _ ≤ |(c j : ℝ)| * L j := mul_le_mul_of_nonneg_right habs (hL j).le
    _ ≤ ‖v‖ := hnorm1

/-- The first minimum of a rectangular lattice is the least edge length: every nonzero
lattice vector has norm at least `sInf (Set.range L)`, and a generator attains it. -/
private theorem rect_firstMinimum_eq (d : ℕ) (hd : 0 < d) (L : Fin d → ℝ)
    (hL : ∀ i, 0 < L i) :
    ZLattice.firstMinimum
        (Submodule.span ℤ (Set.range (fun i : Fin d => WithLp.toLp 2 (Pi.single i (L i))))) =
      sInf (Set.range L) := by
  have hfinL : (Set.range L).Finite := Set.finite_range L
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hneL : (Set.range L).Nonempty := Set.range_nonempty L
  obtain ⟨j₀, hj₀⟩ := Set.Nonempty.csInf_mem hneL hfinL
  have hmem_g : WithLp.toLp 2 (Pi.single j₀ (L j₀)) ∈
      Submodule.span ℤ (Set.range (fun i : Fin d => WithLp.toLp 2 (Pi.single i (L i)))) :=
    Submodule.subset_span (Set.mem_range_self j₀)
  have hne_g : WithLp.toLp 2 (Pi.single j₀ (L j₀)) ≠ (0 : EuclideanSpace ℝ (Fin d)) :=
    toLp_single_ne_zero d j₀ (L j₀) (ne_of_gt (hL j₀))
  have hnorm_g : ‖(WithLp.toLp 2 (Pi.single j₀ (L j₀)) :
      EuclideanSpace ℝ (Fin d))‖ = L j₀ := by
    change ‖(PiLp.single 2 j₀ (L j₀) : EuclideanSpace ℝ (Fin d))‖ = L j₀
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (hL j₀)]
  have hbddT : BddBelow ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) '' {x |
      x ∈ Submodule.span ℤ (Set.range (fun i : Fin d => WithLp.toLp 2 (Pi.single i (L i)))) ∧
      x ≠ 0}) := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩
  have hTne : ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) '' {x |
      x ∈ Submodule.span ℤ (Set.range (fun i : Fin d => WithLp.toLp 2 (Pi.single i (L i)))) ∧
      x ≠ 0}).Nonempty :=
    ⟨_, _, ⟨hmem_g, hne_g⟩, rfl⟩
  apply le_antisymm
  · unfold ZLattice.firstMinimum
    refine csInf_le hbddT ?_
    rw [← hj₀, ← hnorm_g]
    exact ⟨_, ⟨hmem_g, hne_g⟩, rfl⟩
  · unfold ZLattice.firstMinimum
    refine le_csInf hTne ?_
    rintro b ⟨v, ⟨hv, hne⟩, rfl⟩
    exact rect_mem_lower_bound d L hL v hv hne

end MathlibExt.Physics.MinimumImageCutoff

namespace MathlibExt.Physics

/-- **Cut-off restriction of the minimum image convention.** Let `Λ` be a discrete,
full-rank lattice in Euclidean `d`-space, where `d ≥ 1`, and write `λ = ZLattice.firstMinimum Λ`.
The first minimum is positive and is attained by a nonzero lattice vector. For `r_c > 0` and
`r_c < λ / 2`, at most one periodic image `y + v`, with `v ∈ Λ`, lies in the closed ball of
radius `r_c` about `x`. If an image lies in that ball, it is strictly closer than every other
image, so it is the unique nearest image, including exclusion of distance ties.

The relative decoding radius `r_c / λ` is less than `1 / 2`. For a rectangular box with
positive edge lengths `L i`, the lattice is the integer span of the coordinate vectors
`L i • eᵢ`, and its first minimum is `minᵢ L i`. For `r_c > 0` and `r_c < (minᵢ L i) / 2`, at
most one periodic image of `y` lies in the closed ball of radius `r_c` about `x`, and an image in
that ball is strictly closer than every other image. The finite minimum is written
`sInf (Set.range L)`.

Sources: H. Bennett and C. Peikert, *Hardness of Bounded Distance Decoding on Lattices in
ℓₚ Norms*, CCC 2020, LIPIcs 169, Article 36, Section 1, p. 36:2,
doi:10.4230/LIPIcs.CCC.2020.36; GROMACS development team, *GROMACS Reference Manual*,
version 2026.4, Algorithms, “Periodic boundary conditions”, “Cut-off restrictions”. -/
public theorem minimumImage_cutoffRestriction (d : ℕ) (hd : 0 < d) :
    let cutoffImages : Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ → Prop := fun Λ r_c =>
      ∀ x y : EuclideanSpace ℝ (Fin d),
        (∀ v ∈ Λ, ∀ w ∈ Λ,
          dist x (y + v) ≤ r_c → dist x (y + w) ≤ r_c → v = w) ∧
        (∀ v ∈ Λ, dist x (y + v) ≤ r_c → ∀ w ∈ Λ, w ≠ v →
          dist x (y + v) < dist x (y + w))
    (∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
        [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      0 < ZLattice.firstMinimum Λ ∧
      (∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = ZLattice.firstMinimum Λ) ∧
      ∀ r_c : ℝ, 0 < r_c → r_c < ZLattice.firstMinimum Λ / 2 →
        r_c / ZLattice.firstMinimum Λ < 1 / 2 ∧ cutoffImages Λ r_c) ∧
    ∀ (L : Fin d → ℝ), (∀ i, 0 < L i) →
      let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℤ (Set.range (fun i : Fin d => WithLp.toLp 2 (Pi.single i (L i))))
      ZLattice.firstMinimum Λ = sInf (Set.range L) ∧
      ∀ r_c : ℝ, 0 < r_c → r_c < sInf (Set.range L) / 2 → cutoffImages Λ r_c
    := by
  intro cutoffImages
  refine ⟨?_, ?_⟩
  · intro Λ _ _
    refine ⟨?_, ?_, ?_⟩
    · exact MathlibExt.Physics.MinimumImageCutoff.firstMinimum_pos d hd Λ
    · exact MathlibExt.Physics.MinimumImageCutoff.firstMinimum_attained d hd Λ
    · intro r_c _hr0 hr
      have hlam : 0 < ZLattice.firstMinimum Λ :=
        MathlibExt.Physics.MinimumImageCutoff.firstMinimum_pos d hd Λ
      have hdiv : r_c / ZLattice.firstMinimum Λ < 1 / 2 := by
        rw [div_lt_iff₀ hlam]
        linarith
      refine ⟨hdiv, ?_⟩
      have hbdd : BddBelow ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ''
          {x | x ∈ Λ ∧ x ≠ 0}) :=
        ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩
      have hlow : ∀ v ∈ Λ, v ≠ 0 → ZLattice.firstMinimum Λ ≤ ‖v‖ := by
        intro v hv hne
        exact csInf_le hbdd ⟨v, ⟨hv, hne⟩, rfl⟩
      have hr2 : 2 * r_c < ZLattice.firstMinimum Λ := by linarith
      intro x y
      refine ⟨?_, ?_⟩
      · intro v hv w hw h1 h2
        exact MathlibExt.Physics.MinimumImageCutoff.image_unique_of_mem_ball Λ r_c _
          hlow hr2 x y v hv w hw h1 h2
      · intro v hv h1 w hw hne
        exact MathlibExt.Physics.MinimumImageCutoff.image_strict_of_mem_ball Λ r_c _
          hlow hr2 x y v hv h1 w hw hne
  · intro L hL Λ
    refine ⟨?_, ?_⟩
    · exact MathlibExt.Physics.MinimumImageCutoff.rect_firstMinimum_eq d hd L hL
    · intro r_c _hr0 hr
      have hlow : ∀ v ∈ Λ, v ≠ 0 → sInf (Set.range L) ≤ ‖v‖ := by
        intro v hv hne
        exact MathlibExt.Physics.MinimumImageCutoff.rect_mem_lower_bound d L hL v hv hne
      have hr2 : 2 * r_c < sInf (Set.range L) := by linarith
      intro x y
      refine ⟨?_, ?_⟩
      · intro v hv w hw h1 h2
        exact MathlibExt.Physics.MinimumImageCutoff.image_unique_of_mem_ball Λ r_c _
          hlow hr2 x y v hv w hw h1 h2
      · intro v hv h1 w hw hne
        exact MathlibExt.Physics.MinimumImageCutoff.image_strict_of_mem_ball Λ r_c _
          hlow hr2 x y v hv h1 w hw hne

end MathlibExt.Physics
