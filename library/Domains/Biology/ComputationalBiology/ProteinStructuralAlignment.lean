/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Optimization.LowOrderValue
public import CSLibExt.Algorithms.Lean.DynamicProgramming.AffineAlignment
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Data.Fintype.Pi

/-!
# Protein structural alignment as low order value optimization

Martínez, Andreani and Martínez cast the structural alignment of two proteins `A` and `B`, given
by the coordinates of their `Cα` atoms, as low order value optimization (LOVO): each admissible
correspondence between the atoms of `A` and those of `B` has a smooth score as a function of the
rigid-body displacement of `B`, and alignment maximizes the best score over the finitely many
correspondences. This file models proteins as lists of points of `ℝ³` (`Position`) and
displacements as affine isometries of `ℝ³`, read through any parametrization
`ρ : E → (ℝ³ ≃ᵃⁱ ℝ³)`: the statements hold for every such parametrization, so in particular for
rotations followed by translations (reflections are not excluded). The LOVO envelopes, active
sets and the two-step scheme are those of `MathlibExt.Analysis.Optimization.LowOrderValue`.

* **STRUCTAL score**: `∑ 20 / (1 + (d / 2.24)²) - 10 n_g` over the aligned pairs of an
  alignment, where `d` is the distance between corresponding atoms and `n_g` the number of gaps
  (`pairScore`, `gapCount`, `structalScore`). The correspondences of the dynamic-programming
  method (DP-LS) are the alignments of the two index sequences, which are bijective and monotone
  (`Correspondence`, `dpScores`). A gap is a maximal run of gap columns of one kind: `n_g` is
  minus the affine-gap score `affineScore` with gap-open cost `-1` and gap-extend cost `0`
  (`gapCount_eq_neg_affineScore`).
* **Non-bijective correspondences** of the NB-LS method: maps from the atoms of `A` to the atoms
  of `B`, scored by the STRUCTAL pair sum (`nbScore`, `nbScores`); `IsNearest` maps each atom of
  `A` to a nearest atom of `B`.
* **Procrustes superposition**: a displacement minimizing the sum of squared distances of
  corresponding atoms (`sumSqDist`, `IsProcrustesSuperposition`).

## Main results

* `contDiff_dpScores`, `contDiff_nbScores`: for a smooth parametrization of the displacements
  every correspondence has a smooth score, so the alignment objective is the upper envelope of
  finitely many smooth functions.
* `isGreatest_lovoMax_dpScores`: the LOVO objective `lovoMax (dpScores a b ρ) x` is the best
  STRUCTAL score over all bijective monotone correspondences at the displacement `ρ x`.
* `IsNearest.score_le`, `IsNearest.nbScore_le`: among all non-bijective correspondences, a
  nearest-atom correspondence maximizes every score of the distance vector that increases as the
  distances decrease; the STRUCTAL pair sum is one such score.
* `mem_activeMax_nbScores_iff`, `exists_isNearest`: when `B` has an atom, the active
  non-bijective correspondences at a displacement are exactly the nearest-atom correspondences,
  and one exists.
* `structalScore_diagonal`: a perfect alignment of a structure with itself scores `20 n`.
* `exists_isProcrustesSuperposition_lt_structalScore`: for two atoms in each protein and one
  correspondence, a translation minimizes the sum of squared distances over all affine
  isometries, yet another displacement has a strictly larger STRUCTAL score for the same
  correspondence: the Procrustes step optimizes a different objective.

The dynamic program that computes an optimal bijective correspondence, the fast algorithm for
the nearest-atom correspondence, the line-search Newton step and the convergence of the source's
Algorithm A1 are not formalized here.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
sections "Results and Discussion" and "Algorithms".
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ProteinStructuralAlignment

open Cslib.Algorithms.Lean MathlibExt.Analysis.Optimization.LowOrderValue

/-- **Atom positions.** Coordinates of `Cα` atoms: points of Euclidean space $\mathbb{R}^3$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
abbrev Position : Type := EuclideanSpace ℝ (Fin 3)

/-- **STRUCTAL pair score.** An aligned pair of atoms at distance $d$ scores
$20 / (1 + (d / 2.24)^2)$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1). -/
noncomputable def pairScore (d : ℝ) : ℝ :=
  20 / (1 + (d / 2.24) ^ 2)

/-- **STRUCTAL pair scores are positive.** $0 < 20 / (1 + (d / 2.24)^2)$ for every real $d$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1). -/
theorem pairScore_pos (d : ℝ) : 0 < pairScore d := by
  unfold pairScore; positivity

/-- **STRUCTAL pair scores are at most 20.** $20 / (1 + (d / 2.24)^2) \le 20$ for every real $d$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1). -/
theorem pairScore_le_twenty (d : ℝ) : pairScore d ≤ 20 := by
  unfold pairScore
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (d / 2.24)]

/-- **Coincident atoms score 20.** The pair score at distance $0$ is $20$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1). -/
theorem pairScore_zero : pairScore 0 = 20 := by
  norm_num [pairScore]

/-- **The pair score decreases with the distance.** For $0 \le d \le d'$, the pair score at $d'$ is
at most the pair score at $d$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
theorem pairScore_le_pairScore {d d' : ℝ} (hd : 0 ≤ d) (h : d ≤ d') :
    pairScore d' ≤ pairScore d := by
  unfold pairScore
  have : (d / 2.24) ^ 2 ≤ (d' / 2.24) ^ 2 := by
    gcongr
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

/-- **The pair score strictly decreases with the distance.** For $0 \le d < d'$, the pair score at
$d'$ is smaller than the pair score at $d$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
theorem pairScore_lt_pairScore {d d' : ℝ} (hd : 0 ≤ d) (h : d < d') :
    pairScore d' < pairScore d := by
  unfold pairScore
  have : (d / 2.24) ^ 2 < (d' / 2.24) ^ 2 := by
    gcongr
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

section Gaps

variable {α : Type*}

/-- **Gap count from a gap state.** The number of gaps of an alignment read from the left with the
kind of the previous column given by a gap state, as in the affine-gap score `affineScoreAux`: a
column pairing a letter with a gap opens a gap unless the previous column was a gap of the same
kind; a column with two letters, or with two gaps (which no valid alignment has), resets the
state.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1). -/
def gapCountAux : Alignment α → GapState → ℕ
  | [], _ => 0
  | (some _, some _) :: A, _ => gapCountAux A .none
  | (some _, none) :: A, p => (if p = .gapX then 0 else 1) + gapCountAux A .gapX
  | (none, some _) :: A, p => (if p = .gapY then 0 else 1) + gapCountAux A .gapY
  | (none, none) :: A, _ => gapCountAux A .none

/-- **Number of gaps.** $n_g$, the number of maximal runs of consecutive gap columns of one kind
(a run of gaps in the second sequence or a run of gaps in the first) of an alignment, counted
from the left with no open gap.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1). -/
def gapCount (A : Alignment α) : ℕ :=
  gapCountAux A .none

/-- **Gaps are affine-gap openings.** The number of gaps of an alignment is minus its affine-gap
score with zero substitution scores, gap-open cost $-1$ and gap-extend cost $0$: counting gaps
scores every run of gap columns by its opening alone.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1). -/
theorem gapCount_eq_neg_affineScore (A : Alignment α) :
    (gapCount A : ℤ) = -affineScore (fun _ _ => 0) (-1) 0 A := by
  suffices h : ∀ (A : Alignment α) (p : GapState),
      (gapCountAux A p : ℤ) = -affineScoreAux (fun _ _ => 0) (-1) 0 A p from h A .none
  intro A
  induction A with
  | nil => intro p; simp [gapCountAux, affineScoreAux]
  | cons c A ih =>
    intro p
    rcases c with ⟨_ | a, _ | b⟩ <;> cases p <;>
      simp [gapCountAux, affineScoreAux, gapCost, ih] <;> ring

end Gaps

section Bijective

/-- **Score of an alignment column.** For proteins $a$ and $b$ (lists of atom positions) and a
displacement $g$ of $b$, a column pairing atom $i$ of $a$ with atom $j$ of $b$ scores
$20 / (1 + (d / 2.24)^2)$ with $d$ the distance from $a_i$ to $g(b_j)$; gap columns, and indices
outside the proteins, score $0$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1). -/
noncomputable def matchScore (a b : List Position) (g : Position → Position) :
    Option ℕ × Option ℕ → ℝ
  | (some i, some j) =>
      match a[i]?, b[j]? with
      | some p, some q => pairScore (dist p (g q))
      | _, _ => 0
  | _ => 0

/-- **STRUCTAL score.** For proteins $a$ and $b$, a displacement $g$ of $b$ and an alignment $A$
of their atom indices, $\sum 20 / (1 + (d / 2.24)^2) - 10 n_g$, the sum over the aligned pairs
of $A$, with $d$ the distance between the atoms after displacement and $n_g$ the number of gaps
of $A$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1). -/
noncomputable def structalScore (a b : List Position) (g : Position → Position)
    (A : Alignment ℕ) : ℝ :=
  (A.map (matchScore a b g)).sum - 10 * gapCount A

/-- **Bijective monotone correspondences.** The alignments of the index sequences
$0, \dots, m - 1$ and $0, \dots, n - 1$ of two proteins with $m$ and $n$ atoms: each pairs atoms
one to one and in chain order. These are the correspondences of the DP-LS method.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)", on the
dynamic-programming correspondence. -/
def Correspondence (m n : ℕ) : Type :=
  {A : Alignment ℕ // IsAlignment A (List.range m) (List.range n)}

/-- There are finitely many bijective monotone correspondences. -/
instance (m n : ℕ) : Fintype (Correspondence m n) :=
  Fintype.subtype (alignments (List.range m) (List.range n)).toFinset fun A => by
    rw [List.mem_toFinset, mem_alignments]

/-- **All-gap alignment.** Every atom of the first protein against a gap, then every atom of the
second protein against a gap.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm". -/
def gapAlignment (m n : ℕ) : Alignment ℕ :=
  (List.range m).map (fun i => (some i, none)) ++ (List.range n).map fun j => (none, some j)

/-- **The all-gap alignment is an alignment.** It is an alignment of the index sequences
$0, \dots, m - 1$ and $0, \dots, n - 1$, so every pair of proteins has a bijective monotone
correspondence.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm". -/
theorem isAlignment_gapAlignment (m n : ℕ) :
    IsAlignment (gapAlignment m n) (List.range m) (List.range n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [gapAlignment, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp
  · simp [gapAlignment, List.filterMap_append, List.filterMap_map]
  · simp [gapAlignment, List.filterMap_append, List.filterMap_map]

/-- Every pair of proteins has a bijective monotone correspondence: the all-gap alignment. -/
instance (m n : ℕ) : Nonempty (Correspondence m n) :=
  ⟨⟨gapAlignment m n, isAlignment_gapAlignment m n⟩⟩

variable {E : Type*}

/-- **Scores of the bijective correspondences.** For proteins $a$ and $b$ and a parametrization
$\rho$ of the displacements of $b$, the score of the correspondence $A$ at the parameter $x$ is
the STRUCTAL score of $A$ after displacing $b$ by $\rho(x)$: the functions $f_A$ whose upper
envelope is the objective of protein alignment as low order value optimization.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
noncomputable def dpScores (a b : List Position) (ρ : E → Position ≃ᵃⁱ[ℝ] Position)
    (A : Correspondence a.length b.length) (x : E) : ℝ :=
  structalScore a b (ρ x) A.1

/-- **The alignment objective is the best bijective score.** At every parameter $x$, the upper
envelope of the scores of the bijective monotone correspondences is the greatest STRUCTAL score
of an alignment of the two index sequences after displacing $b$ by $\rho(x)$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
theorem isGreatest_lovoMax_dpScores (a b : List Position) (ρ : E → Position ≃ᵃⁱ[ℝ] Position)
    (x : E) :
    IsGreatest {s | ∃ A, IsAlignment A (List.range a.length) (List.range b.length) ∧
      structalScore a b (ρ x) A = s} (lovoMax (dpScores a b ρ) x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA⟩ := exists_mem_activeMax (dpScores a b ρ) x
    exact ⟨A.1, A.2, hA⟩
  · rintro s ⟨A, hA, rfl⟩
    exact le_lovoMax (dpScores a b ρ) x ⟨A, hA⟩

/-- **Diagonal alignment.** The alignment pairing atom $i$ with atom $i$ for every $i < n$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Testing". -/
def diagonal (n : ℕ) : Alignment ℕ :=
  (List.range n).map fun i => (some i, some i)

private theorem gapCountAux_diagonal (l : List ℕ) (p : GapState) :
    gapCountAux (l.map fun i => ((some i, some i) : Option ℕ × Option ℕ)) p = 0 := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => exact ih .none

/-- **A perfect alignment scores 20 n.** The diagonal alignment of a protein with $n$ atoms against
itself, with no displacement, has no gaps and STRUCTAL score $20 n$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Testing". -/
theorem structalScore_diagonal (a : List Position) :
    structalScore a a id (diagonal a.length) = 20 * a.length := by
  have hgap : gapCount (diagonal a.length) = 0 := gapCountAux_diagonal _ _
  have hcol : ∀ i ∈ List.range a.length, matchScore a a id (some i, some i) = 20 := by
    intro i hi
    rw [List.mem_range] at hi
    simp [matchScore, List.getElem?_eq_getElem hi, pairScore_zero]
  rw [structalScore, hgap, diagonal, List.map_map]
  simp only [Function.comp_def]
  rw [List.map_congr_left (l := List.range a.length) (g := fun _ => (20 : ℝ)) fun i hi => hcol i hi]
  simp [List.map_const', List.sum_replicate, mul_comm]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pair score of an atom and a smoothly moving atom is smooth. -/
private theorem contDiff_pairScore_dist {n : WithTop ℕ∞} (p : Position) {y : E → Position}
    (hy : ContDiff ℝ n y) : ContDiff ℝ n fun x => pairScore (dist p (y x)) := by
  have h : (fun x => pairScore (dist p (y x))) =
      fun x => 20 / (1 + ‖p - y x‖ ^ 2 / 2.24 ^ 2) := by
    funext x; simp [pairScore, dist_eq_norm, div_pow]
  rw [h]
  exact contDiff_const.div (contDiff_const.add (((contDiff_const.sub hy).norm_sq ℝ).div_const _))
    fun x => by positivity

/-- **Bijective correspondences have smooth scores.** If the displaced position of every point
depends $C^n$ on the parameter, the score of every bijective monotone correspondence is a $C^n$
function of the parameter, so the alignment objective is the upper envelope of finitely many
smooth functions.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "Protein Alignment as a Low Order Value Optimization
Problem". -/
theorem contDiff_dpScores {n : WithTop ℕ∞} (a b : List Position)
    {ρ : E → Position ≃ᵃⁱ[ℝ] Position} (hρ : ∀ q, ContDiff ℝ n fun x => ρ x q)
    (A : Correspondence a.length b.length) : ContDiff ℝ n (dpScores a b ρ A) := by
  have hcol : ∀ c, ContDiff ℝ n fun x => matchScore a b (ρ x) c := by
    rintro ⟨_ | i, _ | j⟩
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · simp only [matchScore]
      rcases a[i]? with _ | p <;> rcases b[j]? with _ | q
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_pairScore_dist p (hρ q)
  have hsum : ∀ L : Alignment ℕ, ContDiff ℝ n fun x => (L.map (matchScore a b (ρ x))).sum := by
    intro L
    induction L with
    | nil => simpa using (contDiff_const : ContDiff ℝ n fun _ : E => (0 : ℝ))
    | cons c L ih => simpa using (hcol c).add ih
  exact (hsum A.1).sub contDiff_const

end Bijective

section NonBijective

/-- **Score of a non-bijective correspondence.** For proteins $a$ and $b$, a displacement $g$ of $b$
and a map $\sigma$ sending each atom of $a$ to an atom of $b$,
$\sum_i 20 / (1 + (d_i / 2.24)^2)$, with $d_i$ the distance from atom $i$ of $a$ to the displaced
atom $\sigma(i)$ of $b$ (the STRUCTAL pair sum, with no gap term).

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
noncomputable def nbScore (a b : List Position) (g : Position → Position)
    (σ : Fin a.length → Fin b.length) : ℝ :=
  ∑ i, pairScore (dist a[i] (g b[σ i]))

/-- **Nearest-atom correspondence.** $\sigma$ maps every atom of $a$ to an atom of $b$ that is
nearest to it after displacing $b$ by $g$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
def IsNearest (a b : List Position) (g : Position → Position)
    (σ : Fin a.length → Fin b.length) : Prop :=
  ∀ (i : Fin a.length) (j : Fin b.length), dist a[i] (g b[σ i]) ≤ dist a[i] (g b[j])

/-- **A nearest-atom correspondence exists.** When $b$ has at least one atom, some map sends every
atom of $a$ to a nearest displaced atom of $b$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
theorem exists_isNearest (a b : List Position) (g : Position → Position)
    [Nonempty (Fin b.length)] : ∃ σ, IsNearest a b g σ := by
  choose σ hσ using fun i : Fin a.length => Finite.exists_min fun j : Fin b.length =>
    dist a[i] (g b[j])
  exact ⟨σ, fun i j => hσ i j⟩

/-- **The nearest-atom correspondence maximizes every distance-decreasing score.** Let $S$ be a
score of the distance vector $(d_1, \dots, d_m)$ that increases as distances decrease:
$S(v) \le S(u)$ whenever $0 \le u \le v$ coordinatewise. A nearest-atom correspondence has at
least the score of every map from the atoms of $a$ to the atoms of $b$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
theorem IsNearest.score_le {a b : List Position} {g : Position → Position}
    {σ : Fin a.length → Fin b.length} (hσ : IsNearest a b g σ)
    (S : (Fin a.length → ℝ) → ℝ) (hS : ∀ u v, 0 ≤ u → u ≤ v → S v ≤ S u)
    (τ : Fin a.length → Fin b.length) :
    S (fun i => dist a[i] (g b[τ i])) ≤ S (fun i => dist a[i] (g b[σ i])) :=
  hS _ _ (fun _ => dist_nonneg) fun i => hσ i (τ i)

/-- **The nearest-atom correspondence maximizes the STRUCTAL pair sum.** A nearest-atom
correspondence has the largest non-bijective score among all maps from the atoms of $a$ to the
atoms of $b$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
theorem IsNearest.nbScore_le {a b : List Position} {g : Position → Position}
    {σ : Fin a.length → Fin b.length} (hσ : IsNearest a b g σ)
    (τ : Fin a.length → Fin b.length) : nbScore a b g τ ≤ nbScore a b g σ :=
  hσ.score_le (fun u => ∑ i, pairScore (u i))
    (fun _ _ hu huv => Finset.sum_le_sum fun i _ => pairScore_le_pairScore (hu i) (huv i)) τ

variable {E : Type*}

/-- **Scores of the non-bijective correspondences.** For proteins $a$ and $b$ and a parametrization
$\rho$ of the displacements of $b$, the score of the map $\sigma$ at the parameter $x$ is its
non-bijective score after displacing $b$ by $\rho(x)$: the functions whose upper envelope NB-LS
maximizes.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
noncomputable def nbScores (a b : List Position) (ρ : E → Position ≃ᵃⁱ[ℝ] Position)
    (σ : Fin a.length → Fin b.length) (x : E) : ℝ :=
  nbScore a b (ρ x) σ

/-- **The active non-bijective correspondences are the nearest-atom ones.** When $b$ has an atom,
a map $\sigma$ has the best non-bijective score at the parameter $x$ if and only if it sends
every atom of $a$ to a nearest atom of $b$ displaced by $\rho(x)$.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
theorem mem_activeMax_nbScores_iff (a b : List Position) [Nonempty (Fin b.length)]
    (ρ : E → Position ≃ᵃⁱ[ℝ] Position) (x : E) (σ : Fin a.length → Fin b.length) :
    σ ∈ activeMax (nbScores a b ρ) x ↔ IsNearest a b (ρ x) σ := by
  rw [mem_activeMax_iff]
  refine ⟨fun h => ?_, fun h τ => h.nbScore_le τ⟩
  intro i j
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have hle : ∀ k ∈ Finset.univ, pairScore (dist a[k] (ρ x b[σ k])) ≤
      pairScore (dist a[k] (ρ x b[Function.update σ i j k])) := by
    intro k _
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      exact pairScore_le_pairScore dist_nonneg hlt.le
    · simp only [Function.update_of_ne hk, le_refl]
  have hstrict : ∃ k ∈ Finset.univ, pairScore (dist a[k] (ρ x b[σ k])) <
      pairScore (dist a[k] (ρ x b[Function.update σ i j k])) :=
    ⟨i, Finset.mem_univ i, by
      simp only [Function.update_self]; exact pairScore_lt_pairScore dist_nonneg hlt⟩
  have := h (Function.update σ i j)
  exact absurd (Finset.sum_lt_sum hle hstrict) (not_lt.2 this)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Non-bijective correspondences have smooth scores.** If the displaced position of every point
depends $C^n$ on the parameter, the score of every non-bijective correspondence is a $C^n$
function of the parameter.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Algorithms", subsection "Non-Bijective-Line-Search method (NB-LS)". -/
theorem contDiff_nbScores {n : WithTop ℕ∞} (a b : List Position)
    {ρ : E → Position ≃ᵃⁱ[ℝ] Position} (hρ : ∀ q, ContDiff ℝ n fun x => ρ x q)
    (σ : Fin a.length → Fin b.length) : ContDiff ℝ n (nbScores a b ρ σ) := by
  unfold nbScores nbScore
  exact ContDiff.sum fun i _ => contDiff_pairScore_dist _ (hρ _)

end NonBijective

section Procrustes

/-- **Sum of squared distances of corresponding atoms.** For proteins $a$ and $b$, a displacement
$g$ of $b$ and an alignment $A$, the sum over the aligned pairs $(i, j)$ of $A$ of the squared
distance from $a_i$ to $g(b_j)$: the number of aligned pairs times the squared RMSD.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm". -/
noncomputable def sumSqDist (a b : List Position) (g : Position → Position)
    (A : Alignment ℕ) : ℝ :=
  (A.map fun c => match c with
    | (some i, some j) =>
        match a[i]?, b[j]? with
        | some p, some q => dist p (g q) ^ 2
        | _, _ => 0
    | _ => 0).sum

/-- **Procrustes superposition.** A displacement $g$ of $b$ minimizing the sum of squared
distances of the atoms paired by $A$, hence the RMSD of the correspondence, over all affine
isometries of $\mathbb{R}^3$. The minimum is taken over reflections too; a minimizer that is a
rotation followed by a translation also minimizes over rigid-body displacements.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm". -/
def IsProcrustesSuperposition (a b : List Position) (A : Alignment ℕ)
    (g : Position ≃ᵃⁱ[ℝ] Position) : Prop :=
  ∀ g' : Position ≃ᵃⁱ[ℝ] Position, sumSqDist a b g A ≤ sumSqDist a b g' A

/-- **Procrustes superposition does not maximize the score.** For the two-atom proteins
$a = (0, 24 e_0)$ and $b = (0, 4 e_0)$, with $e_0$ the first unit vector, and the correspondence
pairing atom $i$ with atom $i$, the translation by $10 e_0$ minimizes the sum of squared distances
over all affine isometries, but the identity displacement has a strictly larger STRUCTAL score
for the same correspondence.

Source: L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein
structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306,
section "Results and Discussion", subsection "The STRUCTAL algorithm". -/
theorem exists_isProcrustesSuperposition_lt_structalScore :
    let e : Position := EuclideanSpace.single 0 1
    let a : List Position := [0, (24 : ℝ) • e]
    let b : List Position := [0, (4 : ℝ) • e]
    let A : Alignment ℕ := [(some 0, some 0), (some 1, some 1)]
    IsAlignment A (List.range a.length) (List.range b.length) ∧
      IsProcrustesSuperposition a b A (AffineIsometryEquiv.constVAdd ℝ Position ((10 : ℝ) • e)) ∧
      structalScore a b (AffineIsometryEquiv.constVAdd ℝ Position ((10 : ℝ) • e)) A <
        structalScore a b (AffineIsometryEquiv.refl ℝ Position) A := by
  intro e a b A
  have he : ‖e‖ = 1 := by simp [e]
  have hd : ∀ s t : ℝ, dist (s • e) (t • e) = |s - t| := by
    intro s t
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hgap : gapCount A = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro c hc; simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp
    · rfl
    · rfl
  · intro g'
    have h0 : sumSqDist a b (AffineIsometryEquiv.constVAdd ℝ Position ((10 : ℝ) • e)) A =
        200 := by
      simp only [sumSqDist, A, a, b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ, AffineIsometryEquiv.coe_constVAdd,
        vadd_eq_add, add_zero]
      have h1 : dist (0 : Position) ((10 : ℝ) • e) = 10 := by
        rw [← zero_smul ℝ e, hd]; norm_num
      have h2 : dist ((24 : ℝ) • e) ((10 : ℝ) • e + (4 : ℝ) • e) = 10 := by
        rw [← add_smul, hd]; norm_num
      rw [h1, h2]; norm_num
    rw [h0]
    have hg : dist (g' 0) (g' ((4 : ℝ) • e)) = 4 := by
      rw [g'.dist_map, ← zero_smul ℝ e, hd]; norm_num
    have htri := dist_triangle4 (0 : Position) (g' 0) (g' ((4 : ℝ) • e)) ((24 : ℝ) • e)
    have h24 : dist (0 : Position) ((24 : ℝ) • e) = 24 := by
      rw [← zero_smul ℝ e, hd]; norm_num
    simp only [sumSqDist, A, a, b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, add_zero]
    rw [dist_comm (g' ((4 : ℝ) • e))] at htri
    have hs : 20 ≤ dist (0 : Position) (g' 0) + dist ((24 : ℝ) • e) (g' ((4 : ℝ) • e)) := by
      linarith
    nlinarith [sq_nonneg (dist (0 : Position) (g' 0) - dist ((24 : ℝ) • e) (g' ((4 : ℝ) • e))),
      mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 20) hs]
  · simp only [structalScore, hgap, A, a, b, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, matchScore, List.getElem?_cons_zero, List.getElem?_cons_succ,
      AffineIsometryEquiv.coe_constVAdd, AffineIsometryEquiv.coe_refl, id, vadd_eq_add,
      add_zero, CharP.cast_eq_zero, mul_zero, sub_zero]
    have h1 : dist (0 : Position) ((10 : ℝ) • e) = 10 := by
      rw [← zero_smul ℝ e, hd]; norm_num
    have h2 : dist ((24 : ℝ) • e) ((10 : ℝ) • e + (4 : ℝ) • e) = 10 := by
      rw [← add_smul, hd]; norm_num
    have h3 : dist ((24 : ℝ) • e) ((4 : ℝ) • e) = 20 := by
      rw [hd]; norm_num
    rw [h1, h2, h3, dist_self, pairScore_zero]
    have h10 : pairScore 10 < 10 := by norm_num [pairScore]
    linarith [pairScore_pos 20]

end Procrustes

end Domains.Biology.ComputationalBiology.ProteinStructuralAlignment
