/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Sym
public import MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber

/-!
# Asymmetric tropical Fermat–Weber sets of equidistant trees

Comăneci and Joswig apply asymmetric tropical Fermat–Weber sets to consensus methods for
equidistant phylogenetic trees, viewed through their vectors of pairwise distances between `N`
labelled leaves, modulo adding a constant to every distance.

## Main definitions

* `LeafPair`, `leafPair`: the unordered pairs of distinct leaves, which index the coordinates.
* `IsUltrametricVector`, `DisplaysTriplet`: the ultrametric inequality and rooted triplets.
* `medianConsensus`: the average of the distinct points `tropicalVertex v k`. When there is at
  least one site and every site satisfies the ultrametric inequality, this is the tropical median
  consensus tree, the average of the distinct tropical vertices of the Fermat–Weber set; with no
  sites it is built from the conventional values of `fwSpread`.

## Main results

* `isUltrametricVector_of_mem_tconvMax`, `displaysTriplet_of_mem_tconvMax`,
  `exists_displaysTriplet_of_mem_tconvMax`: for ultrametric sites every point of their
  max-tropical convex hull is ultrametric, and with at least one site the points of the hull are
  Pareto and co-Pareto on rooted triplets.
* `isUltrametricVector_of_mem_fermatWeberSet`, `displaysTriplet_of_mem_fermatWeberSet`,
  `exists_displaysTriplet_of_mem_fermatWeberSet`: the same for the points of the Fermat–Weber set,
  with at least one site.

## Implementation notes

* `IsUltrametricVector` imposes the ultrametric inequality on pairwise distinct leaves and no
  sign condition, since the source's space of equidistant trees is taken modulo `ℝ𝟙`.

## References

* A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2 (2023):
  Theorem 4 (p. 6) and §5 (equidistant trees, Theorem 18, Definition 20, Proposition 22,
  pp. 12–15).
-/

public section

namespace Domains.Biology.Phylogenetics.AsymmetricTropicalFermatWeber

open Finset MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber

/-- The unordered pairs of distinct leaves among `N` labelled leaves, which index the `N.choose 2`
coordinates of a vector of pairwise distances.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §5.1 (p. 12). -/
abbrev LeafPair (N : ℕ) : Type := {p : Sym2 (Fin N) // ¬ p.IsDiag}

/-- The coordinate of the pair of distinct leaves `a` and `b`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §5.1 (p. 12). -/
def leafPair {N : ℕ} {a b : Fin N} (h : a ≠ b) : LeafPair N :=
  ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- The vector of pairwise distances `D` satisfies the ultrametric inequality
`D_{ac} ≤ max(D_{ab}, D_{bc})` for pairwise distinct leaves `a`, `b`, `c`. No sign condition is
imposed, as the source's space of equidistant trees is taken modulo `ℝ𝟙`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §5.1, inequality (10) (p. 12) and the space `T_n` (p. 13). -/
def IsUltrametricVector {N : ℕ} (D : LeafPair N → ℝ) : Prop :=
  ∀ (a b c : Fin N) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
    D (leafPair hac) ≤ max (D (leafPair hab)) (D (leafPair hbc))

/-- The vector of pairwise distances `D` displays the rooted triplet `ij|k`: the leaves `i`, `j`,
`k` are pairwise distinct and `D_{ij} < D_{ik}`. For the ultrametric of an equidistant tree these
are the rooted triplets of the tree.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §5.2 (p. 15). -/
def DisplaysTriplet {N : ℕ} (D : LeafPair N → ℝ) (i j k : Fin N) : Prop :=
  ∃ (hij : i ≠ j) (hik : i ≠ k) (_ : j ≠ k), D (leafPair hij) < D (leafPair hik)

open scoped Classical in
/-- The ordinary average of the distinct points `tropicalVertex v k`. When there is at least one
site and every site satisfies the ultrametric inequality, this is the tropical median consensus
tree of the sites, which the source defines for equidistant trees; with no sites it is built from
the conventional values of `fwSpread`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Definition 20 (p. 13). -/
noncomputable def medianConsensus {N m : ℕ} (v : Fin m → LeafPair N → ℝ) : LeafPair N → ℝ :=
  ((univ.image (tropicalVertex v)).card : ℝ)⁻¹ • ∑ p ∈ univ.image (tropicalVertex v), p

/-! ### Unfolding lemmas -/

-- Unfolds `leafPair`.
theorem leafPair_val {N : ℕ} {a b : Fin N} (h : a ≠ b) : (leafPair h).val = s(a, b) := by
  rw [leafPair]

-- Unfolds `IsUltrametricVector`.
theorem isUltrametricVector_iff {N : ℕ} {D : LeafPair N → ℝ} :
    IsUltrametricVector D ↔ ∀ (a b c : Fin N) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
      D (leafPair hac) ≤ max (D (leafPair hab)) (D (leafPair hbc)) := Iff.rfl

-- Unfolds `DisplaysTriplet`.
theorem displaysTriplet_iff {N : ℕ} {D : LeafPair N → ℝ} {i j k : Fin N} :
    DisplaysTriplet D i j k ↔
      ∃ (hij : i ≠ j) (hik : i ≠ k) (_ : j ≠ k), D (leafPair hij) < D (leafPair hik) := Iff.rfl

open scoped Classical in
-- Unfolds `medianConsensus`.
theorem medianConsensus_def {N m : ℕ} (v : Fin m → LeafPair N → ℝ) :
    medianConsensus v =
      ((univ.image (tropicalVertex v)).card : ℝ)⁻¹ • ∑ p ∈ univ.image (tropicalVertex v), p := by
  rw [medianConsensus]

/-! ### Equidistant trees -/

/-- If every site satisfies the ultrametric inequality, so does every point of the max-tropical
convex hull of the sites.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), proof of Theorem 18 (p. 13). -/
theorem isUltrametricVector_of_mem_tconvMax {N m : ℕ} {v : Fin m → LeafPair N → ℝ}
    (hv : ∀ s, IsUltrametricVector (v s)) {x : LeafPair N → ℝ} (hx : x ∈ tconvMax v) :
    IsUltrametricVector x := by
  obtain ⟨c, hc⟩ := mem_tconvMax.1 hx
  intro a b d hab hbd had
  obtain ⟨s, hs⟩ := (hc (leafPair had)).1
  have h1 := (hc (leafPair hab)).2 ⟨s, rfl⟩
  have h2 := (hc (leafPair hbd)).2 ⟨s, rfl⟩
  have h3 := hv s a b d hab hbd had
  rw [← hs]
  calc c s + v s (leafPair had) ≤ c s + max (v s (leafPair hab)) (v s (leafPair hbd)) := by
        gcongr
    _ = max (c s + v s (leafPair hab)) (c s + v s (leafPair hbd)) :=
        (max_add_add_left _ _ _).symm
    _ ≤ max (x (leafPair hab)) (x (leafPair hbd)) := max_le_max h1 h2

/-- Pareto property: if there is at least one site and every site displays the rooted triplet
`ij|k`, so does every point of the max-tropical convex hull of the sites. (The hypothesis
`0 < m` excludes the empty family of sites, for which the hypothesis on the sites holds
vacuously.) Proposition 22 of the source states this for ultrametric sites; this version for
arbitrary vectors is derived here.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Proposition 22 and its proof (p. 15). -/
theorem displaysTriplet_of_mem_tconvMax {N m : ℕ} (hm : 0 < m) {v : Fin m → LeafPair N → ℝ}
    {x : LeafPair N → ℝ} (hx : x ∈ tconvMax v) {i j k : Fin N}
    (h : ∀ s, DisplaysTriplet (v s) i j k) : DisplaysTriplet x i j k := by
  obtain ⟨c, hc⟩ := mem_tconvMax.1 hx
  obtain ⟨hij, hik, hjk, -⟩ := h ⟨0, hm⟩
  obtain ⟨s, hs⟩ := (hc (leafPair hij)).1
  obtain ⟨_, _, _, hlt⟩ := h s
  have h1 := (hc (leafPair hik)).2 ⟨s, rfl⟩
  simp only at hs h1
  exact ⟨hij, hik, hjk, by rw [← hs]; linarith⟩

/-- Co-Pareto property: if a point of the max-tropical convex hull of the sites displays the
rooted triplet `ij|k`, then some site displays it. Proposition 22 of the source states this for
ultrametric sites; this version for arbitrary vectors is derived here.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Proposition 22 and its proof (p. 15). -/
theorem exists_displaysTriplet_of_mem_tconvMax {N m : ℕ} {v : Fin m → LeafPair N → ℝ}
    {x : LeafPair N → ℝ} (hx : x ∈ tconvMax v) {i j k : Fin N}
    (h : DisplaysTriplet x i j k) : ∃ s, DisplaysTriplet (v s) i j k := by
  obtain ⟨c, hc⟩ := mem_tconvMax.1 hx
  obtain ⟨hij, hik, hjk, hlt⟩ := h
  obtain ⟨s, hs⟩ := (hc (leafPair hik)).1
  have h1 := (hc (leafPair hij)).2 ⟨s, rfl⟩
  exact ⟨s, hij, hik, hjk, by linarith⟩

/-- If every site satisfies the ultrametric inequality and there is at least one site, every
point of the Fermat–Weber set `FW(V)` satisfies it. (With no sites `FW(V)` is the whole
hyperplane `H` of coordinate sum zero, which for three or more leaves contains vectors that
violate the inequality.)

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 4 (p. 6) and Theorem 18 (p. 13). -/
theorem isUltrametricVector_of_mem_fermatWeberSet {N m : ℕ} (hm : 0 < m)
    {v : Fin m → LeafPair N → ℝ} (hv : ∀ s, IsUltrametricVector (v s)) {x : LeafPair N → ℝ}
    (hx : x ∈ fermatWeberSet v) : IsUltrametricVector x :=
  isUltrametricVector_of_mem_tconvMax hv (fermatWeberSet_subset_tconvMax hm v hx)

/-- Pareto property of `FW(V)`: if every site displays the rooted triplet `ij|k` and there is at
least one site, every point of the Fermat–Weber set displays it. (With no sites the hypothesis on
the sites holds vacuously, while `FW(V)` contains `0`, which displays no rooted triplet.)
Theorem 18 and Proposition 22 of the source give this for ultrametric sites; this version for
arbitrary vectors is derived here.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 4 (p. 6), Theorem 18 (p. 13) and Proposition 22 (p. 15). -/
theorem displaysTriplet_of_mem_fermatWeberSet {N m : ℕ} (hm : 0 < m)
    {v : Fin m → LeafPair N → ℝ} {x : LeafPair N → ℝ} (hx : x ∈ fermatWeberSet v)
    {i j k : Fin N} (h : ∀ s, DisplaysTriplet (v s) i j k) : DisplaysTriplet x i j k :=
  displaysTriplet_of_mem_tconvMax hm (fermatWeberSet_subset_tconvMax hm v hx) h

/-- Co-Pareto property of `FW(V)`: if a point of the Fermat–Weber set displays the rooted triplet
`ij|k` and there is at least one site, some site displays it. (With no sites there is no site to
display it, while `FW(V)` is the whole hyperplane `H` of coordinate sum zero.) Theorem 18 and
Proposition 22 of the source give this for ultrametric sites; this version for arbitrary vectors
is derived here.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 4 (p. 6), Theorem 18 (p. 13) and Proposition 22 (p. 15). -/
theorem exists_displaysTriplet_of_mem_fermatWeberSet {N m : ℕ} (hm : 0 < m)
    {v : Fin m → LeafPair N → ℝ} {x : LeafPair N → ℝ} (hx : x ∈ fermatWeberSet v)
    {i j k : Fin N} (h : DisplaysTriplet x i j k) : ∃ s, DisplaysTriplet (v s) i j k :=
  exists_displaysTriplet_of_mem_tconvMax (fermatWeberSet_subset_tconvMax hm v hx) h

end Domains.Biology.Phylogenetics.AsymmetricTropicalFermatWeber
