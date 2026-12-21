/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.ListColoringDefs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace MathlibExt.ComputerScience.PaletteSparsificationWanted

open MetaMathlibExt.Complexity.NPComplete.ListColoring
open scoped ENNReal BigOperators

/-- An assignment chooses a color from each list and separates adjacent vertices. -/
def IsListColoring (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)
    (χ : Fin n → ℕ) : Prop :=
  (∀ v, χ v ∈ L v) ∧ ∀ u v, G.Adj u v → χ u ≠ χ v

/-- The conflict graph retains exactly the edges whose endpoint lists intersect. -/
def conflictGraph (n : ℕ) (G : SimpleGraph (Fin n))
    (L : Fin n → Finset ℕ) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (L u ∩ L v).Nonempty
  symm := ⟨fun u v h => ⟨G.adj_symm h.1, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun u h => G.irrefl h.1⟩

open Classical in
/-- Represent a graph and its lists in the existing LIST COLORING decision problem,
listing each undirected edge once, with its smaller endpoint first. -/
noncomputable def listInstance (n : ℕ) (G : SimpleGraph (Fin n))
    (L : Fin n → Finset ℕ) : ListColoringInstance :=
  (n, ((Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2).toList.map
    fun e => (e.1.val, e.2.val)), (List.finRange n).map fun v => (L v).toList)

open Classical in
/-- **Palette sparsification experiment and conflict graph.** For a finite simple undirected
graph on `n` vertices, finite palettes `palette v`, and requested sizes `ℓ v`, there is a joint law
of sampled lists. At each vertex it is uniform over the subsets of size
`min (ℓ v) (palette v).card`, and the joint masses are products, expressing independence across
all vertices. Empty palettes and zero requested sizes give the unique empty subset.

For every list family and every assignment, list coloring the original graph is equivalent
to list coloring its conflict graph. Their encoded instances therefore have the same answer
under the existing `listColoringDec`. In the `(Δ + 1)`-coloring instance, with
`Δ = G.maxDegree`, every palette is exactly `Finset.Icc 1 (Δ + 1)`.
Colors are natural numbers, as in the prerequisite LIST COLORING representation.

The cited experiments are special cases. Assadi, Chen and Khanna (§1.1, Result 1) sample
logarithmically many colours from the common palette `[Δ + 1]`. Assadi and Yazdanyar (§3,
Theorem 2) use palettes of `deg(v) + 1` colours and sizes chosen from a random permutation; in
the proof of their Lemma 3.3 the conditional sample is "a random $\ell(v)$-subset of the
$\deg(v)+1$ colors in $S(v)$". This statement allows arbitrary finite palettes and requested
sizes, clipped to the palette size.

Sources: S. Assadi, Y. Chen, and S. Khanna, "Sublinear Algorithms for (Delta + 1) Vertex
Coloring", SODA 2019, arXiv:1807.08886; S. Assadi and H. Yazdanyar, "Simple Sublinear
Algorithms for (Delta+1) Vertex Coloring via Asymmetric Palette Sparsification", SOSA 2025;
TheoretiCS 5 (2026), Article 3, arXiv:2502.17629. -/
public theorem_wanted paletteSparsification (n : ℕ) (G : SimpleGraph (Fin n))
    (palette : Fin n → Finset ℕ) (ℓ : Fin n → ℕ) :
    ∃ μ : PMF (Fin n → Finset ℕ),
      (∀ L, μ L = ∏ v, if L v ∈ (palette v).powersetCard (min (ℓ v) (palette v).card)
        then ((palette v).card.choose (min (ℓ v) (palette v).card) : ℝ≥0∞)⁻¹ else 0) ∧
      (∀ L ∈ μ.support, ∀ v, L v ⊆ palette v ∧ (L v).card = min (ℓ v) (palette v).card) ∧
      (∀ L : Fin n → Finset ℕ,
        (∀ u v, (conflictGraph n G L).Adj u v ↔
          G.Adj u v ∧ (L u ∩ L v).Nonempty) ∧
        (∀ χ : Fin n → ℕ,
          IsListColoring n G L χ ↔ IsListColoring n (conflictGraph n G L) L χ) ∧
        listColoringDec (MetaMathlibExt.BitstringEncoding.bitEncode (listInstance n G L)) =
          listColoringDec (MetaMathlibExt.BitstringEncoding.bitEncode
            (listInstance n (conflictGraph n G L) L))) ∧
      ((∀ v, palette v = Finset.Icc 1 (G.maxDegree + 1)) →
        ∀ L ∈ μ.support, ∀ v, L v ⊆ Finset.Icc 1 (G.maxDegree + 1) ∧
          (L v).card = min (ℓ v) (G.maxDegree + 1))

end MathlibExt.ComputerScience.PaletteSparsificationWanted
