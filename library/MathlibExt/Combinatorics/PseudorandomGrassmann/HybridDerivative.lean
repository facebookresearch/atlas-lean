/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.ShortcodeFourier
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hybrid derivatives of binary shortcode functions

Write a restriction as $H\mapsto T+iH\pi$ in coordinates on the smaller spaces. The compressed
frequency of $X$ is $\pi X i$. Distinct frequencies can coalesce under compression; their
coefficients must be added with their translation signs.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)

/-- **Trace character on affine restriction coordinates.** For binary linear maps
$\pi:V\to U$, $i:B\to W$, $T:V\to W$, $X:W\to V$ and $H:U\to B$ between coordinate spaces,
$\chi_X(T+iH\pi)=\chi_X(T)\chi_{\pi Xi}(H)$. Neither $i$ nor $\pi$ needs to have full rank.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§3.8, proof of Lemma 35)][ellis2022linear]. -/
theorem traceSign_affine_restriction {p q u b : ℕ} (π : HomV p u) (i : HomV b q)
    (T : HomV p q) (X : HomV q p) (H : HomV u b) :
    traceSign X (T + i.comp (H.comp π)) = traceSign X T * traceSign (π.comp (X.comp i)) H := by
  rw [traceSign_add]
  congr 1
  unfold traceSign
  have ht := trace_comp_comm' (R := 𝔽₂) π ((X.comp i).comp H)
  simpa only [comp_assoc] using congrArg (fun z : 𝔽₂ ↦ if z = 0 then (1 : ℝ) else -1) ht

private lemma rank_map_with_kernel {p q : ℕ} (A : Submodule 𝔽₂ (Vec p))
    (F : HomV p q) (h : ker F ≤ A) :
    finrank 𝔽₂ (A.map F) + finrank 𝔽₂ (ker F) = finrank 𝔽₂ A := by
  have he := (F.domRestrict A).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict] at he
  exact (Submodule.submoduleOfEquivOfLe h).finrank_eq ▸ he

/-- **Exact rank drop on a hybrid derivative.** Suppose $\pi:V\to U$, $i:B\to W$ and
$X:W\to V$ are binary linear maps on finite coordinate spaces with
$\ker\pi\subseteq\operatorname{im}X$ and $X^{-1}(\ker\pi)\subseteq\operatorname{im} i$.
Then $\operatorname{rank}(\pi Xi)+\dim\ker\pi+\operatorname{codim}_W(\operatorname{im}i)
=\operatorname{rank}X$. The formula does not require $\pi$ surjective or $i$ injective.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Lemma 34, in coordinates)][ellis2022linear]. -/
theorem rank_compressed_add_order {p q u b : ℕ} (π : HomV p u) (i : HomV b q) (X : HomV q p)
    (hin : ker π ≤ range X) (hout : (ker π).comap X ≤ range i) :
    finrank 𝔽₂ (range (π.comp (X.comp i))) + finrank 𝔽₂ (ker π) +
      (q - finrank 𝔽₂ (range i)) = finrank 𝔽₂ (range X) := by
  have h1 := rank_map_with_kernel (range X) π hin
  have h2 := rank_map_with_kernel (range i) (π.comp X) (by rwa [ker_comp])
  have h3 := (π.comp X).finrank_range_add_finrank_ker
  rw [range_comp, finrank_fin_fun] at h3
  have hi : finrank 𝔽₂ (range i) ≤ q := by simpa using (range i).finrank_le
  rw [← comp_assoc, range_comp]
  omega

private lemma rank_map_inter {p q : ℕ} (A : Submodule 𝔽₂ (Vec p)) (F : HomV p q) :
    finrank 𝔽₂ (A.map F) + finrank 𝔽₂ (A ⊓ ker F : Submodule 𝔽₂ (Vec p)) = finrank 𝔽₂ A := by
  have hr := (F.domRestrict A).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict] at hr
  exact ((ker F).submoduleOfEquivInf A).finrank_eq ▸ hr

/-- **Rank interval under frequency compression.** For binary linear maps $\pi:V\to U$,
$i:B\to W$ and $X:W\to V$, the rank of $\pi Xi$ is at most the rank of $X$. The rank loss is
at most $\dim\ker\pi+\operatorname{codim}_W(\operatorname{im}i)$, without any assumptions on
the three maps.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§3.8, rank comparisons around Lemma 34)][ellis2022linear]. -/
theorem compressed_rank_bounds {p q u b : ℕ} (π : HomV p u) (i : HomV b q) (X : HomV q p) :
    finrank 𝔽₂ (range (π.comp (X.comp i))) ≤ finrank 𝔽₂ (range X) ∧
    finrank 𝔽₂ (range X) ≤ finrank 𝔽₂ (range (π.comp (X.comp i))) + finrank 𝔽₂ (ker π) +
      (q - finrank 𝔽₂ (range i)) := by
  have h1 := rank_map_inter (range X) π
  have h2 := rank_map_inter (range i) (π.comp X)
  have h3 := (π.comp X).finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_mono (inf_le_right (a := range X) (b := ker π))
  have h5 := Submodule.finrank_mono (inf_le_right (a := range i) (b := ker (π.comp X)))
  have ht := Submodule.finrank_mono (map_le_range (f := π.comp X) (p := range i))
  rw [range_comp] at ht
  rw [range_comp, finrank_fin_fun] at h3
  rw [← comp_assoc, range_comp]
  omega

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
