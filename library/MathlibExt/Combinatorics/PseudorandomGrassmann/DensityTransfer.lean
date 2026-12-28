/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.Restriction
public import MathlibExt.Combinatorics.SimpleGraph.GrassmannZoom
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import MathlibExt.Combinatorics.PseudorandomGrassmann.ChartSize
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.Linarith

/-!
# Transferring a restriction density to a Grassmann interval

A linear map on a quotient with values in a subspace gives a direction along an affine
restriction. The graph chart embeds all such directions into a single Grassmann interval.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap

local notation "𝔽₂" => ZMod 2
local notation "Vec" n:arg => (Fin n → 𝔽₂)

variable {ℓ m k : ℕ} (P : Submodule 𝔽₂ (Vec ℓ)) (W : Submodule 𝔽₂ (Vec m))

/-- **Affine restriction coordinates.** For a linear map $T:\mathbb F_2^\ell\to\mathbb F_2^m$,
subspaces $P\subseteq\mathbb F_2^\ell$, $W\subseteq\mathbb F_2^m$, and a linear map
$H:\mathbb F_2^\ell/P\to W$, the coordinate $H$ represents the map taking $x$ to
$Tx+H(x+P)$ in $\mathbb F_2^m$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§1, restrictions before Theorem 5)][ellis2022linear]. -/
def restrictionMap (T : Vec ℓ →ₗ[𝔽₂] Vec m) (H : (Vec ℓ ⧸ P) →ₗ[𝔽₂] W) : Vec ℓ →ₗ[𝔽₂] Vec m :=
  T + W.subtype.comp (H.comp P.mkQ)

private lemma restriction_injective (T : Vec ℓ →ₗ[𝔽₂] Vec m) :
    Function.Injective (restrictionMap P W T) := by
  intro f g he
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := P.mkQ_surjective y
  exact Subtype.ext (add_left_cancel (congrArg (fun h : Vec ℓ →ₗ[𝔽₂] Vec m ↦ h x) he) :
    (f (P.mkQ x) : Vec m) = g (P.mkQ x))

private lemma restriction_card : Nat.card ((Vec ℓ ⧸ P) →ₗ[𝔽₂] W) =
    2 ^ (finrank 𝔽₂ W * (ℓ - finrank 𝔽₂ P)) := by
  let b := finBasis 𝔽₂ (Vec ℓ ⧸ P)
  rw [Nat.card_congr (b.constr (M' := W) 𝔽₂).symm.toEquiv, Nat.card_fun, Nat.card_fin,
    Nat.card_congr (finBasis 𝔽₂ W).equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
    ← pow_mul, Submodule.finrank_quotient, finrank_fin_fun]

private lemma restriction_interval (e : (Vec ℓ × Vec m) ≃ₗ[𝔽₂] Vec k)
    (T : Vec ℓ →ₗ[𝔽₂] Vec m) :
    ∃ A B : Submodule 𝔽₂ (Vec k), A ≤ B ∧ finrank 𝔽₂ A = finrank 𝔽₂ P ∧
      k - finrank 𝔽₂ B = m - finrank 𝔽₂ W ∧
      (SubGr k ℓ A B).card ≤ 4 * Nat.card ((Vec ℓ ⧸ P) →ₗ[𝔽₂] W) ∧
      ∀ H, chartVertex e (restrictionMap P W T H) ∈ SubGr k ℓ A B := by
  obtain ⟨A, B, hAB, ha, hb, hmem⟩ := exists_subGr_chart_restriction e T P W
  refine ⟨A, B, hAB, ha, hb, ?_, ?_⟩
  · have hk : ℓ + m = k := by simpa [finrank_prod] using e.finrank_eq
    have hw : finrank 𝔽₂ W ≤ m := by simpa using W.finrank_le
    have hb' : finrank 𝔽₂ B ≤ k := by simpa using B.finrank_le
    have hd : finrank 𝔽₂ B - ℓ = finrank 𝔽₂ W := by omega
    simpa only [restriction_card, hd, ha] using card_subGr_le (ℓ := ℓ) A B
  · intro H
    apply (hmem _).mpr
    simp only [restrictionMap, add_sub_cancel_left]
    refine ⟨fun x hx ↦ ?_, fun y ⟨x, hx⟩ ↦ hx ▸ (H (P.mkQ x)).property⟩
    change ((H (P.mkQ x) : W) : Vec m) = 0
    simp [show P.mkQ x = 0 by simpa using hx]

open Classical in
/-- **Density transfer from a linear restriction.** Fix a splitting
$e:\mathbb F_2^\ell\times\mathbb F_2^m\to\mathbb F_2^k$, a linear map $T$ from the first
factor to the second, and subspaces $P,W$ of the first and second factors, respectively.
There are $A\subseteq B$ of dimension $\dim P$ and codimension $m-\dim W$, respectively,
with the following property for every vertex set $S$. Choose a uniform linear map
$H:\mathbb F_2^\ell/P\to W$. The probability that the graph of $x\mapsto Tx+H(x+P)$ in the
coordinates $e$ belongs to $S$ is at most four times the density of $S$ among the
$\ell$-dimensional subspaces between $A$ and $B$.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemmas 3.4 and 3.7; factor four derived here)][barak2018shortcode]. -/
theorem exists_subGr_density_transfer (e : (Vec ℓ × Vec m) ≃ₗ[𝔽₂] Vec k)
    (T : Vec ℓ →ₗ[𝔽₂] Vec m) :
    ∃ A B : Submodule 𝔽₂ (Vec k), A ≤ B ∧ finrank 𝔽₂ A = finrank 𝔽₂ P ∧
      k - finrank 𝔽₂ B = m - finrank 𝔽₂ W ∧ ∀ S : Finset (GrVertex k ℓ),
        (Nat.card {H // chartVertex e (restrictionMap P W T H) ∈ S} : ℝ) /
          Nat.card ((Vec ℓ ⧸ P) →ₗ[𝔽₂] W) ≤
          4 * ((S ∩ SubGr k ℓ A B).card / ((SubGr k ℓ A B).card : ℝ)) := by
  classical
  obtain ⟨A, B, hAB, ha, hb, hsize, hmem⟩ := restriction_interval P W e T
  refine ⟨A, B, hAB, ha, hb, fun S ↦ ?_⟩
  let g := fun H ↦ chartVertex e (restrictionMap P W T H)
  let I := SubGr k ℓ A B
  have hj : Function.Injective g := (chartVertex_injective e).comp (restriction_injective P W T)
  let inc (H : {H // g H ∈ S}) : ↥(S ∩ I) := ⟨g H.val, Finset.mem_inter.mpr ⟨H.property, hmem _⟩⟩
  have hc := Nat.card_le_card_of_injective inc
    (fun H H' h ↦ Subtype.ext (hj (congrArg Subtype.val h)))
  rw [Nat.card_eq_fintype_card (α := ↥(S ∩ I)), Fintype.card_coe] at hc
  have hi : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr ⟨g 0, hmem 0⟩
  have hm : (0 : ℝ) < Nat.card ((Vec ℓ ⧸ P) →ₗ[𝔽₂] W) := by rw [restriction_card]; positivity
  change (Nat.card {H // g H ∈ S} : ℝ) / _ ≤ 4 * ((S ∩ I).card / (I.card : ℝ))
  rw [← mul_div_assoc, div_le_div_iff₀ hm hi]
  calc
    _ ≤ ((S ∩ I).card : ℝ) * I.card := by gcongr
    _ ≤ (S ∩ I).card * (4 * (Nat.card ((Vec ℓ ⧸ P) →ₗ[𝔽₂] W) : ℝ)) := by
      gcongr
      exact_mod_cast hsize
    _ = _ := by ring

open MathlibExt.TheoryOfComputation.GrassmannZoomWanted

/-- **Grassmann pseudorandomness bounds affine restriction densities.** Let $S$ be a set of
vertices of $\mathrm{Gr}(k,\ell)$ whose density on every interval of combined dimension
and codimension at most $r$ is at most $\varepsilon$. Fix any splitting of $\mathbb F_2^k$
into factors of dimensions $\ell,m$, any linear map $T$ between them, and subspaces $P,W$
of the respective factors with $\dim P + m - \dim W\le r$. For a uniform linear map
$H:\mathbb F_2^\ell/P\to W$, the probability that the graph vertex of $x\mapsto Tx+H(x+P)$
belongs to $S$ is at most $4\varepsilon$.
An empty Grassmann interval has density $0/0=0$, so it satisfies the density bound for every
$\varepsilon\ge 0$.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemmas 3.4 and 3.7; bound derived here)][barak2018shortcode]. -/
theorem restriction_density_le_of_pseudorandom (e : (Vec ℓ × Vec m) ≃ₗ[𝔽₂] Vec k)
    (T : Vec ℓ →ₗ[𝔽₂] Vec m) {S : Finset (GrVertex k ℓ)} {r : ℕ} {ε : ℝ}
    (hS : (zoomInAndZoomOut k ℓ).val.pseudorandom S r ε)
    (hr : finrank 𝔽₂ P + (m - finrank 𝔽₂ W) ≤ r) :
    (Nat.card {H // chartVertex e (restrictionMap P W T H) ∈ S} : ℝ) /
      Nat.card ((Vec ℓ ⧸ P) →ₗ[𝔽₂] W) ≤ 4 * ε := by
  obtain ⟨A, B, hAB, ha, hb, hd⟩ := exists_subGr_density_transfer P W e T
  have h := ((zoomInAndZoomOut k ℓ).property.2.2 S r ε).mp hS A B hAB (by rwa [ha, hb])
  exact (hd S).trans (mul_le_mul_of_nonneg_left h (by norm_num))

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
