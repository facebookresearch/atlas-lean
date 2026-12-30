/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Girth
import MathlibExt.GraphTheory.CartesianPowerThinning

/-!
# Erdős Problem 705: girth threshold for unit-distance 3-colorability

The proof starts with two diamonds sharing a vertex. Drawing a Cartesian power in the
plane and thinning its edges gives a counterexample at every proposed threshold.
-/

namespace MathlibExt.GraphTheory.ErdosProblem705Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-705`), CC BY 4.0. -/

namespace EP705

/-!
# Clause inventory for [EP-705] Erdős Problem 705

- `G` is a finite unit-distance graph in `ℝ²`: vertices a finite
  point set, every edge has length `1` (one-way; nonadjacent vertices
  may also lie at distance `1`).
- `G` has girth `≥ k` (no cycles of length `< k`; via `egirth`,
  which is `∞` if acyclic).
- Conclusion: `χ(G) ≤ 3` (via `chromaticNumber`).
- Question: does such a threshold `k` exist?
-/

/-- Question: is there a girth threshold forcing `χ ≤ 3` for finite
    unit-distance graphs? (record EP-705) -/
@[expose] public def ExistsGirthThreshold : Prop :=
  ∃ k : ℕ, ∀ (V : Finset (EuclideanSpace ℝ (Fin 2))) (G : SimpleGraph V),
    (∀ x y : V, G.Adj x y → dist x.val y.val = 1) →
    (k : ℕ∞) ≤ G.egirth →
    G.chromaticNumber ≤ 3

end EP705

open SimpleGraph

private lemma unit_norm {z : ℂ} (hz : Complex.normSq z = 1) : ‖z‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq] at hz
  nlinarith [norm_nonneg z]

/-- In a diamond the common neighbors of the two tips use two different colors.
The same third color is forced at both tips. -/
private lemma diamond (a b u v : Fin 3) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u)
    (hbv : b ≠ v) (huv : u ≠ v) : a = b := by
  revert a b u v
  decide

private theorem spindle : ∃ s : Finset ℂ, ∃ G : SimpleGraph s,
    (∀ x y : s, G.Adj x y → dist x.val y.val = 1) ∧ ¬ G.Colorable 3 := by
  classical
  let r := Real.sqrt 3
  let t := Real.sqrt 11
  let b : ℂ := ⟨r, 0⟩
  let u : ℂ := ⟨r / 2, 1 / 2⟩
  let v : ℂ := ⟨r / 2, -1 / 2⟩
  let w : ℂ := ⟨5 / 6, t / 6⟩
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : t ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hu : ‖u‖ = 1 := unit_norm (by rw [Complex.normSq_mk]; nlinarith)
  have hv : ‖v‖ = 1 := unit_norm (by rw [Complex.normSq_mk]; nlinarith)
  have hw : ‖w‖ = 1 := unit_norm (by rw [Complex.normSq_mk]; nlinarith)
  have hbu : ‖b - u‖ = 1 := unit_norm (by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, b, u]; nlinarith)
  have hbv : ‖b - v‖ = 1 := unit_norm (by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, b, v]; nlinarith)
  have huv : ‖u - v‖ = 1 := unit_norm (by
    norm_num [Complex.normSq_apply, u, v])
  have hlink : dist b (w * b) = 1 := by
    rw [dist_eq_norm, ← one_sub_mul]
    apply unit_norm
    have h1 : Complex.normSq (1 - w) = 1 / 3 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, w]
      nlinarith
    rw [Complex.normSq_mul, h1, Complex.normSq_mk]
    nlinarith
  let s : Finset ℂ := {0, b, u, v, w * b, w * u, w * v}
  let G : SimpleGraph s := {
    Adj := fun x y ↦ dist x.val y.val = 1
    symm := ⟨fun x y h ↦ (dist_comm _ _).trans h⟩
    loopless := ⟨by simp⟩ }
  refine ⟨s, G, fun _ _ h ↦ h, ?_⟩
  rintro ⟨C⟩
  let c (z : ℂ) := if h : z ∈ s then C ⟨z, h⟩ else 0
  have diff {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) (h : dist x y = 1) : c x ≠ c y := by
    simp only [c, dite_eq_left hx, dite_eq_left hy]
    exact C.valid h
  have tip (z : ℂ) (hz : ‖z‖ = 1) (hb : z * b ∈ s) (hu' : z * u ∈ s)
      (hv' : z * v ∈ s) : c 0 = c (z * b) := by
    have h0 : 0 ∈ s := by simp [s]
    apply diamond _ _ (c (z * u)) (c (z * v))
    · exact diff h0 hu' (by rw [dist_zero_left, norm_mul, hz, hu, one_mul])
    · exact diff h0 hv' (by rw [dist_zero_left, norm_mul, hz, hv, one_mul])
    · exact diff hb hu' (by rw [dist_eq_norm, ← mul_sub, norm_mul, hz, hbu, one_mul])
    · exact diff hb hv' (by rw [dist_eq_norm, ← mul_sub, norm_mul, hz, hbv, one_mul])
    · exact diff hu' hv' (by rw [dist_eq_norm, ← mul_sub, norm_mul, hz, huv, one_mul])
  have h0 : c 0 = c b := by
    simpa only [one_mul] using tip 1 norm_one (by simp [s]) (by simp [s]) (by simp [s])
  exact diff (by simp [s]) (by simp [s]) hlink
    (h0.symm.trans (tip w hw (by simp [s]) (by simp [s]) (by simp [s])))

private theorem colorable_of_threshold (k : ℕ)
    (hk : ∀ (V : Finset (EuclideanSpace ℝ (Fin 2))) (G : SimpleGraph V),
      (∀ x y : V, G.Adj x y → dist x.val y.val = 1) → (k : ℕ∞) ≤ G.egirth →
      G.chromaticNumber ≤ 3) {X : Type*} [Finite X] (H : SimpleGraph X)
    (f : X ↪ ℂ) (hf : ∀ {x y}, H.Adj x y → dist (f x) (f y) = 1)
    (hg : (k : ℕ∞) ≤ H.egirth) : H.Colorable 3 := by
  let g := Complex.orthonormalBasisOneI.repr
  let F := g ∘ f
  let V := (Set.finite_range F).toFinset
  let e : X ≃ V := (Equiv.ofInjective F (g.injective.comp f.injective)).trans
    (Set.finite_range F).subtypeEquivToFinset
  have he (x : V) : g (f (e.symm x)) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  let i := Iso.comap e.symm H
  apply Colorable.of_hom i.symm.toHom
  apply chromaticNumber_le_iff_colorable.mp
  have h := hk V (H.comap e.symm) (fun x y hxy ↦ by
    rw [← he x, ← he y, g.isometry.dist_eq]
    exact hf hxy) (i.egirth_eq.symm ▸ hg)
  simpa using h

/--
Resolved false: O'Donnell constructed finite unit-distance graphs in the plane with chromatic
number 4 and arbitrarily large girth. The Lean target allows any graph whose edges join points
at distance 1, so it covers every full unit-distance graph. For each k, O'Donnell's graph of
girth >= k, a finite point set whose edges all have unit length, has chromaticNumber 4 > 3. The
existence claim is refuted. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: Erdos Problems #705,
https://www.erdosproblems.com/705. Moved from `OpenConjectures/GraphTheory/ErdosProblem705`.
-/
public theorem ExistsGirthThreshold_refuted : ¬ EP705.ExistsGirthThreshold := by
  rintro ⟨k, hk⟩
  obtain ⟨s, G, hunit, hG⟩ := spindle
  let e : G.UnitDistEmbedding ℂ := ⟨⟨Subtype.val, Subtype.val_injective⟩, fun {x y} ↦ hunit x y⟩
  obtain ⟨d, H, hle, hg, hc⟩ := G.exists_high_girth_cartesianPower hG k
  obtain ⟨f⟩ := e.cartesianPower d
  exact hc (colorable_of_threshold k hk H f.p (fun h ↦ f.unit_dist (hle h)) hg)

end MathlibExt.GraphTheory.ErdosProblem705Wanted
