/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ComplexTorusTorsors
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Topology.Algebra.MvPolynomial
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.HornLifting
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Points
import MathlibExt.AlgebraicTopology.SingularHomology.RealizationComparison
import MathlibExt.AlgebraicTopology.SingularHomology.SmallChains.TwoSetQuasiIso
import MathlibExt.Analysis.Calculus.MvPolynomial
import MathlibExt.Analysis.Convex.StdSimplexHull
import MathlibExt.Topology.Convenient.StdSimplexRadialBoundary
import MathlibExt.Topology.FiberBundle.SerreLifting

/-!
# Borel comparison for `Gm`-torsors over complex varieties

Let `X` and `Y` be complex varieties, `A` an action of the multiplicative group `Gm` on `X` and
`q : X ⟶ Y` a `Gm`-torsor for `A` (`TorusTorsor`). The canonical map from the Borel model of the
homotopy quotient of the complex points of `X` by the topological group `ℂˣ` to the complex points
of `Y` is bijective on rational cohomology, the cohomology of the constant sheaf.

## Main results

* `WantedExt.AlgebraicGeometry.ComplexTorusBorelComparisonWanted.free_torus_quotient_comparison`:
  the comparison, in every integral degree.

## Proof outline

1. A smooth surjective morphism has continuous local sections on complex points, and the action on
   complex points is free with continuous division. So the quotient map is a principal bundle, and
   the diagonal of the singular sets of the bar construction is a trivial Kan fibration over the
   singular set of the base. The map from the Borel model to the base is thus an isomorphism on
   singular homology.
2. Real algebraic sets have a basis of contractible open sets, by an elementary induction on the
   number of variables which follows the real roots of polynomials. So the complex points of a
   variety have one. So does the geometric realization of a simplicial set.
3. On a space with a basis of contractible open sets, the rational singular cochains resolve the
   constant sheaf and compute its cohomology, naturally in the space.

## References

* Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHES 34 (1968), §§2--3.
* Edidin--Graham, *Equivariant intersection theory*,
  https://arxiv.org/abs/alg-geom/9603008, §2.
-/

set_option linter.style.longFile 0

noncomputable section

namespace ComplexTorusBorelComparison

/-- Every neighborhood of a point contains a contractible open neighborhood of the point. -/
private def HasContractibleBasis (Z : Type) [TopologicalSpace Z] : Prop :=
  ∀ (x : Z) (W : Set Z), IsOpen W → x ∈ W → ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ ContractibleSpace V

end ComplexTorusBorelComparison

/-! ### Counting the roots of a polynomial with polynomial coefficients

A change of coordinates makes finitely many nonzero real polynomials monic, up to a unit, in the
first variable. The number of distinct complex roots of such a polynomial over a point of the base
is determined by which of finitely many polynomials in the remaining variables vanish there, and
along a family with constantly many distinct complex roots the real roots move bijectively. -/

namespace ComplexTorusBorelComparison.RootCount

open Filter Topology

/-- Finitely many nonzero polynomials become monic up to a unit in the first variable after one
polynomial change of coordinates, which is a homeomorphism of the coordinate space. -/
private theorem exists_change_of_coordinates {n : ℕ} (F : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    (h0 : (0 : MvPolynomial (Fin (n + 1)) ℝ) ∉ F) :
    ∃ (e : MvPolynomial (Fin (n + 1)) ℝ → MvPolynomial (Fin (n + 1)) ℝ)
      (Φ : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ)),
      (∀ f v, MvPolynomial.eval (Φ v) f = MvPolynomial.eval v (e f)) ∧
      ∀ f ∈ F, IsUnit (MvPolynomial.finSuccEquiv ℝ n (e f)).leadingCoeff := by
  classical
  let P : MvPolynomial (Fin (n + 1)) ℝ := ∏ f ∈ F, f
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f hf h ↦ h0 (h ▸ hf)
  let E := NoetherNormalization.varChange P
  have key (φ : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ)
      (f : MvPolynomial (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ) :
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (φ (MvPolynomial.X i))) f =
        MvPolynomial.eval v (φ f) := by
    have h : (MvPolynomial.aeval fun i ↦ MvPolynomial.eval v (φ (MvPolynomial.X i))) =
        (MvPolynomial.aeval v).comp φ := by
      ext i
      simp [MvPolynomial.aeval_eq_eval]
    simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun h f
  refine ⟨E, ⟨⟨fun v i ↦ MvPolynomial.eval v (E (MvPolynomial.X i)),
    fun v i ↦ MvPolynomial.eval v (E.symm (MvPolynomial.X i)), ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    funext i
    simpa using key E.toAlgHom (E.symm (MvPolynomial.X i)) v
  · intro v
    funext i
    simpa using key E.symm.toAlgHom (E (MvPolynomial.X i)) v
  · exact continuous_pi fun i ↦ MvPolynomial.continuous_eval _
  · exact continuous_pi fun i ↦ MvPolynomial.continuous_eval _
  · exact fun f v ↦ key E.toAlgHom f v
  · intro f hf
    have h := NoetherNormalization.varChange_leadingCoeff_isUnit P hP
    change IsUnit (MvPolynomial.finSuccEquiv ℝ n (E P)).leadingCoeff at h
    simp only [P, map_prod, Polynomial.leadingCoeff_prod] at h
    exact (IsUnit.prod_iff.mp h) f hf

/-- Specialization of the coefficients of a polynomial at a point. -/
private abbrev spec {n : ℕ} (y : Fin n → ℝ) (g : Polynomial (MvPolynomial (Fin n) ℝ)) :
    Polynomial ℝ :=
  g.map (MvPolynomial.eval y)

/-- The sum over the `k`-element subsets of the products of the differences of their elements. -/
private def diffPoly (d k : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
    ∏ p ∈ S.offDiag, (MvPolynomial.X p.1 - MvPolynomial.X p.2)

private theorem diffPoly_isSymmetric (d k : ℕ) : (diffPoly d k).IsSymmetric := by
  classical
  intro e
  simp only [diffPoly, map_sum, map_prod, map_sub, MvPolynomial.rename_X]
  refine Finset.sum_equiv (Equiv.finsetCongr e) ?_ ?_
  · intro S
    simp [Finset.mem_powersetCard]
  · intro S _
    refine Finset.prod_equiv (Equiv.prodCongr e e) ?_ ?_
    · rintro ⟨i, j⟩
      simp
    · rintro ⟨i, j⟩ _
      rfl

private theorem eval_diffPoly_eq_zero {d k : ℕ} (r : Fin d → ℂ)
    (hk : (Finset.univ.image r).card < k) : MvPolynomial.aeval r (diffPoly d k) = 0 := by
  classical
  simp only [diffPoly, map_sum, map_prod, map_sub, MvPolynomial.aeval_X]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hS' := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨i, hi, j, hj, hij, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := Finset.univ.image r) (hS' ▸ hk) (f := r) (by intro i _; simp)
  exact Finset.prod_eq_zero (i := (i, j)) (by simp [hi, hj, hij]) (by simp [h])

private theorem eval_diffPoly_ne_zero {d : ℕ} (r : Fin d → ℂ) :
    MvPolynomial.aeval r (diffPoly d (Finset.univ.image r).card) ≠ 0 := by
  classical
  set T := Finset.univ.image r with hT
  simp only [diffPoly, map_sum, map_prod, map_sub, MvPolynomial.aeval_X]
  let V : ℂ := ∏ p ∈ T.offDiag, (p.1 - p.2)
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2
  have hval (S : Finset (Fin d)) (hS : S ∈ Finset.powersetCard T.card Finset.univ) :
      ∏ p ∈ S.offDiag, (r p.1 - r p.2) = if Set.InjOn r S then V else 0 := by
    split_ifs with h
    · have himg : S.image r = T := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_image (Finset.subset_univ S))
        (by rw [Finset.card_image_of_injOn h, (Finset.mem_powersetCard.mp hS).2])
      refine Finset.prod_bij (fun p _ ↦ (r p.1, r p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
        exact Finset.mem_offDiag.mpr ⟨himg ▸ Finset.mem_image_of_mem r h1,
          himg ▸ Finset.mem_image_of_mem r h2, fun hr ↦ h3 (h h1 h2 hr)⟩
      · intro p hp q hq hpq
        obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.mp hp
        obtain ⟨h3, h4, -⟩ := Finset.mem_offDiag.mp hq
        exact Prod.ext (h h1 h3 (congrArg Prod.fst hpq)) (h h2 h4 (congrArg Prod.snd hpq))
      · rintro ⟨a, b⟩ hab
        obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hab
        rw [← himg] at h1 h2
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, fun hij ↦ h3 (congrArg r hij)⟩, rfl⟩
      · intro p _
        rfl
    · simp only [Set.InjOn, not_forall] at h
      obtain ⟨i, hi, j, hj, hr, hij⟩ := h
      exact Finset.prod_eq_zero (i := (i, j)) (Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩)
        (by simp [hr])
  rw [Finset.sum_congr rfl hval, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ?_)) hV
  choose σ hσ using fun t : T ↦ Finset.mem_image.mp t.2
  have hσinj : Function.Injective σ := fun a b hab ↦
    Subtype.ext (by rw [← (hσ a).2, ← (hσ b).2, hab])
  refine ⟨Finset.univ.image σ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, ?_⟩, ?_⟩⟩
  · rw [Finset.card_image_of_injective _ hσinj, Finset.card_univ, Fintype.card_coe]
  · intro i hi j hj hij
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
    rw [(hσ a).2, (hσ b).2] at hij
    rw [Subtype.ext hij]

/-- Polynomials in the coefficients whose zero pattern determines the number of distinct complex
roots of a specialization. -/
private theorem exists_discriminants {n : ℕ} (g : Polynomial (MvPolynomial (Fin n) ℝ))
    (hg : IsUnit g.leadingCoeff) :
    ∃ D : Finset (MvPolynomial (Fin n) ℝ), ∀ y₁ y₂ : Fin n → ℝ,
      (∀ P ∈ D, MvPolynomial.eval y₁ P = 0 ↔ MvPolynomial.eval y₂ P = 0) →
      ((spec y₁ g).aroots ℂ).toFinset.card = ((spec y₂ g).aroots ℂ).toFinset.card := by
  classical
  let d := g.natDegree
  let E (k : ℕ) : MvPolynomial.symmetricSubalgebra (Fin d) ℝ :=
    ⟨diffPoly d k, diffPoly_isSymmetric d k⟩
  let v : MvPolynomial (Fin n) ℝ := ↑hg.unit⁻¹
  have hv : v * g.leadingCoeff = 1 := hg.val_inv_mul
  let Q (k : ℕ) : MvPolynomial (Fin n) ℝ := MvPolynomial.aeval
    (fun i : Fin (Fintype.card (Fin d)) ↦ (-1) ^ (i.1 + 1) * (v * g.coeff (d - (i.1 + 1))))
      ((MvPolynomial.esymmAlgEquiv (Fin d) ℝ rfl).symm (E k))
  have hlead (y : Fin n → ℝ) : MvPolynomial.eval y g.leadingCoeff ≠ 0 :=
    (hg.map (MvPolynomial.eval y)).ne_zero
  have hdeg (y : Fin n → ℝ) : (spec y g).natDegree = d :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead y)
  have hcard (y : Fin n → ℝ) : Multiset.card ((spec y g).aroots ℂ) = d := by
    rw [IsAlgClosed.card_aroots_eq_natDegree, hdeg]
  have hroots (y : Fin n → ℝ) : ∃ r : Fin d → ℂ,
      Finset.univ.image r = ((spec y g).aroots ℂ).toFinset ∧
      ∀ k, ((MvPolynomial.eval y (Q k) : ℝ) : ℂ) = MvPolynomial.aeval r (diffPoly d k) := by
    set m := (spec y g).aroots ℂ with hm
    have hc : Fintype.card (Fin d) = Fintype.card m.ToType := by simp [hcard y, m]
    let e := Fintype.equivOfCardEq hc
    refine ⟨(fun x : m.ToType ↦ x.1) ∘ e, ?_, fun k ↦ ?_⟩
    · ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
        Multiset.mem_toFinset]
      constructor
      · rintro ⟨i, rfl⟩
        exact Multiset.coe_mem
      · intro hz
        let w : m.ToType := ⟨z, ⟨0, Multiset.count_pos.mpr hz⟩⟩
        exact ⟨e.symm w, congrArg (fun x : m.ToType ↦ x.1) (e.apply_symm_apply w)⟩
    · have h := MvPolynomial.symmetricSubalgebra.aevalMultiset_map_of_card_eq
        (σ := Fin d) (R := ℝ) (fun x : m.ToType ↦ x.1) (E k) hc
      rw [Multiset.map_univ_coe] at h
      rw [← h, MvPolynomial.symmetricSubalgebra.aevalMultiset_apply]
      have hcomp : (Complex.ofRealAm.comp (MvPolynomial.aeval y)).comp (MvPolynomial.aeval
          (fun i : Fin (Fintype.card (Fin d)) ↦
            (-1) ^ (i.1 + 1) * (v * g.coeff (d - (i.1 + 1))))) =
          MvPolynomial.aeval (fun i : Fin _ ↦ m.esymm (i + 1)) := by
        ext i
        have hi : i.1 + 1 ≤ d := by have := i.2; simp only [Fintype.card_fin] at this; lia
        have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits
          (IsAlgClosed.splits ((spec y g).map (algebraMap ℝ ℂ)))
          (k := d - (i.1 + 1)) (by
            rw [Polynomial.natDegree_map, hdeg]
            exact Nat.sub_le _ _)
        rw [Polynomial.natDegree_map, hdeg, Nat.sub_sub_self hi, Polynomial.leadingCoeff_map,
          Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (hlead y),
          Polynomial.coeff_map, Polynomial.coeff_map] at hvieta
        have hv' : ((MvPolynomial.eval y v : ℝ) : ℂ) *
            ((MvPolynomial.eval y g.leadingCoeff : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← map_mul, hv, map_one, Complex.ofReal_one]
        have hs : ((-1 : ℂ) ^ (i.1 + 1)) * (-1) ^ (i.1 + 1) = 1 := by
          rw [← mul_pow]
          simp
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_eq_eval,
          map_mul, map_pow, map_neg, map_one, Complex.ofRealAm_coe]
        simp only [Complex.coe_algebraMap] at hvieta
        rw [hvieta]
        change _ = ((spec y g).aroots ℂ).esymm (i.1 + 1)
        calc _ = ((-1 : ℂ) ^ (i.1 + 1) * (-1) ^ (i.1 + 1)) * (((MvPolynomial.eval y v : ℝ) : ℂ) *
              ((MvPolynomial.eval y g.leadingCoeff : ℝ) : ℂ)) *
              ((spec y g).aroots ℂ).esymm (i.1 + 1) := by
              rw [Polynomial.aroots_def]
              ring
          _ = _ := by rw [hs, hv', one_mul, one_mul]
      have := DFunLike.congr_fun hcomp ((MvPolynomial.esymmAlgEquiv (Fin d) ℝ rfl).symm (E k))
      rw [← this]
      simp [Q, MvPolynomial.aeval_eq_eval]
  have hle (y₁ y₂ : Fin n → ℝ) (h : ∀ k ≤ d, MvPolynomial.eval y₂ (Q k) = 0 →
      MvPolynomial.eval y₁ (Q k) = 0) :
      ((spec y₁ g).aroots ℂ).toFinset.card ≤ ((spec y₂ g).aroots ℂ).toFinset.card := by
    obtain ⟨r₁, h₁, e₁⟩ := hroots y₁
    obtain ⟨r₂, h₂, e₂⟩ := hroots y₂
    rw [← h₁, ← h₂]
    by_contra! hlt
    refine eval_diffPoly_ne_zero r₁ ?_
    rw [← e₁, h _ (by simpa using Finset.card_image_le (s := Finset.univ) (f := r₁)) ?_,
      Complex.ofReal_zero]
    exact Complex.ofReal_eq_zero.mp ((e₂ _).trans (eval_diffPoly_eq_zero r₂ hlt))
  refine ⟨(Finset.range (d + 1)).image Q, fun y₁ y₂ h ↦ le_antisymm ?_ ?_⟩
  · exact hle y₁ y₂ fun k hk ↦ (h (Q k) (Finset.mem_image_of_mem Q (by simp; lia))).mpr
  · exact hle y₂ y₁ fun k hk ↦ (h (Q k) (Finset.mem_image_of_mem Q (by simp; lia))).mp

private theorem pow_card_le_norm_prod (r : ℂ) (ε : ℝ) (hε : 0 < ε) (m : Multiset ℂ)
    (h : ∀ s ∈ m, ε ≤ ‖r - s‖) :
    ε ^ Multiset.card m ≤ ‖(m.map fun s ↦ r - s).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self a m))
      (ih fun s hs ↦ h s (Multiset.mem_cons_of_mem hs)) (by positivity) (norm_nonneg _)

private theorem mem_roots_iff_mem_aroots (p : Polynomial ℝ) (x : ℝ) :
    x ∈ p.roots.toFinset ↔ (x : ℂ) ∈ p.aroots ℂ := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.mem_aroots, Polynomial.IsRoot.def]
  refine and_congr_right fun _ ↦ ?_
  have h : Polynomial.aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
    simpa using Polynomial.aeval_algebraMap_apply ℂ x p
  rw [h, Complex.ofReal_eq_zero]

private theorem conj_mem_aroots (p : Polynomial ℝ) (z : ℂ) (hz : z ∈ p.aroots ℂ) :
    (starRingEnd ℂ) z ∈ p.aroots ℂ := by
  rw [Polynomial.mem_aroots] at hz ⊢
  exact ⟨hz.1, by rw [Polynomial.aeval_conj, hz.2, map_zero]⟩

/-- A complex root persists nearby in a family with continuous coefficients. -/
private theorem eventually_exists_root {T : Type*} [TopologicalSpace T] (p : T → Polynomial ℝ)
    (d : ℕ) (c : ℝ) (hc0 : c ≠ 0) (hd : ∀ t, (p t).natDegree = d)
    (hl : ∀ t, (p t).leadingCoeff = c) (hc : ∀ i, Continuous fun t ↦ (p t).coeff i) (t₀ : T)
    (r : ℂ) (hr : r ∈ (p t₀).aroots ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∃ s ∈ (p t).aroots ℂ, ‖s - r‖ < ε := by
  have hcont : Continuous fun t ↦ Polynomial.aeval r (p t) := by
    have (t : T) : Polynomial.aeval r (p t) =
        ∑ i ∈ Finset.range (d + 1), ((p t).coeff i : ℂ) * r ^ i := by
      rw [Polynomial.aeval_eq_sum_range, hd]
      simp [Complex.real_smul]
    simp only [this]
    exact continuous_finsetSum _ fun i _ ↦
      (Complex.continuous_ofReal.comp (hc i)).mul continuous_const
  have h0 : Polynomial.aeval r (p t₀) = 0 := (Polynomial.mem_aroots.mp hr).2
  have hpos : 0 < |c| * ε ^ d := mul_pos (abs_pos.mpr hc0) (pow_pos hε d)
  have hev : ∀ᶠ t in 𝓝 t₀, ‖Polynomial.aeval r (p t)‖ < |c| * ε ^ d := by
    have h := hcont.norm.tendsto t₀
    rw [h0, norm_zero] at h
    exact h.eventually_lt_const hpos
  filter_upwards [hev] with t ht
  by_contra! hfar
  refine ht.not_ge ?_
  have hsplit := IsAlgClosed.splits ((p t).map (algebraMap ℝ ℂ))
  have hprod := hsplit.eval_eq_prod_roots r
  rw [Polynomial.leadingCoeff_map, hl, Polynomial.eval_map_algebraMap] at hprod
  rw [hprod, norm_mul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  have hcard : Multiset.card ((p t).aroots ℂ) = d := by
    rw [IsAlgClosed.card_aroots_eq_natDegree, hd]
  rw [← hcard]
  exact pow_card_le_norm_prod r ε hε _ fun s hs ↦ norm_sub_rev s r ▸ hfar s hs

/-- Along a family whose number of distinct complex roots is locally constant, the real roots move
continuously and bijectively. -/
private theorem eventually_realRoots {T : Type*} [TopologicalSpace T] (p : T → Polynomial ℝ)
    (d : ℕ) (c : ℝ) (hc0 : c ≠ 0) (hd : ∀ t, (p t).natDegree = d)
    (hl : ∀ t, (p t).leadingCoeff = c) (hc : ∀ i, Continuous fun t ↦ (p t).coeff i) (t₀ : T)
    (hcount : ∀ᶠ t in 𝓝 t₀,
      ((p t).aroots ℂ).toFinset.card = ((p t₀).aroots ℂ).toFinset.card)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∃ ρ : (p t₀).roots.toFinset ≃ (p t).roots.toFinset,
      ∀ r, |(ρ r : ℝ) - r| < ε := by
  classical
  set R := ((p t₀).aroots ℂ).toFinset with hR
  obtain ⟨δ, hδ, hδε, hsep⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ a ∈ R, ∀ b ∈ R, ‖a - b‖ < 2 * δ → a = b := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ ε :=
      (eventually_le_nhds hε).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ R.offDiag, 2 * δ < ‖q.1 - q.2‖ := by
      refine (Finset.eventually_all _).mpr fun q hq ↦ ?_
      have hpos : 0 < ‖q.1 - q.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hq).2.2)
      have ht : Tendsto (fun δ : ℝ ↦ 2 * δ) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul (2 : ℝ)).tendsto 0
      exact (ht.eventually_lt_const hpos).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    refine ⟨δ, h3, h1, fun a ha b hb hab ↦ ?_⟩
    by_contra hne
    exact (h2 (a, b) (Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩)).not_gt hab
  have hnear : ∀ᶠ t in 𝓝 t₀, ∀ r ∈ R, ∃ s ∈ (p t).aroots ℂ, ‖s - r‖ < δ :=
    (Finset.eventually_all R).mpr fun r hr ↦ eventually_exists_root p d c hc0 hd hl hc t₀ r
      (Multiset.mem_toFinset.mp hr) δ hδ
  filter_upwards [hcount, hnear] with t hcard hn
  choose! σ hσ hσδ using hn
  set S := ((p t).aroots ℂ).toFinset with hS
  have hinj : Set.InjOn σ R := by
    intro a ha b hb hab
    refine hsep a ha b hb ?_
    calc ‖a - b‖ = ‖(σ b - b) - (σ a - a)‖ := by rw [hab]; congr 1; ring
      _ ≤ ‖σ b - b‖ + ‖σ a - a‖ := norm_sub_le _ _
      _ < 2 * δ := by linarith [hσδ a ha, hσδ b hb]
  have himg : R.image σ = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun r hr ↦ Multiset.mem_toFinset.mpr (hσ r hr))
    (by rw [Finset.card_image_of_injOn hinj, hcard])
  have hstar (z : ℂ) : ‖(starRingEnd ℂ) z‖ = ‖z‖ := RCLike.norm_conj z
  have hreal (r : ℝ) (hr : (r : ℂ) ∈ R) : ((σ r).re : ℂ) = σ r := by
    have hmem : (starRingEnd ℂ) (σ r) ∈ S :=
      Multiset.mem_toFinset.mpr (conj_mem_aroots _ _ (hσ r hr))
    rw [← himg] at hmem
    obtain ⟨b, hb, hbσ⟩ := Finset.mem_image.mp hmem
    have hbr : (r : ℂ) = b := by
      refine hsep _ hr b hb ?_
      have h1 : ‖(starRingEnd ℂ) (σ r) - r‖ < δ := by
        have : (starRingEnd ℂ) (σ r) - r = (starRingEnd ℂ) (σ r - r) := by simp
        rw [this, hstar]
        exact hσδ r hr
      calc ‖(r : ℂ) - b‖ = ‖(σ b - b) - ((starRingEnd ℂ) (σ r) - r)‖ := by
            rw [hbσ]; congr 1; ring
        _ ≤ ‖σ b - b‖ + ‖(starRingEnd ℂ) (σ r) - r‖ := norm_sub_le _ _
        _ < 2 * δ := by linarith [hσδ b hb]
    rw [← hbr] at hbσ
    exact Complex.conj_eq_iff_re.mp hbσ.symm
  have hmemR (r : (p t₀).roots.toFinset) : ((r : ℝ) : ℂ) ∈ R :=
    Multiset.mem_toFinset.mpr ((mem_roots_iff_mem_aroots _ _).mp r.2)
  let f : (p t₀).roots.toFinset → (p t).roots.toFinset := fun r ↦ ⟨(σ (r : ℝ)).re,
    (mem_roots_iff_mem_aroots _ _).mpr (by rw [hreal r (hmemR r)]; exact hσ _ (hmemR r))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h : (σ (a : ℝ)).re = (σ (b : ℝ)).re := congrArg Subtype.val hab
      have h' : σ (a : ℝ) = σ (b : ℝ) := by
        rw [← hreal a (hmemR a), ← hreal b (hmemR b), h]
      exact Subtype.ext (Complex.ofReal_injective (hinj (hmemR a) (hmemR b) h'))
    · intro s
      have hs : ((s : ℝ) : ℂ) ∈ S :=
        Multiset.mem_toFinset.mpr ((mem_roots_iff_mem_aroots _ _).mp s.2)
      rw [← himg] at hs
      obtain ⟨z, hz, hzs⟩ := Finset.mem_image.mp hs
      have hz' : (starRingEnd ℂ) z ∈ R :=
        Multiset.mem_toFinset.mpr (conj_mem_aroots _ _ (Multiset.mem_toFinset.mp hz))
      have hzz : (starRingEnd ℂ) z = z := by
        refine hsep _ hz' z hz ?_
        have h1 : ‖(s : ℂ) - z‖ < δ := hzs ▸ hσδ z hz
        have h2 : ‖(s : ℂ) - (starRingEnd ℂ) z‖ < δ := by
          have : ((s : ℝ) : ℂ) - (starRingEnd ℂ) z = (starRingEnd ℂ) ((s : ℂ) - z) := by simp
          rw [this, hstar]
          exact h1
        calc ‖(starRingEnd ℂ) z - z‖ = ‖((s : ℂ) - z) - ((s : ℂ) - (starRingEnd ℂ) z)‖ := by
              congr 1; ring
          _ ≤ ‖(s : ℂ) - z‖ + ‖(s : ℂ) - (starRingEnd ℂ) z‖ := norm_sub_le _ _
          _ < 2 * δ := by linarith
      have hzre : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp hzz
      refine ⟨⟨z.re, (mem_roots_iff_mem_aroots _ _).mpr
        (by rw [hzre]; exact Multiset.mem_toFinset.mp hz)⟩, Subtype.ext ?_⟩
      change (σ (z.re : ℂ)).re = s
      rw [hzre, hzs, Complex.ofReal_re]
  refine ⟨Equiv.ofBijective f hf, fun r ↦ ?_⟩
  change |(σ (r : ℝ)).re - r| < ε
  have h : |(σ (r : ℝ) - (r : ℝ)).re| ≤ ‖σ (r : ℝ) - (r : ℝ)‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.ofReal_re] at h
  exact (h.trans_lt (hσδ _ (hmemR r))).trans_le hδε

end ComplexTorusBorelComparison.RootCount

/-! ### Real algebraic sets have a basis of contractible open sets

Every point of `ℝⁿ` has arbitrarily small open neighborhoods which contract to it and, before the
final time, preserve the vanishing of each of finitely many given polynomials. The proof is by
induction on `n`, moving the real roots over a contraction of the base in the last step. -/

namespace ComplexTorusBorelComparison.AlgebraicContraction

open Set Filter Topology

/-- The `i`-th smallest element of a finite set of reals, and `0` beyond its cardinality. -/
private def nth (K : Finset ℝ) (i : ℕ) : ℝ :=
  if h : i < K.card then K.orderEmbOfFin rfl ⟨i, h⟩ else 0

private theorem nth_mem {K : Finset ℝ} {i : ℕ} (h : i < K.card) : nth K i ∈ K := by
  rw [nth, dite_eq_left h]
  exact Finset.orderEmbOfFin_mem _ _ _

private theorem nth_lt {K : Finset ℝ} {i j : ℕ} (hij : i < j) (hj : j < K.card) :
    nth K i < nth K j := by
  rw [nth, nth, dite_eq_left hj, dite_eq_left (hij.trans hj)]
  exact (K.orderEmbOfFin rfl).strictMono hij

private theorem exists_nth {K : Finset ℝ} {x : ℝ} (hx : x ∈ K) :
    ∃ i, i < K.card ∧ nth K i = x := by
  have h : x ∈ Set.range (K.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, i.2, by rw [nth, dite_eq_left i.2]⟩

private theorem nth_lt_add {K K' : Finset ℝ} {ρ : ℝ → ℝ} {ε : ℝ} (hinj : InjOn ρ K)
    (hmap : ∀ r ∈ K, ρ r ∈ K') (hlt : ∀ r ∈ K, ρ r < r + ε) {i : ℕ} (hi : i < K.card) :
    nth K' i < nth K i + ε := by
  by_contra! hcon
  have hle : ∀ j ∈ Finset.range (i + 1), nth K j ≤ nth K i := fun j hj ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with h | h
    · exact (nth_lt h hi).le
    · rw [h]
  have hmem : ∀ j ∈ Finset.range (i + 1), nth K j ∈ K := fun j hj ↦
    nth_mem (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hi)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range (i + 1))
    (t := (Finset.range i).image (nth K')) (fun j ↦ ρ (nth K j)) (fun j hj ↦ by
      obtain ⟨k, hk, hkeq⟩ := exists_nth (hmap _ (hmem j hj))
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, hkeq⟩)
      by_contra! hik
      have h1 : nth K' i ≤ nth K' k := by
        rcases hik.lt_or_eq with h | h
        · exact (nth_lt h hk).le
        · rw [h]
      have h2 := hlt _ (hmem j hj)
      have h3 := hle j hj
      linarith) (fun j hj k hk hjk ↦ by
      have h := hinj (hmem j hj) (hmem k hk) hjk
      rcases lt_trichotomy j k with hlt' | heq | hlt'
      · exact absurd h (nth_lt hlt' (lt_of_le_of_lt (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hk)) hi)).ne
      · exact heq
      · exact absurd h (nth_lt hlt' (lt_of_le_of_lt (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hj)) hi)).ne')
  have := hcard.trans Finset.card_image_le
  simp at this

/-- Piecewise linear map which, when `ξ` is strictly increasing on `0..m`, carries `ξ i` to `ξ' i`
for `i ≤ m` (and is monotone when `ξ'` is also strictly increasing). -/
private def interp (m : ℕ) (ξ ξ' : ℕ → ℝ) (z : ℝ) : ℝ :=
  ξ' 0 + ∑ i ∈ Finset.range m,
    (ξ' (i + 1) - ξ' i) * max 0 (min 1 ((z - ξ i) / (ξ (i + 1) - ξ i)))

private theorem interp_continuous (m : ℕ) (ξ ξ' : ℕ → ℝ) : Continuous (interp m ξ ξ') := by
  unfold interp
  fun_prop

private theorem interp_mono {m : ℕ} {ξ ξ' : ℕ → ℝ} (h : ∀ i < m, ξ i < ξ (i + 1))
    (h' : ∀ i < m, ξ' i < ξ' (i + 1)) : Monotone (interp m ξ ξ') := by
  intro z w hzw
  unfold interp
  gcongr with i hi
  · exact (sub_pos.mpr (h' i (Finset.mem_range.mp hi))).le
  · exact (sub_pos.mpr (h i (Finset.mem_range.mp hi))).le

private theorem interp_eq {m : ℕ} {ξ ξ' : ℕ → ℝ} (h : ∀ i < m, ξ i < ξ (i + 1)) {j : ℕ}
    (hj : j < m) {z : ℝ} (h1 : ξ j ≤ z) (h2 : z ≤ ξ (j + 1)) :
    interp m ξ ξ' z = ξ' j + (ξ' (j + 1) - ξ' j) * ((z - ξ j) / (ξ (j + 1) - ξ j)) := by
  have hmono : ∀ i k, i ≤ k → k ≤ m → ξ i ≤ ξ k := by
    intro i k hik
    induction hik with
    | refl => exact fun _ ↦ le_rfl
    | step _ ih => exact fun hk ↦ (ih (by lia)).trans (h _ (by lia)).le
  have hsum : ∀ k, k ≤ m → ξ' 0 + ∑ i ∈ Finset.range k,
      (ξ' (i + 1) - ξ' i) * max 0 (min 1 ((z - ξ i) / (ξ (i + 1) - ξ i))) =
      if k ≤ j then ξ' k else ξ' j + (ξ' (j + 1) - ξ' j) * ((z - ξ j) / (ξ (j + 1) - ξ j)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hpos : 0 < ξ (k + 1) - ξ k := sub_pos.mpr (h k (by lia))
      rw [Finset.sum_range_succ, ← add_assoc, ih (by lia)]
      rcases lt_trichotomy k j with hkj | rfl | hkj
      · have h3 : 1 ≤ (z - ξ k) / (ξ (k + 1) - ξ k) := by
          rw [le_div_iff₀ hpos]
          linarith [hmono (k + 1) j hkj hj.le]
        rw [ite_eq_left hkj.le, ite_eq_left (Nat.succ_le_iff.mpr hkj), min_eq_left h3,
          max_eq_right zero_le_one]
        ring
      · have h3 : (z - ξ k) / (ξ (k + 1) - ξ k) ≤ 1 := by
          rw [div_le_one hpos]
          linarith
        rw [ite_eq_left le_rfl, ite_eq_right (by lia), min_eq_right h3,
          max_eq_right (div_nonneg (by linarith) hpos.le)]
      · have h3 : (z - ξ k) / (ξ (k + 1) - ξ k) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hmono (j + 1) k hkj (by lia)]) hpos.le
        rw [ite_eq_right (by lia), ite_eq_right (by lia), max_eq_left ((min_le_right _ _).trans h3)]
        ring
  have := hsum m le_rfl
  rwa [ite_eq_right (by lia)] at this

private theorem exists_segment {m : ℕ} {ξ : ℕ → ℝ} {z : ℝ} (h0 : ξ 0 ≤ z) (hm : z < ξ m) :
    ∃ j < m, ξ j ≤ z ∧ z < ξ (j + 1) := by
  induction m with
  | zero => exact absurd hm (not_lt.mpr h0)
  | succ m ih =>
    rcases lt_or_ge z (ξ m) with h | h
    · obtain ⟨j, hj, h1⟩ := ih h
      exact ⟨j, by lia, h1⟩
    · exact ⟨m, by lia, h, hm⟩

/-- `interp` sends interior points of `[ξ 0, ξ m]` to interior points, nodes to nodes, and only
nodes to nodes. -/
private theorem interp_node_iff {m : ℕ} {ξ ξ' : ℕ → ℝ} (h : ∀ i < m, ξ i < ξ (i + 1))
    (h' : ∀ i < m, ξ' i < ξ' (i + 1)) {z : ℝ} (h0 : ξ 0 ≤ z) (hm : z < ξ m) :
    ∃ j < m, ξ j ≤ z ∧ z < ξ (j + 1) ∧ ξ' j ≤ interp m ξ ξ' z ∧ interp m ξ ξ' z < ξ' (j + 1) ∧
      (interp m ξ ξ' z = ξ' j ↔ z = ξ j) := by
  obtain ⟨j, hj, h1, h2⟩ := exists_segment h0 hm
  have hp : 0 < ξ (j + 1) - ξ j := sub_pos.mpr (h j hj)
  have hp' : 0 < ξ' (j + 1) - ξ' j := sub_pos.mpr (h' j hj)
  have h3 : 0 ≤ (z - ξ j) / (ξ (j + 1) - ξ j) := div_nonneg (by linarith) hp.le
  have h4 : (z - ξ j) / (ξ (j + 1) - ξ j) < 1 := by
    rw [div_lt_one hp]
    linarith
  refine ⟨j, hj, h1, h2, ?_, ?_, ?_⟩ <;> rw [interp_eq h hj h1 h2.le]
  · nlinarith
  · nlinarith
  · constructor
    · intro h5
      have h6 : (ξ' (j + 1) - ξ' j) * ((z - ξ j) / (ξ (j + 1) - ξ j)) = 0 := by linarith
      rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 hp'.ne'
      · rcases div_eq_zero_iff.mp h7 with h8 | h8
        · linarith
        · exact absurd h8 hp.ne'
    · rintro rfl
      simp

/-! ### Neighboring zeros -/

/-- For `g` with finitely many zeros, the largest zero of `g` in `(e, c)`, or `e` if there is
none (defined via `sSup`). -/
private def pred (g : ℝ → ℝ) (e c : ℝ) : ℝ :=
  sSup (insert e {r | g r = 0 ∧ e < r ∧ r < c})

/-- For `g` with finitely many zeros, the smallest zero of `g` in `(c, e)`, or `e` if there is
none (defined via `pred`). -/
private def succ (g : ℝ → ℝ) (e c : ℝ) : ℝ :=
  -pred (fun r ↦ g (-r)) (-e) (-c)

private theorem pred_set_finite {g : ℝ → ℝ} (hfin : {r | g r = 0}.Finite) (e c : ℝ) :
    (insert e {r | g r = 0 ∧ e < r ∧ r < c}).Finite := by
  have h : {r | g r = 0 ∧ e < r ∧ r < c} ⊆ {r | g r = 0} := fun _ hr ↦ hr.1
  exact (hfin.subset h).insert e

private theorem pred_mem {g : ℝ → ℝ} (hfin : {r | g r = 0}.Finite) (e c : ℝ) :
    pred g e c = e ∨ (g (pred g e c) = 0 ∧ e < pred g e c ∧ pred g e c < c) :=
  (insert_nonempty e _).csSup_mem (pred_set_finite hfin e c)

private theorem le_pred_self {g : ℝ → ℝ} (hfin : {r | g r = 0}.Finite) (e c : ℝ) :
    e ≤ pred g e c :=
  le_csSup (pred_set_finite hfin e c).bddAbove (mem_insert _ _)

private theorem le_pred {g : ℝ → ℝ} (hfin : {r | g r = 0}.Finite) {e c r : ℝ} (h0 : g r = 0)
    (h1 : e < r) (h2 : r < c) : r ≤ pred g e c :=
  le_csSup (pred_set_finite hfin e c).bddAbove (mem_insert_of_mem _ ⟨h0, h1, h2⟩)

private theorem pred_eq {g : ℝ → ℝ} (hfin : {r | g r = 0}.Finite) {e c r : ℝ}
    (h : r = e ∨ (g r = 0 ∧ e < r ∧ r < c)) (hmax : ∀ s, g s = 0 → e < s → s < c → s ≤ r) :
    pred g e c = r := by
  apply le_antisymm
  · rcases pred_mem hfin e c with h1 | h1
    · rw [h1]
      rcases h with rfl | h
      · exact le_rfl
      · exact h.2.1.le
    · exact hmax _ h1.1 h1.2.1 h1.2.2
  · rcases h with rfl | h
    · exact le_pred_self hfin _ _
    · exact le_pred hfin h.1 h.2.1 h.2.2

private theorem succ_eq {g : ℝ → ℝ} (hfin : {r | g r = 0}.Finite) {e c r : ℝ}
    (h : r = e ∨ (g r = 0 ∧ c < r ∧ r < e)) (hmin : ∀ s, g s = 0 → c < s → s < e → r ≤ s) :
    succ g e c = r := by
  rw [succ, pred_eq (r := -r) (hfin.preimage neg_injective.injOn), neg_neg]
  · rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨by simpa using h.1, by linarith, by linarith⟩
  · intro s h1 h2 h3
    linarith [hmin (-s) h1 (by linarith) (by linarith)]

section Family

variable {E : Type*} [TopologicalSpace E]

/-- Zeros of the family `g` persist under small changes of the parameter. -/
private def Persist (g : E → ℝ → ℝ) : Prop :=
  ∀ y₀ r, g y₀ r = 0 → ∀ ε > 0, ∀ᶠ y in 𝓝 y₀, ∃ r', |r' - r| < ε ∧ g y r' = 0

private theorem pred_tendsto {g : E → ℝ → ℝ} (hg : Continuous fun p : E × ℝ ↦ g p.1 p.2)
    (hfin : ∀ y, {r | g y r = 0}.Finite) (hper : Persist g) {e c₀ : ℝ} {y₀ : E} (he : e < c₀)
    (hc : g y₀ c₀ ≠ 0) :
    Tendsto (fun p : E × ℝ ↦ pred (g p.1) e p.2) (𝓝 (y₀, c₀)) (𝓝 (pred (g y₀) e c₀)) := by
  have hp := pred_mem (hfin y₀) e c₀
  have hpc : pred (g y₀) e c₀ < c₀ := by
    rcases hp with h | h
    · rwa [h]
    · exact h.2.2
  have hep := le_pred_self (hfin y₀) e c₀
  have hgap : ∀ r, pred (g y₀) e c₀ < r → r ≤ c₀ → g y₀ r ≠ 0 := by
    intro r h1 h2 h3
    rcases h2.lt_or_eq with h4 | rfl
    · exact absurd (le_pred (hfin y₀) h3 (hep.trans_lt h1) h4) (not_le.mpr h1)
    · exact hc h3
  set p₀ := pred (g y₀) e c₀
  have hsnd : Tendsto (fun p : E × ℝ ↦ p.2) (𝓝 (y₀, c₀)) (𝓝 c₀) :=
    continuous_snd.tendsto (y₀, c₀)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hp with h | h
    · exact Eventually.of_forall fun p ↦ (h ▸ ha).trans_le (le_pred_self (hfin p.1) e p.2)
    · have hδ : 0 < min (p₀ - a) (min (p₀ - e) ((c₀ - p₀) / 2)) := by
        refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have h1 := (continuous_fst.tendsto (y₀, c₀)).eventually (hper y₀ p₀ h.1 _ hδ)
      have h2 : ∀ᶠ p : E × ℝ in 𝓝 (y₀, c₀), (c₀ + p₀) / 2 < p.2 :=
        hsnd.eventually (lt_mem_nhds (by linarith))
      filter_upwards [h1, h2] with p ⟨r, hr, hr0⟩ hp2
      have h3 := abs_lt.mp hr
      have h4 := min_le_left (p₀ - a) (min (p₀ - e) ((c₀ - p₀) / 2))
      have h5 := (min_le_right (p₀ - a) (min (p₀ - e) ((c₀ - p₀) / 2))).trans (min_le_left _ _)
      have h6 := (min_le_right (p₀ - a) (min (p₀ - e) ((c₀ - p₀) / 2))).trans (min_le_right _ _)
      exact lt_of_lt_of_le (by linarith) (le_pred (hfin p.1) hr0 (by linarith) (by linarith))
  · obtain ⟨b', hb1, hb2⟩ := exists_between (lt_min hb hpc)
    have hb3 := hb2.trans_le (min_le_left _ _)
    have hb4 := hb2.trans_le (min_le_right _ _)
    have h1 : ∀ᶠ p : E × ℝ in 𝓝 (y₀, c₀), ∀ s ∈ Icc (0 : ℝ) 1,
        g p.1 (b' + s * (p.2 - b')) ≠ 0 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦ ?_
      have hcont : Continuous fun q : (E × ℝ) × ℝ ↦ g q.1.1 (b' + q.2 * (q.1.2 - b')) :=
        hg.comp (f := fun q : (E × ℝ) × ℝ ↦ (q.1.1, b' + q.2 * (q.1.2 - b'))) (by fun_prop)
      refine hcont.continuousAt.eventually_ne (hgap _ ?_ ?_)
      · change p₀ < b' + s * (c₀ - b')
        nlinarith [hs.1]
      · change b' + s * (c₀ - b') ≤ c₀
        nlinarith [hs.2]
    have h2 : ∀ᶠ p : E × ℝ in 𝓝 (y₀, c₀), b' < p.2 := hsnd.eventually (lt_mem_nhds hb4)
    filter_upwards [h1, h2] with p hp1 hp2
    refine lt_trans ?_ hb3
    rcases pred_mem (hfin p.1) e p.2 with h | h
    · rw [h]
      linarith
    · by_contra! hcon
      have h3 : 0 < p.2 - b' := by linarith
      refine hp1 ((pred (g p.1) e p.2 - b') / (p.2 - b')) ⟨div_nonneg (by linarith) h3.le, ?_⟩ ?_
      · rw [div_le_one h3]
        linarith [h.2.2]
      · rw [div_mul_cancel₀ _ h3.ne', add_sub_cancel]
        exact h.1

private theorem succ_tendsto {g : E → ℝ → ℝ} (hg : Continuous fun p : E × ℝ ↦ g p.1 p.2)
    (hfin : ∀ y, {r | g y r = 0}.Finite) (hper : Persist g) {e c₀ : ℝ} {y₀ : E} (he : c₀ < e)
    (hc : g y₀ c₀ ≠ 0) :
    Tendsto (fun p : E × ℝ ↦ succ (g p.1) e p.2) (𝓝 (y₀, c₀)) (𝓝 (succ (g y₀) e c₀)) := by
  have h1 := pred_tendsto (g := fun y r ↦ g y (-r)) (e := -e) (c₀ := -c₀) (y₀ := y₀)
    (hg.comp (continuous_fst.prodMk continuous_snd.neg))
    (fun y ↦ (hfin y).preimage neg_injective.injOn) (fun y r hr ε hε ↦ by
      filter_upwards [hper y (-r) hr ε hε] with y' ⟨r', h1, h2⟩
      refine ⟨-r', ?_, by simpa using h2⟩
      rwa [show -r' - r = -(r' - -r) by ring, abs_neg]) (by linarith) (by simpa using hc)
  have h2 : Tendsto (fun p : E × ℝ ↦ (p.1, -p.2)) (𝓝 (y₀, c₀)) (𝓝 (y₀, -c₀)) :=
    (continuous_fst.prodMk continuous_snd.neg).tendsto (y₀, c₀)
  exact (h1.comp h2).neg

end Family

/-! ### Nodes -/

/-- The endpoints `e`, `f` and the zeros of `g` strictly between them. -/
private def nodes {g : ℝ → ℝ} (hfin : {r | g r = 0}.Finite) (e f : ℝ) : Finset ℝ :=
  insert e (insert f (hfin.toFinset.filter fun r ↦ e < r ∧ r < f))

section Nodes

variable {g g' : ℝ → ℝ} {hfin : {r | g r = 0}.Finite} {hfin' : {r | g' r = 0}.Finite} {e f : ℝ}

private theorem mem_nodes {x : ℝ} :
    x ∈ nodes hfin e f ↔ x = e ∨ x = f ∨ (g x = 0 ∧ e < x ∧ x < f) := by
  simp [nodes]

private theorem nodes_bounds (hef : e < f) {x : ℝ} (hx : x ∈ nodes hfin e f) : e ≤ x ∧ x ≤ f := by
  rcases mem_nodes.mp hx with rfl | rfl | h
  · exact ⟨le_rfl, hef.le⟩
  · exact ⟨hef.le, le_rfl⟩
  · exact ⟨h.2.1.le, h.2.2.le⟩

private theorem one_lt_card_nodes (hef : e < f) : 1 < (nodes hfin e f).card :=
  Finset.one_lt_card.mpr ⟨e, mem_nodes.mpr (Or.inl rfl), f, mem_nodes.mpr (Or.inr (Or.inl rfl)),
    hef.ne⟩

private theorem nth_nodes_zero (hef : e < f) : nth (nodes hfin e f) 0 = e := by
  obtain ⟨i, hi, h⟩ := exists_nth (K := nodes hfin e f) (mem_nodes.mpr (Or.inl rfl))
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact h
  · have h1 := nth_lt h0 hi
    rw [h] at h1
    exact absurd (nodes_bounds hef (nth_mem (h0.trans hi))).1 (not_le.mpr h1)

private theorem nth_nodes_last (hef : e < f) :
    nth (nodes hfin e f) ((nodes hfin e f).card - 1) = f := by
  obtain ⟨i, hi, h⟩ := exists_nth (K := nodes hfin e f) (mem_nodes.mpr (Or.inr (Or.inl rfl)))
  have h2 := one_lt_card_nodes (hfin := hfin) hef
  rcases (Nat.le_sub_one_of_lt hi).eq_or_lt with h0 | h0
  · rw [← h0, h]
  · have h1 := nth_lt (K := nodes hfin e f) h0 (by lia)
    rw [h] at h1
    exact absurd (nodes_bounds hef (nth_mem (K := nodes hfin e f)
      (i := (nodes hfin e f).card - 1) (by lia))).2 (not_le.mpr h1)

private theorem pred_succ_eq_nth (hef : e < f) {i : ℕ} (hi : i + 1 < (nodes hfin e f).card) {c : ℝ}
    (h1 : nth (nodes hfin e f) i < c) (h2 : c < nth (nodes hfin e f) (i + 1)) :
    pred g e c = nth (nodes hfin e f) i ∧ succ g f c = nth (nodes hfin e f) (i + 1) := by
  have hm := nth_mem (K := nodes hfin e f) (i := i) (by lia)
  have hm' := nth_mem hi
  have hb := nodes_bounds hef hm
  have hb' := nodes_bounds hef hm'
  have hle : ∀ j k, j ≤ k → k < (nodes hfin e f).card →
      nth (nodes hfin e f) j ≤ nth (nodes hfin e f) k := by
    intro j k hjk hk
    rcases hjk.lt_or_eq with h | rfl
    · exact (nth_lt h hk).le
    · exact le_rfl
  constructor
  · refine pred_eq hfin ?_ fun s hs0 hs1 hs2 ↦ ?_
    · rcases mem_nodes.mp hm with h | h | h
      · exact Or.inl h
      · linarith
      · exact Or.inr ⟨h.1, h.2.1, h1⟩
    · obtain ⟨k, hk, rfl⟩ := exists_nth (K := nodes hfin e f)
        (mem_nodes.mpr (Or.inr (Or.inr ⟨hs0, hs1, by linarith⟩)))
      by_contra! hcon
      have h3 : i < k := by
        by_contra! h4
        linarith [hle k i h4 (by lia)]
      linarith [hle (i + 1) k h3 hk]
  · refine succ_eq hfin ?_ fun s hs0 hs1 hs2 ↦ ?_
    · rcases mem_nodes.mp hm' with h | h | h
      · linarith
      · exact Or.inl h
      · exact Or.inr ⟨h.1, h2, h.2.2⟩
    · obtain ⟨k, hk, rfl⟩ := exists_nth (K := nodes hfin e f)
        (mem_nodes.mpr (Or.inr (Or.inr ⟨hs0, by linarith, hs2⟩)))
      by_contra! hcon
      have h3 : k < i + 1 := by
        by_contra! h4
        linarith [hle (i + 1) k h4 hk]
      linarith [hle k i (by lia) (by lia)]

private theorem exists_nodes_map (he' : g' e ≠ 0) (hf' : g' f ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (ρ : {r | g r = 0} → {r | g' r = 0}) (hinj : Function.Injective ρ)
    (hρ : ∀ r, |(ρ r : ℝ) - r| < ε) (hb : ∀ r : {r | g r = 0}, e < (r : ℝ) → (r : ℝ) < f →
      e < (ρ r : ℝ) ∧ (ρ r : ℝ) < f) :
    ∃ σ : ℝ → ℝ, InjOn σ (nodes hfin e f) ∧ (∀ r ∈ nodes hfin e f, σ r ∈ nodes hfin' e f) ∧
      ∀ r ∈ nodes hfin e f, |σ r - r| < ε := by
  classical
  let σ : ℝ → ℝ := fun r ↦ if h : g r = 0 ∧ e < r ∧ r < f then ρ ⟨r, h.1⟩ else r
  have hin : ∀ r (h : g r = 0 ∧ e < r ∧ r < f), σ r = ρ ⟨r, h.1⟩ := fun r h ↦ dite_eq_left h
  have hout : ∀ r, ¬(g r = 0 ∧ e < r ∧ r < f) → σ r = r := fun r h ↦ dite_eq_right h
  have hend : ∀ r ∈ nodes hfin e f, ¬(g r = 0 ∧ e < r ∧ r < f) → g' r ≠ 0 := by
    intro r hr h
    rcases mem_nodes.mp hr with rfl | rfl | h'
    · exact he'
    · exact hf'
    · exact absurd h' h
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro r hr s hs hrs
    by_cases h : g r = 0 ∧ e < r ∧ r < f <;> by_cases h' : g s = 0 ∧ e < s ∧ s < f
    · rw [hin r h, hin s h'] at hrs
      exact congrArg Subtype.val (hinj (Subtype.ext hrs))
    · rw [hin r h, hout s h'] at hrs
      exact absurd (hrs ▸ (ρ ⟨r, h.1⟩).2) (hend s hs h')
    · rw [hout r h, hin s h'] at hrs
      exact absurd (hrs ▸ (ρ ⟨s, h'.1⟩).2) (hend r hr h)
    · rwa [hout r h, hout s h'] at hrs
  · intro r hr
    by_cases h : g r = 0 ∧ e < r ∧ r < f
    · rw [hin r h]
      exact mem_nodes.mpr (Or.inr (Or.inr ⟨(ρ ⟨r, h.1⟩).2, hb ⟨r, h.1⟩ h.2.1 h.2.2⟩))
    · rw [hout r h]
      rcases mem_nodes.mp hr with h' | h' | h'
      · exact mem_nodes.mpr (Or.inl h')
      · exact mem_nodes.mpr (Or.inr (Or.inl h'))
      · exact absurd h' h
  · intro r _
    by_cases h : g r = 0 ∧ e < r ∧ r < f
    · rw [hin r h]
      exact hρ ⟨r, h.1⟩
    · rw [hout r h, sub_self, abs_zero]
      exact hε

private theorem same_side {a b c ε : ℝ} (h : |b - a| < ε) (h' : ε ≤ |a - c|) :
    (c < a ↔ c < b) ∧ (a < c ↔ b < c) := by
  have h1 := abs_lt.mp h
  rcases le_abs.mp h' with h2 | h2 <;> constructor <;> constructor <;> intro <;> linarith

private theorem nodes_close (he : g e ≠ 0) (hf : g f ≠ 0) (he' : g' e ≠ 0) (hf' : g' f ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (ρ : {r | g r = 0} ≃ {r | g' r = 0}) (hρ : ∀ r, |(ρ r : ℝ) - r| < ε)
    (hsep : ∀ r, g r = 0 → ε ≤ |r - e| ∧ ε ≤ |r - f|) :
    (nodes hfin' e f).card = (nodes hfin e f).card ∧
      ∀ i, |nth (nodes hfin' e f) i - nth (nodes hfin e f) i| < ε := by
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := exists_nodes_map (hfin := hfin) (hfin' := hfin') he' hf' hε ρ
    ρ.injective hρ fun r h1 h2 ↦ ⟨(same_side (hρ r) (hsep r r.2).1).1.mp h1,
      (same_side (hρ r) (hsep r r.2).2).2.mp h2⟩
  have hρ' : ∀ s, |(ρ.symm s : ℝ) - s| < ε := fun s ↦ by
    have := hρ (ρ.symm s)
    rwa [Equiv.apply_symm_apply, abs_sub_comm] at this
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_nodes_map (hfin := hfin') (hfin' := hfin) he hf hε ρ.symm
    ρ.symm.injective hρ' fun s h1 h2 ↦ by
      have h3 := hρ' s
      rw [abs_sub_comm] at h3
      exact ⟨(same_side h3 (hsep _ (ρ.symm s).2).1).1.mpr h1,
        (same_side h3 (hsep _ (ρ.symm s).2).2).2.mpr h2⟩
  have hcard : (nodes hfin' e f).card = (nodes hfin e f).card :=
    le_antisymm (Finset.card_le_card_of_injOn τ hτ2 hτ1) (Finset.card_le_card_of_injOn σ hσ2 hσ1)
  refine ⟨hcard, fun i ↦ ?_⟩
  by_cases hi : i < (nodes hfin e f).card
  · have h1 := nth_lt_add (ε := ε) hσ1 hσ2 (fun r hr ↦ by linarith [(abs_lt.mp (hσ3 r hr)).2]) hi
    have h2 := nth_lt_add (ε := ε) hτ1 hτ2 (fun r hr ↦ by linarith [(abs_lt.mp (hτ3 r hr)).2])
      (hcard ▸ hi)
    rw [abs_lt]
    constructor <;> linarith
  · rw [nth, nth, dite_eq_right hi, dite_eq_right (hcard ▸ hi), sub_self, abs_zero]
    exact hε

end Nodes

/-! ### Zeros moving along a homotopy of the base -/

/-- The zeros of the family `g` move without collisions along the paths `t ↦ H (t, y)`, `t < 1`,
and stay away from the two levels `e < f`. -/
private structure Motion {E : Type*} [TopologicalSpace E] (g : E → ℝ → ℝ) (H : ℝ × E → E)
    (e f : ℝ) : Prop where
  cont : Continuous fun p : E × ℝ ↦ g p.1 p.2
  fin : ∀ y, {r | g y r = 0}.Finite
  persist : Persist g
  contH : Continuous H
  start : ∀ y, H (0, y) = y
  lt : e < f
  ne_left : ∀ y, g y e ≠ 0
  ne_right : ∀ y, g y f ≠ 0
  move : ∀ y, ∀ t₀ < 1, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀,
    ∃ ρ : {r | g (H (t₀, y)) r = 0} ≃ {r | g (H (t, y)) r = 0}, ∀ r, |(ρ r : ℝ) - r| < ε

namespace Motion

variable {E : Type*} [TopologicalSpace E] {g : E → ℝ → ℝ} {H : ℝ × E → E} {e f : ℝ}

/-- The nodes over the point `H (t, y)`. -/
private def K (M : Motion g H e f) (t : ℝ) (y : E) : Finset ℝ :=
  nodes (M.fin (H (t, y))) e f

/-- The `i`-th node over the point `H (t, y)`. -/
private def ξ (M : Motion g H e f) (t : ℝ) (y : E) (i : ℕ) : ℝ := nth (M.K t y) i

private theorem close (M : Motion g H e f) (y : E) {t₀ : ℝ} (ht : t₀ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, (M.K t y).card = (M.K t₀ y).card ∧ ∀ i, |M.ξ t y i - M.ξ t₀ y i| < ε := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ {r | g (H (t₀, y)) r = 0}, δ < |r - e| ∧ δ < |r - f| := by
    refine (M.fin (H (t₀, y))).eventually_all.mpr fun r hr ↦ ?_
    have h2 : 0 < |r - e| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ M.ne_left _ (h ▸ hr))
    have h3 : 0 < |r - f| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ M.ne_right _ (h ▸ hr))
    exact nhdsWithin_le_nhds ((eventually_lt_nhds h2).and (eventually_lt_nhds h3))
  obtain ⟨δ, hδ, hδ0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hδ0' : 0 < δ := hδ0
  filter_upwards [M.move y t₀ ht _ (lt_min hε hδ0')] with t ⟨ρ, hρ⟩
  have h := nodes_close (hfin := M.fin (H (t₀, y))) (hfin' := M.fin (H (t, y))) (M.ne_left _)
    (M.ne_right _) (M.ne_left _) (M.ne_right _) (lt_min hε hδ0') ρ hρ fun r hr ↦
      ⟨(min_le_right _ _).trans (hδ r hr).1.le, (min_le_right _ _).trans (hδ r hr).2.le⟩
  exact ⟨h.1, fun i ↦ (h.2 i).trans_le (min_le_left _ _)⟩

private theorem card_eq (M : Motion g H e f) (y : E) {t : ℝ} (ht : t < 1) : (M.K t y).card =
    (M.K 0 y).card := by
  have h : ContinuousOn (fun t ↦ (M.K t y).card) (Iio 1) := fun t₀ ht₀ ↦
    ContinuousAt.continuousWithinAt (tendsto_const_nhds.congr'
      ((M.close y ht₀ one_pos).mono fun _ h ↦ h.1.symm))
  exact isPreconnected_Iio.constant h ht (mem_Iio.mpr one_pos)

private theorem continuousAt_node (M : Motion g H e f) (y : E) (i : ℕ) {t₀ : ℝ} (ht : t₀ < 1) :
    ContinuousAt (fun t ↦ M.ξ t y i) t₀ :=
  Metric.continuousAt_iff'.mpr fun _ hε ↦ (M.close y ht hε).mono fun _ h ↦ h.2 i

private theorem one_lt_card (M : Motion g H e f) (t : ℝ) (y : E) : 1 <
    (M.K t y).card := one_lt_card_nodes M.lt

private theorem node_zero (M : Motion g H e f) (t : ℝ) (y : E) :
    M.ξ t y 0 = e := nth_nodes_zero M.lt

private theorem node_last (M : Motion g H e f) (y : E) {t : ℝ} (ht : t < 1) : M.ξ t y
    ((M.K 0 y).card - 1) = f := by
  rw [← M.card_eq y ht]
  exact nth_nodes_last M.lt

private theorem step (M : Motion g H e f) (y : E) {t : ℝ} (ht : t < 1) {i : ℕ} (hi : i <
    (M.K 0 y).card - 1) :
    M.ξ t y i < M.ξ t y (i + 1) :=
  nth_lt i.lt_succ_self (by
    have := M.card_eq y ht
    unfold K at *
    lia)

private theorem node_mem (M : Motion g H e f) (t : ℝ) (y : E) {i : ℕ} (hi : i < (M.K t y).card) :
    M.ξ t y i = e ∨ M.ξ t y i = f ∨
      (g (H (t, y)) (M.ξ t y i) = 0 ∧ e < M.ξ t y i ∧ M.ξ t y i < f) :=
  mem_nodes.mp (nth_mem hi)

private theorem node_bounds (M : Motion g H e f) (t : ℝ) (y : E) {i : ℕ} (hi : i < (M.K t y).card) :
    e ≤ M.ξ t y i ∧ M.ξ t y i ≤ f :=
  nodes_bounds M.lt (nth_mem hi)

/-- A zero in a half-open interval between consecutive nodes is its left end. -/
private theorem eq_node_of_zero (M : Motion g H e f) {t : ℝ} {y : E} {i : ℕ} (hi : i + 1 <
    (M.K t y).card) {c : ℝ}
    (hc : g (H (t, y)) c = 0) (h1 : M.ξ t y i ≤ c) (h2 : c < M.ξ t y (i + 1)) : c = M.ξ t y i := by
  rcases h1.eq_or_lt with h | h
  · exact h.symm
  · have h3 := (pred_succ_eq_nth M.lt hi h h2).1
    have h4 := (M.node_bounds t y (i := i) (by lia)).1
    have h5 := (M.node_bounds t y hi).2
    obtain ⟨c', hc1, hc2⟩ := exists_between h2
    have h6 := (pred_succ_eq_nth M.lt hi (h.trans hc1) hc2).1
    have h7 := le_pred (M.fin _) (e := e) (c := c') hc (by linarith) hc1
    rw [h6] at h7
    exact le_antisymm h7 h1

private theorem lt_of_lt (M : Motion g H e f) (y : E) {i : ℕ} {c : ℝ → ℝ} {J : Set ℝ} (hJ :
    IsPreconnected J)
    (hJ1 : J ⊆ Iio 1) (hc : ContinuousOn c J) (hne : ∀ t ∈ J, M.ξ t y i ≠ c t) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) : (M.ξ s y i < c s ↔ M.ξ t y i < c t) := by
  have hξ : ContinuousOn (fun t ↦ M.ξ t y i) J := fun t ht ↦
    (M.continuousAt_node y i (hJ1 ht)).continuousWithinAt
  have key : ∀ s ∈ J, ∀ t ∈ J, M.ξ s y i < c s → M.ξ t y i < c t := by
    intro s hs t ht h
    by_contra! hcon
    obtain ⟨r, hr, hr'⟩ := hJ.intermediate_value₂ hs ht hξ hc h.le hcon
    exact hne r hr hr'
  exact ⟨key s hs t ht, key t ht s hs⟩

/-- The increasing piecewise linear fibre map from the fibre over `y` to that over `H (t, y)`. -/
private def fib (M : Motion g H e f) (t : ℝ) (y : E) (z : ℝ) : ℝ :=
  interp ((M.K 0 y).card - 1) (M.ξ 0 y) (M.ξ t y) z

/-- Local formula for the fibre map: if a continuous level `c` separates the zeros over the whole
path of `y` and no zero over `y` lies between `z` and `c 0`, then the nodes around `z` are carried
to the nodes around `c t`. -/
private theorem fib_eq_of_separator (M : Motion g H e f) {t : ℝ} {y : E} {z : ℝ} (h1 : e < z)
    (h2 : z < f) {c : ℝ → ℝ}
    {I : Set ℝ} (hI : IsPreconnected I) (hI1 : I ⊆ Iio 1) (hI0 : (0 : ℝ) ∈ I) (ht : t ∈ I)
    (hcI : ContinuousOn c I) (hcef : ∀ s ∈ I, e < c s ∧ c s < f)
    (hy1 : ∀ s ∈ I, g (H (s, y)) (c s) ≠ 0) (hy2 : ∀ r ∈ uIcc z (c 0), g y r ≠ 0) :
    pred (g y) e z < succ (g y) f z ∧
      M.fib t y z = pred (g (H (t, y))) e (c t) +
        (succ (g (H (t, y))) f (c t) - pred (g (H (t, y))) e (c t)) *
          ((z - pred (g y) e z) / (succ (g y) f z - pred (g y) e z)) := by
  have ht1 : t < 1 := hI1 ht
  have h01 : (0 : ℝ) < 1 := hI1 hI0
  have hcard := M.card_eq y ht1
  have hc00 := hcef 0 hI0
  have hnode : ∀ s ∈ I, ∀ i < (M.K 0 y).card, M.ξ s y i ≠ c s := by
    intro s hs i hi h
    have h3 := hcef s hs
    rcases M.node_mem s y (i := i) (by rwa [M.card_eq y (hI1 hs)]) with h' | h' | h'
    · linarith
    · linarith
    · rw [h] at h'
      exact hy1 s hs h'.1
  obtain ⟨k, hk, hk1, hk2⟩ := exists_segment (m := (M.K 0 y).card - 1) (ξ := M.ξ 0 y) (z := c 0)
    (by rw [M.node_zero]; exact hc00.1.le) (by rw [M.node_last y h01]; exact hc00.2)
  have hk1' : M.ξ 0 y k < c 0 := hk1.lt_of_ne (hnode 0 hI0 k (by lia))
  have hsign : ∀ i < (M.K 0 y).card, (M.ξ 0 y i < c 0 ↔ M.ξ t y i < c t) := fun i hi ↦
    M.lt_of_lt y hI hI1 hcI (fun s hs ↦ hnode s hs i hi) hI0 ht
  have hk3 : M.ξ t y k < c t := (hsign k (by lia)).mp hk1'
  have hk4 : c t < M.ξ t y (k + 1) := by
    refine lt_of_le_of_ne ?_ (hnode t ht (k + 1) (by lia)).symm
    by_contra! hcon
    exact absurd ((hsign (k + 1) (by lia)).mpr hcon) (not_lt.mpr hk2.le)
  have hzk : ∀ i < (M.K 0 y).card, M.ξ 0 y i ∉ uIcc z (c 0) := by
    intro i hi hmem
    rcases M.node_mem 0 y (i := i) hi with h' | h' | h'
    · linarith [hmem.1, lt_min h1 hc00.1]
    · linarith [hmem.2, max_lt h2 hc00.2]
    · rw [M.start] at h'
      exact hy2 _ hmem h'.1
  have hz1 : M.ξ 0 y k < z := by
    by_contra! hcon
    exact hzk k (by lia) ⟨(min_le_left _ _).trans hcon, hk1.trans (le_max_right _ _)⟩
  have hz2 : z < M.ξ 0 y (k + 1) := by
    by_contra! hcon
    exact hzk (k + 1) (by lia) ⟨(min_le_right _ _).trans hk2.le, hcon.trans (le_max_left _ _)⟩
  have e1 := pred_succ_eq_nth (hfin := M.fin (H (t, y))) M.lt (i := k) (c := c t)
    (by change k + 1 < (M.K t y).card; rw [hcard]; lia) hk3 hk4
  have e2 := pred_succ_eq_nth (hfin := M.fin (H (0, y))) M.lt (i := k) (c := z)
    (by change k + 1 < (M.K 0 y).card; lia) hz1 hz2
  have e3 : pred (g y) e z = M.ξ 0 y k :=
    (congrArg (fun w ↦ pred (g w) e z) (M.start y)).symm.trans e2.1
  have e4 : succ (g y) f z = M.ξ 0 y (k + 1) :=
    (congrArg (fun w ↦ succ (g w) f z) (M.start y)).symm.trans e2.2
  have e5 : pred (g (H (t, y))) e (c t) = M.ξ t y k := e1.1
  have e6 : succ (g (H (t, y))) f (c t) = M.ξ t y (k + 1) := e1.2
  rw [e3, e4, e5, e6]
  have h := interp_eq (m := (M.K 0 y).card - 1) (ξ := M.ξ 0 y) (ξ' := M.ξ t y) (z := z)
    (fun i hi ↦ M.step y h01 hi) hk hz1.le hz2.le
  exact ⟨hz1.trans hz2, h⟩

private theorem fib_tendsto (M : Motion g H e f) {t₀ : ℝ} (ht₀ : t₀ < 1) (y₀ : E) {z : ℝ} (h1 :
    e < z) (h2 : z < f)
    (hz : g y₀ z ≠ 0) :
    Tendsto (fun p : ℝ × E ↦ M.fib p.1 p.2 z) (𝓝 (t₀, y₀)) (𝓝 (M.fib t₀ y₀ z)) := by
  have h01 : (0 : ℝ) < 1 := one_pos
  have hcard := fun y {t : ℝ} (ht : t < 1) ↦ M.card_eq y ht
  obtain ⟨j, hj, hj1, hj2⟩ := exists_segment (m := (M.K 0 y₀).card - 1) (ξ := M.ξ 0 y₀) (z := z)
    (by rw [M.node_zero]; exact h1.le) (by rw [M.node_last y₀ h01]; exact h2)
  have hj1' : M.ξ 0 y₀ j < z := by
    refine hj1.lt_of_ne fun h ↦ ?_
    rcases M.node_mem 0 y₀ (i := j) (by lia) with h' | h' | h'
    · linarith
    · linarith
    · rw [h, M.start] at h'
      exact hz h'.1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → ℝ, ∀ t, c t = (M.ξ t y₀ j + M.ξ t y₀ (j + 1)) / 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hcc : ∀ t < 1, ContinuousAt c t := fun t ht ↦ by
    rw [funext hcdef]
    exact ((M.continuousAt_node y₀ j ht).add (M.continuousAt_node y₀ (j + 1) ht)).div_const 2
  have hcb : ∀ t < 1, M.ξ t y₀ j < c t ∧ c t < M.ξ t y₀ (j + 1) := fun t ht ↦ by
    have := M.step y₀ ht hj
    rw [hcdef]
    constructor <;> linarith
  have hcef : ∀ t < 1, e < c t ∧ c t < f := fun t ht ↦ by
    have h3 := (M.node_bounds t y₀ (i := j) (by rw [hcard y₀ ht]; lia)).1
    have h4 := (M.node_bounds t y₀ (i := j + 1) (by rw [hcard y₀ ht]; lia)).2
    have h5 := hcb t ht
    constructor <;> linarith
  have hc0 : ∀ t < 1, g (H (t, y₀)) (c t) ≠ 0 := fun t ht h ↦
    (hcb t ht).1.ne' (M.eq_node_of_zero (by rw [hcard y₀ ht]; lia) h (hcb t ht).1.le (hcb t ht).2)
  have hhalf : (t₀ + 1) / 2 < 1 := by linarith
  have hhalf' : t₀ < (t₀ + 1) / 2 := by linarith
  let I : Set ℝ := Icc (min 0 t₀ - 1) (max 0 ((t₀ + 1) / 2))
  have hI1 : I ⊆ Iio 1 := fun t ht ↦ ht.2.trans_lt (max_lt h01 hhalf)
  have hI0 : (0 : ℝ) ∈ I := ⟨by linarith [min_le_left 0 t₀], le_max_left _ _⟩
  have hIt : I ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith [min_le_right 0 t₀])
    (lt_of_lt_of_le hhalf' (le_max_right _ _))
  have ev1 : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ I, g (H (s, y)) (c s) ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦ ?_
    have hs1 : s < 1 := hI1 hs
    have h3 : ContinuousAt (fun q : E × ℝ ↦ (H (q.2, q.1), c q.2)) (y₀, s) :=
      (M.contH.comp (continuous_snd.prodMk continuous_fst)).continuousAt.prodMk
        (ContinuousAt.comp (f := Prod.snd) (x := (y₀, s)) (hcc s hs1) continuousAt_snd)
    have h4 : ContinuousAt (fun q : E × ℝ ↦ g (H (q.2, q.1)) (c q.2)) (y₀, s) :=
      ContinuousAt.comp (x := (y₀, s)) (f := fun q : E × ℝ ↦ (H (q.2, q.1), c q.2))
        (g := fun p : E × ℝ ↦ g p.1 p.2) M.cont.continuousAt h3
    exact h4.eventually_ne (hc0 s hs1)
  have ev2 : ∀ᶠ y in 𝓝 y₀, ∀ r ∈ uIcc z (c 0), g y r ≠ 0 := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun r hr ↦ ?_
    refine M.cont.continuousAt.eventually_ne fun h ↦ ?_
    have h3 := hcb 0 h01
    have h4 : M.ξ 0 y₀ j < r ∧ r < M.ξ 0 y₀ (j + 1) :=
      ⟨(lt_min hj1' h3.1).trans_le hr.1, hr.2.trans_lt (max_lt hj2 h3.2)⟩
    exact h4.1.ne' (M.eq_node_of_zero (by lia) (by rwa [M.start]) h4.1.le h4.2)
  have hform : ∀ᶠ p : ℝ × E in 𝓝 (t₀, y₀), pred (g p.2) e z < succ (g p.2) f z ∧
      M.fib p.1 p.2 z = pred (g (H p)) e (c p.1) + (succ (g (H p)) f (c p.1) -
        pred (g (H p)) e (c p.1)) * ((z - pred (g p.2) e z) /
          (succ (g p.2) f z - pred (g p.2) e z)) := by
    filter_upwards [(continuous_fst.tendsto (t₀, y₀)).eventually hIt,
      (continuous_snd.tendsto (t₀, y₀)).eventually ev1,
      (continuous_snd.tendsto (t₀, y₀)).eventually ev2] with ⟨t, y⟩ ht hy1 hy2
    exact M.fib_eq_of_separator h1 h2 isPreconnected_Icc hI1 hI0 ht
      (fun s hs ↦ (hcc s (hI1 hs)).continuousWithinAt) (fun s hs ↦ hcef s (hI1 hs)) hy1 hy2
  have hself := hform.self_of_nhds
  rw [hself.2]
  refine Tendsto.congr' (hform.mono fun p hp ↦ hp.2.symm) ?_
  have hbase : Tendsto (fun p : ℝ × E ↦ (H p, c p.1)) (𝓝 (t₀, y₀)) (𝓝 (H (t₀, y₀), c t₀)) :=
    (M.contH.tendsto (t₀, y₀)).prodMk_nhds
      ((hcc t₀ ht₀).tendsto.comp (continuous_fst.tendsto (t₀, y₀)))
  have hbase0 : Tendsto (fun p : ℝ × E ↦ (p.2, z)) (𝓝 (t₀, y₀)) (𝓝 (y₀, z)) :=
    (continuous_snd.prodMk continuous_const).tendsto (t₀, y₀)
  have tP := (pred_tendsto M.cont M.fin M.persist (hcef t₀ ht₀).1 (hc0 t₀ ht₀)).comp hbase
  have tS := (succ_tendsto M.cont M.fin M.persist (hcef t₀ ht₀).2 (hc0 t₀ ht₀)).comp hbase
  have tP₀ := (pred_tendsto M.cont M.fin M.persist h1 hz).comp hbase0
  have tS₀ := (succ_tendsto M.cont M.fin M.persist h2 hz).comp hbase0
  exact tP.add ((tS.sub tP).mul ((tendsto_const_nhds.sub tP₀).div (tS₀.sub tP₀)
    (sub_pos.mpr hself.1).ne'))

private theorem fib_mono (M : Motion g H e f) {t : ℝ} (ht : t < 1) (y : E) : Monotone (M.fib t y) :=
  interp_mono (fun _ hi ↦ M.step y one_pos hi) fun _ hi ↦ M.step y ht hi

private theorem fib_continuousAt (M : Motion g H e f) {t₀ : ℝ} (ht₀ : t₀ < 1) (y₀ : E) {z₀ : ℝ}
    (h1 : e < z₀)
    (h2 : z₀ < f) : ContinuousAt (fun p : ℝ × E × ℝ ↦ M.fib p.1 p.2.1 p.2.2) (t₀, y₀, z₀) := by
  have hside : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → g y₀ z ≠ 0 := by
    have h : ({r | g y₀ r = 0} \ {z₀})ᶜ ∈ 𝓝 z₀ :=
      ((M.fin y₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [h] with z hz hne h0 using hz ⟨h0, hne⟩
  have hcont : Tendsto (M.fib t₀ y₀) (𝓝 z₀) (𝓝 (M.fib t₀ y₀ z₀)) :=
    (interp_continuous _ _ _).tendsto z₀
  have hproj : Tendsto (fun p : ℝ × E × ℝ ↦ (p.1, p.2.1)) (𝓝 (t₀, y₀, z₀)) (𝓝 (t₀, y₀)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto (t₀, y₀, z₀)
  have hlast : Tendsto (fun p : ℝ × E × ℝ ↦ p.2.2) (𝓝 (t₀, y₀, z₀)) (𝓝 z₀) :=
    (continuous_snd.comp continuous_snd).tendsto (t₀, y₀, z₀)
  have hfst : ∀ᶠ p : ℝ × E × ℝ in 𝓝 (t₀, y₀, z₀), p.1 < 1 :=
    (continuous_fst.tendsto (t₀, y₀, z₀)).eventually (gt_mem_nhds ht₀)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have h3 : ∀ᶠ z in 𝓝[<] z₀, ((z ≠ z₀ → g y₀ z ≠ 0) ∧ a < M.fib t₀ y₀ z ∧ e < z) ∧ z < z₀ :=
      ((hside.and ((hcont.eventually (lt_mem_nhds ha)).and
        (lt_mem_nhds h1))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨z, ⟨hz1, hz2, hz3⟩, hz4⟩ := h3.exists
    have h4 := M.fib_tendsto ht₀ y₀ hz3 (hz4.trans h2) (hz1 hz4.ne)
    filter_upwards [hproj.eventually (h4.eventually (lt_mem_nhds hz2)),
      hlast.eventually (lt_mem_nhds hz4), hfst] with p hp1 hp2 hp3
    exact hp1.trans_le (M.fib_mono hp3 _ hp2.le)
  · have h3 : ∀ᶠ z in 𝓝[>] z₀, ((z ≠ z₀ → g y₀ z ≠ 0) ∧ M.fib t₀ y₀ z < b ∧ z < f) ∧ z₀ < z :=
      ((hside.and ((hcont.eventually (gt_mem_nhds hb)).and
        (gt_mem_nhds h2))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨z, ⟨hz1, hz2, hz3⟩, hz4⟩ := h3.exists
    have h4 := M.fib_tendsto ht₀ y₀ (h1.trans hz4) hz3 (hz1 hz4.ne')
    filter_upwards [hproj.eventually (h4.eventually (gt_mem_nhds hz2)),
      hlast.eventually (gt_mem_nhds hz4), hfst] with p hp1 hp2 hp3
    exact (M.fib_mono hp3 _ hp2.le).trans_lt hp1

/-- The zeros of the family `p` are zeros of `g`, and they persist along the paths of `H`. -/
private structure Follows (g : E → ℝ → ℝ) (H : ℝ × E → E) (p : E → ℝ → ℝ) : Prop where
  cont : Continuous fun q : E × ℝ ↦ p q.1 q.2
  sub : ∀ y r, p y r = 0 → g y r = 0
  persist : ∀ y, ∀ t₀ < 1, ∀ r, p (H (t₀, y)) r = 0 → ∀ ε > 0,
    ∀ᶠ t in 𝓝 t₀, ∃ r', |r' - r| < ε ∧ p (H (t, y)) r' = 0

private theorem node_zero_iff (M : Motion g H e f) {p : E → ℝ → ℝ} (hp : Follows g H p) (y : E)
    {t : ℝ} (ht : t < 1)
    {i : ℕ} (hi : i < (M.K 0 y).card) :
    p (H (t, y)) (M.ξ t y i) = 0 ↔ p (H (0, y)) (M.ξ 0 y i) = 0 := by
  classical
  have key : ∀ t₀ < 1, ∀ᶠ t in 𝓝 t₀,
      (p (H (t, y)) (M.ξ t y i) = 0 ↔ p (H (t₀, y)) (M.ξ t₀ y i) = 0) := by
    intro t₀ ht₀
    by_cases h0 : p (H (t₀, y)) (M.ξ t₀ y i) = 0
    · have hi0 : i < (M.K t₀ y).card := by rwa [M.card_eq y ht₀]
      have hin : e < M.ξ t₀ y i ∧ M.ξ t₀ y i < f := by
        have hg := hp.sub _ _ h0
        rcases M.node_mem t₀ y hi0 with h' | h' | h'
        · rw [h'] at hg
          exact absurd hg (M.ne_left _)
        · rw [h'] at hg
          exact absurd hg (M.ne_right _)
        · exact h'.2
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k ∈ {k | k < (M.K t₀ y).card}, k ≠ i →
          2 * δ < |M.ξ t₀ y k - M.ξ t₀ y i| := by
        refine (Set.finite_lt_nat _).eventually_all.mpr fun k hk ↦ ?_
        by_cases hki : k = i
        · exact Eventually.of_forall fun _ h ↦ absurd hki h
        · have h2 : M.ξ t₀ y k ≠ M.ξ t₀ y i := by
            rcases lt_or_gt_of_ne hki with h | h
            · exact (nth_lt h hi0).ne
            · exact (nth_lt h hk).ne'
          have h3 : 0 < |M.ξ t₀ y k - M.ξ t₀ y i| / 2 :=
            half_pos (abs_pos.mpr (sub_ne_zero.mpr h2))
          filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h3)] with δ hδ _
          linarith
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min (M.ξ t₀ y i - e) (f - M.ξ t₀ y i) :=
        nhdsWithin_le_nhds (gt_mem_nhds (lt_min (by linarith) (by linarith)))
      obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
      have hδ3 := hδ2.trans_le (min_le_left _ _)
      have hδ4 := hδ2.trans_le (min_le_right _ _)
      filter_upwards [hp.persist y t₀ ht₀ _ h0 δ hδ0, M.close y ht₀ hδ0] with t ⟨r, hr, hr0⟩ ht'
      have h5 := abs_lt.mp hr
      obtain ⟨k, hk, rfl⟩ := exists_nth (K := M.K t y) (x := r)
        (mem_nodes.mpr (Or.inr (Or.inr ⟨hp.sub _ _ hr0, by linarith, by linarith⟩)))
      have h6 : k = i := by
        by_contra hki
        have h7 := hδ1 k (by simpa [← ht'.1] using hk) hki
        have h8 : |M.ξ t y k - M.ξ t₀ y k| < δ := ht'.2 k
        have h9 : |M.ξ t y k - M.ξ t₀ y i| < δ := hr
        have h10 := abs_sub_le (M.ξ t₀ y k) (M.ξ t y k) (M.ξ t₀ y i)
        rw [abs_sub_comm (M.ξ t₀ y k) (M.ξ t y k)] at h10
        linarith
      subst h6
      exact iff_of_true hr0 h0
    · have h1 : ContinuousAt (fun t ↦ (H (t, y), M.ξ t y i)) t₀ :=
        (M.contH.comp (continuous_id.prodMk continuous_const)).continuousAt.prodMk
          (M.continuousAt_node y i ht₀)
      have h2 : ContinuousAt (fun t ↦ p (H (t, y)) (M.ξ t y i)) t₀ :=
        ContinuousAt.comp (f := fun t ↦ (H (t, y), M.ξ t y i))
          (g := fun q : E × ℝ ↦ p q.1 q.2) hp.cont.continuousAt h1
      filter_upwards [h2.eventually_ne h0] with t ht' using iff_of_false ht' h0
  have h : ContinuousOn (fun t ↦ decide (p (H (t, y)) (M.ξ t y i) = 0)) (Iio 1) := fun t₀ ht₀ ↦
    ContinuousAt.continuousWithinAt (tendsto_const_nhds.congr'
      ((key t₀ ht₀).mono fun _ h ↦ (decide_eq_decide.mpr h).symm))
  exact decide_eq_decide.mp (isPreconnected_Iio.constant h ht (mem_Iio.mpr one_pos))

private theorem fib_spec (M : Motion g H e f) {t : ℝ} (ht : t < 1) (y : E) {z : ℝ} (h1 : e < z)
    (h2 : z < f) :
    e < M.fib t y z ∧ M.fib t y z < f ∧ ∀ p : E → ℝ → ℝ, Follows g H p →
      (p (H (t, y)) (M.fib t y z) = 0 ↔ p y z = 0) := by
  have h01 : (0 : ℝ) < 1 := one_pos
  have hcard := M.card_eq y ht
  obtain ⟨j, hj, a1, a2, a3, a4, a5⟩ := interp_node_iff (ξ := M.ξ 0 y) (ξ' := M.ξ t y) (z := z)
    (fun i hi ↦ M.step y h01 hi) (fun i hi ↦ M.step y ht hi)
    (by rw [M.node_zero]; exact h1.le) (by rw [M.node_last y h01]; exact h2)
  change M.ξ t y j ≤ M.fib t y z at a3
  change M.fib t y z < _ at a4
  change M.fib t y z = _ ↔ _ at a5
  have hb1 := (M.node_bounds t y (i := j) (by lia)).1
  have hb2 := (M.node_bounds t y (i := j + 1) (by lia)).2
  refine ⟨lt_of_le_of_ne (hb1.trans a3) fun h ↦ ?_, a4.trans_le hb2, fun p hp ↦ ?_⟩
  · have h3 : M.ξ t y j = e := le_antisymm (a3.trans h.symm.le) hb1
    have h4 := a5.mp (h.symm.trans h3.symm)
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, M.node_zero] at h4
      exact h1.ne' h4
    · have h5 : M.ξ t y 0 < M.ξ t y j := nth_lt h0 (by lia)
      rw [h3, M.node_zero] at h5
      exact lt_irrefl _ h5
  · have hiff := M.node_zero_iff hp y ht (i := j) (by lia)
    rw [M.start] at hiff
    constructor
    · intro h
      have h3 := M.eq_node_of_zero (by lia) (hp.sub _ _ h) a3 a4
      rw [a5.mp h3, ← hiff, ← h3]
      exact h
    · intro h
      have h3 : z = M.ξ 0 y j := M.eq_node_of_zero (by lia) (by
        rw [M.start]
        exact hp.sub _ _ h) a1 a2
      rw [a5.mpr h3, hiff, ← h3]
      exact h

private theorem fib_zero (M : Motion g H e f) (y : E) {z : ℝ} (h1 : e < z) (h2 : z < f) :
    M.fib 0 y z = z := by
  have h01 : (0 : ℝ) < 1 := one_pos
  obtain ⟨j, hj, a1, a2⟩ := exists_segment (m := (M.K 0 y).card - 1) (ξ := M.ξ 0 y) (z := z)
    (by rw [M.node_zero]; exact h1.le) (by rw [M.node_last y h01]; exact h2)
  have h3 := M.step y h01 hj
  have h4 : M.ξ 0 y (j + 1) - M.ξ 0 y j ≠ 0 := (sub_pos.mpr h3).ne'
  rw [fib, interp_eq (ξ := M.ξ 0 y) (fun i hi ↦ M.step y h01 hi) hj a1 a2.le]
  field_simp
  ring

/-- `w` moved the fraction `s` of the way to the interval `[b, t]`. -/
private def shrink (s b t w : ℝ) : ℝ := (1 - s) * w + s * max b (min w t)

private theorem shrink_iff {s b t w : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hbt : b ≤ t) {q : ℝ → Prop}
    (hq : (b ≤ w ∧ w ≤ t) ∨ (¬ q w ∧ ∀ v, (t < v ∧ v ≤ w) ∨ (w ≤ v ∧ v < b) → ¬ q v)) :
    q (shrink s b t w) ↔ q w := by
  by_cases h : b ≤ w ∧ w ≤ t
  · have : shrink s b t w = w := by
      rw [shrink, min_eq_left h.2, max_eq_right h.1]
      ring
    rw [this]
  · rcases hq with hq | ⟨hq, hq'⟩
    · exact absurd hq h
    · refine iff_of_false (hq' _ ?_) hq
      rcases lt_or_ge t w with h1 | h1
      · left
        rw [shrink, min_eq_right h1.le, max_eq_right hbt]
        constructor <;> nlinarith
      · have h2 : w < b := not_le.mp fun h2 ↦ h ⟨h2, h1⟩
        right
        rw [shrink, min_eq_left h1, max_eq_left h2.le]
        constructor <;> nlinarith

/-- **Fibrewise motion.** The zeros of all families following `g` in the strip `(e, f)` can be
carried along the homotopy `H` by a homotopy of the strip which is contracted at time one to the
unique zero `a₀` of `g a'` in the strip. -/
private theorem exists_strip_homotopy (M : Motion g H e f) {a₀ : ℝ} {a' : E} (h1 : e < a₀) (h2 :
    a₀ < f)
    (h0 : ∀ y, g y a₀ = 0) (hend : ∀ y, ∀ t ≥ 1, H (t, y) = a')
    (hz : ∀ r, g a' r = 0 → e < r → r < f → r = a₀) :
    ∃ S : ℝ × E × ℝ → ℝ, (∀ q, e < q.2.2 → q.2.2 < f → ContinuousAt S q) ∧
      (∀ y z, e < z → z < f → S (0, y, z) = z) ∧ (∀ y z, e < z → z < f → S (1, y, z) = a₀) ∧
      (∀ t y z, e < z → z < f → e < S (t, y, z) ∧ S (t, y, z) < f) ∧
      ∀ t < 1, ∀ y z, e < z → z < f → ∀ p : E → ℝ → ℝ, Follows g H p →
        (p (H (t, y)) (S (t, y, z)) = 0 ↔ p y z = 0) := by
  classical
  let B : E → ℝ := fun y ↦ succ (g y) f e
  let T : E → ℝ := fun y ↦ pred (g y) e f
  have hfin' := fun y ↦ (M.fin y).preimage (f := fun r : ℝ ↦ -r) neg_injective.injOn
  have hB1 : ∀ y r, g y r = 0 → e < r → r < f → B y ≤ r := fun y r h3 h4 h5 ↦ by
    have := le_pred (g := fun r ↦ g y (-r)) (hfin' y) (e := -f) (c := -e) (r := -r)
      (by simpa using h3) (by linarith) (by linarith)
    change -pred _ _ _ ≤ r
    linarith
  have hT1 : ∀ y r, g y r = 0 → e < r → r < f → r ≤ T y := fun y r h3 h4 h5 ↦
    le_pred (M.fin y) h3 h4 h5
  have hB2 : ∀ y, e < B y ∧ B y ≤ a₀ := fun y ↦ by
    have h3 := hB1 y a₀ (h0 y) h1 h2
    refine ⟨?_, h3⟩
    rcases pred_mem (g := fun r ↦ g y (-r)) (hfin' y) (-f) (-e) with h | h
    · have : B y = f := by
        change -pred _ _ _ = f
        rw [h, neg_neg]
      linarith
    · change e < -pred _ _ _
      linarith [h.2.2]
  have hT2 : ∀ y, a₀ ≤ T y ∧ T y < f := fun y ↦ by
    have h3 := hT1 y a₀ (h0 y) h1 h2
    refine ⟨h3, ?_⟩
    rcases pred_mem (M.fin y) e f with h | h
    · change pred _ _ _ < f
      rw [h]
      exact M.lt
    · exact h.2.2
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun y ↦
    (succ_tendsto M.cont M.fin M.persist M.lt (M.ne_left y)).comp
      ((continuous_id.prodMk continuous_const).tendsto y)
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun y ↦
    (pred_tendsto M.cont M.fin M.persist M.lt (M.ne_right y)).comp
      ((continuous_id.prodMk continuous_const).tendsto y)
  have hBa : B a' = a₀ := by
    refine le_antisymm (hB2 a').2 ?_
    rcases pred_mem (g := fun r ↦ g a' (-r)) (hfin' a') (-f) (-e) with h | h
    · have : B a' = f := by
        change -pred _ _ _ = f
        rw [h, neg_neg]
      linarith
    · exact (hz (B a') h.1 (hB2 a').1 ((hB2 a').2.trans_lt h2)).ge
  have hTa : T a' = a₀ := by
    refine le_antisymm ?_ (hT2 a').1
    rcases pred_mem (M.fin a') e f with h | h
    · exact h.le.trans h1.le
    · exact (hz (T a') h.1 h.2.1 h.2.2).le
  let σ : ℝ → ℝ := fun t ↦ max 0 (min t 1)
  have hσc : Continuous σ := by fun_prop
  have hσ0 : ∀ t, 0 ≤ σ t := fun t ↦ le_max_left _ _
  have hσ1 : ∀ t, σ t ≤ 1 := fun t ↦ max_le zero_le_one (min_le_right _ _)
  have hσlt : ∀ t < 1, σ t < 1 := fun t ht ↦ max_lt one_pos ((min_le_left _ _).trans_lt ht)
  have hσge : ∀ t ≥ 1, σ t = 1 := fun t ht ↦ by
    simp only [σ, min_eq_right ht, max_eq_right zero_le_one]
  let w : ℝ × E × ℝ → ℝ := fun q ↦ if q.1 < 1 then M.fib q.1 q.2.1 q.2.2 else a₀
  have hw : ∀ q : ℝ × E × ℝ, e < q.2.2 → q.2.2 < f → e < w q ∧ w q < f := fun q h3 h4 ↦ by
    by_cases h5 : q.1 < 1
    · have := M.fib_spec h5 q.2.1 h3 h4
      simp only [w, ite_eq_left h5]
      exact ⟨this.1, this.2.1⟩
    · simp only [w, ite_eq_right h5]
      exact ⟨h1, h2⟩
  let Hq : ℝ × E × ℝ → E := fun q ↦ H (q.1, q.2.1)
  have hHq : Continuous Hq :=
    M.contH.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  let S : ℝ × E × ℝ → ℝ := fun q ↦ shrink (σ q.1) (B (Hq q)) (T (Hq q)) (w q)
  have hclamp : ∀ y v, B y ≤ max (B y) (min v (T y)) ∧ max (B y) (min v (T y)) ≤ T y :=
    fun y v ↦ ⟨le_max_left _ _, max_le ((hB2 y).2.trans (hT2 y).1) (min_le_right _ _)⟩
  have hSge : ∀ q : ℝ × E × ℝ, 1 ≤ q.1 → S q = a₀ := fun q hq ↦ by
    have h3 : Hq q = a' := hend _ _ hq
    simp only [S, shrink, hσge _ hq, h3, hBa, hTa]
    rw [max_eq_left (min_le_right _ _)]
    ring
  refine ⟨S, fun q h3 h4 ↦ ?_, fun y z h3 h4 ↦ ?_, fun y z _ _ ↦ hSge _ le_rfl,
    fun t y z h3 h4 ↦ ?_, fun t ht y z h3 h4 p hp ↦ ?_⟩
  · rcases lt_or_ge q.1 1 with h5 | h5
    · have h6 : ContinuousAt w q :=
        ContinuousAt.congr (M.fib_continuousAt h5 q.2.1 h3 h4)
          (((continuous_fst.tendsto q).eventually (gt_mem_nhds h5)).mono fun p hp ↦
            (ite_eq_left hp).symm)
      have h7 : ContinuousAt (fun q : ℝ × E × ℝ ↦ σ q.1) q := (hσc.comp continuous_fst).continuousAt
      exact ((continuousAt_const.sub h7).mul h6).add (h7.mul
        ((hBc.comp hHq).continuousAt.max (h6.min (hTc.comp hHq).continuousAt)))
    · have h6 : Tendsto (fun q : ℝ × E × ℝ ↦ 1 - σ q.1) (𝓝 q) (𝓝 0) := by
        rw [show (0 : ℝ) = 1 - σ q.1 by rw [hσge _ h5, sub_self]]
        exact (continuous_const.sub (hσc.comp continuous_fst) :
          Continuous fun q : ℝ × E × ℝ ↦ 1 - σ q.1).tendsto q
      have h7 : ∀ᶠ p : ℝ × E × ℝ in 𝓝 q, e < p.2.2 ∧ p.2.2 < f :=
        ((continuous_snd.comp continuous_snd).tendsto q).eventually
          ((lt_mem_nhds h3).and (gt_mem_nhds h4))
      have h8 : Tendsto (fun p ↦ (1 - σ p.1) * w p) (𝓝 q) (𝓝 0) := by
        refine bdd_le_mul_tendsto_zero' (max |e| |f|) (h7.mono fun p hp ↦ ?_) h6 |>.congr
          fun p ↦ mul_comm _ _
        exact abs_le_max_abs_abs (hw p hp.1 hp.2).1.le (hw p hp.1 hp.2).2.le
      have h9 : Hq q = a' := hend _ _ h5
      have h10 : Tendsto (fun p ↦ max (B (Hq p)) (min (w p) (T (Hq p)))) (𝓝 q) (𝓝 a₀) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun p ↦ B (Hq p))
          (h := fun p ↦ T (Hq p)) ?_ ?_ (fun p ↦ (hclamp _ _).1) (fun p ↦ (hclamp _ _).2)
        · rw [← hBa, ← h9]
          exact (hBc.comp hHq).tendsto q
        · rw [← hTa, ← h9]
          exact (hTc.comp hHq).tendsto q
      have h11 : Tendsto (fun p : ℝ × E × ℝ ↦ σ p.1) (𝓝 q) (𝓝 1) := by
        rw [← hσge _ h5]
        exact (hσc.comp continuous_fst).tendsto q
      have h12 := h8.add (h11.mul h10)
      rw [zero_add, one_mul] at h12
      rw [ContinuousAt, hSge q h5]
      exact h12
  · have h5 : σ 0 = 0 := by simp [σ]
    simp only [S, shrink, h5, w, ite_eq_left (one_pos : (0 : ℝ) < 1), M.fib_zero y h3 h4]
    ring
  · have h5 := hw (t, y, z) h3 h4
    have h6 := hclamp (Hq (t, y, z)) (w (t, y, z))
    have h7 := hB2 (Hq (t, y, z))
    have h8 := hT2 (Hq (t, y, z))
    have h9 := hσ0 t
    have h10 := hσ1 t
    have h11 : e < max (B (Hq (t, y, z))) (min (w (t, y, z)) (T (Hq (t, y, z)))) := by linarith
    have h12 : max (B (Hq (t, y, z))) (min (w (t, y, z)) (T (Hq (t, y, z)))) < f := by linarith
    change e < (1 - σ t) * w (t, y, z) + σ t * _ ∧ (1 - σ t) * w (t, y, z) + σ t * _ < f
    constructor
    · rcases h9.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr h10) (sub_nonneg.mpr h5.1.le),
          mul_pos h (sub_pos.mpr h11)]
    · rcases h9.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr h10) (sub_nonneg.mpr h5.2.le),
          mul_pos h (sub_pos.mpr h12)]
  · have h5 := M.fib_spec ht y h3 h4
    rw [← h5.2.2 p hp]
    have h6 : w (t, y, z) = M.fib t y z := ite_eq_left ht
    change p (H (t, y)) (shrink (σ t) (B (H (t, y))) (T (H (t, y))) (w (t, y, z))) = 0 ↔ _
    rw [h6]
    refine shrink_iff (q := fun v ↦ p (H (t, y)) v = 0) (hσ0 t) (hσlt t ht)
      ((hB2 _).2.trans (hT2 _).1) ?_
    by_cases h7 : B (H (t, y)) ≤ M.fib t y z ∧ M.fib t y z ≤ T (H (t, y))
    · exact Or.inl h7
    · refine Or.inr ⟨fun h8 ↦ h7 ⟨hB1 _ _ (hp.sub _ _ h8) h5.1 h5.2.1,
        hT1 _ _ (hp.sub _ _ h8) h5.1 h5.2.1⟩, fun v hv h8 ↦ ?_⟩
      have h9 := hB2 (H (t, y))
      have h10 := hT2 (H (t, y))
      rcases hv with hv | hv
      · linarith [hT1 _ _ (hp.sub _ _ h8) (by linarith) (hv.2.trans_lt h5.2.1)]
      · linarith [hB1 _ _ (hp.sub _ _ h8) (h5.1.trans_le hv.1) (by linarith)]

end Motion

/-! ### Families of polynomials -/

section Polynomials

open RootCount Polynomial

variable {n : ℕ}

private theorem continuous_spec_eval (p : (MvPolynomial (Fin n) ℝ)[X]) :
    Continuous fun q : (Fin n → ℝ) × ℝ ↦ (spec q.1 p).eval q.2 := by
  have h : (fun q : (Fin n → ℝ) × ℝ ↦ (spec q.1 p).eval q.2) = fun q ↦
      MvPolynomial.eval (Fin.cons q.2 q.1 : Fin (n + 1) → ℝ)
        ((MvPolynomial.finSuccEquiv ℝ n).symm p) := by
    funext q
    rw [MvPolynomial.eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]
  rw [h]
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using continuous_snd
  · exact (continuous_apply j).comp continuous_fst

private theorem continuous_spec_left (p : (MvPolynomial (Fin n) ℝ)[X]) (r : ℝ) :
    Continuous fun y : Fin n → ℝ ↦ (spec y p).eval r := by
  have h : Continuous fun y : Fin n → ℝ ↦ (y, r) := by fun_prop
  have h' := (continuous_spec_eval p).comp h
  exact h'

private theorem spec_lead {p : (MvPolynomial (Fin n) ℝ)[X]} (hp : IsUnit p.leadingCoeff) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ y, (spec y p).natDegree = p.natDegree ∧ (spec y p).leadingCoeff = c := by
  obtain ⟨c, hc, h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hp
  have hy : ∀ y : Fin n → ℝ, MvPolynomial.eval y p.leadingCoeff = c := fun y ↦ by
    rw [h, MvPolynomial.eval_C]
  refine ⟨c, hc.ne_zero, fun y ↦ ?_⟩
  have h0 : MvPolynomial.eval y p.leadingCoeff ≠ 0 := by
    rw [hy]
    exact hc.ne_zero
  exact ⟨natDegree_map_of_leadingCoeff_ne_zero _ h0,
    by rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ h0, hy]⟩

private theorem spec_ne_zero {p : (MvPolynomial (Fin n) ℝ)[X]} (hp : IsUnit p.leadingCoeff)
    (y : Fin n → ℝ) : spec y p ≠ 0 := by
  obtain ⟨c, hc, h⟩ := spec_lead hp
  exact leadingCoeff_ne_zero.mp ((h y).2 ▸ hc)

private theorem spec_zeros_finite {p : (MvPolynomial (Fin n) ℝ)[X]} (hp : IsUnit p.leadingCoeff)
    (y : Fin n → ℝ) : {r | (spec y p).eval r = 0}.Finite :=
  finite_setOfPred_isRoot (spec_ne_zero hp y)

private theorem lead_derivative {p : (MvPolynomial (Fin n) ℝ)[X]} (hp : IsUnit p.leadingCoeff)
    (h0 : p.natDegree ≠ 0) :
    IsUnit (derivative p).leadingCoeff ∧ (derivative p).natDegree = p.natDegree - 1 := by
  have h1 : (derivative p).natDegree = p.natDegree - 1 := natDegree_derivative p
  refine ⟨?_, h1⟩
  rw [leadingCoeff, h1, coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]
  refine hp.mul ?_
  have h2 : IsUnit (((p.natDegree - 1 : ℕ) : ℝ) + 1) := isUnit_iff_ne_zero.mpr (by positivity)
  simpa using h2.map (MvPolynomial.C (σ := Fin n))

private theorem lead_iterate {p : (MvPolynomial (Fin n) ℝ)[X]} (hp : IsUnit p.leadingCoeff) (j : ℕ)
    (hj : j ≤ p.natDegree) :
    IsUnit (derivative^[j] p).leadingCoeff ∧ (derivative^[j] p).natDegree = p.natDegree - j := by
  induction j with
  | zero => exact ⟨hp, rfl⟩
  | succ j ih =>
    have h := ih (by lia)
    have h' := lead_derivative h.1 (by lia)
    rw [Function.iterate_succ_apply']
    exact ⟨h'.1, by lia⟩

/-- A real polynomial changes sign at a simple zero. -/
private theorem exists_sign_change (u : ℝ[X]) {r : ℝ} (h0 : u.eval r = 0)
    (h1 : (derivative u).eval r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₁ x₂, r - ε < x₁ ∧ x₁ < r ∧ r < x₂ ∧ x₂ < r + ε ∧
      (derivative u).eval r * u.eval x₁ < 0 ∧ 0 < (derivative u).eval r * u.eval x₂ := by
  set m := (derivative u).eval r
  have hs : ∀ᶠ x in 𝓝[≠] r, 0 < m * slope (fun x ↦ u.eval x) r x :=
    ((hasDerivAt_iff_tendsto_slope.mp (u.hasDerivAt r)).const_mul m).eventually
      (lt_mem_nhds (mul_self_pos.mpr h1))
  have hl : ∀ᶠ x in 𝓝[<] r, (0 < m * slope (fun x ↦ u.eval x) r x ∧ r - ε < x) ∧ x < r :=
    ((hs.filter_mono (nhdsWithin_mono r fun x hx ↦ (ne_of_lt hx : x ≠ r))).and
      ((lt_mem_nhds (by linarith)).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin
  have hr : ∀ᶠ x in 𝓝[>] r, (0 < m * slope (fun x ↦ u.eval x) r x ∧ x < r + ε) ∧ r < x :=
    ((hs.filter_mono (nhdsWithin_mono r fun x hx ↦ (ne_of_gt hx : x ≠ r))).and
      ((gt_mem_nhds (by linarith)).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin
  obtain ⟨x₁, ⟨a1, a2⟩, a3⟩ := hl.exists
  obtain ⟨x₂, ⟨b1, b2⟩, b3⟩ := hr.exists
  have hval : ∀ x, x ≠ r → m * slope (fun x ↦ u.eval x) r x * (x - r) = m * u.eval x := by
    intro x hx
    have h2 : x - r ≠ 0 := sub_ne_zero.mpr hx
    rw [slope_def_field, h0, sub_zero]
    field_simp
  refine ⟨x₁, x₂, a2, a3, b3, b2, ?_, ?_⟩
  · rw [← hval x₁ a3.ne]
    exact mul_neg_of_pos_of_neg a1 (sub_neg.mpr a3)
  · rw [← hval x₂ (ne_of_gt b3)]
    exact mul_pos b1 (sub_pos.mpr b3)

/-- A simple zero persists. -/
private theorem persist_of_simple (q : (MvPolynomial (Fin n) ℝ)[X]) {y₀ : Fin n → ℝ} {r : ℝ}
    (h0 : (spec y₀ q).eval r = 0) (h1 : (spec y₀ (derivative q)).eval r ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y in 𝓝 y₀, ∃ r', |r' - r| < ε ∧ (spec y q).eval r' = 0 := by
  rw [spec, ← derivative_map] at h1
  obtain ⟨x₁, x₂, a1, a2, b1, b2, a3, b3⟩ := exists_sign_change _ h0 h1 hε
  generalize (derivative (map (MvPolynomial.eval y₀) q)).eval r = m at h1 a3 b3
  have hc := continuous_spec_left q
  filter_upwards [((hc x₁).const_mul m).continuousAt.eventually (gt_mem_nhds a3),
    ((hc x₂).const_mul m).continuousAt.eventually (lt_mem_nhds b3)] with y hy1 hy2
  have h2 : ContinuousOn (fun x ↦ m * (spec y q).eval x) (Icc x₁ x₂) :=
    ((spec y q).continuous.const_mul m).continuousOn
  obtain ⟨r', hr', h3⟩ := intermediate_value_Icc (a2.trans b1).le h2 ⟨hy1.le, hy2.le⟩
  exact ⟨r', abs_lt.mpr ⟨by linarith [hr'.1], by linarith [hr'.2]⟩,
    (mul_eq_zero.mp h3).resolve_left h1⟩

/-- The product of `X - a₀` and of all derivatives of the members of `P`. -/
private def closureProd (P : Finset (MvPolynomial (Fin n) ℝ)[X]) (a₀ : ℝ) :
    (MvPolynomial (Fin n) ℝ)[X] :=
  (X - C (MvPolynomial.C a₀)) * ∏ p ∈ P, ∏ j ∈ Finset.range (p.natDegree + 1), derivative^[j] p

private theorem closureProd_lead {P : Finset (MvPolynomial (Fin n) ℝ)[X]}
    (hP : ∀ p ∈ P, IsUnit p.leadingCoeff) (a₀ : ℝ) : IsUnit (closureProd P a₀).leadingCoeff := by
  rw [closureProd, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, leadingCoeff_prod]
  refine Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun p hp ↦ ?_
  rw [leadingCoeff_prod]
  exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun j hj ↦
    (lead_iterate (hP p hp) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1

private theorem closureProd_eval (P : Finset (MvPolynomial (Fin n) ℝ)[X]) (a₀ : ℝ)
    (y : Fin n → ℝ) (r : ℝ) : (spec y (closureProd P a₀)).eval r = 0 ↔
      r = a₀ ∨ ∃ p ∈ P, ∃ j ≤ p.natDegree, (spec y (derivative^[j] p)).eval r = 0 := by
  simp only [spec, closureProd, Polynomial.map_mul, Polynomial.map_prod, eval_mul, eval_prod,
    mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_range, Nat.lt_succ_iff, Polynomial.map_sub,
    map_X, map_C, MvPolynomial.eval_C, eval_sub, eval_X, eval_C, sub_eq_zero]

private theorem closureProd_persist {P : Finset (MvPolynomial (Fin n) ℝ)[X]}
    (hP : ∀ p ∈ P, IsUnit p.leadingCoeff) (a₀ : ℝ) :
    Persist fun y r ↦ (spec y (closureProd P a₀)).eval r := by
  intro y₀ r hr ε hε
  rcases (closureProd_eval P a₀ y₀ r).mp hr with rfl | ⟨p, hp, j, hj, h⟩
  · refine Eventually.of_forall fun y ↦ ⟨r, by simpa using hε, ?_⟩
    exact (closureProd_eval P r y r).mpr (Or.inl rfl)
  · obtain ⟨k, hk, hk0, hk1⟩ : ∃ k < p.natDegree, (spec y₀ (derivative^[k] p)).eval r = 0 ∧
        (spec y₀ (derivative^[k + 1] p)).eval r ≠ 0 := by
      by_contra! hcon
      have hall : ∀ k, j ≤ k → k ≤ p.natDegree → (spec y₀ (derivative^[k] p)).eval r = 0 := by
        intro k hjk
        induction hjk with
        | refl => exact fun _ ↦ h
        | step _ ih => exact fun hk ↦ hcon _ (by lia) (ih (by lia))
      have h1 := lead_iterate (hP p hp) p.natDegree le_rfl
      obtain ⟨c, hc, h2⟩ := spec_lead h1.1
      have h3 := h2 y₀
      rw [h1.2, Nat.sub_self] at h3
      have h4 := hall _ hj le_rfl
      rw [eq_C_of_natDegree_eq_zero h3.1, eval_C] at h4
      rw [leadingCoeff, h3.1] at h3
      exact hc (h3.2.symm.trans h4)
    rw [Function.iterate_succ_apply'] at hk1
    filter_upwards [persist_of_simple _ hk0 hk1 hε] with y ⟨r', h1, h2⟩
    exact ⟨r', h1, (closureProd_eval P a₀ y r').mpr (Or.inr ⟨p, hp, k, hk.le, h2⟩)⟩

/-- Real zeros of `spec (Y t) g` move by small bijections along a path `Y` on which the number of
distinct complex zeros is constant before time one. -/
private theorem path_move {g : (MvPolynomial (Fin n) ℝ)[X]} (hg : IsUnit g.leadingCoeff)
    {Y : ℝ → Fin n → ℝ} (hY : Continuous Y) (hcount : ∀ s < 1, ∀ t < 1,
      ((spec (Y s) g).aroots ℂ).toFinset.card = ((spec (Y t) g).aroots ℂ).toFinset.card)
    {t₀ : ℝ} (ht₀ : t₀ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∃ ρ : {r | (spec (Y t₀) g).eval r = 0} ≃ {r | (spec (Y t) g).eval r = 0},
      ∀ r, |(ρ r : ℝ) - r| < ε := by
  obtain ⟨c, hc, h⟩ := spec_lead hg
  have h1 := eventually_realRoots (fun t ↦ spec (Y t) g) g.natDegree c hc (fun t ↦ (h _).1)
    (fun t ↦ (h _).2) (fun i ↦ by
      simp only [spec, coeff_map]
      exact (MvPolynomial.continuous_eval _).comp hY) t₀
    ((gt_mem_nhds ht₀).mono fun t ht ↦ hcount t ht t₀ ht₀) ε hε
  have h2 : ∀ (y : Fin n → ℝ) (r : ℝ),
      (spec y g).eval r = 0 ↔ r ∈ (spec y g).roots.toFinset := fun y r ↦ by
    rw [Multiset.mem_toFinset, mem_roots (spec_ne_zero hg y), IsRoot.def]
  filter_upwards [h1] with t ⟨ρ, hρ⟩
  exact ⟨((Equiv.subtypeEquivRight (h2 (Y t₀))).trans ρ).trans
    (Equiv.subtypeEquivRight (h2 (Y t))).symm, fun r ↦ hρ _⟩

end Polynomials

/-! ### Contractions preserving zero sets -/

section Contraction

open RootCount

/-- A box around `(b₀, b)` inside `W` whose vertical ends carry no zero over `b`, and in which
any zero over `b` in `(e, f)` equals `b₀`. -/
private theorem exists_box {n : ℕ} {G : Polynomial (MvPolynomial (Fin n) ℝ)}
    (hG : IsUnit G.leadingCoeff) (b₀ : ℝ) (b : Fin n → ℝ) (W : Set (ℝ × (Fin n → ℝ)))
    (hW : IsOpen W) (hb : (b₀, b) ∈ W) :
    ∃ (e f : ℝ) (v : Set (Fin n → ℝ)), e < b₀ ∧ b₀ < f ∧ IsOpen v ∧ b ∈ v ∧
      (∀ z, e < z → z < f → ∀ y ∈ v, (z, y) ∈ W) ∧
      (∀ r, (spec b G).eval r = 0 → e < r → r < f → r = b₀) ∧
      (spec b G).eval e ≠ 0 ∧ (spec b G).eval f ≠ 0 := by
  obtain ⟨u, v, hu, hv, hbu, hbv, huv⟩ := isOpen_prod_iff.mp hW b₀ b hb
  have hN : u ∩ ({r | (spec b G).eval r = 0} \ {b₀})ᶜ ∈ 𝓝 b₀ :=
    inter_mem (hu.mem_nhds hbu)
      (((spec_zeros_finite hG b).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hin : ∀ r, b₀ - δ / 2 ≤ r → r ≤ b₀ + δ / 2 →
      r ∈ u ∧ ((spec b G).eval r = 0 → r = b₀) := by
    intro r h1 h2
    have h3 := hball (show r ∈ Metric.ball b₀ δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    refine ⟨h3.1, fun h4 ↦ ?_⟩
    by_contra h5
    exact h3.2 ⟨h4, h5⟩
  refine ⟨b₀ - δ / 2, b₀ + δ / 2, v, by linarith, by linarith, hv, hbv,
    fun z h1 h2 y hy ↦ huv ⟨(hin z h1.le h2.le).1, hy⟩, fun r h h1 h2 ↦ (hin r h1.le h2.le).2 h,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · linarith [(hin _ le_rfl (by linarith)).2 h]
  · linarith [(hin _ (by linarith) le_rfl).2 h]

/-- The induction step of the contraction, in coordinates `(z, y) ∈ ℝ × ℝⁿ` in which all the given
polynomials have unit leading coefficient in `z`. -/
private theorem exists_contraction_succ {n : ℕ}
    (ih : ∀ (F : Finset (MvPolynomial (Fin n) ℝ)) (a : Fin n → ℝ) (W : Set (Fin n → ℝ)),
      IsOpen W → a ∈ W → ∃ (U : Set (Fin n → ℝ)) (h : ℝ × (Fin n → ℝ) → (Fin n → ℝ)),
        U ⊆ W ∧ IsOpen U ∧ a ∈ U ∧ ContinuousOn h (Icc 0 1 ×ˢ U) ∧
        (∀ x ∈ U, h (0, x) = x) ∧ (∀ x ∈ U, h (1, x) = a) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, h (t, x) ∈ U) ∧
        ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ U, ∀ f ∈ F,
          MvPolynomial.eval (h (t, x)) f = 0 ↔ MvPolynomial.eval x f = 0)
    (P : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (hP : ∀ p ∈ P, IsUnit p.leadingCoeff)
    (b₀ : ℝ) (b : Fin n → ℝ) (W : Set (ℝ × (Fin n → ℝ))) (hW : IsOpen W) (hb : (b₀, b) ∈ W) :
    ∃ (e f : ℝ) (U : Set (Fin n → ℝ)) (H : ℝ × U → U) (S : ℝ × U × ℝ → ℝ),
      e < b₀ ∧ b₀ < f ∧ IsOpen U ∧ b ∈ U ∧ (∀ z, e < z → z < f → ∀ y ∈ U, (z, y) ∈ W) ∧
      Continuous H ∧ (∀ y, H (0, y) = y) ∧ (∀ y, (H (1, y) : Fin n → ℝ) = b) ∧
      (∀ q, e < q.2.2 → q.2.2 < f → ContinuousAt S q) ∧
      (∀ y z, e < z → z < f → S (0, y, z) = z) ∧ (∀ y z, e < z → z < f → S (1, y, z) = b₀) ∧
      (∀ t y z, e < z → z < f → e < S (t, y, z) ∧ S (t, y, z) < f) ∧
      ∀ t < 1, ∀ y z, e < z → z < f → ∀ p ∈ P,
        ((spec (H (t, y)) p).eval (S (t, y, z)) = 0 ↔ (spec y p).eval z = 0) := by
  classical
  set G := closureProd P b₀ with hG
  have hGl : IsUnit G.leadingCoeff := closureProd_lead hP b₀
  have hGe := closureProd_eval P b₀
  rw [← hG] at hGe
  obtain ⟨e, f, v, heb, hbf, hv, hbv, huv, hin, hbe, hbf'⟩ := exists_box hGl b₀ b W hW hb
  have hGcy := continuous_spec_left G
  have hD : ∀ g : Polynomial (MvPolynomial (Fin n) ℝ), ∃ D : Finset (MvPolynomial (Fin n) ℝ),
      IsUnit g.leadingCoeff → ∀ y₁ y₂ : Fin n → ℝ,
        (∀ P ∈ D, MvPolynomial.eval y₁ P = 0 ↔ MvPolynomial.eval y₂ P = 0) →
        ((spec y₁ g).aroots ℂ).toFinset.card = ((spec y₂ g).aroots ℂ).toFinset.card := by
    intro g
    by_cases hg : IsUnit g.leadingCoeff
    · obtain ⟨D, hD⟩ := exists_discriminants g hg
      exact ⟨D, fun _ ↦ hD⟩
    · exact ⟨∅, fun h ↦ absurd h hg⟩
  choose D hD using hD
  obtain ⟨U, h, hUW, hUo, hbU, hhc, hh0, hh1, hhU, hhz⟩ := ih ((insert G P).biUnion D) b
    (v ∩ ({y | (spec y G).eval e ≠ 0} ∩ {y | (spec y G).eval f ≠ 0}))
    (hv.inter ((isOpen_ne_fun (hGcy e) continuous_const).inter
      (isOpen_ne_fun (hGcy f) continuous_const))) ⟨hbv, hbe, hbf'⟩
  let σ : ℝ → ℝ := fun t ↦ max 0 (min t 1)
  have hσc : Continuous σ := by fun_prop
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hσlt : ∀ t < 1, σ t ∈ Ico (0 : ℝ) 1 := fun t ht ↦
    ⟨(hσ t).1, max_lt one_pos ((min_le_left _ _).trans_lt ht)⟩
  let H : ℝ × U → U := fun q ↦ ⟨h (σ q.1, q.2), hhU _ (hσ q.1) _ q.2.2⟩
  have hHc : Continuous H :=
    (hhc.comp_continuous ((hσc.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun q ↦ ⟨hσ q.1, q.2.2⟩).subtype_mk _
  have hH0 : ∀ y, H (0, y) = y := fun y ↦ Subtype.ext (by
    change h (σ 0, y) = y
    rw [show σ 0 = 0 by simp [σ]]
    exact hh0 y y.2)
  have hH1 : ∀ y, ∀ t ≥ 1, H (t, y) = ⟨b, hbU⟩ := fun y t ht ↦ Subtype.ext (by
    change h (σ t, y) = b
    rw [show σ t = 1 by simp only [σ, min_eq_right ht, max_eq_right zero_le_one]]
    exact hh1 y y.2)
  have hcount : ∀ g ∈ insert G P, IsUnit g.leadingCoeff → ∀ y : U, ∀ s < 1, ∀ t < 1,
      ((spec (H (s, y)) g).aroots ℂ).toFinset.card =
        ((spec (H (t, y)) g).aroots ℂ).toFinset.card := by
    intro g hg hgl y s hs t ht
    refine hD g hgl _ _ fun Q hQ ↦ ?_
    have hQ' : Q ∈ (insert G P).biUnion D := Finset.mem_biUnion.mpr ⟨g, hg, hQ⟩
    exact (hhz _ (hσlt s hs) y y.2 Q hQ').trans (hhz _ (hσlt t ht) y y.2 Q hQ').symm
  have hpath : ∀ y : U, Continuous fun t ↦ (H (t, y) : Fin n → ℝ) := fun y ↦
    continuous_subtype_val.comp (hHc.comp (continuous_id.prodMk continuous_const))
  have hval : Continuous fun p : U × ℝ ↦ ((p.1 : Fin n → ℝ), p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hcont : ∀ g : Polynomial (MvPolynomial (Fin n) ℝ),
      Continuous fun q : U × ℝ ↦ (spec (q.1 : Fin n → ℝ) g).eval q.2 := fun g ↦ by
    have h' := (continuous_spec_eval g).comp hval
    exact h'
  have M : Motion (fun (y : U) r ↦ (spec (y : Fin n → ℝ) G).eval r) H e f := {
    cont := hcont G
    fin := fun y ↦ spec_zeros_finite hGl y
    persist := fun y r hr ε hε ↦
      (continuous_subtype_val.tendsto y).eventually (closureProd_persist hP b₀ y r hr ε hε)
    contH := hHc
    start := hH0
    lt := heb.trans hbf
    ne_left := fun y ↦ (hUW y.2).2.1
    ne_right := fun y ↦ (hUW y.2).2.2
    move := fun y t₀ ht₀ ε hε ↦
      path_move hGl (hpath y) (hcount G (Finset.mem_insert_self _ _) hGl y) ht₀ hε }
  obtain ⟨S, hS1, hS2, hS3, hS4, hS5⟩ := M.exists_strip_homotopy heb hbf
    (fun y ↦ (hGe y b₀).mpr (Or.inl rfl)) hH1 hin
  refine ⟨e, f, U, H, S, heb, hbf, hUo, hbU, fun z hz1 hz2 y hy ↦
    huv z hz1 hz2 y (hUW hy).1, hHc, hH0,
    fun y ↦ congrArg Subtype.val (hH1 y 1 le_rfl), hS1, hS2, hS3, hS4, fun t ht y z h1 h2 p hp ↦ ?_⟩
  refine hS5 t ht y z h1 h2 (fun y r ↦ (spec (y : Fin n → ℝ) p).eval r) ?_
  exact {
    cont := hcont p
    sub := fun y r hr ↦ (hGe y r).mpr (Or.inr ⟨p, hp, 0, Nat.zero_le _, hr⟩)
    persist := fun y t₀ ht₀ r hr ε hε ↦ by
      filter_upwards [path_move (hP p hp) (hpath y)
        (hcount p (Finset.mem_insert_of_mem hp) (hP p hp) y) ht₀ hε] with t ⟨ρ, hρ⟩
      exact ⟨ρ ⟨r, hr⟩, hρ _, (ρ ⟨r, hr⟩).2⟩ }

/-- Each point of `ℝⁿ` has arbitrarily small open neighborhoods which contract to it by a homotopy
preserving, before time one, the zero sets of finitely many given polynomials. -/
private theorem exists_contraction (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) (a : Fin n → ℝ)
    (W : Set (Fin n → ℝ)) (hW : IsOpen W) (ha : a ∈ W) :
    ∃ (U : Set (Fin n → ℝ)) (h : ℝ × (Fin n → ℝ) → (Fin n → ℝ)),
      U ⊆ W ∧ IsOpen U ∧ a ∈ U ∧ ContinuousOn h (Icc 0 1 ×ˢ U) ∧
      (∀ x ∈ U, h (0, x) = x) ∧ (∀ x ∈ U, h (1, x) = a) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, h (t, x) ∈ U) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ U, ∀ f ∈ F,
        MvPolynomial.eval (h (t, x)) f = 0 ↔ MvPolynomial.eval x f = 0 := by
  classical
  induction n with
  | zero =>
    exact ⟨W, Prod.snd, Subset.rfl, hW, ha, continuousOn_snd, fun _ _ ↦ rfl,
      fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ hx ↦ hx, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  | succ n ih =>
    obtain ⟨ε, Φ, hΦ, hlead⟩ := exists_change_of_coordinates (F.erase 0) (Finset.notMem_erase 0 F)
    let P := (F.erase 0).image fun f ↦ MvPolynomial.finSuccEquiv ℝ n (ε f)
    have hP : ∀ p ∈ P, IsUnit p.leadingCoeff := by
      intro p hp
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
      exact hlead f hf
    let ψ : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun q ↦ Φ (Fin.cons q.1 q.2)
    have hcons : Continuous fun q : ℝ × (Fin n → ℝ) ↦ (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ) := by
      refine continuous_pi fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hψ : Continuous ψ := Φ.continuous.comp hcons
    let κ : (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ) := fun x ↦ (Φ.symm x 0, Fin.tail (Φ.symm x))
    have hκ : Continuous κ :=
      ((continuous_apply 0).comp Φ.symm.continuous).prodMk
        (continuous_pi fun i ↦ (continuous_apply i.succ).comp Φ.symm.continuous)
    have hψκ : ∀ x, ψ (κ x) = x := fun x ↦ by
      simp only [ψ, κ, Fin.cons_self_tail, Homeomorph.apply_symm_apply]
    have hκψ : ∀ q, κ (ψ q) = q := fun q ↦ by
      simp only [ψ, κ, Homeomorph.symm_apply_apply, Fin.cons_zero, Fin.tail_cons]
    have heval : ∀ q : ℝ × (Fin n → ℝ), ∀ f, MvPolynomial.eval (ψ q) f =
        (spec q.2 (MvPolynomial.finSuccEquiv ℝ n (ε f))).eval q.1 := fun q f ↦ by
      rw [hΦ, MvPolynomial.eval_eq_eval_mv_eval']
    obtain ⟨e, f, U', H, S, heb, hbf, hUo, hbU, hUW, hHc, hH0, hH1, hS1, hS2, hS3, hS4, hS5⟩ :=
      exists_contraction_succ ih P hP (κ a).1 (κ a).2 (ψ ⁻¹' W) (hW.preimage hψ)
        (by change ψ (κ a) ∈ W; rwa [hψκ])
    let U : Set (Fin (n + 1) → ℝ) := κ ⁻¹' (Ioo e f ×ˢ U')
    let k : ℝ × U → (Fin (n + 1) → ℝ) := fun q ↦
      ψ (S (q.1, ⟨(κ q.2).2, q.2.2.2⟩, (κ q.2).1), H (q.1, ⟨(κ q.2).2, q.2.2.2⟩))
    have hkc : Continuous k := by
      have h1 : Continuous fun q : ℝ × U ↦ (⟨(κ q.2).2, q.2.2.2⟩ : U') :=
        (continuous_snd.comp (hκ.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      have h2 : Continuous fun q : ℝ × U ↦ (q.1, (⟨(κ q.2).2, q.2.2.2⟩ : U'), (κ q.2).1) :=
        continuous_fst.prodMk (h1.prodMk
          (continuous_fst.comp (hκ.comp (continuous_subtype_val.comp continuous_snd))))
      refine hψ.comp (Continuous.prodMk ?_
        (continuous_subtype_val.comp (hHc.comp (continuous_fst.prodMk h1))))
      exact continuous_iff_continuousAt.mpr fun q ↦ ContinuousAt.comp (g := S)
        (hS1 _ q.2.2.1.1 q.2.2.1.2) h2.continuousAt
    let h : ℝ × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun q ↦
      if hq : q.2 ∈ U then k (q.1, ⟨q.2, hq⟩) else q.2
    have hh : ∀ t x (hx : x ∈ U), h (t, x) = k (t, ⟨x, hx⟩) := fun t x hx ↦ dite_eq_left hx
    refine ⟨U, h, fun x hx ↦ ?_, (isOpen_Ioo.prod hUo).preimage hκ, ⟨⟨heb, hbf⟩, hbU⟩, ?_,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun t _ x hx ↦ ?_, fun t ht x hx p hp ↦ ?_⟩
    · have h1 : ψ (κ x) ∈ W := hUW (κ x).1 hx.1.1 hx.1.2 (κ x).2 hx.2
      rwa [hψκ] at h1
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : (Icc (0 : ℝ) 1 ×ˢ U).domRestrict h =
          k ∘ fun z ↦ (z.1.1, (⟨z.1.2, z.2.2⟩ : U)) := funext fun z ↦ hh _ _ z.2.2
      rw [h1]
      exact hkc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    · rw [hh 0 x hx]
      simp only [k, hS2 _ _ hx.1.1 hx.1.2, hH0]
      exact hψκ x
    · rw [hh 1 x hx]
      simp only [k, hS3 _ _ hx.1.1 hx.1.2, hH1]
      exact hψκ a
    · rw [hh t x hx]
      have h1 : κ (k (t, ⟨x, hx⟩)) =
          (S (t, ⟨(κ x).2, hx.2⟩, (κ x).1), (H (t, ⟨(κ x).2, hx.2⟩) : Fin n → ℝ)) := hκψ _
      change κ (k (t, ⟨x, hx⟩)) ∈ Ioo e f ×ˢ U'
      rw [h1]
      exact ⟨hS4 _ _ _ hx.1.1 hx.1.2, (H _).2⟩
    · by_cases hp0 : p = 0
      · simp [hp0]
      · have h1 := hS5 t ht.2 ⟨(κ x).2, hx.2⟩ (κ x).1 hx.1.1 hx.1.2 _
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hp0, hp⟩))
        have h2 := heval (κ x) p
        rw [hψκ] at h2
        rw [hh t x hx, h2]
        simp only [k, heval]
        exact h1

/-- A real algebraic set has a basis of contractible open sets. -/
private theorem realAlgebraic_basis (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) :
    HasContractibleBasis {x : Fin n → ℝ // ∀ f ∈ F, MvPolynomial.eval x f = 0} := by
  intro x W hW hx
  obtain ⟨W₀, hW₀, rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨U, h, hUW, hUo, hxU, hc, h0, h1, hU, hz⟩ := exists_contraction n F x.1 W₀ hW₀ hx
  refine ⟨Subtype.val ⁻¹' U, preimage_mono hUW, hUo.preimage continuous_subtype_val, hxU, ?_⟩
  let V : Set {x : Fin n → ℝ // ∀ f ∈ F, MvPolynomial.eval x f = 0} := Subtype.val ⁻¹' U
  have hmem : ∀ (t : unitInterval) (v : V), ∀ f ∈ F, MvPolynomial.eval (h (t, v.1.1)) f = 0 := by
    intro t v f hf
    rcases t.2.2.lt_or_eq with ht | ht
    · exact (hz t ⟨t.2.1, ht⟩ _ v.2 f hf).mpr (v.1.2 f hf)
    · rw [ht, h1 _ v.2]
      exact x.2 f hf
  let K : unitInterval × V → V := fun q ↦
    ⟨⟨h (q.1, q.2.1.1), hmem q.1 q.2⟩, hU _ q.1.2 _ q.2.2⟩
  have hK : Continuous K := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
      fun q ↦ ⟨q.1.2, q.2.2⟩
  refine (contractible_iff_id_nullhomotopic V).mpr ⟨⟨x, hxU⟩, ⟨{
    toFun := K
    continuous_toFun := hK
    map_zero_left := fun v ↦ Subtype.ext (Subtype.ext (h0 _ v.2))
    map_one_left := fun v ↦ Subtype.ext (Subtype.ext (h1 _ v.2)) }⟩⟩

end Contraction

end ComplexTorusBorelComparison.AlgebraicContraction

/-! ### The analytic topology of a complex variety

The complex points of an affine open form a real algebraic set, so the complex points of a variety
have a basis of contractible open sets. For a torsor, the action on complex points is free, and
the element carrying one point of a fibre to another depends continuously on the two points. -/

open CategoryTheory TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification

namespace ComplexTorusBorelComparison.AnalyticTopology

/-- A complex point lies in a basic open exactly when the function does not vanish there. -/
private theorem mem_basicOpen_iff {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {W : Y.Opens}
    (f : Γ(Y, W)) (p : ComplexPoints y) (hp : p.Mem W) :
    p.Mem (Y.basicOpen f) ↔ ComplexPoints.eval f p hp ≠ 0 := by
  have h := Scheme.basicOpen_appLE p.hom ⊤ W hp.ge f
  rw [top_inf_eq] at h
  unfold ComplexPoints.Mem ComplexPoints.eval
  rw [← h]
  generalize p.hom.appLE W ⊤ hp.ge f = s
  obtain ⟨z, rfl⟩ : ∃ z, s = (Scheme.ΓSpecIso (.of ℂ)).inv z :=
    ⟨(Scheme.ΓSpecIso (.of ℂ)).hom s, by simp⟩
  rw [basicOpen_eq_of_affine]
  simp only [Iso.inv_hom_id_apply]
  constructor
  · rintro h rfl
    have hb : (PrimeSpectrum.basicOpen (0 : ℂ)) = ⊤ := h
    rw [PrimeSpectrum.basicOpen_zero] at hb
    exact bot_ne_top hb
  · intro hz
    refine eq_top_iff.mpr fun x _ ↦ ?_
    exact fun hx ↦ x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_ne_zero.mpr hz))

/-- Evaluation of a regular function on a basic open of an affine open, as a quotient. -/
private theorem exists_eval_eq_div {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {W : Y.Opens}
    (hW : IsAffineOpen W) (f : Γ(Y, W)) (g : Γ(Y, Y.basicOpen f)) :
    ∃ (a : Γ(Y, W)) (n : ℕ), ∀ (p : ComplexPoints y) (hp : p.Mem (Y.basicOpen f))
      (hp' : p.Mem W), ComplexPoints.eval g p hp =
        ComplexPoints.eval a p hp' / ComplexPoints.eval f p hp' ^ n := by
  have := hW.isLocalization_basicOpen f
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj f g
  refine ⟨a, n, fun p hp hp' ↦ ?_⟩
  have h' := congrArg (fun s ↦ ComplexPoints.eval s p hp) h
  have hr (b : Γ(Y, W)) : ComplexPoints.eval (algebraMap Γ(Y, W) Γ(Y, Y.basicOpen f) b) p hp =
      ComplexPoints.eval b p hp' :=
    ComplexPoints.eval_map (Y.basicOpen_le f) b p hp
  simp only [ComplexPoints.eval_mul, ComplexPoints.eval_pow, hr] at h'
  rw [eq_div_iff (pow_ne_zero _ ((mem_basicOpen_iff f p hp').mp hp)), h']

/-- A quotient with nonvanishing denominator stays in an open set. -/
private theorem eventually_div_mem {N : Type*} [TopologicalSpace N] {a f : N → ℂ}
    (ha : Continuous a) (hf : Continuous f) (n : ℕ) {t : N} (h0 : f t ≠ 0) {V : Set ℂ}
    (hV : IsOpen V) (h : a t / f t ^ n ∈ V) :
    ∀ᶠ t' in nhds t, f t' ≠ 0 ∧ a t' / f t' ^ n ∈ V :=
  (hf.continuousAt.eventually_ne h0).and
    ((ha.continuousAt.div₀ (hf.pow n).continuousAt (pow_ne_zero n h0)).preimage_mem_nhds
      (hV.mem_nhds h))

/-- Continuity into the complex points may be checked, locally on the source, on generators of
the ring of functions of an affine open. -/
private theorem continuous_of_generators {T : Type*} [TopologicalSpace T] {Y : Scheme.{0}}
    {y : Y ⟶ Spec (.of ℂ)} (φ : T → ComplexPoints y)
    (h : ∀ t, ∃ (W : Y.Opens) (_ : IsAffineOpen W) (s : Set Γ(Y, W)) (N : Set T) (_ : IsOpen N)
      (_ : t ∈ N) (hN : ∀ t' ∈ N, (φ t').Mem W),
      Subring.closure (s ∪ Set.range (ComplexPoints.constHom (y := y) W)) = ⊤ ∧
      ∀ f ∈ s, Continuous fun t' : N ↦ ComplexPoints.eval f (φ t') (hN _ t'.2)) :
    Continuous φ := by
  rw [ComplexPoints.continuous_iff]
  intro U g V hV
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨hU, hgV⟩
  obtain ⟨W, hW, s, N, hNo, ht, hN, hs, hc⟩ := h t
  have hc' (f : Γ(Y, W)) : Continuous fun t' : N ↦ ComplexPoints.eval f (φ t') (hN _ t'.2) := by
    have hf : f ∈ Subring.closure (s ∪ Set.range (ComplexPoints.constHom (y := y) W)) :=
      hs ▸ Subring.mem_top f
    induction hf using Subring.closure_induction with
    | mem f hf =>
      obtain hf | ⟨c, rfl⟩ := hf
      · exact hc f hf
      · simpa using continuous_const
    | zero => simpa using continuous_const
    | one => simpa using continuous_const
    | add f g _ _ hf hg =>
      simp only [ComplexPoints.eval_add]
      exact hf.add hg
    | neg f _ hf =>
      have h' (t' : N) : ComplexPoints.eval (-f) (φ t') (hN _ t'.2) =
          -ComplexPoints.eval f (φ t') (hN _ t'.2) :=
        map_neg (ComplexPoints.evalHom (φ t') (hN _ t'.2)) f
      simp only [h']
      exact hf.neg
    | mul f g _ _ hf hg =>
      simp only [ComplexPoints.eval_mul]
      exact hf.mul hg
  obtain ⟨f, hfU, hxf⟩ := hW.exists_basicOpen_le ⟨(φ t).schemePoint,
    ((φ t).schemePoint_mem_iff U).mpr hU⟩ (((φ t).schemePoint_mem_iff W).mpr (hN t ht))
  obtain ⟨a, n, ha⟩ := exists_eval_eq_div (y := y) hW f (Y.presheaf.map (homOfLE hfU).op g)
  have hfne := (mem_basicOpen_iff f (φ t) (hN t ht)).mp (((φ t).schemePoint_mem_iff _).mp hxf)
  have key : ∀ᶠ t' : N in nhds ⟨t, ht⟩, ComplexPoints.eval f (φ t') (hN _ t'.2) ≠ 0 ∧
      ComplexPoints.eval a (φ t') (hN _ t'.2) /
        ComplexPoints.eval f (φ t') (hN _ t'.2) ^ n ∈ V := by
    have e := ha (φ t) (((φ t).schemePoint_mem_iff _).mp hxf) (hN t ht)
    rw [ComplexPoints.eval_map hfU] at e
    exact eventually_div_mem (t := (⟨t, ht⟩ : N)) (hc' a) (hc' f) n hfne hV
      (Set.mem_of_eq_of_mem e.symm hgV)
  have key' := (hNo.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨t, ht⟩) ▸ Filter.image_mem_map key
  refine Filter.mem_of_superset key' ?_
  rintro _ ⟨t', ⟨h1, h2⟩, rfl⟩
  have hp := (mem_basicOpen_iff f (φ t') (hN _ t'.2)).mpr h1
  refine ⟨hp.mono hfU, ?_⟩
  rw [← ComplexPoints.eval_map hfU g _ hp, ha _ hp (hN _ t'.2)]
  exact h2

/-- Points of a scheme open in terms of the underlying scheme point. -/
private theorem mem_of_schemePoint {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {p : ComplexPoints y}
    {U : Y.Opens} (h : p.schemePoint ∈ U) : p.Mem U :=
  (p.schemePoint_mem_iff U).mp h

/-- Evaluation of a function pulled back to a smaller open. -/
private theorem eval_appLE {Y Y' : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {y' : Y' ⟶ Spec (.of ℂ)}
    (f : Y ⟶ Y') (hf : f ≫ y' = y) {U : Y'.Opens} {V : Y.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (g : Γ(Y', U)) (p : ComplexPoints y) (hp : p.Mem V) (hp' : (ComplexPoints.map f hf p).Mem U) :
    ComplexPoints.eval (f.appLE U V e g) p hp =
      ComplexPoints.eval g (ComplexPoints.map f hf p) hp' := by
  rw [ComplexPoints.eval_map_point]
  exact ComplexPoints.eval_map e (f.app U g) p hp

/-- The two legs of a pushout of commutative rings generate it as a ring. -/
private theorem closure_range_union_of_isPushout {R A B C : CommRingCat.{0}} {f : R ⟶ A}
    {g : R ⟶ B} {i : A ⟶ C} {j : B ⟶ C} (h : IsPushout f g i j) :
    Subring.closure (Set.range i ∪ Set.range j) = ⊤ := by
  let S := Subring.closure (Set.range i ∪ Set.range j)
  let i' : A ⟶ CommRingCat.of S := CommRingCat.ofHom
    (i.hom.codRestrict S fun a ↦ Subring.subset_closure (Or.inl ⟨a, rfl⟩))
  let j' : B ⟶ CommRingCat.of S := CommRingCat.ofHom
    (j.hom.codRestrict S fun a ↦ Subring.subset_closure (Or.inr ⟨a, rfl⟩))
  let u : CommRingCat.of S ⟶ C := CommRingCat.ofHom S.subtype
  have hw : f ≫ i' = g ≫ j' := by
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
    exact congrArg (fun k ↦ k r) h.w
  have hu : h.desc i' j' hw ≫ u = 𝟙 C := by
    apply h.hom_ext
    · rw [h.inl_desc_assoc, Category.comp_id]
      rfl
    · rw [h.inr_desc_assoc, Category.comp_id]
      rfl
  refine eq_top_iff.mpr fun c _ ↦ ?_
  have hc : u (h.desc i' j' hw c) = c := congrArg (fun k ↦ k c) hu
  rw [← hc]
  exact (h.desc i' j' hw c).2

open Limits in
/-- A map into the complex points of a fibre product is continuous when both projections are. -/
private theorem continuous_pullback_points {T : Type*} [TopologicalSpace T]
    {X₁ X₂ Y : Scheme.{0}} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y) {x₁ : X₁ ⟶ Spec (.of ℂ)}
    {x₂ : X₂ ⟶ Spec (.of ℂ)} {π : pullback f g ⟶ Spec (.of ℂ)} (h₁ : pullback.fst f g ≫ x₁ = π)
    (h₂ : pullback.snd f g ≫ x₂ = π) (φ : T → ComplexPoints π)
    (hφ₁ : Continuous fun t ↦ ComplexPoints.map (pullback.fst f g) h₁ (φ t))
    (hφ₂ : Continuous fun t ↦ ComplexPoints.map (pullback.snd f g) h₂ (φ t)) :
    Continuous φ := by
  refine continuous_of_generators φ fun t ↦ ?_
  let p := (φ t).schemePoint
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (pullback.fst f g p))) isOpen_univ
  have hpW' : g (pullback.snd f g p) ∈ W := by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
    exact hpW
  obtain ⟨_, ⟨V₁, hV₁, rfl⟩, hp₁, hVW₁⟩ := X₁.isBasis_affineOpens.exists_subset_of_mem_open
    (show pullback.fst f g p ∈ (f ⁻¹ᵁ W : Set X₁) from hpW) (f ⁻¹ᵁ W).isOpen
  obtain ⟨_, ⟨V₂, hV₂, rfl⟩, hp₂, hVW₂⟩ := X₂.isBasis_affineOpens.exists_subset_of_mem_open
    (show pullback.snd f g p ∈ (g ⁻¹ᵁ W : Set X₂) from hpW') (g ⁻¹ᵁ W).isOpen
  let O := pullback.fst f g ⁻¹ᵁ V₁ ⊓ pullback.snd f g ⁻¹ᵁ V₂
  have H : IsPullback (pullback.fst f g) (pullback.snd f g) f g := .of_hasPullback f g
  have hO : IsAffineOpen O := by
    have : IsAffine _ := hW
    have : IsAffine _ := hV₁
    have : IsAffine _ := hV₂
    exact .of_isIso (Scheme.Hom.isPullback_resLE H (US := W) (UT := V₂) (UX := V₁) hVW₂ hVW₁
      rfl).isoPullback.hom
  have hP := (isIso_pushoutSection_iff H (US := W) (UT := V₂) (UX := V₁) hVW₂ hVW₁ rfl).mp
    (isIso_pushoutSection_of_isAffineOpen H hVW₂ hVW₁ rfl hW hV₂ hV₁)
  have hmem (t' : T) (h : (ComplexPoints.map (pullback.fst f g) h₁ (φ t')).Mem V₁ ∧
      (ComplexPoints.map (pullback.snd f g) h₂ (φ t')).Mem V₂) : (φ t').Mem O := by
    rw [← ComplexPoints.schemePoint_mem_iff]
    exact ⟨(ComplexPoints.schemePoint_mem_iff _ _).mpr h.1,
      (ComplexPoints.schemePoint_mem_iff _ _).mpr h.2⟩
  refine ⟨O, hO, Set.range (Scheme.Hom.appLE (pullback.fst f g) V₁ O inf_le_left) ∪
      Set.range (Scheme.Hom.appLE (pullback.snd f g) V₂ O inf_le_right),
    {t' | (ComplexPoints.map (pullback.fst f g) h₁ (φ t')).Mem V₁ ∧
      (ComplexPoints.map (pullback.snd f g) h₂ (φ t')).Mem V₂},
    ((ComplexPoints.isOpen_setOf_mem V₁).preimage hφ₁).inter
      ((ComplexPoints.isOpen_setOf_mem V₂).preimage hφ₂), ⟨mem_of_schemePoint (by exact hp₁),
      mem_of_schemePoint (by exact hp₂)⟩, hmem, eq_top_iff.mpr ?_, ?_⟩
  · exact (closure_range_union_of_isPushout hP).ge.trans
      (Subring.closure_mono Set.subset_union_left)
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · refine ((ComplexPoints.continuous_eval V₁ a).comp
        ((hφ₁.comp continuous_subtype_val).subtype_mk fun t' ↦ t'.2.1)).congr fun t' ↦ ?_
      exact (eval_appLE _ h₁ _ a _ _ t'.2.1).symm
    · refine ((ComplexPoints.continuous_eval V₂ a).comp
        ((hφ₂.comp continuous_subtype_val).subtype_mk fun t' ↦ t'.2.2)).congr fun t' ↦ ?_
      exact (eval_appLE _ h₂ _ a _ _ t'.2.2).symm

section Torsor

open Limits MonoidalCategory CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ComplexTorusTorsors
open scoped LaurentPolynomial

/-- A Laurent polynomial as a global function on the multiplicative group. -/
private noncomputable abbrev laurentFn (a : ℂ[T;T⁻¹]) : Γ(Gm.left, ⊤) :=
  (Scheme.ΓSpecIso (.of ℂ[T;T⁻¹])).inv a

/-- Evaluation of a global function on an affine scheme at a point given by a ring map. -/
private theorem eval_eq_of_specMap {R : CommRingCat.{0}} {f : Spec (.of ℂ) ⟶ Spec R}
    {k : R ⟶ .of ℂ} (hf : f = Spec.map k) (a : R) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    (Scheme.ΓSpecIso (.of ℂ)).hom (f.appLE ⊤ ⊤ e ((Scheme.ΓSpecIso R).inv a)) = k.hom a := by
  subst hf
  have h : (Spec.map k).appLE ⊤ ⊤ e = (Spec.map k).appTop := (Scheme.Hom.app_eq_appLE _).symm
  rw [h]
  have h' := congrArg (fun u ↦ (Scheme.ΓSpecIso (.of ℂ)).hom (u a))
    (Scheme.ΓSpecIso_inv_naturality k)
  exact h'.symm.trans (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of ℂ)) (k.hom a))

/-- Every complex point of the multiplicative group comes from a unit, namely the value of
the coordinate. -/
private theorem exists_unit_of_point (p : ComplexPoints Gm.hom) :
    ∃ g : ℂˣ, (pointOfUnit g).left = p.hom ∧
      (g : ℂ) = ComplexPoints.eval (laurentFn (.T 1)) p p.mem_top ∧
      ((g⁻¹ : ℂˣ) : ℂ) = ComplexPoints.eval (laurentFn (.T (-1))) p p.mem_top := by
  obtain ⟨k, hk⟩ := Spec.map_surjective p.hom
  have hk1 : k.hom.comp (algebraMap ℂ ℂ[T;T⁻¹]) = RingHom.id ℂ := by
    have h := p.hom_comp
    rw [← hk] at h
    have h' : Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[T;T⁻¹]) ≫ k) = Spec.map (𝟙 _) := by
      rw [Spec.map_comp, Spec.map_id]
      exact h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h')
  have hC (r : ℂ) : k.hom (LaurentPolynomial.C r) = r := congrArg (fun f ↦ f r) hk1
  have hT : k.hom (LaurentPolynomial.T 1) * k.hom (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    simp
  let g : ℂˣ := ⟨k.hom (LaurentPolynomial.T 1), k.hom (LaurentPolynomial.T (-1)), hT,
    (mul_comm _ _).trans hT⟩
  have hg : LaurentPolynomial.eval₂ (RingHom.id ℂ) g = k.hom := by
    refine RingHom.ext fun f ↦ ?_
    induction f using LaurentPolynomial.induction_on with
    | h_C a => rw [LaurentPolynomial.eval₂_C, hC, RingHom.id_apply]
    | h_add hp hq => rw [map_add, map_add, hp, hq]
    | h_C_mul_T n a h =>
      rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul, map_mul k.hom, h]
      congr 1
      exact (LaurentPolynomial.eval₂_T (RingHom.id ℂ) g 1).trans (by rw [zpow_one])
    | h_C_mul_T_Z n a h =>
      rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, map_mul, map_mul k.hom, h]
      congr 1
      exact (LaurentPolynomial.eval₂_T (RingHom.id ℂ) g (-1)).trans (by rw [zpow_neg_one]; rfl)
  have he (a : ℂ[T;T⁻¹]) : ComplexPoints.eval (laurentFn a) p p.mem_top = k.hom a :=
    eval_eq_of_specMap hk.symm a _
  refine ⟨g, ?_, (he _).symm, (he _).symm⟩
  rw [← hk]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) hg

variable {X Y : ComplexScheme} (A : ModObj Gm X) (q : X ⟶ Y)

/-- The point `(g, x)` is sent by the action-to-fibre-product map to `(x, g • x)`. -/
private theorem lift_comp_relation [T : TorusTorsor A q] (g : ℂˣ) (x : space X) :
    letI := T.mulAction
    (lift (pointOfUnit g) (pointOf x)).left ≫ relation A q T.invariant ≫ pullback.fst _ _ = x.hom ∧
      (lift (pointOfUnit g) (pointOf x)).left ≫ relation A q T.invariant ≫ pullback.snd _ _ =
        (g • x).hom := by
  constructor
  · rw [relation, pullback.lift_fst, ← Over.comp_left, lift_snd]
    rfl
  · rw [T.compatibility, relation, pullback.lift_snd, ← Over.comp_left]

/-- The torus acts freely on the complex points of a torsor. -/
private theorem torsor_free [T : TorusTorsor A q] (g : ℂˣ) (x : space X) :
    letI := T.mulAction
    g • x = x → g = 1 := by
  let := T.mulAction
  intro hg
  have h : (lift (pointOfUnit g) (pointOf x)).left ≫ relation A q T.invariant =
      (lift (pointOfUnit 1) (pointOf x)).left ≫ relation A q T.invariant := by
    apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [(lift_comp_relation A q g x).1, (lift_comp_relation A q 1 x).1]
    · simp only [Category.assoc]
      rw [(lift_comp_relation A q g x).2, (lift_comp_relation A q 1 x).2, hg, one_smul]
  rw [cancel_mono] at h
  have h' : pointOfUnit g = pointOfUnit 1 := by
    have h2 := congrArg (· ≫ fst Gm X) (Over.OverMorphism.ext h)
    simpa using h2
  have h3 := congrArg (fun f : Point ⟶ Gm ↦ f.left) h'
  have h4 := congrArg (fun f ↦ f.hom (LaurentPolynomial.T 1)) (Spec.map_injective h3)
  apply Units.ext
  simpa using h4

/-- The pair of points of a fibre as a point of the fibre product. -/
private noncomputable def pairPoint
    (p : {p : space X × space X // spaceMap q p.1 = spaceMap q p.2}) :
    ComplexPoints (pullback.fst q.left q.left ≫ X.hom) :=
  ⟨pullback.lift p.1.1.hom p.1.2.hom (congrArg ComplexPoints.hom p.2),
    (pullback.lift_fst_assoc _ _ _ _).trans p.1.1.hom_comp⟩

/-- The pair point depends continuously on the pair. -/
private theorem continuous_pairPoint : Continuous (pairPoint q) := by
  have h₂ : pullback.snd q.left q.left ≫ X.hom = pullback.fst q.left q.left ≫ X.hom := by
    rw [← Over.w q, ← pullback.condition_assoc]
  refine continuous_pullback_points q.left q.left rfl h₂ (pairPoint q) ?_ ?_
  · have h : Continuous fun p : {p : space X × space X // spaceMap q p.1 = spaceMap q p.2} ↦
        p.1.1 := continuous_fst.comp continuous_subtype_val
    exact h.congr fun p ↦ ComplexPoints.ext (pullback.lift_fst _ _ _).symm
  · have h : Continuous fun p : {p : space X × space X // spaceMap q p.1 = spaceMap q p.2} ↦
        p.1.2 := continuous_snd.comp continuous_subtype_val
    exact h.congr fun p ↦ ComplexPoints.ext (pullback.lift_snd _ _ _).symm

/-- The torus coordinate of a point of the fibre product, as a morphism over `ℂ`. -/
private theorem inv_relation_fst_comp [T : TorusTorsor A q] :
    (inv (relation A q T.invariant) ≫ (fst Gm X).left) ≫ Gm.hom =
      pullback.fst q.left q.left ≫ X.hom := by
  have h : relation A q T.invariant ≫ pullback.fst _ _ = (snd Gm X).left := pullback.lift_fst _ _ _
  rw [Category.assoc, Over.w, IsIso.inv_comp_eq, reassoc_of% h, Over.w]

/-- A unit with the torus coordinate of the pair point carries the first point to the second. -/
private theorem smul_eq_of_pointOfUnit [T : TorusTorsor A q]
    (p : {p : space X × space X // spaceMap q p.1 = spaceMap q p.2}) (g : ℂˣ)
    (hg : (pointOfUnit g).left =
      (pairPoint q p).hom ≫ inv (relation A q T.invariant) ≫ (fst Gm X).left) :
    letI := T.mulAction
    g • p.1.1 = p.1.2 := by
  let := T.mulAction
  have h₁ : relation A q T.invariant ≫ pullback.fst _ _ = (snd Gm X).left :=
    pullback.lift_fst _ _ _
  have hw : ((pairPoint q p).hom ≫ inv (relation A q T.invariant)) ≫ (Gm ⊗ X).hom =
      𝟙 (Spec (.of ℂ)) := by
    have h := inv_relation_fst_comp A q
    rw [Category.assoc, Over.w] at h
    rw [Category.assoc, h]
    exact (pairPoint q p).hom_comp
  let w : Point ⟶ Gm ⊗ X := Over.homMk ((pairPoint q p).hom ≫ inv (relation A q T.invariant)) hw
  have hw₁ : w ≫ fst Gm X = pointOfUnit g :=
    Over.OverMorphism.ext ((Category.assoc _ _ _).trans hg.symm)
  have hw₂ : w ≫ snd Gm X = pointOf p.1.1 := by
    apply Over.OverMorphism.ext
    change ((pairPoint q p).hom ≫ inv (relation A q T.invariant)) ≫ (snd Gm X).left = p.1.1.hom
    rw [← h₁, Category.assoc, IsIso.inv_hom_id_assoc]
    exact pullback.lift_fst _ _ _
  have hw' : w = lift (pointOfUnit g) (pointOf p.1.1) := by
    rw [← hw₁, ← hw₂, lift_comp_fst_snd]
  apply ComplexPoints.ext
  rw [← (lift_comp_relation A q g p.1.1).2, ← hw']
  change ((pairPoint q p).hom ≫ inv (relation A q T.invariant)) ≫
    relation A q T.invariant ≫ pullback.snd _ _ = _
  rw [Category.assoc, IsIso.inv_hom_id_assoc]
  exact pullback.lift_snd _ _ _

/-- The torus coordinate of the pair point is continuous. -/
private theorem continuous_torusCoordinate [T : TorusTorsor A q] :
    Continuous fun p : {p : space X × space X // spaceMap q p.1 = spaceMap q p.2} ↦
      ComplexPoints.map (inv (relation A q T.invariant) ≫ (fst Gm X).left)
        (inv_relation_fst_comp A q) (pairPoint q p) :=
  (ComplexPoints.continuous_map _ (inv_relation_fst_comp A q)).comp (continuous_pairPoint q)

/-- The division map of a torsor: two points of a fibre differ by a torus element, which
depends continuously on the pair. -/
private theorem torsor_division [T : TorusTorsor A q] :
    ∃ δ : {p : space X × space X // spaceMap q p.1 = spaceMap q p.2} → ℂˣ,
      Continuous δ ∧ ∀ p, letI := T.mulAction; δ p • p.1.1 = p.1.2 := by
  choose δ h₁ h₂ h₃ using fun p ↦ exists_unit_of_point (ComplexPoints.map
    (inv (relation A q T.invariant) ≫ (fst Gm X).left) (inv_relation_fst_comp A q) (pairPoint q p))
  have hc := continuous_torusCoordinate A q
  have hev (a : ℂ[T;T⁻¹]) := (ComplexPoints.continuous_eval ⊤ (laurentFn a)).comp
    (hc.subtype_mk fun p ↦ ComplexPoints.mem_top _)
  exact ⟨δ, Units.continuous_iff.mpr ⟨(hev _).congr fun p ↦ (h₂ p).symm,
    (hev _).congr fun p ↦ (h₃ p).symm⟩, fun p ↦ smul_eq_of_pointOfUnit A q p (δ p) (h₁ p)⟩

end Torsor

/-- Contractible neighborhood bases pass to the target near the range of an open embedding. -/
private theorem _root_.ComplexTorusBorelComparison.HasContractibleBasis.exists_of_isOpenEmbedding
    {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z] (hA : HasContractibleBasis A) {e : A → Z}
    (he : Topology.IsOpenEmbedding e) (a : A) (W : Set Z) (hW : IsOpen W) (ha : e a ∈ W) :
    ∃ V ⊆ W, IsOpen V ∧ e a ∈ V ∧ ContractibleSpace V := by
  obtain ⟨V, hVW, hV, haV, hc⟩ := hA a (e ⁻¹' W) (hW.preimage he.continuous) ha
  exact ⟨e '' V, Set.image_subset_iff.mpr hVW, he.isOpenMap V hV, Set.mem_image_of_mem e haV,
    (he.isEmbedding.homeomorphImage V).symm.contractibleSpace⟩

/-- Real and imaginary parts of a complex polynomial in the real coordinates. -/
private theorem exists_real_parts {N : ℕ} (f : MvPolynomial (Fin N) ℂ) :
    ∃ r i : MvPolynomial (Fin (N + N)) ℝ, ∀ w : Fin (N + N) → ℝ,
      MvPolynomial.eval (fun j ↦ (⟨w (Fin.castAdd N j), w (Fin.natAdd N j)⟩ : ℂ)) f =
        ⟨MvPolynomial.eval w r, MvPolynomial.eval w i⟩ := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨.C a.re, .C a.im, fun w ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨r, i, h⟩ := hp
    obtain ⟨r', i', h'⟩ := hq
    refine ⟨r + r', i + i', fun w ↦ ?_⟩
    rw [map_add, h, h', map_add, map_add]
    rfl
  | mul_X p j hp =>
    obtain ⟨r, i, h⟩ := hp
    refine ⟨r * .X (Fin.castAdd N j) - i * .X (Fin.natAdd N j),
      r * .X (Fin.natAdd N j) + i * .X (Fin.castAdd N j), fun w ↦ ?_⟩
    rw [map_mul, h]
    apply Complex.ext <;> simp

/-- Real coordinates on complex affine space. -/
private noncomputable def realCoordinates (N : ℕ) : (Fin (N + N) → ℝ) ≃ₜ (Fin N → ℂ) where
  toFun w j := ⟨w (Fin.castAdd N j), w (Fin.natAdd N j)⟩
  invFun z := Fin.addCases (fun j ↦ (z j).re) (fun j ↦ (z j).im)
  left_inv w := by
    funext k
    induction k using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]
  right_inv z := by
    funext j
    simp only [Fin.addCases_left, Fin.addCases_right]
  continuous_toFun := by
    refine continuous_pi fun j ↦ ?_
    have h : Continuous fun w : Fin (N + N) → ℝ ↦
        Complex.equivRealProdCLM.symm (w (Fin.castAdd N j), w (Fin.natAdd N j)) := by
      fun_prop
    exact h.congr fun w ↦ by apply Complex.ext <;> simp
  continuous_invFun := by
    refine continuous_pi fun k ↦ ?_
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left]
      fun_prop
    | right j =>
      simp only [Fin.addCases_right]
      fun_prop

/-- Complex affine algebraic sets are locally contractible. -/
private theorem complexAlgebraic_basis (N : ℕ) (S : Finset (MvPolynomial (Fin N) ℂ)) :
    HasContractibleBasis {z : Fin N → ℂ // ∀ f ∈ S, MvPolynomial.eval z f = 0} := by
  classical
  choose r i h using exists_real_parts (N := N)
  have hiff (w : Fin (N + N) → ℝ) : (∀ f ∈ S.image r ∪ S.image i, MvPolynomial.eval w f = 0) ↔
      ∀ f ∈ S, MvPolynomial.eval (realCoordinates N w) f = 0 := by
    have hz (f : MvPolynomial (Fin N) ℂ) : MvPolynomial.eval (realCoordinates N w) f = 0 ↔
        MvPolynomial.eval w (r f) = 0 ∧ MvPolynomial.eval w (i f) = 0 := by
      rw [show MvPolynomial.eval (realCoordinates N w) f = _ from h f w, Complex.ext_iff]
      rfl
    simp only [Finset.mem_union, Finset.mem_image, hz]
    constructor
    · exact fun H f hf ↦ ⟨H _ (Or.inl ⟨f, hf, rfl⟩), H _ (Or.inr ⟨f, hf, rfl⟩)⟩
    · rintro H _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
      exacts [(H f hf).1, (H f hf).2]
  let e : {w : Fin (N + N) → ℝ // ∀ f ∈ S.image r ∪ S.image i, MvPolynomial.eval w f = 0} ≃ₜ
      {z : Fin N → ℂ // ∀ f ∈ S, MvPolynomial.eval z f = 0} :=
    (realCoordinates N).subtype hiff
  intro z W hW hz
  obtain ⟨a, rfl⟩ := e.surjective z
  exact (AlgebraicContraction.realAlgebraic_basis _ _).exists_of_isOpenEmbedding
    e.isOpenEmbedding a W hW hz

/-- A complex point of an affine open is recovered from evaluation of functions. -/
private theorem hom_eq_specMap_evalHom {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {W : Y.Opens}
    (hW : IsAffineOpen W) (p : ComplexPoints y) (hp : p.Mem W) :
    p.hom = Spec.map (CommRingCat.ofHom (ComplexPoints.evalHom p hp)) ≫ hW.fromSpec := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec p.hom hW (isAffineOpen_top (Spec (.of ℂ))) hp.ge
  have h' : CommRingCat.ofHom (ComplexPoints.evalHom p hp) =
      p.hom.appLE W ⊤ hp.ge ≫ (Scheme.ΓSpecIso (.of ℂ)).hom := rfl
  rw [h', Spec.map_comp, Category.assoc, h, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/-- A ring map from the functions of an affine open to `ℂ` that is the identity on constants is
evaluation at a complex point. -/
private theorem exists_point_of_ringHom {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {W : Y.Opens}
    (hW : IsAffineOpen W) (χ : Γ(Y, W) →+* ℂ)
    (hχ : ∀ c, χ (ComplexPoints.constHom (y := y) W c) = c) :
    ∃ (p : ComplexPoints y) (hp : p.Mem W), ∀ g, ComplexPoints.eval g p hp = χ g := by
  have hs : hW.fromSpec ≫ y = Spec.map (CommRingCat.ofHom (ComplexPoints.constHom (y := y) W)) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec y (isAffineOpen_top (Spec (.of ℂ))) hW
      (show W ≤ y ⁻¹ᵁ ⊤ by simp)
    rw [← h, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have hp0 : (Spec.map (CommRingCat.ofHom χ) ≫ hW.fromSpec) ≫ y = 𝟙 _ := by
    rw [Category.assoc, hs, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext hχ)
  let p : ComplexPoints y := ⟨Spec.map (CommRingCat.ofHom χ) ≫ hW.fromSpec, hp0⟩
  have hp : p.Mem W := by
    change (Spec.map (CommRingCat.ofHom χ) ≫ hW.fromSpec) ⁻¹ᵁ W = ⊤
    rw [Scheme.Hom.comp_preimage, hW.fromSpec_preimage_self]
    rfl
  refine ⟨p, hp, fun g ↦ ?_⟩
  have h := hom_eq_specMap_evalHom hW p hp
  have h1 : Spec.map (CommRingCat.ofHom χ) =
      Spec.map (CommRingCat.ofHom (ComplexPoints.evalHom p hp)) :=
    (cancel_mono hW.fromSpec).mp h
  exact (congrArg (fun k ↦ k.hom g) (Spec.map_injective h1)).symm

/-- The complex points of an affine open of a scheme of finite type are locally contractible. -/
private theorem affine_basis {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType y]
    {W : Y.Opens} (hW : IsAffineOpen W) :
    HasContractibleBasis {p : ComplexPoints y // p.Mem W} := by
  classical
  have hft : (ComplexPoints.constHom (y := y) W).FiniteType := by
    refine RingHom.FiniteType.comp (LocallyOfFiniteType.finiteType_appLE (f := y)
      (isAffineOpen_top _) hW _) (RingHom.FiniteType.of_surjective _ ?_)
    exact (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.symm.surjective
  let : Algebra ℂ Γ(Y, W) := (ComplexPoints.constHom (y := y) W).toAlgebra
  obtain ⟨N, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (show Algebra.FiniteType ℂ Γ(Y, W) from hft)
  obtain ⟨S, hS⟩ := (isNoetherian_def.mp inferInstance (RingHom.ker π.toRingHom) :
    (RingHom.ker π.toRingHom).FG)
  have hπC (c : ℂ) : π (.C c) = ComplexPoints.constHom (y := y) W c := π.commutes c
  have heval (p : ComplexPoints y) (hp : p.Mem W) (f : MvPolynomial (Fin N) ℂ) :
      ComplexPoints.eval (π f) p hp =
        MvPolynomial.eval (fun j ↦ ComplexPoints.eval (π (.X j)) p hp) f := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [hπC, ComplexPoints.eval_constHom, MvPolynomial.eval_C]
    | add f g hf hg => rw [map_add, ComplexPoints.eval_add, hf, hg, map_add]
    | mul_X f j hf => rw [map_mul, ComplexPoints.eval_mul, hf, map_mul, MvPolynomial.eval_X]
  have hker (z : {z : Fin N → ℂ // ∀ f ∈ S, MvPolynomial.eval z f = 0}) :
      RingHom.ker π.toRingHom ≤ RingHom.ker (MvPolynomial.eval z.1) := by
    rw [← hS]
    exact Submodule.span_le.mpr z.2
  let χ (z : {z : Fin N → ℂ // ∀ f ∈ S, MvPolynomial.eval z f = 0}) : Γ(Y, W) →+* ℂ :=
    RingHom.liftOfSurjective π.toRingHom hπ ⟨MvPolynomial.eval z.1, hker z⟩
  have hχ (z : {z : Fin N → ℂ // ∀ f ∈ S, MvPolynomial.eval z f = 0})
      (f : MvPolynomial (Fin N) ℂ) : χ z (π f) = MvPolynomial.eval z.1 f :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨MvPolynomial.eval z.1, hker z⟩ f
  choose φ hφm hφ using fun z ↦ exists_point_of_ringHom hW (χ z) (fun c ↦ by
    rw [← hπC, hχ, MvPolynomial.eval_C])
  have hφc : Continuous φ := by
    refine continuous_of_generators φ fun z ↦ ⟨W, hW, Set.range fun j ↦ π (.X j), Set.univ,
      isOpen_univ, Set.mem_univ z, fun z' _ ↦ hφm z', ?_, ?_⟩
    · refine eq_top_iff.mpr fun g _ ↦ ?_
      obtain ⟨f, rfl⟩ := hπ g
      induction f using MvPolynomial.induction_on with
      | C a => exact Subring.subset_closure (Or.inr ⟨a, (hπC a).symm⟩)
      | add f g hf hg => rw [map_add]; exact Subring.add_mem _ (hf trivial) (hg trivial)
      | mul_X f j hf =>
        rw [map_mul]
        exact Subring.mul_mem _ (hf trivial) (Subring.subset_closure (Or.inl ⟨j, rfl⟩))
    · rintro _ ⟨j, rfl⟩
      have h : Continuous fun z' : (Set.univ :
          Set {z : Fin N → ℂ // ∀ f ∈ S, MvPolynomial.eval z f = 0}) ↦ z'.1.1 j :=
        (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
      refine h.congr fun z' ↦ ?_
      rw [hφ, hχ, MvPolynomial.eval_X]
  let e : {p : ComplexPoints y // p.Mem W} ≃ₜ
      {z : Fin N → ℂ // ∀ f ∈ S, MvPolynomial.eval z f = 0} :=
    { toFun p := ⟨fun j ↦ ComplexPoints.eval (π (.X j)) p.1 p.2, fun f hf ↦ by
        have h : π f = 0 := (hS ▸ Ideal.subset_span hf : f ∈ RingHom.ker π.toRingHom)
        rw [← heval, h, ComplexPoints.eval_zero]⟩
      invFun z := ⟨φ z, hφm z⟩
      left_inv p := by
        apply Subtype.ext
        apply ComplexPoints.ext
        rw [hom_eq_specMap_evalHom hW _ (hφm _), hom_eq_specMap_evalHom hW p.1 p.2]
        congr 3
        refine RingHom.ext fun g ↦ ?_
        obtain ⟨f, rfl⟩ := hπ g
        rw [ComplexPoints.evalHom_apply, ComplexPoints.evalHom_apply, hφ, hχ, heval]
      right_inv z := by
        apply Subtype.ext
        funext j
        exact (hφ _ _).trans ((hχ _ _).trans (MvPolynomial.eval_X _))
      continuous_toFun := (continuous_pi fun j ↦
        ComplexPoints.continuous_eval W (π (.X j))).subtype_mk _
      continuous_invFun := hφc.subtype_mk _ }
  intro p O hO hp
  obtain ⟨a, rfl⟩ := e.symm.surjective p
  exact (complexAlgebraic_basis N S).exists_of_isOpenEmbedding e.symm.isOpenEmbedding a O hO hp

open MathlibExt.AlgebraicGeometry.PerverseSheaves in
/-- The complex points of a complex variety have a basis of contractible open sets. -/
private theorem space_basis (Y : ComplexScheme) [IsComplexVariety Y] :
    HasContractibleBasis (space Y) := by
  have : LocallyOfFiniteType Y.hom := IsVariety.locallyOfFiniteType (k := ℂ) (X := Y.left)
  intro x O hO hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (ComplexPoints.schemePoint (y := Y.hom) x)) isOpen_univ
  have hx' : ComplexPoints.Mem (y := Y.hom) x W := (ComplexPoints.schemePoint_mem_iff _ _).mp hxW
  exact (affine_basis Y.hom hW).exists_of_isOpenEmbedding
    (ComplexPoints.isOpen_setOf_mem (y := Y.hom) W).isOpenEmbedding_subtypeVal ⟨x, hx'⟩ O hO hx

end ComplexTorusBorelComparison.AnalyticTopology

/-! ### Local sections of a torsor

A smooth surjective morphism of complex varieties has continuous local sections on complex points,
by the implicit function theorem in a standard smooth chart. -/

namespace ComplexTorusBorelComparison.LocalSections

open Filter Topology

section Analysis

open MvPolynomial

variable {ι σ : Type}

/-- Replace the coordinates of `x₀` indexed by the image of `m` by the values of `w`. -/
private noncomputable def insertCoords (m : σ → ι) (x₀ : ι → ℂ) (w : σ → ℂ) : ι → ℂ := by
  classical
  exact fun i ↦ if h : ∃ j, m j = i then w h.choose else x₀ i

private theorem insertCoords_self (m : σ → ι) (x₀ : ι → ℂ) :
    insertCoords m x₀ (x₀ ∘ m) = x₀ := by
  funext i
  unfold insertCoords
  split_ifs with h
  · exact congrArg x₀ h.choose_spec
  · rfl

/-- The linear part of `insertCoords`. -/
private noncomputable def insertDeriv (m : σ → ι) : (σ → ℂ) →L[ℂ] (ι → ℂ) := by
  classical
  exact ContinuousLinearMap.pi fun i ↦ if h : ∃ j, m j = i then .proj h.choose else 0

private theorem hasStrictFDerivAt_insertCoords [Finite ι] [Finite σ] (m : σ → ι) (x₀ : ι → ℂ)
    (w : σ → ℂ) :
    HasStrictFDerivAt (insertCoords m x₀) (insertDeriv m) w := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ
  rw [hasStrictFDerivAt_pi']
  intro i
  unfold insertCoords insertDeriv
  by_cases h : ∃ j, m j = i
  · simp only [h, ↓reduceDIte]
    convert! hasStrictFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : σ ↦ ℂ) h.choose w using 1
    ext v
    simp [h]
  · simp only [h, ↓reduceDIte]
    convert! hasStrictFDerivAt_const (𝕜 := ℂ) (x₀ i) w using 1
    ext v
    simp [h]

private theorem insertDeriv_apply (m : σ → ι) (hm : Function.Injective m) (v : σ → ℂ) (j : σ) :
    insertDeriv m v (m j) = v j := by
  have h : ∃ k, m k = m j := ⟨j, rfl⟩
  have hk : h.choose = j := hm h.choose_spec
  simp [insertDeriv, hk]

private theorem insertDeriv_apply_of_notMem (m : σ → ι) (v : σ → ℂ) (i : ι)
    (hi : i ∉ Set.range m) : insertDeriv m v i = 0 := by
  have h : ¬ ∃ k, m k = i := hi
  simp [insertDeriv, h]

variable [Fintype σ]

private theorem contDiff_insertCoords (m : σ → ι) (x₀ : ι → ℂ) (i : ι) :
    ContDiff ℂ 1 fun w ↦ insertCoords m x₀ w i := by
  unfold insertCoords
  by_cases h : ∃ j, m j = i
  · simp only [h, ↓reduceDIte]
    fun_prop
  · simp only [h, ↓reduceDIte]
    fun_prop

variable [Fintype ι]

/-- The universal family of polynomials with monomials in `S`, in the unknowns indexed by `σ`. -/
private noncomputable def universalFamily (S : Finset (ι →₀ ℕ)) (m : σ → ι) (x₀ : ι → ℂ)
    (u : (σ → S → ℂ) × (σ → ℂ)) (j : σ) : ℂ :=
  ∑ e : S, u.1 j e * ∏ i, insertCoords m x₀ u.2 i ^ (e : ι →₀ ℕ) i

private theorem contDiff_universalFamily (S : Finset (ι →₀ ℕ)) (m : σ → ι) (x₀ : ι → ℂ) :
    ContDiff ℂ 1 (universalFamily S m x₀) := by
  have h (i : ι) := contDiff_insertCoords m x₀ i
  unfold universalFamily
  rw [contDiff_pi]
  intro j
  refine ContDiff.sum fun e _ ↦ ContDiff.mul (by fun_prop) (contDiff_prod fun i _ ↦ ?_)
  exact ((h i).comp contDiff_snd).pow _

omit [Fintype ι] in
/-- Solving a square polynomial system whose coefficients depend continuously on a parameter,
near a solution at which the Jacobian minor is invertible. -/
private theorem exists_parametric_solution [Finite ι] {T R : Type*} [TopologicalSpace T]
    [CommRing R] (ev : T → R →+* ℂ) (hev : ∀ a, Continuous fun t ↦ ev t a)
    (r : σ → MvPolynomial ι R)
    (m : σ → ι) (hm : Function.Injective m) (t₀ : T) (x₀ : ι → ℂ)
    (h₀ : ∀ j, eval₂ (ev t₀) x₀ (r j) = 0) [DecidableEq σ]
    (hdet : (Matrix.of fun i j ↦ eval₂ (ev t₀) x₀ (pderiv (m i) (r j))).det ≠ 0) :
    ∃ U : Set T, IsOpen U ∧ t₀ ∈ U ∧ ∃ z : T → ι → ℂ, ContinuousOn z U ∧
      ∀ t ∈ U, ∀ j, eval₂ (ev t) (z t) (r j) = 0 := by
  classical
  have := Fintype.ofFinite ι
  let S : Finset (ι →₀ ℕ) := Finset.univ.biUnion fun j ↦ (r j).support
  let coef (t : T) : σ → S → ℂ := fun j e ↦ ev t ((r j).coeff e)
  have hcoef : Continuous coef := continuous_pi fun j ↦ continuous_pi fun e ↦ hev _
  have hF (t : T) (w : σ → ℂ) (j : σ) : universalFamily S m x₀ (coef t, w) j =
      eval₂ (ev t) (insertCoords m x₀ w) (r j) := by
    rw [eval₂_eq']
    unfold universalFamily
    rw [Finset.sum_coe_sort S
      (fun e ↦ ev t ((r j).coeff e) * ∏ i, insertCoords m x₀ w i ^ e i)]
    refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun j ↦ (r j).support)
      (Finset.mem_univ j)) fun e _ he ↦ ?_).symm
    rw [notMem_support_iff.mp he, map_zero, zero_mul]
  let u : (σ → S → ℂ) × (σ → ℂ) := (coef t₀, x₀ ∘ m)
  have hu : universalFamily S m x₀ u = 0 := by
    funext j
    rw [hF, insertCoords_self, h₀]
    rfl
  let F' := fderiv ℂ (universalFamily S m x₀) u
  have hs : HasStrictFDerivAt (universalFamily S m x₀) F' u :=
    (contDiff_universalFamily S m x₀).hasStrictFDerivAt one_ne_zero
  let A := Matrix.of fun i j ↦ eval₂ (ev t₀) x₀ (pderiv (m i) (r j))
  have hL (v : σ → ℂ) : (F' ∘L .inr ℂ _ _) v = Matrix.vecMul v A := by
    have h1 : HasFDerivAt (fun w ↦ universalFamily S m x₀ (coef t₀, w)) (F' ∘L .inr ℂ _ _)
        (x₀ ∘ m) :=
      HasFDerivAt.comp (g := universalFamily S m x₀) (x₀ ∘ m) hs.hasFDerivAt
        (hasFDerivAt_prodMk_right (𝕜 := ℂ) (coef t₀) (x₀ ∘ m))
    funext j
    have h2 := (hasFDerivAt_pi'.mp h1) j
    have h4 := (MvPolynomial.hasFDerivAt_eval (map (ev t₀) (r j))
      (insertCoords m x₀ (x₀ ∘ m))).comp (x₀ ∘ m)
      (hasStrictFDerivAt_insertCoords m x₀ (x₀ ∘ m)).hasFDerivAt
    have h3 := h4.congr_of_eventuallyEq (f₁ := fun w ↦ universalFamily S m x₀ (coef t₀, w) j)
      (Eventually.of_forall fun w ↦ (hF t₀ w j).trans (eval_map _ _ _).symm)
    have h5 := congrArg (fun l : (σ → ℂ) →L[ℂ] ℂ ↦ l v) (h2.unique h3)
    change (F' ∘L .inr ℂ _ _) v j = _ at h5
    rw [h5, insertCoords_self]
    simp only [pderiv_map, eval_map, ContinuousLinearMap.comp_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.vecMul,
      dotProduct, A, Matrix.of_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨m, hm⟩))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Function.Embedding.coeFn_mk, insertDeriv_apply m hm, mul_comm]
    · intro i _ hi
      rw [insertDeriv_apply_of_notMem m v i, mul_zero]
      simpa using hi
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective (F' ∘L .inr ℂ (σ → S → ℂ) (σ → ℂ)).toLinearMap := by
    intro v w hvw
    refine Matrix.vecMul_injective_of_isUnit hA ?_
    change Matrix.vecMul v A = Matrix.vecMul w A
    rw [← hL, ← hL]
    exact hvw
  have hinv : (F' ∘L .inr ℂ (σ → S → ℂ) (σ → ℂ)).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, by ext1 v; rfl⟩
  let ψ := hs.implicitFunctionOfProdDomain hinv
  have hψ := hs.eventually_apply_implicitFunctionOfProdDomain hinv
  obtain ⟨K, s, hs', hK⟩ :=
    (hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).exists_lipschitzOnWith
  obtain ⟨V, hVsub, hV, hmem⟩ := mem_nhds_iff.mp (inter_mem hs' hψ)
  refine ⟨coef ⁻¹' V, hV.preimage hcoef, hmem, fun t ↦ insertCoords m x₀ (ψ (coef t)), ?_, ?_⟩
  · have hc : Continuous (insertCoords m x₀) :=
      continuous_pi fun i ↦ (contDiff_insertCoords m x₀ i).continuous
    exact hc.comp_continuousOn ((hK.continuousOn.mono fun c hc ↦ (hVsub hc).1).comp
      hcoef.continuousOn fun t ht ↦ ht)
  · intro t ht j
    rw [← hF]
    have h := (hVsub ht).2
    change universalFamily S m x₀ (coef t, ψ (coef t)) = universalFamily S m x₀ u at h
    rw [h, hu]
    rfl

end Analysis
section Geometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open ComplexTorusBorelComparison.AnalyticTopology

/-- A complex point of an affine open is determined by its evaluation homomorphism. -/
private theorem eq_of_eval_eq {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {U : Y.Opens}
    (hU : IsAffineOpen U) (p p' : ComplexPoints y) (hp : p.Mem U) (hp' : p'.Mem U)
    (h : ∀ g, ComplexPoints.eval g p hp = ComplexPoints.eval g p' hp') : p = p' := by
  apply ComplexPoints.ext
  have hh : p.evalHom hp = p'.evalHom hp' := RingHom.ext h
  rw [hom_eq_specMap_evalHom hU p hp, hom_eq_specMap_evalHom hU p' hp', hh]

variable {X Y : Over (Spec (.of ℂ))}

/-- Pullback of regular functions preserves the constants. -/
private theorem appLE_constHom (q : X ⟶ Y) {U : Y.left.Opens} {V : X.left.Opens}
    (e : V ≤ q.left ⁻¹ᵁ U) (c : ℂ) :
    (q.left.appLE U V e).hom (ComplexPoints.constHom (y := Y.hom) U c) =
      ComplexPoints.constHom (y := X.hom) V c := by
  have hU : U ≤ Y.hom ⁻¹ᵁ ⊤ := le_top
  have hV : V ≤ X.hom ⁻¹ᵁ ⊤ := le_top
  have key (f : X.left ⟶ Spec (.of ℂ)) (hf : f = X.hom) (e' : V ≤ f ⁻¹ᵁ ⊤) :
      f.appLE ⊤ V e' = X.hom.appLE ⊤ V hV := by
    subst hf
    rfl
  have h : Y.hom.appLE ⊤ U hU ≫ q.left.appLE U V e = X.hom.appLE ⊤ V hV :=
    (Scheme.Hom.appLE_comp_appLE q.left Y.hom ⊤ U V hU e).trans (key _ (Over.w q) _)
  change (Y.hom.appLE ⊤ U _ ≫ q.left.appLE U V e) ((Scheme.ΓSpecIso (.of ℂ)).inv c) = _
  rw [h]
  rfl

/-- The analytic space of a smooth morphism has local sections over a neighborhood of `q(x)`
for every point `x`. -/
private theorem exists_local_section_through (q : X ⟶ Y) [Smooth q.left] (x : space X) :
    ∃ U : Set (space Y), IsOpen U ∧ spaceMap q x ∈ U ∧
      ∃ s : U → space X, Continuous s ∧ ∀ u : U, spaceMap q (s u) = u := by
  classical
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ :=
    Smooth.exists_isStandardSmooth q.left (ComplexPoints.schemePoint (y := X.hom) x)
  have hxV : ComplexPoints.Mem (y := X.hom) x V :=
    (ComplexPoints.schemePoint_mem_iff (y := X.hom) x V).mp hx
  have hmap (p : ComplexPoints X.hom) (hp : p.Mem V) :
      (ComplexPoints.map q.left q.w p).Mem U := by
    rw [ComplexPoints.map_mem_iff]
    exact hp.mono e
  let : Algebra Γ(Y.left, U) Γ(X.left, V) := (q.left.appLE U V e).hom.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ : Algebra.IsStandardSmooth Γ(Y.left, U) Γ(X.left, V) := hs
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ
  let T := {p : ComplexPoints Y.hom // p.Mem U}
  let ev (t : T) : Γ(Y.left, U) →+* ℂ := t.1.evalHom t.2
  have hev (a : Γ(Y.left, U)) : Continuous fun t ↦ ev t a := ComplexPoints.continuous_eval U a
  let c₀ : Γ(X.left, V) →+* ℂ := ComplexPoints.evalHom (y := X.hom) x hxV
  let t₀ : T := ⟨ComplexPoints.map q.left q.w x, hmap x hxV⟩
  have hc₀ : ev t₀ = c₀.comp (algebraMap Γ(Y.left, U) Γ(X.left, V)) :=
    RingHom.ext fun g ↦ (eval_appLE q.left q.w e g x hxV (hmap x hxV)).symm
  let x₀ : ι → ℂ := fun i ↦ c₀ (P.val i)
  have hx₀ (r : MvPolynomial ι Γ(Y.left, U)) :
      MvPolynomial.eval₂ (ev t₀) x₀ r = c₀ (MvPolynomial.aeval P.val r) := by
    refine Eq.trans ?_ (MvPolynomial.eval₂_comp_left c₀ (algebraMap _ _) P.val r).symm
    rw [← hc₀]
    rfl
  have h₀ (j : σ) : MvPolynomial.eval₂ (ev t₀) x₀ (P.relation j) = 0 := by
    rw [hx₀]
    exact (congrArg c₀ (P.aeval_val_relation j)).trans (map_zero c₀)
  have hdet : (Matrix.of fun i j ↦ MvPolynomial.eval₂ (ev t₀) x₀
      (MvPolynomial.pderiv (P.map i) (P.relation j))).det ≠ 0 := by
    have h := (P.jacobian_isUnit.map c₀).ne_zero
    rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply, ← AlgHom.coe_toRingHom,
      RingHom.map_det, RingHom.map_det] at h
    convert! h using 2
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply]
    exact hx₀ _
  obtain ⟨N, hN, htN, z, hz, hzero⟩ :=
    exists_parametric_solution ev hev P.relation P.map P.map_inj t₀ x₀ h₀ hdet
  have key (t : T) (ht : t ∈ N) : ∃ (p : ComplexPoints X.hom) (hp : p.Mem V),
      (∀ i, p.evalHom hp (P.val i) = z t i) ∧
      (∀ a, p.evalHom hp (algebraMap Γ(Y.left, U) Γ(X.left, V) a) = ev t a) ∧
      ComplexPoints.map q.left q.w p = t.1 := by
    let E : MvPolynomial ι Γ(Y.left, U) →+* ℂ := MvPolynomial.eval₂Hom (ev t) (z t)
    let A : MvPolynomial ι Γ(Y.left, U) →+* Γ(X.left, V) :=
      (MvPolynomial.aeval P.val : MvPolynomial ι Γ(Y.left, U) →ₐ[Γ(Y.left, U)] _).toRingHom
    have hA : Function.Surjective A := P.aeval_val_surjective
    have hker : RingHom.ker A ≤ RingHom.ker E := by
      have h : P.ker ≤ RingHom.ker E := by
        rw [← P.span_range_relation_eq_ker, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hzero t ht j
      rwa [P.ker_eq_ker_aeval_val] at h
    let c : Γ(X.left, V) →+* ℂ := A.liftOfSurjective hA ⟨E, hker⟩
    have hcA (r) : c (A r) = E r := RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨E, hker⟩ r
    have hcv (i : ι) : c (P.val i) = z t i := by
      have h := hcA (MvPolynomial.X i)
      simpa [A, E] using h
    have hca (a) : c (algebraMap Γ(Y.left, U) Γ(X.left, V) a) = ev t a := by
      have h := hcA (MvPolynomial.C a)
      simpa [A, E] using h
    obtain ⟨p, hp, hpc⟩ := exists_point_of_ringHom (y := X.hom) hV c fun r ↦ by
      rw [← appLE_constHom q e r]
      exact (hca _).trans (ComplexPoints.eval_constHom r t.1 t.2)
    refine ⟨p, hp, fun i ↦ (hpc _).trans (hcv i), fun a ↦ (hpc _).trans (hca a), ?_⟩
    refine eq_of_eval_eq hU _ _ (hmap p hp) t.2 fun a ↦ ?_
    rw [← eval_appLE q.left q.w e a p hp]
    exact (hpc _).trans (hca a)
  choose p hp hval halg hpq using key
  let W : Set (ComplexPoints Y.hom) := Subtype.val '' N
  have hW : IsOpen W := (ComplexPoints.isOpen_setOf_mem (y := Y.hom) U).isOpenMap_subtype_val N hN
  have hWU (u : W) : ComplexPoints.Mem (y := Y.hom) u.1 U := by
    obtain ⟨t, _, ht⟩ := u.2
    exact ht ▸ t.2
  have hWN (u : W) : (⟨u.1, hWU u⟩ : T) ∈ N := by
    obtain ⟨t, htN, ht⟩ := u.2
    have h : t = ⟨u.1, hWU u⟩ := Subtype.ext ht
    exact h ▸ htN
  let j : W → N := fun u ↦ ⟨⟨u.1, hWU u⟩, hWN u⟩
  have hj : Continuous j := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let s : W → ComplexPoints X.hom := fun u ↦ p (j u).1 (j u).2
  refine ⟨W, hW, ⟨t₀, htN, rfl⟩, s, ?_, fun u ↦ hpq (j u).1 (j u).2⟩
  refine continuous_of_generators s fun u ↦ ⟨V, hV,
    Set.range P.val ∪ Set.range (algebraMap Γ(Y.left, U) Γ(X.left, V)), Set.univ, isOpen_univ,
    trivial, fun u' _ ↦ hp (j u').1 (j u').2, ?_, ?_⟩
  · rw [eq_top_iff]
    intro a _
    obtain ⟨r, rfl⟩ := P.aeval_val_surjective a
    induction r using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact Subring.subset_closure (Or.inl (Or.inr ⟨a, rfl⟩))
    | add r r' hr hr' =>
      rw [map_add]
      exact add_mem (hr trivial) (hr' trivial)
    | mul_X r i hr =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem (hr trivial) (Subring.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩)))
  · have hj' : Continuous fun u' : (Set.univ : Set W) ↦ j u'.1 := hj.comp continuous_subtype_val
    rintro _ (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · have h : Continuous fun u' : (Set.univ : Set W) ↦ z (j u'.1).1 i :=
        (continuous_apply i).comp ((continuousOn_iff_continuous_domRestrict.mp hz).comp hj')
      exact h.congr fun u' ↦ (hval _ _ i).symm
    · have h : Continuous fun u' : (Set.univ : Set W) ↦ ev (j u'.1).1 a :=
        (hev a).comp (continuous_subtype_val.comp hj')
      exact h.congr fun u' ↦ (halg _ _ a).symm

/-- A surjective morphism locally of finite type is surjective on complex points. -/
private theorem spaceMap_surjective (q : X ⟶ Y) [LocallyOfFiniteType q.left] [Surjective q.left] :
    Function.Surjective (spaceMap q) := by
  intro y
  let y' : ComplexPoints Y.hom := y
  let F := pullback q.left y'.hom
  let π : F ⟶ Spec (.of ℂ) := pullback.snd q.left y'.hom
  have : Surjective π := inferInstanceAs (Surjective (pullback.snd q.left y'.hom))
  have : LocallyOfFiniteType π :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd q.left y'.hom))
  have : JacobsonSpace F := LocallyOfFiniteType.jacobsonSpace π
  have : Nonempty F := by
    let o : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
    exact ⟨(π.surjective o).choose⟩
  obtain ⟨a, ha⟩ : (closedPoints F).Nonempty := by
    rw [← closure_nonempty_iff, closure_closedPoints]
    exact Set.univ_nonempty
  let f : Spec (.of ℂ) ⟶ F := pointOfClosedPoint π a ha
  have hf : f ≫ π = 𝟙 _ := pointOfClosedPoint_comp π a ha
  have hfq : (f ≫ pullback.fst q.left y'.hom) ≫ q.left = y'.hom := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (f ≫ π) ≫ _ = _
    rw [hf, Category.id_comp]
  refine ⟨(⟨f ≫ pullback.fst q.left y'.hom, ?_⟩ : ComplexPoints X.hom), ?_⟩
  · rw [← Over.w q, ← Category.assoc, hfq]
    exact y'.hom_comp
  · exact ComplexPoints.ext (y := Y.hom) hfq

/-- A smooth surjective morphism has local sections in the analytic topology. -/
private theorem exists_local_section (q : X ⟶ Y) [Smooth q.left] [Surjective q.left]
    (y : space Y) : ∃ U : Set (space Y), IsOpen U ∧ y ∈ U ∧
      ∃ s : U → space X, Continuous s ∧ ∀ u : U, spaceMap q (s u) = u := by
  obtain ⟨x, rfl⟩ := spaceMap_surjective q y
  exact exists_local_section_through q x

end Geometry

section Torsor

open CategoryTheory
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ComplexTorusTorsors

/-- The quotient map of a torsor over a complex variety has local sections in the analytic
topology. -/
private theorem torsor_local_sections {X Y : ComplexScheme} [IsComplexVariety X]
    [IsComplexVariety Y] (A : ModObj Gm X) (q : X ⟶ Y) [T : TorusTorsor A q] (y : space Y) :
    ∃ U : Set (space Y), IsOpen U ∧ y ∈ U ∧
      ∃ s : U → space X, Continuous s ∧ ∀ u : U, spaceMap q (s u) = u := by
  have := T.smooth
  have := T.surjective
  exact exists_local_section q y

end Torsor

end ComplexTorusBorelComparison.LocalSections

/-! ### Realizations of simplicial sets have a basis of contractible open sets

The neighborhoods are built skeleton by skeleton, adding in each cell a radial collar of the part
of its boundary already chosen, and are contracted through the skeleta. -/

namespace ComplexTorusBorelComparison.RealizationContraction

open CategoryTheory Opposite Convexity SSet.Realization

/-- The standard `n`-simplex. -/
private abbrev Bary (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

private theorem mem_range_of_weights_pos {n m : ℕ} (v : Bary n) (f : Fin (n + 1) → Fin (m + 1))
    {b : Fin (m + 1)} (h : (v.map f).weights b ≠ 0) : b ∈ Set.range f := by
  by_contra hb
  exact h (by rw [StdSimplex.weights_map]; exact Finsupp.mapDomain_of_notMem_range _ _ hb)

private theorem weights_map_pos {n m : ℕ} (v : Bary n) (hv : ∀ a, 0 < v.weights a)
    (f : Fin (n + 1) → Fin (m + 1)) (a : Fin (n + 1)) : 0 < (v.map f).weights (f a) := by
  classical
  rw [StdSimplex.weights_map_apply]
  exact Finset.sum_pos (fun i _ ↦ hv i) ⟨a, by simp⟩

section Cells

open Simplicial

/-- A map of simplices whose image lies in the image of a monomorphism factors through it. -/
private theorem exists_factor {d k e : ℕ} (i : ⦋d⦌ ⟶ ⦋e⦌) (φ : ⦋k⦌ ⟶ ⦋e⦌) (hφ : Mono φ)
    (h : ∀ a : Fin (d + 1), i a ∈ Set.range φ) : ∃ g : ⦋d⦌ ⟶ ⦋k⦌, g ≫ φ = i := by
  have hinj : Function.Injective φ := SimplexCategory.mono_iff_injective.mp hφ
  have hmono : StrictMono φ := φ.toOrderHom.monotone.strictMono_of_injective hinj
  choose g hg using h
  refine ⟨SimplexCategory.mkHom ⟨g, fun a b hab ↦ ?_⟩, ?_⟩
  · rw [← hmono.le_iff_le, hg, hg]
    exact i.toOrderHom.monotone hab
  · ext a : 3
    exact hg a

variable {X : SSet.{0}}

/-- A nondegenerate simplex together with a point of the standard simplex. -/
private abbrev Cell (X : SSet.{0}) := Σ n : ℕ, X.nonDegenerate n × Bary n

/-- `c` is a normal form of the point with coordinates `w` on the simplex `x`. -/
private def IsCan {e : ℕ} (x : X _⦋e⦌) (w : Bary e) (c : Cell X) : Prop :=
  ∃ (d : ℕ) (i : ⦋d⦌ ⟶ ⦋e⦌) (s : ⦋d⦌ ⟶ ⦋c.1⦌) (_ : Epi s) (v : Bary d),
    (∀ a, 0 < v.weights a) ∧ v.map i = w ∧ X.map i.op x = X.map s.op c.2.1.1 ∧ v.map s = c.2.2

/-- Normal forms exist, on a face of dimension at most that of the simplex, and are unique. -/
private theorem exists_isCan {e : ℕ} (x : X _⦋e⦌) (w : Bary e) :
    ∃ c : Cell X, IsCan x w c ∧ c.1 ≤ e ∧ ((∃ a, w.weights a = 0) → c.1 < e) ∧
      ∀ c', IsCan x w c' → c' = c := by
  obtain ⟨k, φ, hφ, q, hq, hw⟩ := StdSimplex.exists_support_face_mono w
  obtain ⟨m, f, hf, y, hy⟩ := X.exists_nonDegenerate (X.map φ.op x)
  have hfs : Function.Surjective f := SimplexCategory.epi_iff_surjective.mp hf
  have hφi : Function.Injective φ := SimplexCategory.mono_iff_injective.mp hφ
  have hmk : m ≤ k := by simpa using Fintype.card_le_of_surjective _ hfs
  have hke : k ≤ e := by simpa using Fintype.card_le_of_injective _ hφi
  refine ⟨⟨m, y, q.map f⟩, ⟨k, φ, f, hf, q, hq, hw, hy, rfl⟩, hmk.trans hke, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    refine hmk.trans_lt (lt_of_le_of_ne hke fun h ↦ ?_)
    subst h
    obtain ⟨b, rfl⟩ := (Finite.injective_iff_surjective.mp hφi) a
    exact (weights_map_pos q hq φ b).ne' (by rw [← ha, ← hw]; rfl)
  · rintro ⟨m', y', p'⟩ ⟨d, i, s, hs, v, hv, hvi, hx, hp⟩
    dsimp only at s hs hx hp
    obtain ⟨g, rfl⟩ := exists_factor i φ hφ fun a ↦ by
      apply mem_range_of_weights_pos q
      change (q.map φ.toOrderHom).weights _ ≠ 0
      rw [hw, ← hvi]
      exact (weights_map_pos v hv _ a).ne'
    have hvg : v.map g = q := by
      apply StdSimplex.map_injective hφi
      rw [← StdSimplex.map_comp]
      exact hvi.trans hw.symm
    have hg : Epi g := SimplexCategory.epi_iff_surjective.mpr fun b ↦ by
      apply mem_range_of_weights_pos v
      change (v.map g).weights b ≠ 0
      rw [hvg]
      exact (hq b).ne'
    have hx' : X.map (g ≫ φ).op x = X.map (g ≫ f).op y.1 := by
      rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      change X.map g.op (X.map φ.op x) = X.map g.op (X.map f.op y.1)
      rw [hy]
    obtain rfl := X.unique_nonDegenerate_dim _ s y' hx (g ≫ f) y hx'
    obtain rfl := X.unique_nonDegenerate_simplex _ s y' hx (g ≫ f) y hx'
    obtain rfl := X.unique_nonDegenerate_map _ s y' hx (g ≫ f) y' hx'
    obtain rfl : q.map f = p' := by
      rw [← hp, ← hvg, ← StdSimplex.map_comp]
      rfl
    rfl

/-- Restricting along a map of simplices preserves normal forms. -/
private theorem IsCan.of_map {d e : ℕ} (r : ⦋e⦌ ⟶ ⦋d⦌) (x : X _⦋d⦌) (w : Bary e) {c : Cell X}
    (h : IsCan (X.map r.op x) w c) : IsCan x (w.map r) c := by
  obtain ⟨k, i, s, hs, v, hv, hvi, hx, hp⟩ := h
  refine ⟨k, i ≫ r, s, hs, v, hv, ?_, ?_, hp⟩
  · rw [← hvi, ← StdSimplex.map_comp]
    rfl
  · rw [op_comp, Functor.map_comp, ← hx]
    rfl

/-- A set in the realization is open when its preimage in every simplex is open. -/
private theorem isOpen_of_simplices (U : Set (SSet.toTop.obj X))
    (h : ∀ (n : ℕ) (x : X _⦋n⦌), IsOpen (point x ⁻¹' U)) : IsOpen U := by
  let F {d : SimplexCategory} (x : X.obj (op d)) : C(StdSimplex ℝ (Fin (d.len + 1)), Prop) :=
    ⟨fun w ↦ point x w ∈ U, continuous_Prop.mpr (h d.len x)⟩
  obtain ⟨g, hg⟩ := exists_desc (Z := TopCat.of Prop) (@F)
    (fun r x w ↦ congrArg (· ∈ U) (point_map r x w))
  have : U = g ⁻¹' {p | p} := by
    ext z
    obtain ⟨d, x, w, rfl⟩ := exists_point z
    change _ ↔ g (point x w)
    rw [hg]
    rfl
  rw [this]
  exact (continuous_Prop.mp g.hom.continuous)

/-- The normal form of a point of the realization. -/
private theorem exists_carrier (X : SSet.{0}) : ∃ c : SSet.toTop.obj X → Cell X,
    ∀ (n : ℕ) (x : X _⦋n⦌) (w : Bary n), IsCan x w (c (point x w)) := by
  let : TopologicalSpace (Cell X) := ⊤
  let F {d : SimplexCategory} (x : X.obj (op d)) : C(StdSimplex ℝ (Fin (d.len + 1)), Cell X) :=
    ⟨fun w ↦ (exists_isCan (e := d.len) x w).choose, continuous_top⟩
  have hF {d : SimplexCategory} (x : X.obj (op d)) (w) :=
    (exists_isCan (e := d.len) x w).choose_spec
  obtain ⟨g, hg⟩ := exists_desc (Z := @TopCat.of (Cell X) ⊤) (@F) (fun {d e} r x w ↦
    (hF x (w.map r)).2.2.2 _ (IsCan.of_map (d := d.len) (e := e.len) r x w (hF _ w).1))
  exact ⟨g, fun n x w ↦ (hg (d := ⦋n⦌) x w) ▸ (hF (d := ⦋n⦌) x w).1⟩

/-! ### Geometry of the standard simplex -/

open StdSimplexRadialBoundary unitInterval

/-- The barycentric coordinates. -/
private def coord {n : ℕ} (w : Bary n) : Fin (n + 1) → ℝ := fun i ↦ w.weights i

private theorem isEmbedding_coord (n : ℕ) : Topology.IsEmbedding (coord (n := n)) :=
  StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))

private theorem continuous_coord (n : ℕ) : Continuous (coord (n := n)) :=
  (isEmbedding_coord n).continuous

private theorem coord_homotopyPoint {n : ℕ} (t : I) (w : Bary n) (hw : w ≠ StdSimplex.barycenter)
    (i : Fin (n + 1)) : coord (homotopyPoint n t w hw) i =
      (1 - t) * coord w i + t * coord (radialMap n ⟨w, hw⟩) i := by
  change (homotopyPoint n t w hw).weights i = _ * w.weights i + _ * (radialMap n ⟨w, hw⟩).weights i
  rw [homotopyPoint_weights, radialMap_weights]
  rfl

private theorem radMin_homotopyPoint {n : ℕ} (t : I) (w : Bary n)
    (hw : w ≠ StdSimplex.barycenter) :
    radMin n (homotopyPoint n t w hw) = (1 - t) * radMin n w := by
  have hD := radDenom_pos_of_ne_bary n w hw
  have ht : (0 : ℝ) ≤ 1 - t := sub_nonneg.mpr t.2.2
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_radMin_eq n w
    refine (radMin_le n _ j).trans_eq ?_
    rw [homotopyPoint_weights, homotopyCoord, radialCoord, hj]
    simp
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [homotopyPoint_weights, homotopyCoord, radialCoord]
    have h := radMin_le n w i
    have := mul_le_mul_of_nonneg_left h ht
    have := mul_nonneg t.2.1 (div_nonneg (sub_nonneg.mpr h) hD.le)
    linarith

/-- The radial projection is constant along the radial homotopy. -/
private theorem radialMap_homotopyPoint {n : ℕ} (t : I) (w : Bary n)
    (hw : w ≠ StdSimplex.barycenter) :
    radialMap n ⟨homotopyPoint n t w hw, homotopy_ne_bary n t w hw⟩ = radialMap n ⟨w, hw⟩ := by
  apply StdSimplex.ext
  ext i
  rw [radialMap_weights, radialMap_weights]
  have hD := radDenom_pos_of_ne_bary n w hw
  have hD' := radDenom_pos_of_ne_bary n _ (homotopy_ne_bary n t w hw)
  have e : radDenom n (homotopyPoint n t w hw) = t + (1 - t) * radDenom n w := by
    rw [radDenom, radMin_homotopyPoint, radDenom]
    ring
  rw [e] at hD'
  rw [radialCoord, e, radMin_homotopyPoint, homotopyPoint_weights, homotopyCoord, radialCoord]
  field_simp
  ring

private theorem dist_homotopyPoint_le {n : ℕ} (t : I) (w : Bary n)
    (hw : w ≠ StdSimplex.barycenter) :
    dist (coord (homotopyPoint n t w hw)) (coord (radialMap n ⟨w, hw⟩)) ≤
      dist (coord w) (coord (radialMap n ⟨w, hw⟩)) := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ (le_trans ?_ (dist_le_pi_dist _ _ i))
  rw [coord_homotopyPoint, Real.dist_eq, Real.dist_eq]
  have : (1 - (t : ℝ)) * coord w i + t * coord (radialMap n ⟨w, hw⟩) i -
      coord (radialMap n ⟨w, hw⟩) i =
        (1 - t) * (coord w i - coord (radialMap n ⟨w, hw⟩) i) := by ring
  rw [this, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [t.2.1])

private theorem ne_barycenter_of_zero {n : ℕ} {w : Bary n} {i : Fin (n + 1)}
    (h : w.weights i = 0) : w ≠ StdSimplex.barycenter := by
  rintro rfl
  rw [StdSimplex.weights_barycenter_apply] at h
  simp at h
  norm_cast at h

/-- The straight segment from `w` to `p`. -/
private def segment {n : ℕ} (w p : Bary n) (t : I) : Bary n :=
  convexCombPair (1 - (t : ℝ)) t (sub_nonneg.mpr t.2.2) t.2.1 (by ring) w p

private theorem coord_segment {n : ℕ} (w p : Bary n) (t : I) (i : Fin (n + 1)) :
    coord (segment w p t) i = (1 - t) * coord w i + t * coord p i := by
  simp [coord, segment]

private theorem segment_zero {n : ℕ} (w p : Bary n) : segment w p 0 = w :=
  (isEmbedding_coord n).injective (funext fun i ↦ by simp [coord_segment])

private theorem segment_one {n : ℕ} (w p : Bary n) : segment w p 1 = p :=
  (isEmbedding_coord n).injective (funext fun i ↦ by simp [coord_segment])

private theorem continuous_segment {n : ℕ} (p : Bary n) :
    Continuous fun q : Bary n × I ↦ segment q.1 p q.2 := by
  rw [(isEmbedding_coord n).continuous_iff, continuous_pi_iff]
  intro i
  simp only [Function.comp_def, coord_segment]
  have : Continuous fun q : Bary n × I ↦ coord q.1 i :=
    (continuous_apply i).comp ((continuous_coord n).comp continuous_fst)
  fun_prop

/-- A small coordinate ball. -/
private def ball {n : ℕ} (p : Bary n) (δ : ℝ) : Set (Bary n) :=
  Set.ofPred fun w ↦ dist (coord w) (coord p) < δ

private theorem isOpen_ball {n : ℕ} (p : Bary n) (δ : ℝ) : IsOpen (ball p δ) :=
  isOpen_lt ((continuous_coord n).dist continuous_const) continuous_const

private theorem segment_mem_ball {n : ℕ} {w p : Bary n} {δ : ℝ} (h : w ∈ ball p δ) (t : I) :
    segment w p t ∈ ball p δ := by
  refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr fun i ↦
    (le_trans ?_ (dist_le_pi_dist _ _ i))) h
  rw [coord_segment, Real.dist_eq, Real.dist_eq]
  have : (1 - (t : ℝ)) * coord w i + t * coord p i - coord p i =
        (1 - t) * (coord w i - coord p i) := by ring
  rw [this, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [t.2.1])

private theorem exists_ball_subset {n : ℕ} (p : Bary n) (O : Set (Bary n)) (hO : IsOpen O)
    (hp : p ∈ O) : ∃ δ, 0 < δ ∧ ball p δ ⊆ O := by
  obtain ⟨O', hO', rfl⟩ := (isEmbedding_coord n).isOpen_iff.mp hO
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp hO' _ hp
  exact ⟨δ, hδ, fun w hw ↦ h hw⟩

private theorem isOpen_pos (n : ℕ) : IsOpen (Set.ofPred fun w : Bary n ↦ ∀ i, 0 < w.weights i) := by
  have : (Set.ofPred fun w : Bary n ↦ ∀ i, 0 < w.weights i) =
      ⋂ i, Set.ofPred fun w : Bary n ↦ 0 < w.weights i := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (StdSimplex.continuous_weights_apply ℝ i)

/-- A point of a facet comes from the face opposite to the vertex. -/
private theorem exists_section (n : ℕ) (i : Fin (n + 2)) : ∃ s : ⦋n + 1⦌ ⟶ ⦋n⦌,
    ∀ v : Bary (n + 1), v.weights i = 0 → (v.map s).map (SimplexCategory.δ i) = v := by
  have : ∃ s : ⦋n + 1⦌ ⟶ ⦋n⦌, SimplexCategory.δ i ≫ s = 𝟙 _ := by
    induction i using Fin.cases with
    | zero => exact ⟨SimplexCategory.σ 0, SimplexCategory.δ_comp_σ_self⟩
    | succ j => exact ⟨SimplexCategory.σ j, SimplexCategory.δ_comp_σ_succ⟩
  obtain ⟨s, hs⟩ := this
  refine ⟨s, fun v hv ↦ ?_⟩
  have hr : v ∈ Set.range (StdSimplex.map (R := ℝ) (SimplexCategory.δ i)) := by
    rw [StdSimplex.mem_range_map_iff]
    intro y hy
    have : y ∉ Set.range i.succAbove := hy
    rw [Fin.range_succAbove] at this
    obtain rfl : y = i := by simpa using this
    exact hv
  obtain ⟨u, rfl⟩ := hr
  congr 1
  rw [← StdSimplex.map_comp]
  have := congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ ↦ u.map f) hs
  exact this.trans (StdSimplex.map_id u)

/-! ### The normal form of a point -/

/-- The nondegenerate simplex and the interior point representing a point of the realization. -/
private def carrier (z : SSet.toTop.obj X) : Cell X := (exists_carrier X).choose z

/-- The dimension of the open cell containing a point. -/
private abbrev dim (z : SSet.toTop.obj X) : ℕ := (carrier z).1

private theorem isCan_carrier {n : ℕ} (x : X _⦋n⦌) (w : Bary n) :
    IsCan x w (carrier (point x w)) := (exists_carrier X).choose_spec n x w

private theorem carrier_eq {n : ℕ} (x : X _⦋n⦌) (w : Bary n) {c : Cell X} (h : IsCan x w c) :
    carrier (point x w) = c := by
  obtain ⟨c', -, -, -, hu⟩ := exists_isCan x w
  rw [hu _ (isCan_carrier x w), hu _ h]

private theorem dim_le {n : ℕ} (x : X _⦋n⦌) (w : Bary n) : dim (point x w) ≤ n := by
  obtain ⟨c', h, h', -⟩ := exists_isCan x w
  rwa [dim, carrier_eq x w h]

private theorem dim_lt {n : ℕ} (x : X _⦋n⦌) (w : Bary n) {i : Fin (n + 1)} (hi : w.weights i = 0) :
    dim (point x w) < n := by
  obtain ⟨c', h, -, h', -⟩ := exists_isCan x w
  rw [dim, carrier_eq x w h]
  exact h' ⟨i, hi⟩

private theorem carrier_of_pos {n : ℕ} (y : X.nonDegenerate n) (w : Bary n)
    (hw : ∀ i, 0 < w.weights i) : carrier (point y.1 w) = ⟨n, y, w⟩ :=
  carrier_eq _ _ ⟨n, 𝟙 _, 𝟙 _, inferInstance, w, hw, StdSimplex.map_id w, rfl, StdSimplex.map_id w⟩

private theorem carrier_spec (z : SSet.toTop.obj X) :
    point (carrier z).2.1.1 (carrier z).2.2 = z ∧ ∀ i, 0 < (carrier z).2.2.weights i := by
  obtain ⟨⟨n⟩, x, w, rfl⟩ := exists_point z
  obtain ⟨d, i, s, hs, v, hv, hvi, hx, hp⟩ := isCan_carrier (n := n) x w
  generalize carrier (point x w) = c at *
  constructor
  · rw [← hp, ← hvi]
    refine (point_map s c.2.1.1 v).symm.trans (Eq.trans ?_ (point_map i x v))
    rw [hx]
  · intro b
    obtain ⟨a, rfl⟩ := SimplexCategory.epi_iff_surjective.mp hs b
    rw [← hp]
    exact weights_map_pos v hv s a

/-! ### The neighborhood -/

end Cells

section Neighborhood

open StdSimplexRadialBoundary unitInterval

variable {X : SSet.{0}} (W : Set (SSet.toTop.obj X)) {m : ℕ} (s₀ : X.nonDegenerate m)
  (p : Bary m) (δ : ℝ)

/-- Coordinates which the neighborhood must avoid in a cell. -/
private def obstacle {n : ℕ} (y : X.nonDegenerate n) : Set (Fin (n + 1) → ℝ) :=
  coord '' ((point y.1 ⁻¹' W)ᶜ ∪ {StdSimplex.barycenter})

/-- The segment from `w` to its radial projection avoids the obstacle. -/
private def Near {n : ℕ} (y : X.nonDegenerate n) (w : Bary n) (hb : w ≠ StdSimplex.barycenter) :
    Prop :=
  dist (coord w) (coord (radialMap n ⟨w, hb⟩)) <
    Metric.infDist (coord (radialMap n ⟨w, hb⟩)) (obstacle W y)

/-- The neighborhood: a ball in one open cell, propagated through collars of the boundaries of
the cells of higher dimension. -/
private inductive Nbhd : SSet.toTop.obj X → Prop where
  | base (w : Bary m) (hw : w ∈ ball p δ) : Nbhd (point (d := .mk m) s₀.1 w)
  | step {n : ℕ} (y : X.nonDegenerate n) (w : Bary n) (hn : m < n)
      (hb : w ≠ StdSimplex.barycenter) (hd : Near W y w hb)
      (h : Nbhd (point (d := .mk n) y.1 (radialMap n ⟨w, hb⟩))) : Nbhd (point (d := .mk n) y.1 w)

variable {W s₀ p δ}

open Simplicial

private theorem not_mem_obstacle {n : ℕ} {y : X.nonDegenerate n} {w : Bary n}
    {hb : w ≠ StdSimplex.barycenter} (h : Near W y w hb) : coord w ∉ obstacle W y := fun h' ↦
  absurd (Metric.infDist_le_dist_of_mem h') (not_le.mpr (by rw [dist_comm]; exact h))

private theorem Near.mem {n : ℕ} {y : X.nonDegenerate n} {w : Bary n}
    {hb : w ≠ StdSimplex.barycenter} (h : Near W y w hb) : point y.1 w ∈ W := by
  by_contra h'
  exact not_mem_obstacle h ⟨w, Or.inl h', rfl⟩

private theorem isClosed_obstacle (hW : IsOpen W) {n : ℕ} (y : X.nonDegenerate n) :
    IsClosed (obstacle W y) := by
  have : T2Space (Bary n) := (isEmbedding_coord n).t2Space
  have h : IsClosed ((point y.1 ⁻¹' W)ᶜ ∪ {(StdSimplex.barycenter : Bary n)}) :=
    (hW.preimage (point y.1).continuous).isClosed_compl.union isClosed_singleton
  exact (h.isCompact.image (continuous_coord n)).isClosed

private theorem obstacle_nonempty {n : ℕ} (y : X.nonDegenerate n) : (obstacle W y).Nonempty :=
  ⟨_, _, Or.inr rfl, rfl⟩

private theorem near_of_zero (hW : IsOpen W) {n : ℕ} (y : X.nonDegenerate n) (w : Bary n)
    {i : Fin (n + 1)} (hi : w.weights i = 0) (h : point y.1 w ∈ W) :
    Near W y w (ne_barycenter_of_zero hi) := by
  rw [Near, radialMap_eq_of_has_zero n ⟨w, ne_barycenter_of_zero hi⟩ i hi, dist_self]
  refine (Metric.infDist_pos_iff_notMem_closure (obstacle_nonempty y)).mp ?_
  rw [(isClosed_obstacle hW y).closure_eq]
  rintro ⟨v, hv, hvw⟩
  obtain rfl := (isEmbedding_coord n).injective hvw
  rcases hv with hv | hv
  · exact hv h
  · exact ne_barycenter_of_zero hi hv

private theorem Nbhd.mem (hBW : ball p δ ⊆ point s₀.1 ⁻¹' W) {z : SSet.toTop.obj X}
    (h : Nbhd W s₀ p δ z) : z ∈ W := by
  cases h with
  | base w hw => exact hBW hw
  | step y w hn hb hd h => exact hd.mem

/-- The two kinds of points of the neighborhood, in terms of the normal form. -/
private theorem Nbhd.cases_carrier (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i)
    {z : SSet.toTop.obj X} (h : Nbhd W s₀ p δ z) :
    (∃ w ∈ ball p δ, point s₀.1 w = z ∧ carrier z = ⟨m, s₀, w⟩) ∨
      (m < dim z ∧ ∃ hb : (carrier z).2.2 ≠ StdSimplex.barycenter,
        Near W (carrier z).2.1 (carrier z).2.2 hb ∧
          Nbhd W s₀ p δ (point (carrier z).2.1.1 (radialMap _ ⟨(carrier z).2.2, hb⟩))) := by
  induction h with
  | base w hw => exact Or.inl ⟨w, hw, rfl, carrier_of_pos s₀ w (hB w hw)⟩
  | step y w hn hb hd h ih =>
    by_cases hw : ∀ i, 0 < w.weights i
    · right
      rw [dim, carrier_of_pos y w hw]
      exact ⟨hn, hb, hd, h⟩
    · push Not at hw
      obtain ⟨i, hi⟩ := hw
      have hi := le_antisymm hi (w.weights_nonneg i)
      rwa [radialMap_eq_of_has_zero _ ⟨w, hb⟩ i hi] at ih

private theorem Nbhd.le_dim (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i)
    {z : SSet.toTop.obj X} (h : Nbhd W s₀ p δ z) : m ≤ dim z := by
  obtain ⟨w, -, -, h⟩ | ⟨h, -⟩ := h.cases_carrier hB
  · rw [dim, h]
  · exact h.le

/-- Membership in the neighborhood, on a cell of higher dimension. -/
private theorem nbhd_iff (hW : IsOpen W) (hBW : ball p δ ⊆ point s₀.1 ⁻¹' W)
    (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) {n : ℕ} (hn : m < n) (y : X.nonDegenerate n)
    (w : Bary n) : Nbhd W s₀ p δ (point y.1 w) ↔ ∃ hb : w ≠ StdSimplex.barycenter,
      Near W y w hb ∧ Nbhd W s₀ p δ (point y.1 (radialMap n ⟨w, hb⟩)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hd, h⟩ ↦ .step y w hn hb hd h⟩
  by_cases hw : ∀ i, 0 < w.weights i
  · have hc := h.cases_carrier hB
    rw [dim, carrier_of_pos y w hw] at hc
    obtain ⟨w', -, -, h⟩ | ⟨-, h⟩ := hc
    · exact absurd (congrArg Sigma.fst h) hn.ne'
    · exact h
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    have hi := le_antisymm hi (w.weights_nonneg i)
    refine ⟨ne_barycenter_of_zero hi, near_of_zero hW y w hi (h.mem hBW), ?_⟩
    rwa [radialMap_eq_of_has_zero _ ⟨w, _⟩ i hi]

private theorem nbhd_iff_of_eq (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) (y : X.nonDegenerate m)
    (w : Bary m) : Nbhd W s₀ p δ (point y.1 w) ↔ y = s₀ ∧ w ∈ ball p δ := by
  refine ⟨fun h ↦ ?_, fun ⟨h, h'⟩ ↦ h ▸ .base w h'⟩
  by_cases hw : ∀ i, 0 < w.weights i
  · have hc := h.cases_carrier hB
    rw [dim, carrier_of_pos y w hw] at hc
    obtain ⟨w', hw', -, h⟩ | ⟨h, -⟩ := hc
    · cases h
      exact ⟨rfl, hw'⟩
    · exact absurd h (lt_irrefl _)
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    have := h.le_dim hB
    exact absurd (dim_lt y.1 w (le_antisymm hi (w.weights_nonneg i))) (not_lt.mpr this)

/-- On a facet, the characteristic map factors through a simplex of lower dimension. -/
private theorem exists_facet {n : ℕ} (x : X _⦋n + 1⦌) (i : Fin (n + 2)) :
    ∃ (x' : X _⦋n⦌) (s : ⦋n + 1⦌ ⟶ ⦋n⦌), ∀ v : Bary (n + 1), v.weights i = 0 →
      point x v = point x' (v.map s) := by
  obtain ⟨s, hs⟩ := exists_section n i
  refine ⟨X.map (SimplexCategory.δ i).op x, s, fun v hv ↦ ?_⟩
  refine Eq.trans ?_ (point_map (SimplexCategory.δ i) x (v.map s)).symm
  exact congrArg _ (hs v hv).symm

/-- Every characteristic map factors through a nondegenerate one. -/
private theorem exists_nondegenerate_factor {n : ℕ} (x : X _⦋n⦌) :
    ∃ (k : ℕ) (_ : k ≤ n) (y : X.nonDegenerate k) (f : ⦋n⦌ ⟶ ⦋k⦌), ∀ w : Bary n,
      point x w = point y.1 (w.map f) := by
  obtain ⟨k, f, hf, y, rfl⟩ := X.exists_nonDegenerate x
  refine ⟨k, ?_, y, f, fun w ↦ point_map f y.1 w⟩
  simpa using Fintype.card_le_of_surjective _ (SimplexCategory.epi_iff_surjective.mp hf)

private theorem continuous_mapSimplex {n k : ℕ} (f : ⦋n⦌ ⟶ ⦋k⦌) :
    Continuous fun w : Bary n ↦ (w.map f : Bary k) :=
  StdSimplex.continuous_map (R := ℝ) _

private theorem isOpen_nbhd_cell (hW : IsOpen W) (hBW : ball p δ ⊆ point s₀.1 ⁻¹' W)
    (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) (n : ℕ) (x : X _⦋n⦌) :
    IsOpen (point x ⁻¹' Set.ofPred (Nbhd W s₀ p δ)) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  suffices h : ∀ y : X.nonDegenerate n, IsOpen (point y.1 ⁻¹' Set.ofPred (Nbhd W s₀ p δ)) by
    obtain ⟨k, hk, y, f, hf⟩ := exists_nondegenerate_factor x
    have e : point x ⁻¹' Set.ofPred (Nbhd W s₀ p δ) = (fun w : Bary n ↦ (w.map f : Bary k)) ⁻¹'
        (point y.1 ⁻¹' Set.ofPred (Nbhd W s₀ p δ)) := by
      ext w
      simp only [Set.mem_preimage, hf]
    rw [e]
    refine IsOpen.preimage (continuous_mapSimplex f) ?_
    rcases hk.lt_or_eq with hk | rfl
    · exact ih k hk y.1
    · exact h y
  intro y
  rcases lt_trichotomy n m with hn | rfl | hn
  · convert isOpen_empty
    ext w
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ absurd ((h.le_dim hB).trans (dim_le y.1 w)) (not_le.mpr hn)
  · by_cases hy : y = s₀
    · convert isOpen_ball p δ
      ext w
      exact (nbhd_iff_of_eq hB y w).trans (by simp [hy])
    · convert isOpen_empty
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hy ((nbhd_iff_of_eq hB y w).mp h).1
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
    have : T2Space (Bary (n + 1)) := (isEmbedding_coord _).t2Space
    choose x' s hs using exists_facet y.1
    let C : Set (Bary (n + 1)) := ⋃ i, (Set.ofPred fun v ↦ v.weights i = 0) ∩
      (fun v : Bary (n + 1) ↦ point (x' i) (v.map (s i) : Bary n)) ⁻¹'
        (Set.ofPred (Nbhd W s₀ p δ))ᶜ
    have hC : IsClosed C := isClosed_iUnion_of_finite fun i ↦
      (isClosed_eq (StdSimplex.continuous_weights_apply ℝ i) continuous_const).inter
        ((ih n (Nat.lt_succ_self n) (x' i)).isClosed_compl.preimage (continuous_mapSimplex (s i)))
    let O : Set {w : Bary (n + 1) // w ≠ StdSimplex.barycenter} := Set.ofPred fun q ↦
      dist (coord q.1) (coord (radialMap (n + 1) q)) <
        Metric.infDist (coord (radialMap (n + 1) q)) (obstacle W y) ∧ radialMap (n + 1) q ∉ C
    have hr := (continuous_coord (n + 1)).comp (continuous_radialMap (n + 1))
    have hO : IsOpen O := (isOpen_lt (((continuous_coord _).comp continuous_subtype_val).dist hr)
      ((Metric.continuous_infDist_pt _).comp hr)).inter
        (hC.isOpen_compl.preimage (continuous_radialMap (n + 1)))
    convert isOpen_ne.isOpenMap_subtype_val O hO
    ext w
    refine (nbhd_iff hW hBW hB hn y w).trans ?_
    have key (hb : w ≠ StdSimplex.barycenter) :
        Nbhd W s₀ p δ (point y.1 (radialMap (n + 1) ⟨w, hb⟩)) ↔
          radialMap (n + 1) ⟨w, hb⟩ ∉ C := by
      constructor
      · rintro h h'
        obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion.mp h'
        refine hi' ?_
        change Nbhd W s₀ p δ (point (x' i) _)
        rw [← hs i _ hi]
        exact h
      · intro h
        by_contra h'
        obtain ⟨i, hi⟩ := exists_radialMap_weights_eq_zero (n + 1) ⟨w, hb⟩
        refine h (Set.mem_iUnion.mpr ⟨i, hi, fun h'' ↦ h' ?_⟩)
        rw [hs i _ hi]
        exact h''
    constructor
    · rintro ⟨hb, hd, h⟩
      exact ⟨⟨w, hb⟩, ⟨hd, (key hb).mp h⟩, rfl⟩
    · rintro ⟨⟨_, hb⟩, ⟨hd, h⟩, rfl⟩
      exact ⟨hb, hd, (key hb).mpr h⟩

/-! ### The contraction -/

/-- The time at which points of cells of dimension `n` start to move. -/
private def time (m n : ℕ) : ℝ := (1 / 2) ^ (n - m + 1)

private theorem time_pos (m n : ℕ) : 0 < time m n := by unfold time; positivity

private theorem time_anti (m : ℕ) {k n : ℕ} (h : k ≤ n) : time m n ≤ time m k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)

private theorem two_mul_time_succ {m n : ℕ} (h : m ≤ n) : 2 * time m (n + 1) = time m n := by
  rw [time, time, show n + 1 - m + 1 = (n - m + 1) + 1 by lia, pow_succ]
  ring

/-- The parameter of the motion in cells of dimension `n`. -/
private def phase (m n : ℕ) (t : ℝ) : I := Set.projIcc 0 1 zero_le_one (t / time m n - 1)

private theorem continuous_phase (m n : ℕ) : Continuous (phase m n) :=
  continuous_projIcc.comp ((continuous_id.div_const _).sub continuous_const)

private theorem phase_eq_zero {m n : ℕ} {t : ℝ} (h : t ≤ time m n) : phase m n t = 0 :=
  Set.projIcc_of_le_left _ (by rw [sub_nonpos, div_le_one (time_pos m n)]; exact h)

private theorem phase_eq_one {m n : ℕ} {t : ℝ} (h : 2 * time m n ≤ t) : phase m n t = 1 :=
  Set.projIcc_of_right_le _ (by
    rw [le_sub_iff_add_le, le_div_iff₀ (time_pos m n)]
    linarith)

open Classical in
/-- The contraction: points of the ball move straight to its centre, points of a cell of higher
dimension first move to the boundary of the cell. -/
private def flow (s₀ : X.nonDegenerate m) (p : Bary m) (z : SSet.toTop.obj X) (t : ℝ) :
    SSet.toTop.obj X :=
  if m < (carrier z).1 then
    if hb : (carrier z).2.2 ≠ StdSimplex.barycenter then
      if t ≤ 2 * time m (carrier z).1 then
        point (carrier z).2.1.1 (homotopyPoint (carrier z).1 (phase m (carrier z).1 t)
          (carrier z).2.2 hb)
      else flow s₀ p (point (carrier z).2.1.1 (radialMap (carrier z).1 ⟨(carrier z).2.2, hb⟩)) t
    else z
  else if h : ∃ w, carrier z = ⟨m, s₀, w⟩ then point s₀.1 (segment h.choose p (phase m m t)) else z
termination_by dim z
decreasing_by
  obtain ⟨i, hi⟩ := exists_radialMap_weights_eq_zero _ ⟨(carrier z).2.2, hb⟩
  exact dim_lt _ _ hi

open Classical in
/-- One step of the recursion defining `flow`, as a function of the normal form. -/
private def flowBody (s₀ : X.nonDegenerate m) (p : Bary m) (z : SSet.toTop.obj X) (t : ℝ)
    (c : Cell X) : SSet.toTop.obj X :=
  if m < c.1 then
    if hb : c.2.2 ≠ StdSimplex.barycenter then
      if t ≤ 2 * time m c.1 then point c.2.1.1 (homotopyPoint c.1 (phase m c.1 t) c.2.2 hb)
      else flow s₀ p (point c.2.1.1 (radialMap c.1 ⟨c.2.2, hb⟩)) t
    else z
  else if h : ∃ w, c = ⟨m, s₀, w⟩ then point s₀.1 (segment h.choose p (phase m m t)) else z

private theorem flow_eq (z : SSet.toTop.obj X) (t : ℝ) :
    flow s₀ p z t = flowBody s₀ p z t (carrier z) := by
  rw [flow]
  rfl

private theorem flow_base (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) {w : Bary m}
    (hw : w ∈ ball p δ) (t : ℝ) :
    flow s₀ p (point s₀.1 w) t = point s₀.1 (segment w p (phase m m t)) := by
  rw [flow_eq, carrier_of_pos s₀ w (hB w hw), flowBody, ite_eq_right (lt_irrefl m)]
  have h : ∃ w', (⟨m, s₀, w⟩ : Cell X) = ⟨m, s₀, w'⟩ := ⟨w, rfl⟩
  have e : h.choose = w := by
    have := h.choose_spec
    generalize h.choose = w' at this ⊢
    cases this
    rfl
  rw [dite_eq_left h, e]

private theorem flow_of_pos {n : ℕ} (hn : m < n) (y : X.nonDegenerate n) (w : Bary n)
    (hw : ∀ i, 0 < w.weights i) (hb : w ≠ StdSimplex.barycenter) (t : ℝ) :
    flow s₀ p (point y.1 w) t = if t ≤ 2 * time m n then
      point y.1 (homotopyPoint n (phase m n t) w hb)
        else flow s₀ p (point y.1 (radialMap n ⟨w, hb⟩)) t := by
  rw [flow_eq, carrier_of_pos y w hw, flowBody, ite_eq_left hn, dite_eq_left hb]

/-- A point does not move before its starting time. -/
private theorem flow_eq_self (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) {z : SSet.toTop.obj X}
    (h : Nbhd W s₀ p δ z) {t : ℝ} (ht : t ≤ time m (dim z)) : flow s₀ p z t = z := by
  obtain ⟨w, hw, rfl, hc⟩ | ⟨hm, hb, -, -⟩ := h.cases_carrier hB
  · rw [dim, hc] at ht
    rw [flow_base hB hw, phase_eq_zero ht, segment_zero]
  · have e := flow_of_pos (s₀ := s₀) (p := p) hm (carrier z).2.1 (carrier z).2.2
      (carrier_spec z).2 hb t
    rw [ite_eq_left (ht.trans (by linarith [time_pos m (dim z)])), phase_eq_zero ht,
      homotopyPoint_zero, (carrier_spec z).1] at e
    exact e

private theorem flow_cell (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) {n : ℕ} (hn : m < n)
    (y : X.nonDegenerate n) (w : Bary n) (h : Nbhd W s₀ p δ (point y.1 w))
    (hb : w ≠ StdSimplex.barycenter) (t : ℝ) :
    flow s₀ p (point y.1 w) t = if t ≤ 2 * time m n then
      point y.1 (homotopyPoint n (phase m n t) w hb)
        else flow s₀ p (point y.1 (radialMap n ⟨w, hb⟩)) t := by
  by_cases hw : ∀ i, 0 < w.weights i
  · exact flow_of_pos hn y w hw hb t
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    have hi := le_antisymm hi (w.weights_nonneg i)
    rw [radialMap_eq_of_has_zero n ⟨w, hb⟩ i hi,
      homotopyPoint_eq_of_has_zero n _ ⟨w, hb⟩ i hi]
    split_ifs with ht
    · refine flow_eq_self hB h (ht.trans ?_)
      have hd := dim_lt y.1 w hi
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
      rw [two_mul_time_succ (by lia)]
      exact time_anti m (by lia)
    · rfl

private theorem flow_mem (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) {z : SSet.toTop.obj X}
    (h : Nbhd W s₀ p δ z) (t : ℝ) : Nbhd W s₀ p δ (flow s₀ p z t) := by
  induction h with
  | base w hw =>
    rw [flow_base hB hw]
    exact .base _ (segment_mem_ball hw _)
  | step y w hn hb hd h ih =>
    rw [flow_cell hB hn y w (.step y w hn hb hd h) hb]
    split_ifs with ht
    · refine .step y _ hn (homotopy_ne_bary _ _ w hb) ?_ ?_
      · rw [Near, radialMap_homotopyPoint]
        exact (dist_homotopyPoint_le _ w hb).trans_lt hd
      · rw [radialMap_homotopyPoint]
        exact h
    · exact ih

private theorem flow_one (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) {z : SSet.toTop.obj X}
    (h : Nbhd W s₀ p δ z) : flow s₀ p z 1 = point s₀.1 p := by
  induction h with
  | base w hw =>
    rw [flow_base hB hw, phase_eq_one (by simp [time]), segment_one]
  | step y w hn hb hd h ih =>
    rename_i n
    rw [flow_cell hB hn y w (.step y w hn hb hd h) hb, ite_eq_right, ih]
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
    rw [two_mul_time_succ (by lia), not_le]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by lia)

/-- Transport of the continuity of the contraction along a factorization of characteristic maps. -/
private theorem continuous_flow_of_factor {n k : ℕ} (x : X _⦋n⦌) (x' : X _⦋k⦌)
    (f : Bary n → Bary k) (hf : Continuous f) {A : Type} [TopologicalSpace A] (a : A → Bary n)
    (ha : Continuous a) (b : A → ℝ) (hb : Continuous b)
    (h : ∀ q, point x (a q) = point x' (f (a q))) (hN : ∀ q, Nbhd W s₀ p δ (point x (a q)))
    (hc : Continuous fun q : {w : Bary k // Nbhd W s₀ p δ (point x' w)} × ℝ ↦
      flow s₀ p (point x' q.1.1) q.2) :
    Continuous fun q : A ↦ flow s₀ p (point x (a q)) (b q) := by
  let g : A → {w : Bary k // Nbhd W s₀ p δ (point x' w)} × ℝ :=
    fun q ↦ (⟨f (a q), h q ▸ hN q⟩, b q)
  have hg : Continuous g := ((hf.comp ha).subtype_mk _).prodMk hb
  refine (hc.comp hg).congr fun q ↦ ?_
  change flow s₀ p (point x' (f (a q))) (b q) = _
  rw [h q]

/-- The contraction is continuous on the boundary of a simplex if it is on simplices of lower
dimension. -/
private theorem continuous_flow_boundary {n : ℕ} (x : X _⦋n + 1⦌)
    (ih : ∀ x' : X _⦋n⦌, Continuous fun q : {w : Bary n // Nbhd W s₀ p δ (point x' w)} × ℝ ↦
      flow s₀ p (point x' q.1.1) q.2) :
    Continuous fun q : {v : Bary (n + 1) // (∃ i, v.weights i = 0) ∧
      Nbhd W s₀ p δ (point x v)} × ℝ ↦ flow s₀ p (point x q.1.1) q.2 := by
  let B := {v : Bary (n + 1) // (∃ i, v.weights i = 0) ∧ Nbhd W s₀ p δ (point x v)}
  have hv : Continuous fun q : B × ℝ ↦ q.1.1 := continuous_subtype_val.comp continuous_fst
  let F (i : Fin (n + 2)) : Set (B × ℝ) := Set.ofPred fun q ↦ q.1.1.weights i = 0
  refine (locallyFinite_of_finite F).continuous ?_ (fun i ↦ ?_) fun i ↦ ?_
  · refine Set.eq_univ_of_forall fun q ↦ ?_
    obtain ⟨i, hi⟩ := q.1.2.1
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · exact isClosed_eq ((StdSimplex.continuous_weights_apply ℝ i).comp hv) continuous_const
  · rw [continuousOn_iff_continuous_domRestrict]
    obtain ⟨x', s, hs⟩ := exists_facet x i
    exact continuous_flow_of_factor x x' (fun w ↦ w.map s) (continuous_mapSimplex s)
      (fun q : F i ↦ q.1.1.1) (hv.comp continuous_subtype_val) (fun q ↦ q.1.2)
      (continuous_snd.comp continuous_subtype_val) (fun q ↦ hs _ q.2) (fun q ↦ q.1.1.2.2) (ih x')

/-- The contraction is continuous on a cell if it is on simplices of lower dimension. -/
private theorem continuous_flow_top (hW : IsOpen W) (hBW : ball p δ ⊆ point s₀.1 ⁻¹' W)
    (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) {n : ℕ} (hn : m < n + 1)
    (y : X.nonDegenerate (n + 1))
    (ih : ∀ x' : X _⦋n⦌, Continuous fun q : {w : Bary n // Nbhd W s₀ p δ (point x' w)} × ℝ ↦
      flow s₀ p (point x' q.1.1) q.2) :
    Continuous fun q : {w : Bary (n + 1) // Nbhd W s₀ p δ (point y.1 w)} × ℝ ↦
      flow s₀ p (point y.1 q.1.1) q.2 := by
  let D := {w : Bary (n + 1) // Nbhd W s₀ p δ (point y.1 w)}
  have hb (q : D) : q.1 ≠ StdSimplex.barycenter := ((nbhd_iff hW hBW hB hn y q.1).mp q.2).choose
  have hR (q : D) : Nbhd W s₀ p δ (point y.1 (radialMap (n + 1) ⟨q.1, hb q⟩)) :=
    ((nbhd_iff hW hBW hB hn y q.1).mp q.2).choose_spec.2
  have hval : Continuous fun q : D × ℝ ↦
      (⟨q.1.1, hb q.1⟩ : {w : Bary (n + 1) // w ≠ StdSimplex.barycenter}) :=
    (continuous_subtype_val.comp continuous_fst).subtype_mk _
  let r : D × ℝ → {v : Bary (n + 1) // (∃ i, v.weights i = 0) ∧
      Nbhd W s₀ p δ (point y.1 v)} × ℝ := fun q ↦
    (⟨radialMap (n + 1) ⟨q.1.1, hb q.1⟩, exists_radialMap_weights_eq_zero _ _, hR q.1⟩, q.2)
  have hr : Continuous r :=
    (((continuous_radialMap (n + 1)).comp hval).subtype_mk _).prodMk continuous_snd
  have h₁ : Continuous fun q : D × ℝ ↦
      point y.1 (homotopyPoint (n + 1) (phase m (n + 1) q.2) q.1.1 (hb q.1)) :=
    (point y.1).continuous.comp ((continuous_homotopyFun (n + 1)).comp
      (((continuous_phase m (n + 1)).comp continuous_snd).prodMk hval))
  have h₂ : Continuous fun q : D × ℝ ↦
      flow s₀ p (point y.1 (radialMap (n + 1) ⟨q.1.1, hb q.1⟩)) q.2 :=
    (continuous_flow_boundary y.1 ih).comp hr
  refine (Continuous.if_le h₁ h₂ continuous_snd (continuous_const (y := 2 * time m (n + 1)))
    fun q hq ↦ ?_).congr fun q ↦ (flow_cell hB hn y q.1.1 q.1.2 (hb q.1) q.2).symm
  rw [phase_eq_one hq.ge, homotopyPoint_one]
  refine (flow_eq_self hB (hR q.1) ?_).symm
  obtain ⟨i, hi⟩ := exists_radialMap_weights_eq_zero (n + 1) ⟨q.1.1, hb q.1⟩
  have hd := dim_lt y.1 _ hi
  rw [hq, two_mul_time_succ (by lia)]
  exact time_anti m (by lia)

/-- The contraction is continuous on every simplex. -/
private theorem continuous_flow_cell (hW : IsOpen W) (hBW : ball p δ ⊆ point s₀.1 ⁻¹' W)
    (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) (n : ℕ) (x : X _⦋n⦌) :
    Continuous fun q : {w : Bary n // Nbhd W s₀ p δ (point x w)} × ℝ ↦
      flow s₀ p (point x q.1.1) q.2 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  suffices h : ∀ y : X.nonDegenerate n,
      Continuous fun q : {w : Bary n // Nbhd W s₀ p δ (point y.1 w)} × ℝ ↦
        flow s₀ p (point y.1 q.1.1) q.2 by
    obtain ⟨k, hk, y, f, hf⟩ := exists_nondegenerate_factor x
    have hc : Continuous fun q : {w : Bary k // Nbhd W s₀ p δ (point y.1 w)} × ℝ ↦
        flow s₀ p (point y.1 q.1.1) q.2 := by
      rcases hk.lt_or_eq with hk | rfl
      · exact ih k hk y.1
      · exact h y
    have hv : Continuous fun q : {w : Bary n // Nbhd W s₀ p δ (point x w)} × ℝ ↦ q.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have hN (q : {w : Bary n // Nbhd W s₀ p δ (point x w)} × ℝ) :
        Nbhd W s₀ p δ (point x q.1.1) := q.1.2
    exact continuous_flow_of_factor x y.1 _ (continuous_mapSimplex f) _ hv _ continuous_snd
      (fun q ↦ hf q.1.1) hN hc
  intro y
  have hempty (h : ∀ w : Bary n, ¬ Nbhd W s₀ p δ (point y.1 w)) :
      Continuous fun q : {w : Bary n // Nbhd W s₀ p δ (point y.1 w)} × ℝ ↦
        flow s₀ p (point y.1 q.1.1) q.2 :=
    continuous_iff_continuousAt.mpr fun q ↦ (h q.1.1 q.1.2).elim
  rcases lt_trichotomy n m with hn | rfl | hn
  · exact hempty fun w h ↦ absurd ((h.le_dim hB).trans (dim_le y.1 w)) (not_le.mpr hn)
  · by_cases hy : y = s₀
    · subst hy
      let g : {w : Bary n // Nbhd W y p δ (point y.1 w)} × ℝ → Bary n × I :=
        fun q ↦ (q.1.1, phase n n q.2)
      have hv : Continuous fun q : {w : Bary n // Nbhd W y p δ (point y.1 w)} × ℝ ↦ q.1.1 :=
        continuous_subtype_val.comp continuous_fst
      have hg : Continuous g := hv.prodMk ((continuous_phase n n).comp continuous_snd)
      have hs : Continuous fun q : Bary n × I ↦ point y.1 (segment q.1 p q.2) :=
        (point y.1).continuous.comp (continuous_segment p)
      have he (q : {w : Bary n // Nbhd W y p δ (point y.1 w)} × ℝ) :
          point y.1 (segment (g q).1 p (g q).2) = flow y p (point y.1 q.1.1) q.2 :=
        (flow_base hB ((nbhd_iff_of_eq hB y q.1.1).mp q.1.2).2 q.2).symm
      exact (hs.comp hg).congr he
    · exact hempty fun w h ↦ hy ((nbhd_iff_of_eq hB y w).mp h).1
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
    exact continuous_flow_top hW hBW hB hn y (ih n (Nat.lt_succ_self n))

/-- Continuity on an open subset of the realization is checked on simplices. -/
private theorem continuous_of_simplices {T : Type*} [TopologicalSpace T]
    {V : Set (SSet.toTop.obj X)} (hV : IsOpen V) (f : V → T)
    (h : ∀ (n : ℕ) (x : X _⦋n⦌),
      Continuous fun w : {w : Bary n // point x w ∈ V} ↦ f ⟨point x w.1, w.2⟩) :
    Continuous f := by
  refine continuous_def.mpr fun O hO ↦ ?_
  have e : f ⁻¹' O = Subtype.val ⁻¹' (Subtype.val '' (f ⁻¹' O)) :=
    (Set.preimage_image_eq _ Subtype.val_injective).symm
  rw [e]
  refine IsOpen.preimage continuous_subtype_val (isOpen_of_simplices _ fun n x ↦ ?_)
  have : point x ⁻¹' (Subtype.val '' (f ⁻¹' O)) =
      Subtype.val '' ((fun w : {w : Bary n // point x w ∈ V} ↦ f ⟨point x w.1, w.2⟩) ⁻¹' O) := by
    ext w
    constructor
    · rintro ⟨⟨z, hz⟩, hO, rfl⟩
      exact ⟨⟨w, hz⟩, hO, rfl⟩
    · rintro ⟨⟨w, hw⟩, hO, rfl⟩
      exact ⟨⟨_, hw⟩, hO, rfl⟩
  rw [this]
  exact (hV.preimage (point x).continuous).isOpenMap_subtype_val _ (hO.preimage (h n x))

private theorem contractibleSpace_nbhd (hW : IsOpen W) (hBW : ball p δ ⊆ point s₀.1 ⁻¹' W)
    (hB : ∀ w ∈ ball p δ, ∀ i, 0 < w.weights i) (hp : p ∈ ball p δ) :
    IsOpen (Set.ofPred (Nbhd W s₀ p δ)) ∧
      ContractibleSpace (Set.ofPred (Nbhd W s₀ p δ) : Set (SSet.toTop.obj X)) := by
  have hV : IsOpen (Set.ofPred (Nbhd W s₀ p δ)) :=
    isOpen_of_simplices _ (isOpen_nbhd_cell hW hBW hB)
  refine ⟨hV, (contractible_iff_id_nullhomotopic _).mpr ⟨⟨_, .base p hp⟩, ⟨?_⟩⟩⟩
  have hc := continuous_flow_cell hW hBW hB
  have hz (z : (Set.ofPred (Nbhd W s₀ p δ) : Set (SSet.toTop.obj X))) :
      Continuous fun t : I ↦ flow s₀ p z.1 t := by
    obtain ⟨⟨n⟩, x, w, hw⟩ := exists_point z.1
    have hw' : Nbhd W s₀ p δ (point x w) := hw ▸ z.2
    let g : I → {w : Bary n // Nbhd W s₀ p δ (point x w)} × ℝ := fun t ↦ (⟨w, hw'⟩, t)
    have hg : Continuous g := continuous_const.prodMk continuous_subtype_val
    rw [← hw]
    exact (hc n x).comp hg
  let H : (Set.ofPred (Nbhd W s₀ p δ) : Set (SSet.toTop.obj X)) → C(I, SSet.toTop.obj X) :=
    fun z ↦ ⟨fun t ↦ flow s₀ p z.1 t, hz z⟩
  have hH : Continuous H := continuous_of_simplices hV H fun n x ↦
    ContinuousMap.continuous_of_continuous_uncurry _ ((hc n x).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hH' := ContinuousMap.continuous_uncurry_of_continuous ⟨H, hH⟩
  exact
    { toFun := fun q ↦ ⟨flow s₀ p q.2.1 q.1, flow_mem hB q.2.2 _⟩
      continuous_toFun := (hH'.comp continuous_swap).subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext (flow_eq_self hB z.2 (time_pos _ _).le)
      map_one_left := fun z ↦ Subtype.ext (flow_one hB z.2) }

end Neighborhood

/-- Geometric realizations have a basis of contractible open sets. -/
private theorem realization_basis (S : SSet.{0}) : HasContractibleBasis (SSet.toTop.obj S) := by
  intro x W hW hx
  obtain ⟨hz, hpos⟩ := carrier_spec x
  generalize carrier x = c at hz hpos
  obtain ⟨m, s₀, p⟩ := c
  subst hz
  obtain ⟨δ, hδ, h⟩ := exists_ball_subset p _
    ((isOpen_pos m).inter (hW.preimage (point s₀.1).continuous)) ⟨hpos, hx⟩
  have hp : p ∈ ball p δ := by
    change dist _ _ < δ
    rwa [dist_self]
  have hBW : ball p δ ⊆ point s₀.1 ⁻¹' W := fun w hw ↦ (h hw).2
  obtain ⟨h₁, h₂⟩ := contractibleSpace_nbhd hW hBW (fun w hw ↦ (h hw).1) hp
  exact ⟨_, fun z hz ↦ Nbhd.mem hBW hz, h₁, .base p hp, h₂⟩

end ComplexTorusBorelComparison.RealizationContraction

/-! ### The singular homology of the Borel model of a principal action

For a free action with continuous division and continuous local sections, the augmentation of the
diagonal of the bar construction is a trivial Kan fibration: lifting a simplex along a vertex is a
horn-filling problem for the quotient map. Hence the augmentation of the Borel model is an
isomorphism on singular homology. -/

namespace ComplexTorusBorelComparison.BorelHomology

open CategoryTheory Limits Opposite Simplicial Topology MathlibExt.Topology.ContinuousBorel
open HomotopicalAlgebra SSet.modelCategoryQuillen CartesianMonoidalCategory MonoidalCategory

variable {G : Type} [Group G] [TopologicalSpace G]
variable {X Y : TopCat.{0}} [MulAction G X]

/-- A free action of `G` on `X` with orbit map `q`, continuous division, and continuous local
sections of `q`. -/
private structure IsPrincipal (G : Type) [Group G] [TopologicalSpace G] {X Y : TopCat.{0}}
    [MulAction G X] (q : X ⟶ Y) : Prop where
  inv : ∀ (g : G) (x : X), q (g • x) = q x
  free : ∀ (g : G) (x : X), g • x = x → g = 1
  div : ∃ δ : {p : X × X // q p.1 = q p.2} → G, Continuous δ ∧ ∀ p, δ p • p.1.1 = p.1.2
  loc : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : U → X, Continuous s ∧ ∀ u, q (s u) = u

variable {q : X ⟶ Y}

private theorem IsPrincipal.exists_trivialization [ContinuousSMul G X] (hq : IsPrincipal G q)
    (y : Y) : ∃ e : Bundle.Trivialization G q, y ∈ e.baseSet := by
  classical
  obtain ⟨U, hU, hy, s, hs, hqs⟩ := hq.loc y
  obtain ⟨δ, hδ, hδ'⟩ := hq.div
  have h₁ (x : q ⁻¹' U) : q (s ⟨q x, x.2⟩) = q x := hqs _
  let a (x : q ⁻¹' U) : G := δ ⟨(s ⟨q x, x.2⟩, x), h₁ x⟩
  have ha : Continuous a := hδ.comp (Continuous.subtype_mk
    ((hs.comp ((q.hom.continuous.comp continuous_subtype_val).subtype_mk _)).prodMk
      continuous_subtype_val) _)
  have ha' (x : q ⁻¹' U) : a x • s ⟨q x, x.2⟩ = x := hδ' _
  have hne : Nonempty X := ⟨s ⟨y, hy⟩⟩
  let e : Bundle.Trivialization G q :=
    { toFun := fun x ↦ if h : q x ∈ U then (q x, a ⟨x, h⟩) else (q x, 1)
      invFun := fun p ↦ if h : p.1 ∈ U then p.2 • s ⟨p.1, h⟩ else hne.some
      source := q ⁻¹' U
      target := U ×ˢ Set.univ
      baseSet := U
      map_source' := fun x hx ↦ by
        have hx' : q x ∈ U := hx
        simp [hx']
      map_target' := fun p hp ↦ by
        have hp' : p.1 ∈ U := hp.1
        simp only [hp', ↓reduceDIte, Set.mem_preimage]
        rw [hq.inv, hqs]
        exact hp'
      left_inv' := fun x hx ↦ by
        have hx' : q x ∈ U := hx
        simp only [hx', ↓reduceDIte]
        exact ha' ⟨x, hx⟩
      right_inv' := fun p hp ↦ by
        have hp' : p.1 ∈ U := hp.1
        have h2 : q (p.2 • s ⟨p.1, hp'⟩) = p.1 := by rw [hq.inv, hqs]
        have h3 : q (p.2 • s ⟨p.1, hp'⟩) ∈ U := by rw [h2]; exact hp'
        simp only [hp', h3, ↓reduceDIte]
        refine Prod.ext h2 ?_
        have h4 := ha' ⟨p.2 • s ⟨p.1, hp'⟩, h3⟩
        have h5 : s ⟨q (p.2 • s ⟨p.1, hp'⟩), h3⟩ = s ⟨p.1, hp'⟩ := congrArg s (Subtype.ext h2)
        simp only [h5] at h4
        have h6 : (p.2⁻¹ * a ⟨p.2 • s ⟨p.1, hp'⟩, h3⟩) • s ⟨p.1, hp'⟩ = s ⟨p.1, hp'⟩ := by
          rw [mul_smul, h4, inv_smul_smul]
        exact (inv_mul_eq_one.mp (hq.free _ _ h6)).symm
      open_source := hU.preimage q.hom.continuous
      open_target := hU.prod isOpen_univ
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x hx ↦ by
        have hx' : q x ∈ U := hx
        simp [hx']
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((q.hom.continuous.comp continuous_subtype_val).prodMk ha).congr fun x ↦ ?_
        have hx' : q x ∈ U := x.2
        simp [hx']
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (((continuous_snd.comp continuous_subtype_val).smul (hs.comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.1)))).congr
            fun p ↦ ?_
        have hp' : p.1.1 ∈ U := p.2.1
        simp [hp'] }
  exact ⟨e, hy⟩

/-- Every map from a contractible compact Hausdorff space to the base lifts. -/
private theorem IsPrincipal.exists_lift [ContinuousSMul G X] (hq : IsPrincipal G q)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] [ContractibleSpace K]
    (b : C(K, Y)) : ∃ s : C(K, X), ∀ x, q (s x) = b x := by
  choose e he using hq.exists_trivialization
  obtain ⟨v, ⟨H⟩⟩ := id_nullhomotopic K
  obtain ⟨U, -, hv, s, -, hs⟩ := hq.loc (b v)
  obtain ⟨L, -, hL, -⟩ := Bundle.Trivialization.exists_regularLift e he
    (b.comp H.symm.toContinuousMap) (.const K (s ⟨b v, hv⟩)) (fun x ↦ by
      simp [hs])
  refine ⟨L.comp ((ContinuousMap.const K 1).prodMk (.id K)), fun x ↦ ?_⟩
  exact (hL (1, x)).trans (by simp)

private instance {n : ℕ} : CompactSpace (SSet.toTop.obj (Δ[n] : SSet.{0})) :=
  ⦋n⦌.toTopHomeo.symm.compactSpace

private instance {n : ℕ} : T2Space (SSet.toTop.obj (Δ[n] : SSet.{0})) := by
  have : T2Space (Convexity.StdSimplex ℝ (Fin (n + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  exact ⦋n⦌.toTopHomeo.symm.t2Space

private instance {n : ℕ} : ContractibleSpace (SSet.toTop.obj (Δ[n] : SSet.{0})) := by
  have : ContractibleSpace
      (Set.range fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑t.weights) :=
    MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights.contractibleSpace
      (Set.range_nonempty _)
  have := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ
    (Fin (n + 1))).toHomeomorph.contractibleSpace
  exact ⦋n⦌.toTopHomeo.contractibleSpace

/-- The realized horn inclusions have retractions. -/
private theorem exists_retraction (n : ℕ) (i : Fin (n + 2)) :
    ∃ r : SSet.toTop.obj (Δ[n + 1] : SSet.{0}) ⟶ SSet.toTop.obj (Λ[n + 1, i] : SSet.{0}),
      SSet.toTop.map Λ[n + 1, i].ι ≫ r = 𝟙 _ := by
  let p : SSet.toTop.obj (Λ[n + 1, i] : SSet.{0}) ⟶ TopCat.of PUnit :=
    TopCat.ofHom (.const _ PUnit.unit)
  have hp (W : TopCat.{0}) : HasLiftingProperty (TopCat.ι₀ (X := W)) p :=
    ⟨fun {f g} _ ↦ ⟨⟨⟨fst _ _ ≫ f, by ext; rfl, rfl⟩⟩⟩⟩
  have := SSet.HornRealization.realizedHornLifts i p hp
  have sq : CommSq (𝟙 _) (SSet.toTop.map Λ[n + 1, i].ι) p (TopCat.ofHom (.const _ PUnit.unit)) :=
    ⟨rfl⟩
  exact ⟨sq.lift, sq.fac_left⟩

private theorem IsPrincipal.fibration [ContinuousSMul G X] (hq : IsPrincipal G q) :
    Fibration (TopCat.toSSet.map q) := by
  rw [fibration_iff]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  rw [← sSetTopAdj.hasLiftingProperty_iff]
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨s, hs⟩ := hq.exists_lift b.hom
  obtain ⟨r, hr⟩ := exists_retraction n i
  obtain ⟨δ, hδ, hδ'⟩ := hq.div
  let j := SSet.toTop.map Λ[n + 1, i].ι
  have h₁ x : q (s (j x)) = q (a x) := (hs _).trans (ConcreteCategory.congr_hom sq.w x).symm
  let c x : G := δ ⟨(s (j x), a x), h₁ x⟩
  have hc : Continuous c := hδ.comp (Continuous.subtype_mk
    ((s.continuous.comp j.hom.continuous).prodMk a.hom.continuous) _)
  refine ⟨⟨⟨TopCat.ofHom ⟨fun x ↦ c (r x) • s x,
    (hc.comp r.hom.continuous).smul s.continuous⟩, ?_, ?_⟩⟩⟩
  · ext x
    change c (r (j x)) • s (j x) = a x
    rw [show r (j x) = x from ConcreteCategory.congr_hom hr x]
    exact hδ' _
  · ext x
    exact (hq.inv _ _).trans (hs x)

/-! ### The components of a simplex of the diagonal -/

/-- The `k`-th vertex `[g, x] ↦ g_k⁻¹ • x` of a point of the bar construction. -/
private def vertex {n : ℕ} (k : Fin (n + 1)) : BarLevel G X n → X :=
  Quotient.lift (fun p : Homogeneous G X n ↦ (p.1 k)⁻¹ • p.2) (by
    intro a b h
    change a ∈ MulAction.orbit G b at h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp h
    change (g * b.1 k)⁻¹ • (g • b.2) = (b.1 k)⁻¹ • b.2
    rw [mul_inv_rev, mul_smul, inv_smul_smul])

private theorem continuous_vertex [IsTopologicalGroup G] [ContinuousSMul G X] {n : ℕ}
    (k : Fin (n + 1)) : Continuous (vertex (G := G) (X := X) k) :=
  continuous_coinduced_dom.2 (((continuous_apply k).comp continuous_fst).inv.smul continuous_snd)

omit [TopologicalSpace G] in
private theorem vertex_barMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (k : Fin (m + 1))
    (y : BarLevel G X n) : vertex k (barMap G X f y) = vertex (f k) y := by
  induction y using Quotient.inductionOn
  rfl

private theorem map_vertex (hq : IsPrincipal G q) {n : ℕ} (k : Fin (n + 1))
    (y : BarLevel G X n) : q (vertex k y) = quotientAugmentation q hq.inv n y := by
  induction y using Quotient.inductionOn
  exact hq.inv _ _

private theorem vertex_injective (hq : IsPrincipal G q) {n : ℕ} {y y' : BarLevel G X n}
    (h : ∀ k, vertex k y = vertex k y') : y = y' := by
  induction y using Quotient.inductionOn with | _ p
  induction y' using Quotient.inductionOn with | _ p'
  have h' k : (p.1 k)⁻¹ • p.2 = (p'.1 k)⁻¹ • p'.2 := h k
  apply Quotient.sound
  change p ∈ MulAction.orbit G p'
  refine MulAction.mem_orbit_iff.mpr ⟨p.1 0 * (p'.1 0)⁻¹, ?_⟩
  have h₂ : (p.1 0 * (p'.1 0)⁻¹) • p'.2 = p.2 := by rw [mul_smul, ← h' 0, smul_inv_smul]
  refine Prod.ext (funext fun k ↦ ?_) h₂
  change p.1 0 * (p'.1 0)⁻¹ * p'.1 k = p.1 k
  have h₃ := h' k
  rw [← h₂, ← mul_smul] at h₃
  have h₄ : (p'.1 k * ((p.1 k)⁻¹ * (p.1 0 * (p'.1 0)⁻¹))) • p'.2 = p'.2 := by
    rw [mul_smul, h₃, smul_inv_smul]
  rw [eq_inv_of_mul_eq_one_left (hq.free _ _ h₄)]
  group

variable [IsTopologicalGroup G] [ContinuousSMul G X]

variable (G X) in
/-- The `k`-th component of an `n`-simplex of the diagonal, a singular simplex of `X`. -/
private def component {n : ℕ} (k : Fin (n + 1)) (z : (diagonalSingular G X) _⦋n⦌) :
    (TopCat.toSSet.obj X) _⦋n⦌ :=
  (TopCat.toSSet.map (X := TopCat.of (BarLevel G X n))
    (TopCat.ofHom ⟨vertex k, continuous_vertex k⟩)).app (op ⦋n⦌) z

private theorem component_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (k : Fin (m + 1))
    (z : (diagonalSingular G X) _⦋n⦌) :
    component G X k ((diagonalSingular G X).map θ.op z) =
      (TopCat.toSSet.obj X).map θ.op (component G X (θ.toOrderHom k) z) := by
  apply (X.toSSetObjEquiv _).injective
  ext p
  exact vertex_barMap _ k _

private theorem component_injective (hq : IsPrincipal G q) {n : ℕ}
    {z z' : (diagonalSingular G X) _⦋n⦌} (h : ∀ k, component G X k z = component G X k z') :
    z = z' := by
  apply ((TopCat.of (BarLevel G X n)).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p
  exact vertex_injective hq fun k ↦ congrArg (fun σ ↦ X.toSSetObjEquiv (op ⦋n⦌) σ p) (h k)

private theorem map_component (hq : IsPrincipal G q) {n : ℕ} (k : Fin (n + 1))
    (z : (diagonalSingular G X) _⦋n⦌) :
    (TopCat.toSSet.map q).app _ (component G X k z) =
      (diagonalAugmentation q hq.inv).app _ z := by
  apply (Y.toSSetObjEquiv _).injective
  ext p
  exact map_vertex hq k _

/-- Simplices of `X` over one simplex of `Y` are the components of a simplex of the diagonal. -/
private theorem exists_component (hq : IsPrincipal G q) {n : ℕ}
    (τ : Fin (n + 1) → (TopCat.toSSet.obj X) _⦋n⦌) (b : (TopCat.toSSet.obj Y) _⦋n⦌)
    (h : ∀ k, (TopCat.toSSet.map q).app _ (τ k) = b) :
    ∃ z : (diagonalSingular G X) _⦋n⦌, ∀ k, component G X k z = τ k := by
  obtain ⟨δ, hδ, hδ'⟩ := hq.div
  let t k := X.toSSetObjEquiv (op ⦋n⦌) (τ k)
  have ht k p : q (t k p) = q (t 0 p) :=
    congrArg (fun σ ↦ Y.toSSetObjEquiv (op ⦋n⦌) σ p) ((h k).trans (h 0).symm)
  let c : C(_, BarLevel G X n) :=
    ⟨fun p ↦ Quotient.mk'' (fun k ↦ δ ⟨(t k p, t 0 p), ht k p⟩, t 0 p),
      continuous_quot_mk.comp ((continuous_pi fun k ↦ hδ.comp
        (((t k).continuous.prodMk (t 0).continuous).subtype_mk _)).prodMk (t 0).continuous)⟩
  refine ⟨((TopCat.of (BarLevel G X n)).toSSetObjEquiv (op ⦋n⦌)).symm c, fun k ↦ ?_⟩
  apply (X.toSSetObjEquiv _).injective
  ext p
  change (δ ⟨(t k p, t 0 p), ht k p⟩)⁻¹ • t 0 p = t k p
  rw [inv_smul_eq_iff]
  exact (hδ' ⟨(t k p, t 0 p), ht k p⟩).symm

/-- The augmentation of the diagonal is a trivial Kan fibration. -/
private theorem boundary_lifting (hq : IsPrincipal G q) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{0} n).ι (diagonalAugmentation q hq.inv) := by
  have := hq.fibration
  refine ⟨fun {t b} sq ↦ ?_⟩
  suffices ∃ z : (diagonalSingular G X) _⦋n⦌, (SSet.boundary n).ι ≫ SSet.yonedaEquiv.symm z = t ∧
      (diagonalAugmentation q hq.inv).app _ z = SSet.yonedaEquiv b by
    obtain ⟨z, hz, hzb⟩ := this
    exact ⟨⟨⟨SSet.yonedaEquiv.symm z, hz, by
      rw [SSet.yonedaEquiv_symm_comp, hzb, Equiv.symm_apply_apply]⟩⟩⟩
  cases n with
  | zero =>
    let b' := Y.toSSetObjEquiv (op ⦋0⦌) (SSet.yonedaEquiv b)
    obtain ⟨U, -, hv, s, -, hs⟩ := hq.loc (b' default)
    let σ : (TopCat.toSSet.obj X) _⦋0⦌ := (X.toSSetObjEquiv _).symm (.const _ (s ⟨_, hv⟩))
    have hσ : (TopCat.toSSet.map q).app _ σ = SSet.yonedaEquiv b := by
      apply (Y.toSSetObjEquiv _).injective
      ext p
      refine (hs ⟨_, hv⟩).trans (congrArg b' (Subsingleton.elim _ _))
    obtain ⟨z, hz⟩ := exists_component hq (fun _ ↦ σ) _ fun _ ↦ hσ
    exact ⟨z, SSet.boundary.hom_ext₀, by rw [← map_component hq 0, hz, hσ]⟩
  | succ m =>
    let f (i : Fin (m + 2)) : (diagonalSingular G X) _⦋m⦌ :=
      SSet.yonedaEquiv (SSet.boundary.ι i ≫ t)
    have hfb i : (diagonalAugmentation q hq.inv).app _ (f i) =
        (TopCat.toSSet.obj Y).δ i (SSet.yonedaEquiv b) := by
      have h := congrArg (fun g ↦ SSet.yonedaEquiv (SSet.boundary.ι i ≫ g)) sq.w
      rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
      exact h
    -- the face `i` of the component over the vertex `j`
    have hk (i j : Fin (m + 2)) (hij : i ≠ j) : ∃ k, i.succAbove k = j :=
      Fin.exists_succAbove_eq hij.symm
    choose k hk using hk
    have key (j : Fin (m + 2)) : ∃ τ : (TopCat.toSSet.obj X) _⦋m + 1⦌,
        (∀ i (hij : i ≠ j), (TopCat.toSSet.obj X).δ i τ = component G X (k i j hij) (f i)) ∧
          (TopCat.toSSet.map q).app _ τ = SSet.yonedaEquiv b := by
      let a i (hij : i ≠ j) : Δ[m] ⟶ TopCat.toSSet.obj X :=
        SSet.yonedaEquiv.symm (component G X (k i j hij) (f i))
      have ha : SSet.horn.IsCompatible a := by
        cases m with
        | zero => trivial
        | succ m =>
          rw [SSet.horn.isCompatible_iff]
          intro i i' hi hi' hii'
          obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hii')
          obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hii')
          have hvu : v ≤ u := Fin.castSucc_lt_succ_iff.mp hii'
          obtain ⟨l, hl⟩ : ∃ l, v.castSucc.succAbove (u.succAbove l) = j := by
            have h₁ : u ≠ k _ _ hi := by
              rintro h
              have h₂ := hk _ _ hi
              rw [← h, Fin.succAbove_castSucc_of_le _ _ hvu] at h₂
              exact hi' h₂
            obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h₁.symm
            exact ⟨l, by rw [hl, hk]⟩
          have hδ : SimplexCategory.δ u ≫ SimplexCategory.δ v.castSucc =
              SimplexCategory.δ v ≫ SimplexCategory.δ u.succ :=
            (SimplexCategory.δ_comp_δ hvu).symm
          have hl' : u.succ.succAbove (v.succAbove l) = j := by
            rw [← hl]
            exact congrArg (fun θ ↦ θ.toOrderHom l) hδ.symm
          have hk₁ : u.succAbove l = k _ _ hi :=
            Fin.succAbove_right_injective (hl.trans (hk _ _ hi).symm)
          have hk₂ : v.succAbove l = k _ _ hi' :=
            Fin.succAbove_right_injective (hl'.trans (hk _ _ hi').symm)
          simp only [Fin.pred_succ, Fin.castPred_castSucc, a,
            SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
          rw [← hk₁, ← hk₂]
          refine congrArg _ (((component_map (SimplexCategory.δ u) l _).symm.trans ?_).trans
            (component_map (SimplexCategory.δ v) l _))
          refine congrArg (component G X l) ?_
          change (diagonalSingular G X).δ u _ = (diagonalSingular G X).δ v _
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
          refine congrArg _ ?_
          rw [← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ t) ?_
          rw [← cancel_mono (SSet.boundary _).ι]
          simp only [Category.assoc, SSet.boundary.ι_ι]
          exact (SSet.stdSimplex.δ_comp_δ hvu).symm
      obtain ⟨φ, hφ, hφb⟩ := ha.exists_lift (TopCat.toSSet.map q) b fun i hi ↦ by
        rw [SSet.yonedaEquiv_symm_comp, map_component hq, hfb,
          ← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      refine ⟨SSet.yonedaEquiv φ, fun i hij ↦ ?_, ?_⟩
      · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ i hij, Equiv.apply_symm_apply]
      · rw [← SSet.yonedaEquiv_comp, hφb]
    choose τ hτ hτb using key
    obtain ⟨z, hz⟩ := exists_component hq τ _ hτb
    refine ⟨z, SSet.boundary.hom_ext fun i ↦ SSet.yonedaEquiv.injective ?_, ?_⟩
    · rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      refine component_injective hq fun l ↦ ?_
      refine (component_map (SimplexCategory.δ i) l z).trans ?_
      rw [hz]
      have hne : i ≠ i.succAbove l := (Fin.succAbove_ne i l).symm
      refine (hτ (i.succAbove l) i hne).trans ?_
      rw [Fin.succAbove_right_injective (hk i _ hne)]
    · rw [← map_component hq 0, hz, hτb]

/-- The map `A ⊗ ∂Δ[1] ⟶ T` which is `f` over the vertex `0` and `g` over the vertex `1`. -/
private def endsMap {A T : SSet.{0}} (f g : A ⟶ T) : A ⊗ (SSet.boundary.{0} 1 : SSet.{0}) ⟶ T where
  app n := ↾fun x ↦ if SSet.stdSimplex.asOrderHom x.2.1 0 = 0 then f.app n x.1 else g.app n x.1
  naturality n m θ := by
    ext x
    have h : SSet.stdSimplex.asOrderHom ((A ⊗ (SSet.boundary.{0} 1 : SSet.{0})).map θ x).2.1 0 =
        SSet.stdSimplex.asOrderHom x.2.1 0 := by
      have hx : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x.2.1) := x.2.2
      change SSet.stdSimplex.asOrderHom x.2.1 (θ.unop.toOrderHom 0) = _
      by_contra h'
      refine hx fun i ↦ ?_
      by_cases hi : SSet.stdSimplex.asOrderHom x.2.1 0 = i
      · exact ⟨_, hi⟩
      · exact ⟨θ.unop.toOrderHom 0, by omega⟩
    refine (congrArg (fun i : Fin 2 ↦ if i = 0 then f.app m (A.map θ x.1)
      else g.app m (A.map θ x.1)) h).trans ?_
    change _ = T.map θ (if _ = _ then _ else _)
    split_ifs
    · exact ConcreteCategory.congr_hom (f.naturality θ) x.1
    · exact ConcreteCategory.congr_hom (g.naturality θ) x.1

private theorem quasiIso_of_monomorphisms_rlp {A B : SSet.{0}} (p : A ⟶ B)
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p) (R : AddCommGrpCat.{0}) :
    QuasiIso (SSet.chainComplexMap p R) := by
  have h₀ := hp (⊥ : B.Subcomplex).ι (inferInstanceAs (Mono _))
  have sq₀ : CommSq (SSet.Subcomplex.isInitialBot.to A) (⊥ : B.Subcomplex).ι p (𝟙 B) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := sq₀.lift
  have hs : s ≫ p = 𝟙 B := sq₀.fac_right
  have hm : Mono (A ◁ (SSet.boundary.{0} 1).ι) := by
    have this (n : SimplexCategoryᵒᵖ) : Mono ((A ◁ (SSet.boundary.{0} 1).ι).app n) := by
      refine (mono_iff_injective _).2 fun (x : A.obj n × (SSet.boundary.{0} 1 : SSet.{0}).obj n)
        (y : A.obj n × (SSet.boundary.{0} 1 : SSet.{0}).obj n) h ↦ ?_
      have h' : (x.1, x.2.1) = (y.1, y.2.1) := h
      exact Prod.ext (Prod.ext_iff.mp h').1 (Subtype.ext (Prod.ext_iff.mp h').2)
    exact NatTrans.mono_of_mono_app _
  have h₁ := hp _ hm
  have sq₁ : CommSq (endsMap (𝟙 A) (p ≫ s)) (A ◁ (SSet.boundary.{0} 1).ι) p (fst A Δ[1] ≫ p) := by
    refine ⟨?_⟩
    ext n x
    change p.app n (if _ = _ then _ else _) = p.app n x.1
    split_ifs
    · rfl
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hs n) (p.app n x.1)
  let H := sq₁.lift
  have hH := sq₁.fac_left
  have e₀ : SSet.ι₀ ≫ H = 𝟙 A := by
    ext n x
    let y : (SSet.boundary.{0} 1 : SSet.{0}).obj n := ⟨(SSet.ι₀.app n x).2,
      fun h : Function.Surjective _ ↦ (h 1).elim fun _ hk ↦ zero_ne_one (α := Fin 2) hk⟩
    exact congrArg (fun φ : A ⊗ (SSet.boundary.{0} 1 : SSet.{0}) ⟶ A ↦ φ.app n (x, y)) hH
  have e₁ : SSet.ι₁ ≫ H = p ≫ s := by
    ext n x
    let y : (SSet.boundary.{0} 1 : SSet.{0}).obj n := ⟨(SSet.ι₁.app n x).2,
      fun h : Function.Surjective _ ↦ (h 0).elim fun _ hk ↦ one_ne_zero (α := Fin 2) hk⟩
    exact congrArg (fun φ : A ⊗ (SSet.boundary.{0} 1 : SSet.{0}) ⟶ A ↦ φ.app n (x, y)) hH
  let h : SSet.Homotopy (𝟙 A) (p ≫ s) := {
    h := H
    h₀ := e₀
    h₁ := e₁
    rel := by
      ext n x
      exact x.1.2.elim }
  let F := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R
  let e : HomotopyEquiv (F.obj A) (F.obj B) :=
    { hom := F.map p
      inv := F.map s
      homotopyHomInvId := (Homotopy.ofEq (F.map_comp p s).symm).trans
        ((h.chainComplexMap R).symm.trans (.ofEq (F.map_id A)))
      homotopyInvHomId := .ofEq (by rw [← F.map_comp, hs, F.map_id]) }
  exact e.quasiIso_hom

private theorem quasiIso_counit (Y : TopCat.{0}) (R : AddCommGrpCat.{0}) :
    QuasiIso (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{0}).obj R).map
      (sSetTopAdj.counit.app Y)) := by
  let F := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R
  have h : F.map (sSetTopAdj.unit.app (TopCat.toSSet.obj Y)) ≫
      F.map (TopCat.toSSet.map (sSetTopAdj.counit.app Y)) = 𝟙 _ := by
    rw [← F.map_comp, sSetTopAdj.right_triangle_components]
    exact F.map_id _
  have h₁ : QuasiIso (F.map (sSetTopAdj.unit.app (TopCat.toSSet.obj Y))) :=
    SSet.quasiIso_realizationComparison R _
  have h₂ : QuasiIso (F.map (sSetTopAdj.unit.app (TopCat.toSSet.obj Y)) ≫
      F.map (TopCat.toSSet.map (sSetTopAdj.counit.app Y))) := by
    rw [h]
    infer_instance
  exact quasiIso_of_comp_left (F.map (sSetTopAdj.unit.app (TopCat.toSSet.obj Y)))
    (F.map (TopCat.toSSet.map (sSetTopAdj.counit.app Y)))

private theorem quasiIso_toTop_map {A B : SSet.{0}} (p : A ⟶ B) (R : AddCommGrpCat.{0})
    (hp : QuasiIso (SSet.chainComplexMap p R)) :
    QuasiIso (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{0}).obj R).map
      (SSet.toTop.map p)) := by
  let F := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R
  have h : F.map (sSetTopAdj.unit.app A) ≫ F.map (TopCat.toSSet.map (SSet.toTop.map p)) =
      F.map p ≫ F.map (sSetTopAdj.unit.app B) := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg _ (sSetTopAdj.unit.naturality p).symm
  have h₁ : QuasiIso (F.map (sSetTopAdj.unit.app A)) := SSet.quasiIso_realizationComparison R _
  have h₂ : QuasiIso (F.map (sSetTopAdj.unit.app B)) := SSet.quasiIso_realizationComparison R _
  have hp' : QuasiIso (F.map p) := hp
  have h₃ : QuasiIso (F.map (sSetTopAdj.unit.app A) ≫
      F.map (TopCat.toSSet.map (SSet.toTop.map p))) := by
    rw [h]
    infer_instance
  exact quasiIso_of_comp_left (F.map (sSetTopAdj.unit.app A))
    (F.map (TopCat.toSSet.map (SSet.toTop.map p)))

/-- The Borel model of a principal action has the singular homology of the base. -/
private theorem quasiIso_borelToQuotient (hq : IsPrincipal G q) (R : AddCommGrpCat.{0}) :
    QuasiIso (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{0}).obj R).map
      (borelToQuotient q hq.inv)) := by
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp (diagonalAugmentation q hq.inv) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact boundary_lifting hq n
  have h₁ := quasiIso_toTop_map _ R (quasiIso_of_monomorphisms_rlp _ h R)
  have h₂ := quasiIso_counit Y R
  rw [borelToQuotient, Functor.map_comp]
  infer_instance

end ComplexTorusBorelComparison.BorelHomology

/-! ### The presheaf complex of rational singular cochains

On a space with a basis of contractible open sets it is locally a resolution of the constant
presheaf `ℚ`. On every space it computes the global sections of each complex of flasque sheaves to
which it is locally quasi-isomorphic, by small simplices and Zorn's lemma. -/

namespace ComplexTorusBorelComparison.CochainModel
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

/-- Presheaves of rational vector spaces. -/
private abbrev Psh (Z : TopCat.{0}) := TopCat.Presheaf (ModuleCat.{0} ℚ) Z

/-- `C` is locally a resolution of the constant presheaf `ℚ`. -/
private structure IsLocalResolution {Z : TopCat.{0}} (C : CochainComplex (Psh Z) ℕ)
    (ε : (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ C.X 0) : Prop where
  zero : ε ≫ C.d 0 1 = 0
  inj : ∀ (U : Opens Z), (U : Set Z).Nonempty → Function.Injective (ε.app (op U))
  exact_zero : ∀ (U : Opens Z) (s : (C.X 0).obj (op U)), (C.d 0 1).app (op U) s = 0 →
    ∀ x ∈ U, ∃ (V : Opens Z) (i : V ⟶ U), x ∈ V ∧
      ∃ c : ℚ, (C.X 0).map i.op s = ε.app (op V) c
  exact_succ : ∀ (q : ℕ) (U : Opens Z) (s : (C.X (q + 1)).obj (op U)),
    (C.d (q + 1) (q + 2)).app (op U) s = 0 →
    ∀ x ∈ U, ∃ (V : Opens Z) (i : V ⟶ U), x ∈ V ∧
      ∃ t : (C.X q).obj (op V), (C.d q (q + 1)).app (op V) t = (C.X (q + 1)).map i.op s

/-- `φ` is locally a quasi-isomorphism, elementwise. -/
private structure IsLocalQuasiIso {Z : TopCat.{0}} {C J : CochainComplex (Psh Z) ℕ} (φ : C ⟶ J) :
    Prop where
  inj : ∀ (n : ℕ) (U : Opens Z) (c : (C.X n).obj (op U)), (C.d n (n + 1)).app (op U) c = 0 →
    (∃ (m : ℕ) (j : (J.X m).obj (op U)), (J.d m n).app (op U) j = (φ.f n).app (op U) c) →
    ∀ x ∈ U, ∃ (V : Opens Z) (i : V ⟶ U), x ∈ V ∧
      ∃ (m : ℕ) (b : (C.X m).obj (op V)), (C.d m n).app (op V) b = (C.X n).map i.op c
  surj : ∀ (n : ℕ) (U : Opens Z) (j : (J.X n).obj (op U)), (J.d n (n + 1)).app (op U) j = 0 →
    ∀ x ∈ U, ∃ (V : Opens Z) (i : V ⟶ U), x ∈ V ∧
      ∃ c : (C.X n).obj (op V), (C.d n (n + 1)).app (op V) c = 0 ∧
        ∃ (m : ℕ) (k : (J.X m).obj (op V)),
          (J.d m n).app (op V) k = (φ.f n).app (op V) c - (J.X n).map i.op j

/-- Global comparison with every complex of flasque sheaves. -/
private def IsGlobal {Z : TopCat.{0}} (C : CochainComplex (Psh Z) ℕ) : Prop :=
  ∀ (J : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℚ) Z) ℕ),
    (∀ (q : ℕ) (U V : Opens Z) (i : V ⟶ U), Function.Surjective ((J.X q).obj.map i.op)) →
    ∀ φ : C ⟶ ((TopCat.Sheaf.forget (ModuleCat.{0} ℚ) Z).mapHomologicalComplex _).obj J,
      IsLocalQuasiIso φ →
      QuasiIso ((((evaluation (Opens Z)ᵒᵖ (ModuleCat.{0} ℚ)).obj
        (op (⊤ : Opens Z))).mapHomologicalComplex (ComplexShape.up ℕ)).map φ)

/-- Direct image of presheaves is additive. -/
private instance pushforward_additive {Z Y : TopCat.{0}} (g : Z ⟶ Y) :
    (TopCat.Presheaf.pushforward (ModuleCat.{0} ℚ) g).Additive where
  map_add := rfl

end ComplexTorusBorelComparison.CochainModel

namespace ComplexTorusBorelComparison.SingularCochains

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Simplicial
open ComplexTorusBorelComparison.CochainModel

/-! ### Rational cochains of a simplicial set, as functions on simplices -/

/-- The simplicial coboundary of a rational function on `q`-simplices. -/
private def cobdry (K : SSet.{0}) (q : ℕ) : (K _⦋q⦌ → ℚ) →ₗ[ℚ] (K _⦋q + 1⦌ → ℚ) where
  toFun f x := ∑ i : Fin (q + 2), (-1 : ℚ) ^ i.val * f (K.δ i x)
  map_add' f g := by
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private abbrev intChains (K : SSet.{0}) : ChainComplex AddCommGrpCat.{0} ℕ :=
  K.chainComplex (AddCommGrpCat.of ℤ)

private abbrev Rat' : AddCommGrpCat.{0} := AddCommGrpCat.of ℚ

/-- A rational function on simplices, as a homomorphism on integral chains. -/
private def toHom {K : SSet.{0}} {q : ℕ} (f : K _⦋q⦌ → ℚ) : (intChains K).X q ⟶ Rat' :=
  Sigma.desc fun x ↦ AddCommGrpCat.ofHom (zmultiplesHom ℚ (f x))

private lemma ι_toHom {K : SSet.{0}} {q : ℕ} (f : K _⦋q⦌ → ℚ) (x : K _⦋q⦌) :
    K.ιChainComplex x ≫ toHom f = AddCommGrpCat.ofHom (zmultiplesHom ℚ (f x)) :=
  Sigma.ι_comp_desc _ _

/-- The values of a homomorphism on integral chains at the simplices. -/
private def ofHom' {K : SSet.{0}} {q : ℕ} (φ : (intChains K).X q ⟶ Rat') : K _⦋q⦌ → ℚ :=
  fun x ↦ (K.ιChainComplex x ≫ φ : AddCommGrpCat.of ℤ ⟶ Rat').hom (1 : ℤ)

private lemma ofHom'_toHom {K : SSet.{0}} {q : ℕ} (f : K _⦋q⦌ → ℚ) : ofHom' (toHom f) = f := by
  funext x
  rw [ofHom', ι_toHom]
  simp

private lemma toHom_ofHom' {K : SSet.{0}} {q : ℕ} (φ : (intChains K).X q ⟶ Rat') :
    toHom (ofHom' φ) = φ := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [ι_toHom]
  ext
  simp [ofHom']

private lemma toHom_injective {K : SSet.{0}} {q : ℕ} :
    Function.Injective (toHom : (K _⦋q⦌ → ℚ) → _) :=
  Function.LeftInverse.injective ofHom'_toHom

private lemma toHom_cobdry {K : SSet.{0}} {q : ℕ} (f : K _⦋q⦌ → ℚ) :
    toHom (cobdry K q f) = (intChains K).d (q + 1) q ≫ toHom f := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [ι_toHom, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
  have h : (∑ i : Fin (q + 2), ((-1) ^ i.val • K.ιChainComplex (K.δ i x)) ≫ toHom f) =
      AddCommGrpCat.ofHom
        (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • zmultiplesHom ℚ (f (K.δ i x))) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      (map_sum (AddCommGrpCat.homAddEquiv (M := AddCommGrpCat.of ℤ) (N := Rat')).symm _ _).symm
    rw [Preadditive.zsmul_comp, ι_toHom]
    rfl
  rw [h]
  ext
  simp [cobdry]

private lemma toHom_comp {K L : SSet.{0}} (g : K ⟶ L) {q : ℕ} (f : L _⦋q⦌ → ℚ) :
    toHom (fun x ↦ f (g.app _ x)) =
      (SSet.chainComplexMap g (AddCommGrpCat.of ℤ)).f q ≫ toHom f := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [ι_toHom, SSet.ι_chainComplexMap_f_assoc, ι_toHom]

private lemma toHom_zero {K : SSet.{0}} {q : ℕ} : toHom (0 : K _⦋q⦌ → ℚ) = 0 := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [ι_toHom]
  ext
  simp

private lemma cobdry_cobdry (K : SSet.{0}) (q : ℕ) (f : K _⦋q⦌ → ℚ) :
    cobdry K (q + 1) (cobdry K q f) = 0 := by
  apply toHom_injective
  rw [toHom_cobdry, toHom_cobdry, HomologicalComplex.d_comp_d_assoc, zero_comp, toHom_zero]

private lemma cobdry_comp {K L : SSet.{0}} (g : K ⟶ L) {q : ℕ} (f : L _⦋q⦌ → ℚ) :
    cobdry K q (fun x ↦ f (g.app _ x)) = fun x ↦ cobdry L q f (g.app _ x) := by
  funext x
  simp only [cobdry, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SSet.δ_naturality_apply]

/-- **Relative acyclicity.** If the chains of a subcomplex `L` of `K` compute the homology of
`K`, a cocycle vanishing on `L` is the coboundary of a cochain vanishing on `L`. -/
private lemma exists_relative_primitive {K : SSet.{0}} (L : K.Subcomplex)
    (hL : QuasiIso (SSet.chainComplexMap L.ι (AddCommGrpCat.of ℤ))) {q : ℕ}
    (f : K _⦋q + 1⦌ → ℚ) (hf : cobdry K (q + 1) f = 0) (hfL : ∀ x ∈ L.obj _, f x = 0) :
    ∃ e : K _⦋q⦌ → ℚ, cobdry K q e = f ∧ ∀ x ∈ L.obj _, e x = 0 := by
  let m := SSet.chainComplexMap L.ι (AddCommGrpCat.of ℤ)
  have : ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of ℤ)).PreservesMonomorphisms := by
    constructor
    intro _ _ f _
    dsimp [SSet.chainComplexFunctor]
    infer_instance
  have hmono : Mono m := Functor.map_mono _ L.ι
  let S : ShortComplex (ChainComplex AddCommGrpCat.{0} ℕ) :=
    ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel m }
  have hac : (cokernel m).Acyclic := hS.acyclic_X₃ hL
  have key (r : ℕ) (φ : (intChains K).X r ⟶ Rat') (h : m.f r ≫ φ = 0) :
      ∃ ψ : (cokernel m).X r ⟶ Rat', (cokernel.π m).f r ≫ ψ = φ := by
    have hr : (S.map (HomologicalComplex.eval _ _ r)).ShortExact :=
      hS.map_of_exact (HomologicalComplex.eval _ _ r)
    have : Epi (S.map (HomologicalComplex.eval _ _ r)).g := hr.epi_g
    exact ⟨hr.exact.desc φ h, hr.exact.g_desc φ h⟩
  have hfL' : m.f (q + 1) ≫ toHom f = 0 := by
    rw [← toHom_comp, ← toHom_zero]
    exact congrArg toHom (funext fun x ↦ hfL _ x.2)
  obtain ⟨ψ, hψ⟩ := key _ _ hfL'
  have : Epi ((cokernel.π m).f (q + 2)) := inferInstance
  have hψd : (cokernel m).d (q + 2) (q + 1) ≫ ψ = 0 := by
    rw [← cancel_epi ((cokernel.π m).f (q + 2)), HomologicalComplex.Hom.comm_assoc, hψ,
      ← toHom_cobdry, hf, toHom_zero, comp_zero]
  have hex : ((cokernel m).sc' (q + 2) (q + 1) q).Exact :=
    ((cokernel m).exactAt_iff' _ _ _ (by simp) (by simp)).mp (hac (q + 1))
  have : CategoryTheory.Injective Rat' := AddCommGrpCat.injective_of_divisible ℚ
  let e := hex.descToInjective ψ hψd
  have he : (cokernel m).d (q + 1) q ≫ e = ψ := hex.comp_descToInjective ψ hψd
  refine ⟨ofHom' ((cokernel.π m).f q ≫ e), ?_, fun x hx ↦ ?_⟩
  · apply toHom_injective
    rw [toHom_cobdry, toHom_ofHom', ← HomologicalComplex.Hom.comm_assoc, he, hψ]
  · have h1 : m.f q ≫ (cokernel.π m).f q = 0 := by
      rw [← HomologicalComplex.comp_f, cokernel.condition, HomologicalComplex.zero_f]
    have h2 := toHom_comp L.ι (ofHom' ((cokernel.π m).f q ≫ e))
    rw [toHom_ofHom'] at h2
    change _ = m.f q ≫ _ at h2
    rw [reassoc_of% h1, zero_comp, ← toHom_zero] at h2
    exact congrFun (toHom_injective h2) ⟨x, hx⟩

/-! ### The presheaf complex of singular cochains -/

private def cochX (q : ℕ) : SSet.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ where
  obj K := ModuleCat.of ℚ (K.unop _⦋q⦌ → ℚ)
  map g := ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (g.unop.app (op ⦋q⦌)))
  map_id _ := rfl
  map_comp _ _ := rfl

private def cochD (q : ℕ) : cochX q ⟶ cochX (q + 1) where
  app K := ModuleCat.ofHom (cobdry K.unop q)
  naturality K L g := by
    ext f
    exact cobdry_comp g.unop f

private def coch : CochainComplex (SSet.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ) ℕ :=
  CochainComplex.of cochX cochD fun q ↦ by
    ext K f
    exact cobdry_cobdry K.unop q f

private def opensSing (Z : TopCat.{0}) : Opens Z ⥤ SSet.{0} where
  obj U := (AlgebraicTopology.subordinateSet (U : Set Z)).toSSet
  map i := SSet.Subcomplex.homOfLE (AlgebraicTopology.subordinateSet_mono (leOfHom i))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf complex sending an open `U` to the rational singular cochains of `U`. -/
private def singularCochains (Z : TopCat.{0}) : CochainComplex (Psh Z) ℕ :=
  (((Functor.whiskeringLeft _ _ (ModuleCat.{0} ℚ)).obj
    (opensSing Z).op).mapHomologicalComplex _).obj coch

/-- The singular simplices in degree `q` with image in `U`. -/
private abbrev Simp {Z : TopCat.{0}} (U : Opens Z) (q : ℕ) : Type :=
  ((opensSing Z).obj U) _⦋q⦌

private lemma singularCochains_d {Z : TopCat.{0}} (q : ℕ) (U : Opens Z) (f : Simp U q → ℚ) :
    ((singularCochains Z).d q (q + 1)).app (op U) f = cobdry ((opensSing Z).obj U) q f := by
  have h : coch.d q (q + 1) = cochD q := CochainComplex.of_d _ _ _
  change (coch.d q (q + 1)).app (op ((opensSing Z).obj U)) f = _
  rw [h]
  rfl

private lemma singularCochains_d_of_ne {Z : TopCat.{0}} {p q : ℕ} (h : p + 1 ≠ q) (U : Opens Z)
    (f : ((singularCochains Z).X p).obj (op U)) :
    ((singularCochains Z).d p q).app (op U) f = 0 := by
  rw [HomologicalComplex.shape _ _ _ h]
  rfl

private def singularUnit (Z : TopCat.{0}) :
    (Functor.const _).obj (ModuleCat.of ℚ ℚ) ⟶ (singularCochains Z).X 0 where
  app U := ModuleCat.ofHom (LinearMap.pi fun _ : Simp U.unop 0 ↦ LinearMap.id)
  naturality _ _ _ := rfl

private def singPull {Z Y : TopCat.{0}} (g : Z ⟶ Y) (U : Opens Y) :
    (opensSing Z).obj ((Opens.map g).obj U) ⟶ (opensSing Y).obj U :=
  SSet.Subcomplex.lift ((AlgebraicTopology.subordinateSet _).ι ≫ TopCat.toSSet.map g) (by
    rw [← SSet.Subcomplex.image_eq_range]
    exact AlgebraicTopology.subordinateSet_image_le g fun _ hx ↦ hx)

private def singularPull {Z Y : TopCat.{0}} (g : Z ⟶ Y) :
    singularCochains Y ⟶ ((TopCat.Presheaf.pushforward (ModuleCat.{0} ℚ) g).mapHomologicalComplex
      _).obj (singularCochains Z) where
  f q :=
    { app := fun U ↦ (cochX q).map (singPull g U.unop).op
      naturality := fun _ _ _ ↦ rfl }
  comm' p q h := by
    obtain rfl : p + 1 = q := h
    apply NatTrans.ext
    funext U
    ext f
    change ((singularCochains Z).d p (p + 1)).app (op ((Opens.map g).obj U.unop)) _ = _
    exact ((singularCochains_d p _ _).trans (cobdry_comp (singPull g U.unop) f)).trans
      (congrArg ((cochX (p + 1)).map (singPull g U.unop).op) (singularCochains_d p U.unop f).symm)

private theorem singularPull_unit {Z Y : TopCat.{0}} (g : Z ⟶ Y) (U : Opens Y) (c : ℚ) :
    ((singularPull g).f 0).app (op U) ((singularUnit Y).app (op U) c) =
      (singularUnit Z).app (op ((Opens.map g).obj U)) c :=
  rfl

/-! ### Local exactness -/

private lemma alt_sum (m : ℕ) : ∑ i : Fin (m + 1), (-1 : ℚ) ^ i.val = if Even m then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℚ) ^ i), neg_one_geom_sum]
  by_cases h : Even m
  · simp [h, Nat.even_add_one]
  · simp [h, Nat.even_add_one]

private lemma cobdry_const (K : SSet.{0}) (q : ℕ) (c : ℚ) :
    cobdry K q (fun _ ↦ c) = fun _ ↦ (if Even (q + 1) then 1 else 0) * c := by
  funext x
  change ∑ i : Fin (q + 1 + 1), (-1 : ℚ) ^ i.val * c = _
  rw [← Finset.sum_mul, alt_sum]

/-- On a contractible space the identity is chain homotopic to a constant map. -/
private lemma contractible_homotopy (X : TopCat.{0}) [ContractibleSpace X] :
    ∃ y : X, Nonempty (Homotopy (𝟙 (intChains (TopCat.toSSet.obj X)))
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X y)))
        (AddCommGrpCat.of ℤ))) := by
  obtain ⟨y, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  have h := TopCat.Homotopy.singularChainComplexFunctorObjMap
    (f := 𝟙 X) (g := TopCat.ofHom (ContinuousMap.const X y)) H (AddCommGrpCat.of ℤ)
  rw [CategoryTheory.Functor.map_id] at h
  exact ⟨y, ⟨h⟩⟩

private lemma const_app (X : TopCat.{0}) (y : X) (m : ℕ) (x x' : (TopCat.toSSet.obj X) _⦋m⦌) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X y))).app _ x =
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X y))).app _ x' := by
  apply (X.toSSetObjEquiv _).injective
  ext t
  rfl

private lemma contractible_zero (X : TopCat.{0}) [ContractibleSpace X]
    (f : (TopCat.toSSet.obj X) _⦋0⦌ → ℚ) (hf : cobdry _ 0 f = 0) (x x' : _) : f x = f x' := by
  obtain ⟨y, ⟨H⟩⟩ := contractible_homotopy X
  have h := H.comm 0
  have h0 : H.hom 0 1 ≫ (intChains (TopCat.toSSet.obj X)).d 1 0 ≫ toHom f = 0 := by
    rw [← toHom_cobdry, hf, toHom_zero, comp_zero]
  have h1 := congrArg (· ≫ toHom f) h
  simp only [HomologicalComplex.id_f, Category.id_comp, Preadditive.add_comp, Category.assoc,
    Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add, h0,
    ← toHom_comp] at h1
  have h2 := toHom_injective h1
  rw [h2]
  exact congrArg f (const_app X y 0 x x')

private lemma contractible_succ (X : TopCat.{0}) [ContractibleSpace X] (q : ℕ)
    (f : (TopCat.toSSet.obj X) _⦋q + 1⦌ → ℚ) (hf : cobdry _ (q + 1) f = 0) :
    ∃ e, cobdry _ q e = f := by
  obtain ⟨y, ⟨H⟩⟩ := contractible_homotopy X
  have h := H.comm (q + 1)
  have h0 : H.hom (q + 1) (q + 2) ≫ (intChains (TopCat.toSSet.obj X)).d (q + 2) (q + 1) ≫
      toHom f = 0 := by
    rw [← toHom_cobdry, hf, toHom_zero, comp_zero]
  have h1 := congrArg (· ≫ toHom f) h
  simp only [HomologicalComplex.id_f, Category.id_comp, Preadditive.add_comp, Category.assoc,
    Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, h0, add_zero,
    ← toHom_comp] at h1
  let e₀ := ofHom' (H.hom q (q + 1) ≫ toHom f)
  let k := (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X y)))
  have h2 : f = cobdry _ q e₀ + fun x ↦ f (k.app _ x) := by
    funext x
    have h3 := congrArg (fun φ ↦ ofHom' φ x) h1
    simp only [ofHom'_toHom] at h3
    rw [h3]
    have h4 : (intChains (TopCat.toSSet.obj X)).d (q + 1) q ≫ H.hom q (q + 1) ≫ toHom f =
        toHom (cobdry _ q e₀) := by
      rw [toHom_cobdry, toHom_ofHom']
    rw [h4]
    simp [ofHom', ι_toHom, k]
  let x₀ : (TopCat.toSSet.obj X) _⦋q + 1⦌ :=
    (X.toSSetObjEquiv _).symm (ContinuousMap.const _ y)
  have h3 : (fun x ↦ f (k.app _ x)) = fun _ ↦ f (k.app _ x₀) :=
    funext fun x ↦ congrArg f (const_app X y _ x x₀)
  rw [h3] at h2
  have h4 : (if Even (q + 1 + 1) then 1 else 0) * f (k.app _ x₀) = 0 := by
    have h5 := hf
    rw [h2, map_add, cobdry_cobdry, zero_add, cobdry_const] at h5
    exact congrFun h5 ((X.toSSetObjEquiv _).symm (ContinuousMap.const _ y))
  by_cases hq : Even (q + 1)
  · refine ⟨e₀ + fun _ ↦ f (k.app _ x₀), ?_⟩
    rw [map_add, cobdry_const, ite_eq_left hq, one_mul]
    exact h2.symm
  · have h6 : Even (q + 1 + 1) := by simpa [Nat.even_add_one] using hq
    rw [ite_eq_left h6, one_mul] at h4
    refine ⟨e₀, ?_⟩
    rw [h2, h4]
    funext x
    simp

/-- The singular simplices of the subspace `U` are the singular simplices with image in `U`. -/
private def toSub {Z : TopCat.{0}} (U : Opens Z) :
    TopCat.toSSet.obj ((Opens.toTopCat Z).obj U) ⟶ (opensSing Z).obj U :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (Opens.inclusion' U)) (by
    rintro n _ ⟨x, rfl⟩
    rintro _ ⟨t, rfl⟩
    exact (((Opens.toTopCat Z).obj U).toSSetObjEquiv n x t).2)

private lemma toSub_bijective {Z : TopCat.{0}} (U : Opens Z) (n) :
    Function.Bijective ((toSub U).app n) := by
  constructor
  · intro x y h
    apply (((Opens.toTopCat Z).obj U).toSSetObjEquiv n).injective
    ext t
    apply Subtype.ext
    exact congrArg (fun s ↦ Z.toSSetObjEquiv n s.1 t) h
  · rintro ⟨x, hx⟩
    refine ⟨(((Opens.toTopCat Z).obj U).toSSetObjEquiv n).symm
      ⟨fun t ↦ ⟨Z.toSSetObjEquiv n x t, hx ⟨t, rfl⟩⟩,
        (Z.toSSetObjEquiv n x).continuous.subtype_mk _⟩, ?_⟩
    apply Subtype.ext
    apply (Z.toSSetObjEquiv n).injective
    ext t
    rfl

private lemma pull_injective {Z : TopCat.{0}} (U : Opens Z) {q : ℕ} {f g : Simp U q → ℚ}
    (h : (fun x ↦ f ((toSub U).app _ x)) = fun x ↦ g ((toSub U).app _ x)) : f = g := by
  funext x
  obtain ⟨x, rfl⟩ := (toSub_bijective U _).2 x
  exact congrFun h x

private lemma pull_surjective {Z : TopCat.{0}} (U : Opens Z) {q : ℕ}
    (e : (TopCat.toSSet.obj ((Opens.toTopCat Z).obj U)) _⦋q⦌ → ℚ) :
    ∃ e' : Simp U q → ℚ, (fun x ↦ e' ((toSub U).app _ x)) = e := by
  refine ⟨fun x ↦ e ((Equiv.ofBijective _ (toSub_bijective U _)).symm x), funext fun x ↦ ?_⟩
  exact congrArg e ((Equiv.ofBijective _ (toSub_bijective U _)).symm_apply_apply x)

private theorem singular_local {Z : TopCat.{0}} (hZ : HasContractibleBasis Z) :
    IsLocalResolution (singularCochains Z) (singularUnit Z) where
  zero := by
    apply NatTrans.ext
    funext U
    ext
    change ((singularCochains Z).d 0 1).app (op U.unop) _ = _
    refine (singularCochains_d 0 U.unop _).trans ?_
    refine (cobdry_const _ 0 1).trans (funext fun x ↦ ?_)
    change _ = (0 : ℚ)
    simp
  inj U hU := by
    obtain ⟨x, hx⟩ := hU
    intro c c' h
    exact congrFun h ⟨(Z.toSSetObjEquiv _).symm (ContinuousMap.const _ x), by
      rintro _ ⟨t, rfl⟩
      rw [Equiv.apply_symm_apply]
      exact hx⟩
  exact_zero U s hs x hx := by
    obtain ⟨V, hVU, hV, hxV, hc⟩ := hZ x U U.isOpen hx
    let V' : Opens Z := ⟨V, hV⟩
    let i : V' ⟶ U := homOfLE hVU
    refine ⟨V', i, hxV, ?_⟩
    have : ContractibleSpace ((Opens.toTopCat Z).obj V') := hc
    let s' : Simp V' 0 → ℚ := (singularCochains Z).X 0 |>.map i.op s
    have hs' : cobdry _ 0 s' = 0 := by
      rw [← singularCochains_d]
      have h := (ConcreteCategory.congr_hom (((singularCochains Z).d 0 1).naturality i.op) s)
      refine h.trans ?_
      change (((singularCochains Z).X 1).map i.op) (((singularCochains Z).d 0 1).app (op U) s) = 0
      rw [hs, map_zero]
    have h1 := contractible_zero _ (fun x ↦ s' ((toSub V').app _ x)) (by
      rw [cobdry_comp, hs']
      rfl)
    let x₀ := (((Opens.toTopCat Z).obj V').toSSetObjEquiv (op ⦋0⦌)).symm
      (ContinuousMap.const _ (⟨x, hxV⟩ : V'))
    refine ⟨s' ((toSub V').app _ x₀), pull_injective V' (funext fun y ↦ h1 y x₀)⟩
  exact_succ q U s hs x hx := by
    obtain ⟨V, hVU, hV, hxV, hc⟩ := hZ x U U.isOpen hx
    let V' : Opens Z := ⟨V, hV⟩
    let i : V' ⟶ U := homOfLE hVU
    refine ⟨V', i, hxV, ?_⟩
    have : ContractibleSpace ((Opens.toTopCat Z).obj V') := hc
    let s' : Simp V' (q + 1) → ℚ := (singularCochains Z).X (q + 1) |>.map i.op s
    have hs' : cobdry _ (q + 1) s' = 0 := by
      rw [← singularCochains_d]
      have h := (ConcreteCategory.congr_hom
        (((singularCochains Z).d (q + 1) (q + 2)).naturality i.op) s)
      refine h.trans ?_
      change (((singularCochains Z).X (q + 2)).map i.op)
        (((singularCochains Z).d (q + 1) (q + 2)).app (op U) s) = 0
      rw [hs, map_zero]
    obtain ⟨e, he⟩ := contractible_succ _ q (fun x ↦ s' ((toSub V').app _ x)) (by
      rw [cobdry_comp, hs']
      rfl)
    obtain ⟨e', rfl⟩ := pull_surjective V' e
    refine ⟨e', (singularCochains_d q V' e').trans (pull_injective V' ?_)⟩
    rw [← he, cobdry_comp]

/-! ### Gluing solutions over opens -/

/-- A family of local solutions which can be glued along chains and extended by one open at a
time has a solution over every open covered by local ones. -/
private lemma zorn_sections {Z : TopCat.{0}} (U : Opens Z) (Sol : Opens Z → Type)
    (res : ∀ {V W : Opens Z}, V ≤ W → Sol W → Sol V)
    (res_self : ∀ {V : Opens Z} (s : Sol V), res le_rfl s = s)
    (res_res : ∀ {V W T : Opens Z} (h : V ≤ W) (h' : W ≤ T) (s : Sol T),
      res h (res h' s) = res (h.trans h') s)
    (chain : ∀ {ι : Type} [Nonempty ι] (V : ι → Opens Z) (_ : ∀ i j, V i ≤ V j ∨ V j ≤ V i)
      (s : ∀ i, Sol (V i)) (_ : ∀ i j (h : V i ≤ V j), res h (s j) = s i),
      ∃ b : Sol (⨆ i, V i), ∀ i, res (le_iSup V i) b = s i)
    (extend : ∀ (V W : Opens Z) (b : Sol V), Sol W → ∃ b' : Sol (V ⊔ W), res le_sup_left b' = b)
    (loc : ∀ x ∈ U, ∃ V : Opens Z, x ∈ V ∧ Nonempty (Sol V)) (bot : Nonempty (Sol ⊥)) :
    ∃ V : Opens Z, U ≤ V ∧ Nonempty (Sol V) := by
  let r : (Σ V : Opens Z, Sol V) → (Σ V : Opens Z, Sol V) → Prop :=
    fun p q ↦ ∃ h : p.1 ≤ q.1, res h q.2 = p.2
  have trans {a b c} (h : r a b) (h' : r b c) : r a c := by
    obtain ⟨h, e⟩ := h
    obtain ⟨h', e'⟩ := h'
    exact ⟨h.trans h', by rw [← res_res h h', e', e]⟩
  obtain ⟨⟨V, b⟩, hmax⟩ := exists_maximal_of_chains_bounded (r := r) (fun c hc ↦ by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨⊥, bot.some⟩, by simp⟩
    · have : Nonempty c := hne.to_subtype
      have hrefl (p) : r p p := ⟨le_rfl, res_self _⟩
      have tot (i j : c) : r i.1 j.1 ∨ r j.1 i.1 := by
        by_cases h : i.1 = j.1
        · exact Or.inl (h ▸ hrefl _)
        · exact hc i.2 j.2 h
      obtain ⟨b, hb⟩ := chain (fun i : c ↦ i.1.1)
        (fun i j ↦ (tot i j).imp (fun h ↦ h.1) fun h ↦ h.1) (fun i ↦ i.1.2) (fun i j h ↦ by
          rcases tot i j with h' | h'
          · exact h'.2
          · obtain ⟨h', e⟩ := h'
            rw [← e, res_res]
            exact res_self _)
      exact ⟨⟨_, b⟩, fun p hp ↦ ⟨le_iSup (fun i : c ↦ i.1.1) ⟨p, hp⟩, hb ⟨p, hp⟩⟩⟩) trans
  refine ⟨V, fun x hx ↦ ?_, ⟨b⟩⟩
  obtain ⟨W, hxW, ⟨w⟩⟩ := loc x hx
  obtain ⟨b', hb'⟩ := extend V W b w
  exact (hmax ⟨V ⊔ W, b'⟩ ⟨le_sup_left, hb'⟩).1 (Or.inr hxW)

/-- Restriction of sections of a presheaf. -/
private abbrev rs {Z : TopCat.{0}} (F : Psh Z) {V W : Opens Z} (h : V ≤ W) (s : F.obj (op W)) :
    F.obj (op V) :=
  F.map (homOfLE h).op s

private lemma rs_self {Z : TopCat.{0}} (F : Psh Z) {V : Opens Z} (s : F.obj (op V)) :
    rs F le_rfl s = s := by
  change F.map (𝟙 (op V)) s = s
  rw [CategoryTheory.Functor.map_id]
  rfl

private lemma rs_rs {Z : TopCat.{0}} (F : Psh Z) {V W T : Opens Z} (h : V ≤ W) (h' : W ≤ T)
    (s : F.obj (op T)) : rs F h (rs F h' s) = rs F (h.trans h') s := by
  change (F.map (homOfLE h').op ≫ F.map (homOfLE h).op) s = _
  rw [← Functor.map_comp]
  rfl

private lemma rs_app {Z : TopCat.{0}} {F G : Psh Z} (a : F ⟶ G) {V W : Opens Z} (h : V ≤ W)
    (s : F.obj (op W)) : rs G h (a.app (op W) s) = a.app (op V) (rs F h s) :=
  (ConcreteCategory.congr_hom (a.naturality (homOfLE h).op) s).symm

private lemma d_d {Z : TopCat.{0}} (J : CochainComplex (Psh Z) ℕ) (p q r : ℕ) (U : Opens Z)
    (s : (J.X p).obj (op U)) : (J.d q r).app (op U) ((J.d p q).app (op U) s) = 0 := by
  change ((J.d p q ≫ J.d q r).app (op U)) s = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

private lemma f_d {Z : TopCat.{0}} {C J : CochainComplex (Psh Z) ℕ} (φ : C ⟶ J) (p q : ℕ)
    (U : Opens Z) (s : (C.X p).obj (op U)) :
    (J.d p q).app (op U) ((φ.f p).app (op U) s) = (φ.f q).app (op U) ((C.d p q).app (op U) s) :=
  congrArg (fun a : C.X p ⟶ J.X q ↦ a.app (op U) s) (φ.comm p q)

/-- Two sections of a sheaf on a union of two opens agree if they agree on both. -/
private lemma sheaf_ext₂ {Z : TopCat.{0}} {F : Psh Z} (hF : F.IsSheaf) (V W : Opens Z)
    (s t : F.obj (op (V ⊔ W))) (hV : rs F le_sup_left s = rs F le_sup_left t)
    (hW : rs F le_sup_right s = rs F le_sup_right t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq₂ (F := ⟨F, hF⟩) (homOfLE le_sup_left) (homOfLE le_sup_right) le_rfl
    s t hV hW

private lemma sheaf_glue₂ {Z : TopCat.{0}} {F : Psh Z} (hF : F.IsSheaf) (V W : Opens Z)
    (s : F.obj (op V)) (t : F.obj (op W))
    (h : rs F (inf_le_left : V ⊓ W ≤ V) s = rs F inf_le_right t) :
    ∃ u : F.obj (op (V ⊔ W)), rs F le_sup_left u = s ∧ rs F le_sup_right u = t := by
  let U : Bool → Opens Z := fun b ↦ if b then V else W
  let sf : ∀ b, F.obj (op (U b)) := fun b ↦ match b with
    | true => s
    | false => t
  obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' (F := ⟨F, hF⟩) U (V ⊔ W)
    (fun b ↦ homOfLE (match b with
      | true => le_sup_left
      | false => le_sup_right))
    (sup_le (le_iSup U true) (le_iSup U false)) sf (by
      rintro (_ | _) (_ | _)
      · rfl
      · change rs F _ t = rs F _ s
        have h' := congrArg (rs F (le_inf inf_le_right inf_le_left : W ⊓ V ≤ V ⊓ W)) h
        rw [rs_rs, rs_rs] at h'
        exact h'.symm
      · exact h
      · rfl)
  exact ⟨u, hu true, hu false⟩

private lemma sheaf_ext_iSup {Z : TopCat.{0}} {F : Psh Z} (hF : F.IsSheaf) {ι : Type}
    (V : ι → Opens Z) (s t : F.obj (op (⨆ i, V i)))
    (h : ∀ i, rs F (le_iSup V i) s = rs F (le_iSup V i) t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' (F := ⟨F, hF⟩) V _ (fun i ↦ homOfLE (le_iSup V i)) le_rfl s t h

private lemma sheaf_glue_chain {Z : TopCat.{0}} {F : Psh Z} (hF : F.IsSheaf) {ι : Type}
    (V : ι → Opens Z) (hV : ∀ i j, V i ≤ V j ∨ V j ≤ V i) (s : ∀ i, F.obj (op (V i)))
    (hs : ∀ i j (h : V i ≤ V j), rs F h (s j) = s i) :
    ∃ u : F.obj (op (⨆ i, V i)), ∀ i, rs F (le_iSup V i) u = s i := by
  obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' (F := ⟨F, hF⟩) V _
    (fun i ↦ homOfLE (le_iSup V i)) le_rfl s (fun i j ↦ by
      change rs F inf_le_left (s i) = rs F inf_le_right (s j)
      rcases hV i j with h | h
      · rw [← hs i j h, rs_rs]
      · rw [← hs j i h, rs_rs])
  exact ⟨u, hu⟩

/-! ### Gluing singular cochains -/

private lemma cochain_ext_iSup {Z : TopCat.{0}} {ι : Type} [Nonempty ι] (V : ι → Opens Z)
    (hV : ∀ i j, V i ≤ V j ∨ V j ≤ V i) {q : ℕ} (x : Simp (⨆ i, V i) q) :
    ∃ i, ∃ y : Simp (V i) q, ((opensSing Z).map (homOfLE (le_iSup V i))).app _ y = x := by
  obtain ⟨i, hi⟩ := (isCompact_range (Z.toSSetObjEquiv _ x.1).continuous).elim_directed_cover
    (fun i ↦ (V i : Set Z)) (fun i ↦ (V i).isOpen) (by
      have h : Set.range (Z.toSSetObjEquiv _ x.1) ⊆ ((⨆ i, V i : Opens Z) : Set Z) := x.2
      exact h.trans (Opens.coe_iSup V).le) (fun i j ↦ by
      rcases hV i j with h | h
      · exact ⟨j, h, le_rfl⟩
      · exact ⟨i, le_rfl, h⟩)
  exact ⟨i, ⟨x.1, hi⟩, rfl⟩

private lemma cochain_glue_chain {Z : TopCat.{0}} {ι : Type} [Nonempty ι] (V : ι → Opens Z)
    (hV : ∀ i j, V i ≤ V j ∨ V j ≤ V i) {q : ℕ}
    (s : ∀ i, ((singularCochains Z).X q).obj (op (V i)))
    (hs : ∀ i j (h : V i ≤ V j), rs ((singularCochains Z).X q) h (s j) = s i) :
    ∃ u : ((singularCochains Z).X q).obj (op (⨆ i, V i)),
      ∀ i, rs ((singularCochains Z).X q) (le_iSup V i) u = s i := by
  choose i y hy using fun x : Simp (⨆ i, V i) q ↦ cochain_ext_iSup V hV x
  refine ⟨fun x ↦ (show Simp (V (i x)) q → ℚ from s (i x)) (y x), fun j ↦ funext fun x ↦ ?_⟩
  let x' := ((opensSing Z).map (homOfLE (le_iSup V j))).app _ x
  change (show Simp (V (i x')) q → ℚ from s (i x')) (y x') = _
  have hval : (y x').1 = x.1 := congrArg Subtype.val (hy x')
  rcases hV (i x') j with h | h
  · rw [← hs _ _ h]
    exact congrArg (show Simp (V j) q → ℚ from s j) (Subtype.ext hval)
  · rw [← hs _ _ h]
    exact congrArg (show Simp (V (i x')) q → ℚ from s (i x')) (Subtype.ext hval)

private lemma cochain_ext_chain {Z : TopCat.{0}} {ι : Type} [Nonempty ι] (V : ι → Opens Z)
    (hV : ∀ i j, V i ≤ V j ∨ V j ≤ V i) {q : ℕ}
    (s t : ((singularCochains Z).X q).obj (op (⨆ i, V i)))
    (h : ∀ i, rs ((singularCochains Z).X q) (le_iSup V i) s =
      rs ((singularCochains Z).X q) (le_iSup V i) t) : s = t := by
  funext x
  obtain ⟨i, y, rfl⟩ := cochain_ext_iSup V hV x
  exact congrFun (h i) y

/-- Singular cochains extend from an open to a larger one. -/
private lemma cochain_flasque {Z : TopCat.{0}} {V W : Opens Z} (h : V ≤ W) {q : ℕ}
    (s : ((singularCochains Z).X q).obj (op V)) :
    ∃ t, rs ((singularCochains Z).X q) h t = s := by
  classical
  refine ⟨fun x : Simp W q ↦ if hx : x.1 ∈ (AlgebraicTopology.subordinateSet (V : Set Z)).obj _
    then (show Simp V q → ℚ from s) ⟨x.1, hx⟩ else 0, funext fun x ↦ ?_⟩
  exact dite_eq_left x.2

private lemma mem_both {X : TopCat.{0}} {A B : Set X} {n} (x : (TopCat.toSSet.obj X).obj n) :
    x ∈ (AlgebraicTopology.subordinateCover (AlgebraicTopology.smallCoverBoth A B)).obj n ↔
      x ∈ (AlgebraicTopology.subordinateSet A).obj n ∨
        x ∈ (AlgebraicTopology.subordinateSet B).obj n := by
  simp [AlgebraicTopology.subordinateCover, AlgebraicTopology.smallCoverBoth, or_comm]

/-- A simplex of the subspace `U` with image in the trace of `V` is a simplex of `V`. -/
private lemma mem_trace {Z : TopCat.{0}} (U V : Opens Z) {n}
    (x : (TopCat.toSSet.obj ((Opens.toTopCat Z).obj U)).obj n) :
    x ∈ (AlgebraicTopology.subordinateSet
      (X := (Opens.toTopCat Z).obj U) {y | y.1 ∈ V}).obj n ↔
      ((toSub U).app n x).1 ∈ (AlgebraicTopology.subordinateSet (V : Set Z)).obj n := by
  constructor
  · rintro h _ ⟨t, rfl⟩
    exact h ⟨t, rfl⟩
  · rintro h _ ⟨t, rfl⟩
    exact h ⟨t, rfl⟩

/-- **Two-open gluing of primitives.** Primitives of a cocycle on two opens which agree on the
intersection come from a primitive on the union, by excision of small simplices. -/
private lemma cochain_glue₂ {Z : TopCat.{0}} (V W : Opens Z) {q : ℕ}
    (b₁ : ((singularCochains Z).X q).obj (op V)) (b₂ : ((singularCochains Z).X q).obj (op W))
    (h : rs _ (inf_le_left : V ⊓ W ≤ V) b₁ = rs _ inf_le_right b₂)
    (a : ((singularCochains Z).X (q + 1)).obj (op (V ⊔ W)))
    (ha : ((singularCochains Z).d (q + 1) (q + 2)).app _ a = 0)
    (h₁ : ((singularCochains Z).d q (q + 1)).app _ b₁ = rs _ le_sup_left a)
    (h₂ : ((singularCochains Z).d q (q + 1)).app _ b₂ = rs _ le_sup_right a) :
    ∃ b : ((singularCochains Z).X q).obj (op (V ⊔ W)), rs _ le_sup_left b = b₁ ∧
      rs _ le_sup_right b = b₂ ∧ ((singularCochains Z).d q (q + 1)).app _ b = a := by
  classical
  -- extend by zero to a cochain on the union
  let b₀ : ((singularCochains Z).X q).obj (op (V ⊔ W)) := fun x : Simp (V ⊔ W) q ↦
    if hx : x.1 ∈ (AlgebraicTopology.subordinateSet (V : Set Z)).obj _
    then (show Simp V q → ℚ from b₁) ⟨x.1, hx⟩
    else if hx : x.1 ∈ (AlgebraicTopology.subordinateSet (W : Set Z)).obj _
    then (show Simp W q → ℚ from b₂) ⟨x.1, hx⟩ else 0
  have hb₁ : rs _ le_sup_left b₀ = b₁ := funext fun x ↦ dite_eq_left x.2
  have hb₂ : rs _ le_sup_right b₀ = b₂ := by
    funext x
    by_cases hx : x.1 ∈ (AlgebraicTopology.subordinateSet (V : Set Z)).obj _
    · refine (dite_eq_left hx).trans ?_
      exact congrFun h (⟨x.1, by
        rintro _ ⟨t, rfl⟩
        exact ⟨hx ⟨t, rfl⟩, x.2 ⟨t, rfl⟩⟩⟩ : Simp (V ⊓ W) q)
    · exact (dite_eq_right hx).trans (dite_eq_left x.2)
  let f : Simp (V ⊔ W) (q + 1) → ℚ := a - ((singularCochains Z).d q (q + 1)).app _ b₀
  have hf : cobdry _ (q + 1) f = 0 := by
    rw [← singularCochains_d]
    change ((singularCochains Z).d (q + 1) (q + 2)).app _
      (a - ((singularCochains Z).d q (q + 1)).app _ b₀) = 0
    rw [map_sub, ha, d_d, sub_zero]
  have hfV : rs ((singularCochains Z).X (q + 1)) (le_sup_left : V ≤ V ⊔ W) f = 0 := by
    change rs _ _ (a - ((singularCochains Z).d q (q + 1)).app _ b₀) = 0
    rw [rs, map_sub, sub_eq_zero]
    change rs _ _ _ = rs _ _ _
    rw [rs_app, hb₁, h₁]
  have hfW : rs ((singularCochains Z).X (q + 1)) (le_sup_right : W ≤ V ⊔ W) f = 0 := by
    change rs _ _ (a - ((singularCochains Z).d q (q + 1)).app _ b₀) = 0
    rw [rs, map_sub, sub_eq_zero]
    change rs _ _ _ = rs _ _ _
    rw [rs_app, hb₂, h₂]
  let X : TopCat.{0} := (Opens.toTopCat Z).obj (V ⊔ W)
  let A : Set X := {y | y.1 ∈ V}
  let B : Set X := {y | y.1 ∈ W}
  have hA : IsOpen A := V.isOpen.preimage continuous_subtype_val
  have hB : IsOpen B := W.isOpen.preimage continuous_subtype_val
  have hq := AlgebraicTopology.smallChainInclusion_twoSet_quasiIso (X := X) A B
    (AddCommGrpCat.of ℤ) (by
      rw [hA.interior_eq, hB.interior_eq]
      exact fun x _ ↦ x.2)
  obtain ⟨e, he, heL⟩ := exists_relative_primitive
    (AlgebraicTopology.subordinateCover (AlgebraicTopology.smallCoverBoth A B)) hq
    (fun x ↦ f ((toSub (V ⊔ W)).app _ x)) (by
      rw [cobdry_comp, hf]
      rfl) (fun x hx ↦ by
      rcases (mem_both x).mp hx with hx | hx
      · exact congrFun hfV (⟨_, (mem_trace _ V x).mp hx⟩ : Simp V (q + 1))
      · exact congrFun hfW (⟨_, (mem_trace _ W x).mp hx⟩ : Simp W (q + 1)))
  obtain ⟨e', rfl⟩ := pull_surjective (V ⊔ W) e
  have he' : cobdry _ q e' = f := pull_injective _ (by rw [← he, cobdry_comp])
  let e'' : ((singularCochains Z).X q).obj (op (V ⊔ W)) := e'
  refine ⟨b₀ + e'', ?_, ?_, ?_⟩
  · rw [rs, map_add]
    refine (congrArg (· + rs _ _ e'') hb₁).trans ?_
    have h0 : rs _ (le_sup_left : V ≤ V ⊔ W) e'' = 0 := by
      funext x
      obtain ⟨z, hz⟩ := (toSub_bijective (V ⊔ W) _).2
        (((opensSing Z).map (homOfLE le_sup_left)).app _ x)
      change e' (((opensSing Z).map (homOfLE le_sup_left)).app _ x) = 0
      rw [← hz]
      refine heL z ((mem_both z).mpr (Or.inl ((mem_trace _ V z).mpr ?_)))
      rw [hz]
      exact x.2
    rw [h0, add_zero]
  · rw [rs, map_add]
    refine (congrArg (· + rs _ _ e'') hb₂).trans ?_
    have h0 : rs _ (le_sup_right : W ≤ V ⊔ W) e'' = 0 := by
      funext x
      obtain ⟨z, hz⟩ := (toSub_bijective (V ⊔ W) _).2
        (((opensSing Z).map (homOfLE le_sup_right)).app _ x)
      change e' (((opensSing Z).map (homOfLE le_sup_right)).app _ x) = 0
      rw [← hz]
      refine heL z ((mem_both z).mpr (Or.inr ((mem_trace _ W z).mpr ?_)))
      rw [hz]
      exact x.2
    rw [h0, add_zero]
  · rw [map_add]
    refine (congrArg _ ((singularCochains_d q _ e').trans he')).trans ?_
    exact add_sub_cancel _ _

/-! ### The global comparison -/

section Global

variable {Z : TopCat.{0}} {J : CochainComplex (Psh Z) ℕ} (φ : singularCochains Z ⟶ J)

private lemma rs_add {F : Psh Z} {V W : Opens Z} (h : V ≤ W) (s t : F.obj (op W)) :
    rs F h (s + t) = rs F h s + rs F h t := map_add _ _ _

private lemma rs_sub {F : Psh Z} {V W : Opens Z} (h : V ≤ W) (s t : F.obj (op W)) :
    rs F h (s - t) = rs F h s - rs F h t := map_sub _ _ _

private lemma rs_zero {F : Psh Z} {V W : Opens Z} (h : V ≤ W) :
    rs F h (0 : F.obj (op W)) = 0 := map_zero _

private lemma d_shape {K : CochainComplex (Psh Z) ℕ} {p q : ℕ} (h : p + 1 ≠ q) (U : Opens Z)
    (s : (K.X p).obj (op U)) : (K.d p q).app (op U) s = 0 := by
  rw [HomologicalComplex.shape _ _ _ h]
  rfl

/-- A locally trivial cocycle in degree zero vanishes. -/
private lemma degree_zero (hφ : IsLocalQuasiIso φ) (U : Opens Z)
    (c : ((singularCochains Z).X 0).obj (op U)) (hc : ((singularCochains Z).d 0 1).app _ c = 0)
    (hφc : (φ.f 0).app _ c = 0) : c = 0 := by
  funext x
  let t : Convexity.StdSimplex ℝ (Fin (⦋0⦌.len + 1)) := default
  let z : Z := Z.toSSetObjEquiv _ x.1 t
  obtain ⟨V, i, hzV, m, b, hb⟩ := hφ.inj 0 U c hc ⟨0, 0, by rw [map_zero, hφc]⟩ z (x.2 ⟨t, rfl⟩)
  rw [d_shape (by simp)] at hb
  refine (congrFun hb (⟨x.1, ?_⟩ : Simp V 0)).symm
  rintro _ ⟨t', rfl⟩
  have ht : t' = t := Subsingleton.elim (α := Convexity.StdSimplex ℝ (Fin (⦋0⦌.len + 1))) t' t
  rw [ht]
  exact hzV

/-- Solutions over `V` of the system `d b = c`, `d i = φ b - j`. -/
private structure Sol {U : Opens Z} {m : ℕ} (c : ((singularCochains Z).X (m + 1)).obj (op U))
    (j : (J.X m).obj (op U)) (V : Opens Z) : Type where
  b : ((singularCochains Z).X m).obj (op V)
  i : (J.X (m - 1)).obj (op V)
  le : V ≤ U
  d_b : ((singularCochains Z).d m (m + 1)).app _ b = rs _ le c
  d_i : (J.d (m - 1) m).app _ i = (φ.f m).app _ b - rs _ le j

private lemma Sol.eq {U : Opens Z} {m : ℕ} {c : ((singularCochains Z).X (m + 1)).obj (op U)}
    {j : (J.X m).obj (op U)} {V : Opens Z} {s t : Sol φ c j V} (h : s.b = t.b) (h' : s.i = t.i) :
    s = t := by
  cases s
  cases t
  subst h h'
  rfl

private def Sol.res {U : Opens Z} {m : ℕ} {c : ((singularCochains Z).X (m + 1)).obj (op U)}
    {j : (J.X m).obj (op U)} {V W : Opens Z} (h : V ≤ W) (s : Sol φ c j W) : Sol φ c j V where
  b := rs _ h s.b
  i := rs _ h s.i
  le := h.trans s.le
  d_b := by rw [← rs_app, s.d_b, rs_rs]
  d_i := by rw [← rs_app, s.d_i, rs_sub, rs_app, rs_rs]

private lemma cochain_bot {q : ℕ} (s t : ((singularCochains Z).X q).obj (op ⊥)) : s = t := by
  funext x
  exact (x.2 ⟨Classical.arbitrary _, rfl⟩).elim

private lemma sheaf_bot {F : Psh Z} (hF : F.IsSheaf) (s t : F.obj (op ⊥)) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' (F := ⟨F, hF⟩) (ι := Empty) (fun _ ↦ ⊥) _ (fun i ↦ i.elim)
    bot_le s t fun i ↦ i.elim

/-- Cocycles of the cone extend to larger opens. -/
private def ExtendsCocycles (m : ℕ) : Prop :=
  ∀ (V W : Opens Z) (_ : V ≤ W) (β : ((singularCochains Z).X m).obj (op V))
    (ι : (J.X (m - 1)).obj (op V)), ((singularCochains Z).d m (m + 1)).app _ β = 0 →
    (J.d (m - 1) m).app _ ι = (φ.f m).app _ β →
    ∃ (β' : ((singularCochains Z).X m).obj (op W)) (ι' : (J.X (m - 1)).obj (op W)),
      ((singularCochains Z).d m (m + 1)).app _ β' = 0 ∧
      (J.d (m - 1) m).app _ ι' = (φ.f m).app _ β' ∧ rs _ ‹V ≤ W› β' = β ∧ rs _ ‹V ≤ W› ι' = ι

private lemma exists_solution_of_extends (hφ : IsLocalQuasiIso φ) (hJ : ∀ q, (J.X q).IsSheaf)
    {m : ℕ} (hext : ExtendsCocycles φ m) (U : Opens Z)
    (c : ((singularCochains Z).X (m + 1)).obj (op U)) (j : (J.X m).obj (op U))
    (hc : ((singularCochains Z).d (m + 1) (m + 2)).app _ c = 0)
    (hj : (J.d m (m + 1)).app _ j = (φ.f (m + 1)).app _ c) :
    ∃ (b : ((singularCochains Z).X m).obj (op U)) (i : (J.X (m - 1)).obj (op U)),
      ((singularCochains Z).d m (m + 1)).app _ b = c ∧
        (J.d (m - 1) m).app _ i = (φ.f m).app _ b - j := by
  obtain ⟨V, hUV, ⟨⟨b, i, h, h₁, h₂⟩⟩⟩ := zorn_sections U (Sol φ c j)
    (fun h s ↦ s.res φ h)
    (fun s ↦ Sol.eq φ (rs_self _ _) (rs_self _ _))
    (fun h h' s ↦ Sol.eq φ (rs_rs _ _ _ _) (rs_rs _ _ _ _))
    (fun {ι} _ V hV s hs ↦ by
      obtain ⟨b, hb⟩ := cochain_glue_chain V hV (fun i ↦ (s i).b)
        fun i j h ↦ congrArg (fun t ↦ t.b) (hs i j h)
      obtain ⟨i, hi⟩ := sheaf_glue_chain (hJ (m - 1)) V hV (fun i ↦ (s i).i)
        fun i j h ↦ congrArg (fun t ↦ t.i) (hs i j h)
      have hU : ⨆ i, V i ≤ U := iSup_le fun i ↦ (s i).le
      refine ⟨⟨b, i, hU, ?_, ?_⟩, fun k ↦ Sol.eq φ (hb k) (hi k)⟩
      · refine cochain_ext_chain V hV _ _ fun k ↦ ?_
        rw [rs_app, hb, (s k).d_b, rs_rs]
      · refine sheaf_ext_iSup (hJ m) V _ _ fun k ↦ ?_
        rw [rs_app, hi, (s k).d_i, rs_sub, rs_app, hb, rs_rs])
    (fun V W ⟨b₁, i₁, hV, hb₁, hi₁⟩ ⟨b₂, i₂, hW, hb₂, hi₂⟩ ↦ by
      obtain ⟨β, ι, hβ, hι, hβ', hι'⟩ := hext (V ⊓ W) W inf_le_right
        (rs _ inf_le_left b₁ - rs _ inf_le_right b₂) (rs _ inf_le_left i₁ - rs _ inf_le_right i₂)
        (by rw [map_sub, ← rs_app, ← rs_app, hb₁, hb₂, rs_rs, rs_rs, sub_self])
        (by
          rw [map_sub, map_sub, ← rs_app, ← rs_app, ← rs_app, ← rs_app, hi₁, hi₂, rs_sub, rs_sub,
            rs_rs, rs_rs]
          abel)
      have hVW : V ⊔ W ≤ U := sup_le hV hW
      obtain ⟨b, hbV, hbW, hb⟩ := cochain_glue₂ V W b₁ (b₂ + β)
        (by rw [rs_add, hβ']; abel) (rs _ hVW c)
        (by rw [← rs_app, hc, rs_zero]) (by rw [hb₁, rs_rs])
        (by rw [map_add, hb₂, hβ, rs_rs, add_zero])
      obtain ⟨i, hiV, hiW⟩ := sheaf_glue₂ (hJ (m - 1)) V W i₁ (i₂ + ι)
        (by rw [rs_add, hι']; abel)
      refine ⟨⟨b, i, hVW, hb, ?_⟩, Sol.eq φ hbV hiV⟩
      refine sheaf_ext₂ (hJ m) V W _ _ ?_ ?_
      · rw [rs_app, hiV, hi₁, rs_sub, rs_app, hbV, rs_rs]
      · rw [rs_app, hiW, map_add, hi₂, hι, rs_sub, rs_app, hbW, rs_rs, map_add]
        abel)
    (fun x hx ↦ by
      obtain ⟨V, k, hxV, m', b₀, hb₀⟩ := hφ.inj (m + 1) U c hc ⟨m, j, hj⟩ x hx
      obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ((singularCochains Z).X m).obj (op V),
          ((singularCochains Z).d m (m + 1)).app _ b₁ = rs _ (leOfHom k) c := by
        by_cases h : m' = m
        · subst h
          exact ⟨b₀, hb₀⟩
        · refine ⟨0, (map_zero _).trans ?_⟩
          rw [← d_shape (K := singularCochains Z) (p := m') (q := m + 1) (by omega) V b₀]
          exact hb₀
      obtain ⟨W, l, hxW, c', hc', m'', k', hk'⟩ := hφ.surj m V
        ((φ.f m).app _ b₁ - rs _ (leOfHom k) j) (by
          rw [map_sub, f_d, hb₁, ← rs_app, ← rs_app, hj, sub_self]) x hxV
      change _ = _ - rs _ (leOfHom l) _ at hk'
      obtain ⟨i, hi⟩ : ∃ i : (J.X (m - 1)).obj (op W), (J.d (m - 1) m).app _ i =
          (φ.f m).app _ c' - rs _ (leOfHom l) ((φ.f m).app _ b₁ - rs _ (leOfHom k) j) := by
        by_cases h : m'' + 1 = m
        · subst h
          exact ⟨k', hk'⟩
        · refine ⟨0, (map_zero _).trans ?_⟩
          rw [← d_shape (K := J) h W k']
          exact hk'
      refine ⟨W, hxW, ⟨⟨rs _ (leOfHom l) b₁ - c', -i, (leOfHom l).trans (leOfHom k), ?_, ?_⟩⟩⟩
      · rw [map_sub, ← rs_app, hb₁, hc', rs_rs, sub_zero]
      · rw [map_neg, hi, map_sub, rs_sub, rs_app, rs_rs]
        abel)
    ⟨⟨0, 0, bot_le, cochain_bot _ _, sheaf_bot (hJ m) _ _⟩⟩
  refine ⟨rs _ hUV b, rs _ hUV i, ?_, ?_⟩
  · rw [← rs_app, h₁, rs_rs, rs_self]
  · rw [← rs_app, h₂, rs_sub, rs_rs, rs_self, rs_app]

private lemma extendsCocycles (hφ : IsLocalQuasiIso φ) (hJ : ∀ q, (J.X q).IsSheaf)
    (hJ' : ∀ (q : ℕ) (V W : Opens Z) (h : V ≤ W), Function.Surjective (rs (J.X q) h)) (m : ℕ) :
    ExtendsCocycles φ m := by
  induction m with
  | zero =>
    intro V W h β ι hβ hι
    have h0 : (φ.f 0).app _ β = 0 := by
      rw [← hι]
      exact d_shape (by simp) _ _
    obtain rfl := degree_zero φ hφ V β hβ h0
    obtain ⟨ι', rfl⟩ := hJ' _ V W h ι
    exact ⟨0, ι', map_zero _, by rw [map_zero]; exact d_shape (by simp) _ _, map_zero _, rfl⟩
  | succ p ih =>
    intro V W h β ι hβ hι
    obtain ⟨b, i, hb, hi⟩ := exists_solution_of_extends φ hφ hJ ih V β ι hβ hι
    obtain ⟨b', rfl⟩ := cochain_flasque h b
    obtain ⟨i', rfl⟩ := hJ' _ V W h i
    refine ⟨((singularCochains Z).d p (p + 1)).app _ b',
      (φ.f p).app _ b' - (J.d (p - 1) p).app _ i', d_d _ _ _ _ _ _, ?_, ?_, ?_⟩
    · refine (map_sub _ _ _).trans ?_
      refine (congrArg₂ (· - ·) (f_d φ p (p + 1) W b') (d_d J _ _ _ _ _)).trans (sub_zero _)
    · rw [rs_app, hb]
    · refine (rs_sub _ _ _).trans ?_
      rw [rs_app, rs_app, hi, sub_sub_cancel]

private lemma exists_solution (hφ : IsLocalQuasiIso φ) (hJ : ∀ q, (J.X q).IsSheaf)
    (hJ' : ∀ (q : ℕ) (V W : Opens Z) (h : V ≤ W), Function.Surjective (rs (J.X q) h)) (m : ℕ)
    (U : Opens Z) (c : ((singularCochains Z).X (m + 1)).obj (op U)) (j : (J.X m).obj (op U))
    (hc : ((singularCochains Z).d (m + 1) (m + 2)).app _ c = 0)
    (hj : (J.d m (m + 1)).app _ j = (φ.f (m + 1)).app _ c) :
    ∃ (b : ((singularCochains Z).X m).obj (op U)) (i : (J.X (m - 1)).obj (op U)),
      ((singularCochains Z).d m (m + 1)).app _ b = c ∧
        (J.d (m - 1) m).app _ i = (φ.f m).app _ b - j :=
  exists_solution_of_extends φ hφ hJ (extendsCocycles φ hφ hJ hJ' m) U c j hc hj

end Global

/-! ### Quasi-isomorphisms, elementwise -/

private lemma exists_cycle (K : CochainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) (c : K.X n)
    (hc : K.d n (n + 1) c = 0) : ∃ z : K.cycles n, K.iCycles n z = c := by
  have h : (ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (K.iCycles_d _ _)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n (n + 1) (by simp))
  exact (ShortComplex.moduleCat_exact_iff _).mp h c hc

private lemma homologyπ_eq_zero (K : CochainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.homologyπ n z = 0 ↔ ∃ (m : ℕ) (b : K.X m), K.d m n b = K.iCycles n z := by
  have hi : Function.Injective (K.iCycles n) := (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro hz
    have h : (ShortComplex.mk (K.toCycles ((ComplexShape.up ℕ).prev n) n) (K.homologyπ n)
        (K.toCycles_comp_homologyπ _ _)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel _ n rfl)
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp h z hz
    refine ⟨_, b, ?_⟩
    rw [← hb]
    exact (ConcreteCategory.congr_hom (K.toCycles_i _ n) b).symm
  · rintro ⟨m, b, hb⟩
    have h : K.toCycles m n b = z := hi (by
      rw [← hb]
      exact ConcreteCategory.congr_hom (K.toCycles_i m n) b)
    rw [← h]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ m n) b

private lemma quasiIso_of_elements {K L : CochainComplex (ModuleCat.{0} ℚ) ℕ} (ψ : K ⟶ L)
    (inj : ∀ (n : ℕ) (c : K.X n), K.d n (n + 1) c = 0 →
      ∀ (m : ℕ) (j : L.X m), L.d m n j = ψ.f n c → ∃ (m : ℕ) (b : K.X m), K.d m n b = c)
    (surj : ∀ (n : ℕ) (j : L.X n), L.d n (n + 1) j = 0 → ∃ c : K.X n, K.d n (n + 1) c = 0 ∧
      ∃ (m : ℕ) (k : L.X m), L.d m n k = ψ.f n c - j) : QuasiIso ψ := by
  refine ⟨fun n ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have hπ (M : CochainComplex (ModuleCat.{0} ℚ) ℕ) : Function.Surjective (M.homologyπ n) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hcomm (z : K.cycles n) : HomologicalComplex.homologyMap ψ n (K.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap ψ n z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ n) z
  have hcyc (z : K.cycles n) : L.iCycles n (HomologicalComplex.cyclesMap ψ n z) =
      ψ.f n (K.iCycles n z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ψ n) z
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := hπ K x
    rw [hcomm, homologyπ_eq_zero] at hx
    obtain ⟨m, j, hj⟩ := hx
    rw [homologyπ_eq_zero]
    exact inj n _ (ConcreteCategory.congr_hom (K.iCycles_d n (n + 1)) z) m j (hj.trans (hcyc z))
  · intro y
    obtain ⟨w, rfl⟩ := hπ L y
    obtain ⟨c, hc, m, k, hk⟩ := surj n (L.iCycles n w)
      (ConcreteCategory.congr_hom (L.iCycles_d n (n + 1)) w)
    obtain ⟨z, rfl⟩ := exists_cycle K n c hc
    refine ⟨K.homologyπ n z, ?_⟩
    rw [hcomm, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero]
    exact ⟨m, k, by rw [hk, map_sub, hcyc]⟩

/-- **Singular cochains are a global model.** The comparison of the singular cochains with a
complex of flasque sheaves is a quasi-isomorphism on global sections as soon as it is one
locally. -/
private theorem singular_global (Z : TopCat.{0}) : IsGlobal (singularCochains Z) := by
  intro J hJ φ hφ
  have hs (q : ℕ) : ((((TopCat.Sheaf.forget (ModuleCat.{0} ℚ) Z).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj J).X q).IsSheaf := (J.X q).property
  have hf (q : ℕ) (V W : Opens Z) (h : V ≤ W) : Function.Surjective
      (rs ((((TopCat.Sheaf.forget (ModuleCat.{0} ℚ) Z).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj J).X q) h) := hJ q W V (homOfLE h)
  refine quasiIso_of_elements _ (fun n c hc m j hj ↦ ?_) (fun n j hj ↦ ?_)
  · cases n with
    | zero =>
      refine ⟨0, 0, (map_zero _).trans (degree_zero φ hφ ⊤ c hc ?_).symm⟩
      exact hj.symm.trans (d_shape (by simp) _ j)
    | succ n =>
      obtain ⟨j', hj'⟩ : ∃ j' : ((((TopCat.Sheaf.forget (ModuleCat.{0} ℚ) Z).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj J).X n).obj (op ⊤),
          ((((TopCat.Sheaf.forget (ModuleCat.{0} ℚ) Z).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj J).d n (n + 1)).app _ j' = (φ.f (n + 1)).app _ c := by
        by_cases h : m = n
        · subst h
          exact ⟨j, hj⟩
        · refine ⟨0, (map_zero _).trans ?_⟩
          rw [← d_shape (p := m) (q := n + 1) (by omega) ⊤ j]
          exact hj
      obtain ⟨b, i, hb, -⟩ := exists_solution φ hφ hs hf n ⊤ c j' hc hj'
      exact ⟨n, b, hb⟩
  · obtain ⟨b, i, hb, hi⟩ := exists_solution φ hφ hs hf n ⊤ 0 j (map_zero _)
      (hj.trans (map_zero _).symm)
    exact ⟨b, hb, _, i, hi⟩

/-! ### Homology isomorphisms induce isomorphisms on cochains -/

private def cochOf (K : SSet.{0}) : CochainComplex (ModuleCat.{0} ℚ) ℕ :=
  (((evaluation _ _).obj (op K)).mapHomologicalComplex _).obj coch

private def cochMap {K L : SSet.{0}} (h : K ⟶ L) : cochOf L ⟶ cochOf K where
  f q := (cochX q).map h.op
  comm' p q _ := (coch.d p q).naturality h.op

private lemma cochOf_d (K : SSet.{0}) (q : ℕ) (f : K _⦋q⦌ → ℚ) :
    (cochOf K).d q (q + 1) f = cobdry K q f := by
  have h : coch.d q (q + 1) = cochD q := CochainComplex.of_d _ _ _
  change (coch.d q (q + 1)).app (op K) f = _
  rw [h]
  rfl

/-- Rational functions on simplices are the homomorphisms from integral chains to `ℚ`. -/
private def toHomEquiv (K : SSet.{0}) (q : ℕ) :
    (K _⦋q⦌ → ℚ) ≃+ ((intChains K).X q ⟶ Rat') where
  toFun := toHom
  invFun := ofHom'
  left_inv := ofHom'_toHom
  right_inv := toHom_ofHom'
  map_add' f g := by
    refine SSet.chainComplex_hom_ext fun x ↦ ?_
    rw [Preadditive.comp_add, ι_toHom, ι_toHom, ι_toHom]
    ext
    simp

private abbrev homToRat : AddCommGrpCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} := preadditiveYoneda.obj Rat'

private abbrev opChains (K : SSet.{0}) : CochainComplex AddCommGrpCat.{0}ᵒᵖ ℕ :=
  (HomologicalComplex.opFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ)).obj (op (intChains K))

private def cochIso (K : SSet.{0}) :
    ((forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (cochOf K) ≅ (homToRat.mapHomologicalComplex (ComplexShape.up ℕ)).obj (opChains K) :=
  HomologicalComplex.Hom.isoOfComponents (fun q ↦ (toHomEquiv K q).toAddCommGrpIso) (by
    rintro p q h
    obtain rfl : p + 1 = q := h
    ext f
    exact (toHom_cobdry f).symm.trans (congrArg toHom (cochOf_d K p f).symm))

private instance homToRat_preservesHomology : homToRat.PreservesHomology := by
  have inj : CategoryTheory.Injective Rat' := AddCommGrpCat.injective_of_divisible ℚ
  have : homToRat.PreservesEpimorphisms :=
    (CategoryTheory.Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj _).mp inj
  exact Functor.preservesHomology_of_preservesEpis_and_kernels homToRat

/-- A map of simplicial sets inducing an isomorphism on integral homology induces a
quasi-isomorphism on rational cochains, since `ℚ` is injective. -/
private lemma cochMap_quasiIso {K L : SSet.{0}} (h : K ⟶ L)
    (hh : QuasiIso (SSet.chainComplexMap h (AddCommGrpCat.of ℤ))) : QuasiIso (cochMap h) := by
  let ψ : opChains L ⟶ opChains K :=
    (HomologicalComplex.opFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ)).map
      (SSet.chainComplexMap h (AddCommGrpCat.of ℤ)).op
  have h1 : QuasiIso ψ :=
    ⟨fun i ↦ (HomologicalComplex.quasiIsoAt_opFunctor_map_iff _ i).mpr (hh.quasiIsoAt i)⟩
  have h2 : QuasiIso ((homToRat.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) := inferInstance
  let e : Arrow.mk (((forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (cochMap h)) ≅
      Arrow.mk ((homToRat.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) :=
    Arrow.isoMk (cochIso L) (cochIso K) (by
      apply HomologicalComplex.hom_ext
      intro q
      ext f
      exact (toHom_comp h f).symm)
  have h3 := (quasiIso_iff_of_arrow_mk_iso _ _ e).mpr h2
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology (cochMap h)
    (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).mp h3

private def incl {Z : TopCat.{0}} (U : Opens Z) : (opensSing Z).obj U ⟶ TopCat.toSSet.obj Z :=
  (AlgebraicTopology.subordinateSet (U : Set Z)).ι

private lemma incl_top_isIso (Z : TopCat.{0}) : IsIso (incl (⊤ : Opens Z)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨fun x y h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, fun _ _ ↦ trivial⟩, rfl⟩⟩

/-- A map inducing isomorphisms on singular homology induces a quasi-isomorphism on global
rational singular cochains. -/
private theorem singularPull_quasiIso {Z Y : TopCat.{0}} (g : Z ⟶ Y)
    (hg : ∀ G : AddCommGrpCat.{0}, QuasiIso
      (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{0}).obj G).map g)) :
    QuasiIso ((((evaluation (Opens Y)ᵒᵖ (ModuleCat.{0} ℚ)).obj
      (op (⊤ : Opens Y))).mapHomologicalComplex (ComplexShape.up ℕ)).map (singularPull g)) := by
  change QuasiIso (cochMap (singPull g ⊤))
  apply cochMap_quasiIso
  let F := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)
  let a : (opensSing Z).obj ((Opens.map g).obj ⊤) ⟶ (opensSing Y).obj ⊤ := singPull g ⊤
  have i₁ : IsIso (incl ((Opens.map g).obj ⊤)) := incl_top_isIso Z
  have i₂ := incl_top_isIso Y
  have hsq : F.map a ≫ F.map (incl ⊤) =
      F.map (incl ((Opens.map g).obj ⊤)) ≫ F.map (TopCat.toSSet.map g) :=
    (F.map_comp a (incl ⊤)).symm.trans
      (F.map_comp (incl ((Opens.map g).obj ⊤)) (TopCat.toSSet.map g))
  have hq : QuasiIso (F.map (TopCat.toSSet.map g)) := hg (AddCommGrpCat.of ℤ)
  have q₁ : IsIso (F.map (incl ((Opens.map g).obj ⊤))) := Functor.map_isIso F _
  have q₂ : IsIso (F.map (incl (⊤ : Opens Y))) := Functor.map_isIso F _
  have h : QuasiIso (F.map a ≫ F.map (incl ⊤)) := by
    rw [hsq]
    exact quasiIso_comp _ _
  exact quasiIso_of_comp_right (F.map a) (F.map (incl ⊤))

end ComplexTorusBorelComparison.SingularCochains

/-! ### Sheaf cohomology and cochain models

A map of spaces with cochain models as above is bijective on rational sheaf cohomology if it is a
quasi-isomorphism on the global sections of the models. -/

namespace ComplexTorusBorelComparison.SheafCohomology
open CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex CochainComplex.HomComplex DerivedCategory

universe w w' v v' u u'

section Abstract

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- The degree-`n` morphism out of a one-term complex given by a cocycle `f`. -/
private def cls {U : 𝒜} {K : CochainComplex 𝒜 ℤ} (n : ℤ) (f : U ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) : ShiftedHom ((CochainComplex.singleFunctor 𝒜 0).obj U) K n :=
  Cocycle.equivHomShift.symm (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)

private lemma cls_f_zero {U : 𝒜} {K : CochainComplex 𝒜 ℤ} (n : ℤ) (f : U ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) :
    HomologicalComplex.Hom.f (cls n f hf) 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫ f ≫
        (K.XIsoOfEq (zero_add n).symm).hom := by
  have h := Cochain.fromSingleMk_v f (zero_add n)
  simp only [cls, Cocycle.equivHomShift_symm_apply]
  simp only [Cochain.rightShift_v _ n 0 (zero_add n) 0 0 (add_zero 0) n (zero_add n),
    Cocycle.homOf_f, Cocycle.rightShift_coe, Cocycle.fromSingleMk_coe, h]
  simp [CochainComplex.shiftFunctorObjXIso]
  rfl

private lemma cls_comp {U : 𝒜} {K L : CochainComplex 𝒜 ℤ} (φ : K ⟶ L) (n : ℤ) (f : U ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) (hf' : (f ≫ φ.f n) ≫ L.d n (n + 1) = 0) :
    cls n f hf ≫ φ⟦n⟧' = cls n (f ≫ φ.f n) hf' := by
  rw [cls, cls, Cocycle.fromSingleMk_postcomp _ _ _ _ hf, Cocycle.equivHomShift_symm_postcomp]

private lemma precomp_cls {U V : 𝒜} {K : CochainComplex 𝒜 ℤ} (g : V ⟶ U) (n : ℤ) (f : U ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) (hf' : (g ≫ f) ≫ K.d n (n + 1) = 0) :
    (CochainComplex.singleFunctor 𝒜 0).map g ≫ cls n f hf = cls n (g ≫ f) hf' := by
  rw [cls, cls, Cocycle.fromSingleMk_precomp _ _ _ _ _ hf, Cocycle.equivHomShift_symm_precomp]

private lemma cls_surjective {U : 𝒜} {K : CochainComplex 𝒜 ℤ} (n : ℤ)
    (x : ShiftedHom ((CochainComplex.singleFunctor 𝒜 0).obj U) K n) :
    ∃ (f : U ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0), cls n f hf = x := by
  obtain ⟨f, hf, h⟩ := Cocycle.fromSingleMk_surjective (Cocycle.equivHomShift x) n (zero_add n)
    (n + 1) rfl
  exact ⟨f, hf, by rw [cls, h, AddEquiv.symm_apply_apply]⟩

private lemma cls_sub {U : 𝒜} {K : CochainComplex 𝒜 ℤ} (n : ℤ) (f g : U ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) (hg : g ≫ K.d n (n + 1) = 0)
    (hfg : (f - g) ≫ K.d n (n + 1) = 0) :
    cls n (f - g) hfg = cls n f hf - cls n g hg := by
  rw [cls, cls, cls, Cocycle.fromSingleMk_sub _ _ _ _ _ hf hg, map_sub]

variable [HasDerivedCategory.{w} 𝒜]

omit [HasDerivedCategory.{w} 𝒜] in
private lemma quotient_map_cls_eq_zero_iff {U : 𝒜} {K : CochainComplex 𝒜 ℤ} (n : ℤ)
    (f : U ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    (HomotopyCategory.quotient 𝒜 (.up ℤ)).map (cls n f hf) = 0 ↔
      ∃ g : U ⟶ K.X (n - 1), g ≫ K.d (n - 1) n = f := by
  rw [cls]
  change CohomologyClass.toHom (.mk _) = 0 ↔ _
  rw [CohomologyClass.toHom_mk_eq_zero_iff]
  exact Cocycle.fromSingleMk_mem_coboundaries_iff f (zero_add n) (n + 1) rfl hf (n - 1) (by lia)

private lemma Q_map_eq_zero_iff {K L : CochainComplex 𝒜 ℤ} [L.IsKInjective] (f : K ⟶ L) :
    Q.map f = 0 ↔ (HomotopyCategory.quotient 𝒜 (.up ℤ)).map f = 0 := by
  rw [← (IsKInjective.Qh_map_bijective _ L).injective.eq_iff, Functor.map_zero]
  have h := quotientCompQhIso_hom_naturality f
  change Qh.map ((HomotopyCategory.quotient 𝒜 (.up ℤ)).map f) ≫ _ = _ at h
  constructor
  · intro h'
    rw [h', comp_zero] at h
    exact (cancel_mono ((quotientCompQhIso 𝒜).hom.app L)).1 (h.trans zero_comp.symm)
  · intro h'
    rw [h', zero_comp] at h
    exact (cancel_epi ((quotientCompQhIso 𝒜).hom.app K)).1 (h.symm.trans comp_zero.symm)

private lemma Q_map_surjective {K L : CochainComplex 𝒜 ℤ} [L.IsKInjective]
    (a : Q.obj K ⟶ Q.obj L) : ∃ f : K ⟶ L, Q.map f = a := by
  obtain ⟨g, hg⟩ := (IsKInjective.Qh_map_bijective _ L).surjective
    ((quotientCompQhIso 𝒜).hom.app K ≫ a ≫ (quotientCompQhIso 𝒜).inv.app L)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient 𝒜 (.up ℤ)).map_surjective g
  refine ⟨f, ?_⟩
  have h := quotientCompQhIso_hom_naturality f
  change Qh.map ((HomotopyCategory.quotient 𝒜 (.up ℤ)).map f) ≫ _ = _ at h
  rw [hg] at h
  simpa using h.symm

/-- Exact cocycles give the zero morphism in the derived category. -/
private lemma Q_cls_of_exact {U : 𝒜} {K : CochainComplex 𝒜 ℤ} (n : ℤ) (f : U ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) (h : ∃ g : U ⟶ K.X (n - 1), g ≫ K.d (n - 1) n = f) :
    Q.map (cls n f hf) = 0 := by
  have h1 := quotientCompQhIso_hom_naturality (cls n f hf)
  change Qh.map ((HomotopyCategory.quotient 𝒜 (.up ℤ)).map (cls n f hf)) ≫ _ = _ at h1
  rw [(quotient_map_cls_eq_zero_iff n f hf).2 h, Functor.map_zero, zero_comp] at h1
  exact (cancel_epi ((quotientCompQhIso 𝒜).hom.app _)).1 (h1.symm.trans comp_zero.symm)

variable {U : 𝒜} {K J : CochainComplex 𝒜 ℤ} [J.IsKInjective] (ι : K ⟶ J)

private lemma exact_of_Q_cls (n : ℤ) (f : U ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0)
    (h : Q.map (cls n f hf) = 0) : ∃ g : U ⟶ J.X (n - 1), g ≫ J.d (n - 1) n = f ≫ ι.f n := by
  have hf' : (f ≫ ι.f n) ≫ J.d n (n + 1) = 0 := by
    rw [Category.assoc, ι.comm, reassoc_of% hf, zero_comp]
  rw [← quotient_map_cls_eq_zero_iff n _ hf', ← Q_map_eq_zero_iff, ← cls_comp ι n f hf hf']
  exact (Q.map_comp _ _).trans (by rw [h, zero_comp])

private lemma Q_cls_surjective [QuasiIso ι] (n : ℤ) (P : (U ⟶ K.X n) → Prop)
    (H : ∀ f' : U ⟶ J.X n, f' ≫ J.d n (n + 1) = 0 → ∃ f : U ⟶ K.X n, P f ∧ f ≫ K.d n (n + 1) = 0 ∧
      ∃ g : U ⟶ J.X (n - 1), g ≫ J.d (n - 1) n = f ≫ ι.f n - f')
    (a : Q.obj ((CochainComplex.singleFunctor 𝒜 0).obj U) ⟶ Q.obj (K⟦n⟧)) :
    ∃ (f : U ⟶ K.X n) (_ : P f) (hf : f ≫ K.d n (n + 1) = 0), Q.map (cls n f hf) = a := by
  have : QuasiIso (ι⟦n⟧') := inferInstance
  obtain ⟨x, hx⟩ := Q_map_surjective (a ≫ Q.map (ι⟦n⟧'))
  obtain ⟨f', hf', rfl⟩ := cls_surjective n x
  obtain ⟨f, hP, hf, g, hg⟩ := H f' hf'
  refine ⟨f, hP, hf, ?_⟩
  have h1 : (f ≫ ι.f n) ≫ J.d n (n + 1) = 0 := by
    rw [Category.assoc, ι.comm, reassoc_of% hf, zero_comp]
  have h2 : (f ≫ ι.f n - f') ≫ J.d n (n + 1) = 0 := by
    rw [Preadditive.sub_comp, h1, hf', sub_zero]
  rw [← cancel_mono (Q.map (ι⟦n⟧')), ← hx, ← sub_eq_zero]
  have h3 := Q_cls_of_exact n _ h2 ⟨g, hg⟩
  rw [cls_sub n _ _ h1 hf' h2, ← cls_comp ι n f hf h1] at h3
  rw [← h3]
  exact ((Q.map_sub).trans (by rw [Q.map_comp])).symm

end Abstract

section Functoriality

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasDerivedCategory.{w'} ℬ]

/-- The morphism out of a one-term complex in degree zero given by a cocycle of degree zero. -/
private def aug {U : 𝒜} {K : CochainComplex 𝒜 ℤ} (f : U ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0) :
    (CochainComplex.singleFunctor 𝒜 0).obj U ⟶ K :=
  HomologicalComplex.mkHomFromSingle f (by
    rintro k hk
    obtain rfl : k = 1 := by simpa using hk.symm
    exact hf)

omit [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜] [Abelian ℬ] [HasDerivedCategory.{w'} ℬ] in
private lemma map_postcomp [HasShift 𝒜 ℤ] [HasShift ℬ ℤ] (F : 𝒜 ⥤ ℬ) [F.CommShift ℤ] {X K L : 𝒜}
    (n : ℤ) (x : ShiftedHom X K n) (φ : K ⟶ L) :
    x.map F ≫ (F.map φ)⟦n⟧' = ShiftedHom.map (x ≫ φ⟦n⟧' : ShiftedHom X L n) F := by
  rw [ShiftedHom.map, ShiftedHom.map, Category.assoc, ← Functor.commShiftIso_hom_naturality,
    Functor.map_comp_assoc]

variable (G : 𝒜 ⥤ ℬ) [G.Additive]

omit [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w'} ℬ] in
private lemma single_inv_map_cls {U : 𝒜} {K : CochainComplex 𝒜 ℤ} {L : CochainComplex ℬ ℤ}
    (θ : (G.mapHomologicalComplex (.up ℤ)).obj K ⟶ L) {V : ℬ} (u : V ⟶ G.obj U) (n : ℤ)
    (f : U ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0)
    (hf' : (u ≫ G.map f ≫ θ.f n) ≫ L.d n (n + 1) = 0) :
    (CochainComplex.singleFunctor ℬ 0).map u ≫ (G.mapCochainComplexSingleFunctor 0).inv.app U ≫
      ShiftedHom.map (cls n f hf) (G.mapHomologicalComplex (.up ℤ)) ≫ θ⟦n⟧' =
    cls n (u ≫ G.map f ≫ θ.f n) hf' := by
  apply HomologicalComplex.from_single_hom_ext
  change _ = HomologicalComplex.Hom.f (cls n _ hf') 0
  rw [cls_f_zero]
  simp only [HomologicalComplex.comp_f, ShiftedHom.map]
  rw [Functor.mapHomologicalComplex_map_f, cls_f_zero]
  have h : ∀ (m : ℤ) (e : n = m), G.map (K.XIsoOfEq e).hom ≫ θ.f m =
      θ.f n ≫ (L.XIsoOfEq e).hom := by
    rintro m rfl
    simp
  simp [CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
    Functor.mapCochainComplexSingleFunctor, CochainComplex.shiftFunctor_map_f', h]

omit [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w'} ℬ] in
private lemma single_inv_map_aug {U : 𝒜} {K : CochainComplex 𝒜 ℤ} {L : CochainComplex ℬ ℤ}
    (θ : (G.mapHomologicalComplex (.up ℤ)).obj K ⟶ L) {V : ℬ} (u : V ⟶ G.obj U)
    (f : U ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0)
    (hf' : (u ≫ G.map f ≫ θ.f 0) ≫ L.d 0 1 = 0) :
    (CochainComplex.singleFunctor ℬ 0).map u ≫ (G.mapCochainComplexSingleFunctor 0).inv.app U ≫
      (G.mapHomologicalComplex (.up ℤ)).map (aug f hf) ≫ θ =
    aug (u ≫ G.map f ≫ θ.f 0) hf' := by
  apply HomologicalComplex.from_single_hom_ext
  simp [aug, CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
    Functor.mapCochainComplexSingleFunctor]

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The comparison of the images of the unit objects. -/
private def unitIso {U : 𝒜} {V : ℬ} (u : G.obj U ≅ V) :
    G.mapDerivedCategory.obj ((DerivedCategory.singleFunctor 𝒜 0).obj U) ≅
      (DerivedCategory.singleFunctor ℬ 0).obj V :=
  (G.mapDerivedCategorySingleFunctor 0).app U ≪≫ (DerivedCategory.singleFunctor ℬ 0).mapIso u

/-- Pullback of shifted endomorphisms of the unit objects. -/
private def pull {U : 𝒜} {V : ℬ} (u : G.obj U ≅ V) (n : ℤ)
    (a : ShiftedHom ((DerivedCategory.singleFunctor 𝒜 0).obj U)
      ((DerivedCategory.singleFunctor 𝒜 0).obj U) n) :
    ShiftedHom ((DerivedCategory.singleFunctor ℬ 0).obj V)
      ((DerivedCategory.singleFunctor ℬ 0).obj V) n :=
  (unitIso G u).inv ≫ ShiftedHom.map a G.mapDerivedCategory ≫ (unitIso G u).hom⟦n⟧'

private lemma unitIso_inv_factors {U : 𝒜} {V : ℬ} (u : G.obj U ≅ V) :
    (unitIso G u).inv ≫ G.mapDerivedCategoryFactors.hom.app
      ((CochainComplex.singleFunctor 𝒜 0).obj U) =
    Q.map ((CochainComplex.singleFunctor ℬ 0).map u.inv ≫
      (G.mapCochainComplexSingleFunctor 0).inv.app U) := by
  have h := G.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app U
  rw [Functor.map_comp, ← h]
  simp only [unitIso, Iso.trans_inv, Category.assoc]
  rfl

variable {U : 𝒜} {V : ℬ} (u : G.obj U ≅ V) {K : CochainComplex 𝒜 ℤ} {L : CochainComplex ℬ ℤ}
  (θ : (G.mapHomologicalComplex (.up ℤ)).obj K ⟶ L)
  (η : U ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) (η' : V ⟶ L.X 0) (hη' : η' ≫ L.d 0 1 = 0)
  (hsq : η' = u.inv ≫ G.map η ≫ θ.f 0)

include hsq in
private lemma pull_comp_aug (n : ℤ)
    (a : ShiftedHom ((DerivedCategory.singleFunctor 𝒜 0).obj U)
      ((DerivedCategory.singleFunctor 𝒜 0).obj U) n)
    (f : U ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0)
    (hf' : (u.inv ≫ G.map f ≫ θ.f n) ≫ L.d n (n + 1) = 0)
    (ha : a ≫ (Q.map (aug η hη))⟦n⟧' = ShiftedHom.map (cls n f hf) Q) :
    pull G u n a ≫ (Q.map (aug η' hη'))⟦n⟧' =
      ShiftedHom.map (cls n (u.inv ≫ G.map f ≫ θ.f n) hf') Q := by
  have key : (unitIso G u).hom ≫ Q.map (aug η' hη') =
      G.mapDerivedCategory.map (Q.map (aug η hη)) ≫ G.mapDerivedCategoryFactors.hom.app K ≫
        Q.map θ := by
    rw [← cancel_epi (unitIso G u).inv, Iso.inv_hom_id_assoc,
      G.mapDerivedCategoryFactors_hom_naturality_assoc,
      reassoc_of% (unitIso_inv_factors G u), ← Q.map_comp, ← Q.map_comp]
    congr 1
    subst hsq
    simpa using (single_inv_map_aug G θ u.inv η hη hη').symm
  rw [pull, Category.assoc, Category.assoc, ← Functor.map_comp, key, Functor.map_comp,
    ← single_inv_map_cls G θ u.inv n f hf hf', reassoc_of% (map_postcomp G.mapDerivedCategory n a),
    ha, ← ShiftedHom.comp_map, Functor.map_comp]
  have nat := (cls n f hf).map_naturality G.mapDerivedCategoryFactors.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at nat
  rw [reassoc_of% nat, ShiftedHom.comp_map, map_postcomp Q n,
    reassoc_of% (unitIso_inv_factors G u)]
  simp [ShiftedHom.map]

/-- The abstract comparison theorem. `J` and `I` are injective models of `K` and of the unit object
`V`; the global cocycles of `K` are only tested on a family `P` of cocycles. -/
private theorem pull_bijective [L.IsKInjective] {J : CochainComplex 𝒜 ℤ} [J.IsKInjective]
    (ι : K ⟶ J) [QuasiIso ι] [QuasiIso (aug η hη)] [QuasiIso (aug η' hη')] (hsq : η' = u.inv ≫
      G.map η ≫ θ.f 0) (P : ∀ n : ℤ, (U ⟶ K.X n) → Prop)
    (h₁ : ∀ (n : ℤ) (f' : U ⟶ J.X n), f' ≫ J.d n (n + 1) = 0 →
      ∃ f : U ⟶ K.X n, P n f ∧ f ≫ K.d n (n + 1) = 0 ∧
        ∃ g : U ⟶ J.X (n - 1), g ≫ J.d (n - 1) n = f ≫ ι.f n - f')
    (h₂ : ∀ (n : ℤ) (f' : V ⟶ L.X n), f' ≫ L.d n (n + 1) = 0 →
      ∃ f : U ⟶ K.X n, f ≫ K.d n (n + 1) = 0 ∧
        ∃ g : V ⟶ L.X (n - 1), g ≫ L.d (n - 1) n = (u.inv ≫ G.map f ≫ θ.f n) - f')
    (h₃ : ∀ (n : ℤ) (f : U ⟶ K.X n), P n f → f ≫ K.d n (n + 1) = 0 →
      (∃ g : V ⟶ L.X (n - 1), g ≫ L.d (n - 1) n = u.inv ≫ G.map f ≫ θ.f n) →
      ∃ g : U ⟶ K.X (n - 1), g ≫ K.d (n - 1) n = f) (n : ℤ) :
    Function.Bijective (pull G u n) := by
  have cocycle (f : U ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
      (u.inv ≫ G.map f ≫ θ.f n) ≫ L.d n (n + 1) = 0 := by
    have h := θ.comm n (n + 1)
    rw [Functor.mapHomologicalComplex_obj_d] at h
    rw [Category.assoc, Category.assoc, h, ← Functor.map_comp_assoc, hf]
    simp
  have unit {x : ShiftedHom (Q.obj ((CochainComplex.singleFunctor 𝒜 0).obj U)) (Q.obj K) n} :
      ∃ a : ShiftedHom ((DerivedCategory.singleFunctor 𝒜 0).obj U)
        ((DerivedCategory.singleFunctor 𝒜 0).obj U) n, a ≫ (Q.map (aug η hη))⟦n⟧' = x :=
    ⟨x ≫ inv ((Q.map (aug η hη))⟦n⟧'), by simp⟩
  constructor
  · have hadd (a b) : pull G u n (a - b) = pull G u n a - pull G u n b := by
      simp [pull, ShiftedHom.map, Functor.map_sub]
    have hz (a) (ha : pull G u n a = 0) : a = 0 := by
      obtain ⟨f, hP, hf, hfa⟩ : ∃ (f : U ⟶ K.X n) (_ : P n f) (hf : f ≫ K.d n (n + 1) = 0),
          a ≫ (Q.map (aug η hη))⟦n⟧' = ShiftedHom.map (cls n f hf) Q := by
        obtain ⟨f, hP, hf, h⟩ := Q_cls_surjective ι n (P n) (h₁ n)
          ((a ≫ (Q.map (aug η hη))⟦n⟧') ≫ (Q.commShiftIso n).inv.app K)
        exact ⟨f, hP, hf, by rw [ShiftedHom.map, h, Category.assoc, Iso.inv_hom_id_app]; simp⟩
      have h := pull_comp_aug G u θ η hη η' hη' hsq n a f hf (cocycle f hf) hfa
      rw [ha, zero_comp] at h
      have h' : Q.map (cls n _ (cocycle f hf)) = 0 := by
        rw [ShiftedHom.map] at h
        exact (cancel_mono ((Q.commShiftIso n).hom.app L)).1 (h.symm.trans zero_comp.symm)
      have h'' := exact_of_Q_cls (𝟙 L) n _ _ h'
      rw [HomologicalComplex.id_f, Category.comp_id] at h''
      have h4 := Q_cls_of_exact n f hf (h₃ n f hP hf h'')
      rw [ShiftedHom.map, h4, zero_comp] at hfa
      exact (cancel_mono ((Q.map (aug η hη))⟦n⟧')).1 (hfa.trans zero_comp.symm)
    intro a b hab
    exact sub_eq_zero.1 (hz _ (by rw [hadd, hab, sub_self]))
  · intro b
    obtain ⟨x, hx⟩ := Q_map_surjective
      ((b ≫ (Q.map (aug η' hη'))⟦n⟧') ≫ (Q.commShiftIso n).inv.app L)
    obtain ⟨f', hf', rfl⟩ := cls_surjective n x
    obtain ⟨f, hf, hg⟩ := h₂ n f' hf'
    obtain ⟨a, ha⟩ := unit (x := ShiftedHom.map (cls n f hf) Q)
    refine ⟨a, (cancel_mono ((Q.map (aug η' hη'))⟦n⟧')).1 ?_⟩
    rw [pull_comp_aug G u θ η hη η' hη' hsq n a f hf (cocycle f hf) ha]
    have h := Q_cls_of_exact n (u.inv ≫ G.map f ≫ θ.f n - f')
      (by rw [Preadditive.sub_comp, cocycle f hf, hf', sub_zero]) hg
    rw [cls_sub n _ _ (cocycle f hf) hf'] at h
    have h' := sub_eq_zero.1 ((Q.map_sub).symm.trans h)
    rw [ShiftedHom.map, h', hx, Category.assoc, Iso.inv_hom_id_app]
    simp

end Functoriality

section Nat

open HomologicalComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

private abbrev e := ComplexShape.embeddingUpNat

private lemma exists_injective_nat [EnoughInjectives 𝒜] (S : CochainComplex 𝒜 ℕ) :
    ∃ (J : CochainComplex 𝒜 ℕ) (_ : ∀ n, Injective (J.X n)) (ι : S ⟶ J), QuasiIso ι := by
  obtain ⟨L, i, hi, hL, _⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (S.extend e) 0
  have h (n : ℤ) : IsIso ((L.ιStupidTrunc e).f n) := by
    by_cases hn : ∃ m : ℕ, e.f m = n
    · obtain ⟨m, hm⟩ := hn
      exact L.isIso_ιStupidTrunc_f e hm
    · have hn' : n < 0 := by
        by_contra h0
        exact hn ⟨n.toNat, by simpa using h0⟩
      exact ⟨0, (L.isZero_stupidTrunc_X e n (by simpa using hn)).eq_of_src _ _,
        (L.isZero_of_isStrictlyGE 0 n hn').eq_of_src _ _⟩
  have : IsIso (L.ιStupidTrunc e) := Hom.isIso_of_components _
  obtain ⟨t, _⟩ : ∃ t : L ⟶ (L.restriction e).extend e, IsIso t :=
    ⟨inv (L.ιStupidTrunc e), inferInstance⟩
  refine ⟨L.restriction e, fun n ↦ hL _,
    (e.fullyFaithfulExtendFunctor 𝒜).preimage (i ≫ t), ?_⟩
  rw [← quasiIso_extendMap_iff _ e]
  have h' : extendMap ((e.fullyFaithfulExtendFunctor 𝒜).preimage (i ≫ t)) e = i ≫ t :=
    (e.fullyFaithfulExtendFunctor 𝒜).map_preimage _
  rw [h']
  infer_instance

/-- The terms of the extension of an `ℕ`-indexed complex to `ℤ`. -/
private def xIso (C : CochainComplex 𝒜 ℕ) {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    (C.extend e).X n ≅ C.X m := C.extendXIso e h

private lemma xIso_d (C : CochainComplex 𝒜 ℕ) {i j : ℕ} {n n' : ℤ} (h : (i : ℤ) = n)
    (h' : (j : ℤ) = n') :
    (C.extend e).d n n' = (xIso C h).hom ≫ C.d i j ≫ (xIso C h').inv := C.extend_d_eq e h h'

private lemma xIso_map {C D : CochainComplex 𝒜 ℕ} (φ : C ⟶ D) {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    (extendMap φ e).f n = (xIso C h).hom ≫ φ.f m ≫ (xIso D h).inv := extendMap_f φ e h

private lemma isZero_extend (C : CochainComplex 𝒜 ℕ) (n : ℤ) (hn : ¬ ∃ m : ℕ, (m : ℤ) = n) :
    IsZero ((C.extend e).X n) :=
  C.isZero_extend_X e n (fun m hm ↦ hn ⟨m, hm⟩)

private lemma extend_cocycle_iff (C : CochainComplex 𝒜 ℕ) {W : 𝒜} {m : ℕ} {n : ℤ}
    (h : (m : ℤ) = n) (f : W ⟶ (C.extend e).X n) {n' : ℤ} (hn' : n + 1 = n') :
    f ≫ (C.extend e).d n n' = 0 ↔ (f ≫ (xIso C h).hom) ≫ C.d m (m + 1) = 0 := by
  rw [xIso_d C h (j := m + 1) (by simp [h, hn']), ← Category.assoc, ← Category.assoc]
  exact ⟨fun h ↦ (cancel_mono _).1 (h.trans zero_comp.symm), fun h ↦ by rw [h, zero_comp]⟩

private lemma extend_exact_iff (C : CochainComplex 𝒜 ℕ) {W : 𝒜} {m : ℕ} {n : ℤ}
    (h : (m : ℤ) = n) (f : W ⟶ (C.extend e).X n) :
    (∃ g : W ⟶ (C.extend e).X (n - 1), g ≫ (C.extend e).d (n - 1) n = f) ↔
      ∃ (k : ℕ) (g : W ⟶ C.X k), g ≫ C.d k m = f ≫ (xIso C h).hom := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain _ | k := m
    · refine ⟨0, 0, ?_⟩
      have h : g = 0 := (isZero_extend C _ (by rintro ⟨i, hi⟩; lia)).eq_of_tgt _ _
      simp [h]
    · have hk : (k : ℤ) = n - 1 := by lia
      exact ⟨k, g ≫ (xIso C hk).hom, by simp [xIso_d C hk h]⟩
  · rintro ⟨k, g, hg⟩
    by_cases hk : k + 1 = m
    · have hk' : (k : ℤ) = n - 1 := by lia
      refine ⟨g ≫ (xIso C hk').inv, ?_⟩
      rw [xIso_d C hk' h, ← cancel_mono (xIso C h).hom, ← hg]
      simp
    · refine ⟨0, ?_⟩
      rw [C.shape k m (by simpa using hk), comp_zero] at hg
      rw [zero_comp]
      exact (cancel_mono (xIso C h).hom).1 (zero_comp.trans hg)

/-- The augmentation of an `ℕ`-indexed complex by a cocycle of degree zero. -/
private def augNat {U : 𝒜} {S : CochainComplex 𝒜 ℕ} (f : U ⟶ S.X 0) (hf : f ≫ S.d 0 1 = 0) :
    (HomologicalComplex.single 𝒜 (.up ℕ) 0).obj U ⟶ S :=
  HomologicalComplex.mkHomFromSingle f (by
    rintro k hk
    obtain rfl : k = 1 := by simpa using hk.symm
    exact hf)

private lemma quasiIso_aug {U : 𝒜} {S : CochainComplex 𝒜 ℕ} (f : U ⟶ S.X 0)
    (hf : f ≫ S.d 0 1 = 0) [QuasiIso (augNat f hf)] (h0 : ((0 : ℕ) : ℤ) = 0)
    (hf' : (f ≫ (xIso S h0).inv) ≫ (S.extend e).d 0 1 = 0) :
    QuasiIso (aug (K := S.extend e) (f ≫ (xIso S h0).inv) hf') := by
  have h : aug (K := S.extend e) (f ≫ (xIso S h0).inv) hf' =
      (extendSingleIso e U 0 0 h0).inv ≫ extendMap (augNat f hf) e := by
    apply from_single_hom_ext
    have h1 : (extendSingleIso e U 0 0 h0).inv.f 0 = (singleObjXSelf (.up ℤ) 0 U).hom ≫
        (singleObjXSelf (.up ℕ) 0 U).inv ≫ (xIso _ h0).inv := extendSingleIso_inv_f e U 0 0 h0
    rw [comp_f, h1, xIso_map _ h0]
    simp only [aug, augNat, mkHomFromSingle_f, Category.assoc, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

variable [HasDerivedCategory.{w} 𝒜] {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ]
  [HasDerivedCategory.{w'} ℬ] (G : 𝒜 ⥤ ℬ) [G.Additive]

/-- Extension of a morphism out of the image of an `ℕ`-indexed complex. -/
private def extendImage {S : CochainComplex 𝒜 ℕ} {I : CochainComplex ℬ ℕ}
    (θ : (G.mapHomologicalComplex (.up ℕ)).obj S ⟶ I) :
    (G.mapHomologicalComplex (.up ℤ)).obj (S.extend e) ⟶ I.extend e :=
  ComplexShape.Embedding.liftExtend e
    { f := fun m ↦ G.map (xIso S (m := m) rfl).hom ≫ θ.f m
      comm' := by
        intro i j hij
        have h := θ.comm i j
        simp only [Functor.mapHomologicalComplex_obj_d] at h
        have h' : (((G.mapHomologicalComplex (.up ℤ)).obj (S.extend e)).restriction e).d i j =
            G.map ((xIso S (m := i) rfl).hom ≫ S.d i j ≫ (xIso S (m := j) rfl).inv) := by
          rw [← xIso_d S rfl rfl]
          rfl
        have key : G.map (xIso S (m := i) rfl).hom ≫ G.map (S.d i j) ≫ θ.f j =
            G.map ((xIso S (m := i) rfl).hom ≫ S.d i j ≫ (xIso S (m := j) rfl).inv) ≫
              G.map (xIso S (m := j) rfl).hom ≫ θ.f j := by
          simp only [← G.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [h', Category.assoc, h]
        exact key }
    (by
      intro j hj i' hi'
      have h : (S.extend e).d i' (e.f j) = 0 :=
        (S.isZero_extend_X e i' (fun i hi ↦ hj.2 i (by rw [hi]; exact hi'))).eq_of_src _ _
      simp [h])

omit [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w'} ℬ] in
private lemma extendImage_f {S : CochainComplex 𝒜 ℕ} {I : CochainComplex ℬ ℕ}
    (θ : (G.mapHomologicalComplex (.up ℕ)).obj S ⟶ I) {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    (extendImage G θ).f n = G.map (xIso S h).hom ≫ θ.f m ≫ (xIso I h).inv := by
  subst h
  refine (ComplexShape.Embedding.liftExtend_f e _ _ (i := m) rfl).trans ?_
  change 𝟙 _ ≫ (G.map (xIso S _).hom ≫ θ.f m) ≫ (xIso I _).inv = _
  rw [Category.id_comp, Category.assoc]
  rfl

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The abstract comparison theorem for `ℕ`-indexed complexes. -/
private theorem pull_bijective_nat {U : 𝒜} {V : ℬ} (u : G.obj U ≅ V) {S J : CochainComplex 𝒜 ℕ}
    {I : CochainComplex ℬ ℕ} [∀ m, Injective (J.X m)] [∀ m, Injective (I.X m)]
    (ι : S ⟶ J) [QuasiIso ι] (θ : (G.mapHomologicalComplex (.up ℕ)).obj S ⟶ I)
    (η : U ⟶ S.X 0) (hη : η ≫ S.d 0 1 = 0) (η' : V ⟶ I.X 0) (hη' : η' ≫ I.d 0 1 = 0)
    [QuasiIso (augNat η hη)] [QuasiIso (augNat η' hη')]
    (hsq : η' = u.inv ≫ G.map η ≫ θ.f 0) (P : ∀ m : ℕ, (U ⟶ S.X m) → Prop)
    (h₁ : ∀ (m : ℕ) (f' : U ⟶ J.X m), f' ≫ J.d m (m + 1) = 0 →
      ∃ f : U ⟶ S.X m, P m f ∧ f ≫ S.d m (m + 1) = 0 ∧
        ∃ (k : ℕ) (g : U ⟶ J.X k), g ≫ J.d k m = f ≫ ι.f m - f')
    (h₂ : ∀ (m : ℕ) (f' : V ⟶ I.X m), f' ≫ I.d m (m + 1) = 0 →
      ∃ f : U ⟶ S.X m, f ≫ S.d m (m + 1) = 0 ∧
        ∃ (k : ℕ) (g : V ⟶ I.X k), g ≫ I.d k m = (u.inv ≫ G.map f ≫ θ.f m) - f')
    (h₃ : ∀ (m : ℕ) (f : U ⟶ S.X m), P m f → f ≫ S.d m (m + 1) = 0 →
      (∃ (k : ℕ) (g : V ⟶ I.X k), g ≫ I.d k m = u.inv ≫ G.map f ≫ θ.f m) →
      ∃ (k : ℕ) (g : U ⟶ S.X k), g ≫ S.d k m = f) (n : ℤ) :
    Function.Bijective (pull G u n) := by
  have h0 : ((0 : ℕ) : ℤ) = 0 := rfl
  have hη₁ : (η ≫ (xIso S h0).inv) ≫ (S.extend e).d 0 1 = 0 :=
    (extend_cocycle_iff S h0 _ rfl).2 (by simpa using hη)
  have hη₂ : (η' ≫ (xIso I h0).inv) ≫ (I.extend e).d 0 1 = 0 :=
    (extend_cocycle_iff I h0 _ rfl).2 (by simpa using hη')
  have := quasiIso_aug η hη h0 hη₁
  have := quasiIso_aug η' hη' h0 hη₂
  have hθ {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) (f : U ⟶ (S.extend e).X n) :
      u.inv ≫ G.map f ≫ (extendImage G θ).f n =
        (u.inv ≫ G.map (f ≫ (xIso S h).hom) ≫ θ.f m) ≫ (xIso I h).inv := by
    simp [extendImage_f G θ h]
  refine pull_bijective G u (extendImage G θ) _ hη₁ _ hη₂ (extendMap ι e) ?_
    (fun n f ↦ ∀ (m : ℕ) (h : (m : ℤ) = n), P m (f ≫ (xIso S h).hom)) ?_ ?_ ?_ n
  · rw [hθ h0]
    simp [hsq]
  · intro n f' hf'
    by_cases hn : ∃ m : ℕ, (m : ℤ) = n
    · obtain ⟨m, h⟩ := hn
      obtain ⟨f, hP, hf, hg⟩ := h₁ m _ ((extend_cocycle_iff J h f' rfl).1 hf')
      refine ⟨f ≫ (xIso S h).inv, ?_, (extend_cocycle_iff S h _ rfl).2
        (by simpa using hf), (extend_exact_iff J h _).2 ?_⟩
      · intro k hk
        obtain rfl : k = m := by lia
        simpa using hP
      · rw [xIso_map _ h]
        simpa using hg
    · exact ⟨0, fun m h ↦ (hn ⟨m, h⟩).elim, zero_comp, 0,
        (isZero_extend J n hn).eq_of_tgt _ _⟩
  · intro n f' hf'
    by_cases hn : ∃ m : ℕ, (m : ℤ) = n
    · obtain ⟨m, h⟩ := hn
      obtain ⟨f, hf, hg⟩ := h₂ m _ ((extend_cocycle_iff I h f' rfl).1 hf')
      refine ⟨f ≫ (xIso S h).inv, (extend_cocycle_iff S h _ rfl).2
        (by simpa using hf), (extend_exact_iff I h _).2 ?_⟩
      rw [hθ h]
      simpa using hg
    · exact ⟨0, zero_comp, 0, (isZero_extend I n hn).eq_of_tgt _ _⟩
  · intro n f hP hf hg
    by_cases hn : ∃ m : ℕ, (m : ℤ) = n
    · obtain ⟨m, h⟩ := hn
      refine (extend_exact_iff S h f).2 (h₃ m _ (hP m h) ((extend_cocycle_iff S h f rfl).1 hf) ?_)
      have h' := (extend_exact_iff I h _).1 hg
      rw [hθ h] at h'
      simpa using h'
    · exact ⟨0, (isZero_extend S n hn).eq_of_tgt _ _⟩

end Nat

open TopologicalSpace

section Elements

variable {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] (E : 𝒞 ⥤ ModuleCat.{0} ℚ) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (C : CochainComplex 𝒞 ℕ)

private lemma cyc_lift (n : ℕ) (c : E.obj (C.X n)) (hc : E.map (C.d n (n + 1)) c = 0) :
    ∃ z : E.obj (C.cycles n), E.map (C.iCycles n) z = c := by
  let S : ShortComplex 𝒞 := ⟨C.iCycles n, C.d n (n + 1), C.iCycles_d n (n + 1)⟩
  have hS : S.Exact := S.exact_of_f_is_kernel (C.cyclesIsKernel n (n + 1) (by simp))
  exact (ShortComplex.moduleCat_exact_iff _).1 (hS.map E) c hc

private lemma iCycles_injective (n : ℕ) : Function.Injective (E.map (C.iCycles n)) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

private lemma pi_surjective (n : ℕ) : Function.Surjective (E.map (C.homologyπ n)) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

omit [Abelian 𝒞] [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private lemma map_comp_apply {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) (x : E.obj X) :
    E.map g (E.map f x) = E.map (f ≫ g) x := by
  rw [E.map_comp]
  rfl

private lemma pi_eq_zero_iff (n : ℕ) (z : E.obj (C.cycles n)) :
    E.map (C.homologyπ n) z = 0 ↔
      ∃ (m : ℕ) (b : E.obj (C.X m)), E.map (C.d m n) b = E.map (C.iCycles n) z := by
  constructor
  · intro hz
    let S : ShortComplex 𝒞 := ⟨C.toCycles ((ComplexShape.up ℕ).prev n) n, C.homologyπ n,
      C.toCycles_comp_homologyπ _ _⟩
    have hS : S.Exact := S.exact_of_g_is_cokernel (C.homologyIsCokernel _ n rfl)
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.map E) z hz
    refine ⟨_, b, ?_⟩
    rw [← C.toCycles_i, ← map_comp_apply]
    exact congrArg _ hb
  · rintro ⟨m, b, hb⟩
    have h : E.map (C.toCycles m n) b = z := by
      apply iCycles_injective
      rw [map_comp_apply, C.toCycles_i, hb]
    rw [← h, map_comp_apply, C.toCycles_comp_homologyπ, E.map_zero]
    rfl

variable {C} {D : CochainComplex 𝒞 ℕ} (φ : C ⟶ D)

omit [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private lemma map_pi (n : ℕ) (z : E.obj (C.cycles n)) :
    E.map (HomologicalComplex.homologyMap φ n) (E.map (C.homologyπ n) z) =
      E.map (D.homologyπ n) (E.map (HomologicalComplex.cyclesMap φ n) z) := by
  rw [map_comp_apply, map_comp_apply, HomologicalComplex.homologyπ_naturality]

omit [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private lemma map_iCycles (n : ℕ) (z : E.obj (C.cycles n)) :
    E.map (D.iCycles n) (E.map (HomologicalComplex.cyclesMap φ n) z) =
      E.map (φ.f n) (E.map (C.iCycles n) z) := by
  rw [map_comp_apply, map_comp_apply, HomologicalComplex.cyclesMap_i]

end Elements

/-- A quasi-isomorphism of complexes of vector spaces, on elements. -/
private lemma quasiIso_elements {A B : CochainComplex (ModuleCat.{0} ℚ) ℕ} (φ : A ⟶ B) [QuasiIso φ]
    (n : ℕ) :
    (∀ c : A.X n, A.d n (n + 1) c = 0 → (∃ (m : ℕ) (j : B.X m), B.d m n j = φ.f n c) →
      ∃ (m : ℕ) (b : A.X m), A.d m n b = c) ∧
    ∀ j : B.X n, B.d n (n + 1) j = 0 → ∃ c : A.X n, A.d n (n + 1) c = 0 ∧
      ∃ (m : ℕ) (k : B.X m), B.d m n k = φ.f n c - j := by
  have hiso : IsIso (HomologicalComplex.homologyMap φ n) := inferInstance
  have hb := (ConcreteCategory.isIso_iff_bijective (HomologicalComplex.homologyMap φ n)).1 hiso
  constructor
  · rintro c hc ⟨m, j, hj⟩
    obtain ⟨z, rfl⟩ := cyc_lift (𝟭 _) A n c hc
    refine (pi_eq_zero_iff (𝟭 _) A n z).1 (hb.1 ?_)
    refine (map_pi (𝟭 _) φ n z).trans (((pi_eq_zero_iff (𝟭 _) B n _).2 ⟨m, j, ?_⟩).trans
      (map_zero _).symm)
    exact hj.trans (map_iCycles (𝟭 _) φ n z).symm
  · intro j hj
    obtain ⟨z, rfl⟩ := cyc_lift (𝟭 _) B n j hj
    obtain ⟨x, hx⟩ := hb.2 ((𝟭 (ModuleCat.{0} ℚ)).map (B.homologyπ n) z)
    obtain ⟨w, rfl⟩ := pi_surjective (𝟭 _) A n x
    refine ⟨(𝟭 (ModuleCat.{0} ℚ)).map (A.iCycles n) w, ?_, ?_⟩
    · refine (map_comp_apply (𝟭 _) (A.iCycles n) (A.d n (n + 1)) w).trans ?_
      rw [A.iCycles_d]
      rfl
    · have h := (map_pi (𝟭 _) φ n w).symm.trans hx
      rw [← sub_eq_zero, ← map_sub, pi_eq_zero_iff, map_sub, map_iCycles] at h
      exact h

/-- Presheaves of rational vector spaces, as a functor category. -/
private abbrev Pr (Z : TopCat.{0}) := (Opens Z)ᵒᵖ ⥤ ModuleCat.{0} ℚ

/-- Sheaves of rational vector spaces, as sheaves on the site of open sets. -/
private abbrev Sh (Z : TopCat.{0}) :=
  Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ)

section Presheaves

variable {Z : TopCat.{0}} {C D : CochainComplex ((Opens Z)ᵒᵖ ⥤ ModuleCat.{0} ℚ) ℕ}

/-- Evaluation of presheaves on an open set. -/
private abbrev ev (U : Opens Z) : Pr Z ⥤ ModuleCat.{0} ℚ :=
  (evaluation (Opens Z)ᵒᵖ (ModuleCat.{0} ℚ)).obj (op U)

/-- `φ` is locally a quasi-isomorphism, elementwise. -/
private structure LocQuasiIso (φ : C ⟶ D) : Prop where
  inj : ∀ (n : ℕ) (U : Opens Z) (c : (C.X n).obj (op U)), (C.d n (n + 1)).app (op U) c = 0 →
    (∃ (m : ℕ) (j : (D.X m).obj (op U)), (D.d m n).app (op U) j = (φ.f n).app (op U) c) →
    ∀ x ∈ U, ∃ (V : Opens Z) (i : V ⟶ U), x ∈ V ∧
      ∃ (m : ℕ) (b : (C.X m).obj (op V)), (C.d m n).app (op V) b = (C.X n).map i.op c
  surj : ∀ (n : ℕ) (U : Opens Z) (j : (D.X n).obj (op U)), (D.d n (n + 1)).app (op U) j = 0 →
    ∀ x ∈ U, ∃ (V : Opens Z) (i : V ⟶ U), x ∈ V ∧
      ∃ c : (C.X n).obj (op V), (C.d n (n + 1)).app (op V) c = 0 ∧
        ∃ (m : ℕ) (k : (D.X m).obj (op V)),
          (D.d m n).app (op V) k = (φ.f n).app (op V) c - (D.X n).map i.op j

private lemma res_app {P Q : Pr Z} (f : P ⟶ Q) {U V : Opens Z}
    (i : V ⟶ U) (x : P.obj (op U)) :
    f.app (op V) (P.map i.op x) = Q.map i.op (f.app (op U) x) :=
  ConcreteCategory.congr_hom (f.naturality i.op) x

variable (φ : C ⟶ D)

/-- Sheafification of presheaves of rational vector spaces. -/
private abbrev shf (Z : TopCat.{0}) :
    Pr Z ⥤ Sh Z :=
  presheafToSheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ)

private lemma isIso_sheafify_homology_iff (n : ℕ) :
    QuasiIsoAt (((shf Z).mapHomologicalComplex (.up ℕ)).map φ) n ↔
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology Z)
        (HomologicalComplex.homologyMap φ n) ∧
      Presheaf.IsLocallySurjective (Opens.grothendieckTopology Z)
        (HomologicalComplex.homologyMap φ n) := by
  rw [← GrothendieckTopology.W_iff_isLocallyBijective, GrothendieckTopology.W_iff, quasiIsoAt_iff]
  let ψ := (HomologicalComplex.shortComplexFunctor _ (.up ℕ) n).map φ
  have h := ShortComplex.mapHomologyIso_hom_naturality ψ (shf Z)
  change ShortComplex.QuasiIso ((shf Z).mapShortComplex.map ψ) ↔
    IsIso ((shf Z).map (ShortComplex.homologyMap ψ))
  rw [ShortComplex.quasiIso_iff,
    ← isIso_comp_right_iff _ (ShortComplex.mapHomologyIso _ (shf Z)).hom, h, isIso_comp_left_iff]

private lemma local_of_quasiIso [hφ : QuasiIso (((shf Z).mapHomologicalComplex (.up ℕ)).map φ)] :
    LocQuasiIso φ where
  inj n U c hc := by
    rintro ⟨m, j, hj⟩ x hx
    obtain ⟨h1, -⟩ := (isIso_sheafify_homology_iff φ n).1 (hφ.quasiIsoAt n)
    obtain ⟨z, rfl⟩ := cyc_lift (ev U) C n c hc
    have h : (HomologicalComplex.homologyMap φ n).app (op U) ((C.homologyπ n).app (op U) z) =
        (HomologicalComplex.homologyMap φ n).app (op U) 0 := by
      refine (map_pi (ev U) φ n z).trans (((pi_eq_zero_iff (ev U) D n _).2 ⟨m, j, ?_⟩).trans
        (map_zero _).symm)
      exact hj.trans (map_iCycles (ev U) φ n z).symm
    obtain ⟨V, i, hi, hxV⟩ :=
      Presheaf.equalizerSieve_mem (Opens.grothendieckTopology Z) _ _ _ h x hx
    refine ⟨V, i, hxV, ?_⟩
    have h' : (C.homologyπ n).app (op V) ((C.cycles n).map i.op z) = 0 := by
      rw [res_app]
      exact hi.trans (map_zero _)
    obtain ⟨m', b, hb⟩ := (pi_eq_zero_iff (ev V) C n _).1 h'
    exact ⟨m', b, hb.trans (res_app _ i z)⟩
  surj n U j hj x hx := by
    obtain ⟨-, h1⟩ := (isIso_sheafify_homology_iff φ n).1 (hφ.quasiIsoAt n)
    obtain ⟨z, rfl⟩ := cyc_lift (ev U) D n j hj
    obtain ⟨V, i, ⟨t, ht⟩, hxV⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology Z)
      (HomologicalComplex.homologyMap φ n) (U := op U) ((D.homologyπ n).app (op U) z) x hx
    obtain ⟨w, rfl⟩ := pi_surjective (ev V) C n t
    refine ⟨V, i, hxV, (C.iCycles n).app (op V) w, ?_, ?_⟩
    · refine (map_comp_apply (ev V) (C.iCycles n) (C.d n (n + 1)) w).trans ?_
      rw [C.iCycles_d]
      rfl
    · have h : (ev V).map (D.homologyπ n) ((ev V).map (HomologicalComplex.cyclesMap φ n) w) =
          (ev V).map (D.homologyπ n) ((D.cycles n).map i.op z) :=
        ((map_pi (ev V) φ n w).symm.trans ht).trans (res_app _ i z).symm
      rw [← sub_eq_zero, ← map_sub, pi_eq_zero_iff, map_sub, map_iCycles] at h
      obtain ⟨m, k, hk⟩ := h
      exact ⟨m, k, hk.trans (congrArg _ (res_app _ i z))⟩

private lemma quasiIso_of_local (h : LocQuasiIso φ) :
    QuasiIso (((shf Z).mapHomologicalComplex (.up ℕ)).map φ) where
  quasiIsoAt n := by
    refine (isIso_sheafify_homology_iff φ n).2 ⟨⟨fun {X} a b hab ↦ ?_⟩, ⟨fun {U} s ↦ ?_⟩⟩
    · obtain ⟨U⟩ := X
      intro x hx
      obtain ⟨w, hw⟩ := pi_surjective (ev U) C n (a - b)
      have h0 : (ev U).map (D.homologyπ n) ((ev U).map (HomologicalComplex.cyclesMap φ n) w) =
          0 := by
        rw [← map_pi, hw]
        refine (map_sub _ _ _).trans (sub_eq_zero.2 hab)
      obtain ⟨m, j, hj⟩ := (pi_eq_zero_iff (ev U) D n _).1 h0
      obtain ⟨V, i, hxV, m', b', hb'⟩ := h.inj n U ((C.iCycles n).app (op U) w)
        ((map_comp_apply (ev U) (C.iCycles n) (C.d n (n + 1)) w).trans
          (by rw [C.iCycles_d]; rfl))
        ⟨m, j, hj.trans (map_iCycles (ev U) φ n w)⟩ x hx
      refine ⟨V, i, ?_, hxV⟩
      have h1 := (pi_eq_zero_iff (ev V) C n ((C.cycles n).map i.op w)).2
        ⟨m', b', hb'.trans (res_app _ i w).symm⟩
      have h2 : (C.homology n).map i.op (a - b) = 0 := by
        rw [← hw]
        exact (res_app (C.homologyπ n) i w).symm.trans h1
      exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans h2)
    · intro x hx
      obtain ⟨z, rfl⟩ := pi_surjective (ev U) D n s
      obtain ⟨V, i, hxV, c, hc, m, k, hk⟩ := h.surj n U ((D.iCycles n).app (op U) z)
        ((map_comp_apply (ev U) (D.iCycles n) (D.d n (n + 1)) z).trans
          (by rw [D.iCycles_d]; rfl)) x hx
      obtain ⟨w, rfl⟩ := cyc_lift (ev V) C n c hc
      refine ⟨V, i, ⟨(C.homologyπ n).app (op V) w, ?_⟩, hxV⟩
      refine (map_pi (ev V) φ n w).trans (Eq.trans ?_ (res_app (D.homologyπ n) i z))
      refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((pi_eq_zero_iff (ev V) D n _).2 ⟨m, k, ?_⟩))
      rw [map_sub, map_iCycles]
      exact hk.trans (congrArg _ (res_app _ i z).symm)

/-- Restriction maps of injective sheaves are surjective. -/
private lemma surjective_of_injective (I : Sh Z) [Injective I]
    (U V : Opens Z) (i : V ⟶ U) : Function.Surjective (I.obj.map i.op) := by
  intro x
  let adj := (ModuleCat.adj ℚ).whiskerRight (Opens Z)ᵒᵖ
  let L := (Functor.whiskeringRight (Opens Z)ᵒᵖ _ _).obj (ModuleCat.free.{0} ℚ)
  have : Injective I.obj := Injective.injective_of_adjoint
    (sheafificationAdjunction (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ)) I
  have hm : Mono (L.map (yoneda.map i)) := by
    have (W : (Opens Z)ᵒᵖ) : Mono ((L.map (yoneda.map i)).app W) := by
      rw [ModuleCat.mono_iff_injective]
      exact Finsupp.mapDomain_injective (fun a b _ ↦ Subsingleton.elim (α := W.unop ⟶ V) a b)
    exact NatTrans.mono_of_mono_app _
  let h := (adj.homEquiv _ _).symm (yonedaEquiv.symm x)
  let h' := Injective.factorThru h (L.map (yoneda.map i))
  refine ⟨yonedaEquiv (adj.homEquiv _ _ h'), ?_⟩
  have h2 : yoneda.map i ≫ adj.homEquiv _ _ h' = yonedaEquiv.symm x := by
    rw [← adj.homEquiv_naturality_left, Injective.comp_factorThru, Equiv.apply_symm_apply]
  have h3 := yonedaEquiv_naturality (adj.homEquiv _ _ h') i
  rw [h2, Equiv.apply_symm_apply] at h3
  exact h3

end Presheaves

section Constant

variable {Z Y : TopCat.{0}}

/-- The constant sheaf `ℚ`. -/
private abbrev cst (Z : TopCat.{0}) : Sh Z :=
  (constantSheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)

private abbrev cAdj (Z : TopCat.{0}) := constantSheafAdj (Opens.grothendieckTopology Z)
  (ModuleCat.{0} ℚ) (isTerminalTop (α := Opens Z))

private abbrev sAdj (Z : TopCat.{0}) :=
  sheafificationAdjunction (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ)

/-- The global section given by a morphism out of the constant sheaf. -/
private def el {F : Sh Z} (f : cst Z ⟶ F) : F.obj.obj (op ⊤) :=
  ((cAdj Z).homEquiv (ModuleCat.of ℚ ℚ) F f).hom (1 : ℚ)

private lemma el_comp {F F' : Sh Z} (f : cst Z ⟶ F) (h : F ⟶ F') :
    el (f ≫ h) = h.hom.app (op ⊤) (el f) := by
  rw [el, (cAdj Z).homEquiv_naturality_right]
  rfl

private lemma el_injective {F : Sh Z} :
    Function.Injective (el : (cst Z ⟶ F) → _) := fun _ _ h ↦
  ((cAdj Z).homEquiv _ _).injective (ModuleCat.hom_ext (LinearMap.ext_ring h))

private lemma el_surjective {F : Sh Z} :
    Function.Surjective (el : (cst Z ⟶ F) → _) := by
  intro x
  refine ⟨((cAdj Z).homEquiv (ModuleCat.of ℚ ℚ) F).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x)), ?_⟩
  rw [el, Equiv.apply_symm_apply]
  exact one_smul ℚ x

private lemma el_sub {F : Sh Z} (f f' : cst Z ⟶ F) :
    el (f - f') = el f - el f' := by
  simp only [el, Adjunction.homEquiv_unit]
  rfl

private lemma el_zero {F : Sh Z} : el (0 : cst Z ⟶ F) = 0 := by
  simpa using el_sub (0 : cst Z ⟶ F) 0

/-- The global section of the sheafification given by a morphism of presheaves. -/
private lemma el_map {C : Pr Z}
    (ψ : (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ C) :
    el (F := (shf Z).obj C) ((shf Z).map ψ) =
      ((sAdj Z).unit.app C).app (op ⊤) (ψ.app (op ⊤) (1 : ℚ)) := by
  have h' : ((sAdj Z).homEquiv _ _) ((shf Z).map ψ) = ψ ≫ (sAdj Z).unit.app C :=
    ((sAdj Z).homEquiv_unit _ _ _).trans ((sAdj Z).unit.naturality ψ).symm
  have h : (cAdj Z).homEquiv (ModuleCat.of ℚ ℚ) ((shf Z).obj C) ((shf Z).map ψ) =
      (constantPresheafAdj (ModuleCat.{0} ℚ) (isTerminalTop (α := Opens Z))).homEquiv _ _
        (ψ ≫ (sAdj Z).unit.app C) := by
    rw [← h']
    exact DFunLike.congr_fun (congrFun (congrFun (Adjunction.comp_homEquiv
      (constantPresheafAdj (ModuleCat.{0} ℚ) (isTerminalTop (α := Opens Z))) (sAdj Z)) _) _) _
  rw [el, h, Adjunction.homEquiv_unit]
  rfl

variable (g : Z ⟶ Y)

private abbrev pAdj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) g

/-- The comparison of constant sheaves, fixed by the global-section adjunctions. -/
private def cIso : (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g).obj (cst Y) ≅ cst Z :=
  (((cAdj Y).comp (pAdj g)).leftAdjointUniq (cAdj Z)).app (ModuleCat.of ℚ ℚ)

private lemma el_cIso {F : Sh Y}
    {I : Sh Z} (f : cst Y ⟶ F)
    (t : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).obj I) :
    el ((cIso g).inv ≫ (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g).map f ≫
      ((pAdj g).homEquiv _ _).symm t) = t.hom.app (op ⊤) (el f) := by
  rw [← (pAdj g).homEquiv_naturality_left_symm, ← el_comp, el_comp]
  have h := ((cAdj Z).homEquiv_leftAdjointUniq_hom_app ((cAdj Y).comp (pAdj g))
    (ModuleCat.of ℚ ℚ))
  have h' := ((cAdj Y).comp (pAdj g)).homEquiv_unit (X := ModuleCat.of ℚ ℚ) (Y := I)
    (f := ((pAdj g).homEquiv _ _).symm (f ≫ t))
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at h'
  have h3 := congrArg (fun r : ModuleCat.of ℚ ℚ ⟶ _ ↦ r.hom (1 : ℚ)) h
  have h4 := congrArg (fun r : ModuleCat.of ℚ ℚ ⟶ _ ↦ r.hom (1 : ℚ)) h'
  exact (congrArg _ h3).trans h4.symm

end Constant

section Main

variable {Z Y : TopCat.{0}}

/-- `C` is locally a resolution of the constant presheaf `ℚ`. -/
private structure LocResolution {Z : TopCat.{0}}
    (C : CochainComplex ((Opens Z)ᵒᵖ ⥤ ModuleCat.{0} ℚ) ℕ)
    (ε : (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ C.X 0) : Prop where
  zero : ε ≫ C.d 0 1 = 0
  inj : ∀ (U : Opens Z), (U : Set Z).Nonempty → Function.Injective (ε.app (op U))
  exact_zero : ∀ (U : Opens Z) (s : (C.X 0).obj (op U)), (C.d 0 1).app (op U) s = 0 →
    ∀ x ∈ U, ∃ (V : Opens Z) (i : V ⟶ U), x ∈ V ∧
      ∃ c : ℚ, (C.X 0).map i.op s = ε.app (op V) c
  exact_succ : ∀ (q : ℕ) (U : Opens Z) (s : (C.X (q + 1)).obj (op U)),
    (C.d (q + 1) (q + 2)).app (op U) s = 0 →
    ∀ x ∈ U, ∃ (V : Opens Z) (i : V ⟶ U), x ∈ V ∧
      ∃ t : (C.X q).obj (op V), (C.d q (q + 1)).app (op V) t = (C.X (q + 1)).map i.op s

private lemma subsingleton_single {K : Pr Z} (n : ℕ) (hn : n ≠ 0) (U : Opens Z) :
    Subsingleton ((((HomologicalComplex.single _ (.up ℕ) 0).obj K).X n).obj (op U)) :=
  ModuleCat.subsingleton_of_isZero
    ((ev U).map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 K n hn))

private lemma aug_local {C : CochainComplex ((Opens Z)ᵒᵖ ⥤ ModuleCat.{0} ℚ) ℕ}
    {ε : (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ C.X 0}
    (h : LocResolution C ε) : LocQuasiIso (augNat ε h.zero) := by
  let K : Pr Z := (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ)
  let s := HomologicalComplex.singleObjXSelf (.up ℕ) 0 K
  have hf : (augNat ε h.zero).f 0 = s.hom ≫ ε := by simp [augNat, s, K]
  constructor
  · rintro (_ | n) U c hc ⟨m, j, hj⟩ x hx
    · have h1 : ε.app (op U) (s.hom.app (op U) c) = 0 := by
        rw [C.shape m 0 (by simp), hf] at hj
        exact hj.symm
      have h2 : s.hom.app (op U) c = 0 := h.inj U ⟨x, hx⟩ (h1.trans (map_zero _).symm)
      have h3 : c = 0 := by
        have h4 : s.inv.app (op U) (s.hom.app (op U) c) = c :=
          (map_comp_apply (ev U) s.hom s.inv c).trans (by rw [s.hom_inv_id, (ev U).map_id]; rfl)
        rw [← h4, h2, map_zero]
      exact ⟨U, 𝟙 U, hx, 0, 0, by rw [h3, map_zero, map_zero]⟩
    · have := subsingleton_single (K := K) (n + 1) (by simp) U
      exact ⟨U, 𝟙 U, hx, 0, 0, by rw [Subsingleton.elim c 0, map_zero, map_zero]⟩
  · rintro (_ | n) U j hj x hx
    · obtain ⟨V, i, hxV, c, hc⟩ := h.exact_zero U j hj x hx
      have := subsingleton_single (K := K) 1 (by simp) V
      refine ⟨V, i, hxV, s.inv.app (op V) c, Subsingleton.elim _ _, 0, 0, ?_⟩
      have h4 : ((augNat ε h.zero).f 0).app (op V) (s.inv.app (op V) c) = ε.app (op V) c := by
        rw [hf]
        refine (map_comp_apply (ev V) s.inv (s.hom ≫ ε) c).trans ?_
        rw [s.inv_hom_id_assoc]
        rfl
      rw [map_zero]
      exact (sub_eq_zero.2 (h4.trans hc.symm)).symm
    · obtain ⟨V, i, hxV, t, ht⟩ := h.exact_succ n U j hj x hx
      refine ⟨V, i, hxV, 0, map_zero _, n, -t, ?_⟩
      rw [map_neg, ht, map_zero, zero_sub]

private lemma quasiIso_unit {C : CochainComplex ((Opens Z)ᵒᵖ ⥤ ModuleCat.{0} ℚ) ℕ}
    {ε : (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ C.X 0}
    (h : LocResolution C ε)
    (h' : (shf Z).map ε ≫ (((shf Z).mapHomologicalComplex (.up ℕ)).obj C).d 0 1 = 0) :
    QuasiIso (augNat (S := ((shf Z).mapHomologicalComplex (.up ℕ)).obj C) ((shf Z).map ε) h') := by
  have := quasiIso_of_local _ (aug_local h)
  have e : augNat (S := ((shf Z).mapHomologicalComplex (.up ℕ)).obj C) ((shf Z).map ε) h' =
      (HomologicalComplex.singleMapHomologicalComplex (shf Z) (.up ℕ) 0).inv.app _ ≫
        ((shf Z).mapHomologicalComplex (.up ℕ)).map (augNat ε h.zero) := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    simp [augNat]
  rw [e]
  infer_instance

/-- The section of a sheafified presheaf given by a section of the presheaf, as a morphism. -/
private def fc (C : Pr Z) (c : C.obj (op ⊤)) : cst Z ⟶ (shf Z).obj C :=
  (el_surjective (((sAdj Z).unit.app C).app (op ⊤) c)).choose

private lemma el_fc (C : Pr Z) (c : C.obj (op ⊤)) :
    el (fc C c) = ((sAdj Z).unit.app C).app (op ⊤) c :=
  (el_surjective (((sAdj Z).unit.app C).app (op ⊤) c)).choose_spec

private lemma fc_comp {C D : Pr Z} (ψ : C ⟶ D) (c : C.obj (op ⊤)) :
    fc C c ≫ (shf Z).map ψ = fc D (ψ.app (op ⊤) c) := by
  apply el_injective
  rw [el_comp, el_fc, el_fc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((sAdj Z).unit.naturality ψ) (op ⊤)).symm c

private lemma fc_zero (C : Pr Z) : fc C 0 = 0 :=
  el_injective (by rw [el_fc, el_zero, map_zero])

variable {C : CochainComplex ((Opens Z)ᵒᵖ ⥤ ModuleCat.{0} ℚ) ℕ}
  {I : CochainComplex (Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ)) ℕ}

/-- The morphism to the underlying presheaves adjoint to a morphism from the sheafification. -/
private def toForget (ι : ((shf Z).mapHomologicalComplex (.up ℕ)).obj C ⟶ I) :
    C ⟶ ((sheafToPresheaf _ _).mapHomologicalComplex (.up ℕ)).obj I where
  f m := (sAdj Z).unit.app (C.X m) ≫ (ι.f m).hom
  comm' i j _ := by
    have h := congrArg (fun r ↦ (sAdj Z).unit.app (C.X i) ≫ r.hom) (ι.comm i j)
    have h' := (sAdj Z).unit.naturality (C.d i j)
    refine (Category.assoc _ _ _).trans (h.trans ?_)
    change (sAdj Z).unit.app (C.X i) ≫ ((shf Z).map (C.d i j)).hom ≫ (ι.f j).hom = _
    exact (reassoc_of% h') _ |>.symm

private lemma toForget_local (ι : ((shf Z).mapHomologicalComplex (.up ℕ)).obj C ⟶ I)
    [QuasiIso ι] : LocQuasiIso (toForget ι) := by
  let κ : ((shf Z).mapHomologicalComplex (.up ℕ)).obj
      (((sheafToPresheaf _ _).mapHomologicalComplex (.up ℕ)).obj I) ⟶ I :=
    { f := fun m ↦ (sAdj Z).counit.app (I.X m)
      comm' := fun i j _ ↦ ((sAdj Z).counit.naturality (I.d i j)).symm }
  have hκ (m : ℕ) : IsIso (κ.f m) := by
    change IsIso ((sAdj Z).counit.app (I.X m))
    infer_instance
  have : IsIso κ := HomologicalComplex.Hom.isIso_of_components _
  have h : ((shf Z).mapHomologicalComplex (.up ℕ)).map (toForget ι) ≫ κ = ι := by
    ext1 m
    change (shf Z).map ((sAdj Z).unit.app (C.X m) ≫ (ι.f m).hom) ≫
      (sAdj Z).counit.app (I.X m) = ι.f m
    have h1 := (sAdj Z).homEquiv_counit (X := C.X m) (Y := I.X m)
      (g := (sAdj Z).homEquiv _ _ (ι.f m))
    rw [Equiv.symm_apply_apply, (sAdj Z).homEquiv_unit] at h1
    exact h1.symm
  have : QuasiIso (((shf Z).mapHomologicalComplex (.up ℕ)).map (toForget ι)) := by
    have : QuasiIso (((shf Z).mapHomologicalComplex (.up ℕ)).map (toForget ι) ≫ κ) := by
      rw [h]
      infer_instance
    exact quasiIso_of_comp_right _ κ
  exact local_of_quasiIso _

private lemma exact_add (A : CochainComplex (ModuleCat.{0} ℚ) ℕ) {n : ℕ} {x y : A.X n}
    (hx : ∃ (m : ℕ) (b : A.X m), A.d m n b = x) (hy : ∃ (m : ℕ) (b : A.X m), A.d m n b = y) :
    ∃ (m : ℕ) (b : A.X m), A.d m n b = x + y := by
  obtain ⟨m, b, rfl⟩ := hx
  obtain ⟨m', b', rfl⟩ := hy
  by_cases h : m + 1 = n
  · by_cases h' : m' + 1 = n
    · obtain rfl : m = m' := by lia
      exact ⟨m, b + b', map_add _ _ _⟩
    · exact ⟨m, b, by rw [A.shape m' n (by simpa using h')]; exact (add_zero _).symm⟩
  · exact ⟨m', b', by rw [A.shape m n (by simpa using h)]; exact (zero_add _).symm⟩

variable (g : Z ⟶ Y) [(TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g).Additive]
  {CY : CochainComplex ((Opens Y)ᵒᵖ ⥤ ModuleCat.{0} ℚ) ℕ}
  (ψ : ∀ m, CY.X m ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).obj (I.X m)).obj)
  (hψ : ∀ i j, ψ i ≫ ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).map (I.d i j)).hom =
    CY.d i j ≫ ψ j)

/-- The morphism of complexes adjoint to a family of morphisms of presheaves. -/
private def tr : ((TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g).mapHomologicalComplex (.up ℕ)).obj
    (((shf Y).mapHomologicalComplex (.up ℕ)).obj CY) ⟶ I where
  f m := ((pAdj g).homEquiv _ _).symm (((sAdj Y).homEquiv _ _).symm (ψ m))
  comm' i j _ := by
    let P (k : ℕ) := (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).obj (I.X k)
    have h : ((sAdj Y).homEquiv (CY.X i) (P i)).symm (ψ i) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).map (I.d i j) =
          (shf Y).map (CY.d i j) ≫ ((sAdj Y).homEquiv (CY.X j) (P j)).symm (ψ j) :=
      ((sAdj Y).homEquiv_naturality_right_symm _ _).symm.trans
        ((congrArg _ (hψ i j)).trans ((sAdj Y).homEquiv_naturality_left_symm _ _))
    exact ((pAdj g).homEquiv_naturality_right_symm _ _).symm.trans
      ((congrArg _ h).trans ((pAdj g).homEquiv_naturality_left_symm _ _))

private lemma el_tr (m : ℕ) (c : (CY.X m).obj (op ⊤)) :
    el ((cIso g).inv ≫ (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g).map (fc (CY.X m) c) ≫
      (tr g ψ hψ).f m) = (ψ m).app (op ⊤) c := by
  refine (el_cIso g (fc (CY.X m) c) (((sAdj Y).homEquiv (CY.X m)
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).obj (I.X m))).symm (ψ m))).trans ?_
  rw [el_fc]
  have h := (sAdj Y).homEquiv_unit (f := ((sAdj Y).homEquiv (CY.X m)
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).obj (I.X m))).symm (ψ m))
  rw [Equiv.apply_symm_apply] at h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⊤)) c).symm

variable [PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g)]
  [PreservesFiniteColimits (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g)]
  [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℚ))]
  [HasDerivedCategory.{w'} (Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ))]

private theorem pull_bijective_of_model
    (εZ : (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ C.X 0)
    (εY : (Functor.const (Opens Y)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ CY.X 0)
    (γ : ∀ m, CY.X m ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{0} ℚ) g).obj (C.X m))
    (hγd : ∀ i j, γ i ≫ (TopCat.Presheaf.pushforward (ModuleCat.{0} ℚ) g).map (C.d i j) =
      CY.d i j ≫ γ j)
    (hγ : (γ 0).app (op ⊤) (εY.app (op ⊤) (1 : ℚ)) = εZ.app (op ⊤) (1 : ℚ))
    (locZ : LocResolution C εZ) (locY : LocResolution CY εY)
    (globZ : ∀ (I : CochainComplex (Sh Z) ℕ), (∀ (q : ℕ) (U V : Opens Z) (i : V ⟶ U),
      Function.Surjective ((I.X q).obj.map i.op)) →
      ∀ φ : C ⟶ ((sheafToPresheaf _ _).mapHomologicalComplex _).obj I, LocQuasiIso φ →
        QuasiIso (((ev ⊤).mapHomologicalComplex (.up ℕ)).map φ))
    (globY : ∀ (I : CochainComplex (Sh Y) ℕ), (∀ (q : ℕ) (U V : Opens Y) (i : V ⟶ U),
      Function.Surjective ((I.X q).obj.map i.op)) →
      ∀ φ : CY ⟶ ((sheafToPresheaf _ _).mapHomologicalComplex _).obj I, LocQuasiIso φ →
        QuasiIso (((ev ⊤).mapHomologicalComplex (.up ℕ)).map φ))
    (hinj : ∀ (m : ℕ) (c : (CY.X m).obj (op ⊤)), (CY.d m (m + 1)).app (op ⊤) c = 0 →
      (∃ (k : ℕ) (b : (C.X k).obj (op ⊤)), (C.d k m).app (op ⊤) b = (γ m).app (op ⊤) c) →
      ∃ (k : ℕ) (b : (CY.X k).obj (op ⊤)), (CY.d k m).app (op ⊤) b = c)
    (hsurj : ∀ (m : ℕ) (c' : (C.X m).obj (op ⊤)), (C.d m (m + 1)).app (op ⊤) c' = 0 →
      ∃ c : (CY.X m).obj (op ⊤), (CY.d m (m + 1)).app (op ⊤) c = 0 ∧
        ∃ (k : ℕ) (b : (C.X k).obj (op ⊤)), (C.d k m).app (op ⊤) b + c' = (γ m).app (op ⊤) c)
    (n : ℤ) :
    Function.Bijective (pull (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g) (cIso g) n) := by
  obtain ⟨J, hJ, ιY, _⟩ := exists_injective_nat (((shf Y).mapHomologicalComplex (.up ℕ)).obj CY)
  obtain ⟨I, hI, ιZ, _⟩ := exists_injective_nat (((shf Z).mapHomologicalComplex (.up ℕ)).obj C)
  have gY := globY J (fun q U V i ↦ surjective_of_injective (J.X q) U V i) _ (toForget_local ιY)
  have gZ := globZ I (fun q U V i ↦ surjective_of_injective (I.X q) U V i) _ (toForget_local ιZ)
  have qY := quasiIso_elements (((ev ⊤).mapHomologicalComplex (.up ℕ)).map (toForget ιY))
  have qZ := quasiIso_elements (((ev ⊤).mapHomologicalComplex (.up ℕ)).map (toForget ιZ))
  let ψ (m : ℕ) : CY.X m ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).obj (I.X m)).obj :=
    γ m ≫ (TopCat.Presheaf.pushforward (ModuleCat.{0} ℚ) g).map ((toForget ιZ).f m)
  have hψ (i j : ℕ) : ψ i ≫ ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).map (I.d i j)).hom =
      CY.d i j ≫ ψ j := by
    have h1 := congrArg (TopCat.Presheaf.pushforward (ModuleCat.{0} ℚ) g).map
      ((toForget ιZ).comm i j)
    rw [Functor.map_comp, Functor.map_comp] at h1
    refine (Category.assoc _ _ _).trans ((congrArg (γ i ≫ ·) h1).trans ?_)
    exact ((reassoc_of% (hγd i j)) _)
  have dY {m m' : ℕ} (c : (CY.X m).obj (op ⊤)) :
      fc (CY.X m) c ≫ (((shf Y).mapHomologicalComplex (.up ℕ)).obj CY).d m m' =
        fc (CY.X m') ((CY.d m m').app (op ⊤) c) := fc_comp _ _
  have ηY : (shf Y).map εY = fc (CY.X 0) (εY.app (op ⊤) (1 : ℚ)) :=
    el_injective (by rw [el_map, el_fc])
  have h₀Y : (shf Y).map εY ≫ (((shf Y).mapHomologicalComplex (.up ℕ)).obj CY).d 0 1 = 0 :=
    ((shf Y).map_comp _ _).symm.trans (by rw [locY.zero, Functor.map_zero])
  have h₀Z : (shf Z).map εZ ≫ (((shf Z).mapHomologicalComplex (.up ℕ)).obj C).d 0 1 = 0 :=
    ((shf Z).map_comp _ _).symm.trans (by rw [locZ.zero, Functor.map_zero])
  have h₀I : ((shf Z).map εZ ≫ ιZ.f 0) ≫ I.d 0 1 = 0 := by
    rw [Category.assoc, ιZ.comm, reassoc_of% h₀Z, zero_comp]
  have := quasiIso_unit locY h₀Y
  have := quasiIso_unit locZ h₀Z
  have : QuasiIso (augNat ((shf Z).map εZ ≫ ιZ.f 0) h₀I) := by
    have h1 : augNat ((shf Z).map εZ ≫ ιZ.f 0) h₀I = augNat ((shf Z).map εZ) h₀Z ≫ ιZ := by
      apply HomologicalComplex.from_single_hom_ext
      simp [augNat]
    rw [h1]
    infer_instance
  have hφ {m : ℕ} (c : (C.X m).obj (op ⊤)) :
      ((toForget ιZ).f m).app (op ⊤) c = (ιZ.f m).hom.app (op ⊤) (el (fc (C.X m) c)) := by
    rw [el_fc]
    rfl
  have eqd {W : TopCat.{0}} {K : CochainComplex (Sh W) ℕ} {k m : ℕ} (x : (K.X k).obj.obj (op ⊤)) :
      ∃ t : cst W ⟶ K.X k, el (t ≫ K.d k m) = (K.d k m).hom.app (op ⊤) x := by
    obtain ⟨t, rfl⟩ := el_surjective x
    exact ⟨t, el_comp _ _⟩
  refine pull_bijective_nat (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g) (cIso g) ιY (tr g ψ hψ)
    _ h₀Y _ h₀I ?_ (fun m f ↦ ∃ c : (CY.X m).obj (op ⊤), (CY.d m (m + 1)).app (op ⊤) c = 0 ∧
      f = fc (CY.X m) c) ?_ ?_ ?_ n
  · apply el_injective
    rw [ηY, el_tr, el_comp, el_map]
    change _ = ((toForget ιZ).f 0).app (op ⊤) ((γ 0).app (op ⊤) _)
    rw [hγ]
    rfl
  · intro m f' hf'
    have h1 : (J.d m (m + 1)).hom.app (op ⊤) (el f') = 0 := by rw [← el_comp, hf', el_zero]
    obtain ⟨c, hc, k, j, hj⟩ := (qY m).2 (el f') h1
    obtain ⟨t, ht⟩ := eqd (m := m) j
    refine ⟨_, ⟨c, hc, rfl⟩, (dY c).trans ((congrArg _ hc).trans (fc_zero _)), k, t,
      el_injective ?_⟩
    rw [ht, el_sub, el_comp, el_fc]
    exact hj
  · intro m f' hf'
    have h1 : (I.d m (m + 1)).hom.app (op ⊤) (el f') = 0 := by rw [← el_comp, hf', el_zero]
    obtain ⟨c', hc', h2⟩ := (qZ m).2 (el f') h1
    obtain ⟨c, hc, k, b, hb⟩ := hsurj m c' hc'
    have h3 : (I.d k m).hom.app (op ⊤) (((toForget ιZ).f k).app (op ⊤) b) =
        ((toForget ιZ).f m).app (op ⊤) ((γ m).app (op ⊤) c) -
          ((toForget ιZ).f m).app (op ⊤) c' := by
      have h5 : (I.d k m).hom.app (op ⊤) (((toForget ιZ).f k).app (op ⊤) b) =
          ((toForget ιZ).f m).app (op ⊤) ((C.d k m).app (op ⊤) b) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app ((toForget ιZ).comm k m) (op ⊤)) b
      rw [h5]
      exact eq_sub_of_add_eq ((map_add _ _ _).symm.trans (congrArg _ hb))
    obtain ⟨k', j, hj⟩ := exact_add (((ev ⊤).mapHomologicalComplex (.up ℕ)).obj
      (((sheafToPresheaf _ _).mapHomologicalComplex (.up ℕ)).obj I)) ⟨k, _, h3⟩ h2
    obtain ⟨t, ht⟩ := eqd (m := m) j
    refine ⟨fc (CY.X m) c, (dY c).trans ((congrArg _ hc).trans (fc_zero _)), k', t, el_injective ?_⟩
    rw [ht, el_sub, el_tr]
    exact hj.trans (sub_add_sub_cancel _ _ _)
  · rintro m _ ⟨c, hc, rfl⟩ - ⟨k, t, ht⟩
    have h1 : (I.d k m).hom.app (op ⊤) (el t) =
        ((toForget ιZ).f m).app (op ⊤) ((γ m).app (op ⊤) c) := by
      rw [← el_comp, ht, el_tr]
      rfl
    have h2 : (C.d m (m + 1)).app (op ⊤) ((γ m).app (op ⊤) c) = 0 := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hγd m (m + 1)) (op ⊤)) c).trans ?_
      refine (congrArg ((γ (m + 1)).app (op ⊤)) hc).trans (map_zero _)
    obtain ⟨k', b, hb⟩ := hinj m c hc ((qZ m).1 _ h2 ⟨k, _, h1⟩)
    exact ⟨k', fc _ b, (dY b).trans (congrArg _ hb)⟩

end Main

section Final

open CochainModel

attribute [local instance] HasDerivedCategory.standard

/-- **Comparison of constant-sheaf cohomology through a cochain model.** Suppose that `CZ` and `CY`
are complexes of presheaves of rational vector spaces that locally resolve the constant presheaf
`ℚ` and compute global sections of every locally quasi-isomorphic complex of flasque sheaves. If a
morphism `CY ⟶ g_* CZ` over `g` compatible with the units is a quasi-isomorphism on global
sections, then pullback along `g` is bijective on rational cohomology. -/
private theorem bijective_of_cochain_model {Z Y : TopCat.{0}} (g : Z ⟶ Y)
    (CZ : CochainComplex (Psh Z) ℕ) (CY : CochainComplex (Psh Y) ℕ)
    (εZ : (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ CZ.X 0)
    (εY : (Functor.const (Opens Y)ᵒᵖ).obj (ModuleCat.of ℚ ℚ) ⟶ CY.X 0)
    (γ : CY ⟶ ((TopCat.Presheaf.pushforward (ModuleCat.{0} ℚ) g).mapHomologicalComplex _).obj CZ)
    (hγ : ∀ (U : Opens Y) (c : ℚ), (γ.f 0).app (op U) (εY.app (op U) c) =
      εZ.app (op ((Opens.map g).obj U)) c)
    (locZ : IsLocalResolution CZ εZ) (locY : IsLocalResolution CY εY)
    (globZ : IsGlobal CZ) (globY : IsGlobal CY)
    (hiso : QuasiIso ((((evaluation (Opens Y)ᵒᵖ (ModuleCat.{0} ℚ)).obj
      (op (⊤ : Opens Y))).mapHomologicalComplex (ComplexShape.up ℕ)).map γ)) (n : ℤ) :
    Function.Bijective
      (MathlibExt.AlgebraicGeometry.BettiFunctoriality.cohomologyPullback g n) := by
  have hq := quasiIso_elements ((((evaluation (Opens Y)ᵒᵖ (ModuleCat.{0} ℚ)).obj
    (op (⊤ : Opens Y))).mapHomologicalComplex (ComplexShape.up ℕ)).map γ)
  have key := pull_bijective_of_model g εZ εY (fun m ↦ γ.f m) (fun i j ↦ γ.comm i j) (hγ ⊤ 1)
    ⟨locZ.zero, locZ.inj, locZ.exact_zero, locZ.exact_succ⟩
    ⟨locY.zero, locY.inj, locY.exact_zero, locY.exact_succ⟩
    (fun I hI φ hφ ↦ globZ I hI φ ⟨hφ.inj, hφ.surj⟩)
    (fun I hI φ hφ ↦ globY I hI φ ⟨hφ.inj, hφ.surj⟩)
    (fun m c hc hb ↦ (hq m).1 c hc hb)
    (fun m c' hc' ↦ by
      obtain ⟨c, hc, k, b, hb⟩ := (hq m).2 c' hc'
      exact ⟨c, hc, k, b, eq_sub_iff_add_eq.1 hb⟩) n
  have h : (MathlibExt.AlgebraicGeometry.BettiFunctoriality.cohomologyPullback g n : _ → _) =
      pull (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) g) (cIso g) n := by
    funext a
    exact MathlibExt.AlgebraicGeometry.BettiFunctoriality.cohomologyPullback_apply g n a
  rw [h]
  exact key

end Final

end ComplexTorusBorelComparison.SheafCohomology

namespace ComplexTorusBorelComparison

open CategoryTheory MathlibExt.AlgebraicGeometry.BettiFunctoriality

/-- A map of spaces with bases of contractible open sets which is an isomorphism on singular
homology with all coefficients is bijective on the rational cohomology of the constant sheaf. -/
private theorem bijective_cohomologyPullback {Z Y : TopCat.{0}} (g : Z ⟶ Y)
    (hZ : HasContractibleBasis Z) (hY : HasContractibleBasis Y)
    (hg : ∀ R : AddCommGrpCat.{0}, QuasiIso
      (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{0}).obj R).map g)) (n : ℤ) :
    Function.Bijective (cohomologyPullback g n) :=
  SheafCohomology.bijective_of_cochain_model g _ _ _ _ (SingularCochains.singularPull g)
    (SingularCochains.singularPull_unit g) (SingularCochains.singular_local hZ)
    (SingularCochains.singular_local hY) (SingularCochains.singular_global Z)
    (SingularCochains.singular_global Y) (SingularCochains.singularPull_quasiIso g hg) n

end ComplexTorusBorelComparison

end

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ComplexTorusBorelComparisonWanted

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ComplexTorusTorsors
open MathlibExt.AlgebraicGeometry.BettiFunctoriality
open ComplexTorusBorelComparison

/-- **Borel comparison for $\mathbb{G}_m$-torsors over complex varieties.** Let $X$ and $Y$ be
complex varieties (separated, of finite type and geometrically reduced over $\mathbb{C}$), $A$ an
action of $\mathbb{G}_m = \operatorname{Spec} \mathbb{C}[T, T^{-1}]$ on $X$ and $q : X \to Y$ a
$\mathbb{G}_m$-torsor for $A$ (`TorusTorsor`: $q$ is invariant, smooth and surjective,
$(g, x) \mapsto (x, g x)$ is an isomorphism onto $X \times_Y X$, and the induced action of
$\mathbb{C}^\times$ on the complex points of $X$ is continuous). Then for every $n \in \mathbb{Z}$,
pullback along the canonical map from the Borel model of the homotopy quotient of
$X(\mathbb{C})$ by $\mathbb{C}^\times$ (the realization of the diagonal of the singular sets of the
bar construction) to $Y(\mathbb{C})$ is bijective on degree-$n$ rational cohomology, the cohomology
of the constant sheaf $\mathbb{Q}$. -/
public theorem free_torus_quotient_comparison (X Y : ComplexScheme)
    [IsComplexVariety X] [IsComplexVariety Y] (A : CategoryTheory.ModObj Gm X) (q : X ⟶ Y)
    [T : TorusTorsor A q] (n : ℤ) :
    Function.Bijective (cohomologyPullback (borelQuotientMap A q) n) := by
  let := T.mulAction
  have := T.continuousAction
  exact bijective_cohomologyPullback _ (RealizationContraction.realization_basis _)
    (AnalyticTopology.space_basis Y) (BorelHomology.quasiIso_borelToQuotient
      ⟨quotientInvariant A q, AnalyticTopology.torsor_free A q,
        AnalyticTopology.torsor_division A q, LocalSections.torsor_local_sections A q⟩) n

end WantedExt.AlgebraicGeometry.ComplexTorusBorelComparisonWanted
