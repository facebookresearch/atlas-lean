/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidGenericCopies
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleAlgebraic
import MathlibExt.AlgebraicGeometry.PerfectoidFieldPairs
import MathlibExt.RingTheory.UniformTatePair
import Mathlib.RingTheory.Polynomial.SeparableDegree
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Roots in a complete field with a dense algebraic subfield

Let `L ⟶ T ⟶ P` be maps of affine perfectoids, where `L` is an algebraically closed valued field
pair and the image of the ring of `T` in `L` is a field whose integral elements come from the plus
ring of `T`. Suppose that this image contains every root in `L` of the monic polynomials over the
ring of `P` whose discriminant has nonzero image, and that its elements are limits of elements of
`L` algebraic over the image of the ring of `P`. Then the image in `L` of every monic polynomial of
positive degree over the ring of `T` has a root in the image of this ring.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory Polynomial
open AffinePerfectoidVSite MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

/-- The discriminant of a monic polynomial does not vanish where the polynomial is separable. -/
private theorem map_discr_ne_zero {P K : Type*} [CommRing P] [Field K] (φ : P →+* K) {F : P[X]}
    (hF : F.Monic) (h : (F.map φ).Separable) : φ F.discr ≠ 0 := by
  have : Nontrivial P := φ.domain_nontrivial
  obtain hd | hd := Nat.eq_zero_or_pos F.natDegree
  · rw [eq_one_of_monic_natDegree_zero hF hd, ← C_1, discr_C, map_one]
    exact one_ne_zero
  intro h0
  have h1 := congrArg φ (resultant_deriv (natDegree_pos_iff_degree_pos.1 hd))
  rw [map_mul, h0, mul_zero, ← resultant_map_map, ← derivative_map] at h1
  obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le ((natDegree_derivative_le (F.map φ)).trans
    (Nat.sub_le_sub_right (hF.natDegree_map φ).le 1) : _ ≤ F.natDegree - 1)
  rw [hd', resultant_add_right_deg _ _ _ _ _ le_rfl, ← hF.natDegree_map φ,
    (hF.map φ).coeff_natDegree, one_pow, one_mul] at h1
  exact resultant_ne_zero _ _ h h1

/-- A perfect subfield that contains the roots of separable monic polynomials over a subring
contains the elements algebraic over that subring. -/
private theorem mem_of_isAlgebraic {P K : Type*} [CommRing P] [Field K] [IsAlgClosed K]
    [CharP K p] (φ : P →+* K) (E : Subfield K) (hφ : ∀ a, φ a ∈ E) (hp : ∀ x, x ^ p ∈ E → x ∈ E)
    (hroot : ∀ F : P[X], F.Monic → φ F.discr ≠ 0 → ∀ r, (F.map φ).eval r = 0 → r ∈ E)
    {r : K} (hr : IsAlgebraic φ.range r) : r ∈ E := by
  let k := FractionRing φ.range
  let _ : Algebra k K := FractionRing.liftAlgebra φ.range K
  have : IsScalarTower φ.range k K := FractionRing.isScalarTower_liftAlgebra _ _
  have : CharP k p := ((algebraMap k K).charP_iff (algebraMap k K).injective p).2 ‹_›
  have hr := ((IsFractionRing.isAlgebraic_iff φ.range k K).1 hr).isIntegral
  obtain ⟨g, hg, m, hm⟩ := (minpoly.irreducible hr).hasSeparableContraction p
  let y := r ^ p ^ m
  have hy : aeval y g = 0 := by
    rw [← expand_aeval, hm, minpoly.aeval]
  suffices y ∈ E by
    clear hm hy
    induction m with
    | zero => simpa [y] using this
    | succ m ih => exact ih (hp _ (by rwa [← pow_mul, ← pow_succ]))
  let H := minpoly k y
  have hH : H.Separable := hg.of_dvd (minpoly.dvd k y hy)
  have hyi : IsIntegral k y := hr.pow _
  have hHm : H.Monic := minpoly.monic hyi
  let d := IsLocalization.commonDenom (nonZeroDivisors φ.range) H.support H.coeff
  have hd : algebraMap φ.range K d ≠ 0 := fun h ↦
    nonZeroDivisors.ne_zero d.2 (Subtype.ext h)
  have hdE (a : φ.range) : algebraMap φ.range K a ∈ E := by
    obtain ⟨_, x, rfl⟩ := a
    exact hφ x
  have hS : (H.scaleRoots (algebraMap φ.range k d)).map (algebraMap k K) =
      (H.map (algebraMap k K)).scaleRoots (algebraMap φ.range K d) := by
    rw [map_scaleRoots _ _ _ (by simp [hHm.leadingCoeff]),
      IsScalarTower.algebraMap_apply φ.range k K]
  have hl : (H.scaleRoots (algebraMap φ.range k d)).map (algebraMap k K) ∈ lifts φ := by
    refine (lifts_iff_coeff_lifts _).2 fun n ↦ ?_
    obtain ⟨⟨_, x, rfl⟩, hx⟩ := (lifts_iff_coeff_lifts _).1
      (IsLocalization.scaleRoots_commonDenom_mem_lifts (nonZeroDivisors φ.range) H
        ⟨1, by simp [hHm.leadingCoeff]⟩) n
    refine ⟨x, ?_⟩
    rw [coeff_map, ← hx, ← IsScalarTower.algebraMap_apply]
    rfl
  obtain ⟨F, hF, -, hFm⟩ := lifts_and_natDegree_eq_and_monic hl
    (((monic_scaleRoots_iff _).2 hHm).map _)
  have hz : algebraMap φ.range K d * y ∈ E := by
    refine hroot F hFm (map_discr_ne_zero φ hFm ?_) _ ?_
    · rw [hF, hS, ← nodup_roots_iff_of_splits
        (((monic_scaleRoots_iff _).2 (hHm.map _)).ne_zero) (IsAlgClosed.splits _),
        roots_scaleRoots _ hd.isUnit]
      exact (nodup_roots (hH.map (f := algebraMap k K))).map (mul_right_injective₀ hd)
    · rw [hF, eval_map, IsScalarTower.algebraMap_apply φ.range k K]
      exact scaleRoots_eval₂_eq_zero _ (minpoly.aeval k y)
  have := E.mul_mem (E.inv_mem (hdE d)) hz
  rwa [inv_mul_cancel_left₀ hd] at this

/-- The powers of a topologically nilpotent element tend to zero uniformly on the plus ring. -/
private theorem tendsto_pow_mul (Q : HuberPair) {t : Q.ring} (ht : IsTopologicallyNilpotent t)
    {y : ℕ → Q.ring} (hy : ∀ n, y n ∈ Q.plus) :
    Filter.Tendsto (fun n ↦ t ^ n * y n) Filter.atTop (nhds 0) := by
  intro U hU
  obtain ⟨V, hV, hv⟩ := Q.uniform U hU
  exact (ht.eventually_mem hV).mono fun n hn ↦ hv _ hn _ (Q.plus_bound (hy n))

private theorem nonarchimedean (Q : HuberPair) : NonarchimedeanAddGroup Q.ring where
  is_nonarchimedean U hU := by
    obtain ⟨n, -, hn⟩ := (Q.hasBasis_nhds_zero Q.parameter_nilpotent).mem_iff.1 hU
    exact ⟨⟨Q.plus.toAddSubgroup.comap (AddMonoidHom.mulLeft (↑(Q.parameter ^ n)⁻¹ : Q.ring)),
      Q.plus_open.preimage (continuous_const_mul _)⟩, hn⟩

/-- The image of a complete pair with enough integral lifts is closed. -/
private theorem exists_eq_of_limit {T L : Affine p} (c : L ⟶ T)
    (hlift : ∀ a : T.ring, c.hom a ∈ L.plus → ∃ b ∈ T.plus, c.hom b = c.hom a) {r : L.ring}
    (h : ∀ n, ∃ a, c.hom (↑(T.parameter ^ n)⁻¹ : T.ring) * (r - c.hom a) ∈ L.plus) :
    ∃ a, c.hom a = r := by
  choose a ha using h
  have hpar := T.toHuberPair.mem_plus_of_isTopologicallyNilpotent T.parameter_nilpotent
  have hu (n : ℕ) : (↑(T.parameter ^ n)⁻¹ : T.ring) =
      T.parameter * ↑(T.parameter ^ (n + 1))⁻¹ := by
    rw [pow_succ', mul_inv, Units.val_mul, Units.mul_inv_cancel_left]
  have hb (n : ℕ) : ∃ b ∈ T.plus,
      c.hom b = c.hom ((↑(T.parameter ^ n)⁻¹ : T.ring) * (a (n + 1) - a n)) := by
    refine hlift _ ?_
    have : c.hom ((↑(T.parameter ^ n)⁻¹ : T.ring) * (a (n + 1) - a n)) =
        c.hom (↑(T.parameter ^ n)⁻¹ : T.ring) * (r - c.hom (a n)) - c.hom T.parameter *
          (c.hom (↑(T.parameter ^ (n + 1))⁻¹ : T.ring) * (r - c.hom (a (n + 1)))) := by
      rw [← mul_assoc, ← map_mul, ← hu, map_mul, map_sub]
      ring
    rw [this]
    exact L.plus.sub_mem (ha n) (L.plus.mul_mem (c.plus _ hpar) (ha (n + 1)))
  choose b hb hb' using hb
  have hs : Summable fun n ↦ (T.parameter : T.ring) ^ n * b n := by
    have := nonarchimedean T.toHuberPair
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pow_mul _ T.parameter_nilpotent hb
  refine ⟨a 0 + ∑' n, (T.parameter : T.ring) ^ n * b n, ?_⟩
  have h1 := (c.continuous.tendsto _).comp (hs.hasSum.tendsto_sum_nat.const_add (a 0))
  have h2 (n : ℕ) : c.hom (a 0 + ∑ i ∈ Finset.range n, (T.parameter : T.ring) ^ i * b i) =
      c.hom (a n) := by
    rw [map_add, map_sum, Finset.sum_congr rfl fun i _ ↦ (?_ : _ = c.hom (a (i + 1)) - c.hom (a i)),
      Finset.sum_range_sub fun i ↦ c.hom (a i)]
    · ring
    · rw [map_mul, hb', ← map_mul, ← map_sub, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
  refine tendsto_nhds_unique (h1.congr h2) ?_
  have h3 := tendsto_pow_mul L.toHuberPair (T.parameter_nilpotent.map c.continuous) ha
  have h4 (n : ℕ) : c.hom T.parameter ^ n *
      (c.hom (↑(T.parameter ^ n)⁻¹ : T.ring) * (r - c.hom (a n))) = r - c.hom (a n) := by
    rw [← mul_assoc, ← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv, map_one,
      one_mul]
  simpa using (h3.congr h4).const_sub r

-- Let `L` be an algebraically closed valued field pair with a map to an affine perfectoid `T` over
-- `P`. Suppose that the image of the ring of `T` in `L` is a field, and that the integral elements
-- of the image lift to the plus ring of `T`. If every element of the image is a limit of elements
-- of `L` algebraic over the image of `P`, and the image contains the roots in `L` of every monic
-- polynomial over `P` whose discriminant does not vanish in `L`, then every monic polynomial of
-- positive degree over `T` has a root in the image.
/-- Under `hinv`, `hlift`, `halg` and `hroot`, every monic polynomial of positive degree over `T`
has a root in the image of `T` in `L`. -/
theorem exists_root_of_dense_algebraic {P T L : Affine p} {l : Space p L} (hl : IsClosedPoint L l)
    (hL : HasRoots L.ring) (f : T ⟶ P) (c : L ⟶ T)
    (hinv : ∀ a : T.ring, c.hom a ≠ 0 → ∃ b, c.hom (a * b) = 1)
    (hlift : ∀ a : T.ring, c.hom a ∈ L.plus → ∃ b ∈ T.plus, c.hom b = c.hom a)
    (halg : ∀ (a : T.ring) (n : ℕ), ∃ y : L.ring,
      l.1.relation.vle (c.hom a - y) ((c ≫ f).hom (P.parameter : P.ring) ^ n) ∧
        IsAlgebraic (c ≫ f).hom.range y)
    (hroot : ∀ F : Polynomial P.ring, F.Monic → (c ≫ f).hom F.discr ≠ 0 → ∀ r : L.ring,
      (F.map (c ≫ f).hom).eval r = 0 → ∃ a : T.ring, c.hom a = r) :
    ∀ q : Polynomial T.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, c.hom (q.eval a) = 0 := by
  intro q hq hd
  let _ := hl.1.toField
  have : IsAlgClosed L.ring := .of_exists_root _ fun q hq hirr ↦ hL q hq hirr.natDegree_pos.ne'
  let φ : P.ring →+* L.ring := (c ≫ f).hom
  let E : Subfield L.ring :=
    { c.hom.range with
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        by_cases ha : c.hom a = 0
        · exact ⟨0, by simp [ha]⟩
        · obtain ⟨b, hb⟩ := hinv a ha
          rw [map_mul] at hb
          exact ⟨b, (inv_eq_of_mul_eq_one_right hb).symm⟩ }
  let A := (Subalgebra.algebraicClosure φ.range L.ring).toSubring
  have hA (y : L.ring) (hy : y ∈ A) : y ∈ E := by
    refine mem_of_isAlgebraic (p := p) φ E (fun a ↦ ⟨f.hom a, rfl⟩) (fun x hx ↦ ?_) hroot hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, rfl⟩ := exists_frobenius_root T a
    exact ⟨b, frobenius_inj L.ring p ((map_pow c.hom b p).symm.trans ha)⟩
  have hc (a : T.ring) : c.hom a ∈ A.topologicalClosure := by
    refine (mem_topologicalClosure_iff hl _ _).2 fun r hr ↦ ?_
    obtain ⟨n, hn⟩ := (P.parameter_nilpotent.map (c ≫ f).continuous).exists_pow_mem_of_mem_nhds
      ((l.2.1 r).mem_nhds ((hl.2.1 r).not.2 hr))
    obtain ⟨y, hy, hyA⟩ := halg a n
    exact ⟨y, hyA, fun h ↦ hn (l.1.relation.vle_trans h hy)⟩
  obtain ⟨r, hr⟩ := hL (q.map c.hom) (hq.map _) (by rwa [hq.natDegree_map])
  have hrA : r ∈ A.topologicalClosure := mem_closure_of_isIntegral hl φ.range r ‹_›
    ⟨q.map (c.hom.codRestrict _ hc), hq.map _, by
      rw [eval₂_map]
      exact (eval_map _ _).symm.trans hr⟩
  obtain ⟨x, rfl⟩ := exists_eq_of_limit c hlift (r := r) fun n ↦ by
    obtain ⟨y, hy, h⟩ := (mem_topologicalClosure_iff hl _ r).1 hrA (c.hom T.parameter ^ n)
      (pow_ne_zero n (T.parameter.isUnit.map c.hom).ne_zero)
    obtain ⟨a, rfl⟩ := hA y hy
    refine ⟨a, (hl.2.2 _).1 ?_⟩
    have := l.1.relation.mul_vle_mul_left ((l.1.relation.vle_total _ _).resolve_right h)
      (c.hom (↑(T.parameter ^ n)⁻¹ : T.ring))
    rwa [← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv, map_one, mul_comm] at this
  refine ⟨x, ?_⟩
  rw [← hr, eval_map, eval₂_at_apply]

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
