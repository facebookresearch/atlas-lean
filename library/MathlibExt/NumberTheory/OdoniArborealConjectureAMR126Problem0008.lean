/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction
public import MathlibExt.NumberTheory.Arboreal.Ambient
public import MathlibExt.NumberTheory.Arboreal.FiniteObstruction
public import MathlibExt.NumberTheory.Arboreal.HilbertSpecialization

/-!
# A Hilbertian counterexample to Odoni's conjecture

We prove that there is a characteristic-zero Hilbertian field `K` such that, for every monic
quadratic `f ∈ K[X]` and every `P ∈ K`, the arboreal representation at `P` is not surjective.
The finite level witnessing failure may depend on both `f` and `P`.

The conjecture statement is adapted from UnsolvedMath v1.8.0, record `AMR-126-0008`
(`UM-00800385`), CC BY 4.0. Dittmann and Kadets prove the stronger infinite-index result.

## References

* [R. Benedetto et al., *Current trends and open problems in arithmetic dynamics*
  (arXiv:1806.04980v2, §5, Conjecture 5.4 and footnote 7)][benedettoEtAl2019ArithmeticDynamics].
* [P. Dittmann and B. Kadets, *Odoni's conjecture on arboreal Galois representations is false*
  (arXiv:2012.03076, Theorem 1.2 and §2)][dittmannKadets2022Odoni].
-/

@[expose] public section

open Polynomial

namespace MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008Wanted

/-- `K` is Hilbertian (Serre's thin-set form): `K` is not the union of a finite set and finitely
many sets `{a ∈ K : f(a, x) = 0 for some x ∈ K}` with `f(T, X) ∈ K[T][X]` irreducible of degree at
least two in `X` (the images of the `K`-points of degree `≥ 2` covers of the line). No separability
in `X` is required, so in characteristic `p > 0` this is stronger than the usual notion (not proved
here: over a perfect field `X^p - T` has a root at every specialisation). -/
def IsHilbertian (K : Type*) [Field K] : Prop :=
  ∀ s : Finset (Polynomial (Polynomial K)), (∀ f ∈ s, Irreducible f ∧ 2 ≤ f.natDegree) →
    ∀ S : Finset K, ∃ a : K, a ∉ S ∧ ∀ f ∈ s, ∀ x : K, (f.map (evalRingHom a)).eval x ≠ 0

/-- `ι_K(f, P) = 1`: for every `n`, `fⁿ(X) - P` is separable and its splitting field has degree
`(d!)^(1 + d + ⋯ + d^(n-1))` over `K`, the order of the automorphism group of the `d`-ary rooted
tree of depth `n` (`d = deg f`); that is, the arboreal Galois representation of `f` at `P` is
surjective at every level. -/
def OdoniIndexOne {K : Type*} [Field K] (f : K[X]) (P : K) : Prop :=
  ∀ n : ℕ, ((f.comp)^[n] X - C P).Separable ∧
    Module.finrank K ((f.comp)^[n] X - C P).SplittingField =
      f.natDegree.factorial ^ (∑ i ∈ Finset.range n, f.natDegree ^ i)

/-- Odoni's conjecture (in characteristic zero): for every Hilbertian field `K` of characteristic
zero (here `K : Type`, so fields in the lowest universe) and every `d ≥ 2` there are a monic
`f ∈ K[X]` of degree `d` and `P ∈ K` with `ι_K(f, P) = 1`. -/
def odoniConjecture : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], IsHilbertian K → ∀ d : ℕ, 2 ≤ d →
    ∃ f : K[X], f.Monic ∧ f.natDegree = d ∧ ∃ P : K, OdoniIndexOne f P

end MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008Wanted

namespace MathlibExt.NumberTheory.Arboreal

open MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008Wanted IntermediateField

private theorem maximal_after_map {K B : Type*} [Field K] [Field B] [Algebra K B]
    (f : K[X]) (hd : f.natDegree = 2) (h : OdoniIndexOne (f.map (algebraMap K B)) 0) (n : ℕ) :
    let q := ((f.comp)^[n] X).map (algebraMap K B)
    q.Separable ∧ Module.finrank B q.SplittingField = 2 ^ (∑ i ∈ Finset.range n, 2 ^ i) := by
  dsimp only
  have eqn : (((f.map (algebraMap K B)).comp)^[n] X - C 0) =
      ((f.comp)^[n] X).map (algebraMap K B) := by
    simpa only [C_0, sub_zero, ← eval₂_map, eval₂_C_X, eval₂_X] using!
      (iterate_comp_eval₂ (p := f) (q := X) (C.comp (algebraMap K B)) n (X : B[X])).symm
  have hh := h n
  rw [eqn, natDegree_map, hd, Nat.factorial_two] at hh
  exact hh

private def QuadReq {Ω : Type*} [Field Ω] [CharZero Ω] (A : IntermediateField ℚ Ω) (p : A[X])
    (F : IntermediateField ℚ Ω) : Prop :=
  ∀ h : A ≤ F, p.Monic → p.natDegree = 2 → ¬ OdoniIndexOne (p.map (inclusion h).toRingHom) 0

private theorem dense_quadratic {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (A : IntermediateField ℚ Ω) (p : A[X]) : Dense (QuadReq A p) := by
  classical
  apply dense_over
  intro c hA
  by_cases hok : p.Monic ∧ p.natDegree = 2
  · let K := c.field
    let q := p.map (inclusion hA).toRingHom
    have hs : ∀ x ∈ c.excluded, x ∉ (⊥ : IntermediateField K Ω) := by
      intro x hx hb
      obtain ⟨u, rfl⟩ := IntermediateField.mem_bot.mp hb
      exact c.avoids _ hx u.property
    obtain ⟨E, hfin, _, hprotected, hkill⟩ := kill_quadratic c.excluded hs q
      (hok.1.map _) (by simpa only [q, natDegree_map] using hok.2)
    let T := E.restrictScalars ℚ
    have hKT : K ≤ T := fun x hx ↦ E.algebraMap_mem (⟨x, hx⟩ : K)
    have hefg : E.FG := essFiniteType_iff.mp inferInstance
    obtain ⟨v, hv⟩ := hefg
    have hTfg : T.FG := by
      change (E.restrictScalars ℚ).FG
      rw [← hv, restrictScalars_adjoin_eq_sup]
      exact fg_sup c.fg (fg_adjoin_finset _)
    let d : Condition Ω := ⟨T, hTfg, c.excluded, hprotected⟩
    refine ⟨d, ⟨hKT, fun _ h ↦ h⟩, fun F hF hAF _ _ ↦ ?_⟩
    let hKF : K ≤ F := hKT.trans hF.1
    let alg : Algebra K F := (inclusion hKF).toRingHom.toAlgebra
    let j : E →ₐ[K] F := { (inclusion hF.1).toRingHom with commutes' := fun _ ↦ rfl }
    have hne := hkill F j
    have eqn : q.map (algebraMap K F) = p.map (inclusion hAF).toRingHom := by
      change (p.map _).map _ = _
      rw [Polynomial.map_map]
      rfl
    intro ho
    rw [← eqn] at ho
    exact hne (maximal_after_map q (by simpa only [q, natDegree_map] using hok.2) ho _)
  · exact ⟨c, le_rfl, fun _ _ _ hm hd ↦ (hok ⟨hm, hd⟩).elim⟩

private abbrev generated {Ω : Type*} [Field Ω] [CharZero Ω] (v : Finset Ω) := adjoin ℚ (v : Set Ω)

private theorem descend_coefficients {Ω : Type*} [Field Ω] [CharZero Ω] (F : IntermediateField ℚ Ω)
    (c : Finset F) : ∃ (v : Finset Ω) (h : generated v ≤ F),
      ∀ x ∈ c, x ∈ Set.range (inclusion h).toRingHom := by
  classical
  let v := c.image (Subtype.val : F → Ω)
  have h : generated v ≤ F := adjoin_le_iff.mpr (fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property)
  refine ⟨v, h, fun x hx ↦ ⟨⟨_, subset_adjoin ℚ (v : Set Ω) (Finset.mem_image_of_mem _ hx)⟩, rfl⟩⟩

private theorem descend_polynomial {Ω : Type*} [Field Ω] [CharZero Ω] (F : IntermediateField ℚ Ω)
    (f : F[X]) : ∃ (v : Finset Ω) (h : generated v ≤ F) (p : (generated v)[X]),
      p.map (inclusion h).toRingHom = f := by
  classical
  obtain ⟨v, h, hc⟩ := descend_coefficients F f.coeffs
  exact ⟨v, h, (f.mem_lifts).mp ((f.lifts_iff_coeffs_subset_range).mpr (fun _ h ↦ hc _ h))⟩

private theorem descend_family {Ω : Type*} [Field Ω] [CharZero Ω] (F : IntermediateField ℚ Ω)
    (s : Finset F[X][X]) : ∃ (v : Finset Ω) (h : generated v ≤ F) (r : Finset (generated v)[X][X]),
      ∀ p, p ∈ s ↔ ∃ q ∈ r, q.map (mapRingHom (inclusion h).toRingHom) = p := by
  classical
  let c := s.biUnion (fun p ↦ p.coeffs.biUnion Polynomial.coeffs)
  obtain ⟨v, h, hc⟩ := descend_coefficients F c
  let j := (inclusion h).toRingHom
  have lift (p : s) : ∃ q : (generated v)[X][X], q.map (mapRingHom j) = p := by
    apply ((p : F[X][X]).mem_lifts).mp
    apply ((p : F[X][X]).lifts_iff_coeffs_subset_range).mpr
    intro b hb
    apply (b.mem_lifts).mp
    apply b.lifts_iff_coeffs_subset_range.mpr
    intro x hx
    exact hc x (Finset.mem_biUnion.mpr ⟨p, p.property, Finset.mem_biUnion.mpr ⟨b, hb, hx⟩⟩)
  choose q hq using lift
  refine ⟨v, h, s.attach.image q, fun p ↦
    ⟨fun hp ↦ ⟨q ⟨p, hp⟩, Finset.mem_image_of_mem _ (s.mem_attach _), hq _⟩, ?_⟩⟩
  rintro ⟨_, hy, rfl⟩
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
  rw [show (q u).map (mapRingHom (inclusion h).toRingHom) = (u : F[X][X]) from hq u]
  exact u.property

private theorem eval_specialize {Ω : Type*} [Field Ω] [CharZero Ω] {F : IntermediateField ℚ Ω}
    (p : F[X][X]) (a x : F) : (specialize (a : Ω) p).eval (x : Ω) =
      (((p.map (evalRingHom a)).eval x : F) : Ω) := by
  have he : F.val.toRingHom.comp (evalRingHom a) = (aeval (a : Ω)).toRingHom := by
    apply RingHom.ext
    intro q
    exact (aeval_algebraMap_apply Ω a q).symm
  change (p.map _).eval _ = F.val.toRingHom _
  rw [eval_map, eval_map, hom_eval₂, he]
  rfl

private theorem hilbert_of_requirements {Ω : Type*} [Field Ω] [CharZero Ω]
    (F : IntermediateField ℚ Ω)
    (h : ∀ v s z, HilReq (generated v) s z F) : IsHilbertian F := by
  classical
  intro s hs S
  obtain ⟨v, i, r, hr⟩ := descend_family F s
  let z := S.image (Subtype.val : F → Ω)
  have hh (q) (hq : q ∈ r) := hs _ ((hr _).mpr ⟨q, hq, rfl⟩)
  obtain ⟨t, ht, hn, roots⟩ := h v r z i (fun q hq ↦ ⟨(hh q hq).1, by
    have d := (hh q hq).2
    rwa [natDegree_map_eq_of_injective (f := mapRingHom (inclusion i).toRingHom)
      (Polynomial.map_injective _ (inclusion i).injective)] at d⟩)
  let a : F := ⟨t, ht⟩
  refine ⟨a, fun ha ↦ hn (Finset.mem_image_of_mem _ ha), ?_⟩
  intro p hp x hx
  obtain ⟨q, hq, rfl⟩ := (hr p).mp hp
  apply roots q hq (x : Ω) x.property
  rw [← specialize_inclusion i, ← show (a : Ω) = t from rfl, eval_specialize, hx]
  rfl

private theorem taylor_separable {K : Type*} [CommRing K] (p : K[X]) (a : K) (hp : p.Separable) :
    (taylor a p).Separable := by
  obtain ⟨u, v, h⟩ := (separable_def' p).mp hp
  apply (separable_def' _).mpr
  refine ⟨taylor a u, taylor a v, ?_⟩
  simpa only [map_add, taylor_mul, taylor_derivative, taylor_one, C_1] using congrArg (taylor a) h

private theorem taylor_finrank_le {K : Type*} [Field K] (p : K[X]) (a : K) :
    Module.finrank K (taylor a p).SplittingField ≤ Module.finrank K p.SplittingField := by
  have h : ((taylor a p).map (algebraMap K p.SplittingField)).Splits := by
    simpa [taylor_apply, Polynomial.map_comp] using
      (SplittingField.splits p).comp_X_add_C (algebraMap K p.SplittingField a)
  let e := SplittingField.lift (taylor a p) h
  exact LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap) e.injective

private theorem taylor_finrank {K : Type*} [Field K] (p : K[X]) (a : K) :
    Module.finrank K (taylor a p).SplittingField = Module.finrank K p.SplittingField := by
  apply le_antisymm (taylor_finrank_le p a)
  have he : taylor (-a) (taylor a p) = p := by rw [taylor_taylor, neg_add_cancel, taylor_zero]
  have h := taylor_finrank_le (taylor a p) (-a)
  rw [he] at h
  exact h

private theorem iterate_translate {K : Type*} [CommRing K] (f : K[X]) (a : K) (n : ℕ) :
    ((f.comp (X + C a) - C a).comp)^[n] X = ((f.comp)^[n] X).comp (X + C a) - C a := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, sub_comp, comp_assoc, add_comp, X_comp, C_comp,
      sub_add_cancel]

/-- A counterexample at the zero basepoint in degree `d` suffices for the full statement. -/
private theorem refuted_of_zero_basepoint (K : Type) [Field K] [CharZero K] (hK : IsHilbertian K)
    (d : ℕ) (hd : 2 ≤ d)
    (hz : ∀ g : K[X], g.Monic → g.natDegree = d → ¬ OdoniIndexOne g 0) : ¬ odoniConjecture := by
  intro h
  obtain ⟨f, hm, hdeg, P, hP⟩ := h K hK d hd
  let g := taylor P f - C P
  have ht : 0 < (taylor P f).degree := natDegree_pos_iff_degree_pos.mp (by
    rw [natDegree_taylor, hdeg]
    omega)
  have hgm : g.Monic := (hm.comp_X_add_C P).sub_of_left (degree_C_le.trans_lt ht)
  have hgd : g.natDegree = f.natDegree := natDegree_sub_C.trans (natDegree_taylor _ _)
  apply hz g hgm (hgd.trans hdeg)
  intro n
  obtain ⟨hs, hr⟩ := hP n
  have he : (g.comp)^[n] X - C 0 = taylor P ((f.comp)^[n] X - C P) := by
    simp only [g, taylor_apply, iterate_translate, C_0, sub_zero, sub_comp, C_comp]
  rw [he, hgd]
  exact ⟨taylor_separable _ _ hs, (taylor_finrank _ _).trans hr⟩

private abbrev Job := (v : Finset Ambient) ×
    ((Finset (generated v)[X][X] × Finset Ambient) ⊕ (generated v)[X])

private def spec (j : Job) (F : IntermediateField ℚ Ambient) : Prop :=
  match j with
  | ⟨v, .inl (s, z)⟩ => HilReq (generated v) s z F
  | ⟨v, .inr p⟩ => QuadReq (generated v) p F

end MathlibExt.NumberTheory.Arboreal

namespace MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008Wanted

open MathlibExt.NumberTheory.Arboreal

/--
Resolved false: some Hilbertian field `K` of characteristic zero and some `d ≥ 2` admit no monic
`f ∈ K[X]` of degree `d` and `P ∈ K` with `ι_K(f, P) = 1`. Not proved here: Dittmann and Kadets
construct a Hilbertian field of characteristic zero (an algebraic extension of ℚ) over which no
polynomial of degree at least two has an arboreal Galois representation of finite index, let alone a
surjective one. Source: R. Benedetto, P. Ingram, R. Jones, M. Manes, J. H. Silverman, T. J. Tucker,
Current trends and open problems in arithmetic dynamics, Bull. Amer. Math. Soc. 56 (2019), 611-685,
arXiv:1806.04980, section 'Arboreal Representations', Conjecture (Odoni, 1985); resolution: P.
Dittmann, B. Kadets, Odoni's conjecture on arboreal Galois representations is false, Proc. Amer.
Math. Soc. 150 (2022), 3335-3343, arXiv:2012.03076, Theorem 1.2: for every countable Hilbertian
field k of characteristic zero there is a Hilbertian algebraic extension F/k such that for every f ∈
F[x] of degree d ≥ 2 the image of the arboreal representation has infinite index in Aut T_∞(d); the
abstract presents it as the refutation of Odoni's conjecture ('Odoni conjectured that for all
Hilbertian fields K there exists a polynomial f for which φ_f is surjective. We show that this
conjecture is false.'). Their representation is the one at basepoint 0; for a basepoint P apply the
theorem to the translate x ↦ f(x + P) − P, whose iterated preimages of 0 are those of P under f,
shifted by −P, https://arxiv.org/abs/2012.03076.
-/
public theorem odoniConjecture_refuted : ¬ odoniConjecture := by
  classical
  have hΩ : Countable Ambient := ambient_countable
  have hP (v : Finset Ambient) : Countable (generated v)[X] :=
    AddMonoidAlgebra.instCountable (generated v) ℕ
  have hPP (v : Finset Ambient) : Countable (generated v)[X][X] :=
    AddMonoidAlgebra.instCountable (generated v)[X] ℕ
  have hJ : Countable Job := by unfold Job; infer_instance
  obtain ⟨F, hF⟩ := meet_requirements spec (fun j ↦ by
    obtain ⟨v, j⟩ := j
    cases j with
    | inl e => exact dense_hilbert ambient_fresh _ e.1 e.2
    | inr p => exact dense_quadratic _ p)
  apply refuted_of_zero_basepoint F
    (hilbert_of_requirements F (fun v s z ↦ hF ⟨v, .inl (s, z)⟩)) 2 le_rfl
  intro f hm hd
  obtain ⟨v, i, p, rfl⟩ := descend_polynomial F f
  exact hF ⟨v, .inr p⟩ i (monic_map_iff.mp hm) (by simpa only [natDegree_map] using hd)

end MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008Wanted
