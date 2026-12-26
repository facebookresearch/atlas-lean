/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import MathlibExt.Analysis.Convex.StdSimplexHull

/-!
# Transfer for finite covers and invariant singular cohomology

The transfer sums the lifts of each singular simplex. Projecting this sum back down multiplies
by the number of sheets; for a cover given by a finite group action, projecting first and then
transferring sums the translates. On cohomology these identities identify the cohomology of
the base with the invariant classes upstairs whenever the group order is invertible in the
coefficient field. Neither space is required to be connected.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.G,
  pp. 321–322, Proposition 3G.1 and the transfer construction preceding it. Page numbers here
  are those of that edition.
-/

open CategoryTheory Limits Set Function Topology AlgebraicTopology Convexity Opposite
open scoped Simplicial

noncomputable section

namespace IsCoveringMap.Transfer

universe u v w

variable {E X : TopCat.{u}} (p : E ⟶ X)

private abbrev S (Y : TopCat.{u}) := TopCat.toSSet.obj Y
private abbrev D (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev ev {Y : TopCat.{u}} {n : ℕ} (t : S Y _⦋n⦌) : C(D n, Y) := Y.toSSetObjEquiv _ t
private abbrev P := TopCat.toSSet.map p
private abbrev Lifts {n : ℕ} (s : S X _⦋n⦌) := {t : S E _⦋n⦌ // (P p).app _ t = s}

private def evalLift {n : ℕ} (s : S X _⦋n⦌) (z : D n) (t : Lifts p s) : p ⁻¹' {ev s z} :=
  ⟨ev t.val z, congrArg (fun a : S X _⦋n⦌ ↦ ev a z) t.2⟩

-- Evaluating above any point of the simplex identifies the lifts with the fibre there.
private def evalEquiv (hp : IsCoveringMap p) {n : ℕ} (s : S X _⦋n⦌) (z : D n) :
    Lifts p s ≃ p ⁻¹' {ev s z} := by
  let hc := MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights
    (𝕜 := ℝ) (ι := Fin (n + 1))
  let h := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph
  have := hc.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (D n) := h.symm.locallyPathConnectedSpace
  have := hc.contractibleSpace (Set.range_nonempty _)
  have : ContractibleSpace (D n) := h.contractibleSpace
  apply Equiv.ofBijective (evalLift p s z)
  constructor
  · intro t t' eqn
    apply Subtype.ext
    apply (E.toSSetObjEquiv _).injective
    apply DFunLike.coe_injective
    apply hp.eq_of_comp_eq (ev t.val).continuous (ev t'.val).continuous _ z
      (congrArg Subtype.val eqn)
    exact congrArg (fun a : S X _⦋n⦌ ↦ ⇑(ev a)) (t.2.trans t'.2.symm)
  · rintro ⟨e, he⟩
    obtain ⟨F, ⟨hz, hF⟩, _⟩ := hp.existsUnique_continuousMap_lifts (ev s) z e he
    let t := (E.toSSetObjEquiv (op ⦋n⦌)).symm F
    have ht : ev t = F := (E.toSSetObjEquiv _).apply_symm_apply _
    refine ⟨⟨t, ?_⟩, Subtype.ext ?_⟩
    · apply (X.toSSetObjEquiv _).injective
      ext v
      change p (ev t v) = ev s v
      rw [ht]
      exact congrFun hF v
    · change ev t z = _
      rw [ht, hz]

private lemma finLifts (hp : IsCoveringMap p) (hf : ∀ x : X, Finite (p ⁻¹' {x})) {n : ℕ}
    (s : S X _⦋n⦌) : Finite (Lifts p s) :=
  Finite.of_equiv _ (evalEquiv p hp s (.single 0)).symm

private def faceLift {n : ℕ} (s : S X _⦋n + 1⦌) (i : Fin (n + 2)) (t : Lifts p s) :
    Lifts p ((S X).δ i s) := ⟨(S E).δ i t.val, congrArg ((S X).δ i) t.2⟩

private def faceEquiv (hp : IsCoveringMap p) {n : ℕ} (s : S X _⦋n + 1⦌) (i : Fin (n + 2)) :
    Lifts p s ≃ Lifts p ((S X).δ i s) :=
  let z : D n := .single 0
  (evalEquiv p hp s (StdSimplex.map i.succAbove z)).trans (evalEquiv p hp ((S X).δ i s) z).symm

private lemma faceEquiv_apply (hp : IsCoveringMap p) {n : ℕ} (s : S X _⦋n + 1⦌)
    (i : Fin (n + 2)) (t : Lifts p s) : faceEquiv p hp s i t = faceLift p s i t := by
  apply (evalEquiv p hp ((S X).δ i s) (.single 0)).injective
  apply Equiv.apply_symm_apply

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

private def component (n : ℕ) : ((S X).chainComplex R).X n ⟶ ((S E).chainComplex R).X n :=
  Sigma.desc fun s : S X _⦋n⦌ ↦ ∑ᶠ t : Lifts p s, (S E).ιChainComplex (R := R) t.val

private lemma i_component {n : ℕ} (s : S X _⦋n⦌) : (S X).ιChainComplex s ≫ component p R n =
    ∑ᶠ t : Lifts p s, (S E).ιChainComplex (R := R) t.val := Sigma.ι_comp_desc ..

private lemma comm (hp : IsCoveringMap p) (hf : ∀ x : X, Finite (p ⁻¹' {x})) (n : ℕ) :
    component p R (n + 1) ≫ ((S E).chainComplex R).d (n + 1) n =
      ((S X).chainComplex R).d (n + 1) n ≫ component p R n := by
  classical
  apply SSet.chainComplex_hom_ext
  intro s
  have := finLifts p hp hf s
  let := Fintype.ofFinite (Lifts p s)
  rw [← Category.assoc, i_component, finsum_eq_sum_of_fintype, Preadditive.sum_comp,
    ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp_rw [SSet.ιChainComplex_d, Preadditive.zsmul_comp, i_component]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have := finLifts p hp hf ((S X).δ i s)
  let := Fintype.ofFinite (Lifts p ((S X).δ i s))
  rw [finsum_eq_sum_of_fintype, Finset.smul_sum]
  exact Fintype.sum_equiv (faceEquiv p hp s i) _ _ (fun t ↦ by rw [faceEquiv_apply]; rfl)

variable (hp : IsCoveringMap p) (hf : ∀ x : X, Finite (p ⁻¹' {x}))

/-- **Singular chain transfer for a covering with finite fibres.** Let $p:E\to X$ be a
covering map with finite fibres. With a coefficient object $R$ in a preadditive category
admitting the required coproducts, the transfer is the chain map $C_*(X;R)\to C_*(E;R)$
which sends each singular simplex to the sum of all its lifts.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=330),
online edition, §3.G, p. 321, for ordinary singular chains of a cover with a fixed finite
number of sheets. The construction here permits any finite fibre sizes and additive
coefficients as above. -/
public def chainTransfer : (TopCat.toSSet.obj X).chainComplex R ⟶
    (TopCat.toSSet.obj E).chainComplex R where
  f := component p R
  comm' := fun i j hij ↦ by obtain rfl : j + 1 = i := hij; exact comm p R hp hf j

/-- **Transfer on a singular simplex is the sum of all its lifts.** For a covering $p:E\to X$
with finite fibres and coefficients in a preadditive category admitting coproducts, the
inclusion of the summand of $C_n(X;R)$ indexed by a simplex $s$, followed by transfer, is the
sum of the inclusions indexed by simplices $t$ of $E$ satisfying $p\circ t=s$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=330),
online edition, §3.G, p. 321, for ordinary singular simplices in a cover of fixed finite
degree; here the degree may vary and the formula is stated on coefficient summands. -/
public theorem simplex_transfer {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ (chainTransfer p R hp hf).f n =
      ∑ᶠ t : {t : (TopCat.toSSet.obj E) _⦋n⦌ // (TopCat.toSSet.map p).app _ t = s},
        (TopCat.toSSet.obj E).ιChainComplex (R := R) t.val := i_component p R s

/-- **Projecting a transferred chain multiplies it by the number of sheets.** If every fibre of
the covering $p:E\to X$ has $d$ elements, the composite $p_\#\circ\tau$ on $C_*(X;R)$ is $d$
times the identity, for coefficients in a preadditive category admitting coproducts.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=330),
online edition, §3.G, p. 321, for ordinary singular chains; here the coefficients may be an
object of a preadditive category as above. -/
public theorem transfer_comp_projection {d : ℕ} (hd : ∀ x : X, Nat.card (p ⁻¹' {x}) = d) :
    chainTransfer p R hp hf ≫ SSet.chainComplexMap (TopCat.toSSet.map p) R = d • 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply SSet.chainComplex_hom_ext
  intro s
  have := finLifts p hp hf s
  let := Fintype.ofFinite (Lifts p s)
  have hc : Fintype.card (Lifts p s) = d := (Nat.card_eq_fintype_card.symm.trans
    (Nat.card_congr (evalEquiv p hp s (.single 0)))).trans (hd _)
  change (S X).ιChainComplex s ≫
    ((chainTransfer p R hp hf).f n ≫ (SSet.chainComplexMap (P p) R).f n) = _
  rw [← Category.assoc, simplex_transfer, finsum_eq_sum_of_fintype, Preadditive.sum_comp]
  simp only [SSet.ι_chainComplexMap_f, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f,
    Preadditive.comp_nsmul, Category.comp_id]
  have ht (t : Lifts p s) : (P p).app _ t.val = s := t.2
  simp only [ht, Finset.sum_const, Finset.card_univ, hc]

section Action

variable {G : Type*} [Group G] [MulAction G E] (hq : IsQuotientCoveringMap p G)

private def translate (g : G) : E ⟶ E := TopCat.ofHom ⟨fun e ↦ g • e, hq.continuous_const_smul g⟩

private lemma translate_proj (g : G) : translate p hq g ≫ p = p := by ext e; exact hq.map_smul g

private def deckSimplex {n : ℕ} (t : S E _⦋n⦌) (g : G) : Lifts p ((P p).app _ t) := by
  refine ⟨(TopCat.toSSet.map (translate p hq g)).app _ t, ?_⟩
  exact congrArg (fun k : E ⟶ X ↦ (TopCat.toSSet.map k).app _ t) (translate_proj p hq g)

private def indexing {n : ℕ} (t : S E _⦋n⦌) : G ≃ Lifts p ((P p).app _ t) :=
  let s := (P p).app _ t
  let z : D n := .single 0
  let e : p ⁻¹' {ev s z} := ⟨ev t z, rfl⟩
  (hq.fiberEquivGroup e).symm.trans (evalEquiv p hq.isCoveringMap s z).symm

private lemma indexing_apply {n : ℕ} (t : S E _⦋n⦌) (g : G) :
    indexing p hq t g = deckSimplex p hq t g := by
  let s := (P p).app _ t
  let z : D n := .single 0
  let e : p ⁻¹' {ev s z} := ⟨ev t z, rfl⟩
  apply (evalEquiv p hq.isCoveringMap s z).injective
  change evalEquiv p hq.isCoveringMap s z ((evalEquiv p hq.isCoveringMap s z).symm _) = _
  rw [Equiv.apply_symm_apply]
  apply (hq.fiberEquivGroup e).injective
  change (hq.fiberEquivGroup e) ((hq.fiberEquivGroup e).symm g) = _
  rw [Equiv.apply_symm_apply]
  symm
  exact (hq.fiberEquivGroup_eq_iff e _ g).mpr rfl

/-- **Transferring a projected chain sums its translates in a finite group cover.** For a
quotient covering $p:E\to X$ given by a finite group $G$, the composite $\tau\circ p_\#$ on
$C_*(E;R)$ is the sum of the chain maps induced by $e\mapsto g e$ for $g\in G$. This holds
with coefficients in a preadditive category admitting the required coproducts.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=331),
online edition, §3.G, proof of Proposition 3G.1, p. 322, for ordinary singular chains. Here
the equality is stated for the corresponding coefficient summands in a preadditive category. -/
public theorem projection_comp_transfer [Fintype G] : SSet.chainComplexMap (TopCat.toSSet.map p) R ≫
    chainTransfer p R hq.isCoveringMap hf = ∑ g : G, SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (⟨fun e : E ↦ g • e, hq.continuous_const_smul g⟩ : C(E, E))))
      R := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply SSet.chainComplex_hom_ext
  intro t
  let s := (P p).app _ t
  have := finLifts p hq.isCoveringMap hf s
  let := Fintype.ofFinite (Lifts p s)
  change (S E).ιChainComplex t ≫
    ((SSet.chainComplexMap (P p) R).f n ≫ (chainTransfer p R hq.isCoveringMap hf).f n) = _
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, simplex_transfer, finsum_eq_sum_of_fintype]
  rw [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum, Preadditive.comp_sum]
  simp only [HomologicalComplex.Hom.fAddMonoidHom_apply, SSet.ι_chainComplexMap_f]
  symm
  exact Fintype.sum_equiv (indexing p hq t) _ _ (fun g ↦ by rw [indexing_apply]; rfl)

end Action

open MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels

variable (K : Type) [Field K] (q : ℕ)

-- Dualize each chain group, then take cohomology. All three functors are additive.
private abbrev H :=
  HomologicalComplex.opFunctor (ModuleCat.{0} K) (.down ℕ) ⋙
    (coefficientDual K).mapHomologicalComplex (ComplexShape.down ℕ).symm ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{0} K) (ComplexShape.down ℕ).symm q

private abbrev A (Z : TopCat.{0}) := (S Z).chainComplex (ModuleCat.of K K)

variable {Z W : TopCat.{0}} (f : Z ⟶ W) {G : Type*} [Group G] [MulAction G Z] [Fintype G]
  (h : IsQuotientCoveringMap f G)

/-- **Cohomology of a finite quotient cover is the invariant cohomology upstairs.**
Let $p:E\to X$ be a quotient covering given by a finite group $G$ acting on $E$. If $K$ is a
field in which $|G|$ is nonzero, pullback on degree-$q$ singular cohomology with coefficients
in $K$ is injective. A class in $H^q(E;K)$ is in its image exactly when it is fixed by pullback
under every translation $e\mapsto g e$ for $g\in G$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=330),
online edition, §3.G, Proposition 3G.1 and proof, pp. 321–322. -/
public theorem cohomologyPullback_injective_range (hc : (Fintype.card G : K) ≠ 0) :
    let pull := HomologicalComplex.homologyMap (singularCochainsMap K f) q
    Injective pull.hom ∧ ∀ y, y ∈ LinearMap.range pull.hom ↔ ∀ g : G,
      (HomologicalComplex.homologyMap
        (singularCochainsMap K (TopCat.ofHom
          (⟨fun e : Z ↦ g • e, h.continuous_const_smul g⟩ : C(Z, Z)))) q).hom y = y := by
  let r := ModuleCat.of K K
  have fib (x : W) : Nonempty (f ⁻¹' {x}) := by
    obtain ⟨e, he⟩ := h.surjective x
    exact ⟨⟨e, he⟩⟩
  have hf (x : W) : Finite (f ⁻¹' {x}) := Finite.of_equiv G (h.fiberEquivGroup (fib x).some).symm
  have hd (x : W) : Nat.card (f ⁻¹' {x}) = Fintype.card G :=
    (Nat.card_congr (h.fiberEquivGroup (fib x).some)).trans Nat.card_eq_fintype_card
  let T : A K W ⟶ A K Z := chainTransfer f r h.isCoveringMap hf
  let F : A K Z ⟶ A K W := SSet.chainComplexMap (P f) r
  let D (g : G) : A K Z ⟶ A K Z := SSet.chainComplexMap (P (translate f h g)) r
  let Hq := H K q
  have : Hq.Additive := by dsimp only [Hq, H]; infer_instance
  let B := Hq.map F.op
  let U := Hq.map T.op
  have hFT : T ≫ F = Fintype.card G • 𝟙 _ := transfer_comp_projection f r h.isCoveringMap hf hd
  have hTF : F ≫ T = ∑ g, D g := projection_comp_transfer f r hf h
  have hBU : B ≫ U = Fintype.card G • 𝟙 _ := by
    change Hq.map F.op ≫ Hq.map T.op = _
    rw [← Hq.map_comp]
    change Hq.map (T ≫ F).op = _
    rw [hFT, show (Fintype.card G • 𝟙 (A K W)).op = Fintype.card G • (𝟙 (A K W)).op from
      (CategoryTheory.opHom _ _).map_nsmul _ _, Hq.map_nsmul]
    exact congrArg (Fintype.card G • ·) (Hq.map_id _)
  have hUB : U ≫ B = ∑ g, Hq.map (D g).op := by
    change Hq.map T.op ≫ Hq.map F.op = _
    rw [← Hq.map_comp]
    change Hq.map (F ≫ T).op = _
    rw [hTF, CategoryTheory.op_sum, Hq.map_sum]
  change Injective B.hom ∧ ∀ y, y ∈ LinearMap.range B.hom ↔ ∀ g, (Hq.map (D g).op).hom y = y
  constructor
  · intro x y he
    have eqx (z) : U.hom (B.hom z) = (Fintype.card G : K) • z := by
      have hh := congrArg (fun k ↦ (ModuleCat.Hom.hom k) z) hBU
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul,
        LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, Nat.cast_smul_eq_nsmul] using hh
    exact (smul_right_injective _ hc) ((eqx x).symm.trans ((congrArg U.hom he).trans (eqx y)))
  · intro y
    constructor
    · rintro ⟨x, rfl⟩ g
      have hDF : D g ≫ F = F := by
        change (((SSet.chainComplexFunctor (ModuleCat K)).obj r).map _ ≫ _) = _
        rw [← Functor.map_comp, ← TopCat.toSSet.map_comp, translate_proj]
      have hb : B ≫ Hq.map (D g).op = B := by
        change Hq.map F.op ≫ Hq.map (D g).op = Hq.map F.op
        rw [← Hq.map_comp]
        change Hq.map (D g ≫ F).op = Hq.map F.op
        rw [hDF]
      exact congrArg (fun k ↦ (ModuleCat.Hom.hom k) x) hb
    · intro hy
      have hh := congrArg (fun k ↦ (ModuleCat.Hom.hom k) y) hUB
      change B.hom (U.hom y) = _ at hh
      simp only [ModuleCat.hom_sum, LinearMap.sum_apply, hy, Finset.sum_const, Finset.card_univ]
        at hh
      refine ⟨(Fintype.card G : K)⁻¹ • U.hom y, ?_⟩
      rw [map_smul, hh, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hc]

end IsCoveringMap.Transfer

end
