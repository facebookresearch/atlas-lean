/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Manifold.MorseInequalities.Basic
public import MathlibExt.Geometry.MorseTheorySharedDefs
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.TripleSequenceExact
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
public import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision
public import MathlibExt.AlgebraicTopology.SingularHomology.RingCoefficientExcision

/-!
# Homological algebra for the Morse inequalities

For subsets $A, X$ of a topological space $M$ write $H_k(X, A) = H_k(X, X \cap A; \mathbb{R})$
and $S_k(X, A) = \sum_{j=0}^{k} (-1)^{k-j} \dim H_j(X, A)$. This file proves the facts about
these groups that the proof of the Morse inequalities needs.

* Pairs with vanishing relative homology are finite-dimensional with $S_k = 0$; pairs with the
  relative homology of $(D^d, S^{d-1})$ are finite-dimensional with
  $S_k = (-1)^{k-d}$ for $k \ge d$ and $S_k = 0$ for $k < d$. Both properties are invariant
  under degreewise isomorphisms of relative homology.
* **Subadditivity.** For $A \subseteq B \subseteq X$ with $H_*(X, B)$ and $H_*(B, A)$
  finite-dimensional, $H_*(X, A)$ is finite-dimensional and
  $S_k(X, A) \le S_k(X, B) + S_k(B, A)$.
* $S_k(M, \emptyset)$ is the alternating sum of the real Betti numbers of $M$.
* **Excision.** If $W$ is open, $K \subseteq W$ is closed and $B \setminus A \subseteq K$,
  then $H_k(B, A) \cong H_k(B \cap W, A \cap W)$.
* **Charts.** An open partial homeomorphism $e$, with $A \subseteq B$ and $B$ inside its source,
  induces $H_k(B, A) \cong H_k(e(B), e(A))$.

## Strategy

Subadditivity follows Milnor's argument: the long exact sequence of the triple $(X, B, A)$,
$$\cdots \to H_j(B, A) \to H_j(X, A) \to H_j(X, B) \xrightarrow{\partial_j} H_{j-1}(B, A)
\to \cdots,$$
ends in $0$ in degree $-1$, and rank-nullity at every term shows that
$S_k(X, B) + S_k(B, A) - S_k(X, A)$ equals the rank of $\partial_{k+1}$, which is nonnegative.
The exact sequence is the one of integer-graded singular homology, compared with
$\mathbb{N}$-graded relative homology in nonnegative degrees; the three pairs of the triple are
identified with the pairs of subsets by isomorphisms of pairs that match images in $M$.
Excision uses the interiors-cover form of singular excision with real coefficients, whose
hypotheses hold because $\mathbb{R}$ is a projective, finitely presentable separator of the
category of real vector spaces.

## References

* [J. Milnor, *Morse Theory* (§5)][milnor1963morse]: the Morse inequalities, including the
  lemma on subadditive functions.
* [A. Hatcher, *Algebraic Topology* (§2.1, Theorem 2.20)][hatcher2022online]: the long exact
  sequence of a triple and excision.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology Topology

namespace MathlibExt.Geometry.Manifold.MorseInequalities

variable {M : Type} [TopologicalSpace M]

-- Relative singular homology with real coefficients, as a functor on pairs.
private noncomputable abbrev RH (k : ℕ) : TopPair.{0} ⥤ ModuleCat.{0} ℝ :=
  relativeSingularHomologyFunctor (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) k

-- Integer-graded real singular homology as a homology theory.
private noncomputable abbrev HD : TopPair.HomologyTheoryData.{0} (ModuleCat.{0} ℝ) :=
  singularHomologyIntData (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ)

/-! ### Isomorphisms of pairs -/

private noncomputable def pairIsoMk {P Q : TopPair.{0}} (e₁ : P.fst ≅ Q.fst) (e₂ : P.snd ≅ Q.snd)
    (w : e₂.hom ≫ Q.map = P.map ≫ e₁.hom) : P ≅ Q :=
  MorphismProperty.Comma.isoMk e₂ e₁ w

private noncomputable def homeoOfRange {Z S S' : Type} [TopologicalSpace Z] [TopologicalSpace S]
    [TopologicalSpace S'] {p : S → Z} {q : S' → Z} (hp : IsEmbedding p) (hq : IsEmbedding q)
    (h : Set.range p = Set.range q) : S ≃ₜ S' :=
  hp.toHomeomorph.trans ((Homeomorph.setCongr h).trans hq.toHomeomorph.symm)

private lemma homeoOfRange_spec {Z S S' : Type} [TopologicalSpace Z] [TopologicalSpace S]
    [TopologicalSpace S'] {p : S → Z} {q : S' → Z} (hp : IsEmbedding p) (hq : IsEmbedding q)
    (h : Set.range p = Set.range q) (s : S) : q (homeoOfRange hp hq h s) = p s := by
  change q (hq.toHomeomorph.symm (Homeomorph.setCongr h (hp.toHomeomorph s))) = p s
  rw [← IsEmbedding.toHomeomorph_apply_coe hq, Homeomorph.apply_symm_apply]
  rfl

-- Two pairs embedded in a common space with the same images are isomorphic.
private noncomputable def pairIsoOfEmb {Z : Type} [TopologicalSpace Z] (P Q : TopPair.{0})
    {p : P.fst → Z} {q : Q.fst → Z} (hp : IsEmbedding p) (hq : IsEmbedding q)
    (h₁ : Set.range p = Set.range q) (h₂ : Set.range (p ∘ P.map) = Set.range (q ∘ Q.map)) :
    P ≅ Q :=
  pairIsoMk (TopCat.isoOfHomeo (homeoOfRange hp hq h₁))
    (TopCat.isoOfHomeo (homeoOfRange (hp.comp P.isEmbedding_map) (hq.comp Q.isEmbedding_map) h₂))
    (by
      ext s
      apply hq.injective
      change q (Q.map (homeoOfRange _ _ h₂ s)) = q (homeoOfRange hp hq h₁ (P.map s))
      rw [homeoOfRange_spec hp hq h₁]
      exact homeoOfRange_spec (hp.comp P.isEmbedding_map) (hq.comp Q.isEmbedding_map) h₂ s)

private noncomputable def inclPairIso {S T : Set M} (f : TopCat.of S ⟶ TopCat.of T)
    (hf : IsEmbedding f) (hfv : ∀ s, ((f s : T) : M) = s) :
    TopPair.of f hf ≅ TopPair.ofSubset (X := TopCat.of T) {x | (x : M) ∈ S} :=
  pairIsoOfEmb (Z := M) _ _ (p := Subtype.val) (q := Subtype.val) IsEmbedding.subtypeVal
    IsEmbedding.subtypeVal rfl (by
      ext m
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨⟨f s, show ((f s : T) : M) ∈ S from (hfv s).symm ▸ s.2⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨y.1.1, y.2⟩, hfv _⟩)

/-! ### Alternating sums -/

private def altSum (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * x j

private lemma altSum_zero (x : ℕ → ℤ) : altSum x 0 = x 0 := by
  simp [altSum]

/-- **Successor recurrence for alternating sums.** The next partial sum is the new term minus
the preceding partial sum. -/
lemma altSum_succ (x : ℕ → ℤ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℤ) ^ (k + 1 - j) * x j) =
      x (k + 1) - ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * x j := by
  have h : ∀ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k + 1 - j) * x j = -((-1) ^ (k - j) * x j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h, Finset.sum_neg_distrib, Nat.sub_self,
    pow_zero, one_mul]
  ring

private lemma altSum_key (u v w a b c kf : ℤ → ℤ) (hw : ∀ z, w z = a z + b z)
    (hu : ∀ z, u z = b z + c z) (hv : ∀ z, v z = a z + kf z) (hc : ∀ z, c z = kf (z - 1))
    (h0 : c 0 = 0) (k : ℕ) :
    altSum (fun j => w j) k + c ((k : ℤ) + 1) =
      altSum (fun j => u j) k + altSum (fun j => v j) k := by
  induction k with
  | zero =>
    simp only [altSum_zero, Nat.cast_zero, zero_add]
    have h1 := hc 1
    norm_num at h1
    linarith [hw 0, hu 0, hv 0]
  | succ k ih =>
    simp only [altSum, altSum_succ] at ih ⊢
    have h1 := hc ((k : ℤ) + 1 + 1)
    rw [show (k : ℤ) + 1 + 1 - 1 = k + 1 by ring] at h1
    push_cast
    linarith [hw ((k : ℤ) + 1), hu ((k : ℤ) + 1), hv ((k : ℤ) + 1)]

-- The rank count for a long exact sequence of real vector spaces.
private theorem les_finite_and_altSum (V W U : ℤ → ModuleCat.{0} ℝ)
    (f : ∀ z, V z ⟶ W z) (g : ∀ z, W z ⟶ U z) (d : ∀ z, U z ⟶ V (z - 1))
    (hfg : ∀ z, LinearMap.range (f z).hom = LinearMap.ker (g z).hom)
    (hgd : ∀ z, LinearMap.range (g z).hom = LinearMap.ker (d z).hom)
    (hdf : ∀ z, LinearMap.range (d z).hom = LinearMap.ker (f (z - 1)).hom)
    (hV0 : Limits.IsZero (V (0 - 1)))
    (hV : ∀ z, Module.Finite ℝ (V z)) (hU : ∀ z, Module.Finite ℝ (U z)) :
    (∀ z, Module.Finite ℝ (W z)) ∧ ∀ k : ℕ,
      altSum (fun j => (Module.finrank ℝ (W j) : ℤ)) k ≤
        altSum (fun j => (Module.finrank ℝ (U j) : ℤ)) k +
          altSum (fun j => (Module.finrank ℝ (V j) : ℤ)) k := by
  have hW : ∀ z, Module.Finite ℝ (W z) := fun z => by
    have := hV z
    have := hU z
    exact Module.Finite.of_exact (f := (f z).hom) (g := (g z).hom.rangeRestrict)
      (LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict, hfg]))
      (LinearMap.surjective_rangeRestrict _)
  refine ⟨hW, fun k => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℤ, ∀ z, a z = Module.finrank ℝ (LinearMap.range (f z).hom) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ → ℤ, ∀ z, b z = Module.finrank ℝ (LinearMap.range (g z).hom) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℤ, ∀ z, c z = Module.finrank ℝ (LinearMap.range (d z).hom) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨kf, hkf⟩ : ∃ kf : ℤ → ℤ, ∀ z, kf z = Module.finrank ℝ (LinearMap.ker (f z).hom) :=
    ⟨_, fun _ => rfl⟩
  have hw : ∀ z, (Module.finrank ℝ (W z) : ℤ) = a z + b z := fun z => by
    have := hW z
    have := LinearMap.finrank_range_add_finrank_ker (g z).hom
    rw [← hfg z] at this
    rw [ha, hb]
    omega
  have hu : ∀ z, (Module.finrank ℝ (U z) : ℤ) = b z + c z := fun z => by
    have := hU z
    have := LinearMap.finrank_range_add_finrank_ker (d z).hom
    rw [← hgd z] at this
    rw [hb, hc]
    omega
  have hv : ∀ z, (Module.finrank ℝ (V z) : ℤ) = a z + kf z := fun z => by
    have := hV z
    have := LinearMap.finrank_range_add_finrank_ker (f z).hom
    rw [ha, hkf]
    omega
  have hcz : ∀ z, c z = kf (z - 1) := fun z => by
    rw [hc, hkf, hdf z]
  have h0 : c 0 = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.mp hV0
    have := hV (0 - 1)
    have h1 := Submodule.finrank_le (LinearMap.range (d 0).hom)
    rw [Module.finrank_zero_of_subsingleton (M := V (0 - 1))] at h1
    rw [hc]
    omega
  have key := altSum_key _ _ _ a b c kf hw hu hv hcz h0 k
  have hcnn : 0 ≤ c ((k : ℤ) + 1) := by
    rw [hc]
    positivity
  linarith

/-! ### Triples of nested subsets -/

private noncomputable def tripleOf {A B X : Set M} (hAB : A ⊆ B) (hBX : B ⊆ X) :
    TopTriple.{0} :=
  ⟨ComposableArrows.mk₂
      (TopCat.ofHom ⟨Set.inclusion hAB, continuous_inclusion hAB⟩ : TopCat.of A ⟶ TopCat.of B)
      (TopCat.ofHom ⟨Set.inclusion hBX, continuous_inclusion hBX⟩ : TopCat.of B ⟶ TopCat.of X),
    ⟨IsEmbedding.inclusion hAB, IsEmbedding.inclusion hBX⟩⟩

private noncomputable def natIntIso (P : TopPair.{0}) (n : ℕ) :
    (HD.Hₚ (n : ℤ)).obj P ≅ (RH n).obj P :=
  (relativeSingularHomologyNatToIntIso (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) n).app P

private noncomputable def iso01 {A B X : Set M} (hAB : A ⊆ B) (hBX : B ⊆ X) (n : ℕ) :
    (HD.Hₚ (n : ℤ)).obj (topTriplePair01.obj (tripleOf hAB hBX)) ≅ relHom B A n :=
  natIntIso _ n ≪≫ (RH n).mapIso (inclPairIso (S := A) (T := B)
    ((tripleOf hAB hBX).obj.map' 0 1) (topTriplePair01.obj (tripleOf hAB hBX)).prop
    (fun _ => rfl))

private noncomputable def iso02 {A B X : Set M} (hAB : A ⊆ B) (hBX : B ⊆ X) (n : ℕ) :
    (HD.Hₚ (n : ℤ)).obj (topTriplePair02.obj (tripleOf hAB hBX)) ≅ relHom X A n :=
  natIntIso _ n ≪≫ (RH n).mapIso (inclPairIso (S := A) (T := X)
    ((tripleOf hAB hBX).obj.map' 0 2) (topTriplePair02.obj (tripleOf hAB hBX)).prop
    (fun _ => rfl))

private noncomputable def iso12 {A B X : Set M} (hAB : A ⊆ B) (hBX : B ⊆ X) (n : ℕ) :
    (HD.Hₚ (n : ℤ)).obj (topTriplePair12.obj (tripleOf hAB hBX)) ≅ relHom X B n :=
  natIntIso _ n ≪≫ (RH n).mapIso (inclPairIso (S := B) (T := X)
    ((tripleOf hAB hBX).obj.map' 1 2) (topTriplePair12.obj (tripleOf hAB hBX)).prop
    (fun _ => rfl))

private theorem finite_int_of_nat (P : TopPair.{0}) (Q : ℕ → ModuleCat.{0} ℝ)
    (e : ∀ n : ℕ, (HD.Hₚ (n : ℤ)).obj P ≅ Q n) (h : ∀ n, Module.Finite ℝ (Q n)) (z : ℤ) :
    Module.Finite ℝ ((HD.Hₚ z).obj P) := by
  rcases lt_or_ge z 0 with hz | hz
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_relativeSingularHomologyIntFunctor_of_neg (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) z hz P)
    infer_instance
  · lift z to ℕ using hz
    have := h z
    exact Module.Finite.equiv (e z).symm.toLinearEquiv

private lemma relAltSum_eq_altSum {X A : Set M} (P : TopPair.{0})
    (e : ∀ n : ℕ, (HD.Hₚ (n : ℤ)).obj P ≅ relHom X A n) (k : ℕ) :
    relAltSum X A k = altSum (fun j => (Module.finrank ℝ ((HD.Hₚ (j : ℤ)).obj P) : ℤ)) k := by
  unfold relAltSum altSum
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [(e j).toLinearEquiv.finrank_eq]

/-! ### Acyclic and handle pairs -/

/-- **Acyclic pairs have finite-dimensional relative homology.** If
$H_k(X, X \cap A; \mathbb{R}) = 0$ for every $k$, then every $H_k(X, X \cap A; \mathbb{R})$ is
finite-dimensional. -/
theorem IsAcyclicPair.hasFiniteRelHomology {X A : Set M} (h : IsAcyclicPair X A) :
    HasFiniteRelHomology X A := fun k => by
  have := ModuleCat.isZero_iff_subsingleton.mp (h k)
  infer_instance

/-- **Alternating sums of an acyclic pair vanish.** If $H_k(X, X \cap A; \mathbb{R}) = 0$ for
every $k$, then $\sum_{j=0}^{k} (-1)^{k-j} \dim H_j(X, X \cap A; \mathbb{R}) = 0$ for every
$k$. -/
theorem IsAcyclicPair.relAltSum_eq_zero {X A : Set M} (h : IsAcyclicPair X A) (k : ℕ) :
    relAltSum X A k = 0 := by
  unfold relAltSum
  refine Finset.sum_eq_zero fun j _ => ?_
  have := ModuleCat.isZero_iff_subsingleton.mp (h j)
  simp [Module.finrank_zero_of_subsingleton]

/-- **Handle pairs have finite-dimensional relative homology.** If the pair $(X, A)$ has the real
relative homology of $(D^d, S^{d-1})$, then every $H_k(X, X \cap A; \mathbb{R})$ is
finite-dimensional. -/
theorem IsHandlePair.hasFiniteRelHomology {X A : Set M} {d : ℕ} (h : IsHandlePair X A d) :
    HasFiniteRelHomology X A :=
  fun k => (h k).1

/-- **Alternating sums of a handle pair.** If $\dim H_k(X, X \cap A; \mathbb{R})$ is $1$ for
$k = d$ and $0$ otherwise, then
$\sum_{j=0}^{k} (-1)^{k-j} \dim H_j(X, X \cap A; \mathbb{R})$ equals $(-1)^{k-d}$ when
$d \le k$ and $0$ when $k < d$. -/
theorem IsHandlePair.relAltSum_eq {X A : Set M} {d : ℕ} (h : IsHandlePair X A d) (k : ℕ) :
    relAltSum X A k = if d ≤ k then (-1 : ℤ) ^ (k - d) else 0 := by
  have hj : ∀ j, (Module.finrank ℝ (relHom X A j) : ℤ) = if j = d then 1 else 0 := fun j => by
    rw [(h j).2]
    split_ifs <;> simp
  simp only [relAltSum, hj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_iff]

/-- **Subadditivity of the Morse alternating sums.** Let $A \subseteq B \subseteq X$ be subsets
of $M$ and write $S_k(Y, C) = \sum_{j=0}^{k} (-1)^{k-j} \dim H_j(Y, Y \cap C; \mathbb{R})$. If
the relative homology groups of $(X, B)$ and $(B, A)$ are finite-dimensional in every degree,
then so are those of $(X, A)$, and $S_k(X, A) \le S_k(X, B) + S_k(B, A)$ for every $k$.

The proof applies rank-nullity to the long exact sequence of the triple $(X, B, A)$; the
difference of the two sides is the rank of the connecting map
$H_{k+1}(X, B) \to H_k(B, A)$ (J. Milnor, *Morse Theory*, §5). -/
theorem hasFiniteRelHomology_and_relAltSum_le_of_triple {A B X : Set M} (hAB : A ⊆ B) (hBX : B ⊆ X)
    (hXB : HasFiniteRelHomology X B) (hBA : HasFiniteRelHomology B A) :
    HasFiniteRelHomology X A ∧ ∀ k, relAltSum X A k ≤ relAltSum X B k + relAltSum B A k := by
  obtain ⟨hW, hS⟩ := les_finite_and_altSum
    (fun z => (HD.Hₚ z).obj (topTriplePair01.obj (tripleOf hAB hBX)))
    (fun z => (HD.Hₚ z).obj (topTriplePair02.obj (tripleOf hAB hBX)))
    (fun z => (HD.Hₚ z).obj (topTriplePair12.obj (tripleOf hAB hBX)))
    (fun z => (HD.Hₚ z).map (topTriplePair01To02.app (tripleOf hAB hBX)))
    (fun z => (HD.Hₚ z).map (topTriplePair02To12.app (tripleOf hAB hBX)))
    (fun z => (HD.tripleBoundaryNatTrans z).app (tripleOf hAB hBX))
    (fun z => (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((TopPair.HomologyTheoryData.IsExact.exact_tripleSequence HD z (tripleOf hAB hBX)).exact 0))
    (fun z => (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((TopPair.HomologyTheoryData.IsExact.exact_tripleSequence HD z (tripleOf hAB hBX)).exact 1))
    (fun z => (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((TopPair.HomologyTheoryData.IsExact.exact_tripleSequence HD z (tripleOf hAB hBX)).exact 2))
    (isZero_relativeSingularHomologyIntFunctor_of_neg (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) (0 - 1)
      (by norm_num) _)
    (finite_int_of_nat _ (fun n => relHom B A n) (iso01 hAB hBX) hBA)
    (finite_int_of_nat _ (fun n => relHom X B n) (iso12 hAB hBX) hXB)
  refine ⟨fun n => have := hW n; .equiv (iso02 hAB hBX n).toLinearEquiv, fun k => ?_⟩
  rw [relAltSum_eq_altSum _ (iso02 hAB hBX), relAltSum_eq_altSum _ (iso12 hAB hBX),
    relAltSum_eq_altSum _ (iso01 hAB hBX)]
  exact hS k

private noncomputable def univEmptyIso (k : ℕ) :
    relHom (Set.univ : Set M) ∅ k ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of M) :=
  (RH k).mapIso (pairIsoOfEmb (Z := M) _ (TopPair.incl.obj (TopCat.of M))
    (p := Subtype.val) (q := id) IsEmbedding.subtypeVal IsEmbedding.id
    (by ext m; exact ⟨fun _ => ⟨m, rfl⟩, fun _ => ⟨⟨m, trivial⟩, rfl⟩⟩) (by
      ext m
      constructor
      · rintro ⟨x, -⟩
        exact absurd x.2 (by simp)
      · rintro ⟨x, -⟩
        exact PEmpty.elim x)) ≪≫
    ((singularHomologyEmptyPairIso _ _ k).app (TopCat.of M)).symm

/-- **The alternating sums of $(M, \emptyset)$ are those of the Betti numbers.** For every $k$,
$\sum_{j=0}^{k} (-1)^{k-j} \dim H_j(M, \emptyset; \mathbb{R}) =
\sum_{j=0}^{k} (-1)^{k-j} b_j(M)$, where $b_j(M) = \dim_{\mathbb{R}} H_j(M; \mathbb{R})$ (an
infinite dimension counts as $0$ on both sides). -/
theorem relAltSum_univ_empty (k : ℕ) :
    relAltSum (Set.univ : Set M) ∅ k = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - j) * (MathlibExt.Geometry.MorseTheoryShared.bettiNumber M j : ℤ) := by
  unfold relAltSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(univEmptyIso j).toLinearEquiv.finrank_eq]
  rfl

/-- **Excision away from a closed set.** Let $A, B \subseteq M$, let $W$ be open and
$K \subseteq W$ closed with $B \setminus A \subseteq K$. Then for every $k$,
$H_k(B, A; \mathbb{R}) \cong H_k(B \cap W, A \cap W; \mathbb{R})$: the part $B \setminus W$
can be excised, since it lies in the open subset $B \setminus K$ of $B$, which is contained in
$A$. -/
theorem nonempty_relHom_iso_inter_of_excision {A B W K : Set M} (hW : IsOpen W)
    (hK : IsClosed K) (hKW : K ⊆ W) (hBA : B \ A ⊆ K) (k : ℕ) :
    Nonempty (relHom B A k ≅ relHom (B ∩ W) (A ∩ W) k) := by
  have hW' : IsOpen ({x | x.1 ∈ W} : Set B) := hW.preimage continuous_subtype_val
  have hcover : (Set.univ : Set (TopCat.of B)) ⊆
      interior ({x | x.1 ∈ A} : Set B) ∪ interior ({x | x.1 ∈ W} : Set B) := by
    intro x _
    by_cases hx : x.1 ∈ W
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr (hW'.mem_nhds hx))
    · refine Or.inl (mem_interior.mpr ⟨({y | y.1 ∉ K} : Set B), fun y hy => ?_,
        hK.isOpen_compl.preimage continuous_subtype_val, fun hxK => hx (hKW hxK)⟩)
      by_contra hyA
      exact hy (hBA ⟨y.2, hyA⟩)
  refine ⟨(excisionHomologyIsoULift (ModuleCat.of ℝ ℝ) (ModuleCat.isSeparator_of_self ℝ)
    (TopCat.of B) ({x | x.1 ∈ A} : Set B) ({x | x.1 ∈ W} : Set B) (ModuleCat.of ℝ ℝ) hcover
      k).symm ≪≫
    (RH k).mapIso (pairIsoOfEmb (Z := M) _ _ (p := fun x => x.1.1) (q := Subtype.val)
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) IsEmbedding.subtypeVal ?_ ?_)⟩
  · ext m
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.1.1, x.1.2, x.2⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨⟨x.1, x.2.1⟩, x.2.2⟩, rfl⟩
  · ext m
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨⟨⟨s.1.1, s.1.2, s.2.2⟩, s.2.1, s.2.2⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨⟨t.1.1, t.1.2.1⟩, t.2.1, t.2.2⟩, rfl⟩

/-- **Relative homology is invariant under charts.** Let $e$ be an open partial homeomorphism
from $M$ to $N$ and $A \subseteq B \subseteq M$ with $B$ in the source of $e$. Then
$H_k(B, A; \mathbb{R}) \cong H_k(e(B), e(A); \mathbb{R})$ for every $k$. -/
theorem nonempty_relHom_iso_image {N : Type} [TopologicalSpace N]
    (e : OpenPartialHomeomorph M N) {A B : Set M} (hAB : A ⊆ B) (hB : B ⊆ e.source) (k : ℕ) :
    Nonempty (relHom B A k ≅ relHom (e '' B) (e '' A) k) := by
  have hemb : IsEmbedding (fun b : B => e b.1) :=
    e.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hB)
  refine ⟨(RH k).mapIso (pairIsoOfEmb (Z := N) _ _ (p := fun b : B => e b.1)
    (q := Subtype.val) hemb IsEmbedding.subtypeVal ?_ ?_)⟩
  · ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨⟨e b.1, b.1, b.2, rfl⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨b, hb, hby⟩ := y.2
      exact ⟨⟨b, hb⟩, hby⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨⟨e x.1.1, x.1.1, x.1.2, rfl⟩, x.1.1, x.2, rfl⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨a, ha, hax⟩ := x.2
      exact ⟨⟨⟨a, hAB ha⟩, ha⟩, hax⟩

/-- **Handle pairs are invariant under isomorphisms of relative homology.** If
$H_k(X, X \cap A; \mathbb{R}) \cong H_k(Y, Y \cap B; \mathbb{R})$ for every $k$ and $(Y, B)$
has the real relative homology of $(D^d, S^{d-1})$, then so does $(X, A)$. -/
theorem IsHandlePair.of_iso {N : Type} [TopologicalSpace N] {X A : Set M} {Y B : Set N} {d : ℕ}
    (h : IsHandlePair Y B d) (e : ∀ k, Nonempty (relHom X A k ≅ relHom Y B k)) :
    IsHandlePair X A d := fun k => by
  obtain ⟨e⟩ := e k
  have := (h k).1
  exact ⟨.equiv e.symm.toLinearEquiv, e.toLinearEquiv.finrank_eq.trans (h k).2⟩

/-- **Acyclic pairs are invariant under isomorphisms of relative homology.** If
$H_k(X, X \cap A; \mathbb{R}) \cong H_k(Y, Y \cap B; \mathbb{R})$ for every $k$ and the
relative homology of $(Y, B)$ vanishes, then so does that of $(X, A)$. -/
theorem IsAcyclicPair.of_iso {N : Type} [TopologicalSpace N] {X A : Set M} {Y B : Set N}
    (h : IsAcyclicPair Y B) (e : ∀ k, Nonempty (relHom X A k ≅ relHom Y B k)) :
    IsAcyclicPair X A := fun k => (h k).of_iso (e k).some

end MathlibExt.Geometry.Manifold.MorseInequalities
