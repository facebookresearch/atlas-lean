/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativePathClass
public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Tactic

/-! # Splitting relative first homology by marked paths

The private omitted-label and difference maps adapt the augmentation-kernel calculation
in `RealRational.lean` (ATLAS #31609) to an arbitrary totally disconnected marked subspace.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology Function AddCommGrpCat

namespace MarkedHomology

private abbrev Z := of ℤ

private abbrev H (n : ℕ) := (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj Z

private abbrev R (n : ℕ) := relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} Z n

private abbrev P {X : Type} [TopologicalSpace X] (A : Set X) :=
  TopPair.ofSubset (X := TopCat.of X) A

variable {X : Type} [TopologicalSpace X] (A : Set X)

private abbrev inc (n : ℕ) := singularHomologyPairQuotientMap AddCommGrpCat Z (P A) n

private abbrev boundary := (relativeSingularBoundary AddCommGrpCat Z 0).app (P A)

private lemma vanishes [TotallyDisconnectedSpace A] (n : ℕ) (hn : n ≠ 0) : IsZero ((H n).obj
    (P A).snd) := by
  have : TotallyDisconnectedSpace (P A).snd := inferInstanceAs (TotallyDisconnectedSpace A)
  exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n Z (P A).snd hn

/-- **Totally disconnected marks leave higher integral homology unchanged.**
In every degree at least two, the absolute-to-relative map for a totally disconnected subset is an
isomorphism. No connectedness of the ambient space is required.

Source: Derived for the finite-subset calculations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.1, Exercise 17(a), p. 132. -/
public theorem absolute_high [TotallyDisconnectedSpace A] (n : ℕ) : IsIso
    (singularHomologyPairQuotientMap AddCommGrpCat (of ℤ) (TopPair.ofSubset (X := TopCat.of X) A)
      (n + 2)) := by
  let seq := singularPairShortComplex_shortExact AddCommGrpCat Z (P A)
  have : Mono (inc A (n + 2)) :=
    (seq.homology_exact₂ _).mono_g ((vanishes A _ (by omega)).eq_of_src _ _)
  have zero :=
    (seq.homology_exact₁ (n + 2) (n + 1) rfl).mono_g_iff.mp ((vanishes A (n + 1) (by omega)).mono _)
  have : Epi (inc A (n + 2)) := (seq.homology_exact₃ _ _ rfl).epi_f zero
  exact isIso_of_mono_of_epi (inc A _)

variable [TotallyDisconnectedSpace A] (b : A)

local notation "D" => {a : A // a ≠ b}

private abbrev copro := ∐ fun _ : ZerothHomotopy A ↦ Z

private abbrev leg (a : A) : Z ⟶ copro A :=
  Sigma.ι (fun _ : ZerothHomotopy A ↦ Z) (ZerothHomotopy.mk a)

private abbrev fold : copro A ⟶ Z := Sigma.desc fun _ ↦ 𝟙 _

private def dropRef : copro A ⟶ of (D →₀ ℤ) := by
  classical
  exact Sigma.desc fun i ↦ if h : (zerothHomotopyDiscreteEquiv i : A) = b then 0 else
    ofHom (Finsupp.singleAddHom ⟨_, h⟩)

private lemma omit_leg [DecidableEq A] (a : A) : leg A a ≫ dropRef A b =
    if h : a = b then 0 else ofHom (Finsupp.singleAddHom (⟨a, h⟩ : D)) := by
  classical
  unfold dropRef; rw [Sigma.ι_comp_desc]
  have e : zerothHomotopyDiscreteEquiv (ZerothHomotopy.mk a) = a := rfl
  by_cases k : a = b
  · rw [dite_eq_left (e.trans k), dite_eq_left k]
  · rw [dite_eq_right (fun h ↦ k (e.symm.trans h)), dite_eq_right k]; rfl

private def diff : of (D →₀ ℤ) ⟶ copro A := ofHom (Finsupp.liftAddHom
  fun a : D ↦ (leg A a.val - leg A b).hom)

omit [TotallyDisconnectedSpace A] in
private lemma diff_single (a : D) : ofHom (Finsupp.singleAddHom a (M := ℤ)) ≫ diff A b =
    leg A a.val - leg A b := by
  apply hom_ext; exact AddMonoidHom.ext fun z ↦ Finsupp.liftAddHom_apply_single _ a z

private lemma reconstruct : dropRef A b ≫ diff A b = 𝟙 _ - fold A ≫ leg A b := by
  classical
  apply Sigma.hom_ext; intro c; obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective c
  rw [← Category.assoc, omit_leg, Preadditive.comp_sub, Category.comp_id]
  have l : leg A a ≫ fold A ≫ leg A b = leg A b := by simp [leg, fold]
  rw [l]; split_ifs with h
  · subst a; simp
  · exact diff_single A b ⟨a, h⟩

private abbrev labels := (TopCat.of A).singularHomology₀Iso Z

private def read := ((boundary A ≫ (labels A).hom) ≫ dropRef A b).hom

omit [TotallyDisconnectedSpace A] in
private lemma point_label (a : A) : pointHomologyClass Z (TopCat.of A) a ≫
    (labels A).hom = leg A a := by
  unfold pointHomologyClass; simp

private lemma read_connector (a : D) (γ : Path b.val a.val.val) : read A b (connector γ) =
    Finsupp.single a 1 := by
  classical
  let f := (labels A).hom ≫ dropRef A b
  have h (z : A) : pointHomologyClass Z (TopCat.of A) z ≫ f =
      if e : z = b then 0 else ofHom (Finsupp.singleAddHom (⟨z, e⟩ : D)) :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ dropRef A b) (point_label A z)).trans
      (omit_leg A b z))
  change f (boundary A (connector γ)) = _
  rw [connector_boundary, map_sub]
  have ha := ConcreteCategory.congr_hom (h a.val) (1 : ℤ)
  have hb := ConcreteCategory.congr_hom (h b) (1 : ℤ)
  rw [dite_eq_right a.2] at ha; rw [dite_eq_left rfl] at hb
  exact (congrArg₂ (· - ·) ha hb).trans (sub_zero _)

private lemma read_exact : Function.Exact (inc A 1) (read A b) := by
  let seq := singularPairShortComplex_shortExact AddCommGrpCat Z (P A)
  have ex : Function.Exact (inc A 1) (boundary A) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (seq.homology_exact₃ 1 0 rfl)
  intro u; rw [← ex u]; constructor
  · intro h
    let v := (labels A).hom (boundary A u)
    have o : dropRef A b v = 0 := h
    have aug : fold A v = 0 := by
      let e := (TopCat.of A).singularHomology₀Iso_sigma_desc_id Z
      have sq := TopCat.singularHomologyMap_comp_singularHomology₀ε (P A).map Z
      have z : boundary A ≫ (H 0).map (P A).map = 0 := seq.δ_comp 1 0 rfl
      change ((labels A).hom ≫ fold A) (boundary A u) = 0
      rw [e]; refine (ConcreteCategory.congr_hom sq.symm _).trans ?_
      exact (congrArg ((P A).fst.singularHomology₀ε Z)
        (ConcreteCategory.congr_hom z u)).trans (map_zero _)
    have rebuild := ConcreteCategory.congr_hom (reconstruct A b) v
    change diff A b (dropRef A b v) = v - leg A b (fold A v) at rebuild
    rw [o, aug, map_zero, map_zero, sub_zero] at rebuild
    exact (ConcreteCategory.bijective_of_isIso (labels A).hom).1 (rebuild.symm.trans
      (map_zero _).symm)
  · intro h; change dropRef A b ((labels A).hom (boundary A u)) = 0; rw [h]
    exact map_zero (((labels A).hom ≫ dropRef A b).hom)

/-- **Connector paths give marked coordinates on relative first homology.**
For a space with totally disconnected marks, choose a reference mark and a path from
it to each other mark. Relative integral first homology is the direct sum of absolute
first homology and one free generator per other mark. The first summand maps by the
absolute-to-relative map; each other generator maps to its chosen relative path class.

Source: Derived for the computations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.1, Exercise 17(a), p. 132. -/
public theorem marked_split (paths : ∀ a : {a : A // a ≠ b}, Path b.val a.val.val) :
    ∃ e : (singularHomologyℤ 1 (TopCat.of X) × ({a : A // a ≠ b} →₀ ℤ)) ≃+
        (relativeSingularHomologyFunctor AddCommGrpCat (of ℤ) 1).obj
          (TopPair.ofSubset (X := TopCat.of X) A),
      (∀ u, e (u, 0) = singularHomologyPairQuotientMap AddCommGrpCat (of ℤ)
        (TopPair.ofSubset (X := TopCat.of X) A) 1 u) ∧
      ∀ a, e (0, Finsupp.single a 1) = connector (paths a) := by
  classical
  let i := (inc A 1).hom; let q := read A b
  let g : (D →₀ ℤ) →+ (R 1).obj (P A) := Finsupp.liftAddHom fun a : D ↦
    (zmultiplesHom _ (connector (paths a)))
  have ev (a : D) (n : ℤ) : g (Finsupp.single a n) = n • connector (paths a) :=
    Finsupp.liftAddHom_apply_single _ _ _
  have right : q.comp g = AddMonoidHom.id _ := by
    apply Finsupp.addHom_ext; intro a n
    change q (g (Finsupp.single a n)) = Finsupp.single a n
    rw [ev, map_zsmul]; change n • read A b (connector _) = _
    rw [read_connector]; ext j; simp [Finsupp.single_apply]
  have ex : Function.Exact i.toIntLinearMap q.toIntLinearMap := read_exact A b
  have mono : Mono (inc A 1) :=
    ((singularPairShortComplex_shortExact AddCommGrpCat Z (P A)).homology_exact₂ 1).mono_g
    ((vanishes A _ one_ne_zero).eq_of_src _ _)
  have ri : q.toIntLinearMap.comp g.toIntLinearMap = LinearMap.id :=
    LinearMap.ext (fun x ↦ DFunLike.congr_fun right x)
  let e :=
    (ex.splitSurjectiveEquiv ((AddCommGrpCat.mono_iff_injective _).mp mono)
    ⟨g.toIntLinearMap, ri⟩).val.symm.toAddEquiv
  refine ⟨e, fun u ↦ ?_, fun a ↦ ?_⟩
  · change i u + g 0 = _; rw [map_zero, add_zero]
  · change i 0 + g (Finsupp.single a 1) = _; rw [map_zero, zero_add, ev, one_zsmul]

end MarkedHomology
end
