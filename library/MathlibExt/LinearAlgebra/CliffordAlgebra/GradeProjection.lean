/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import MathlibExt.LinearAlgebra.ExteriorPower.Projection
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Exterior grades in a Clifford algebra

Transport the exterior-degree decomposition through the canonical Chevalley map. The natural
number grades decompose the underlying vector space, not generally the Clifford product.
Orthogonal words give a basis in each grade and determine the signs of the three conjugations.

## Main results

- `gradeProjection`: projection onto one exterior grade of the Clifford algebra.
- `equivExterior_prod_of_pairwise_orthogonal`: an orthogonal word maps to its exterior product.
- `grade_involutions`: the signs of involution, reversion and conjugation on each grade.
- `grade_decomposition`: the internal direct sum by grade, its projections and its parity pieces.
-/

@[expose] public section

namespace CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
variable (Q : QuadraticForm K V)

/-- **Clifford grade projection.** The degree-$k$ projection sends a multivector to its exterior
degree-$k$ component under the canonical vector-space identification, and transports that component
back to the Clifford algebra.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
§§2.2–2.3, Definitions 2.6–2.7, pp. 15–16 (https://arxiv.org/pdf/0907.5356v1), for the grade
subspaces and projectors in the basis model. The canonical exterior-transport construction in
arbitrary dimension over fields of characteristic other than two is derived here. -/
noncomputable def gradeProjection (k : ℕ) : Module.End K (CliffordAlgebra Q) :=
  (equivExterior Q).symm.toLinearMap ∘ₗ (⋀[K]^k V).subtype ∘ₗ exteriorPower.projection K V k ∘ₗ
    (equivExterior Q).toLinearMap

-- The Chevalley action under the canonical identification; Mathlib's changeForm_ι_mul.
private lemma equivExterior_chevalley_action :
    equivExterior Q 1 = 1 ∧ ∀ v : V,
    let c := fun a : ExteriorAlgebra K V ↦ ExteriorAlgebra.ι K v * a +
      contractLeft (Q.associated v) a
    (∀ x : CliffordAlgebra Q, equivExterior Q (ι Q v * x) = c (equivExterior Q x)) ∧
    ∀ a : ExteriorAlgebra K V, c (c a) = Q v • a := by
  refine ⟨by simp, fun v ↦ ?_⟩
  let c := fun a : ExteriorAlgebra K V ↦ ExteriorAlgebra.ι K v * a +
    contractLeft (Q.associated v) a
  have hm (y : CliffordAlgebra Q) : equivExterior Q (ι Q v * y) = c (equivExterior Q y) := by
    simpa [c, equivExterior, changeFormEquiv_apply] using
      (changeForm_ι_mul (changeForm.associated_neg_proof (Q := Q)) v y)
  refine ⟨hm, fun a ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (equivExterior Q).surjective a
  change c (c (equivExterior Q x)) = _
  rw [← hm, ← hm, ← mul_assoc, ι_sq_scalar, ← Algebra.smul_def, map_smul]

omit [Invertible (2 : K)] in
private lemma contract_word_zero (d : Module.Dual K V) (l : List V) (h : ∀ v ∈ l, d v = 0) :
    contractLeft d (l.map (ExteriorAlgebra.ι K)).prod = 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons]
    change contractLeft d (ι (0 : QuadraticForm K V) v * _) = 0
    rw [contractLeft_ι_mul, h v (.head _), zero_smul, ih (fun w hw ↦ h w (.tail _ hw)), mul_zero,
      sub_zero]

/-- **Orthogonal Clifford words become exterior words.** Over a field of characteristic other
than two, the canonical linear identification takes the ordered Clifford product of a pairwise
orthogonal list of vectors to its ordered wedge product, including the empty product.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
§2.1, (2.4)–(2.5), p. 10, and §2.3, Definition 2.7, p. 16 (https://arxiv.org/pdf/0907.5356v1),
for products of distinct orthogonal basis vectors. The canonical-map statement for arbitrary
pairwise orthogonal lists, including dependent lists and arbitrary dimension, is derived here. -/
theorem equivExterior_prod_of_pairwise_orthogonal (l : List V) (h : l.Pairwise Q.IsOrtho) :
    equivExterior Q (l.map (ι Q)).prod = (l.map (ExteriorAlgebra.ι K)).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.pairwise_cons.mp h
    simp only [List.map_cons, List.prod_cons]
    rw [((equivExterior_chevalley_action Q).2 v).1, ih hl]
    dsimp only
    rw [contract_word_zero (Q.associated v) l, add_zero]
    exact fun w hw ↦ Q.associated_isOrtho.mpr (hv w hw)

omit [Invertible (2 : K)] in
private lemma commute_word (v : V) (l : List V) (h : ∀ w ∈ l, Q.IsOrtho v w) :
    (l.map (ι Q)).prod * ι Q v = (-1 : K)^l.length • (ι Q v * (l.map (ι Q)).prod) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [mul_assoc, ih (fun a ha ↦ h a (.tail _ ha)), mul_smul_comm, ← mul_assoc,
      ι_mul_ι_comm_of_isOrtho ((h w (.head _)).symm), neg_mul, mul_assoc, mul_smul, neg_one_smul]

omit [Invertible (2 : K)] in
private lemma reverse_word (l : List V) (h : l.Pairwise Q.IsOrtho) :
    reverse (l.map (ι Q)).prod = (-1 : K)^(l.length.choose 2) • (l.map (ι Q)).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.pairwise_cons.mp h
    simp only [List.map_cons, List.prod_cons, List.length_cons, reverse.map_mul, reverse_ι]
    rw [ih hl, smul_mul_assoc, commute_word Q v l hv, smul_smul, ← pow_add,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm (l.length.choose 2)]

variable [FiniteDimensional K V]

-- Products of k distinct orthogonal basis vectors span grade k.
private lemma scalar_on_grade (F : Module.End K (CliffordAlgebra Q)) (k : ℕ) (c : K)
    (hw : ∀ (l : List V), l.length = k → l.Pairwise Q.IsOrtho →
      F (l.map (ι Q)).prod = c • (l.map (ι Q)).prod) {x : CliffordAlgebra Q}
    (hx : equivExterior Q x ∈ ⋀[K]^k V) : F x = c • x := by
  classical
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (Q.associated_isSymm K)
  let T := (equivExterior Q).symm.toLinearMap.comp (⋀[K]^k V).subtype
  have hT : F.comp T = c • T := by
    apply (b.exteriorPower k).ext
    intro s
    let f := b ∘ Set.powersetCard.ofFinEmbEquiv.symm s
    let l := List.ofFn f
    have hl : l.Pairwise Q.IsOrtho := List.pairwise_ofFn.mpr fun i j hij ↦
      Q.associated_isOrtho.mp (hb ((Set.powersetCard.ofFinEmbEquiv.symm s).injective.ne hij.ne))
    have hword : T ((b.exteriorPower k) s) = (l.map (ι Q)).prod := by
      apply (equivExterior Q).injective
      rw [equivExterior_prod_of_pairwise_orthogonal Q l hl]
      change equivExterior Q ((equivExterior Q).symm _) = _
      rw [LinearEquiv.apply_symm_apply, exteriorPower.basis_apply]
      change ExteriorAlgebra.ιMulti K k f = _
      simp [ExteriorAlgebra.ιMulti_apply, l, List.map_ofFn, Function.comp_def]
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, hword] using
      hw l (List.length_ofFn) hl
  have he := LinearMap.congr_fun hT ⟨_, hx⟩
  change F ((equivExterior Q).symm (equivExterior Q x)) =
    c • (equivExterior Q).symm (equivExterior Q x) at he
  simpa only [LinearEquiv.symm_apply_apply] using he

/-- **Signs of Clifford conjugations on a grade.** On grade $k$, the grade involution,
reversion, and Clifford conjugation multiply a multivector by $(-1)^k$, $(-1)^{\binom{k}{2}}$,
and $(-1)^{\binom{k+1}{2}}$, respectively, for any finite-dimensional quadratic space in
characteristic different from two, including degenerate forms.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
§2.3, Definition 2.7, (2.17)–(2.19) and Table 2.1, pp. 16–17
(https://arxiv.org/pdf/0907.5356v1), for the three signs on graded basis elements and their
linear extension. The exterior-transport formulation is derived here. -/
theorem grade_involutions (k : ℕ) (x : CliffordAlgebra Q) (hx : equivExterior Q x ∈ ⋀[K]^k V) :
    involute x = (-1 : K)^k • x ∧ reverse x = (-1 : K)^(k.choose 2) • x ∧
      star x = (-1 : K)^((k+1).choose 2) • x := by
  have hi := scalar_on_grade Q involute.toLinearMap k ((-1 : K)^k)
    (fun l hl _ ↦ hl ▸ involute_prod_map_ι (Q := Q) l) hx
  have hr := scalar_on_grade Q reverse k ((-1 : K)^(k.choose 2))
    (fun l hl ho ↦ hl ▸ reverse_word Q l ho) hx
  refine ⟨hi, hr, ?_⟩
  rw [star_def, show involute x = _ from hi, map_smul, hr, smul_smul, ← pow_add,
    Nat.choose_succ_succ, Nat.choose_one_right]

omit [FiniteDimensional K V] [Invertible (2 : K)] in
private lemma word_parity (l : List V) : (l.map (ι Q)).prod ∈ evenOdd Q (l.length : ZMod 2) := by
  induction l with
  | nil => simpa using (SetLike.one_mem_graded (evenOdd Q))
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm (l.length : ZMod 2) 1]
    exact SetLike.mul_mem_graded (ι_mem_evenOdd_one Q v) ih

local notation "G" => (fun k : ℕ ↦ Submodule.comap (LinearEquiv.toLinearMap (equivExterior Q))
  (⋀[K]^k V))

private lemma grade_le_parity (k : ℕ) : G k ≤ evenOdd Q k := by
  intro x hx
  let P := GradedAlgebra.proj (evenOdd Q) (k : ZMod 2)
  have he : P x = (1 : K) • x := scalar_on_grade Q P k 1 (fun l hl _ ↦ by
    rw [one_smul]
    exact DirectSum.decompose_of_mem_same (evenOdd Q) (hl ▸ word_parity Q l)) hx
  rw [one_smul] at he
  exact he ▸ (DirectSum.decompose (evenOdd Q) x (k : ZMod 2)).property

/-- **Grade decomposition and parity.** Let the vector space be finite-dimensional over a field
of characteristic other than two. Under the canonical identification, the inverse images of the
exterior powers form an internal direct sum; grades above the dimension vanish. The
grade projection fixes its own summand and kills every other one. The even and odd subspaces
are respectively the sums of the even and odd grades, as vector spaces.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
§2.2, Definition 2.6 and (2.16), p. 15; §2.3, Definition 2.7, p. 16
(https://arxiv.org/pdf/0907.5356v1), for the decomposition, grade projections and parity. The
formulation through the canonical identification with the exterior algebra is derived here. -/
theorem grade_decomposition :
    DirectSum.IsInternal G ∧ (∀ k, Module.finrank K V < k → G k = ⊥) ∧
    (∀ k j (x : CliffordAlgebra Q), x ∈ G j → gradeProjection Q k x = if j = k then x else 0) ∧
    ∀ i : ZMod 2, evenOdd Q i = ⨆ (k : ℕ) (_ : (k : ZMod 2) = i), G k := by
  classical
  let e := equivExterior Q
  let E := fun k : ℕ ↦ ⋀[K]^k V
  have hmap (k : ℕ) : G k = (E k).map e.symm.toLinearMap := by
    ext x
    constructor
    · exact fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ E k
      rw [LinearEquiv.apply_symm_apply]
      exact hy
  have hE := DirectSum.Decomposition.isInternal E
  have hG : DirectSum.IsInternal G := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    simp_rw [hmap]
    exact ⟨e.symm.toLinearMap.iSupIndep_map e.symm.injective hE.submodule_iSupIndep, by
      rw [← Submodule.map_iSup, hE.submodule_iSup_eq_top, Submodule.map_top,
        LinearMap.range_eq_top.mpr e.symm.surjective]⟩
  refine ⟨hG, ?_, ?_, ?_⟩
  · intro k hk
    let b := Module.finBasis K V
    have hs := exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq k
      (by simpa using hk)
    rw [hmap, show E k = ⊥ from Submodule.subsingleton_iff_eq_bot.mp hs, Submodule.map_bot]
  · intro k j x hx
    change e.symm (exteriorPower.projection K V k (e x)) = _
    by_cases hj : j = k
    · subst j
      simp only [ite_true, eq_self]
      change e.symm ((exteriorPower.projection K V k) (⟨e x, hx⟩ : ⋀[K]^k V).val) = x
      rw [exteriorPower.projection_subtype_apply, LinearEquiv.symm_apply_apply]
    · have hz : exteriorPower.projection K V k (e x) = 0 :=
        LinearMap.congr_fun (exteriorPower.projection_comp_subtype_ne K V k j hj) ⟨e x, hx⟩
      simp only [hz, Submodule.coe_zero, map_zero, hj, ite_false]
  · intro i
    let S := ⨆ (k : ℕ) (_ : (k : ZMod 2) = i), G k
    let P := GradedAlgebra.proj (evenOdd Q) i
    apply le_antisymm _ (iSup_le fun k ↦ iSup_le fun hk ↦ hk ▸ grade_le_parity Q k)
    intro x hx
    have hP : (⨆ k, G k).map P ≤ S := by
      rw [Submodule.map_iSup]
      refine iSup_le fun k y ⟨z, hz, hzy⟩ ↦ ?_
      subst y
      by_cases hk : (k : ZMod 2) = i
      · have h := DirectSum.decompose_of_mem_same (evenOdd Q) (hk ▸ grade_le_parity Q k hz)
        change (DirectSum.decompose (evenOdd Q) z i : CliffordAlgebra Q) ∈ S
        rw [h]
        exact (le_iSup_of_le k (le_iSup_of_le hk le_rfl) : G k ≤ S) hz
      · have h := DirectSum.decompose_of_mem_ne (evenOdd Q) (grade_le_parity Q k hz) hk
        change (DirectSum.decompose (evenOdd Q) z i : CliffordAlgebra Q) ∈ S
        rw [h]
        exact S.zero_mem
    exact hP ⟨x, hG.submodule_iSup_eq_top ▸ Submodule.mem_top, DirectSum.decompose_of_mem_same _ hx⟩

end CliffordAlgebra
