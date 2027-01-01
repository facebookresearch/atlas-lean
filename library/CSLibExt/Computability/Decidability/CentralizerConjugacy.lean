/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.GroupSubsetMembership
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Group

/-!
# A centralizer criterion for an unsolvable conjugacy problem

Let `H ≤ P` be finitely generated subgroups of a finitely generated group `G`, with `H` normal in
`G`, and let `a ∈ H` have its centralizer in `P`. Then membership in `P` reduces to conjugacy in
`P`: an element `g` of `G` lies in `P` exactly when `g * a * g⁻¹` is conjugate to `a` in `P`.

## Main results

* `not_conjugacyProblemSolvable_of_centralizer_le`: if membership in `P` is undecidable, the
  conjugacy problem of `P` is unsolvable.

## References

* G. Baumslag, M. R. Bridson, C. F. Miller III and H. Short, *Fibre products, non-positive
  curvature, and decision problems*, Comment. Math. Helv. 75 (2000), no. 3, 457–477,
  doi:10.1007/s000140050136 (Lemma 3.3).
-/

public section

namespace Cslib.Decidability.GroupSubsetMembership

open MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted
  (ConjugacyProblemSolvable)

variable {G : Type*} [Group G]

/-- An element `g` lies in a subgroup that contains `a` and its centralizer exactly when
`g * a * g⁻¹` is conjugate to `a` in the subgroup. -/
private theorem mem_iff_conj {P : Subgroup G} {a : G} (hP : Subgroup.centralizer {a} ≤ P) (g : G) :
    g ∈ P ↔ ∃ p ∈ P, p * a * p⁻¹ = g * a * g⁻¹ := by
  refine ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨p, hp, h⟩ => ?_⟩
  have hc : p⁻¹ * g ∈ Subgroup.centralizer {a} := by
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
    calc p⁻¹ * g * a = p⁻¹ * (g * a * g⁻¹) * g := by group
      _ = p⁻¹ * (p * a * p⁻¹) * g := by rw [h]
      _ = a * (p⁻¹ * g) := by group
  simpa only [mul_inv_cancel_left] using P.mul_mem hp (hP hc)

/-- Conjugation of a fixed element `b` of a finitely generated normal subgroup by the value of a
word is computed by words in the generators of the subgroup. -/
private theorem exists_computable_conj {n k : ℕ} {H : Subgroup G} [hH : H.Normal]
    (φ : FreeGroup (Fin n) →* G) {η : FreeGroup (Fin k) →* H} (hη : Function.Surjective η)
    (b : H) : ∃ f : Word n → Word k, Computable f ∧ ∀ w,
      (η (FreeGroup.mk (f w)) : G) = φ (FreeGroup.mk w) * b * (φ (FreeGroup.mk w))⁻¹ := by
  -- a word for the conjugate of each signed generator of `H` by each signed generator of `G`
  have hword (h : H) : ∃ v : Word k, η (FreeGroup.mk v) = h := by
    obtain ⟨x, hx⟩ := hη h
    exact ⟨x.toWord, by rw [FreeGroup.mk_toWord, hx]⟩
  choose word hword using hword
  let c (l : Fin n × Bool) (h : H) : H :=
    ⟨φ (FreeGroup.mk [l]) * h * (φ (FreeGroup.mk [l]))⁻¹, hH.conj_mem h h.2 _⟩
  let T (q : (Fin n × Bool) × (Fin k × Bool)) : Word k := word (c q.1 (η (FreeGroup.mk [q.2])))
  have hstep (l : Fin n × Bool) (v : Word k) :
      (η (FreeGroup.mk (v.flatMap fun x => T (l, x))) : G) =
        φ (FreeGroup.mk [l]) * η (FreeGroup.mk v) * (φ (FreeGroup.mk [l]))⁻¹ := by
    induction v with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons x v ih =>
      have hx : FreeGroup.mk (x :: v) = FreeGroup.mk [x] * FreeGroup.mk v := by
        rw [FreeGroup.mul_mk, List.singleton_append]
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, Subgroup.coe_mul, ih, hword, hx, map_mul,
        Subgroup.coe_mul]
      dsimp only [c]
      group
  refine ⟨fun w => w.foldr (fun l v => v.flatMap fun x => T (l, x)) (word b), ?_, fun w => ?_⟩
  · have hT : Primrec₂ fun (p : Word n × (Fin n × Bool) × Word k) (x : Fin k × Bool) =>
        T (p.2.1, x) :=
      (Primrec.dom_finite T).comp₂ (Primrec₂.pair.comp₂
        ((Primrec.fst.comp Primrec.snd).comp₂ Primrec₂.left) Primrec₂.right)
    exact (Primrec.list_foldr Primrec.id (Primrec.const _)
      (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) hT).to₂).to_comp
  · induction w with
    | nil => simp [hword, ← FreeGroup.one_eq_mk]
    | cons l w ih =>
      have hl : FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := by
        rw [FreeGroup.mul_mk, List.singleton_append]
      dsimp only at ih ⊢
      rw [List.foldr_cons, hstep, ih, hl, map_mul]
      group

/-- **A centralizer criterion for an unsolvable conjugacy problem.** Let $G$ be a finitely generated
group with finitely generated subgroups $H \subseteq P \subseteq G$. Assume that $H$ is a normal
subgroup of $G$ and that some element $a$ of $H$ has its centralizer $C_G(a)$ inside $P$.

Then undecidability of membership in the fixed subgroup $P$ of the fixed group $G$ forces the
conjugacy problem of $P$ to be unsolvable: no algorithm takes two words in the generators of $P$ and
decides whether the elements they represent are conjugate in $P$.

The surjections $\varphi : F(n) \to G$ and $\psi : F(m) \to P$ from finitely generated free groups
are arbitrary choices of finitely many generators of $G$ and of $P$. The conjugacy problem of $P$ is
that of $F(m) / \ker \psi$, whose words are the words in the generators of $P$.

Source: G. Baumslag, M. R. Bridson, C. F. Miller III and H. Short, *Fibre products, non-positive
curvature, and decision problems*, Comment. Math. Helv. 75 (2000), no. 3, 457–477,
https://doi.org/10.1007/s000140050136, Lemma 3.3 and its proof, p. 468. -/
theorem not_conjugacyProblemSolvable_of_centralizer_le {n m : ℕ} {H P : Subgroup G} [H.Normal]
    [Group.FG H] (hHP : H ≤ P) {φ : FreeGroup (Fin n) →* G} (_hφ : Function.Surjective φ)
    {ψ : FreeGroup (Fin m) →* P} (hψ : Function.Surjective ψ) {a : G} (ha : a ∈ H)
    (haP : Subgroup.centralizer {a} ≤ P) (hP : ¬TM2Decidable (subsetMembership φ (P : Set G))) :
    ¬ConjugacyProblemSolvable ψ.ker := by
  intro h
  refine hP (tm2Decidable_iff_computablePred.2 ?_)
  obtain ⟨α, _, θ, hθ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 ‹Group.FG H›
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let η : FreeGroup (Fin k) →* H := θ.comp (FreeGroup.freeGroupCongr e).symm
  have hη : Function.Surjective η := hθ.comp (FreeGroup.freeGroupCongr e).symm.surjective
  obtain ⟨f, hf, hfeval⟩ := exists_computable_conj φ hη ⟨a, ha⟩
  obtain ⟨g, hg, hgeval⟩ :=
    MathlibExt.GroupTheory.WordProblemSolvableShared.exists_computable_word_translation
      ((Subgroup.inclusion hHP).comp η) hψ
  have hgval (v : Word k) : (ψ (FreeGroup.mk (g v)) : G) = η (FreeGroup.mk v) := by
    rw [hgeval]
    rfl
  refine ComputablePred.computable_of_manyOneReducible
    ⟨fun w => (g (f []), g (f w)), (Computable.const _).pair (hg.comp hf), fun w => ?_⟩ h
  have h1 : (ψ (FreeGroup.mk (g (f []))) : G) = a := by
    rw [hgval, hfeval, ← FreeGroup.one_eq_mk]
    simp
  have h2 : (ψ (FreeGroup.mk (g (f w))) : G) =
      φ (FreeGroup.mk w) * a * (φ (FreeGroup.mk w))⁻¹ := by
    rw [hgval, hfeval]
  change φ (FreeGroup.mk w) ∈ P ↔ _
  rw [mem_iff_conj haP]
  simp only [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, ← h2]
  constructor
  · rintro ⟨p, hp, hpa⟩
    obtain ⟨u, hu⟩ := hψ ⟨p, hp⟩
    refine ⟨u, Subtype.ext ?_⟩
    simpa [hu, h1] using hpa
  · rintro ⟨u, hu⟩
    refine ⟨ψ u, (ψ u).2, ?_⟩
    simpa [h1] using congrArg (Subtype.val : P → G) hu

end Cslib.Decidability.GroupSubsetMembership
