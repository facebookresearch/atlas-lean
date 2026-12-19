/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SchreierTransversal
public import MathlibExt.RepresentationTheory.InducedCharacterCoinduced
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Coset discovery tree and generator positions

For a finitely generated group `G` with generating tuple `s : Fin m → G` and a finite-index
subgroup `H` of index `n`, builds a right transversal `T` rooted at `1` and a breadth-first
coset discovery tree on the right cosets `H \ G` using `n - 1` coset–generator positions with
identity Schreier factors, leaving `n * m - (n - 1)` non-tree positions.

## References

* [A. Hulpke, *Notes on Computational Group Theory* (§I.4, Algorithm I.17, p. 9, and Note I.19,
  p. 10; §III.8, redundant-index-pair paragraph before Theorem III.30, p. 82)][hulpke2010cgt]
-/

set_option autoImplicit false

namespace Subgroup.RightTransversal

section Helpers

variable {G : Type*} [Group G] (H : Subgroup G)

/-- Bijection between the right cosets `H \ G` and the left cosets `G ⧸ H` via inversion. -/
private def rightCosetsEquivLeftCosets :
    Representation.InducedCharacter.RightCosets H ≃ G ⧸ H where
  toFun q := Quotient.liftOn' q (fun x : G ↦ QuotientGroup.mk (s := H) x⁻¹) (fun x y h ↦ by
    rw [QuotientGroup.rightRel_apply] at h
    exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem h))
  invFun q := Quotient.liftOn' q (fun x : G ↦ (Quotient.mk'' x⁻¹ :
      Representation.InducedCharacter.RightCosets H)) (fun x y h ↦ by
    rw [QuotientGroup.leftRel_apply] at h
    refine Quotient.sound' ?_
    rw [QuotientGroup.rightRel_apply]
    simpa [mul_assoc] using H.inv_mem h)
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    change (Quotient.mk'' (x⁻¹)⁻¹ : Representation.InducedCharacter.RightCosets H) =
      Quotient.mk'' x
    rw [inv_inv]
  right_inv q := QuotientGroup.induction_on q fun x ↦ by
    change QuotientGroup.mk (s := H) (x⁻¹)⁻¹ = QuotientGroup.mk (s := H) x
    rw [inv_inv]

private lemma cosetMul_one (q : Representation.InducedCharacter.RightCosets H) :
    Representation.InducedCharacter.cosetMul q (1 : G) = q :=
  Quotient.inductionOn' q fun x ↦ by
    change (Quotient.mk'' (x * 1) : Representation.InducedCharacter.RightCosets H) =
      Quotient.mk'' x
    rw [mul_one]

private lemma cosetMul_mul (q : Representation.InducedCharacter.RightCosets H) (x y : G) :
    Representation.InducedCharacter.cosetMul q (x * y) =
      Representation.InducedCharacter.cosetMul
        (Representation.InducedCharacter.cosetMul q x) y :=
  Quotient.inductionOn' q fun g ↦ by
    change (Quotient.mk'' (g * (x * y)) : Representation.InducedCharacter.RightCosets H) =
      Quotient.mk'' (g * x * y)
    rw [mul_assoc]

/-- Every right coset of a finite-index subgroup is reachable from `H · 1` by a finite forward
word in the generators `s : Fin m → G`. -/
private lemma exists_word_reaching [H.FiniteIndex] {m : ℕ} (s : Fin m → G)
    (hgen : Subgroup.closure (Set.range s) = ⊤) :
    let Q := Representation.InducedCharacter.RightCosets H
    let root : Q := Quotient.mk'' (1 : G)
    ∀ q : Q, ∃ l : List (Fin m),
      l.foldl (fun r i ↦ Representation.InducedCharacter.cosetMul r (s i)) root = q := by
  intro Q root
  have : Finite Q := Finite.of_equiv (G ⧸ H) (rightCosetsEquivLeftCosets H).symm
  let step (r : Q) (i : Fin m) : Q := Representation.InducedCharacter.cosetMul r (s i)
  let Reach : Set Q := {q | ∃ l : List (Fin m), l.foldl step root = q}
  have hstep_mem : ∀ i : Fin m, ∀ q ∈ Reach, step q i ∈ Reach := by
    rintro i q ⟨l, rfl⟩
    exact ⟨l ++ [i], by simp [step]⟩
  have hstep_inv_mem : ∀ i : Fin m, ∀ q ∈ Reach,
      Representation.InducedCharacter.cosetMul q (s i)⁻¹ ∈ Reach := by
    intro i q hq
    let f : Reach → Reach := fun r ↦ ⟨step r.1 i, hstep_mem i r.1 r.2⟩
    have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ Subtype.ext <| by
      have h' := congrArg
        (fun r : Reach ↦ Representation.InducedCharacter.cosetMul r.1 (s i)⁻¹) h
      simpa [f, step, ← cosetMul_mul, mul_inv_cancel, cosetMul_one] using h'
    obtain ⟨r, hr⟩ := Finite.surjective_of_injective hf_inj ⟨q, hq⟩
    have h' := congrArg
      (fun x : Reach ↦ Representation.InducedCharacter.cosetMul x.1 (s i)⁻¹) hr
    have hr_eq : r.1 = Representation.InducedCharacter.cosetMul q (s i)⁻¹ := by
      simpa [f, step, ← cosetMul_mul, mul_inv_cancel, cosetMul_one] using h'
    exact hr_eq ▸ r.2
  let K : Subgroup G :=
    { carrier := {g : G | ∀ q : Q, q ∈ Reach ↔
        Representation.InducedCharacter.cosetMul q g ∈ Reach}
      one_mem' := fun q ↦ by rw [cosetMul_one]
      mul_mem' := fun {a b} ha hb q ↦ by
        rw [cosetMul_mul]
        exact (ha q).trans (hb _)
      inv_mem' := fun {a} ha q ↦ by
        have h := ha (Representation.InducedCharacter.cosetMul q a⁻¹)
        rw [← cosetMul_mul, inv_mul_cancel, cosetMul_one] at h
        exact h.symm }
  have hK : K = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩ q
    constructor
    · exact fun hq ↦ hstep_mem i q hq
    · intro hq
      have h := hstep_inv_mem i _ hq
      rwa [← cosetMul_mul, mul_inv_cancel, cosetMul_one] at h
  intro q
  refine Quotient.inductionOn' q fun g ↦ ?_
  have hg : g ∈ K := hK.symm ▸ Subgroup.mem_top g
  have hroot : root ∈ Reach := ⟨[], rfl⟩
  have hmem : Representation.InducedCharacter.cosetMul root g ∈ Reach := (hg root).mp hroot
  have hmem' : (Quotient.mk'' g : Q) ∈ Reach := by
    simpa [root, Representation.InducedCharacter.cosetMul_mk, one_mul] using hmem
  exact hmem'

end Helpers

/-- **Counting the generator positions outside the coset tree.** If `s : Fin m → G`
generates `G` and `H` has finite index `n`, there are a right transversal `T`, a set `tree`
of coset–generator positions, and a depth function `depth : Q → ℕ` (with `Q` the right cosets
and `root = H · 1`) such that:
- the root representative equals `1`, i.e., `(rep root : G) = 1`;
- `next : (q, i) ↦ q · s i` maps `tree` bijectively onto the nonroot cosets `{q | q ≠ root}`;
- `depth root = 0`, and `depth p.1 < depth (next p)` for every `p ∈ tree`;
- at every indexed coset–generator position `p : Q × Fin m` (not only tree transitions),
  `rep (next p) = T.schreierRep (rep p.1) (s p.2)`;
- every tree transition `p ∈ tree` has identity Schreier factor
  `T.schreierFactor (rep p.1) (s p.2) = 1`;
- of all `Nat.card (Q × Fin m) = n * m` positions, `tree.ncard = n - 1` and
  `(Set.univ \ tree).ncard = n * m - (n - 1)`.

Unlike Hulpke's presentation — where Algorithm I.17 and Note I.19 grow a BFS transversal for a
group action orbit on `Ω` from a set `{g₁, …, gₘ}` and §III.8 assumes a finitely presented
group with generating set `{g₁, …, gₘ}` — this formalization applies to an arbitrary group `G`
and finite-index subgroup `H` generated by an indexed tuple `s : Fin m → G` (retaining
distinct indices for repeated entries), proves the global representative law across all
`Q × Fin m`, and discards only `tree` even if non-tree positions also have factor `1`.

Source: [A. Hulpke, *Notes on Computational Group Theory* (§I.4, Algorithm I.17, p. 9, and
Note I.19, p. 10; §III.8, redundant-index-pair paragraph before Theorem III.30,
p. 82)][hulpke2010cgt]. -/
public theorem exists_cosetDiscoveryTree_ncard
    (G : Type*) [Group G] (H : Subgroup G) [H.FiniteIndex]
    (m n : ℕ) (s : Fin m → G)
    (hgen : Subgroup.closure (Set.range s) = ⊤) (hindex : H.index = n) :
    let Q := Representation.InducedCharacter.RightCosets H
    let root : Q := Quotient.mk'' (1 : G)
    let next : Q × Fin m → Q := fun p ↦
      Representation.InducedCharacter.cosetMul p.1 (s p.2)
    ∃ (T : H.RightTransversal) (tree : Set (Q × Fin m)) (depth : Q → ℕ),
      let rep : Q ≃ (T : Set G) := T.2.rightQuotientEquiv
      (rep root : G) = 1 ∧
      Set.BijOn next tree {q | q ≠ root} ∧
      depth root = 0 ∧
      (∀ p ∈ tree, depth p.1 < depth (next p)) ∧
      (∀ p : Q × Fin m, rep (next p) = T.schreierRep (rep p.1) (s p.2)) ∧
      (∀ p ∈ tree, T.schreierFactor (rep p.1) (s p.2) = 1) ∧
      Nat.card (Q × Fin m) = n * m ∧
      tree.ncard = n - 1 ∧
      (Set.univ \ tree).ncard = n * m - (n - 1) := by
  classical
  intro Q root next
  have : Finite Q := Finite.of_equiv (G ⧸ H) (rightCosetsEquivLeftCosets H).symm
  have hQ_card : Nat.card Q = n := by
    rw [Nat.card_congr (rightCosetsEquivLeftCosets H), ← hindex]
    rfl
  let step (r : Q) (i : Fin m) : Q := next (r, i)
  have hreach : ∀ q : Q,
      ∃ k : ℕ, ∃ l : List (Fin m), l.length = k ∧ l.foldl step root = q := by
    intro q
    obtain ⟨l, hl⟩ := exists_word_reaching H s hgen q
    exact ⟨l.length, l, rfl, hl⟩
  let depth : Q → ℕ := fun q ↦ Nat.find (hreach q)
  have hdepth_root : depth root = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (hreach root) ⟨[], rfl, rfl⟩)
  have hparent_exists : ∀ q : Q, q ≠ root →
      ∃ p : Q × Fin m, next p = q ∧ depth p.1 < depth q := by
    intro q hq
    obtain ⟨l, hlen, hfold⟩ := Nat.find_spec (hreach q)
    cases hrev : l.reverse with
    | nil =>
      have hl : l = [] := List.reverse_eq_nil_iff.mp hrev
      subst hl
      exact absurd hfold.symm hq
    | cons i l' =>
      have hl : l = l'.reverse ++ [i] := by
        simpa [List.reverse_cons] using congrArg List.reverse hrev
      let q' : Q := l'.reverse.foldl step root
      refine ⟨(q', i), ?_, ?_⟩
      · simpa [hl, q', step] using hfold
      · have hle : depth q' ≤ l'.reverse.length :=
          Nat.find_min' (hreach q') ⟨l'.reverse, rfl, rfl⟩
        have hlen' : l'.reverse.length + 1 = depth q := by
          simpa [hl] using hlen
        dsimp only
        omega
  let parent (q : Q) (hq : q ≠ root) : Q × Fin m := Classical.choose (hparent_exists q hq)
  have hparent_next : ∀ (q : Q) (hq : q ≠ root), next (parent q hq) = q := fun q hq ↦
    (Classical.choose_spec (hparent_exists q hq)).1
  have hparent_lt : ∀ (q : Q) (hq : q ≠ root), depth (parent q hq).1 < depth q := fun q hq ↦
    (Classical.choose_spec (hparent_exists q hq)).2
  let tree : Set (Q × Fin m) := Set.range fun q : {q : Q // q ≠ root} ↦ parent q.1 q.2
  -- Define coset representatives recursively along the discovery tree.
  let recVal : Q → G := WellFounded.fix (InvImage.wf depth Nat.lt_wfRel.wf) fun q ih ↦
    if hq : q = root then 1
    else ih (parent q hq).1 (hparent_lt q hq) * s (parent q hq).2
  have hrecVal_root : recVal root = 1 := by
    dsimp only [recVal]
    rw [WellFounded.fix_eq]
    simp
  have hrecVal_ne : ∀ (q : Q) (hq : q ≠ root),
      recVal q = recVal (parent q hq).1 * s (parent q hq).2 := fun q hq ↦ by
    conv_lhs => dsimp only [recVal]; rw [WellFounded.fix_eq]
    simp only [hq, ↓reduceDIte]
    rfl
  have hrecVal_mk : ∀ q : Q, (Quotient.mk'' (recVal q) : Q) = q := by
    intro q
    refine WellFounded.induction (C := fun q ↦ (Quotient.mk'' (recVal q) : Q) = q)
      (InvImage.wf depth Nat.lt_wfRel.wf) q fun q ih ↦ ?_
    by_cases hq : q = root
    · subst hq
      rw [hrecVal_root]
    · rw [hrecVal_ne q hq]
      change Representation.InducedCharacter.cosetMul
          (Quotient.mk'' (recVal (parent q hq).1)) (s (parent q hq).2) = q
      rw [ih (parent q hq).1 (hparent_lt q hq)]
      exact hparent_next q hq
  let T : H.RightTransversal := ⟨Set.range recVal, Subgroup.isComplement_range_right hrecVal_mk⟩
  have hbij : Set.BijOn next tree {q | q ≠ root} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨⟨q, hq⟩, rfl⟩
      simpa [hparent_next q hq] using hq
    · rintro p₁ ⟨⟨q₁, h₁⟩, rfl⟩ p₂ ⟨⟨q₂, h₂⟩, rfl⟩ hEq
      have hq : q₁ = q₂ := by
        simpa [hparent_next q₁ h₁, hparent_next q₂ h₂] using hEq
      subst hq
      rfl
    · intro q hq
      exact ⟨parent q hq, ⟨⟨q, hq⟩, rfl⟩, hparent_next q hq⟩
  have hrep_next : ∀ p : Q × Fin m,
      T.2.rightQuotientEquiv (next p) = T.schreierRep (T.2.rightQuotientEquiv p.1) (s p.2) := by
    intro p
    apply T.2.rightQuotientEquiv.symm.injective
    have hmk_left : T.2.rightQuotientEquiv.symm (T.2.rightQuotientEquiv (next p)) = next p :=
      Equiv.symm_apply_apply _ _
    rw [hmk_left]
    have hfac := T.schreierFactor_mul_schreierRep (T.2.rightQuotientEquiv p.1) (s p.2)
    have hmk_right : (Quotient.mk'' (T.schreierRep (T.2.rightQuotientEquiv p.1) (s p.2) : G) : Q) =
        next p := by
      have hq1 : (Quotient.mk'' (T.2.rightQuotientEquiv p.1 : G) : Q) = p.1 :=
        T.2.mk''_rightQuotientEquiv p.1
      have hmul : (Quotient.mk'' ((T.2.rightQuotientEquiv p.1 : G) * s p.2) : Q) = next p := by
        change Representation.InducedCharacter.cosetMul
            (Quotient.mk'' (T.2.rightQuotientEquiv p.1 : G)) (s p.2) = next p
        rw [hq1]
      rw [← hmul, ← hfac]
      refine Quotient.sound' ?_
      rw [QuotientGroup.rightRel_apply]
      simp [mul_assoc]
    have hsymm : ∀ t : (T : Set G), T.2.rightQuotientEquiv.symm t = Quotient.mk'' (t : G) :=
      fun t ↦ by
        have h := T.2.mk''_rightQuotientEquiv (T.2.rightQuotientEquiv.symm t)
        simpa using h.symm
    exact ((hsymm _).trans hmk_right).symm
  have htree_card : tree.ncard = n - 1 := by
    rw [Set.ncard_congr (fun p _ ↦ next p) hbij.mapsTo
      (fun _ _ ha hb h ↦ hbij.injOn ha hb h)
      (fun q hq ↦ by obtain ⟨p, hp, rfl⟩ := hbij.surjOn hq; exact ⟨p, hp, rfl⟩)]
    have hcompl : ({q : Q | q ≠ root} : Set Q) = Set.univ \ {root} := by
      ext q
      simp
    rw [hcompl, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Set.ncard_singleton, hQ_card]
  refine ⟨T, tree, depth, ?_, hbij, hdepth_root, ?_, hrep_next, ?_, ?_, htree_card, ?_⟩
  · -- `(rep root : G) = 1`
    exact (Subgroup.IsComplement.rightQuotientEquiv_apply hrecVal_mk root).trans hrecVal_root
  · -- `∀ p ∈ tree, depth p.1 < depth (next p)`
    rintro p ⟨⟨q, hq⟩, rfl⟩
    rw [hparent_next q hq]
    exact hparent_lt q hq
  · -- `∀ p ∈ tree, T.schreierFactor (rep p.1) (s p.2) = 1`
    rintro p ⟨⟨q, hq⟩, rfl⟩
    apply Subtype.ext
    have hfac := T.schreierFactor_mul_schreierRep
      (T.2.rightQuotientEquiv (parent q hq).1) (s (parent q hq).2)
    rw [← hrep_next (parent q hq), hparent_next q hq] at hfac
    have hval1 : (T.2.rightQuotientEquiv (parent q hq).1 : G) = recVal (parent q hq).1 :=
      Subgroup.IsComplement.rightQuotientEquiv_apply hrecVal_mk _
    have hvalq : (T.2.rightQuotientEquiv q : G) = recVal q :=
      Subgroup.IsComplement.rightQuotientEquiv_apply hrecVal_mk _
    rw [hvalq, hval1, ← hrecVal_ne q hq] at hfac
    exact mul_eq_right.mp hfac
  · -- `Nat.card (Q × Fin m) = n * m`
    rw [Nat.card_prod, hQ_card, Nat.card_fin]
  · -- `(Set.univ \ tree).ncard = n * m - (n - 1)`
    rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_prod, hQ_card, Nat.card_fin,
      htree_card]

end Subgroup.RightTransversal
