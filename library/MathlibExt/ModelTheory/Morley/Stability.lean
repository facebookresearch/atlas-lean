/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
import MathlibExt.ModelTheory.Morley.TypeTree
import Mathlib.ModelTheory.Encoding

/-!
# Consequences of $\omega$-stability

This file proves four consequences of $\omega$-stability used in the proof of Morley's
categoricity theorem along the Baldwin–Lachlan route.

## Main results

* `FirstOrder.Language.Theory.OmegaStable.mk_typesOver_le_mk`: an $\omega$-stable theory in a
  countable language is $\kappa$-stable for every infinite $\kappa$: over an infinite set of
  parameters `A` there are at most $|A|$ complete types in finitely many variables (Marker, Ch. 4).
* `FirstOrder.Language.Theory.OmegaStable.exists_isMinimalFormula`: every infinite model of an
  $\omega$-stable theory has a minimal formula (Ramsey, Thm. 6.7; Marker, Ch. 6).
* `FirstOrder.Language.Theory.OmegaStable.exists_isAleph1MinimalFormula`: every model of an
  $\omega$-stable theory of cardinality at least $\aleph_1$ has a formula with uncountably many
  solutions all of whose definable subsets are countable or co-countable in it (Ramsey,
  Lemma 4.10).
* `FirstOrder.Language.IsAleph1MinimalFormula.exists_typesOver`: the formulas meeting such a
  formula in an uncountable set form a complete $1$-type over the model, which is not realized in
  it, and any countably many of whose formulas have uncountably many common solutions (Ramsey,
  proof of Lemma 4.11).

All four rest on the same tree argument: if every formula of some family splits into two
formulas of the family, then the binary tree of these formulas yields $2^{\aleph_0}$ complete
types over a countable set of parameters, which $\omega$-stability forbids
(`FirstOrder.Language.Theory.OmegaStable.not_isBinaryFormulaTree`).

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU (2010), Lemmas 4.10–4.11,
  Thm. 6.7.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217 (2002), Ch. 4
  and 6.
-/

@[expose] public section

open Cardinal Set

namespace FirstOrder

namespace Language

variable {L : Language.{0, 0}} {M : Type} [L.Structure M]

/-- The formula $\varphi(x, a)$ is $\aleph_1$-minimal in `M`: it has uncountably many solutions, and
every definable subset of its solution set is countable or has countable complement in it. -/
def IsAleph1MinimalFormula {n : ℕ} (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → M) : Prop :=
  ¬ (defSet φ a).Countable ∧ ∀ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → M),
    (defSet φ a ∩ defSet ψ b).Countable ∨ (defSet φ a \ defSet ψ b).Countable

section Counting

variable {A : Set M} {α : Type}

omit [L.Structure M] in
/-- In a countable language there are at most `#A` formulas in countably many variables with
parameters from an infinite set `A`. -/
private theorem card_formula_le [Countable α] (hL : L.card ≤ ℵ₀) (hA : A.Infinite) :
    #(L[[A]].Formula α) ≤ #A := by
  have hA0 : ℵ₀ ≤ #A := by
    have := hA.to_subtype
    exact aleph0_le_mk A
  refine (mk_le_of_injective
    (f := (Sigma.mk 0 : L[[A]].Formula α → Σ n, L[[A]].BoundedFormula α n))
    sigma_mk_injective).trans (BoundedFormula.card_le.trans ?_)
  simp only [lift_id, card_withConstants]
  exact max_le hA0 (add_le_of_le hA0 (mk_le_aleph0.trans hA0)
    (add_le_of_le hA0 (hL.trans hA0) le_rfl))

/-- The counting argument for `κ`-stability (Marker, Ch. 4): if there is no binary tree of
formulas over an infinite set `A`, then there are at most `#A` complete types over `A`. Call a
formula big if more than `#A` types contain it. If every big formula splits into two big
formulas, these form a binary tree. Otherwise some big formula `χ` meets every formula `ψ` or its
negation in a formula that is not big; then all types containing `χ` but no formula `ψ` with
`χ ∧ ψ` small coincide, and the remaining ones are covered by the `#A` small sets of types
containing such a `χ ∧ ψ`, so `χ` is not big. -/
private theorem card_typesOver_le_of_forall_not_isBinaryFormulaTree [Finite α]
    (hL : L.card ≤ ℵ₀) (hA : A.Infinite)
    (htree : ∀ t : List Bool → L[[A]].Formula α, ¬ IsBinaryFormulaTree M t) :
    #(L.TypesOver A α) ≤ #A := by
  have hA0 : ℵ₀ ≤ #A := by
    have := hA.to_subtype
    exact aleph0_le_mk A
  set S : L[[A]].Formula α → Set (L.TypesOver A α) :=
    fun χ => {p | Formula.equivSentence χ ∈ p}
  by_contra hlt
  rw [not_le] at hlt
  have hbig : ∀ χ, #A < #(S χ) → ∃ v : α → M, χ.Realize v := by
    intro χ h
    obtain ⟨p, hp⟩ : (S χ).Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro he
      simp [he] at h
    exact exists_realize_of_equivSentence_mem hp
  by_cases hsplit : ∀ χ, #A < #(S χ) → ∃ ψ, #A < #(S (χ ⊓ ψ)) ∧ #A < #(S (χ ⊓ ψ.not))
  · refine (exists_isBinaryFormulaTree_of_split _ hbig (χ₀ := ⊤) ?_ hsplit).elim
      fun t ht => htree t ht
    have : S ⊤ = Set.univ := eq_univ_of_forall fun p => by
      change p ∈ (L[[A]].completeTheory M).typesWith (Formula.equivSentence ⊤)
      exact Theory.CompleteType.typesWith_top ▸ mem_univ p
    rwa [this, mk_univ]
  · push Not at hsplit
    obtain ⟨χ, hχ, hsmall⟩ := hsplit
    set U := ⋃ ψ : {ψ // ¬ #A < #(S (χ ⊓ ψ))}, S (χ ⊓ ψ.1)
    have hU : #U ≤ #A :=
      (mk_iUnion_le _).trans <| (mul_le_mul' ((mk_subtype_le _).trans (card_formula_le hL hA))
        (ciSup_le' fun ψ => not_lt.1 ψ.2)).trans (mul_eq_self hA0).le
    have hsub : (S χ \ U).Subsingleton := by
      intro p hp q hq
      by_contra hpq
      obtain ⟨σ, hσp, hσq⟩ : ∃ σ, σ ∈ p ∧ σ ∉ q := by
        by_contra! h
        exact hpq (SetLike.ext fun σ => ⟨h σ, fun hq' => by_contra fun hp' =>
          (q.not_mem_iff σ).1 (h _ ((p.not_mem_iff σ).2 hp')) hq'⟩)
      set ψ := Formula.equivSentence.symm σ
      have hψp : Formula.equivSentence ψ ∈ p := by simpa [ψ] using hσp
      have hψq : Formula.equivSentence ψ.not ∈ q :=
        Theory.CompleteType.equivSentence_not_mem_iff.2 (by simpa [ψ] using hσq)
      have h1 : #A < #(S (χ ⊓ ψ)) := by
        by_contra h
        exact hp.2 (mem_iUnion.2
          ⟨⟨ψ, h⟩, Theory.CompleteType.equivSentence_inf_mem_iff.2 ⟨hp.1, hψp⟩⟩)
      have h2 : #A < #(S (χ ⊓ ψ.not)) := by
        by_contra h
        exact hq.2 (mem_iUnion.2
          ⟨⟨ψ.not, h⟩, Theory.CompleteType.equivSentence_inf_mem_iff.2 ⟨hq.1, hψq⟩⟩)
      exact (hsmall ψ h1).not_gt h2
    refine hχ.not_ge ?_
    calc #(S χ) ≤ #(U ∪ (S χ \ U) : Set _) := mk_le_mk_of_subset fun p hp => by
          by_cases h : p ∈ U
          exacts [Or.inl h, Or.inr ⟨hp, h⟩]
      _ ≤ #U + #(S χ \ U : Set _) := mk_union_le _ _
      _ ≤ #A + 1 := add_le_add hU (mk_le_one_iff_set_subsingleton.2 hsub)
      _ = #A := add_one_eq hA0

end Counting

namespace Theory.OmegaStable

variable {T : L.Theory}

/-- **$\omega$-stability implies $\kappa$-stability** (Marker, Ch. 4): if `T` is $\omega$-stable
in a countable language, then over every infinite set of parameters `A` in a model of `T` there
are at most $|A|$ complete types in finitely many variables. -/
theorem mk_typesOver_le_mk (hT : T.OmegaStable) (hL : L.card ≤ ℵ₀) [M ⊨ T] {A : Set M}
    (hA : A.Infinite) (α : Type) [Finite α] : #(L.TypesOver A α) ≤ #A :=
  card_typesOver_le_of_forall_not_isBinaryFormulaTree hL hA hT.not_isBinaryFormulaTree

end Theory.OmegaStable

section Minimal

variable {A : Set M}

/-- The solution set of a formula with parameters is the set defined by its parameter data. -/
private theorem defSet_paramData (χ : L[[A]].Formula Unit) :
    defSet (paramData χ).2.1 (Subtype.val ∘ (paramData χ).2.2) = {x | χ.Realize fun _ => x} := by
  ext x
  rw [mem_defSet, mem_ofPred_eq, ← realize_paramFormula, realize_paramFormula_paramData]

/-- A set defined with parameters from `M` is the solution set of a formula of `L[[M]]`. -/
private theorem defSet_eq_setOf_realize {m : ℕ} (ψ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → M) :
    defSet ψ b = {x | (paramFormula ψ
      (fun i => (⟨b i, mem_univ _⟩ : (Set.univ : Set M)))).Realize fun _ => x} := by
  ext x
  rw [mem_defSet, mem_ofPred_eq, realize_paramFormula]
  rfl

/-- If `D` is uncountable and each of countably many sets `R i` contains all but countably many
points of `D`, then uncountably many points of `D` lie in all the `R i`. -/
private theorem not_countable_inter_iInter {D : Set M} {ι : Type*} [Countable ι] {R : ι → Set M}
    (hD : ¬ D.Countable) (hR : ∀ i, (D \ R i).Countable) : ¬ (D ∩ ⋂ i, R i).Countable := by
  intro hc
  refine hD ((hc.union (countable_iUnion hR)).mono fun x hx => ?_)
  by_cases hx' : ∀ i, x ∈ R i
  · exact Or.inl ⟨hx, mem_iInter.2 hx'⟩
  · push Not at hx'
    obtain ⟨i, hi⟩ := hx'
    exact Or.inr (mem_iUnion.2 ⟨i, hx, hi⟩)

end Minimal

namespace Theory.OmegaStable

variable {T : L.Theory}

/-- In a model of an `ω`-stable theory, for every property `P` of subsets of `M` that implies
nonemptiness and holds for `M`, some `P`-formula does not split into two `P`-formulas: otherwise
the splittings would form a binary tree of formulas. -/
private theorem exists_not_split (hT : T.OmegaStable) [M ⊨ T] (P : Set M → Prop)
    (hP : ∀ s, P s → s.Nonempty) (huniv : P Set.univ) :
    ∃ χ : L[[(Set.univ : Set M)]].Formula Unit, P {x | χ.Realize fun _ => x} ∧
      ∀ ψ : L[[(Set.univ : Set M)]].Formula Unit,
        P {x | χ.Realize (fun _ => x) ∧ ψ.Realize fun _ => x} →
          ¬ P {x | χ.Realize (fun _ => x) ∧ ¬ ψ.Realize fun _ => x} := by
  by_contra! h
  refine (exists_isBinaryFormulaTree_of_split
    (fun χ : L[[(Set.univ : Set M)]].Formula Unit => P {x | χ.Realize fun _ => x})
    (fun χ hχ => ?_) (χ₀ := ⊤) ?_ fun χ hχ => ?_).elim fun t ht => hT.not_isBinaryFormulaTree t ht
  · obtain ⟨x, hx⟩ := hP _ hχ
    exact ⟨fun _ => x, hx⟩
  · simpa using huniv
  · obtain ⟨ψ, h1, h2⟩ := h χ hχ
    exact ⟨ψ, by simpa using h1, by simpa using h2⟩

/-- **Existence of minimal formulas** (Ramsey, Thm. 6.7; Marker, Ch. 6): every infinite
model of an $\omega$-stable theory has a minimal formula. -/
theorem exists_isMinimalFormula (hT : T.OmegaStable) [M ⊨ T] [Infinite M] :
    ∃ (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → M), IsMinimalFormula φ a := by
  obtain ⟨χ, hχ, hsplit⟩ :=
    hT.exists_not_split (M := M) Set.Infinite (fun _ h => h.nonempty) infinite_univ
  refine ⟨_, (paramData χ).2.1, Subtype.val ∘ (paramData χ).2.2, ?_, fun m ψ b => ?_⟩
  · rwa [defSet_paramData]
  · rw [defSet_paramData, defSet_eq_setOf_realize ψ b]
    by_contra! h
    exact hsplit _ h.1 h.2

/-- **Existence of $\aleph_1$-minimal formulas** (Ramsey, Lemma 4.10): every model of an
$\omega$-stable theory of cardinality at least $\aleph_1$ has an $\aleph_1$-minimal formula, one
with uncountably many solutions all of whose definable subsets are countable or co-countable in
it. -/
theorem exists_isAleph1MinimalFormula (hT : T.OmegaStable) [M ⊨ T] (hM : ℵ₁ ≤ #M) :
    ∃ (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → M), IsAleph1MinimalFormula φ a := by
  have huniv : ¬ (Set.univ : Set M).Countable := by
    rw [countable_univ_iff, ← mk_le_aleph0_iff]
    exact fun h => (aleph0_lt_aleph_one.trans_le hM).not_ge h
  obtain ⟨χ, hχ, hsplit⟩ := hT.exists_not_split (M := M) (fun s => ¬ s.Countable)
    (fun _ h => nonempty_iff_ne_empty.2 fun he => h (he ▸ countable_empty)) huniv
  refine ⟨_, (paramData χ).2.1, Subtype.val ∘ (paramData χ).2.2, ?_, fun m ψ b => ?_⟩
  · rwa [defSet_paramData]
  · rw [defSet_paramData, defSet_eq_setOf_realize ψ b]
    by_contra! h
    exact hsplit _ h.1 h.2

end Theory.OmegaStable

namespace IsAleph1MinimalFormula

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

private theorem countable_or_countable {A : Set M} (h : IsAleph1MinimalFormula φ a)
    (χ : L[[A]].Formula Unit) :
    (defSet φ a ∩ {x | χ.Realize fun _ => x}).Countable ∨
      (defSet φ a \ {x | χ.Realize fun _ => x}).Countable := by
  rw [← defSet_paramData]
  exact h.2 _ _ _

/-- If $\varphi(x, a)$ is $\aleph_1$-minimal, then any countably many formulas with parameters that
each have uncountably many solutions in $\varphi(M, a)$ have uncountably many common solutions in
$\varphi(M, a)$. -/
theorem not_countable_inter_setOf_forall (h : IsAleph1MinimalFormula φ a)
    {Δ : Set ((m : ℕ) × L.Formula (Unit ⊕ Fin m) × (Fin m → M))} (hΔ : Δ.Countable)
    (hmem : ∀ x ∈ Δ, ¬ (defSet φ a ∩ defSet x.2.1 x.2.2).Countable) :
    ¬ (defSet φ a ∩ {y | ∀ x ∈ Δ, y ∈ defSet x.2.1 x.2.2}).Countable := by
  have := hΔ.to_subtype
  intro hc
  refine not_countable_inter_iInter (ι := Δ) (R := fun x => defSet x.1.2.1 x.1.2.2) h.1
    (fun x => (h.2 _ _ _).resolve_left (hmem x.1 x.2)) (hc.mono ?_)
  intro y hy
  exact ⟨hy.1, fun x hx => mem_iInter.1 hy.2 ⟨x, hx⟩⟩

/-- **The type of an $\aleph_1$-minimal formula** (Ramsey, proof of Lemma 4.11; the source does
not state the non-realization in `M` explicitly): if $\varphi(x, a)$ is $\aleph_1$-minimal, then
the formulas with parameters from `M` meeting $\varphi(M, a)$ in an uncountable set form a complete
$1$-type `p` over `M`. It is not realized in `M`, and any countably many formulas of `p` have
uncountably many common solutions in $\varphi(M, a)$. -/
theorem exists_typesOver (h : IsAleph1MinimalFormula φ a) :
    ∃ p : L.TypesOver (Set.univ : Set M) Unit,
      (∀ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → (Set.univ : Set M)),
        paramSentence ψ b ∈ p ↔ ¬ (defSet φ a ∩ defSet ψ (Subtype.val ∘ b)).Countable) ∧
      (∀ c : M, haveI : Nonempty M := ⟨c⟩; L.tpOver Set.univ (fun _ => c) ≠ p) ∧
      ∀ Δ : Set (L.ParamFormula (Set.univ : Set M) Unit), Δ.Countable →
        (∀ x ∈ Δ, paramSentence x.2.1 x.2.2 ∈ p) →
          ¬ (defSet φ a ∩ {y | ∀ x ∈ Δ, y ∈ defSet x.2.1 (Subtype.val ∘ x.2.2)}).Countable := by
  have : Nonempty M :=
    (nonempty_iff_ne_empty.2 fun he => h.1 (he ▸ countable_empty) : (defSet φ a).Nonempty).to_type
  set D := defSet φ a
  let R : L[[(Set.univ : Set M)]][[Unit]].Sentence → Set M :=
    fun σ => {x | (Formula.equivSentence.symm σ).Realize fun _ => x}
  let q : Set L[[(Set.univ : Set M)]][[Unit]].Sentence := {σ | ¬ (D ∩ R σ).Countable}
  have hdiff : ∀ σ ∈ q, (D \ R σ).Countable := fun σ hσ =>
    (h.countable_or_countable _).resolve_left hσ
  have hRnot : ∀ σ, R σ.not = (R σ)ᶜ := by
    intro σ
    have : Formula.equivSentence.symm σ.not = (Formula.equivSentence.symm σ).not := by
      rw [_root_.Equiv.symm_apply_eq, Formula.equivSentence_not, _root_.Equiv.apply_symm_apply]
    ext x
    simp only [R, this, mem_ofPred_eq, Formula.realize_not, mem_compl_iff]
  obtain ⟨p, hp⟩ := Theory.CompleteType.exists_superset_of_finite
      (T := L[[(Set.univ : Set M)]].completeTheory M) q fun F hF => by
    obtain ⟨x, -, hx⟩ : (D ∩ ⋂ σ : F, R σ.1).Nonempty :=
      nonempty_iff_ne_empty.2 fun he => not_countable_inter_iInter (ι := F)
        (R := fun σ => R σ.1) h.1 (fun σ => hdiff _ (hF σ.2)) (by rw [he]; exact countable_empty)
    refine ⟨L.tpOver Set.univ (fun _ => x), fun σ hσ => ?_⟩
    exact (Theory.CompleteType.mem_typeOf
      (T := L[[(Set.univ : Set M)]].completeTheory M)).2 (mem_iInter.1 hx ⟨σ, hσ⟩)
  have hq : ∀ σ, σ ∈ p ↔ σ ∈ q := by
    intro σ
    refine ⟨fun hσ hc => ?_, fun hσ => hp hσ⟩
    have hnot : σ.not ∈ q := by
      intro hc'
      rw [hRnot] at hc'
      refine h.1 ((hc.union hc').mono fun x hx => ?_)
      by_cases hxσ : x ∈ R σ
      exacts [Or.inl ⟨hx, hxσ⟩, Or.inr ⟨hx, hxσ⟩]
    exact (p.not_mem_iff σ).1 (hp hnot) hσ
  have hR : ∀ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → (Set.univ : Set M)),
      R (paramSentence ψ b) = defSet ψ (Subtype.val ∘ b) := by
    intro m ψ b
    ext x
    simp only [R, paramSentence, _root_.Equiv.symm_apply_apply, mem_ofPred_eq,
      realize_paramFormula, mem_defSet]
  have hmem : ∀ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → (Set.univ : Set M)),
      paramSentence ψ b ∈ p ↔ ¬ (D ∩ defSet ψ (Subtype.val ∘ b)).Countable := by
    intro m ψ b
    rw [hq, ← hR]
    rfl
  refine ⟨p, hmem, fun c hc => ?_, fun Δ hΔ hΔp => ?_⟩
  · let ψ : L.Formula (Unit ⊕ Fin 1) := (Term.var (Sum.inl ())).equal (Term.var (Sum.inr 0))
    have h1 : paramSentence ψ (fun _ => ⟨c, mem_univ c⟩) ∈ p :=
      hc ▸ (paramSentence_mem_tpOver _ _ _).2 (by simp [ψ, Formula.realize_equal])
    refine (hmem _ _ _).1 h1 ((countable_singleton c).mono fun x hx => ?_)
    simpa [ψ] using hx.2
  · have := hΔ.to_subtype
    intro hc
    refine not_countable_inter_iInter (ι := Δ)
      (R := fun x => defSet x.1.2.1 (Subtype.val ∘ x.1.2.2)) h.1
      (fun x => (h.2 _ _ _).resolve_left ((hmem _ _ _).1 (hΔp x.1 x.2))) (hc.mono ?_)
    intro y hy
    exact ⟨hy.1, fun x hx => mem_iInter.1 hy.2 ⟨x, hx⟩⟩

end IsAleph1MinimalFormula

end Language

end FirstOrder
