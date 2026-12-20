/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic
import MathlibExt.ModelTheory.Morley.Indiscernibles
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Theories categorical in an uncountable cardinal are $\omega$-stable

We prove that a theory in a countable language, all of whose models are infinite, that is
categorical in some uncountable cardinal $\kappa$ is $\omega$-stable: in every model there are
only countably many complete types over each countable set of parameters.

This is the first half of N. Ramsey, *Morley's Categoricity Theorem* (UChicago VIGRE REU 2010),
Thm. 5.4, which states it for complete theories with infinite models; see also D. Marker,
*Model Theory: An Introduction* (2002), §6.1.

## Main results

* `FirstOrder.Language.Theory.omegaStable_of_categorical`: a theory in a countable language with
  only infinite models that is categorical in an uncountable cardinal is $\omega$-stable.

## Implementation notes

If `T` had uncountably many types over a countable set in some model, then some model of
cardinality $\kappa$ would realize uncountably many types over a countable set, whereas the
Ehrenfeucht–Mostowski model of cardinality $\kappa$ realizes only countably many types over each
countable set. In detail: if some model of `T` had uncountably many $n$-types over a countable
set $A$, we realize $\aleph_1$ of them by constants in a model of cardinality $\kappa$
(compactness for the theory of $A$ together with the types, then the Löwenheim–Skolem theorem);
the realizations have pairwise distinct types over the countable set interpreting $A$. The
Ehrenfeucht–Mostowski model of cardinality $\kappa$ from
`FirstOrder.Language.Theory.exists_model_mk_range_tpOver_le` realizes only countably many
$n$-types over each countable set, so the two models are not isomorphic. We work with $n$-types
directly: the counting in the Ehrenfeucht–Mostowski model is done for tuples of any length.
-/

@[expose] public section

open Cardinal Set

namespace FirstOrder

namespace Language

open Structure

section Realize

variable {L : Language.{0, 0}}

variable {M : Type} [L.Structure M] {A : Set M} {α : Type} [Finite α]

/-- Every finite part of a complete type over `A ⊆ M` is realized in `M`. -/
private theorem exists_realize_of_finset (p : L.TypesOver A α)
    (F : Finset (L[[A]][[α]].Sentence)) (hF : ↑F ⊆ (p : L[[A]][[α]].Theory)) :
    ∃ v : α → M, ∀ ψ ∈ F, (Formula.equivSentence.symm ψ).Realize v := by
  obtain ⟨N, w, hw⟩ := Theory.exists_modelType_is_realized_in _ p
  let χ : L[[A]].Formula α := Formula.iInf fun ψ : F => Formula.equivSentence.symm ψ.1
  let θ : L[[A]].Sentence := (χ.relabel Sum.inr : L[[A]].Formula (Empty ⊕ α)).iExs α
  have hN : N ⊨ θ := by
    refine (Formula.realize_iExs).2 ⟨w, ?_⟩
    rw [Formula.realize_relabel]
    refine (BoundedFormula.realize_iInf).2 fun ψ => ?_
    have : ψ.1 ∈ (L[[A]].completeTheory M).typeOf w := hw ▸ hF ψ.2
    exact Theory.CompleteType.mem_typeOf.1 this
  have hM : M ⊨ θ := by
    by_contra h
    have hmem : θ.not ∈ L[[A]].completeTheory M := (Sentence.realize_not M).2 h
    exact (Sentence.realize_not N).1 (Theory.realize_sentence_of_mem _ hmem) hN
  obtain ⟨v, hv⟩ := (Formula.realize_iExs).1 hM
  rw [Formula.realize_relabel] at hv
  exact ⟨v, fun ψ hψ => (BoundedFormula.realize_iInf).1 hv ⟨ψ, hψ⟩⟩

end Realize

section RealizingTypes

variable {L : Language.{0, 0}}

/-- The sentence of `L[[A]][[P × Fin n]]` saying that the constants `(p, i)`, `i : Fin n`,
satisfy the sentence `ψ` of `L[[A]][[Fin n]]`. -/
private def typeSentence {M : Type} {A : Set M} {n : ℕ} {P : Type} (p : P)
    (ψ : L[[A]][[Fin n]].Sentence) : L[[A]][[P × Fin n]].Sentence :=
  Formula.equivSentence ((Formula.equivSentence.symm ψ).relabel fun i => (p, i))

private theorem realize_typeSentence {M : Type} {A : Set M} {n : ℕ} {P : Type} {N : Type}
    [L[[A]].Structure N] [L[[A]][[P × Fin n]].Structure N]
    [(L[[A]].lhomWithConstants (P × Fin n)).IsExpansionOn N] (p : P)
    (ψ : L[[A]][[Fin n]].Sentence) :
    N ⊨ typeSentence p ψ ↔
      (Formula.equivSentence.symm ψ).Realize fun i => (L[[A]].con (p, i) : N) := by
  rw [typeSentence, Formula.realize_equivSentence, Formula.realize_relabel]
  rfl

/-- The theory of `M` with constants for `A`, together with the statements that for each `p ∈ P`
the constants `(p, i)`, `i : Fin n`, satisfy the sentences of `p` in the finite set `D`. -/
private def typesTheory {M : Type} [L.Structure M] {A : Set M} {n : ℕ}
    (P : Set (L.TypesOver A (Fin n))) (D : Finset (P × L[[A]][[Fin n]].Sentence)) :
    L[[A]][[P × Fin n]].Theory :=
  (L[[A]].lhomWithConstants (P × Fin n)).onTheory (L[[A]].completeTheory M) ∪
    {σ | ∃ q ∈ D, q.2 ∈ (q.1.1 : L[[A]][[Fin n]].Theory) ∧ σ = typeSentence q.1 q.2}

/-- The union of the theories `typesTheory P D` over all finite sets `D`. -/
private def realizingTheory {M : Type} [L.Structure M] {A : Set M} {n : ℕ}
    (P : Set (L.TypesOver A (Fin n))) : L[[A]][[P × Fin n]].Theory :=
  ⋃ D, typesTheory (M := M) P D

/-- By compactness, the theory of `M` with constants for `A`, together with new constants
realizing every type of `P`, is satisfiable: each finite part is realized in `M` itself. -/
private theorem isSatisfiable_realizingTheory {M : Type} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} (P : Set (L.TypesOver A (Fin n))) :
    (realizingTheory (M := M) P).IsSatisfiable := by
  classical
  have hmono : Monotone (typesTheory (M := M) P) := fun D D' h =>
    union_subset_union_right _ fun σ ⟨q, hq, h1, h2⟩ => ⟨q, h hq, h1, h2⟩
  refine (Theory.isSatisfiable_directed_union_iff hmono.directed_le).2 fun D => ?_
  have hv : ∀ p : P, ∃ v : Fin n → M, ∀ ψ ∈ (D.filter fun q => q.1 = p ∧
      q.2 ∈ (q.1.1 : L[[A]][[Fin n]].Theory)).image Prod.snd,
      (Formula.equivSentence.symm ψ).Realize v := fun p => by
    refine exists_realize_of_finset p.1 _ fun ψ hψ => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨-, rfl, h⟩ := Finset.mem_filter.1 hq
    exact h
  choose v hv using hv
  let _ : (constantsOn (P × Fin n)).Structure M := constantsOn.structure fun c => v c.1 c.2
  suffices M ⊨ typesTheory P D from Theory.Model.isSatisfiable M
  refine Theory.model_union_iff.2 ⟨(LHom.onTheory_model _ _).2 inferInstance, ⟨fun σ hσ => ?_⟩⟩
  obtain ⟨q, hq, hq1, rfl⟩ := hσ
  rw [realize_typeSentence]
  exact hv q.1 q.2 (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, rfl, hq1⟩, rfl⟩)

/-- In a model of `realizingTheory P`, the constants `(r, i)` realize the type `r`. -/
private theorem realize_of_model_realizingTheory {M : Type} [L.Structure M] {A : Set M}
    {n : ℕ} {P : Set (L.TypesOver A (Fin n))} {N : Type} [L[[A]].Structure N]
    [L[[A]][[P × Fin n]].Structure N] [(L[[A]].lhomWithConstants (P × Fin n)).IsExpansionOn N]
    [N ⊨ realizingTheory (M := M) P] (r : P) {χ : L[[A]][[Fin n]].Sentence} (hχ : χ ∈ r.1) :
    (Formula.equivSentence.symm χ).Realize fun i => (L[[A]].con (r, i) : N) :=
  (realize_typeSentence r χ).1 (Theory.realize_sentence_of_mem (realizingTheory (M := M) P)
    (mem_iUnion.2 ⟨{(r, χ)}, Or.inr ⟨(r, χ), Finset.mem_singleton_self _, hχ, rfl⟩⟩))

/-- If `T` has a model `M` with a countable set `A` and a family `P` of at most `κ` complete
`n`-types over `A`, then `T` has a model of cardinality `κ` realizing `#P` distinct types over a
countable set. -/
private theorem exists_model_realizing_types (hL : L.card ≤ ℵ₀) (T : L.Theory)
    (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T, Infinite M) {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (M : Type) [L.Structure M] [M ⊨ T] [Nonempty M] (A : Set M) (hA : A.Countable) (n : ℕ)
    (P : Set (L.TypesOver A (Fin n))) (hP : #P ≤ κ) :
    ∃ (N : T.ModelType), #N = κ ∧ ∃ B : Set N, B.Countable ∧ ∃ w : P → Fin n → N,
      Function.Injective fun p => L.tpOver B (w p) := by
  let S' : L[[A]][[P × Fin n]].Theory := realizingTheory (M := M) P
  have hS : S'.IsSatisfiable := isSatisfiable_realizingTheory P
  have hTsub : (L[[A]].lhomWithConstants (P × Fin n)).onTheory
      ((L.lhomWithConstants A).onTheory T) ⊆ S' := by
    rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    refine mem_iUnion.2 ⟨∅, Or.inl ⟨_, ?_, rfl⟩⟩
    exact (LHom.realize_onSentence M _ φ).2 (Theory.realize_sentence_of_mem T hφ)
  let toT : S'.ModelType → T.ModelType := fun N =>
    ((N.subtheoryModel hTsub).reduct (L[[A]].lhomWithConstants (P × Fin n))).reduct
      (L.lhomWithConstants A)
  have hcard : Cardinal.lift.{0} L[[A]][[P × Fin n]].card ≤ Cardinal.lift.{0} κ := by
    simp only [card_withConstants, lift_id, mk_prod]
    have hA' : #A ≤ κ := (mk_le_aleph0_iff.2 hA.to_subtype).trans hκ
    have hn : #(Fin n) ≤ κ := (lt_aleph0_of_finite _).le.trans hκ
    calc L.card + #A + #P * #(Fin n) ≤ κ + κ + κ * κ :=
          add_le_add (add_le_add (hL.trans hκ) hA') (mul_le_mul' hP hn)
      _ = κ := by rw [mul_eq_self hκ, add_eq_self hκ, add_eq_self hκ]
  obtain ⟨N, hN⟩ := Theory.exists_model_card_eq ⟨hS.some, hInf (toT hS.some)⟩ κ hκ hcard
  let _ : L[[A]].Structure N := (L[[A]].lhomWithConstants (P × Fin n)).reduct N
  let _ : L.Structure N := (L.lhomWithConstants A).reduct N
  have := hA.to_subtype
  refine ⟨toT N, hN, range fun a : A => (L.con a : N), countable_range _,
    fun p i => (L[[A]].con (p, i) : N), fun p q hpq => ?_⟩
  by_contra hne
  -- a sentence `ψ` in `p` but not in `q` separates the realizations of `p` and `q`
  obtain ⟨ψ, hψp, hψq⟩ : ∃ ψ, ψ ∈ p.1 ∧ ψ ∉ q.1 := by
    by_contra hcon
    push Not at hcon
    refine hne (Subtype.ext (SetLike.ext fun ψ => ⟨hcon ψ, fun hq => ?_⟩))
    by_contra hp
    exact (Theory.CompleteType.not_mem_iff q.1 ψ).1 (hcon _
      ((Theory.CompleteType.not_mem_iff p.1 ψ).2 hp)) hq
  obtain ⟨k, φ, a, hφ⟩ := exists_paramSentence_iff ψ
  have h1 := realize_of_model_realizingTheory (N := N) p ((hφ p.1).2 hψp)
  have h2 := realize_of_model_realizingTheory (N := N) q
    ((Theory.CompleteType.not_mem_iff q.1 _).2 fun h => hψq ((hφ q.1).1 h))
  rw [← paramSentence_not] at h2
  rw [paramSentence, _root_.Equiv.symm_apply_apply, realize_paramFormula'] at h1 h2
  have := (tpOver_eq_tpOver_iff.1 hpq) k φ fun i => ⟨(L.con (a i) : N), a i, rfl⟩
  exact h2 (this.1 h1)

end RealizingTypes

section OmegaStable

variable {L : Language.{0, 0}}

/-- An empty structure has no complete types over its (empty) set of parameters: every model of
its complete theory satisfies `∀ x, ⊥`. -/
private theorem isEmpty_typesOver {M : Type} [L.Structure M] [IsEmpty M] (A : Set M) (α : Type) :
    IsEmpty (L.TypesOver A α) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨N, -⟩ := Theory.exists_modelType_is_realized_in _ p
  let θ : L[[A]].Sentence := (⊥ : L[[A]].BoundedFormula Empty 1).all
  have hθ : θ ∈ L[[A]].completeTheory M := fun x => isEmptyElim x
  obtain ⟨x⟩ := N.nonempty'
  exact Theory.realize_sentence_of_mem _ hθ x

/-- Isomorphisms preserve distinctness of types over a set of parameters. -/
private theorem tpOver_eq_of_equiv {M N : Type} [L.Structure M] [L.Structure N] [Nonempty M]
    [Nonempty N] (f : M ≃[L] N) {B : Set M} {n : ℕ} {v w : Fin n → M}
    (h : L.tpOver (f '' B) (f ∘ v) = L.tpOver (f '' B) (f ∘ w)) :
    L.tpOver B v = L.tpOver B w := by
  refine tpOver_eq_tpOver_iff.2 fun k φ a => ?_
  have := (tpOver_eq_tpOver_iff.1 h) k φ fun i => ⟨f (a i), mem_image_of_mem f (a i).2⟩
  rwa [← StrongHomClass.realize_formula f φ (v := Sum.elim v (Subtype.val ∘ a)),
    ← StrongHomClass.realize_formula f φ (v := Sum.elim w (Subtype.val ∘ a)), Sum.comp_elim,
    Sum.comp_elim]

/-- **A theory in a countable language with only infinite models that is categorical in an
uncountable cardinal is $\omega$-stable** (Ramsey, Thm. 5.4, first half; Marker, §6.1): a theory
`T` in a countable language (`hL`) all of whose models are infinite (`hInf`) that is
$\kappa$-categorical for some $\kappa > \aleph_0$ is $\omega$-stable. The source states it for
complete theories with infinite models; here `hInf` replaces that hypothesis and completeness is
not assumed. -/
theorem Theory.omegaStable_of_categorical (hL : L.card ≤ ℵ₀) (T : L.Theory)
    (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T, Infinite M) {κ : Cardinal.{0}} (hκ : ℵ₀ < κ)
    (hcat : κ.Categorical T) : T.OmegaStable := by
  intro M _ _ A hA n
  rcases isEmpty_or_nonempty M with hM | hM
  · have := isEmpty_typesOver (L := L) A (Fin n)
    rw [mk_eq_zero]
    exact zero_le
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP⟩ := le_mk_iff_exists_set.1 (Order.succ_le_of_lt hlt)
  have hPκ : #P ≤ κ := hP ▸ Order.succ_le_of_lt hκ
  obtain ⟨N, hN, B, hB, w, hw⟩ :=
    exists_model_realizing_types hL T hInf hκ.le M A hA n P hPκ
  have := hInf N
  obtain ⟨E, hE, hfew⟩ := Theory.exists_model_mk_range_tpOver_le hL T N hκ.le
  obtain ⟨f⟩ := hcat N E hN hE
  let g : P → range fun v : Fin n → E => L.tpOver (f '' B) v :=
    fun p => ⟨L.tpOver (f '' B) (f ∘ w p), mem_range_self _⟩
  have hg : Function.Injective g := fun p q h =>
    hw (tpOver_eq_of_equiv f (congrArg Subtype.val h))
  have hB' : #(f '' B) ≤ ℵ₀ := mk_le_aleph0_iff.2 (hB.image f).to_subtype
  have h1 := (mk_le_of_injective hg).trans (hfew (f '' B) n)
  rw [hP] at h1
  exact (Order.lt_succ_of_not_isMax (not_isMax ℵ₀)).not_ge
    (h1.trans ((add_le_add hB' le_rfl).trans aleph0_add_aleph0.le))

end OmegaStable

end Language

end FirstOrder
