/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.PrimeModel
public import MathlibExt.ModelTheory.Morley.Stability
public import MathlibExt.ModelTheory.Morley.UniformFiniteness
public import MathlibExt.ModelTheory.Morley.StronglyMinimal
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem

/-!
# The Baldwin–Lachlan theorem: $\omega$-stability without Vaughtian pairs gives categoricity

Following N. Ramsey, *Morley's Categoricity Theorem* (UChicago VIGRE REU 2010), §7, and
D. Marker, *Model Theory: An Introduction* (2002), §6.1.

Let `T` be a complete theory in a countable language, all of whose models are infinite, which is
$\omega$-stable and has no Vaughtian pairs. If $\varphi(x, a)$ defines an infinite set $D$ in a
model $M$, then no proper elementary substructure of $M$ contains $D$ and the parameters
(otherwise the two models would form a Vaughtian pair), so $M$ is prime over $D \cup a$ (a prime
elementary substructure over that set exists by $\omega$-stability) and, by the downward
Löwenheim–Skolem theorem, $|M| = |D|$. Taking a strongly minimal formula over a prime model
$M_0$, two models of the same uncountable cardinality carry strongly minimal sets of that
cardinality, which are related by a partial elementary bijection; primality extends it to an
elementary embedding, which is surjective by the absence of Vaughtian pairs.

## Main results

* `FirstOrder.Language.Theory.surjective_of_defSet_subset_range`,
  `FirstOrder.Language.Theory.eq_top_of_defSet_union_range_subset`: if `T` has no Vaughtian
  pairs, no proper elementary submodel of a model $M$ of `T` contains an infinite set
  $\varphi(M, a)$ defined by a formula in one free variable together with its parameters $a$
  (the second part of Ramsey, Lemma 7.1, in this form; the source assumes $\omega$-stability).
* `FirstOrder.Language.Theory.OmegaStable.isPrimeOver_defSet_union_range`: if `T` is
  $\omega$-stable without Vaughtian pairs, every model $M$ of `T` is prime over such an infinite
  set $\varphi(M, a)$ together with $a$ (the first part of Ramsey, Lemma 7.1, in the same form).
* `FirstOrder.Language.Theory.mk_le_mk_defSet_add_aleph0`,
  `FirstOrder.Language.Theory.mk_defSet_eq`: for a countable language and `T` without Vaughtian
  pairs, such an infinite set $\varphi(M, a)$ has the cardinality of $M$.
* `FirstOrder.Language.Theory.categorical_of_omegaStable_of_not_hasVaughtianPair`: the
  Baldwin–Lachlan theorem, converse direction (Ramsey, Theorem 7.2; Marker, §6.1): a complete
  theory in a countable language with only infinite models that is $\omega$-stable and has no
  Vaughtian pairs is $\mu$-categorical for every uncountable $\mu$.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder

namespace Language

section PrimeOver

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- If `e : P ↪ₑ[L] M` is surjective and `P` is prime over $e^{-1}(A)$, then `M` is prime over
`A`. -/
theorem IsPrimeOver.of_surjective {P : Type w} [L.Structure P] {A : Set M} (e : P ↪ₑ[L] M)
    (he : Function.Surjective e) (h : L.IsPrimeOver (e ⁻¹' A)) : L.IsPrimeOver A := by
  intro N _ f hf
  obtain ⟨g', hg'⟩ := h N (fun x => f ⟨e x, x.2⟩) fun k ψ x =>
    (e.map_formula ψ _).symm.trans (hf k ψ fun i => ⟨e (x i), (x i).2⟩)
  refine ⟨⟨fun y => g' (Function.surjInv he y), fun k ψ x => ?_⟩, fun z => ?_⟩
  · have hx : x = e ∘ (Function.surjInv he ∘ x) :=
      funext fun i => (Function.surjInv_eq he _).symm
    conv_rhs => rw [hx]
    rw [e.map_formula]
    exact g'.map_formula ψ (Function.surjInv he ∘ x)
  · have hz : Function.surjInv he z ∈ e ⁻¹' A := by
      rw [mem_preimage, Function.surjInv_eq he]
      exact z.2
    refine (hg' ⟨_, hz⟩).trans (congrArg f (Subtype.ext ?_))
    exact Function.surjInv_eq he _

end PrimeOver

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {n : ℕ}
  {φ : L.Formula (Unit ⊕ Fin n)}

/-! ### No proper elementary submodel contains an infinite definable set -/

/-- **Ramsey, Lemma 7.1** (second part) (the source states it for $\omega$-stable $T$; its proof
of this part uses only the absence of Vaughtian pairs), for elementary embeddings and a set
$\varphi(P, a)$ in one variable: if `T` has no Vaughtian pairs, `j : P ↪ₑ[L] M` is an elementary
embedding of a model of `T`, and the infinite set $\varphi(P, a)$ has its counterpart
$\varphi(M, j a)$ inside the range of `j`, then `j` is surjective. -/
theorem Theory.surjective_of_defSet_subset_range (hVP : ¬ T.HasVaughtianPair) {P : Type}
    [L.Structure P] [P ⊨ T] (j : P ↪ₑ[L] M) {a : Fin n → P} (ha : (defSet φ a).Infinite)
    (hsub : defSet φ (j ∘ a) ⊆ range j) : Function.Surjective j := by
  have : M ⊨ T := (j.theory_model_iff T).1 inferInstance
  by_contra h
  exact hVP ⟨P, M, _, _, inferInstance, inferInstance, j, n, φ, a, h, ha, hsub⟩

/-- **Ramsey, Lemma 7.1** (second part) (the source states it for $\omega$-stable $T$; its proof
of this part uses only the absence of Vaughtian pairs), for a set $\varphi(M, a)$ in one variable
together with its parameters: if `T` has no Vaughtian pairs and $\varphi(M, a)$ is infinite, then
no proper elementary substructure of $M \models T$ contains $\varphi(M, a)$ and the parameters
$a$. -/
theorem Theory.eq_top_of_defSet_union_range_subset (hVP : ¬ T.HasVaughtianPair) [M ⊨ T]
    {a : Fin n → M} (ha : (defSet φ a).Infinite) {S : L.ElementarySubstructure M}
    (hS : defSet φ a ∪ range a ⊆ S) : S = ⊤ := by
  let b : Fin n → S := fun i => ⟨a i, hS (Or.inr ⟨i, rfl⟩)⟩
  have hab : S.subtype ∘ b = a := rfl
  have hsurj := Theory.surjective_of_defSet_subset_range hVP S.subtype (a := b) (φ := φ)
    (by rwa [← infinite_defSet_comp_iff S.subtype, hab]) (by
      rw [hab, ElementarySubstructure.coe_subtype, Subtype.range_coe]
      exact subset_union_left.trans hS)
  refine SetLike.coe_injective ?_
  rw [ElementarySubstructure.coe_top, eq_univ_iff_forall]
  intro x
  obtain ⟨y, rfl⟩ := hsurj x
  exact y.2

/-! ### Primality over an infinite definable set -/

/-- **Ramsey, Lemma 7.1** (first part), for a set $\varphi(M, a)$ in one variable together with
its parameters: if `T` is $\omega$-stable without Vaughtian pairs and $\varphi(M, a)$ is infinite
in $M \models T$, then `M` is prime over $\varphi(M, a) \cup a$. -/
theorem Theory.OmegaStable.isPrimeOver_defSet_union_range (hω : T.OmegaStable)
    (hVP : ¬ T.HasVaughtianPair) [M ⊨ T] {a : Fin n → M} (ha : (defSet φ a).Infinite) :
    L.IsPrimeOver (defSet φ a ∪ range a) := by
  have : Nonempty M := ⟨ha.nonempty.some⟩
  obtain ⟨S, hAS, hprime, -⟩ := hω.exists_elementarySubstructure_isPrimeOver (defSet φ a ∪ range a)
  have hS := Theory.eq_top_of_defSet_union_range_subset hVP ha hAS
  rw [← ElementarySubstructure.coe_subtype] at hprime
  refine hprime.of_surjective S.subtype fun x => ⟨⟨x, ?_⟩, rfl⟩
  rw [hS]
  exact ElementarySubstructure.mem_top x

/-! ### Cardinality of an infinite definable set -/

/-- Used in **Ramsey, proof of Theorem 7.2**, which takes $\dim \varphi(M) = \kappa$ without this
step: if the language is countable (`hL`), `T` has no Vaughtian pairs and $\varphi(M, a)$ is
infinite in a model $M$ of `T`, then $|M| \le |\varphi(M, a)| + \aleph_0$; derived here by the
downward Löwenheim–Skolem theorem and Lemma 7.1. -/
theorem Theory.mk_le_mk_defSet_add_aleph0 (hL : L.card ≤ ℵ₀) (hVP : ¬ T.HasVaughtianPair)
    [M ⊨ T] {a : Fin n → M} (ha : (defSet φ a).Infinite) : #M ≤ #(defSet φ a) + ℵ₀ := by
  by_contra! h
  obtain ⟨S, hsS, hcard⟩ := exists_elementarySubstructure_card_eq L (defSet φ a ∪ range a)
    (#(defSet φ a) + ℵ₀) le_add_self
    (by
      rw [lift_id, lift_id]
      exact (mk_union_le _ _).trans (add_le_add_right (finite_range a).lt_aleph0.le _))
    (by rw [lift_id, lift_id]; exact hL.trans le_add_self)
    (by rw [lift_id, lift_id]; exact h.le)
  rw [lift_id, lift_id, Theory.eq_top_of_defSet_union_range_subset hVP ha hsS] at hcard
  refine h.ne ?_
  rw [← hcard]
  exact mk_congr (Equiv.subtypeUnivEquiv (ElementarySubstructure.mem_top (L := L) (M := M)))

/-- If the language is countable (`hL`) and `T` has no Vaughtian pairs, every infinite set
$\varphi(M, a) \subseteq M$ defined in a model $M$ of `T` by a formula in one free variable with
parameters $a$ has the cardinality of $M$. -/
theorem Theory.mk_defSet_eq (hL : L.card ≤ ℵ₀) (hVP : ¬ T.HasVaughtianPair) [M ⊨ T]
    {a : Fin n → M} (ha : (defSet φ a).Infinite) : #(defSet φ a) = #M := by
  have h₀ : ℵ₀ ≤ #(defSet φ a) := by
    have := ha.to_subtype
    exact aleph0_le_mk _
  refine le_antisymm (mk_set_le _) ?_
  have := Theory.mk_le_mk_defSet_add_aleph0 hL hVP ha
  rwa [add_eq_left h₀ h₀] at this

/-! ### The Baldwin–Lachlan theorem -/

/-- **The Baldwin–Lachlan theorem**, converse direction (Ramsey, Theorem 7.2; Marker, §6.1): a
complete theory in a countable language with only infinite models that is $\omega$-stable and has
no Vaughtian pairs is $\mu$-categorical for every uncountable $\mu$. -/
theorem Theory.categorical_of_omegaStable_of_not_hasVaughtianPair (hL : L.card ≤ ℵ₀)
    (T : L.Theory) (hT : T.IsComplete) (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T, Infinite M)
    (hω : T.OmegaStable) (hVP : ¬ T.HasVaughtianPair) {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) :
    μ.Categorical T := by
  intro M N hM hN
  -- a prime model `M₀` and a strongly minimal formula `φ(x, a₀)` in it
  obtain ⟨M₀, _, _, _, -, hemb⟩ := hω.exists_prime_model (M := M) hT
  have : Infinite M₀ := Theory.infinite_of_forall_modelType hInf M₀
  obtain ⟨n, φ, a₀, hmin⟩ := hω.exists_isMinimalFormula (M := M₀)
  have hsm := hmin.isStronglyMinimalFormula hVP
  obtain ⟨eM⟩ := hemb M
  obtain ⟨eN⟩ := hemb N
  set aM := eM ∘ a₀ with haM
  set aN := eN ∘ a₀ with haN
  have hsmM : IsStronglyMinimalFormula φ aM := (isStronglyMinimalFormula_comp_iff eM).2 hsm
  have hsmN : IsStronglyMinimalFormula φ aN := (isStronglyMinimalFormula_comp_iff eN).2 hsm
  have hDM : #(defSet φ aM) = μ := (Theory.mk_defSet_eq hL hVP hsmM.1).trans hM
  have hDN : #(defSet φ aN) = μ := (Theory.mk_defSet_eq hL hVP hsmN.1).trans hN
  -- the partial elementary map `aM ↦ aN` on the parameters
  let g₀ : range aM → N := fun z => aN z.2.choose
  have hg₀ : ∀ i, g₀ (rangeFactorization aM i) = aN i := fun i =>
    congrArg eN (eM.injective (rangeFactorization aM i).2.choose_spec)
  have hg₀' : g₀ ∘ rangeFactorization aM = aN := funext hg₀
  have hpe : L.IsPartialElementary (range aM) g₀ := by
    intro k ψ x
    choose c hc using fun i => (x i).2
    have h₁ : Subtype.val ∘ x = aM ∘ c := funext fun i => (hc i).symm
    have h₂ : g₀ ∘ x = aN ∘ c := funext fun i => by
      have : x i = rangeFactorization aM (c i) := Subtype.ext (hc i).symm
      rw [Function.comp_apply, this, hg₀, Function.comp_apply]
    rw [h₁, h₂, haM, haN, Function.comp_assoc, Function.comp_assoc, eM.map_formula,
      eN.map_formula]
  -- a partial elementary bijection `φ(M, aM) → φ(N, aN)` over the parameters
  obtain ⟨f, hf, hfg, hbij⟩ := hsmM.exists_isPartialElementary_bijOn_of_mk_eq hL hpe
    (hDM ▸ hμ) (by rw [hg₀', hDN, hDM])
  rw [hg₀'] at hbij
  -- extend it to `M` by primality, and conclude by the absence of Vaughtian pairs
  obtain ⟨g, hgf⟩ := hω.isPrimeOver_defSet_union_range hVP hsmM.1 N f hf
  have hga : g ∘ aM = aN := funext fun i =>
    ((hgf ⟨aM i, Or.inr ⟨i, rfl⟩⟩).trans (hfg (rangeFactorization aM i))).trans (hg₀ i)
  have hsurj : Function.Surjective g := by
    refine Theory.surjective_of_defSet_subset_range hVP g hsmM.1 ?_
    rw [hga]
    intro y hy
    obtain ⟨x, -, rfl⟩ := hbij.surjOn hy
    exact ⟨x, hgf x⟩
  exact ⟨g.equivOfSurjective hsurj⟩

end Language

end FirstOrder
