/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.StandardTranslation
public import Mathlib.ModelTheory.Semantics

import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.DirectLimit
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Van Benthem's characterization theorem

Pointed sentences and compactness reduce modal definability to preservation
under modal equivalence. Iterated ultrapowers and their elementary direct limit
supply modal saturation.

Source: J. van Benthem, "Modal Correspondence Theory", PhD thesis, University of
Amsterdam, 1976, and "Modal Logic and Classical Logic", Bibliopolis, 1983; see also
P. Blackburn, M. de Rijke, Y. Venema, Modal Logic, Cambridge University Press, 2001,
§2.7.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.Logic.VanBenthemWanted

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cslib.Modal

private def holdsAt {Atom W : Type} (α : (modalLanguage Atom).BoundedFormula Empty 1)
    (M : KripkeModel W Atom) (w : W) : Prop :=
  @BoundedFormula.Realize (modalLanguage Atom) W (kripkeStructure M) Empty 1 α
    Empty.elim (fun _ => w)

private def pointSentence {Atom : Type} (α : (modalLanguage Atom).BoundedFormula Empty 1) :
    (modalLanguage Atom)[[Empty ⊕ Fin 1]].Sentence :=
  α.toFormula.equivSentence

private theorem realize_pointSentence {Atom W : Type} [(modalLanguage Atom).Structure W]
    [(modalLanguage Atom)[[Empty ⊕ Fin 1]].Structure W]
    [((modalLanguage Atom).lhomWithConstants (Empty ⊕ Fin 1)).IsExpansionOn W]
    (α : (modalLanguage Atom).BoundedFormula Empty 1) :
    W ⊨ pointSentence α ↔ α.Realize Empty.elim
      (fun _ => ((modalLanguage Atom).con (Sum.inr (0 : Fin 1) : Empty ⊕ Fin 1) : W)) := by
  rw [pointSentence, Formula.realize_equivSentence, BoundedFormula.realize_toFormula]
  have hv : ((fun a : Empty ⊕ Fin 1 => (↑((modalLanguage Atom).con a) : W)) ∘ Sum.inl) =
      Empty.elim :=
    funext fun x => x.elim
  have hx : ((fun a : Empty ⊕ Fin 1 => (↑((modalLanguage Atom).con a) : W)) ∘ Sum.inr) =
      fun _ : Fin 1 => ((modalLanguage Atom).con (Sum.inr (0 : Fin 1) : Empty ⊕ Fin 1) : W) :=
    funext fun i => congrArg
      (fun j => ((modalLanguage Atom).con (Sum.inr j : Empty ⊕ Fin 1) : W))
      (Subsingleton.elim i 0)
  rw [hv, hx]

private theorem satisfies_conjunction {Atom W : Type} (M : KripkeModel W Atom)
    (w : W) (s : List (Cslib.Modal.Formula Atom)) :
    M.Satisfies w (s.foldr Cslib.Modal.Formula.and Cslib.Modal.Formula.top) ↔
      ∀ φ ∈ s, M.Satisfies w φ := by
  induction s with
  | nil => simp [KripkeModel.satisfies_top]
  | cons φ s ih => simp only [List.foldr_cons, KripkeModel.satisfies_and, ih,
      List.mem_cons, forall_eq_or_imp]

private def modalConsequences {Atom : Type}
    (α : (modalLanguage Atom).BoundedFormula Empty 1) : Set (Cslib.Modal.Formula Atom) :=
  {φ | ∀ {W : Type} (M : KripkeModel W Atom) (w : W), holdsAt α M w → M.Satisfies w φ}

private def translatedTheory {Atom : Type} (Γ : Set (Cslib.Modal.Formula Atom)) :
    (modalLanguage Atom)[[Empty ⊕ Fin 1]].Theory :=
  (fun φ => pointSentence (standardTranslation 1 (.var (Sum.inr 0)) φ)) '' Γ

private def modelOfStructure {Atom : Type} (W : Type) [(modalLanguage Atom).Structure W]
    [Nonempty W] : KripkeModel W Atom where
  nonempty_world := inferInstance
  rel w v := RelMap (L := modalLanguage Atom) (ModalRelations.relR : ModalRelations Atom 2) ![w, v]
  valuation w a := RelMap (L := modalLanguage Atom) (ModalRelations.pred a) ![w]

private theorem structureOfModel {Atom : Type} (W : Type) [(modalLanguage Atom).Structure W]
    [Nonempty W] : kripkeStructure (modelOfStructure (Atom := Atom) W) =
      (inferInstance : (modalLanguage Atom).Structure W) := by
  ext n f xs
  · exact f.elim
  · cases f with
    | relR =>
      change RelMap (L := modalLanguage Atom) ModalRelations.relR ![xs 0, xs 1] ↔
        RelMap (L := modalLanguage Atom) ModalRelations.relR xs
      have hx : ![xs 0, xs 1] = xs := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        have h : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
      rw [hx]
    | pred a =>
      change RelMap (L := modalLanguage Atom) (ModalRelations.pred a) ![xs 0] ↔
        RelMap (L := modalLanguage Atom) (ModalRelations.pred a) xs
      have hx : ![xs 0] = xs := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      rw [hx]

private theorem models_of_modal_entailment {Atom : Type}
    (Γ : Set (Cslib.Modal.Formula Atom))
    (α : (modalLanguage Atom).BoundedFormula Empty 1)
    (hentail : ∀ {W : Type} (M : KripkeModel W Atom) (w : W),
      (∀ φ ∈ Γ, M.Satisfies w φ) → holdsAt α M w) :
    translatedTheory Γ ⊨ᵇ pointSentence α := by
  apply Theory.models_sentence_iff.mpr
  intro N
  let := ((modalLanguage Atom).lhomWithConstants (Empty ⊕ Fin 1)).reduct N
  let M := modelOfStructure (Atom := Atom) N
  let w : N := (modalLanguage Atom).con (Sum.inr (0 : Fin 1) : Empty ⊕ Fin 1)
  have hstr := structureOfModel (Atom := Atom) N
  apply (realize_pointSentence α).mpr
  have h := hentail M w (by
    intro φ hφ
    have hs : N ⊨ pointSentence (standardTranslation 1 (.var (Sum.inr 0)) φ) :=
      Theory.realize_sentence_of_mem (translatedTheory Γ) (Set.mem_image_of_mem _ hφ)
    apply (realize_standardTranslation M 1 (.var (Sum.inr 0)) φ Empty.elim
      (fun _ => w)).mp
    rw [hstr]
    exact (realize_pointSentence _).mp hs)
  change @BoundedFormula.Realize (modalLanguage Atom) N
    (kripkeStructure (modelOfStructure N)) Empty 1 α Empty.elim (fun _ => w) at h
  rw [hstr] at h
  exact h

private theorem finite_modal_entailment {Atom : Type}
    (Γ : Set (Cslib.Modal.Formula Atom))
    (α : (modalLanguage Atom).BoundedFormula Empty 1)
    (hmodels : translatedTheory Γ ⊨ᵇ pointSentence α) :
    ∃ φ : Cslib.Modal.Formula Atom,
      (∀ {W : Type} (M : KripkeModel W Atom) (w : W),
        (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ) ∧
      (∀ {W : Type} (M : KripkeModel W Atom) (w : W),
        M.Satisfies w φ → holdsAt α M w) := by
  classical
  obtain ⟨T0, hT0, hfinite⟩ := Theory.models_iff_finset_models.mp hmodels
  have hex : ∀ σ : T0, ∃ ψ : Cslib.Modal.Formula Atom, ψ ∈ Γ ∧
      pointSentence (standardTranslation 1 (.var (Sum.inr 0)) ψ) = σ.1 :=
    fun σ => hT0 σ.2
  choose ψ hψΓ hψeq using hex
  let s := T0.attach.toList.map ψ
  refine ⟨s.foldr Cslib.Modal.Formula.and Cslib.Modal.Formula.top, ?_, ?_⟩
  · intro W M w hΓ
    apply (satisfies_conjunction M w s).mpr
    intro φ hφ
    obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hφ
    exact hΓ (ψ σ) (hψΓ σ)
  · intro W M w hs
    let : Nonempty W := M.nonempty_world
    let : (modalLanguage Atom).Structure W := kripkeStructure M
    let : (constantsOn (Empty ⊕ Fin 1)).Structure W := constantsOn.structure (fun _ => w)
    have hsat := (satisfies_conjunction M w s).mp hs
    have : W ⊨ (T0 : (modalLanguage Atom)[[Empty ⊕ Fin 1]].Theory) := by
      refine ⟨?_⟩
      intro σ hσ
      have hσeq : pointSentence (standardTranslation 1 (.var (Sum.inr 0))
          (ψ ⟨σ, hσ⟩)) = σ := hψeq ⟨σ, hσ⟩
      rw [← hσeq]
      apply (realize_pointSentence _).mpr
      apply (realize_standardTranslation M 1 (.var (Sum.inr 0)) (ψ ⟨σ, hσ⟩)
        Empty.elim (fun _ => w)).mpr
      apply hsat
      exact List.mem_map.mpr ⟨⟨σ, hσ⟩, by simp, rfl⟩
    exact (realize_pointSentence α).mp (hfinite.realize_sentence W)

private theorem finite_modal_definition {Atom : Type}
    (α : (modalLanguage Atom).BoundedFormula Empty 1)
    (hentail : ∀ {W : Type} (M : KripkeModel W Atom) (w : W),
      (∀ φ ∈ modalConsequences α, M.Satisfies w φ) → holdsAt α M w) :
    ∃ φ : Cslib.Modal.Formula Atom, ∀ {W : Type} (M : KripkeModel W Atom) (w : W),
      holdsAt α M w ↔ M.Satisfies w φ := by
  obtain ⟨φ, hforward, hbackward⟩ := finite_modal_entailment (modalConsequences α) α
    (models_of_modal_entailment (modalConsequences α) α hentail)
  exact ⟨φ, fun M w => ⟨fun h => hforward M w (fun ψ hψ => hψ M w h), hbackward M w⟩⟩

private theorem consequences_entail_of_modal_equivalence {Atom : Type}
    (α : (modalLanguage Atom).BoundedFormula Empty 1)
    (hagrees : ∀ {W V : Type} (M : KripkeModel W Atom) (N : KripkeModel V Atom)
      (w : W) (v : V), (∀ φ, M.Satisfies w φ ↔ N.Satisfies v φ) →
      (holdsAt α M w ↔ holdsAt α N v))
    {W : Type} (M : KripkeModel W Atom) (w : W)
    (hΓ : ∀ φ ∈ modalConsequences α, M.Satisfies w φ) : holdsAt α M w := by
  classical
  let Δ : Set (Cslib.Modal.Formula Atom) := {φ | M.Satisfies w φ}
  have hsat : (translatedTheory Δ ∪ {pointSentence α}).IsSatisfiable := by
    by_contra hnot
    have hneg : translatedTheory Δ ⊨ᵇ pointSentence α.not := by
      apply Theory.models_sentence_iff.mpr
      intro N
      let := ((modalLanguage Atom).lhomWithConstants (Empty ⊕ Fin 1)).reduct N
      rw [realize_pointSentence, BoundedFormula.realize_not]
      intro hα
      have hpoint : N ⊨ pointSentence α := (realize_pointSentence α).mpr hα
      have : N ⊨ translatedTheory Δ ∪ {pointSentence α} := by
        refine ⟨fun σ hσ => ?_⟩
        rcases hσ with hσ | hσ
        · exact Theory.realize_sentence_of_mem (translatedTheory Δ) hσ
        · simpa only [Set.mem_singleton_iff.mp hσ] using hpoint
      exact hnot (Theory.Model.isSatisfiable N)
    obtain ⟨φ, hforward, hbackward⟩ := finite_modal_entailment Δ α.not hneg
    have hφ : M.Satisfies w φ := hforward M w (fun ψ hψ => hψ)
    have hconsequence : Cslib.Modal.Formula.neg φ ∈ modalConsequences α := by
      intro V N v hα
      rw [KripkeModel.satisfies_neg]
      intro hφ'
      exact hbackward N v hφ' hα
    exact (KripkeModel.satisfies_neg M w φ).mp (hΓ _ hconsequence) hφ
  let N0 := hsat.some
  let := ((modalLanguage Atom).lhomWithConstants (Empty ⊕ Fin 1)).reduct N0
  let N := modelOfStructure (Atom := Atom) N0
  let v : N0 := (modalLanguage Atom).con (Sum.inr (0 : Fin 1) : Empty ⊕ Fin 1)
  have hstr := structureOfModel (Atom := Atom) N0
  have hN : ∀ φ ∈ Δ, N.Satisfies v φ := by
    intro φ hφ
    have hs : N0 ⊨ pointSentence (standardTranslation 1 (.var (Sum.inr 0)) φ) :=
      Theory.realize_sentence_of_mem (translatedTheory Δ ∪ {pointSentence α})
        (Or.inl (Set.mem_image_of_mem _ hφ))
    apply (realize_standardTranslation N 1 (.var (Sum.inr 0)) φ Empty.elim
      (fun _ => v)).mp
    rw [hstr]
    exact (realize_pointSentence _).mp hs
  have hequiv : ∀ φ, M.Satisfies w φ ↔ N.Satisfies v φ := by
    intro φ
    refine ⟨fun hφ => hN φ hφ, ?_⟩
    intro hφ
    by_contra hnot
    have hneg : Cslib.Modal.Formula.neg φ ∈ Δ :=
      (KripkeModel.satisfies_neg M w φ).mpr hnot
    exact (KripkeModel.satisfies_neg N v φ).mp (hN _ hneg) hφ
  apply (hagrees M N w v hequiv).mpr
  have hα : N0 ⊨ pointSentence α :=
    Theory.realize_sentence_of_mem (translatedTheory Δ ∪ {pointSentence α})
      (Or.inr rfl)
  change @BoundedFormula.Realize (modalLanguage Atom) N0
    (kripkeStructure (modelOfStructure N0)) Empty 1 α Empty.elim (fun _ => v)
  rw [hstr]
  exact (realize_pointSentence α).mp hα

private def liftModel {Atom W : Type} (M : KripkeModel W Atom) :
    KripkeModel (ULift.{u} W) Atom where
  nonempty_world := M.nonempty_world.map ULift.up
  rel w v := M.rel w.down v.down
  valuation w a := M.valuation w.down a

private def liftEquiv {Atom W : Type} (M : KripkeModel W Atom) :
    @FirstOrder.Language.Equiv (modalLanguage Atom) W (ULift.{u} W)
      (kripkeStructure M) (kripkeStructure (liftModel M)) := by
  let : (modalLanguage Atom).Structure W := kripkeStructure M
  let : (modalLanguage Atom).Structure (ULift.{u} W) := kripkeStructure (liftModel M)
  exact {
    toEquiv := Equiv.ulift.symm
    map_fun' := by intro n f xs; exact f.elim
    map_rel' := by intro n r xs; cases r <;> rfl }

private theorem realize_lift {Atom W : Type}
    (α : (modalLanguage Atom).BoundedFormula Empty 1) (M : KripkeModel W Atom) (w : W) :
    @BoundedFormula.Realize (modalLanguage Atom) (ULift.{u} W)
      (kripkeStructure (liftModel M)) Empty 1 α Empty.elim (fun _ => ULift.up w) ↔
        holdsAt α M w := by
  let : (modalLanguage Atom).Structure W := kripkeStructure M
  let : (modalLanguage Atom).Structure (ULift.{u} W) := kripkeStructure (liftModel M)
  let f := (liftEquiv.{u} M).toElementaryEmbedding
  have hv : f ∘ Empty.elim = (Empty.elim : Empty → ULift.{u} W) :=
    funext fun x => x.elim
  have h := f.map_boundedFormula α Empty.elim (fun _ => w)
  rw [hv] at h
  exact h

private theorem invariant_small {Atom : Type}
    (α : (modalLanguage Atom).BoundedFormula Empty 1)
    (hinv : BisimulationInvariant.{0, u, v} α) : BisimulationInvariant.{0, 0, 0} α := by
  intro W V M N R h w v hr
  have hlift : Bisimulation (liftModel.{u} M) (liftModel.{v} N)
      (fun a b => R a.down b.down) := by
    refine ⟨fun h' a => h.atom_iff h' a, ?_, ?_⟩
    · intro a b a' hab haa'
      obtain ⟨b', hbb', ha'b'⟩ := h.forth hab haa'
      exact ⟨ULift.up b', hbb', ha'b'⟩
    · intro a b b' hab hbb'
      obtain ⟨a', haa', ha'b'⟩ := h.back hab hbb'
      exact ⟨ULift.up a', haa', ha'b'⟩
  exact (realize_lift.{u} α M w).symm.trans
    ((hinv (liftModel.{u} M) (liftModel.{v} N) _ hlift (ULift.up w) (ULift.up v) hr).trans
      (realize_lift.{v} α N v))

private def ModallySaturated {Atom W : Type} (M : KripkeModel W Atom) : Prop :=
  ∀ (w : W) (Γ : Set (Cslib.Modal.Formula Atom)),
    (∀ s : Finset (Cslib.Modal.Formula Atom), (s : Set _) ⊆ Γ →
      ∃ v, M.rel w v ∧ ∀ φ ∈ s, M.Satisfies v φ) →
    ∃ v, M.rel w v ∧ ∀ φ ∈ Γ, M.Satisfies v φ

private theorem agrees_of_truths {Atom W V : Type}
    (M : KripkeModel W Atom) (N : KripkeModel V Atom) (w : W) (v : V)
    (h : ∀ φ, M.Satisfies w φ → N.Satisfies v φ) :
    ∀ φ, M.Satisfies w φ ↔ N.Satisfies v φ := by
  classical
  intro φ
  refine ⟨h φ, ?_⟩
  intro hφ
  by_contra hnot
  exact (KripkeModel.satisfies_neg N v φ).mp
    (h _ ((KripkeModel.satisfies_neg M w φ).mpr hnot)) hφ

private theorem match_successor {Atom W V : Type}
    (M : KripkeModel W Atom) (N : KripkeModel V Atom) (hN : ModallySaturated N)
    (w : W) (v : V) (w' : W)
    (hequiv : ∀ φ, M.Satisfies w φ ↔ N.Satisfies v φ) (hrel : M.rel w w') :
    ∃ v', N.rel v v' ∧ ∀ φ, M.Satisfies w' φ ↔ N.Satisfies v' φ := by
  classical
  obtain ⟨v', hv', htruths⟩ := hN v {φ | M.Satisfies w' φ} (by
    intro s hs
    let φ := s.toList.foldr Cslib.Modal.Formula.and Cslib.Modal.Formula.top
    have hφ : M.Satisfies w' φ := (satisfies_conjunction M w' s.toList).mpr
      (fun ψ hψ => hs (Finset.mem_toList.mp hψ))
    have hdiamond : M.Satisfies w (Cslib.Modal.Formula.dia φ) :=
      (KripkeModel.satisfies_dia M w φ).mpr ⟨w', hrel, hφ⟩
    obtain ⟨v', hv', hφ'⟩ := (KripkeModel.satisfies_dia N v φ).mp
      ((hequiv _).mp hdiamond)
    exact ⟨v', hv', fun ψ hψ => (satisfies_conjunction N v' s.toList).mp hφ' ψ
      (Finset.mem_toList.mpr hψ)⟩)
  exact ⟨v', hv', agrees_of_truths M N w' v' htruths⟩

private theorem saturated_bisimulation {Atom W V : Type}
    (M : KripkeModel W Atom) (N : KripkeModel V Atom)
    (hM : ModallySaturated M) (hN : ModallySaturated N) :
    Bisimulation M N (fun w v => ∀ φ, M.Satisfies w φ ↔ N.Satisfies v φ) := by
  refine ⟨fun h a => h (.atom a), ?_, ?_⟩
  · intro w v w' h hrel
    exact match_successor M N hN w v w' h hrel
  · intro w v v' h hrel
    obtain ⟨w', hw', hequiv⟩ := match_successor N M hM v w v'
      (fun φ => (h φ).symm) hrel
    exact ⟨w', hw', fun φ => (hequiv φ).symm⟩

private noncomputable def modalUltrafilter (Atom : Type) :
    Ultrafilter (Finset (Cslib.Modal.Formula Atom)) :=
  Ultrafilter.of (Filter.atTop : Filter (Finset (Cslib.Modal.Formula Atom)))

private abbrev ModalUltrapower (Atom W : Type) :=
  (modalUltrafilter Atom : Filter (Finset (Cslib.Modal.Formula Atom))).Product (fun _ => W)

private noncomputable def ultrapowerModel {Atom W : Type} (M : KripkeModel W Atom) :
    KripkeModel (ModalUltrapower Atom W) Atom := by
  let : (modalLanguage Atom).Structure W := kripkeStructure M
  let : Nonempty W := M.nonempty_world
  exact modelOfStructure (Atom := Atom) (ModalUltrapower Atom W)

private theorem ultrapower_realize {Atom W : Type} (M : KripkeModel W Atom) {n : ℕ}
    (β : (modalLanguage Atom).BoundedFormula Empty n)
    (xs : Fin n → Finset (Cslib.Modal.Formula Atom) → W) :
    @BoundedFormula.Realize (modalLanguage Atom) (ModalUltrapower Atom W)
      (kripkeStructure (ultrapowerModel M)) Empty n β Empty.elim
      (fun i => (xs i : ModalUltrapower Atom W)) ↔
    ∀ᶠ s in modalUltrafilter Atom,
      @BoundedFormula.Realize (modalLanguage Atom) W (kripkeStructure M) Empty n β
        Empty.elim (fun i => xs i s) := by
  let : (modalLanguage Atom).Structure W := kripkeStructure M
  let : Nonempty W := M.nonempty_world
  have hstr := structureOfModel (Atom := Atom) (ModalUltrapower Atom W)
  change @BoundedFormula.Realize (modalLanguage Atom) (ModalUltrapower Atom W)
    (kripkeStructure (modelOfStructure (ModalUltrapower Atom W))) Empty n β Empty.elim _ ↔ _
  rw [hstr]
  have h := Ultraproduct.boundedFormula_realize_cast (u := modalUltrafilter Atom)
    (M := fun _ => W) β (Empty.elim : Empty → Finset (Cslib.Modal.Formula Atom) → W) xs
  have hx : (fun i : Empty =>
      ((i.elim : Finset (Cslib.Modal.Formula Atom) → W) : ModalUltrapower Atom W)) =
        Empty.elim :=
    funext fun i => i.elim
  have hy : ∀ s : Finset (Cslib.Modal.Formula Atom),
      (fun i : Empty => (i.elim : Finset (Cslib.Modal.Formula Atom) → W) s) =
        (Empty.elim : Empty → W) :=
    fun _ => funext fun i => i.elim
  rw [hx] at h
  simp only [hy] at h
  exact h

private noncomputable def ultrapowerEmbedding {Atom W : Type} (M : KripkeModel W Atom) :
    @ElementaryEmbedding (modalLanguage Atom) W (ModalUltrapower Atom W)
      (kripkeStructure M) (kripkeStructure (ultrapowerModel M)) := by
  let : (modalLanguage Atom).Structure W := kripkeStructure M
  let : Nonempty W := M.nonempty_world
  let us : (modalLanguage Atom).Structure (ModalUltrapower Atom W) := inferInstance
  have hstr : kripkeStructure (ultrapowerModel M) = us :=
    structureOfModel (Atom := Atom) (ModalUltrapower Atom W)
  have hLos : ∀ (n : ℕ) (φ : (modalLanguage Atom).Formula (Fin n)) (xs : Fin n → W),
      @FirstOrder.Language.Formula.Realize (modalLanguage Atom) (ModalUltrapower Atom W)
        us (Fin n) φ
        (fun i => ((fun _ : Finset (Cslib.Modal.Formula Atom) => xs i) : ModalUltrapower Atom W)) ↔
      φ.Realize xs := fun n φ xs =>
    (Ultraproduct.realize_formula_cast (u := modalUltrafilter Atom)
      (M := fun _ => W) φ (fun i _ => xs i)).trans Filter.eventually_const
  let : (modalLanguage Atom).Structure (ModalUltrapower Atom W) :=
    kripkeStructure (ultrapowerModel M)
  refine ⟨fun w => ((fun _ : Finset (Cslib.Modal.Formula Atom) => w) : ModalUltrapower Atom W), ?_⟩
  intro n φ xs
  rw [hstr]
  exact hLos n φ xs

private theorem ultrapower_satisfies {Atom W : Type} (M : KripkeModel W Atom)
    (f : Finset (Cslib.Modal.Formula Atom) → W) (φ : Cslib.Modal.Formula Atom) :
    (ultrapowerModel M).Satisfies (f : ModalUltrapower Atom W) φ ↔
      ∀ᶠ s in modalUltrafilter Atom, M.Satisfies (f s) φ := by
  have h := ultrapower_realize M (standardTranslation 1 (.var (Sum.inr 0)) φ) (fun _ => f)
  exact (realize_standardTranslation (ultrapowerModel M) 1 (.var (Sum.inr 0)) φ
    Empty.elim (fun _ => (f : ModalUltrapower Atom W))).symm.trans
      (h.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun s =>
        realize_standardTranslation M 1 (.var (Sum.inr 0)) φ Empty.elim (fun _ => f s))))

private theorem ultrapower_realizes_types {Atom W : Type} (M : KripkeModel W Atom)
    (w : W) (Γ : Set (Cslib.Modal.Formula Atom))
    (hΓ : ∀ s : Finset (Cslib.Modal.Formula Atom), (s : Set _) ⊆ Γ →
      ∃ v, M.rel w v ∧ ∀ φ ∈ s, M.Satisfies v φ) :
    ∃ v, (ultrapowerModel M).rel (ultrapowerEmbedding M w) v ∧
      ∀ φ ∈ Γ, (ultrapowerModel M).Satisfies v φ := by
  classical
  have hf : ∀ s : Finset (Cslib.Modal.Formula Atom),
      ∃ v, M.rel w v ∧ ∀ φ ∈ s.filter (· ∈ Γ), M.Satisfies v φ :=
    fun s => hΓ (s.filter (· ∈ Γ)) (fun _ h => (Finset.mem_filter.mp h).2)
  choose f hrel hsat using hf
  refine ⟨(f : ModalUltrapower Atom W), ?_, ?_⟩
  · let β : (modalLanguage Atom).BoundedFormula Empty 2 :=
      BoundedFormula.rel ModalRelations.relR ![.var (Sum.inr 0), .var (Sum.inr 1)]
    have h := (ultrapower_realize M β
      ![fun _ => w, f]).mpr (Filter.Eventually.of_forall hrel)
    exact h
  · intro φ hφ
    apply (ultrapower_satisfies M f φ).mpr
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
    apply Filter.eventually_atTop.mpr
    refine ⟨{φ}, fun s hs => hsat s φ ?_⟩
    exact Finset.mem_filter.mpr ⟨hs (Finset.mem_singleton_self _), hφ⟩

private def chainElementary {L : FirstOrder.Language} {G : ℕ → Type}
    [∀ n, L.Structure (G n)] (e : ∀ n, G n ↪ₑ[L] G (n + 1))
    (i j : ℕ) (h : i ≤ j) : G i ↪ₑ[L] G j :=
  Nat.leRecOn h (@fun k f => (e k).comp f) (ElementaryEmbedding.refl L _)

private theorem chainElementary_embedding {L : FirstOrder.Language} {G : ℕ → Type}
    [∀ n, L.Structure (G n)] (e : ∀ n, G n ↪ₑ[L] G (n + 1))
    (i j : ℕ) (h : i ≤ j) :
    (chainElementary e i j h).toEmbedding =
      DirectedSystem.natLERec (fun n => (e n).toEmbedding) i j h := by
  induction h with
  | refl => simp only [chainElementary, DirectedSystem.natLERec, Nat.leRecOn_self]; rfl
  | @step j h ih =>
    simp only [chainElementary, DirectedSystem.natLERec, Nat.leRecOn_succ h]
    simp only [chainElementary, DirectedSystem.natLERec] at ih
    exact congrArg (fun f => (e j).toEmbedding.comp f) ih

private theorem directLimit_realize {L : FirstOrder.Language} {G : ℕ → Type}
    [∀ n, L.Structure (G n)] (e : ∀ n, G n ↪ₑ[L] G (n + 1))
    {α : Type} {n : ℕ} (φ : L.BoundedFormula α n) (i : ℕ) (v : α → G i) (xs : Fin n → G i) :
    let f := DirectedSystem.natLERec (fun k => (e k).toEmbedding)
    φ.Realize (DirectLimit.of L ℕ G f i ∘ v) (DirectLimit.of L ℕ G f i ∘ xs) ↔
      φ.Realize v xs := by
  let f := DirectedSystem.natLERec (fun k => (e k).toEmbedding)
  let of (i : ℕ) := DirectLimit.of L ℕ G f i
  change φ.Realize (of i ∘ v) (of i ∘ xs) ↔ φ.Realize v xs
  induction φ generalizing i with
  | falsum => rfl
  | equal =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq]
  | rel =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel (of i) _ _
  | imp φ ψ ihφ ihψ =>
    rw [BoundedFormula.Realize, ihφ, ihψ, BoundedFormula.Realize]
  | @all n φ ih =>
    rw [BoundedFormula.Realize, BoundedFormula.Realize]
    constructor
    · intro h y
      have h' := h (of i y)
      rw [← Fin.comp_snoc, ih] at h'
      exact h'
    · intro h y
      obtain ⟨j, z, rfl⟩ := DirectLimit.exists_of y
      let k := max i j
      let ei := chainElementary e i k (Nat.le_max_left _ _)
      let ej := chainElementary e j k (Nat.le_max_right _ _)
      have hi : of k ∘ ei = of i := by
        funext x
        rw [← ElementaryEmbedding.coe_toEmbedding, chainElementary_embedding]
        exact DirectLimit.of_f
      have hj : of k (ej z) = of j z := by
        rw [← ElementaryEmbedding.coe_toEmbedding, chainElementary_embedding]
        exact DirectLimit.of_f
      have h' := (ei.map_boundedFormula φ.all v xs).mpr h (ej z)
      have h'' := (ih k (ei ∘ v) (Fin.snoc (ei ∘ xs) (ej z))).mpr h'
      simpa only [Fin.comp_snoc, ← Function.comp_assoc, hi, hj] using h''

private theorem embedding_holds {Atom W V : Type}
    (M : KripkeModel W Atom) (N : KripkeModel V Atom)
    (e : @ElementaryEmbedding (modalLanguage Atom) W V (kripkeStructure M) (kripkeStructure N))
    (α : (modalLanguage Atom).BoundedFormula Empty 1) (w : W) :
    holdsAt α N (e w) ↔ holdsAt α M w := by
  let : (modalLanguage Atom).Structure W := kripkeStructure M
  let : (modalLanguage Atom).Structure V := kripkeStructure N
  have hv : e ∘ Empty.elim = (Empty.elim : Empty → V) := funext fun x => x.elim
  simpa only [holdsAt, hv, Function.comp_def] using
    e.map_boundedFormula α Empty.elim (fun _ => w)

private theorem embedding_modal {Atom W V : Type}
    (M : KripkeModel W Atom) (N : KripkeModel V Atom)
    (e : @ElementaryEmbedding (modalLanguage Atom) W V (kripkeStructure M) (kripkeStructure N))
    (w : W) (φ : Cslib.Modal.Formula Atom) :
    N.Satisfies (e w) φ ↔ M.Satisfies w φ :=
  (realize_standardTranslation N 1 (.var (Sum.inr 0)) φ Empty.elim (fun _ => e w)).symm.trans
    ((embedding_holds M N e (standardTranslation 1 (.var (Sum.inr 0)) φ) w).trans
      (realize_standardTranslation M 1 (.var (Sum.inr 0)) φ Empty.elim (fun _ => w)))

private noncomputable def directLimitEmbedding {L : FirstOrder.Language} {G : ℕ → Type}
    [∀ n, L.Structure (G n)] (e : ∀ n, G n ↪ₑ[L] G (n + 1)) (i : ℕ) :
    let f := DirectedSystem.natLERec (fun k => (e k).toEmbedding)
    G i ↪ₑ[L] FirstOrder.Language.DirectLimit G f := by
  let f := DirectedSystem.natLERec (fun k => (e k).toEmbedding)
  let of := DirectLimit.of L ℕ G f i
  refine ⟨of, ?_⟩
  intro n φ xs
  have h := directLimit_realize e φ i xs (default : Fin 0 → G i)
  change BoundedFormula.Realize φ (of ∘ xs) (of ∘ (default : Fin 0 → G i)) ↔
    BoundedFormula.Realize φ xs (default : Fin 0 → G i) at h
  have hx : of ∘ (default : Fin 0 → G i) = default := Subsingleton.elim _ _
  rw [hx] at h
  exact h

private structure ExtensionStage (Atom : Type) where
  World : Type
  model : KripkeModel World Atom

private noncomputable def extensionStage {Atom W : Type} (M : KripkeModel W Atom) :
    ℕ → ExtensionStage Atom
  | 0 => ⟨W, M⟩
  | n + 1 =>
    let previous := extensionStage M n
    ⟨ModalUltrapower Atom previous.World, ultrapowerModel previous.model⟩

private noncomputable def extensionStep {Atom W : Type} (M : KripkeModel W Atom) (n : ℕ) :
    @ElementaryEmbedding (modalLanguage Atom) (extensionStage M n).World
      (extensionStage M (n + 1)).World (kripkeStructure (extensionStage M n).model)
      (kripkeStructure (extensionStage M (n + 1)).model) :=
  ultrapowerEmbedding (extensionStage M n).model

private theorem exists_modally_saturated_extension {Atom W : Type}
    (M : KripkeModel W Atom) :
    ∃ (V : Type) (N : KripkeModel V Atom), ModallySaturated N ∧
      Nonempty (@ElementaryEmbedding (modalLanguage Atom) W V
        (kripkeStructure M) (kripkeStructure N)) := by
  let G : ℕ → Type := fun n => (extensionStage M n).World
  let m (n : ℕ) := (extensionStage M n).model
  let : ∀ n, (modalLanguage Atom).Structure (G n) := fun n => kripkeStructure (m n)
  let e (n : ℕ) : G n ↪ₑ[modalLanguage Atom] G (n + 1) := extensionStep M n
  let f := DirectedSystem.natLERec (fun n => (e n).toEmbedding)
  let D := FirstOrder.Language.DirectLimit G f
  let of (i : ℕ) := directLimitEmbedding e i
  let : Nonempty D := (m 0).nonempty_world.map (of 0)
  let N := modelOfStructure (Atom := Atom) D
  have hstr := structureOfModel (Atom := Atom) D
  let E (i : ℕ) : @ElementaryEmbedding (modalLanguage Atom) (G i) D
      (kripkeStructure (m i)) (kripkeStructure N) :=
    @ElementaryEmbedding.mk (modalLanguage Atom) (G i) D
      (kripkeStructure (m i)) (kripkeStructure N) (of i) (by
        intro n φ xs
        rw [hstr]
        exact (of i).map_formula φ xs)
  refine ⟨D, N, ?_, ⟨E 0⟩⟩
  intro x Γ hΓ
  obtain ⟨i, w, rfl⟩ := DirectLimit.exists_of x
  have hΓi : ∀ s : Finset (Cslib.Modal.Formula Atom), (s : Set _) ⊆ Γ →
      ∃ v, (m i).rel w v ∧ ∀ φ ∈ s, (m i).Satisfies v φ := by
    intro s hs
    let φ := s.toList.foldr Cslib.Modal.Formula.and Cslib.Modal.Formula.top
    obtain ⟨v, hv, hsat⟩ := hΓ s hs
    have hd : N.Satisfies (E i w) (Cslib.Modal.Formula.dia φ) :=
      (KripkeModel.satisfies_dia N _ _).mpr ⟨v, hv,
        (satisfies_conjunction N v s.toList).mpr (fun ψ hψ => hsat ψ (Finset.mem_toList.mp hψ))⟩
    obtain ⟨v', hv', hφ⟩ := (KripkeModel.satisfies_dia (m i) w φ).mp
      ((embedding_modal (m i) N (E i) w _).mp hd)
    exact ⟨v', hv', fun ψ hψ => (satisfies_conjunction (m i) v' s.toList).mp hφ ψ
      (Finset.mem_toList.mpr hψ)⟩
  obtain ⟨z, hz, hsat⟩ := ultrapower_realizes_types (m i) w Γ hΓi
  have hlink : E (i + 1) (ultrapowerEmbedding (m i) w) = E i w := by
    change DirectLimit.of (modalLanguage Atom) ℕ G f (i + 1) (e i w) =
      DirectLimit.of (modalLanguage Atom) ℕ G f i w
    have h := DirectLimit.of_f (f := f) (i := i) (j := i + 1) (hij := Nat.le_succ i) (x := w)
    simp only [f, DirectedSystem.coe_natLERec, Nat.leRecOn_succ'] at h
    exact h
  refine ⟨E (i + 1) z, ?_, fun φ hφ =>
    (embedding_modal (m (i + 1)) N (E (i + 1)) z φ).mpr (hsat φ hφ)⟩
  change N.rel (E i w) (E (i + 1) z)
  rw [← hlink]
  exact (@ElementaryEmbedding.map_rel (modalLanguage Atom) (G (i + 1)) D
    (kripkeStructure (m (i + 1))) (kripkeStructure N) (E (i + 1)) 2
    ModalRelations.relR ![ultrapowerEmbedding (m i) w, z]).mpr hz

private theorem invariant_modal_equivalence {Atom : Type}
    (α : (modalLanguage Atom).BoundedFormula Empty 1)
    (hinv : BisimulationInvariant.{0, 0, 0} α)
    {W V : Type} (M : KripkeModel W Atom) (N : KripkeModel V Atom) (w : W) (v : V)
    (hequiv : ∀ φ, M.Satisfies w φ ↔ N.Satisfies v φ) :
    holdsAt α M w ↔ holdsAt α N v := by
  obtain ⟨W', M', hM', ⟨eM⟩⟩ := exists_modally_saturated_extension M
  obtain ⟨V', N', hN', ⟨eN⟩⟩ := exists_modally_saturated_extension N
  have hequiv' : ∀ φ, M'.Satisfies (eM w) φ ↔ N'.Satisfies (eN v) φ :=
    fun φ => (embedding_modal M M' eM w φ).trans
      ((hequiv φ).trans (embedding_modal N N' eN v φ).symm)
  exact (embedding_holds M M' eM α w).symm.trans
    ((hinv M' N' _ (saturated_bisimulation M' N' hM' hN') (eM w) (eN v) hequiv').trans
      (embedding_holds N N' eN α v))

/-- Van Benthem's characterization theorem: a one-variable first-order formula over
the modal language (binary `R`, unary `P_a`) is bisimulation-invariant iff it is
equivalent, at every world of every Kripke model, to the standard translation of a
modal formula. The forward direction (modal formulas are bisimulation-invariant) is
proved in `CSLibExt/Logics/Modal/StandardTranslation.lean`
(`bisimulationInvariant_standardTranslation`); the converse uses compactness and
saturation.
Source: J. van Benthem, "Modal Correspondence Theory", PhD thesis, University of
Amsterdam, 1976, and "Modal Logic and Classical Logic", Bibliopolis, 1983; see also
P. Blackburn, M. de Rijke, Y. Venema, Modal Logic, Cambridge University Press, 2001,
§2.7. -/
public theorem van_benthem_characterisation {Atom : Type}
    (α : (modalLanguage Atom).BoundedFormula Empty 1)
    (hinv : BisimulationInvariant α) :
    ∃ φ : Cslib.Modal.Formula Atom,
      ∀ {W : Type} (M : Cslib.Modal.KripkeModel W Atom) (w : W),
        @BoundedFormula.Realize (modalLanguage Atom) W (kripkeStructure M) Empty 1 α
          (fun x => x.elim) (fun _ => w) ↔
        @BoundedFormula.Realize (modalLanguage Atom) W (kripkeStructure M) Empty 1
          (standardTranslation 1 (Term.var (Sum.inr (0 : Fin 1))) φ)
          (fun x => x.elim) (fun _ => w)
    := by
  have hinv0 : BisimulationInvariant.{0, 0, 0} α := invariant_small α hinv
  obtain ⟨φ, hφ⟩ := finite_modal_definition α (fun M w hΓ =>
    consequences_entail_of_modal_equivalence α (invariant_modal_equivalence α hinv0) M w hΓ)
  exact ⟨φ, fun M w => (hφ M w).trans
    (realize_standardTranslation M 1 (.var (Sum.inr 0)) φ Empty.elim (fun _ => w)).symm⟩


end Cslib.Logic.VanBenthemWanted
