/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Deformation
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Gluing equivalences of realizations along skeleta

Let `G` be a subcomplex of a simplicial set `E` over `X` which is equivalent to `E` over every
simplex of `X`. The inclusion of `G` in `E` has the left lifting property against the singular
simplicial maps of all Hurewicz fibrations.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MorphismProperty Opposite

namespace SSet

open BasePullback

variable {R : MorphismProperty SSet.{u}}

/-- **Attaching.** Let `t ≫ r = l ≫ b` be a commutative square of simplicial sets in which
`r : A ⟶ B` and `l : W₀ ⟶ W` are monomorphisms. Suppose that every simplex of `W` whose image in `B`
comes from `A` lies in the image of `W₀`, that every simplex of `B` comes from `A` or from `W`, and
that `b` is injective on the simplices of `W` outside the image of `W₀`. If `l` has the left lifting
property against a class of maps, then so does `r`. -/
theorem llp_of_attach {A B W₀ W : SSet.{u}} {t : W₀ ⟶ A} {l : W₀ ⟶ W} {r : A ⟶ B} {b : W ⟶ B}
    (w : t ≫ r = l ≫ b) [Mono r] [Mono l]
    (h₀ : ∀ (n : ℕ) (x : A _⦋n⦌) (y : W _⦋n⦌), r.app _ x = b.app _ y → y ∈ Set.range (l.app _))
    (h₁ : ∀ (n : ℕ) (z : B _⦋n⦌), z ∈ Set.range (r.app _) ∨ z ∈ Set.range (b.app _))
    (h₂ : ∀ (n : ℕ) (x y : W _⦋n⦌), b.app _ x = b.app _ y → x ∈ Set.range (l.app _) ∨ x = y)
    (hl : R.llp l) : R.llp r := by
  have hinj {U V : SSet.{u}} (f : U ⟶ V) [Mono f] (n : ℕ) :
      Function.Injective (f.app (op ⦋n⦌)) :=
    (mono_iff_injective _).mp inferInstance
  have : IsPushout t l r b := by
    refine .of_forall_isPushout_app fun k => ?_
    obtain ⟨⟨n⟩⟩ := k
    have hw (x : W₀ _⦋n⦌) : r.app _ (t.app _ x) = b.app _ (l.app _ x) := congr($w |>.app _ x)
    have sq : IsPullback (t.app (op ⦋n⦌)) (l.app (op ⦋n⦌)) (r.app (op ⦋n⦌)) (b.app (op ⦋n⦌)) := by
      refine (Types.isPullback_iff _ _ _ _).mpr ⟨congr($w |>.app _), ?_, ?_⟩
      · rintro x y ⟨-, h⟩
        exact hinj l n h
      · intro x y h
        obtain ⟨z, rfl⟩ := h₀ n x y h
        exact ⟨z, hinj r n ((hw z).trans h.symm), rfl⟩
    refine Types.isPushout_of_isPullback_of_mono' sq ?_ ?_
    · exact Set.eq_univ_of_forall (h₁ n)
    · intro x y hx _ hxy
      exact (h₂ n x y hxy).resolve_left hx
  exact MorphismProperty.of_isPushout this hl

/-- Let `F 0 ≤ F 1 ≤ ⋯` be an increasing sequence of subcomplexes of a simplicial set `D` with union
`D`. If the inclusions of each subcomplex in the next one have the left lifting property against a
class of maps, then so does the inclusion of `F 0` in `D`. -/
theorem llp_of_sequence {D : SSet.{u}} (F : ℕ → D.Subcomplex) (hF : ∀ n, F n ≤ F (n + 1))
    (h : ∀ n, R.llp (Subcomplex.homOfLE (hF n))) (htop : ∀ (k : ℕ) (z : D _⦋k⦌), ∃ n,
      z ∈ (F n).obj _) : R.llp (F 0).ι := by
  intro S T r hr
  constructor
  intro u v sq
  let L (n : ℕ) := {w : (F n : SSet.{u}) ⟶ S // w ≫ r = (F n).ι ≫ v}
  have step (n : ℕ) (w : L n) : ∃ w' : L (n + 1), Subcomplex.homOfLE (hF n) ≫ w'.1 = w.1 := by
    have := h n _ hr
    have sq' : CommSq w.1 (Subcomplex.homOfLE (hF n)) r ((F (n + 1)).ι ≫ v) := ⟨by
      rw [w.2]; rfl⟩
    exact ⟨⟨sq'.lift, sq'.fac_right⟩, sq'.fac_left⟩
  choose next hnext using step
  let w : ∀ n, L n := fun n => Nat.rec ⟨u, sq.w⟩ next n
  have hw (n : ℕ) : Subcomplex.homOfLE (hF n) ≫ (w (n + 1)).1 = (w n).1 := hnext n (w n)
  have mono : Monotone F := monotone_nat_of_le_succ hF
  have compat {n m : ℕ} (hnm : n ≤ m) {k : ℕ} (z : D _⦋k⦌) (hz : z ∈ (F n).obj _) :
      (w m).1.app _ ⟨z, mono hnm _ hz⟩ = (w n).1.app _ ⟨z, hz⟩ := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih]
      exact congr($(hw m).app _ ⟨z, mono hm _ hz⟩)
  have compat' {n m : ℕ} {k : ℕ} (z : D _⦋k⦌) (hz : z ∈ (F n).obj _) (hz' : z ∈ (F m).obj _) :
      (w m).1.app _ ⟨z, hz'⟩ = (w n).1.app _ ⟨z, hz⟩ := by
    rcases le_total n m with h | h
    · exact compat h z hz
    · exact (compat h z hz').symm
  choose N hN using htop
  let W : D ⟶ S :=
    { app := fun k => ↾fun z => (w (N k.unop.len z)).1.app k ⟨z, hN k.unop.len z⟩
      naturality := fun k k' f => by
        obtain ⟨⟨k⟩⟩ := k
        obtain ⟨⟨k'⟩⟩ := k'
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        have h1 := NatTrans.naturality_apply (w (N k z)).1 f ⟨z, hN k z⟩
        refine Eq.trans ?_ h1
        exact compat' _ _ _ }
  refine ⟨⟨⟨W, ?_, ?_⟩⟩⟩
  · apply hom_ext_deg
    intro k z
    exact (compat' z.1 z.2 (hN k z.1)).trans rfl
  · apply hom_ext_deg
    intro k z
    exact congr($((w (N k z)).2).app _ ⟨z, hN k z⟩)

/-- The disjoint union of a family of simplicial sets. -/
def sigmaObj {I : Type u} (G : I → SSet.{u}) : SSet.{u} where
  obj c := Σ i, (G i).obj c
  map f := ↾fun z => ⟨z.1, (G z.1).map f z.2⟩
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact Sigma.ext rfl (heq_of_eq ((G z.1).map_id_apply _ z.2))
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_comp_apply (G z.1) f g z.2))

/-- The inclusion of a member of a family of simplicial sets in the disjoint union. -/
def sigmaInj {I : Type u} (G : I → SSet.{u}) (i : I) : G i ⟶ sigmaObj G where
  app _ := ↾fun z => ⟨i, z⟩
  naturality _ _ _ := rfl

/-- The map from a disjoint union of simplicial sets given by a map on every member of the
family. -/
def sigmaDesc {I : Type u} (G : I → SSet.{u}) {S : SSet.{u}} (g : ∀ i, G i ⟶ S) :
    sigmaObj G ⟶ S where
  app k := ↾fun z => (g z.1).app k z.2
  naturality k k' f := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact NatTrans.naturality_apply (g z.1) f z.2

/-- Let `W` be a subcomplex of a disjoint union of simplicial sets. If the inclusions of the parts
of `W` in the members of the family have the left lifting property against a class of maps, then so
does the inclusion of `W`. -/
lemma llp_sigma {I : Type u} (G : I → SSet.{u}) (W : (sigmaObj G).Subcomplex)
    (h : ∀ i, R.llp (W.preimage (sigmaInj G i)).ι) : R.llp W.ι := by
  intro S T r hr
  constructor
  intro u v sq
  let W' (i : I) := W.preimage (sigmaInj G i)
  let t (i : I) : (W' i : SSet.{u}) ⟶ W := Subcomplex.lift ((W' i).ι ≫ sigmaInj G i) (by
    rintro k _ ⟨z, rfl⟩
    exact z.2)
  have sq' (i : I) : CommSq (t i ≫ u) (W' i).ι r (sigmaInj G i ≫ v) := ⟨by
    rw [Category.assoc, sq.w]; rfl⟩
  have (i : I) := h i r hr
  refine ⟨⟨⟨sigmaDesc G fun i => (sq' i).lift, ?_, ?_⟩⟩⟩
  · apply hom_ext_deg
    rintro k ⟨⟨i, z⟩, hz⟩
    exact congr($((sq' i).fac_left).app _ ⟨z, hz⟩)
  · apply hom_ext_deg
    rintro k ⟨i, z⟩
    exact congr($((sq' i).fac_right).app _ z)

section Lattice

variable {D : SSet.{u}} {A B C : D.Subcomplex}

/-- The inclusion of subcomplexes lifts against Hurewicz fibrations. -/
private def EquivLE (A B : D.Subcomplex) : Prop :=
  ∃ h : A ≤ B, hurewiczSing.llp (Subcomplex.homOfLE h)

private lemma EquivLE.refl (A : D.Subcomplex) : EquivLE A A := ⟨le_rfl, by
  have : Subcomplex.homOfLE (le_refl A) = 𝟙 _ := rfl
  rw [this]
  exact MorphismProperty.id_mem _ _⟩

private lemma EquivLE.trans (h : EquivLE A B) (h' : EquivLE B C) : EquivLE A C := by
  obtain ⟨h, hl⟩ := h
  obtain ⟨h', hl'⟩ := h'
  exact ⟨h.trans h', MorphismProperty.comp_mem _ _ _ hl hl'⟩

private lemma EquivLE.cancel (h : EquivLE A B) (h' : EquivLE A C) (hBC : B ≤ C) : EquivLE B C := by
  obtain ⟨h, hl⟩ := h
  obtain ⟨h', hl'⟩ := h'
  exact ⟨hBC, ((RealizationEquiv.of_llp hl).of_comp_left (.of_llp hl')).llp⟩

private lemma EquivLE.sup (h : EquivLE (A ⊓ B) B) : EquivLE A (A ⊔ B) := by
  obtain ⟨_, hl⟩ := h
  have sq : Subcomplex.BicartSq (A ⊓ B) B A (A ⊔ B) := ⟨sup_comm _ _, inf_comm _ _⟩
  exact ⟨le_sup_left, MorphismProperty.of_isPushout sq.isPushout.flip hl⟩

/-- Gluing two equivalences along an equivalence. -/
private lemma EquivLE.glue {G H₁ H₂ : D.Subcomplex} (h₁ : EquivLE (G ⊓ H₁) H₁)
    (h₂ : EquivLE (G ⊓ H₂) H₂)
    (h₁₂ : EquivLE (G ⊓ (H₁ ⊓ H₂)) (H₁ ⊓ H₂)) : EquivLE (G ⊓ (H₁ ⊔ H₂)) (H₁ ⊔ H₂) := by
  have e₁ : EquivLE ((G ⊓ H₁) ⊔ (G ⊓ H₂)) ((G ⊓ H₂) ⊔ H₁) := by
    have e : ((G ⊓ H₁) ⊔ (G ⊓ H₂)) ⊓ H₁ = G ⊓ H₁ := by
      ext k x
      change ((_ ∧ _) ∨ (_ ∧ _)) ∧ _ ↔ _ ∧ _
      tauto
    have := EquivLE.sup (A := (G ⊓ H₁) ⊔ (G ⊓ H₂)) (B := H₁) (by rw [e]; exact h₁)
    convert this using 1
    ext k x
    change (_ ∧ _) ∨ _ ↔ ((_ ∧ _) ∨ (_ ∧ _)) ∨ _
    tauto
  have e₂ : EquivLE ((G ⊓ H₂) ⊔ (H₁ ⊓ H₂)) H₂ := by
    refine EquivLE.cancel (A := G ⊓ H₂) (EquivLE.sup ?_) h₂ (sup_le inf_le_right inf_le_right)
    have e : G ⊓ H₂ ⊓ (H₁ ⊓ H₂) = G ⊓ (H₁ ⊓ H₂) := by
      ext k x
      change (_ ∧ _) ∧ (_ ∧ _) ↔ _ ∧ (_ ∧ _)
      tauto
    rw [e]; exact h₁₂
  have e₃ : EquivLE ((G ⊓ H₂) ⊔ H₁) (((G ⊓ H₂) ⊔ H₁) ⊔ H₂) := by
    refine EquivLE.sup ?_
    have e : ((G ⊓ H₂) ⊔ H₁) ⊓ H₂ = (G ⊓ H₂) ⊔ (H₁ ⊓ H₂) := by
      ext k x
      change ((_ ∧ _) ∨ _) ∧ _ ↔ (_ ∧ _) ∨ (_ ∧ _)
      tauto
    rw [e]; exact e₂
  have e₄ : G ⊓ (H₁ ⊔ H₂) = (G ⊓ H₁) ⊔ (G ⊓ H₂) := by
    ext k x
    change _ ∧ (_ ∨ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
    tauto
  have e₅ : ((G ⊓ H₂) ⊔ H₁) ⊔ H₂ = H₁ ⊔ H₂ := by
    ext k x
    change ((_ ∧ _) ∨ _) ∨ _ ↔ _ ∨ _
    tauto
  rw [e₄, ← e₅]
  exact e₁.trans e₃

private lemma equivLE_top_iff (A : D.Subcomplex) : EquivLE A ⊤ ↔ hurewiczSing.llp A.ι := by
  have e : Subcomplex.homOfLE (le_top : A ≤ ⊤) ≫ (Subcomplex.topIso _).hom = A.ι := rfl
  have key := MorphismProperty.cancel_right_of_respectsIso hurewiczSing.llp
    (Subcomplex.homOfLE (le_top : A ≤ ⊤)) (Subcomplex.topIso D).hom
  rw [e] at key
  exact ⟨fun ⟨_, h⟩ => key.mpr h, fun h => ⟨le_top, key.mp h⟩⟩

end Lattice

private lemma mem_faces {n : ℕ} (S : Finset (Fin (n + 1))) (l : List (Finset (Fin (n + 1))))
    (m : SimplexCategoryᵒᵖ) (x : (Δ[n] : SSet.{u}).obj m) :
    x ∈ (faces.{u} S l).obj m ↔ ∃ T ∈ S :: l, x ∈ (stdSimplex.face.{u} T).obj m := by
  induction l with
  | nil => simp [faces]
  | cons T l ih =>
    rw [faces_cons]
    change x ∈ (faces S l).obj m ∨ x ∈ (stdSimplex.face.{u} T).obj m ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨U, hU | hU, h⟩ | h)
      exacts [⟨U, .inl hU, h⟩, ⟨U, .inr (.inr hU), h⟩, ⟨T, .inr (.inl rfl), h⟩]
    · rintro ⟨U, hU | hU | hU, h⟩
      exacts [.inl ⟨U, .inl hU, h⟩, .inr (hU ▸ h), .inl ⟨U, .inr hU, h⟩]

private lemma boundary_eq_faces (n : ℕ) :
    ∃ (S : Finset (Fin (n + 2))) (l : List (Finset (Fin (n + 2)))),
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) = faces S l := by
  let L := (Finset.univ : Finset (Fin (n + 2))).toList.map
    (fun j => ({j}ᶜ : Finset (Fin (n + 2))))
  have hL (T) : T ∈ L ↔ ∃ j, {j}ᶜ = T := by simp [L]
  obtain ⟨S, l, h⟩ : ∃ S l, L = S :: l := by
    apply List.exists_cons_of_ne_nil
    intro h
    have : ({0}ᶜ : Finset (Fin (n + 2))) ∈ L := (hL _).mpr ⟨0, rfl⟩
    simp [h] at this
  refine ⟨S, l, ?_⟩
  ext m x
  rw [mem_faces, ← h, boundary_eq_iSup]
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, hL]
  constructor
  · rintro ⟨j, hx⟩
    exact ⟨_, ⟨j, rfl⟩, hx⟩
  · rintro ⟨_, ⟨j, rfl⟩, hx⟩
    exact ⟨j, hx⟩

section Over

variable {E X : SSet.{u}} (G : E.Subcomplex) (π : E ⟶ X)

/-- The subcomplex `G` of `E` is equivalent to `E` over `b : B ⟶ X`, for a map `π : E ⟶ X`: the
inclusion of the preimage of `G` in the pullback of `π` along `b` has the left lifting property
against the singular simplicial map of every Hurewicz fibration. -/
def EquivOver {B : SSet.{u}} (b : B ⟶ X) : Prop :=
  hurewiczSing.llp (G.preimage (pullback.fst π b)).ι

variable {G π}

/-- Equivalence over a subobject of the base. -/
private lemma EquivOver.equivLE {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (b : B ⟶ X)
    (h : EquivOver G π (i ≫ b)) :
    EquivLE (G.preimage (pullback.fst π b) ⊓ (Subcomplex.range i).preimage (pullback.snd π b))
      ((Subcomplex.range i).preimage (pullback.snd π b)) := by
  have P := isPullback_over π i b
  have : Mono (over π i b) := of_isPullback (P := monomorphisms _) P.flip (inferInstanceAs (Mono i))
  let U := G.preimage (pullback.fst π (i ≫ b))
  refine ⟨inf_le_right, RealizationEquiv.llp ?_⟩
  refine (realizationEquiv_iff_homOfLE U.ι (over π i b) _ rfl ?_ ?_ _).mp (.of_llp h)
  · rw [← range_eq_preimage P]
    ext k x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨?_, ⟨z.1, rfl⟩⟩
      change (pullback.fst π b).app _ ((over π i b).app _ z.1) ∈ G.obj _
      obtain ⟨⟨n⟩⟩ := k
      rw [fst_over]
      exact z.2
    · rintro ⟨h, ⟨z, rfl⟩⟩
      refine ⟨⟨z, ?_⟩, rfl⟩
      change (pullback.fst π (i ≫ b)).app _ z ∈ G.obj _
      obtain ⟨⟨n⟩⟩ := k
      rw [← fst_over]
      exact h
  · exact range_eq_preimage P

variable (h : ∀ (n : ℕ) (σ : Δ[n] ⟶ X), EquivOver G π σ)

include h

/-- Equivalence over a face. -/
private lemma equivLE_face {n : ℕ} (σ : Δ[n] ⟶ X) (T : Finset (Fin (n + 1))) :
    EquivLE (G.preimage (pullback.fst π σ) ⊓
      (stdSimplex.face T).preimage (pullback.snd π σ))
      ((stdSimplex.face T).preimage (pullback.snd π σ)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : stdSimplex.face.{u} (∅ : Finset (Fin (n + 1))) = ⊥ := by
      ext k x
      obtain ⟨⟨m⟩⟩ := k
      simp [stdSimplex.face, Finset.univ_nonempty.ne_empty]
    rw [this]
    have h0 : (⊥ : (Δ[n] : SSet.{u}).Subcomplex).preimage (pullback.snd π σ) = ⊥ := rfl
    rw [h0, inf_bot_eq]
    exact .refl _
  · obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hT.card_pos.ne'
    let e := stdSimplex.isoOfRepresentableBy.{u}
      (stdSimplex.faceRepresentableBy T m (T.orderIsoOfFin hm))
    have := EquivOver.equivLE (e.hom ≫ (stdSimplex.face T).ι) σ (h m _)
    rwa [range_iso_ι] at this

/-- Equivalence over a union of faces. -/
private lemma equivLE_faces {n : ℕ} (σ : Δ[n] ⟶ X) (N : ℕ) (S : Finset (Fin (n + 1)))
    (l : List (Finset (Fin (n + 1)))) (hl : l.length = N) :
    EquivLE (G.preimage (pullback.fst π σ) ⊓ (faces S l).preimage (pullback.snd π σ))
      ((faces S l).preimage (pullback.snd π σ)) := by
  induction N generalizing S l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact equivLE_face h σ S
  | succ N ih =>
    obtain _ | ⟨T, l⟩ := l
    · simp at hl
    have h₁ := ih S l (by simpa using hl)
    have h₂ := equivLE_face h σ T
    have h₃ := ih (S ∩ T) (l.map (· ∩ T)) (by simpa using hl)
    rw [← faces_inf] at h₃
    exact EquivLE.glue h₁ h₂ h₃

/-- Equivalence over the boundary. -/
private lemma equivLE_boundary {n : ℕ} (σ : Δ[n] ⟶ X) :
    EquivLE (G.preimage (pullback.fst π σ) ⊓ (∂Δ[n]).preimage (pullback.snd π σ))
      ((∂Δ[n]).preimage (pullback.snd π σ)) := by
  obtain _ | n := n
  · have : (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) = ⊥ := by
      ext k x
      obtain ⟨⟨m⟩⟩ := k
      simp only [mem_boundary_iff_notMem_range]
      constructor
      · rintro ⟨j, hj⟩
        exact (hj ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
      · rintro ⟨⟩
    rw [this]
    have h0 : (⊥ : (Δ[0] : SSet.{u}).Subcomplex).preimage (pullback.snd π σ) = ⊥ := rfl
    rw [h0, inf_bot_eq]
    exact .refl _
  · obtain ⟨S, l, hb⟩ := boundary_eq_faces.{u} n
    rw [hb]
    exact equivLE_faces h σ _ S l rfl

/-- The corner over a simplex. -/
private lemma llp_corner {n : ℕ} (σ : Δ[n] ⟶ X) :
    hurewiczSing.llp (G.preimage (pullback.fst π σ) ⊔
      (∂Δ[n]).preimage (pullback.snd π σ)).ι := by
  have h₁ := (equivLE_top_iff _).mpr (h n σ)
  exact (equivLE_top_iff _).mp ((equivLE_boundary h σ).sup.cancel h₁ le_top)

omit h in
/-- The skeleton meets a nondegenerate simplex in its boundary. -/
private lemma preimage_skeleton {n : ℕ} (σ : X.nonDegenerate n) :
    (X.skeleton n).preimage (yonedaEquiv.symm σ.1) = ∂Δ[n] := by
  let c : relativeCellComplexOfMono.Cell (⊥ : X.Subcomplex).ι n :=
    { simplex := σ.1
      nonDegenerate := σ.2
      notMem := by rintro ⟨⟨_, hx⟩, _⟩; exact hx }
  have := c.preimage_map
  have e : skeletonOfMono (⊥ : X.Subcomplex).ι n = X.skeleton n := by
    simp [skeletonOfMono]
  rwa [e] at this

/-- **Gluing over the base.** Let `π : E ⟶ X` be a map of simplicial sets and `G` a subcomplex of
`E` which is equivalent to `E` over every simplex of `X`. Then the inclusion of `G` in `E` has the
left lifting property against the singular simplicial map of every Hurewicz fibration. -/
theorem llp_of_equivOver : hurewiczSing.llp G.ι := by
  let F : ℕ → E.Subcomplex := fun n => G ⊔ (X.skeleton n).preimage π
  have hF (n : ℕ) : F n ≤ F (n + 1) := sup_le_sup_left
    (Subcomplex.preimage_monotone π (X.skeleton.monotone (Nat.le_succ n))) G
  have hF0 : F 0 = G := by
    change G ⊔ (X.skeleton 0).preimage π = G
    rw [skeleton_zero]
    exact sup_bot_eq G
  have hstep (n : ℕ) : hurewiczSing.llp (Subcomplex.homOfLE (hF n)) := by
    let P (σ : X.nonDegenerate n) : SSet.{u} := pullback π (yonedaEquiv.symm σ.1)
    let b : sigmaObj P ⟶ E := sigmaDesc P fun σ => pullback.fst π (yonedaEquiv.symm σ.1)
    have hb : Subcomplex.range b ≤ F (n + 1) := by
      rintro ⟨⟨k⟩⟩ _ ⟨⟨σ, z⟩, rfl⟩
      refine .inr ?_
      change π.app _ ((pullback.fst π (yonedaEquiv.symm σ.1)).app _ z) ∈ (X.skeleton (n + 1)).obj _
      have h1 : π.app _ ((pullback.fst π (yonedaEquiv.symm σ.1)).app _ z) =
          (yonedaEquiv.symm σ.1).app _ ((pullback.snd π (yonedaEquiv.symm σ.1)).app _ z) :=
        congr($(pullback.condition (f := π) (g := yonedaEquiv.symm σ.1)).app _ z)
      rw [h1]
      have h2 : Subcomplex.range (yonedaEquiv.symm σ.1) ≤ X.skeleton (n + 1) := by
        rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
        exact X.ofSimplex_le_skeleton σ.1 (Nat.lt_succ_self n)
      exact h2 _ ⟨_, rfl⟩
    let b' : sigmaObj P ⟶ F (n + 1) := Subcomplex.lift b hb
    let W := (F n).preimage b
    let t : (W : SSet.{u}) ⟶ F n := Subcomplex.lift (W.ι ≫ b) (by
      rintro k _ ⟨z, rfl⟩; exact z.2)
    refine llp_of_attach (t := t) (l := W.ι) (b := b') rfl ?_ ?_ ?_ ?_
    · intro k x y hxy
      exact ⟨⟨y, by
        have : b.app _ y = x.1 := (congrArg Subtype.val hxy).symm
        change b.app _ y ∈ (F n).obj _
        rw [this]; exact x.2⟩, rfl⟩
    · intro k z
      by_cases hz : z.1 ∈ (F n).obj _
      · exact .inl ⟨⟨z.1, hz⟩, rfl⟩
      right
      have hz' : π.app _ z.1 ∈ (X.skeleton (n + 1)).obj _ :=
        z.2.resolve_left fun h' => hz (.inl h')
      obtain ⟨m, θ, hθ, y, hy⟩ := X.exists_nonDegenerate (π.app _ z.1)
      have h1 : m < n + 1 := by
        rw [← X.mem_skeleton_obj_iff_of_nonDegenerate y]
        obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi θ
        have h3 : y.1 = X.map s.section_.op (π.app _ z.1) := by
          rw [hy, ← Functor.map_comp_apply, ← op_comp, s.id, op_id, Functor.map_id_apply]
        rw [h3]
        exact (X.skeleton (n + 1)).map _ hz'
      have h2 : ¬ m < n := fun hm => hz (.inr (by
        change π.app _ z.1 ∈ (X.skeleton n).obj _
        rw [hy]
        exact (X.skeleton n).map _ (X.mem_skeleton _ hm)))
      obtain rfl : m = n := by omega
      have h3 : π.app _ z.1 =
          (yonedaEquiv.symm y.1).app _ (stdSimplex.objEquiv.symm θ) := by
        rw [yonedaEquiv_symm_app, Equiv.apply_symm_apply]; exact hy
      exact ⟨⟨y, pt π _ z.1 (stdSimplex.objEquiv.symm θ) h3⟩,
        Subtype.ext (fst_pt π _ z.1 (stdSimplex.objEquiv.symm θ) h3)⟩
    · rintro k ⟨σ, e⟩ ⟨σ', e'⟩ hxy
      by_cases hx : b.app _ (⟨σ, e⟩ : Σ σ, (P σ).obj _) ∈ (F n).obj _
      · exact .inl ⟨⟨_, hx⟩, rfl⟩
      right
      have h1 : (pullback.fst π _).app _ e = (pullback.fst π _).app _ e' := congrArg Subtype.val hxy
      have hc (τ : X.nonDegenerate n) (w : (P τ) _⦋k⦌) :
          π.app _ ((pullback.fst π (yonedaEquiv.symm τ.1)).app _ w) =
            X.map (stdSimplex.objEquiv ((pullback.snd π (yonedaEquiv.symm τ.1)).app _ w)).op τ.1 :=
        congr($(pullback.condition (f := π) (g := yonedaEquiv.symm τ.1)).app _ w)
      have hepi (τ : X.nonDegenerate n) (w : (P τ) _⦋k⦌)
          (hw : π.app _ ((pullback.fst π (yonedaEquiv.symm τ.1)).app _ w) ∉
            (X.skeleton n).obj _) :
          Epi (stdSimplex.objEquiv ((pullback.snd π (yonedaEquiv.symm τ.1)).app _ w)) := by
        rw [SimplexCategory.epi_iff_surjective]
        by_contra hs
        have h3 : (pullback.snd π (yonedaEquiv.symm τ.1)).app _ w ∈ (∂Δ[n]).obj _ := hs
        rw [← preimage_skeleton τ] at h3
        apply hw
        rw [hc]
        exact h3
      have hx' : π.app _ ((pullback.fst π (yonedaEquiv.symm σ.1)).app _ e) ∉
          (X.skeleton n).obj _ := fun h' => hx (.inr h')
      have := hepi σ e hx'
      have := hepi σ' e' (by rw [← h1]; exact hx')
      have hy₁ := hc σ e
      have hy₂ := hc σ' e'
      rw [← h1] at hy₂
      obtain rfl : σ = σ' := X.unique_nonDegenerate_simplex _ _ _ hy₁ _ _ hy₂
      have h4 := X.unique_nonDegenerate_map _ _ _ hy₁ _ _ hy₂
      exact Sigma.ext rfl (heq_of_eq (pt_ext _ _ h1 (stdSimplex.objEquiv.injective h4)))
    · refine llp_sigma P W fun σ => ?_
      have e : W.preimage (sigmaInj P σ) = G.preimage (pullback.fst π (yonedaEquiv.symm σ.1)) ⊔
          (∂Δ[n]).preimage (pullback.snd π (yonedaEquiv.symm σ.1)) := by
        have h5 : (∂Δ[n]).preimage (pullback.snd π (yonedaEquiv.symm σ.1)) =
            ((X.skeleton n).preimage π).preimage (pullback.fst π (yonedaEquiv.symm σ.1)) := by
          rw [← preimage_skeleton σ, ← Subcomplex.preimage_comp, ← Subcomplex.preimage_comp,
            pullback.condition]
        rw [h5]
        rfl
      rw [e]
      exact llp_corner h _
  have := llp_of_sequence F hF hstep fun k z => ⟨k + 1, .inr (X.mem_skeleton _)⟩
  rwa [hF0] at this

end Over

end SSet
