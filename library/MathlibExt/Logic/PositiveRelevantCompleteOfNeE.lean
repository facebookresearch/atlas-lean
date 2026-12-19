/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.PositiveRelevant
import Mathlib.Order.PrimeSeparator


/-!
# Completeness for positive relevant logics

The Lindenbaum distributive lattice and prime separation give a canonical Routley–Meyer
frame and its truth lemma. Its structural laws establish completeness for TWJ⁺, C⁺, T⁺
and R⁺. No completeness claim is made for the right-normal E⁺ subclass.

Source: S. B. Knudstorp, *Undecidability in relevant logic*,
[§2.2](https://arxiv.org/abs/2605.29880v2).
-/

namespace MathlibExt.Logic.PositiveRelevant

local infixr:55 " ⟶ " => Formula.imp
local infixr:62 " ⋏ " => Formula.conj
local infixr:60 " ⋎ " => Formula.disj
private theorem ent_refl (L : System) (a : Formula) : Derives L (a ⟶ a) :=
  .ax .id trivial a a a
private theorem ent_trans (L : System) {a b c : Formula}
    (hab : Derives L (a ⟶ b)) (hbc : Derives L (b ⟶ c)) : Derives L (a ⟶ c) :=
  .mp (.adj hab hbc) (.ax .syll trivial a b c)
private theorem ent_meet (L : System) {a b c : Formula}
    (hab : Derives L (a ⟶ b)) (hac : Derives L (a ⟶ c)) : Derives L (a ⟶ (b ⋏ c)) :=
  .mp (.adj hab hac) (.ax .meet trivial a b c)
private theorem ent_join (L : System) {a b c : Formula}
    (hac : Derives L (a ⟶ c)) (hbc : Derives L (b ⟶ c)) : Derives L ((a ⋎ b) ⟶ c) :=
  .mp (.adj hac hbc) (.ax .join trivial a b c)
private theorem ent_conj (L : System) {a b c d : Formula}
    (hac : Derives L (a ⟶ c)) (hbd : Derives L (b ⟶ d)) :
    Derives L ((a ⋏ b) ⟶ (c ⋏ d)) :=
  ent_meet L (ent_trans L (.ax .proj₁ trivial a b a) hac)
    (ent_trans L (.ax .proj₂ trivial a b a) hbd)
private theorem ent_disj (L : System) {a b c d : Formula}
    (hac : Derives L (a ⟶ c)) (hbd : Derives L (b ⟶ d)) :
    Derives L ((a ⋎ b) ⟶ (c ⋎ d)) :=
  ent_join L (ent_trans L hac (.ax .inj₁ trivial c d c))
    (ent_trans L hbd (.ax .inj₂ trivial c d c))
private def syntaxSetoid (L : System) : Setoid Formula where
  r a b := Derives L (a ⟶ b) ∧ Derives L (b ⟶ a)
  iseqv := ⟨fun a => ⟨ent_refl L a, ent_refl L a⟩, And.symm,
    fun h k => ⟨ent_trans L h.1 k.1, ent_trans L k.2 h.2⟩⟩
private abbrev Algebra (L : System) := Quotient (syntaxSetoid L)
private def denote (L : System) (a : Formula) : Algebra L := Quotient.mk _ a
private instance algebraOrder (L : System) : PartialOrder (Algebra L) where
  le x y := Quotient.liftOn₂ x y (fun a b => Derives L (a ⟶ b)) (by
    intro a b c d hab hcd
    apply propext
    exact ⟨fun h => ent_trans L (ent_trans L hab.2 h) hcd.1,
      fun h => ent_trans L (ent_trans L hab.1 h) hcd.2⟩)
  le_refl x := Quotient.inductionOn x (ent_refl L)
  le_trans x y z := Quotient.inductionOn₃ x y z (fun _ _ _ => ent_trans L)
  le_antisymm x y := Quotient.inductionOn₂ x y (fun _ _ h k => Quotient.sound ⟨h, k⟩)
private instance algebraLattice (L : System) : Lattice (Algebra L) where
  sup x y := Quotient.map₂ (sa := syntaxSetoid L) (sb := syntaxSetoid L)
    (sc := syntaxSetoid L) Formula.disj
    (fun _ _ h _ _ k => ⟨ent_disj L h.1 k.1, ent_disj L h.2 k.2⟩) x y
  inf x y := Quotient.map₂ (sa := syntaxSetoid L) (sb := syntaxSetoid L)
    (sc := syntaxSetoid L) Formula.conj
    (fun _ _ h _ _ k => ⟨ent_conj L h.1 k.1, ent_conj L h.2 k.2⟩) x y
  le_sup_left x y := Quotient.inductionOn₂ x y (fun a b => .ax .inj₁ trivial a b a)
  le_sup_right x y := Quotient.inductionOn₂ x y (fun a b => .ax .inj₂ trivial a b a)
  sup_le x y z := Quotient.inductionOn₃ x y z (fun _ _ _ => ent_join L)
  inf_le_left x y := Quotient.inductionOn₂ x y (fun a b => .ax .proj₁ trivial a b a)
  inf_le_right x y := Quotient.inductionOn₂ x y (fun a b => .ax .proj₂ trivial a b a)
  le_inf x y z := Quotient.inductionOn₃ x y z (fun _ _ _ => ent_meet L)
private instance algebraDistrib (L : System) : DistribLattice (Algebra L) :=
  DistribLattice.ofInfSupLe (fun x y z => Quotient.inductionOn₃ x y z
    (fun a b c => .ax .distrib trivial a b c))
private def Closed (L : System) (Γ : Set Formula) : Prop :=
  (∀ a b, a ∈ Γ → Derives L (a ⟶ b) → b ∈ Γ) ∧
    (∀ a b, a ∈ Γ → b ∈ Γ → a ⋏ b ∈ Γ)
private def Lower (L : System) (I : Set Formula) : Prop :=
  (∀ a b, b ∈ I → Derives L (a ⟶ b) → a ∈ I) ∧
    (∀ a b, a ∈ I → b ∈ I → a ⋎ b ∈ I)
private def Prime (Γ : Set Formula) : Prop :=
  ∀ a b, a ⋎ b ∈ Γ → a ∈ Γ ∨ b ∈ Γ
private def quotientCarrier (L : System) {Γ : Set Formula} (hΓ : Closed L Γ) :
    Set (Algebra L) := {x : Algebra L | Quotient.liftOn (s := syntaxSetoid L) x (fun a => a ∈ Γ) (by
  intro a b hab
  exact propext ⟨fun ha => hΓ.1 a b ha hab.1, fun hb => hΓ.1 b a hb hab.2⟩)}
private def quotientIdeal (L : System) {I : Set Formula} (hI : Lower L I) :
    Set (Algebra L) := {x : Algebra L | Quotient.liftOn (s := syntaxSetoid L) x (fun a => a ∈ I) (by
  intro a b hab
  exact propext ⟨fun ha => hI.1 b a ha hab.2, fun hb => hI.1 a b hb hab.1⟩)}
private theorem separator (L : System) {Γ I : Set Formula}
    (hΓ : Closed L Γ) (hI : Lower L I) (hd : Disjoint Γ I) :
    ∃ Δ : Set Formula, Γ ⊆ Δ ∧ Closed L Δ ∧ Prime Δ ∧ Disjoint Δ I := by
  classical
  by_cases hnΓ : Γ.Nonempty
  · by_cases hnI : I.Nonempty
    · let F : Order.PFilter (Algebra L) := (Order.IsPFilter.of_def
        (let ⟨a, ha⟩ := hnΓ; ⟨denote L a, ha⟩)
        (by
          intro x hx y hy
          refine ⟨x ⊓ y, ?_, inf_le_left, inf_le_right⟩
          induction x, y using Quotient.inductionOn₂ with
          | _ a b => exact hΓ.2 a b hx hy)
        (by
          intro x y hxy hx
          induction x, y using Quotient.inductionOn₂ with
          | _ a b => exact hΓ.1 a b hx hxy) :
        Order.IsPFilter (quotientCarrier L hΓ)).toPFilter
      let J : Order.Ideal (Algebra L) := (show Order.IsIdeal (quotientIdeal L hI) from
        ⟨by
          intro x y hyx hx
          induction x, y using Quotient.inductionOn₂ with
          | _ a b => exact hI.1 b a hx hyx,
         let ⟨a, ha⟩ := hnI; ⟨denote L a, ha⟩,
         by
          intro x hx y hy
          refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
          induction x, y using Quotient.inductionOn₂ with
          | _ a b => exact hI.2 a b hx hy⟩).toIdeal
      have hdFJ : Disjoint (F : Set (Algebra L)) (J : Set (Algebra L)) := by
        apply Set.disjoint_left.2
        intro x hx hxJ
        induction x using Quotient.inductionOn with
        | _ a => exact Set.disjoint_left.1 hd hx hxJ
      obtain ⟨J', hJ', hJJ', hFJ'⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdFJ
      let Δ : Set Formula := {a | denote L a ∉ J'}
      refine ⟨Δ, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · exact fun a ha => Set.disjoint_left.1 hFJ' ha
      · intro a b ha hab
        exact fun hb => ha (J'.lower hab hb)
      · intro a b ha hb
        exact fun h => (hJ'.mem_or_mem h).elim ha hb
      · intro a b hab
        by_contra h
        have ha : denote L a ∈ J' := not_not.1 (not_or.1 h).1
        have hb : denote L b ∈ J' := not_not.1 (not_or.1 h).2
        exact hab (Order.Ideal.sup_mem ha hb)
      · exact Set.disjoint_left.2 (fun a ha hIa => ha (hJJ' hIa))
    · refine ⟨Set.univ, Set.subset_univ _, ⟨fun _ _ _ _ => trivial,
        fun _ _ _ _ => trivial⟩, fun _ _ _ => Or.inl trivial, ?_⟩
      exact Set.disjoint_left.2 (fun a _ ha => hnI ⟨a, ha⟩)
  · refine ⟨∅, ?_, ⟨fun _ _ ha _ => ha.elim, fun _ _ ha _ => ha.elim⟩,
      fun _ _ ha => ha.elim, Set.empty_disjoint _⟩
    exact fun a ha => (hnΓ ⟨a, ha⟩).elim
private theorem ent_imp (L : System) {a b c d : Formula}
    (hca : Derives L (c ⟶ a)) (hbd : Derives L (b ⟶ d)) :
    Derives L ((a ⟶ b) ⟶ (c ⟶ d)) :=
  ent_trans L (.mp hca (.ax .suffix trivial c a b))
    (.mp hbd (.ax .prefixing trivial b d c))
private def Point (L : System) := {Γ : Set Formula // Closed L Γ ∧ Prime Γ}
private def rel (L : System) (x y z : Point L) : Prop :=
  ∀ a b, a ⟶ b ∈ x.val → a ∈ y.val → b ∈ z.val
private def product (L : System) (x y : Point L) : Set Formula :=
  {b | ∃ a ∈ y.val, a ⟶ b ∈ x.val}
private theorem product_closed (L : System) (x y : Point L) : Closed L (product L x y) := by
  constructor
  · rintro b c ⟨a, ha, hab⟩ hbc
    exact ⟨a, ha, x.prop.1.1 _ _ hab (ent_imp L (ent_refl L a) hbc)⟩
  · rintro b c ⟨a, ha, hab⟩ ⟨d, hd, hdc⟩
    have hb := x.prop.1.1 _ _ hab (ent_imp L (.ax .proj₁ trivial a d a) (ent_refl L b))
    have hc := x.prop.1.1 _ _ hdc (ent_imp L (.ax .proj₂ trivial a d a) (ent_refl L c))
    exact ⟨a ⋏ d, y.prop.1.2 _ _ ha hd,
      x.prop.1.1 _ _ (x.prop.1.2 _ _ hb hc) (.ax .meet trivial (a ⋏ d) b c)⟩
private def inputIdeal (L : System) (x z : Point L) : Set Formula :=
  {a | ∃ b, b ∉ z.val ∧ a ⟶ b ∈ x.val}
private theorem input_lower (L : System) (x z : Point L) : Lower L (inputIdeal L x z) := by
  constructor
  · rintro a b ⟨c, hc, hbc⟩ hab
    exact ⟨c, hc, x.prop.1.1 _ _ hbc (ent_imp L hab (ent_refl L c))⟩
  · rintro a b ⟨c, hc, hac⟩ ⟨d, hd, hbd⟩
    have hcd : c ⋎ d ∉ z.val := fun h => (z.prop.2 _ _ h).elim hc hd
    have ha := x.prop.1.1 _ _ hac (ent_imp L (ent_refl L a) (.ax .inj₁ trivial c d c))
    have hb := x.prop.1.1 _ _ hbd (ent_imp L (ent_refl L b) (.ax .inj₂ trivial c d c))
    exact ⟨c ⋎ d, hcd, x.prop.1.1 _ _ (x.prop.1.2 _ _ ha hb)
      (.ax .join trivial a b (c ⋎ d))⟩
private theorem output_extension (L : System) {Γ : Set Formula} (hΓ : Closed L Γ)
    (b : Formula) (hb : b ∉ Γ) : ∃ z : Point L, Γ ⊆ z.val ∧ b ∉ z.val := by
  let I : Set Formula := {a | Derives L (a ⟶ b)}
  have hI : Lower L I := ⟨fun _ _ hbc hab => ent_trans L hab hbc,
    fun _ _ hac hbc => ent_join L hac hbc⟩
  have hd : Disjoint Γ I := Set.disjoint_left.2 (fun a ha hab => hb (hΓ.1 a b ha hab))
  obtain ⟨Δ, hΓΔ, hΔ, hpΔ, hdΔ⟩ := separator L hΓ hI hd
  exact ⟨⟨Δ, hΔ, hpΔ⟩, hΓΔ, fun h => Set.disjoint_left.1 hdΔ h (ent_refl L b)⟩
private theorem implication_witness (L : System) (x : Point L) (a b : Formula)
    (hab : a ⟶ b ∉ x.val) :
    ∃ y z : Point L, rel L x y z ∧ a ∈ y.val ∧ b ∉ z.val := by
  let Γ : Set Formula := {c | Derives L (a ⟶ c)}
  let I : Set Formula := {c | c ⟶ b ∈ x.val}
  have hΓ : Closed L Γ := ⟨fun _ _ hac hcd => ent_trans L hac hcd,
    fun _ _ hac had => ent_meet L hac had⟩
  have hI : Lower L I := by
    constructor
    · exact fun c d hdb hcd => x.prop.1.1 _ _ hdb (ent_imp L hcd (ent_refl L b))
    · exact fun c d hcb hdb => x.prop.1.1 _ _ (x.prop.1.2 _ _ hcb hdb)
        (.ax .join trivial c d b)
  have hd : Disjoint Γ I := Set.disjoint_left.2 (fun c hac hcb =>
    hab (x.prop.1.1 _ _ hcb (ent_imp L hac (ent_refl L b))))
  obtain ⟨Δ, hΓΔ, hΔ, hpΔ, hdΔ⟩ := separator L hΓ hI hd
  let y : Point L := ⟨Δ, hΔ, hpΔ⟩
  have hb : b ∉ product L x y := by
    rintro ⟨c, hc, hcb⟩
    exact Set.disjoint_left.1 hdΔ hc hcb
  obtain ⟨z, hΓz, hbz⟩ := output_extension L (product_closed L x y) b hb
  exact ⟨y, z, fun c d hcd hc => hΓz ⟨c, hc, hcd⟩, hΓΔ (ent_refl L a), hbz⟩
private def firstIdeal (L : System) (x y : Point L) : Set Formula :=
  {c | ∃ a ∈ x.val, ∃ b, b ∉ y.val ∧ Derives L (c ⟶ (a ⟶ b))}
private theorem first_lower (L : System) (x y : Point L) : Lower L (firstIdeal L x y) := by
  constructor
  · rintro c d ⟨a, ha, b, hb, hd⟩ hcd
    exact ⟨a, ha, b, hb, ent_trans L hcd hd⟩
  · rintro c d ⟨a, ha, b, hb, hc⟩ ⟨e, he, f, hf, hd⟩
    refine ⟨a ⋏ e, x.prop.1.2 _ _ ha he, b ⋎ f,
      fun h => (y.prop.2 _ _ h).elim hb hf, ent_join L ?_ ?_⟩
    · exact ent_trans L hc (ent_imp L (.ax .proj₁ trivial a e a) (.ax .inj₁ trivial b f b))
    · exact ent_trans L hd (ent_imp L (.ax .proj₂ trivial a e a) (.ax .inj₂ trivial b f b))
private theorem first_extension (L : System) {Γ : Set Formula} (hΓ : Closed L Γ)
    (x y : Point L) (hd : Disjoint Γ (firstIdeal L x y)) :
    ∃ n : Point L, Γ ⊆ n.val ∧ rel L n x y := by
  classical
  obtain ⟨Δ, hΓΔ, hΔ, hpΔ, hdΔ⟩ := separator L hΓ (first_lower L x y) hd
  refine ⟨⟨Δ, hΔ, hpΔ⟩, hΓΔ, ?_⟩
  intro a b hab ha
  by_contra hb
  exact Set.disjoint_left.1 hdΔ hab ⟨a, ha, b, hb, ent_refl L (a ⟶ b)⟩
private theorem second_extension (L : System) {Γ : Set Formula} (hΓ : Closed L Γ)
    (x z : Point L) (hd : Disjoint Γ (inputIdeal L x z)) :
    ∃ y : Point L, Γ ⊆ y.val ∧ rel L x y z := by
  classical
  obtain ⟨Δ, hΓΔ, hΔ, hpΔ, hdΔ⟩ := separator L hΓ (input_lower L x z) hd
  refine ⟨⟨Δ, hΔ, hpΔ⟩, hΓΔ, ?_⟩
  intro a b hab ha
  by_contra hb
  exact Set.disjoint_left.1 hdΔ ha ⟨b, hb, hab⟩
private theorem theorem_closed (L : System) : Closed L L.logic :=
  ⟨fun _ _ ha hab => .mp ha hab, fun _ _ ha hb => .adj ha hb⟩
private def data (L : System) : FrameData (Point L) where
  rel := rel L
  normal := {x | L.logic ⊆ x.val}
private theorem below_iff (L : System) (x y : Point L) :
    (data L).below x y ↔ x.val ⊆ y.val := by
  constructor
  · rintro ⟨n, hn, hr⟩ a ha
    exact hr a a (hn (ent_refl L a)) ha
  · intro hxy
    have hd : Disjoint L.logic (firstIdeal L x y) := by
      apply Set.disjoint_left.2
      rintro c hc ⟨a, ha, b, hb, hcab⟩
      exact hb (hxy (x.prop.1.1 a b ha (.mp hc hcab)))
    obtain ⟨n, hn, hr⟩ := first_extension L (theorem_closed L) x y hd
    exact ⟨n, hn, hr⟩
private def canonicalFrame (L : System) : Frame (Point L) where
  toFrameData := data L
  refl x := (below_iff L x x).2 (Set.Subset.refl _)
  trans hxy hyz := (below_iff L _ _).2 ((below_iff L _ _).1 hxy |>.trans
    ((below_iff L _ _).1 hyz))
  normal_up hn hxy := hn.trans ((below_iff L _ _).1 hxy)
  weaken hr hx hy hz := fun a b hab ha =>
    (below_iff L _ _).1 hz (hr a b ((below_iff L _ _).1 hx hab) ((below_iff L _ _).1 hy ha))
private def canonicalValuation (L : System) : (canonicalFrame L).Valuation where
  atAtom i := {x | Formula.atom i ∈ x.val}
  up _ := fun ha hxy => (below_iff L _ _).1 hxy ha
private theorem truth (L : System) (a : Formula) (x : Point L) :
    (canonicalFrame L).Sat (canonicalValuation L) a x ↔ a ∈ x.val := by
  induction a generalizing x with
  | atom i => exact Iff.rfl
  | conj a b iha ihb =>
    constructor
    · intro h
      exact x.prop.1.2 _ _ ((iha x).1 h.1) ((ihb x).1 h.2)
    · intro h
      exact ⟨(iha x).2 (x.prop.1.1 _ _ h (.ax .proj₁ trivial a b a)),
        (ihb x).2 (x.prop.1.1 _ _ h (.ax .proj₂ trivial a b a))⟩
  | disj a b iha ihb =>
    constructor
    · intro h
      exact h.elim (fun ha => x.prop.1.1 _ _ ((iha x).1 ha) (.ax .inj₁ trivial a b a))
        (fun hb => x.prop.1.1 _ _ ((ihb x).1 hb) (.ax .inj₂ trivial a b a))
    · intro h
      exact (x.prop.2 _ _ h).elim (fun ha => Or.inl ((iha x).2 ha))
        (fun hb => Or.inr ((ihb x).2 hb))
  | imp a b iha ihb =>
    constructor
    · intro h
      by_contra hab
      obtain ⟨y, z, hr, ha, hb⟩ := implication_witness L x a b hab
      exact hb ((ihb z).1 (h hr ((iha y).2 ha)))
    · exact fun hab y z hr ha => (ihb z).2 (hr a b hab ((iha y).1 ha))
private theorem canonical_syll (L : System) : (canonicalFrame L).Syll := by
  intro x y z hr
  have hd : Disjoint (product L x y) (inputIdeal L x z) := by
    apply Set.disjoint_left.2
    rintro c ⟨a, ha, hac⟩ ⟨b, hb, hcb⟩
    exact hb (hr a b (x.prop.1.1 _ _ (x.prop.1.2 _ _ hac hcb)
      (.ax .syll trivial a c b)) ha)
  obtain ⟨u, hpu, hur⟩ := second_extension L (product_closed L x y) x z hd
  exact ⟨u, fun a b hab ha => hpu ⟨a, ha, hab⟩, hur⟩
private theorem canonical_prefix (L : System) : (canonicalFrame L).Prefix := by
  intro x y u z w hxy huz
  have hd : Disjoint (product L y z) (inputIdeal L x w) := by
    apply Set.disjoint_left.2
    rintro c ⟨a, ha, hac⟩ ⟨b, hb, hcb⟩
    have hh := x.prop.1.1 _ _ hcb (.ax .prefixing trivial c b a)
    exact hb (huz a b (hxy _ _ hh hac) ha)
  obtain ⟨v, hpv, hvw⟩ := second_extension L (product_closed L y z) x w hd
  exact ⟨v, fun a b hab ha => hpv ⟨a, ha, hab⟩, hvw⟩
private theorem canonical_suffix (L : System) : (canonicalFrame L).Suffix := by
  intro x y u z w hxy huz
  have hd : Disjoint (product L x z) (inputIdeal L y w) := by
    apply Set.disjoint_left.2
    rintro c ⟨a, ha, hac⟩ ⟨b, hb, hcb⟩
    have hh := x.prop.1.1 _ _ hac (.ax .suffix trivial a c b)
    exact hb (huz a b (hxy _ _ hh hcb) ha)
  obtain ⟨v, hpv, hvw⟩ := second_extension L (product_closed L x z) y w hd
  exact ⟨v, fun a b hab ha => hpv ⟨a, ha, hab⟩, hvw⟩
private theorem canonical_contract (L : System) (hL : L.includes .contract)
    {x y z : Point L} (hr : rel L x y z) :
    ∃ u : Point L, rel L x y u ∧ rel L u y z := by
  have hd : Disjoint (product L x y) (firstIdeal L y z) := by
    apply Set.disjoint_left.2
    rintro c ⟨d, hd, hdc⟩ ⟨a, ha, b, hb, hcab⟩
    have h₁ := x.prop.1.1 _ _ hdc (ent_imp L (ent_refl L d) hcab)
    have h₂ : Derives L ((d ⟶ (a ⟶ b)) ⟶ ((d ⋏ a) ⟶ ((d ⋏ a) ⟶ b))) :=
      ent_imp L (.ax .proj₁ trivial d a d)
        (ent_imp L (.ax .proj₂ trivial d a d) (ent_refl L b))
    have h₃ := x.prop.1.1 _ _ h₁ h₂
    have h₄ := x.prop.1.1 _ _ h₃ (.ax .contract hL (d ⋏ a) b b)
    exact hb (hr _ _ h₄ (y.prop.1.2 _ _ hd ha))
  obtain ⟨u, hpu, hur⟩ := first_extension L (product_closed L x y) y z hd
  exact ⟨u, fun a b hab ha => hpu ⟨a, ha, hab⟩, hur⟩
private theorem canonical_exchange (L : System) (hL : L.includes .assertion)
    {x y z : Point L} (hr : rel L x y z) : rel L y x z := by
  intro a b hab ha
  have hh := x.prop.1.1 _ _ ha (.ax .assertion hL a b b)
  exact hr _ _ hh hab
private theorem canonical_system (L : System) (hne : L ≠ .e) :
    (canonicalFrame L).ForSystem L := by
  refine ⟨canonical_syll L, canonical_prefix L, canonical_suffix L, ?_,
    fun hL _ _ _ hr => canonical_contract L hL hr, ?_,
    fun hL _ _ _ hr => canonical_exchange L hL hr⟩
  · intro hL x a b hab ha
    exact x.prop.1.1 _ _ (x.prop.1.2 _ _ ha hab) (.ax .pseudoMP hL a b b)
  · intro hL x
    have hr : L = .r := (show L = .e ∨ L = .r from hL).resolve_left hne
    obtain ⟨n, hn, hnx⟩ := (canonicalFrame L).refl x
    exact ⟨n, hn, canonical_exchange L hr hnx⟩

/-- For TWJ⁺, C⁺, T⁺ and R⁺: every formula valid throughout the indicated structural class
is Hilbert-derivable (§2.2). For TWJ⁺ this is the completeness half of the article's
soundness-and-completeness statement. No completeness assertion is made here for the
right-normal subclass used to prove positive E⁺ soundness. -/
public theorem complete_of_ne_e (L : System) (hne : L ≠ .e) :
    classLogic.{0} (fun F => F.ForSystem L) ⊆ L.logic := by
  intro a ha
  by_contra hna
  obtain ⟨n, hn, han⟩ := output_extension L (theorem_closed L) a hna
  exact han ((truth L a n).1 (ha (canonicalFrame L) (canonical_system L hne)
    (canonicalValuation L) n hn))

end MathlibExt.Logic.PositiveRelevant
