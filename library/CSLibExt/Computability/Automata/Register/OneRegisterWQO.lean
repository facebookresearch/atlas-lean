/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.MyhillNerode
public import Mathlib.Order.WellQuasiOrder

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lattice

/-!
# Deterministic collapse for 1-NRA ∩ co-1-NRA over atoms admitting WQO

This module formalizes Section 4 (Theorem 2) and Section 8 of Klin, Lasota, and Toruńczyk
(FoSSaCS 2021): over any relational structure `M` whose finite labeled substructures under
automorphism embeddings form a well-quasi-order (`AdmitsWQO M`), if a data language `L` and its
complement `Lᶜ` are both recognizable by 1-register nondeterministic automata (`1-NRA`), then the
Myhill–Nerode quotient of `L` is orbit-finite (and hence `L` is recognized by an orbit-finite
deterministic automaton, and by a syntactic DRA whenever Myhill–Nerode synthesis holds, in
particular over equality atoms).

## Main definitions

* `Cslib.Automata.Register.LabeledSubstructure`: finite subset `B ⊆ Atom` with a labelling
  `ℓ : B → X`.
* `Cslib.Automata.Register.Embeds`: automorphism-induced label-preserving embedding `B ≼ C`.
* `Cslib.Automata.Register.AdmitsWQO`: for every finite label set `X`, `Embeds` is a
  `WellQuasiOrdered` relation on `LabeledSubstructure Atom X`.

## Main results

* `exists_immediateUpdate_oneNRA`: every 1-NRA can be normalized without changing its language so
  that every nonempty word reaches only configurations with a defined register.
* `oneNra_and_coOneNra_imp_orbitFinite_nerodeClass`: **Theorem 2 (Myhill–Nerode collapse)** —
  over any structure admitting WQO, `1-NRA ∩ co-1-NRA` has an orbit-finite Nerode quotient.
* `oneNra_and_coOneNra_imp_orbitFiniteDA`: **Theorem 2 (orbit-finite deterministic automaton)** —
  every language in `1-NRA ∩ co-1-NRA` over atoms admitting WQO is recognized by an
  `OrbitFiniteDA`.
* `admitsWQO_eqStructure`: equality atoms admit WQO (via Dickson's lemma on label multiplicities).

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Theorem 2 and Section 8.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Finite labeled substructures and WQO -/

/-- A finite `X`-labeled substructure of `Atom`: a finite set `carrier ⊆ Atom` together with a
labelling function `label : carrier → X` (Section 4). -/
structure LabeledSubstructure (Atom X : Type*) where
  /-- The finite underlying set of atoms. -/
  carrier : Finset Atom
  /-- The labelling of elements in `carrier`. -/
  label : ↥carrier → X

/-- Embedding preorder `B ≼ C` on finite `X`-labeled substructures induced by a group `G` acting on
`Atom`: some `π : G` maps `B.carrier` into `C.carrier` while preserving labels. -/
def Embeds {G Atom X : Type*} [Group G] [MulAction G Atom]
    (B C : LabeledSubstructure Atom X) : Prop :=
  ∃ (π : G) (h : ∀ b ∈ B.carrier, π • b ∈ C.carrier),
    ∀ (b : Atom) (hb : b ∈ B.carrier), B.label ⟨b, hb⟩ = C.label ⟨π • b, h b hb⟩

/-- A relational structure `M` *admits WQO* if for every finite label set `X`, the embedding
quasi-order on finite `X`-labeled substructures is a well-quasi-order (Section 4). -/
def AdmitsWQO {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) : Prop :=
  ∀ (X : Type) [Finite X], WellQuasiOrdered (Embeds (G := RelAut M) (Atom := Atom) (X := X))

/-- Equality atoms on any type `Atom` admit WQO, by Dickson's lemma on label multiplicities.
The source's 1-NRA convention assumes an infinite atom set; the general type case is derived
here. -/
theorem admitsWQO_eqStructure (Atom : Type*) :
    AdmitsWQO (eqStructure Atom) := by
  classical
  intro X hX
  let _ := Fintype.ofFinite X
  intro seq
  let counts : ℕ → (X → ℕ) := fun n x =>
    ((seq n).carrier.attach.filter fun b => (seq n).label b = x).card
  obtain ⟨i, j, hij, hle⟩ := WellQuasiOrderedLE.wqo counts
  refine ⟨i, j, hij, ?_⟩
  -- For each label `x`, pick an injection from the `x`-fiber of `seq i` into that of `seq j`.
  have hfiber : ∀ x : X,
      ∃ f : ↥((seq i).carrier.attach.filter fun b => (seq i).label b = x) →
        ↥((seq j).carrier.attach.filter fun c => (seq j).label c = x),
      Function.Injective f := by
    intro x
    have hc : Fintype.card ↥((seq i).carrier.attach.filter fun b => (seq i).label b = x) ≤
        Fintype.card ↥((seq j).carrier.attach.filter fun c => (seq j).label c = x) := by
      simpa only [Fintype.card_coe] using hle x
    exact Function.Embedding.nonempty_of_card_le hc |>.elim fun e => ⟨e, e.injective⟩
  choose f hf_inj using hfiber
  let mapAtom : Atom → Atom := fun a =>
    if ha : a ∈ (seq i).carrier then
      let b : ↥(seq i).carrier := ⟨a, ha⟩
      let x : X := (seq i).label b
      (f x ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩).1.1
    else a
  have hmap_mem : ∀ a (ha : a ∈ (seq i).carrier), mapAtom a ∈ (seq j).carrier := by
    intro a ha
    simp only [mapAtom, ha, ↓reduceDIte]
    exact (f ((seq i).label ⟨a, ha⟩) _).1.2
  have hmap_label : ∀ a (ha : a ∈ (seq i).carrier),
      (seq i).label ⟨a, ha⟩ = (seq j).label ⟨mapAtom a, hmap_mem a ha⟩ := by
    intro a ha
    let b : ↥(seq i).carrier := ⟨a, ha⟩
    let x : X := (seq i).label b
    have hmem := (f x ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩).2
    have hlab : (seq j).label (f x ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩).1 = x :=
      (Finset.mem_filter.mp hmem).2
    have hsub : (⟨mapAtom a, hmap_mem a ha⟩ : ↥(seq j).carrier) =
        (f x ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩).1 := by
      apply Subtype.ext
      simp only [mapAtom, ha, ↓reduceDIte, b, x]
    rw [hsub, hlab]
  have hmap_inj : Set.InjOn mapAtom ((seq i).carrier : Set Atom) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    have ha₁' : a₁ ∈ (seq i).carrier := ha₁
    have ha₂' : a₂ ∈ (seq i).carrier := ha₂
    have hx : (seq i).label ⟨a₁, ha₁'⟩ = (seq i).label ⟨a₂, ha₂'⟩ := by
      rw [hmap_label a₁ ha₁', hmap_label a₂ ha₂']
      congr 1
      exact Subtype.ext hEq
    set x := (seq i).label ⟨a₁, ha₁'⟩
    have hmap_val : ∀ (a : Atom) (ha : a ∈ (seq i).carrier) (y : X)
        (hx' : (seq i).label ⟨a, ha⟩ = y),
        mapAtom a = (f y ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx'⟩⟩).1.1 := by
      intro a ha y hx'
      subst hx'
      simp only [mapAtom, ha, ↓reduceDIte]
    have hEq' :
        (f x ⟨⟨a₁, ha₁'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩).1.1 =
        (f x ⟨⟨a₂, ha₂'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx.symm⟩⟩).1.1 := by
      rw [← hmap_val a₁ ha₁' x rfl, ← hmap_val a₂ ha₂' x hx.symm, hEq]
    have hin := hf_inj x (Subtype.ext (Subtype.ext hEq'))
    exact congrArg (fun z => z.1.1) hin
  obtain ⟨π, -, hπ⟩ := exists_finPerm_fixing_of_injOn (C := ∅) (A := (seq i).carrier)
    (Finset.disjoint_empty_right _) hmap_inj (fun _ _ => Finset.notMem_empty _)
  let π' : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm π.1
  refine ⟨π', fun b hb => ?_, fun b hb => ?_⟩
  · have hEq : π' • b = mapAtom b := hπ b hb
    rw [hEq]
    exact hmap_mem b hb
  · have hEq : π' • b = mapAtom b := hπ b hb
    have hsub : (⟨π' • b, hEq ▸ hmap_mem b hb⟩ : ↥(seq j).carrier) =
        ⟨mapAtom b, hmap_mem b hb⟩ := Subtype.ext hEq
    rw [hsub]
    exact hmap_label b hb

/-! ### Immediate-update normalization for 1-NRA -/

private theorem fin1_funext {α : Type*} {f g : Fin 1 → α} (h : f 0 = g 0) : f = g := by
  funext i
  rw [Fin.eq_zero i]
  exact h

/-- Every 1-NRA `A` (arbitrary control type `Q`, finite rule set) can be normalized without
changing its language into a 1-NRA `A'` with control states `Q × Bool` such that every
configuration reachable along any nonempty word has its single register defined (`isSome`). The
source's 1-NRA convention assumes finite `Q`; the general control-type case is derived here. -/
theorem exists_immediateUpdate_oneNRA {Sig : ℕ → Type*} {Atom S Q : Type*}
    {M : RelStructure Sig Atom} (A : RegisterAutomaton M S Q 1) :
    ∃ A' : RegisterAutomaton M S (Q × Bool) 1,
      A'.language = A.language ∧
      ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ A'.reachable w, (c.regs 0).isSome := by
  classical
  let fromEmpty (t : TransitionRule Q S Sig 1) : TransitionRule (Q × Bool) S Sig 1 :=
    ⟨(t.src, false), t.label, t.guard, some 0, (t.dst, t.store.isSome)⟩
  let fromFull (t : TransitionRule Q S Sig 1) : TransitionRule (Q × Bool) S Sig 1 :=
    ⟨(t.src, true), t.label, t.guard, t.store, (t.dst, true)⟩
  let rulesSet : Set (TransitionRule (Q × Bool) S Sig 1) :=
    (fromEmpty '' {t ∈ A.rules | t.guard.usedRegs = ∅}) ∪ (fromFull '' A.rules)
  have hrules_fin : rulesSet.Finite :=
    ((A.rules_finite.subset (t := {t ∈ A.rules | t.guard.usedRegs = ∅}) fun _ h => h.1).image
      fromEmpty).union (A.rules_finite.image fromFull)
  let A' : RegisterAutomaton M S (Q × Bool) 1 :=
    { init := {p | p.1 ∈ A.init ∧ p.2 = false}
      accept := {p | p.1 ∈ A.accept}
      rules := rulesSet
      rules_finite := hrules_fin }
  -- First prove: every configuration reachable in `A'` along `w ≠ []` has `(c.regs 0).isSome`.
  have hdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ A'.reachable w, (c.regs 0).isSome := by
    intro w hne c ⟨q₀, hq₀, hr⟩
    induction w using List.reverseRecOn generalizing c with
    | nil => exact absurd rfl hne
    | append_singleton w p ih =>
      obtain ⟨cm, hrm, hlast⟩ := RegisterAutomaton.run_append_iff.mp hr
      cases hlast with
      | cons hs hnil =>
        cases hnil
        obtain ⟨t', ht', hsrc, -, -, -, hregs⟩ := hs
        rcases ht' with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
        · rw [hregs]
          simp [fromEmpty, Config.update]
        · cases w with
          | nil =>
            cases hrm
            have hfalse : q₀.2 = false := hq₀.2
            have htrue : q₀.2 = true := congrArg Prod.snd hsrc.symm
            rw [hfalse] at htrue
            cases htrue
          | cons p₀ w₀ =>
            have hcm : (cm.regs 0).isSome := ih (List.cons_ne_nil p₀ w₀) cm hrm
            rw [hregs]
            cases hst : t.store with
            | none => simpa [fromFull, Config.update, hst] using hcm
            | some i =>
              rw [Fin.eq_zero i]
              simp [Config.update]
  -- Bisimulation between `A` and `A'`.
  have hsim_empty : ∀ w (q : Q),
      Config.init q ∈ A.reachable w ↔
        ∃ regs : Fin 1 → Option Atom,
          (⟨(q, false), regs⟩ : Config (Q × Bool) Atom 1) ∈ A'.reachable w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro q
      constructor
      · rintro ⟨q₀, hq₀, hr⟩
        cases hr
        exact ⟨fun _ => none, (q, false), ⟨hq₀, rfl⟩, .nil _⟩
      · rintro ⟨regs, q₀, hq₀, hr⟩
        cases hr
        exact ⟨q, hq₀.1, .nil _⟩
    | append_singleton w p ih =>
      intro q
      constructor
      · rintro ⟨q₀, hq₀, hr⟩
        obtain ⟨cm, hrm, hlast⟩ := RegisterAutomaton.run_append_iff.mp hr
        cases hlast with
        | cons hs hnil =>
          cases hnil
          obtain ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩ := hs
          have hst_none : t.store = none := by
            cases hst : t.store with
            | none => rfl
            | some i =>
              have h0 := congrFun hregs 0
              rw [Fin.eq_zero i] at hst
              simp [Config.init, Config.update, hst] at h0
          have hcm_none : cm.regs = fun _ => none := by
            rw [hst_none] at hregs
            exact hregs.symm
          have hcm_eq : cm = Config.init cm.state := Config.ext rfl hcm_none
          have hused : t.guard.usedRegs = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi
            have his := hguard.1 i hi
            rw [hcm_none] at his
            cases his
          obtain ⟨regs', q₀', hq₀', hr'⟩ := (ih cm.state).mp ⟨q₀, hq₀, hcm_eq ▸ hrm⟩
          refine ⟨Config.update regs' (some 0) p.2, q₀', hq₀', hr'.append (.cons ?_ (.nil _))⟩
          refine ⟨fromEmpty t, Or.inl ⟨t, ⟨ht, hused⟩, rfl⟩,
            by simp [fromEmpty, hsrc], hlab, by simp [fromEmpty, hdst, hst_none, Config.init],
            ?_, rfl⟩
          refine ⟨fun i hi => by rw [hused] at hi; exact absurd hi (Finset.notMem_empty i), ?_⟩
          exact (QFFormula.evalTotal_congr M fun i hi => by
            rw [hused] at hi; exact absurd hi (Finset.notMem_empty i)).mp hguard.2
      · rintro ⟨regs, q₀', hq₀', hr'⟩
        obtain ⟨cm, hrm, hlast⟩ := RegisterAutomaton.run_append_iff.mp hr'
        cases hlast with
        | cons hs hnil =>
          cases hnil
          obtain ⟨t', ht', hsrc, hlab, hdst, hguard, -⟩ := hs
          rcases ht' with ⟨t, ⟨htA, hused⟩, rfl⟩ | ⟨t, -, rfl⟩
          · have hst_none : t.store = none := by
              have hfalse : t.store.isSome = false := congrArg Prod.snd hdst
              exact Option.not_isSome_iff_eq_none.mp (by simp [hfalse])
            have hcm_st : cm.state = (t.src, false) := hsrc.symm
            have hcm_reach :
                (⟨(t.src, false), cm.regs⟩ : Config (Q × Bool) Atom 1) ∈ A'.reachable w :=
              ⟨q₀', hq₀', hcm_st ▸ hrm⟩
            obtain ⟨q₀, hq₀, hrA⟩ := (ih t.src).mpr ⟨cm.regs, hcm_reach⟩
            refine ⟨q₀, hq₀, hrA.append (.cons ?_ (.nil _))⟩
            refine ⟨t, htA, rfl, hlab, congrArg Prod.fst hdst, ?_,
              by simp [Config.init, Config.update, hst_none]⟩
            refine ⟨fun i hi => by rw [hused] at hi; exact absurd hi (Finset.notMem_empty i), ?_⟩
            exact (QFFormula.evalTotal_congr M fun i hi => by
              rw [hused] at hi; exact absurd hi (Finset.notMem_empty i)).mp hguard.2
          · exfalso
            have hcontra : true = false := congrArg Prod.snd hdst
            cases hcontra
  have hsim_full : ∀ w (q : Q) (a : Atom),
      (⟨q, fun _ => some a⟩ : Config Q Atom 1) ∈ A.reachable w ↔
        (⟨(q, true), fun _ => some a⟩ : Config (Q × Bool) Atom 1) ∈ A'.reachable w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro q a
      constructor
      · rintro ⟨q₀, -, hr⟩
        generalize hc : (⟨q, fun _ => some a⟩ : Config Q Atom 1) = c at hr
        cases hr
        have h0 := congrFun (congrArg Config.regs hc) 0
        cases h0
      · rintro ⟨q₀, hq₀, hr⟩
        generalize hc : (⟨(q, true), fun _ => some a⟩ : Config (Q × Bool) Atom 1) = c at hr
        cases hr
        have h0 := congrFun (congrArg Config.regs hc) 0
        cases h0
    | append_singleton w p ih =>
      intro q a
      constructor
      · rintro ⟨q₀, hq₀, hr⟩
        obtain ⟨cm, hrm, hlast⟩ := RegisterAutomaton.run_append_iff.mp hr
        cases hlast with
        | cons hs hnil =>
          cases hnil
          obtain ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩ := hs
          cases hcm0 : cm.regs 0 with
          | none =>
            have hcm_eq : cm = Config.init cm.state := Config.ext rfl (fin1_funext hcm0)
            have hst_some : t.store = some 0 := by
              cases hst : t.store with
              | none =>
                have h0 := congrFun hregs 0
                simp [Config.update, hst, hcm0] at h0
              | some i => rw [Fin.eq_zero i]
            have ha_eq : a = p.2 := by
              have h0 := congrFun hregs 0
              simpa [Config.update, hst_some] using h0
            have hused : t.guard.usedRegs = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi
              have his := hguard.1 i hi
              rw [Fin.eq_zero i, hcm0] at his
              cases his
            obtain ⟨regs', q₀', hq₀', hr'⟩ := (hsim_empty w cm.state).mp ⟨q₀, hq₀, hcm_eq ▸ hrm⟩
            refine ⟨q₀', hq₀', hr'.append (.cons ?_ (.nil _))⟩
            refine ⟨fromEmpty t, Or.inl ⟨t, ⟨ht, hused⟩, rfl⟩,
              by simp [fromEmpty, hsrc], hlab, by simp [fromEmpty, hdst, hst_some], ?_, ?_⟩
            · refine ⟨fun i hi => by rw [hused] at hi; exact absurd hi (Finset.notMem_empty i), ?_⟩
              exact (QFFormula.evalTotal_congr M fun i hi => by
                rw [hused] at hi; exact absurd hi (Finset.notMem_empty i)).mp hguard.2
            · exact fin1_funext (by simp [fromEmpty, Config.update, ha_eq])
          | some b =>
            have hcm_regs : cm.regs = fun _ => some b := fin1_funext hcm0
            have hcm_eq : cm = ⟨cm.state, fun _ => some b⟩ := Config.ext rfl hcm_regs
            obtain ⟨q₀', hq₀', hr'⟩ := (ih cm.state b).mp ⟨q₀, hq₀, hcm_eq ▸ hrm⟩
            refine ⟨q₀', hq₀', hr'.append (.cons ?_ (.nil _))⟩
            refine ⟨fromFull t, Or.inr ⟨t, ht, rfl⟩,
              by simp [fromFull, hsrc], hlab, by simp [fromFull, hdst], ?_, ?_⟩
            · exact hcm_regs ▸ hguard
            · exact hregs.trans (congrArg (fun r => Config.update r t.store p.2) hcm_regs)
      · rintro ⟨q₀', hq₀', hr'⟩
        obtain ⟨cm, hrm, hlast⟩ := RegisterAutomaton.run_append_iff.mp hr'
        cases hlast with
        | cons hs hnil =>
          cases hnil
          obtain ⟨t', ht', hsrc, hlab, hdst, hguard, hregs⟩ := hs
          rcases ht' with ⟨t, ⟨htA, hused⟩, rfl⟩ | ⟨t, htA, rfl⟩
          · have hst_some : t.store = some 0 := by
              have htrue : t.store.isSome = true := congrArg Prod.snd hdst
              obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp htrue
              rw [hi, Fin.eq_zero i]
            have ha_eq : a = p.2 := by
              have h0 := congrFun hregs 0
              simpa [fromEmpty, Config.update] using h0
            have hcm_st : cm.state = (t.src, false) := hsrc.symm
            obtain ⟨q₀, hq₀, hrA⟩ := (hsim_empty w t.src).mpr ⟨cm.regs, q₀', hq₀', hcm_st ▸ hrm⟩
            refine ⟨q₀, hq₀, hrA.append (.cons ?_ (.nil _))⟩
            refine ⟨t, htA, rfl, hlab, congrArg Prod.fst hdst, ?_, ?_⟩
            · refine ⟨fun i hi => by rw [hused] at hi; exact absurd hi (Finset.notMem_empty i), ?_⟩
              exact (QFFormula.evalTotal_congr M fun i hi => by
                rw [hused] at hi; exact absurd hi (Finset.notMem_empty i)).mp hguard.2
            · exact fin1_funext (by simp [Config.update, hst_some, ha_eq])
          · cases w with
            | nil =>
              cases hrm
              have hf : q₀'.2 = false := hq₀'.2
              have ht : q₀'.2 = true := congrArg Prod.snd hsrc.symm
              rw [hf] at ht
              cases ht
            | cons p₀ w₀ =>
              have hcm_def : (cm.regs 0).isSome :=
                hdef (p₀ :: w₀) (List.cons_ne_nil p₀ w₀) cm ⟨q₀', hq₀', hrm⟩
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hcm_def
              have hcm_regs : cm.regs = fun _ => some b := fin1_funext hb
              have hcm_eq : cm = ⟨(t.src, true), fun _ => some b⟩ :=
                Config.ext hsrc.symm hcm_regs
              obtain ⟨q₀, hq₀, hrA⟩ := (ih t.src b).mpr ⟨q₀', hq₀', hcm_eq ▸ hrm⟩
              refine ⟨q₀, hq₀, hrA.append (.cons ?_ (.nil _))⟩
              refine ⟨t, htA, rfl, hlab, congrArg Prod.fst hdst, ?_, ?_⟩
              · exact hcm_regs ▸ hguard
              · exact hregs.trans (congrArg (fun r => Config.update r t.store p.2) hcm_regs)
  refine ⟨A', ?_, hdef⟩
  ext w
  constructor
  · rintro ⟨c, hc, hacc⟩
    cases hb : c.state.2 with
    | false =>
      have hc' : (⟨(c.state.1, false), c.regs⟩ : Config (Q × Bool) Atom 1) ∈ A'.reachable w := by
        have hEq : c = ⟨(c.state.1, false), c.regs⟩ := Config.ext (Prod.ext rfl hb) rfl
        exact hEq ▸ hc
      exact ⟨Config.init c.state.1, (hsim_empty w c.state.1).mpr ⟨c.regs, hc'⟩, hacc⟩
    | true =>
      cases w with
      | nil =>
        obtain ⟨q₀, hq₀, hr⟩ := hc
        cases hr
        have hf : (Config.init q₀ : Config (Q × Bool) Atom 1).state.2 = false := hq₀.2
        rw [hb] at hf
        cases hf
      | cons p₀ w₀ =>
        have hreg : (c.regs 0).isSome := hdef (p₀ :: w₀) (List.cons_ne_nil p₀ w₀) c hc
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hreg
        have hEq : c = ⟨(c.state.1, true), fun _ => some a⟩ :=
          Config.ext (Prod.ext rfl hb) (fin1_funext ha)
        exact ⟨⟨c.state.1, fun _ => some a⟩,
          (hsim_full (p₀ :: w₀) c.state.1 a).mpr (hEq ▸ hc), hacc⟩
  · rintro ⟨c, hc, hacc⟩
    cases h0 : c.regs 0 with
    | none =>
      have hc' : Config.init c.state ∈ A.reachable w :=
        (Config.ext rfl (fin1_funext h0) : c = Config.init c.state) ▸ hc
      obtain ⟨regs, hreach⟩ := (hsim_empty w c.state).mp hc'
      exact ⟨⟨(c.state, false), regs⟩, hreach, hacc⟩
    | some a =>
      have hc' : (⟨c.state, fun _ => some a⟩ : Config Q Atom 1) ∈ A.reachable w :=
        (Config.ext rfl (fin1_funext h0) : c = ⟨c.state, fun _ => some a⟩) ▸ hc
      exact ⟨⟨(c.state, true), fun _ => some a⟩, (hsim_full w c.state a).mp hc', hacc⟩

/-! ### Theorem 2: `1-NRA ∩ co-1-NRA` collapse over atoms admitting WQO -/

/-- **Theorem 2 (Myhill–Nerode collapse, Section 8 of Klin, Lasota, and Toruńczyk, FoSSaCS 2021):**
over any relational structure `M` that admits WQO, if a data language `L` and its complement `Lᶜ`
are both recognized by 1-register nondeterministic automata, then the Myhill–Nerode quotient of `L`
is orbit-finite under `RelAut M`. -/
theorem oneNra_and_coOneNra_imp_orbitFinite_nerodeClass {Sig : ℕ → Type*} {Atom S : Type*}
    {M : RelStructure Sig Atom} (hwqo : AdmitsWQO M)
    {L : Language (S × Atom)}
    (hL : IsOneNRARecognizable M L) (hLc : IsOneNRARecognizable M Lᶜ) :
    ∃ hEqv : IsEquivariantLang (RelAut M) L,
      OrbitFinite (RelAut M) Atom (Set.univ : Set (DataNerodeClass L hEqv)) := by
  classical
  obtain ⟨Q₁, hQ₁, A₀, hAL₀⟩ := hL
  obtain ⟨Q₂, hQ₂, B₀, hBL₀⟩ := hLc
  obtain ⟨A, hAA₀, hAdef⟩ := exists_immediateUpdate_oneNRA A₀
  obtain ⟨B, hBB₀, hBdef⟩ := exists_immediateUpdate_oneNRA B₀
  have hAL : A.language = L := hAA₀.trans hAL₀
  have hBL : B.language = Lᶜ := hBB₀.trans hBL₀
  have hEqv : IsEquivariantLang (RelAut M) L := hAL ▸ A.language_equivariant
  refine ⟨hEqv, ?_⟩
  let _ := Fintype.ofFinite (Q₁ × Bool)
  let _ := Fintype.ofFinite (Q₂ × Bool)
  -- Label type `P = Finset ((Q₁ × Bool) ⊕ (Q₂ × Bool))`.
  let P : Type := Finset ((Q₁ × Bool) ⊕ (Q₂ × Bool))
  -- For any nonempty word `w`, build the finite `P`-labeled substructure `C_w`.
  let cfgSub (w : List (S × Atom)) : LabeledSubstructure Atom P :=
    let rA : Finset (Config (Q₁ × Bool) Atom 1) := (A.reachable_finite w).toFinset
    let rB : Finset (Config (Q₂ × Bool) Atom 1) := (B.reachable_finite w).toFinset
    let carrier : Finset Atom :=
      (rA.biUnion fun c => (c.regs 0).toFinset) ∪ (rB.biUnion fun c => (c.regs 0).toFinset)
    let label : ↥carrier → P := fun a =>
      ((Finset.univ.filter fun q : Q₁ × Bool =>
          (⟨q, fun _ => some a.1⟩ : Config _ Atom 1) ∈ rA).image Sum.inl) ∪
      ((Finset.univ.filter fun q : Q₂ × Bool =>
          (⟨q, fun _ => some a.1⟩ : Config _ Atom 1) ∈ rB).image Sum.inr)
    ⟨carrier, label⟩
  -- Key Claim (Section 8, pages 17–18): if `C_u ≼ C_v` for nonempty `u, v`, then
  -- `∃ π, π • u ∼_L v`.
  have hclaim : ∀ {u v : List (S × Atom)}, u ≠ [] → v ≠ [] →
      Embeds (G := RelAut M) (cfgSub u) (cfgSub v) →
      ∃ π : RelAut M, nerodeRel L (actWord π u) v := by
    intro u v hu hv ⟨π, hmap, hlab⟩
    refine ⟨π, ?_⟩
    let u' := actWord π u
    -- Show `A.reachable u' ⊆ A.reachable v` and `B.reachable u' ⊆ B.reachable v`.
    have hreachA : A.reachable u' ⊆ A.reachable v := by
      intro c hc
      have hcin : π⁻¹ • c ∈ A.reachable u := by
        rw [A.reachable_actWord π u, Set.mem_smul_set_iff_inv_smul_mem] at hc
        exact hc
      have hdef' : ((π⁻¹ • c).regs 0).isSome := hAdef u hu (π⁻¹ • c) hcin
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hdef'
      have ha_mem : a ∈ (cfgSub u).carrier := by
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨π⁻¹ • c,
          (A.reachable_finite u).mem_toFinset.mpr hcin, by simp [ha]⟩)
      have hq_in : Sum.inl c.state ∈ (cfgSub u).label ⟨a, ha_mem⟩ := by
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c.state,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (A.reachable_finite u).mem_toFinset.mpr ?_⟩, rfl⟩)
        have hEq : π⁻¹ • c = ⟨c.state, fun _ => some a⟩ := Config.ext rfl (fin1_funext ha)
        exact hEq ▸ hcin
      rw [hlab a ha_mem] at hq_in
      rcases Finset.mem_union.mp hq_in with hInl | hInr
      · obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp hInl
        have hq' : q = c.state := Sum.inl.inj hEq
        subst hq'
        have hv_mem := (A.reachable_finite v).mem_toFinset.mp (Finset.mem_filter.mp hq).2
        have hc_eq : c = ⟨c.state, fun _ => some (π • a)⟩ := by
          refine Config.ext rfl (fin1_funext ?_)
          have h0 : Option.map (π⁻¹ • ·) (c.regs 0) = some a := ha
          cases hc0 : c.regs 0 with
          | none => simp [hc0] at h0
          | some b =>
            simp only [hc0, Option.map_some, Option.some.injEq] at h0
            rw [← h0, smul_inv_smul]
        exact hc_eq.symm ▸ hv_mem
      · obtain ⟨q, -, hEq⟩ := Finset.mem_image.mp hInr
        cases hEq
    have hreachB : B.reachable u' ⊆ B.reachable v := by
      intro c hc
      have hcin : π⁻¹ • c ∈ B.reachable u := by
        rw [B.reachable_actWord π u, Set.mem_smul_set_iff_inv_smul_mem] at hc
        exact hc
      have hdef' : ((π⁻¹ • c).regs 0).isSome := hBdef u hu (π⁻¹ • c) hcin
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hdef'
      have ha_mem : a ∈ (cfgSub u).carrier := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨π⁻¹ • c,
          (B.reachable_finite u).mem_toFinset.mpr hcin, by simp [ha]⟩)
      have hq_in : Sum.inr c.state ∈ (cfgSub u).label ⟨a, ha_mem⟩ := by
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c.state,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (B.reachable_finite u).mem_toFinset.mpr ?_⟩, rfl⟩)
        have hEq : π⁻¹ • c = ⟨c.state, fun _ => some a⟩ := Config.ext rfl (fin1_funext ha)
        exact hEq ▸ hcin
      rw [hlab a ha_mem] at hq_in
      rcases Finset.mem_union.mp hq_in with hInl | hInr
      · obtain ⟨q, -, hEq⟩ := Finset.mem_image.mp hInl
        cases hEq
      · obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp hInr
        have hq' : q = c.state := Sum.inr.inj hEq
        subst hq'
        have hv_mem := (B.reachable_finite v).mem_toFinset.mp (Finset.mem_filter.mp hq).2
        have hc_eq : c = ⟨c.state, fun _ => some (π • a)⟩ := by
          refine Config.ext rfl (fin1_funext ?_)
          have h0 : Option.map (π⁻¹ • ·) (c.regs 0) = some a := ha
          cases hc0 : c.regs 0 with
          | none => simp [hc0] at h0
          | some b =>
            simp only [hc0, Option.map_some, Option.some.injEq] at h0
            rw [← h0, smul_inv_smul]
        exact hc_eq.symm ▸ hv_mem
    -- Deduce `u'⁻¹ L ⊆ v⁻¹ L` (from `A`) and `u'⁻¹ Lᶜ ⊆ v⁻¹ Lᶜ` (from `B`), hence `u' ∼_L v`.
    rw [nerodeRel_iff]
    intro z
    constructor
    · intro hzu'
      rw [← hAL] at hzu' ⊢
      have hq := congrArg (z ∈ ·) (A.leftQuotient_language u')
      change (u' ++ z ∈ A.language) =
        (z ∈ ⋃ c ∈ A.reachable u', (A.configLang c : Set (List (S × Atom)))) at hq
      rw [hq] at hzu'
      obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hzu'
      have hqv := congrArg (z ∈ ·) (A.leftQuotient_language v)
      change (v ++ z ∈ A.language) =
        (z ∈ ⋃ c ∈ A.reachable v, (A.configLang c : Set (List (S × Atom)))) at hqv
      rw [hqv]
      exact Set.mem_iUnion₂.mpr ⟨c, hreachA hc, hzc⟩
    · intro hzv
      by_contra hnot
      have hzu' : u' ++ z ∈ B.language := hBL.symm ▸ hnot
      have hq := congrArg (z ∈ ·) (B.leftQuotient_language u')
      change (u' ++ z ∈ B.language) =
        (z ∈ ⋃ c ∈ B.reachable u', (B.configLang c : Set (List (S × Atom)))) at hq
      rw [hq] at hzu'
      obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hzu'
      have hqv := congrArg (z ∈ ·) (B.leftQuotient_language v)
      change (v ++ z ∈ B.language) =
        (z ∈ ⋃ c ∈ B.reachable v, (B.configLang c : Set (List (S × Atom)))) at hqv
      have hzvB : v ++ z ∈ B.language := hqv.symm ▸ Set.mem_iUnion₂.mpr ⟨c, hreachB hc, hzc⟩
      rw [hBL] at hzvB
      exact hzvB hzv
  -- Prove that the orbit quotient of `DataNerodeClass L hEqv` is finite by contradiction using WQO.
  have hfinOrbs : Finite (MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass L hEqv)) := by
    by_contra hInf
    have _ : Infinite (MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass L hEqv)) :=
      not_finite_iff_infinite.mp hInf
    -- Omit the single orbit of `[]` to get an infinite set of orbits of nonempty words.
    let nilOrb : MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass L hEqv) :=
      ⟦DataNerodeClass.mkClass []⟧
    have hinfPos : Set.Infinite {q : MulAction.orbitRel.Quotient (RelAut M)
        (DataNerodeClass L hEqv) | q ≠ nilOrb} :=
      (Set.finite_singleton nilOrb).infinite_compl
    have _ : Infinite {q : MulAction.orbitRel.Quotient (RelAut M)
        (DataNerodeClass L hEqv) // q ≠ nilOrb} := Set.infinite_coe_iff.mpr hinfPos
    let f := Infinite.natEmbedding {q : MulAction.orbitRel.Quotient (RelAut M)
        (DataNerodeClass L hEqv) // q ≠ nilOrb}
    have hf_inj : Function.Injective f := f.injective
    have hpick : ∀ n : ℕ, ∃ u : List (S × Atom), u ≠ [] ∧
        (⟦DataNerodeClass.mkClass u⟧ :
          MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass L hEqv)) = (f n).1 := by
      intro n
      have hrep := Quotient.out_eq (f n).1
      rcases hq : Quotient.out (f n).1 with ⟨c⟩
      induction c using Quotient.inductionOn with
      | _ u =>
        refine ⟨u, ?_, ?_⟩
        · intro hu
          apply (f n).2
          rw [← hrep, hq, hu]
          rfl
        · rw [← hrep, hq]
          rfl
    choose seqW hseqW_ne hseqW_eq using hpick
    obtain ⟨i, j, hij, hemb⟩ := hwqo P (fun n => cfgSub (seqW n))
    obtain ⟨π, hrel⟩ := hclaim (hseqW_ne i) (hseqW_ne j) hemb
    have hsame : (f i).1 = (f j).1 := by
      rw [← hseqW_eq i, ← hseqW_eq j]
      apply Quotient.sound
      refine ⟨π⁻¹, ?_⟩
      change DataNerodeClass.mkClass (G := RelAut M) (hL := hEqv) (actWord π⁻¹ (seqW j)) =
        DataNerodeClass.mkClass (seqW i)
      apply DataNerodeClass.mkClass_eq_iff.mpr
      have h1 := nerodeRel_actWord hEqv π⁻¹ hrel
      rw [actWord_inv_cancel] at h1
      exact h1.symm
    exact Nat.ne_of_lt hij (hf_inj (Subtype.ext hsame))
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass L hEqv))
  refine (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mpr
    ⟨Fintype.card (MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass L hEqv)),
      Finset.univ.image Quotient.out, Finset.card_image_le, Set.subset_univ _, ?_⟩
  intro x _
  refine ⟨Quotient.out (⟦x⟧ : MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass L hEqv)),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  have hq : (⟦Quotient.out (⟦x⟧ : MulAction.orbitRel.Quotient (RelAut M)
      (DataNerodeClass L hEqv))⟧ :
      MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass L hEqv)) = ⟦x⟧ :=
    Quotient.out_eq _
  obtain ⟨π, hπ⟩ := Quotient.exact hq
  exact ⟨π⁻¹, by dsimp only at hπ ⊢; rw [← hπ, inv_smul_smul]⟩

/-- **Theorem 2 (orbit-finite deterministic automaton):** over any relational structure `M`
admitting WQO, every language in `1-NRA ∩ co-1-NRA` is recognized by an orbit-finite deterministic
automaton. -/
theorem oneNra_and_coOneNra_imp_orbitFiniteDA.{u, v} {Sig : ℕ → Type*}
    {S : Type u} {Atom : Type v} {M : RelStructure Sig Atom} (hwqo : AdmitsWQO M)
    {L : Language (S × Atom)}
    (hL : IsOneNRARecognizable M L) (hLc : IsOneNRARecognizable M Lᶜ) :
    ∃ (Q : Type max u v) (_ : MulAction (RelAut M) Q)
      (D : OrbitFiniteDA (RelAut M) Atom S Q), D.accepts = L := by
  obtain ⟨hEqv, hOF⟩ := oneNra_and_coOneNra_imp_orbitFinite_nerodeClass hwqo hL hLc
  exact (orbitFinite_nerodeClass_iff_orbitFiniteDA hEqv).mp hOF

end Cslib.Automata.Register
