/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DefectiveSuperconcentratorDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.List.Chain

/-!
# DEFECTIVE SUPERCONCENTRATOR belongs to NP

A certificate contains rank records for the endpoints of each arc, two equal-sized terminal
subsets, a smaller vertex separator, and a forward-closed side after deleting the separator.
The verifier works over the lists, without enumerating all vertices below the binary vertex bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator

open MetaMathlibExt BitstringEncoding
open Relation (ReflTransGen TransGen)

private abbrev Input := DefectiveSuperconcentratorInstance
private abbrev Arcs := List (ℕ × ℕ)
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ × Arcs

private abbrev Arc (E : Arcs) (u v : ℕ) : Prop := (u, v) ∈ E

/-- The separator `C` may include terminals. `U` contains the surviving inputs, excludes the
surviving outputs, and is closed under all arcs between surviving vertices. -/
private def Separates (E : Arcs) (S T C U : Finset ℕ) : Prop :=
  (∀ s ∈ S, s ∈ U ∨ s ∈ C) ∧ (∀ t ∈ T, t ∈ U → t ∈ C) ∧
    ∀ u v, Arc E u v → u ∈ U → v ∈ U ∨ v ∈ C

-- Expand the path condition in `IsSuperconcentrator` together with the choice of target.
private def PathTo (E : Arcs) (s : ℕ) (T : Finset ℕ) (p : List ℕ) : Prop :=
  ∃ t ∈ T, p.head? = some s ∧ p.getLast? = some t ∧ p.Nodup ∧ p.IsChain (Arc E)

private def HasLinkage (E : Arcs) (S T : Finset ℕ) : Prop :=
  ∃ P : Fin S.card → List ℕ, (∀ j, ∃ s ∈ S, PathTo E s T (P j)) ∧
    ∀ j k, j ≠ k → (P j).Disjoint (P k)

private theorem noLinkage_of_separator {E : Arcs} {S T C U : Finset ℕ}
    (hsep : Separates E S T C U) (hsmall : C.card < S.card) : ¬ HasLinkage E S T := by
  classical
  rintro ⟨P, hp, hd⟩
  have hit (j : Fin S.card) : ∃ v ∈ C, v ∈ P j := by
    by_contra! avoid
    obtain ⟨s, hs, t, ht, hhead, hlast, _, hchain⟩ := hp j
    have hne : P j ≠ [] := by rintro h; simp [h] at hhead
    have hfirst := (List.head_eq_iff_head?_eq_some hne).2 hhead
    have hfinal := (List.getLast_eq_iff_getLast?_eq_some hne).2 hlast
    have stays : (P j).IsChain (fun u v => Arc E u v ∧ v ∈ P j) :=
      hchain.imp_of_mem_imp (fun _ _ _ hv e => ⟨e, hv⟩)
    have spread := stays.induction (· ∈ U) (P j)
      (fun _ _ ⟨e, hv⟩ hu => (hsep.2.2 _ _ e hu).resolve_right (fun hc => avoid _ hc hv))
      (fun _ => hfirst ▸ (hsep.1 _ hs).resolve_right (fun hc => avoid s hc
        (hfirst ▸ List.head_mem hne)))
    have htP : t ∈ P j := hfinal ▸ List.getLast_mem hne
    exact avoid t (hsep.2.1 _ ht (spread t htP)) htP
  choose f hf hfP using hit
  have hinj : Function.Injective (fun j => (⟨f j, hf j⟩ : C)) := by
    intro j k hjk
    by_contra hne
    have eq : f j = f k := congrArg Subtype.val hjk
    exact hd j k hne (hfP j) (eq ▸ hfP k)
  have hle := Fintype.card_le_of_injective _ hinj
  simp at hle
  omega

/-- The number of strict predecessors in the active vertex set strictly increases along arcs. -/
private theorem exists_rank {A : Finset ℕ} {E : Arcs}
    (hsrc : ∀ u v, Arc E u v → u ∈ A) (hacyc : ∀ v, ¬ TransGen (Arc E) v v) :
    ∃ rank : ℕ → ℕ, (∀ v, rank v ≤ A.card) ∧
      ∀ u v, Arc E u v → rank u < rank v := by
  classical
  let preds (v : ℕ) := A.filter fun u => TransGen (Arc E) u v
  refine ⟨fun v => (preds v).card, fun _ => Finset.card_filter_le _ _, ?_⟩
  intro u v e
  apply Finset.card_lt_card
  have hsub : preds u ⊆ preds v := by
    intro a ha
    obtain ⟨haA, hau⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haA, hau.tail e⟩
  refine lt_of_le_of_ne hsub ?_
  intro heq
  have hu : u ∈ preds v := Finset.mem_filter.mpr ⟨hsrc _ _ e, .single e⟩
  rw [← heq] at hu
  exact hacyc _ (Finset.mem_filter.mp hu).2

private theorem roots_eq_of_reach {R : ℕ → ℕ → Prop} {S : Finset ℕ}
    (hunique : ∀ ⦃a b v⦄, R a v → R b v → a = b)
    (hroot : ∀ ⦃a b⦄, R a b → b ∉ S) {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hxz : ReflTransGen R x z) (hyz : ReflTransGen R y z) : x = y := by
  induction hxz with
  | refl =>
    rcases hyz.cases_tail with heq | ⟨_, _, h⟩
    · exact heq
    · exact (hroot h hx).elim
  | @tail u v _ huv ih =>
    rcases hyz.cases_tail with rfl | ⟨w, hyw, hwv⟩
    · exact (hroot huv hy).elim
    · exact ih (by simpa only [hunique hwv huv] using hyw)

/-- A matching from the nonsinks to the nonsources yields disjoint paths out of all sources.
An identity match allows an internal vertex to be unused. -/
private theorem linkage_of_matching {A S T : Finset ℕ} {E : Arcs}
    (hs : S ⊆ A)
    (rank : ℕ → ℕ) (hb : ∀ v, rank v ≤ A.card)
    (hr : ∀ u v, Arc E u v → rank u < rank v)
    (f : (A \ T : Finset ℕ) → (A \ S : Finset ℕ)) (hf : Function.Injective f)
    (he : ∀ a, a.val = (f a).val ∨ Arc E a.val (f a).val) :
    HasLinkage E S T := by
  classical
  let R (u v : ℕ) := ∃ hu : u ∈ A \ T, (f ⟨u, hu⟩).val = v ∧ u ≠ v
  have arc {u v} (h : R u v) : Arc E u v := by
    rcases h with ⟨hu, rfl, hne⟩
    exact (he ⟨u, hu⟩).resolve_left hne
  have root {u v} (h : R u v) : v ∉ S := by
    rcases h with ⟨hu, rfl, _⟩
    exact (Finset.mem_sdiff.mp (f ⟨u, hu⟩).property).2
  have unique {u w v} (a : R u v) (b : R w v) : u = w := by
    obtain ⟨hu, hau, _⟩ := a
    obtain ⟨hw, haw, _⟩ := b
    exact congrArg Subtype.val (hf (Subtype.ext (hau.trans haw.symm)))
  have sink (v : ℕ) (hv : v ∈ A) (hactive : v ∈ S ∨ ∃ u, R u v) :
      ∃ t ∈ T, ReflTransGen R v t := by
    generalize hmeasure : A.card - rank v = m
    induction m using Nat.strong_induction_on generalizing v with
    | ind m ih =>
      by_cases vt : v ∈ T
      · exact ⟨v, vt, .refl⟩
      let a : (A \ T : Finset ℕ) := ⟨v, Finset.mem_sdiff.mpr ⟨hv, vt⟩⟩
      let w := (f a).val
      have hne : v ≠ w := by
        intro eq
        rcases hactive with hvS | ⟨u, hu, hueq, hne⟩
        · apply (Finset.mem_sdiff.mp (f a).property).2
          change w ∈ S
          exact eq ▸ hvS
        · exact hne (congrArg Subtype.val (hf (Subtype.ext (hueq.trans eq))))
      have rvw : R v w := ⟨a.property, rfl, hne⟩
      have hlt := hr _ _ (arc rvw)
      obtain ⟨t, ht, hwt⟩ := ih (A.card - rank w) (by have := hb w; omega) w
        (Finset.mem_sdiff.mp (f a).property).1 (Or.inr ⟨v, rvw⟩) rfl
      exact ⟨t, ht, hwt.head rvw⟩
  have paths (s : S) : ∃ p, PathTo E s.val T p ∧
      ∀ v ∈ p, ReflTransGen R s.val v := by
    obtain ⟨t, ht, hst'⟩ := sink _ (hs s.property) (Or.inl s.property)
    obtain ⟨p, hp, hpchain, hphead, hplast⟩ :=
      List.exists_isChain_ne_nil_of_relationReflTransGen hst'
    have hinc : p.IsChain (fun u v => rank u < rank v) := hpchain.imp (fun _ _ h => hr _ _ (arc h))
    refine ⟨p, ⟨t, ht, (List.head_eq_iff_head?_eq_some hp).1 hphead,
      (List.getLast_eq_iff_getLast?_eq_some hp).1 hplast, ?_, hpchain.imp (fun _ _ => arc)⟩,
      hpchain.induction _ _ (fun _ _ h h' => h'.tail h) (fun _ => hphead ▸ ReflTransGen.refl)⟩
    change p.Pairwise (· ≠ ·)
    apply (List.isChain_iff_pairwise.mp hinc).imp
    intro a b hab heq
    subst b
    exact (lt_irrefl _) hab
  choose p hp hpR using paths
  let e := S.equivFin.symm
  refine ⟨fun j => p (e j), fun j => ⟨_, (e j).property, hp (e j)⟩, ?_⟩
  intro j k hjk v hj hk
  exact hjk (e.injective (Subtype.ext
    (roots_eq_of_reach (R := R) (fun _ _ _ => unique) (fun _ _ => root)
      (e j).property (e k).property (hpR _ _ hj) (hpR _ _ hk))))

private theorem exists_small_separator {A S T : Finset ℕ} {E : Arcs}
    (hs : S ⊆ A) (hdst : ∀ u v, Arc E u v → v ∈ A)
    (rank : ℕ → ℕ) (hb : ∀ v, rank v ≤ A.card)
    (hr : ∀ u v, Arc E u v → rank u < rank v)
    (hf : ¬ HasLinkage E S T) :
    ∃ C U, C ⊆ A ∧ U ⊆ A ∧ C.card < S.card ∧ Separates E S T C U := by
  classical
  let L := A \ T
  let D := A \ S
  let nbr (a : L) : Finset D := Finset.univ.filter fun b => a.val = b.val ∨ Arc E a.val b.val
  have hnomatch : ¬ ∃ f : L → D, Function.Injective f ∧ ∀ a, f a ∈ nbr a := by
    rintro ⟨f, hi, hn⟩
    exact hf (linkage_of_matching hs rank hb hr f hi fun a => (Finset.mem_filter.mp (hn a)).2)
  obtain ⟨X', hdef⟩ := not_forall.mp
    (mt (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hnomatch)
  let X : Finset ℕ := X'.map ⟨Subtype.val, Subtype.val_injective⟩
  let Y : Finset ℕ := (X'.biUnion nbr).map ⟨Subtype.val, Subtype.val_injective⟩
  have hXY : Y.card < X.card := by simpa [X, Y] using Nat.lt_of_not_ge hdef
  have hXL : X ⊆ L := by intro u hu; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu; exact a.property
  have hYD : Y ⊆ D := by intro v hv; obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hv; exact b.property
  have reaches {u v} (hu : u ∈ X) (hv : v ∈ D) (e : u = v ∨ Arc E u v) : v ∈ Y := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_map.mpr ⟨⟨v, hv⟩,
      Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩⟩, rfl⟩
  refine ⟨(S ∪ Y) \ X, X, ?_, fun u hu => (Finset.mem_sdiff.mp (hXL hu)).1, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with h | h
    · exact hs h
    · exact (Finset.mem_sdiff.mp (hYD h)).1
  · have hsy : Disjoint S Y := Finset.disjoint_left.mpr fun _ hs hy =>
      (Finset.mem_sdiff.mp (hYD hy)).2 hs
    have hx : X ⊆ S ∪ Y := by
      intro u hu
      by_cases hsu : u ∈ S
      · exact Finset.mem_union_left _ hsu
      · exact Finset.mem_union_right _ (reaches hu
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hXL hu)).1, hsu⟩) (Or.inl rfl))
    have hcard := Finset.card_le_card hx
    rw [Finset.card_union_of_disjoint hsy] at hcard
    rw [Finset.card_sdiff_of_subset hx, Finset.card_union_of_disjoint hsy]
    omega
  · refine ⟨?_, fun t ht hx => ((Finset.mem_sdiff.mp (hXL hx)).2 ht).elim, ?_⟩
    · intro u hu
      by_cases hx : u ∈ X
      · exact Or.inl hx
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu, hx⟩)
    · intro u v e hu
      by_cases hx : v ∈ X
      · exact Or.inl hx
      refine Or.inr (Finset.mem_sdiff.mpr ⟨?_, hx⟩)
      by_cases hvs : v ∈ S
      · exact Finset.mem_union_left _ hvs
      · exact Finset.mem_union_right _ (reaches hu (Finset.mem_sdiff.mpr ⟨hdst _ _ e, hvs⟩)
          (Or.inr e))

/-! ### The certificate specification -/

private def RankOK (E R : Arcs) : Prop :=
  ∀ e ∈ E, (∃ a ∈ R, a.1 = e.1) ∧ (∃ b ∈ R, b.1 = e.2) ∧
    ∀ a ∈ R, ∀ b ∈ R, a.1 ≠ e.1 ∨ b.1 ≠ e.2 ∨ a.2 < b.2

private theorem RankOK.acyclic {E R : Arcs} (h : RankOK E R) (v : ℕ) :
    ¬ TransGen (Arc E) v v := by
  classical
  let rank (u : ℕ) := if hu : ∃ a ∈ R, a.1 = u then (Classical.choose hu).2 else 0
  have edge_lt {u w} (e : Arc E u w) : rank u < rank w := by
    obtain ⟨hu, hw, hlt⟩ := h (u, w) e
    obtain ⟨ha, hua⟩ := Classical.choose_spec hu
    obtain ⟨hb, hwb⟩ := Classical.choose_spec hw
    simp only [rank, dite_eq_left hu, dite_eq_left hw]
    exact ((hlt _ ha _ hb).resolve_left (not_not.mpr hua)).resolve_left (not_not.mpr hwb)
  have reach_lt {a b} (h : TransGen (Arc E) a b) : rank a < rank b := by
    induction h with
    | single h => exact edge_lt h
    | tail _ h ih => exact ih.trans (edge_lt h)
  exact fun h => (lt_irrefl _) (reach_lt h)

private def LocalOK (n : ℕ) (E : Arcs) (I O : List ℕ) : Prop :=
  (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n) ∧ I.Nodup ∧ O.Nodup ∧
    (∀ v ∈ I, v < n) ∧ (∀ v ∈ O, v < n) ∧ (∀ v ∈ I, v ∉ O) ∧ I.length = O.length

private def CutOK (E : Arcs) (I O S T C U : List ℕ) : Prop :=
  S.Nodup ∧ T.Nodup ∧ S.length = T.length ∧ C.length < S.length ∧
    (∀ s ∈ S, s ∈ I ∧ (s ∈ U ∨ s ∈ C)) ∧
    (∀ t ∈ T, t ∈ O ∧ (t ∉ U ∨ t ∈ C)) ∧
    ∀ e ∈ E, e.1 ∉ U ∨ e.2 ∈ U ∨ e.2 ∈ C

private def Accept (i : Input) (w : Cert) : Prop :=
  LocalOK i.1 i.2.1 i.2.2.1 i.2.2.2 ∧ RankOK i.2.1 w.2.2.2.2 ∧
    CutOK i.2.1 i.2.2.1 i.2.2.2 w.1 w.2.1 w.2.2.1 w.2.2.2.1

private theorem accept_sound {i : Input} {w : Cert} (h : Accept i w) :
    WellFormed i ∧ DefectiveSuperconcentratorFeasible i := by
  obtain ⟨n, E, I, O⟩ := i
  obtain ⟨S, T, C, U, R⟩ := w
  obtain ⟨⟨⟨he, heb⟩, hi, ho, hib, hob, hio, hlen⟩, hr, hs, ht, heq, hcut, hS, hT, hE⟩ := h
  refine ⟨⟨⟨he, fun e h => ⟨(heb e h).1, (heb e h).2, ?_⟩⟩, hr.acyclic,
    hi, ho, hib, hob, List.disjoint_left.mpr hio, hlen⟩, ?_⟩
  · intro eq
    apply hr.acyclic e.1
    have edge : (e.1, e.1) = e := Prod.ext rfl eq
    exact .single (edge.symm ▸ h)
  intro hsc
  have hs' : S.toFinset.card = S.length := List.toFinset_card_of_nodup hs
  have ht' : T.toFinset.card = T.length := List.toFinset_card_of_nodup ht
  have sep : Separates E S.toFinset T.toFinset C.toFinset U.toFinset := by
    simp only [Separates, List.mem_toFinset]
    refine ⟨fun s h => (hS s h).2, fun t h hu => (hT t h).2.resolve_left (not_not.mpr hu), ?_⟩
    exact fun u v h hu => (hE (u, v) h).resolve_left (not_not.mpr hu)
  have small : C.toFinset.card < S.toFinset.card := by
    rw [hs']
    exact lt_of_le_of_lt (List.toFinset_card_le _) hcut
  exact noLinkage_of_separator sep small (hsc _ _
    (fun s h => List.mem_toFinset.mpr (hS s (List.mem_toFinset.mp h)).1)
    (fun t h => List.mem_toFinset.mpr (hT t (List.mem_toFinset.mp h)).1)
    (hs'.trans (heq.trans ht'.symm)))

private def active (E : Arcs) (I O : List ℕ) : Finset ℕ :=
  (E.map Prod.fst ++ E.map Prod.snd ++ I ++ O).toFinset

private theorem in_active {E : Arcs} {I O : List ℕ} {v : ℕ} :
    v ∈ active E I O ↔ (∃ w, Arc E v w) ∨ (∃ w, Arc E w v) ∨ v ∈ I ∨ v ∈ O := by
  simp only [active, List.mem_toFinset, List.mem_append, List.mem_map, Arc]
  constructor
  · rintro (((⟨⟨u, w⟩, he, rfl⟩ | ⟨⟨u, w⟩, he, rfl⟩) | hi) | ho)
    · exact Or.inl ⟨w, he⟩
    · exact Or.inr (Or.inl ⟨u, he⟩)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr ho))
  · rintro (⟨w, hw⟩ | ⟨u, hu⟩ | hi | ho)
    · exact Or.inl (Or.inl (Or.inl ⟨(v, w), hw, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(u, v), hu, rfl⟩))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr ho

private theorem complete_data {n : ℕ} {E : Arcs} {I O : List ℕ}
    (hw : WellFormed (n, E, I, O)) (hf : DefectiveSuperconcentratorFeasible (n, E, I, O)) :
    ∃ S T C U : Finset ℕ, ∃ rank : ℕ → ℕ,
      S ⊆ active E I O ∧ T ⊆ active E I O ∧ C ⊆ active E I O ∧ U ⊆ active E I O ∧
      (∀ v, rank v ≤ (active E I O).card) ∧
      Accept (n, E, I, O) (S.toList, T.toList, C.toList, U.toList,
        (active E I O).toList.map (fun v => (v, rank v))) := by
  classical
  have src {u v} (e : Arc E u v) : u ∈ active E I O := in_active.mpr (Or.inl ⟨v, e⟩)
  have dst {u v} (e : Arc E u v) : v ∈ active E I O := in_active.mpr (Or.inr (Or.inl ⟨u, e⟩))
  obtain ⟨rank, hbound, hrank⟩ := exists_rank (fun _ _ => src) hw.2.1
  have hnot : ¬ IsSuperconcentrator (n, E, I, O) := hf
  simp only [IsSuperconcentrator, not_forall] at hnot
  obtain ⟨S, T, hs, ht, hst, hfail⟩ := hnot
  have hsA : S ⊆ active E I O := fun v hv =>
    in_active.mpr (Or.inr (Or.inr (Or.inl (List.mem_toFinset.mp (hs hv)))))
  have htA : T ⊆ active E I O := fun v hv =>
    in_active.mpr (Or.inr (Or.inr (Or.inr (List.mem_toFinset.mp (ht hv)))))
  obtain ⟨C, U, hcA, huA, hsmall, hsep⟩ :=
    exists_small_separator hsA (fun _ _ => dst) rank hbound hrank hfail
  refine ⟨S, T, C, U, rank, hsA, htA, hcA, huA, hbound, ?_⟩
  obtain ⟨⟨he, heb⟩, _, hi, ho, hib, hob, hd, hl⟩ := hw
  refine ⟨⟨⟨he, fun e h => ⟨(heb e h).1, (heb e h).2.1⟩⟩, hi, ho, hib, hob,
    fun v hv hvo => hd hv hvo, hl⟩, ?_, ?_⟩
  · intro e he
    rcases e with ⟨u, v⟩
    refine ⟨⟨(u, rank u), List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (src he), rfl⟩, rfl⟩,
      ⟨(v, rank v), List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (dst he), rfl⟩, rfl⟩, ?_⟩
    intro a ha b hb
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    by_cases hau : a = u
    · by_cases hbv : b = v
      · subst a b
        exact Or.inr (Or.inr (hrank _ _ he))
      · exact Or.inr (Or.inl hbv)
    · exact Or.inl hau
  · simp only [CutOK, Finset.length_toList, Finset.mem_toList]
    exact ⟨S.nodup_toList, T.nodup_toList, hst, hsmall,
      fun v hv => ⟨List.mem_toFinset.mp (hs hv), hsep.1 _ hv⟩,
      fun v hv => ⟨List.mem_toFinset.mp (ht hv),
        or_iff_not_imp_left.mpr (fun hu => hsep.2.1 _ hv (not_not.mp hu))⟩,
      fun e he => or_iff_not_imp_left.mpr (fun hu =>
        hsep.2.2 e.1 e.2 (by simpa only [Arc, Prod.mk.eta]) (not_not.mp hu))⟩

/-! ### Length of the witness constructed by `complete_data` -/

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit

private theorem accept_complete {i : Input} (hw : WellFormed i)
    (hf : DefectiveSuperconcentratorFeasible i) :
    ∃ w, Accept i w ∧ (bitEncode w).length ≤ 22 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨n, E, I, O⟩ := i
  obtain ⟨S, T, C, U, rank, hs, ht, hc, hu, hr, ha⟩ := complete_data hw hf
  let A := active E I O
  let R := A.toList.map (fun v => (v, rank v))
  let m := (bitEncode (n, E, I, O)).length
  have bounds : n.size ≤ m ∧ A.card ≤ m := by
    have hA : A.card ≤ (E.map Prod.fst ++ E.map Prod.snd ++ I ++ O).length :=
      List.toFinset_card_le _
    simp only [List.length_append, List.length_map] at hA
    simp only [m, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have hE := PolyRaw.length_le_encode_list E
    have hI := PolyRaw.length_le_encode_list I
    have hO := PolyRaw.length_le_encode_list O
    omega
  have vertex {v : ℕ} (hv : v ∈ A) : v.size ≤ m := by
    refine (Nat.size_le_size (Nat.le_of_lt ?_)).trans bounds.1
    rcases in_active.mp hv with ⟨u, e⟩ | ⟨u, e⟩ | hi | ho
    · exact (hw.1.2 (v, u) e).1
    · exact (hw.1.2 (u, v) e).2.1
    · exact hw.2.2.2.2.1 _ hi
    · exact hw.2.2.2.2.2.1 _ ho
  have list_bound {L : Finset ℕ} (hL : L ⊆ A) :
      (bitEncode L.toList).length ≤ m * (2 * m + 1) := by
    refine (length_bitEncode_list_le (m := m) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro v hv
      rw [BinaryNatEncoding.length_bitEncode]
      exact vertex (hL (Finset.mem_toList.mp hv))
    · rw [Finset.length_toList]
      exact (Finset.card_le_card hL).trans bounds.2
  have rank_bound : (bitEncode R).length ≤ m * (2 * (3 * m + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * m + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      have h₁ := vertex (Finset.mem_toList.mp hv)
      have h₂ := (size_le_self (rank v)).trans ((hr v).trans bounds.2)
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      change 2 * v.size + (rank v).size + 1 ≤ _
      omega
    · simpa [R] using bounds.2
  refine ⟨(S.toList, T.toList, C.toList, U.toList, R), ha, ?_⟩
  -- In this witness the four framed vertex lists use at most 16m² + 8m + 4 bits,
  -- and the rank records use at most 6m² + 3m bits.
  change _ ≤ 22 * (m + 1) ^ 2
  simp only [length_bitEncode_prod]
  linarith only [list_bound hs, list_bound ht, list_bound hc, list_bound hu, rank_bound,
    Nat.zero_le m]

/-! ### Polynomial-time check on decoded lists -/

private instance decAccept (i : Input) (w : Cert) : Decidable (Accept i w) := by
  unfold Accept LocalOK RankOK CutOK
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)

private def check (z : Input × Cert) : Bool := decide (Accept z.1 z.2)

private theorem poly_check : PolyRaw check := by
  have hd {α : Type} [DecidableEq α] (l : List α) :
      decide l.Nodup = decide (l.dedup = l) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.dedup_eq_self]
  unfold check Accept LocalOK RankOK CutOK
  simp only [Bool.decide_and, List.decide_forall_mem, List.decide_exists_mem, Bool.decide_or,
    ne_eq, decide_not, hd]
  fun_prop

open FrameLoop

/-- **DEFECTIVE SUPERCONCENTRATOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem defectiveSuperconcentrator_mem_NP :
    defectiveSuperconcentratorDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DefectiveSuperconcentratorFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod ce (polyCanonical_prod cl cl)))
    (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod dl dl)))
    (polyCanonical_prod cl (polyCanonical_prod cl
      (polyCanonical_prod cl (polyCanonical_prod cl ce))))
    (polyDecodable_prod dl (polyDecodable_prod dl
      (polyDecodable_prod dl (polyDecodable_prod dl de))))
    ?_ poly_check (fun _ _ h => accept_sound (of_decide_eq_true h))
    (Polynomial.C 22 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases h : bitDecode (α := Input) x <;> simp [defectiveSuperconcentratorDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨w, ha, hl⟩ := accept_complete hw hf
    exact ⟨w, decide_eq_true ha, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator
