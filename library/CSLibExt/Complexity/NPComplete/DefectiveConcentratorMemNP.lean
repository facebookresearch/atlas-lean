/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DefectiveConcentratorDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.List.Chain
import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# DEFECTIVE CONCENTRATOR belongs to NP

Hall's theorem gives a short obstruction to routing an input set `S`. A non-output vertex may
reserve itself (if unused) or its successor on a path; vertices of `S` cannot be reserved. If
there is no matching, a deficient set of vertices `R` and its boundary, including the inputs
outside `R`, certify the failure. Only inputs and arc heads need appear in either set.

The verifier checks the boundary one arc at a time. It also checks acyclicity by reading one
rank per arc, increasing along consecutive arcs. Neither check enumerates the vertices below
the binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveConcentrator

open DirectedTwoDisjointConnectingPaths (IsDirectedPath)
open DefectiveSuperconcentrator (DefectiveSuperconcentratorInstance)
open Relation (ReflTransGen TransGen)

private abbrev Edges := List (ℕ × ℕ)

/-! ### Disjoint paths from a matching -/

private def Routing (E : Edges) (S : Finset ℕ) (O : List ℕ) : Prop :=
  ∃ P : Fin S.card → List ℕ,
    (∀ j, ∃ s ∈ S, ∃ t ∈ O, IsDirectedPath E s t (P j)) ∧
    ∀ j k, j ≠ k → (P j).Disjoint (P k)

/-- Two walks along selected edges cannot meet if their starts differ: the selected edges
have at most one predecessor per vertex and never enter a start. -/
private theorem same_start {S : Finset ℕ} {r : ℕ → ℕ → Prop}
    (outside : ∀ {x y}, r x y → y ∉ S)
    (unique : ∀ {x y z}, r x z → r y z → x = y)
    {s t v : ℕ} (hs : s ∈ S) (ht : t ∈ S) (h : ReflTransGen r s v)
    (k : ReflTransGen r t v) : s = t := by
  induction h with
  | refl =>
    obtain h | ⟨_, _, he⟩ := k.cases_tail
    · exact h
    · exact (outside he hs).elim
  | tail _ he ih =>
    obtain h | ⟨_, hk, he'⟩ := k.cases_tail
    · exact (outside he (h.symm ▸ ht)).elim
    · exact ih (unique he' he ▸ hk)

private theorem routing_of_matching {E : Edges} {S V : Finset ℕ} {O : List ℕ}
    (hS : S ⊆ V) (ac : ∀ v, ¬ TransGen (fun x y => (x, y) ∈ E) v v)
    (f : ℕ → ℕ) (inj : Set.InjOn f (↑(V \ O.toFinset) : Set ℕ))
    (hf : ∀ x ∈ V \ O.toFinset, f x ∈ V ∧ f x ∉ S ∧ (x = f x ∨ (x, f x) ∈ E)) :
    Routing E S O := by
  classical
  let r (x y : ℕ) := x ∈ V \ O.toFinset ∧ f x = y ∧ x ≠ y
  have outside : ∀ {x y}, r x y → y ∉ S := by
    rintro x _ ⟨hx, rfl, _⟩
    exact (hf x hx).2.1
  have unique : ∀ {x y z}, r x z → r y z → x = y :=
    fun h k => inj h.1 k.1 (h.2.1.trans k.2.1.symm)
  have arc : ∀ x y, r x y → (x, y) ∈ E := by
    rintro x _ ⟨hx, rfl, hne⟩
    exact (hf x hx).2.2.resolve_left hne
  have route (s : S) : ∃ p, (∃ t ∈ O, IsDirectedPath E s t p) ∧
      ∀ v ∈ p, ReflTransGen r s v := by
    -- Otherwise the matching maps the reachable set injectively into itself minus its start.
    have reaches : ∃ t ∈ O, ReflTransGen r s t := by
      by_contra! hn
      let U := V.filter (ReflTransGen r s)
      have hU : U ⊆ V \ O.toFinset := by
        intro x hx
        obtain ⟨hx, hr⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_sdiff.mpr ⟨hx, fun h => hn _ (List.mem_toFinset.mp h) hr⟩
      have sub : U.image f ⊂ U := by
        refine ⟨?_, fun h => ?_⟩
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          have hr := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨(hf _ (hU hx)).1, ?_⟩
          by_cases he : x = f x
          · rwa [← he]
          · exact hr.tail ⟨hU hx, rfl, he⟩
        · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (h (Finset.mem_filter.mpr
            ⟨hS s.property, ReflTransGen.refl⟩))
          exact (hf _ (hU hx)).2.1 (he.symm ▸ s.property)
      exact (Finset.card_lt_card sub).ne (Finset.card_image_of_injOn (inj.mono hU))
    obtain ⟨t, ht, hr⟩ := reaches
    obtain ⟨l, hl, hend⟩ := List.exists_isChain_cons_of_relationReflTransGen hr
    have hc := hl.imp arc
    have hp : (s.val :: l).Pairwise (TransGen (fun x y => (x, y) ∈ E)) :=
      (hc.imp fun _ _ h => TransGen.single h).pairwise
    have nd : (s.val :: l).Nodup := by
      apply hp.imp
      rintro x _ h rfl
      exact ac x h
    refine ⟨s.val :: l, ⟨t, ht, rfl, ?_, nd, hc⟩, ?_⟩
    · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hend]
    · exact hl.induction _ _ (fun _ _ h k => k.tail h) (fun _ => .refl)
  choose p hp hreach using route
  let e := S.equivFin.symm
  refine ⟨fun j => p (e j), fun j => ⟨_, (e j).property, hp (e j)⟩, ?_⟩
  intro j k hjk v hv hw
  exact hjk (e.injective (Subtype.ext (same_start outside unique (e j).property (e k).property
    (hreach _ v hv) (hreach _ v hw))))

/-- **A cut certificate for failure to route a set in a directed acyclic graph.** There is no
family of `|S|` pairwise vertex-disjoint directed paths from `S` to the output list `O` if and
only if there are sets `R` and `C` in `V`, with `|C| < |S|`, such that `R` avoids the outputs,
`R ∪ C` contains `S` and every arc leaving `R` ends in `R ∪ C`. Here `V` need only contain
`S` and all arc heads. The cut `C` may include terminals. -/
public theorem not_routing_iff_cut {E : List (ℕ × ℕ)} {S V : Finset ℕ} {O : List ℕ}
    (hS : S ⊆ V) (hE : ∀ e ∈ E, e.2 ∈ V)
    (ac : ∀ v, ¬ TransGen (fun x y => (x, y) ∈ E) v v) :
    (¬ ∃ P : Fin S.card → List ℕ,
      (∀ j, ∃ s ∈ S, ∃ t ∈ O, IsDirectedPath E s t (P j)) ∧
      ∀ j k, j ≠ k → (P j).Disjoint (P k)) ↔
    ∃ R C : Finset ℕ, R ⊆ V ∧ C ⊆ V ∧ C.card < S.card ∧
      (∀ v ∈ R, v ∉ O) ∧ S ⊆ R ∪ C ∧ ∀ e ∈ E, e.1 ∈ R → e.2 ∈ R ∪ C := by
  classical
  constructor
  · intro hn
    let L := V \ O.toFinset
    let N (x : L) := V.filter fun y => y ∉ S ∧ (x.val = y ∨ (x.val, y) ∈ E)
    have bad : ¬ ∀ U : Finset L, U.card ≤ (U.biUnion N).card := by
      intro hall
      obtain ⟨g, hg, h⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
      let f (x : ℕ) := if hx : x ∈ L then g ⟨x, hx⟩ else x
      have eq (x) (hx : x ∈ L) : f x = g ⟨x, hx⟩ := dite_eq_left hx
      apply hn
      refine routing_of_matching hS ac f ?_ ?_
      · intro x hx y hy he
        rw [eq x hx, eq y hy] at he
        exact congrArg Subtype.val (hg he)
      · intro x hx
        rw [eq x hx]
        exact Finset.mem_filter.mp (h ⟨x, hx⟩)
    push Not at bad
    obtain ⟨U, hu⟩ := bad
    let R := U.image Subtype.val
    let B := U.biUnion N
    have cover (x) (hx : x ∈ R) (y) (hy : y ∈ V) (he : x = y ∨ (x, y) ∈ E) :
        y ∈ S ∪ B := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      by_cases hs : y ∈ S
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z, hz, Finset.mem_filter.mpr ⟨hy, hs, he⟩⟩)
    have sub : R ⊆ L := Finset.image_subset_iff.mpr fun z _ => z.property
    have rv : R ⊆ V := sub.trans Finset.sdiff_subset
    have rb : R ⊆ S ∪ B := fun x hx => cover x hx x (rv hx) (.inl rfl)
    have bv : B ⊆ V := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    refine ⟨R, (S ∪ B) \ R, rv, Finset.sdiff_subset.trans (Finset.union_subset hS bv), ?_,
      fun _ hx h => (Finset.mem_sdiff.mp (sub hx)).2 (List.mem_toFinset.mpr h), ?_, ?_⟩
    · have hr : R.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hc := Finset.card_sdiff_add_card_eq_card rb
      have hb := Finset.card_union_le S B
      change B.card < U.card at hu
      omega
    · rw [Finset.union_sdiff_of_subset rb]
      exact Finset.subset_union_left
    · rw [Finset.union_sdiff_of_subset rb]
      exact fun e h hx => cover _ hx _ (hE e h) (.inr h)
  · rintro ⟨R, C, -, -, hc, ho, hs, he⟩ ⟨P, hp, hd⟩
    have hit (j) : ∃ v ∈ P j, v ∈ C := by
      obtain ⟨s, h, t, ht, ha, hb, _, hl⟩ := hp j
      by_contra! miss
      have mem : ∀ v ∈ P j, v ∈ R := by
        have hrc : ∀ v ∈ P j, v ∈ R ∪ C := by
          have steps : (P j).IsChain (fun x y => x ∈ P j ∧ (x, y) ∈ E) :=
            hl.imp_of_mem_imp fun _ _ hx _ edge => ⟨hx, edge⟩
          refine steps.induction _ _ ?_ ?_
          · intro x y hxy hx
            exact he (x, y) hxy.2 ((Finset.mem_union.mp hx).resolve_right (miss x hxy.1))
          · intro hne
            rw [List.head?_eq_some_head hne, Option.some.injEq] at ha
            exact ha.symm ▸ hs h
        exact fun v hv => (Finset.mem_union.mp (hrc v hv)).resolve_right (miss v hv)
      exact ho t (mem t (List.mem_of_getLast? hb)) ht
    choose f hf hfc using hit
    have inj : Function.Injective f := by
      intro j k heq
      by_contra hne
      exact hd j k hne (hf j) (heq.symm ▸ hf k)
    have hle := Finset.card_le_card (show Finset.univ.image f ⊆ C from
      Finset.image_subset_iff.mpr fun j _ => hfc j)
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at hle
    exact hc.not_ge hle

/-! ### Acyclicity on the arc list -/

private def Ranked (E : Edges) (K : List ℕ) : Prop :=
  E.length = K.length ∧ ∀ p ∈ E.zip K, ∀ q ∈ E.zip K, p.1.2 = q.1.1 → p.2 < q.2

private theorem Ranked.acyclic {E : Edges} {K : List ℕ} (h : Ranked E K) :
    ∀ v, ¬ TransGen (fun x y => (x, y) ∈ E) v v := by
  have label (x y : ℕ) (he : (x, y) ∈ E) : ∃ i, ((x, y), i) ∈ E.zip K := by
    rw [← List.map_fst_zip h.1.le, List.mem_map] at he
    obtain ⟨⟨_, i⟩, hi, rfl⟩ := he
    exact ⟨i, hi⟩
  have first {x y} (path : TransGen (fun u v => (u, v) ∈ E) x y) :
      ∃ p ∈ E.zip K, p.1.1 = x ∧ ∀ q ∈ E.zip K, y = q.1.1 → p.2 < q.2 := by
    induction path with
    | @single y he =>
      obtain ⟨i, hi⟩ := label x y he
      exact ⟨_, hi, rfl, h.2 _ hi⟩
    | @tail y z _ he ih =>
      obtain ⟨p, hp, hpx, hl⟩ := ih
      obtain ⟨i, hi⟩ := label y z he
      exact ⟨p, hp, hpx, fun q hq heq => (hl _ hi rfl).trans (h.2 _ hi q hq heq)⟩
  intro v cycle
  obtain ⟨p, hp, hv, hl⟩ := first cycle
  exact (hl p hp hv.symm).false

private theorem exists_ranked {E : Edges} {n : ℕ}
    (he : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (ac : ∀ v, ¬ TransGen (fun x y => (x, y) ∈ E) v v) :
    ∃ K, Ranked E K ∧ ∀ i ∈ K, i < n := by
  let G : Digraph (Fin n) := ⟨fun x y => (x.val, y.val) ∈ E⟩
  have dag : G.IsAcyclic := fun v path => ac v.val (path.lift Fin.val (fun _ _ h => h))
  obtain ⟨σ, hσ⟩ := dag.exists_isTopologicalOrder
  let k (x : ℕ) := if hx : x < n then (σ ⟨x, hx⟩).val else 0
  have hk (x : ℕ) (hx : x < n) : k x = (σ ⟨x, hx⟩).val := dite_eq_left hx
  refine ⟨E.map (fun e => k e.1), ⟨by simp, ?_⟩, ?_⟩
  · intro p hp q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hi' : i < E.length := by simpa using hi
    obtain ⟨hx, hy, -⟩ := he _ (List.getElem_mem hi')
    simp only [List.getElem_zip, List.getElem_map]
    intro hf
    rw [← hf, hk _ hx, hk _ hy]
    exact hσ (u := ⟨E[i].1, hx⟩) (v := ⟨E[i].2, hy⟩) (List.getElem_mem hi')
  · intro i hi
    obtain ⟨e, ha, rfl⟩ := List.mem_map.mp hi
    rw [hk _ (he e ha).1]
    simpa using (σ ⟨e.1, (he e ha).1⟩).isLt

/-! ### The certificate on decoded values -/

private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ

private def Pass (i : DefectiveSuperconcentratorInstance) (c : Cert) : Prop :=
  let (n, E, I, O) := i
  let (S, R, C, K, d, m) := c
  E.Nodup ∧ (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧ Ranked E K ∧
    I.Nodup ∧ O.Nodup ∧ (∀ v ∈ I, v < n) ∧ (∀ v ∈ O, v < n) ∧ (∀ v ∈ I, v ∉ O) ∧
    S.Nodup ∧ S.length = d ∧ O.length = d ∧ C.length = m ∧ m < S.length ∧
    (∀ v ∈ S, v ∈ I) ∧ (∀ v ∈ R, v ∉ O) ∧ (∀ v ∈ S, v ∈ R ∨ v ∈ C) ∧
    ∀ e ∈ E, e.1 ∈ R → e.2 ∈ R ∨ e.2 ∈ C

private theorem sound {i : DefectiveSuperconcentratorInstance} {c : Cert} (h : Pass i c) :
    WellFormed i ∧ DefectiveConcentratorFeasible i := by
  obtain ⟨n, E, I, O⟩ := i
  obtain ⟨S, R, C, K, d, m⟩ := c
  simp only [Pass] at h
  obtain ⟨hen, he, hk, hi, ho, hvi, hvo, hdis, hs, hsd, hod, hcm, hlt, hsi, hr, hsc, harc⟩ := h
  have hcard := List.toFinset_card_of_nodup hs
  have sub : S.toFinset ⊆ I.toFinset := fun x hx => List.mem_toFinset.mpr
    (hsi _ (List.mem_toFinset.mp hx))
  have hle := (Finset.card_le_card sub).trans I.toFinset_card_le
  refine ⟨⟨⟨hen, he⟩, hk.acyclic, hi, ho, hvi, hvo, fun _ => hdis _, ?_⟩, fun hroute => ?_⟩
  · change O.length ≤ I.length
    omega
  · let V := S.toFinset ∪ R.toFinset ∪ C.toFinset ∪ (E.map Prod.snd).toFinset
    have hV : S.toFinset ⊆ V := by simp [V]
    have head : ∀ e ∈ E, e.2 ∈ V := fun e ha => Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
    apply (not_routing_iff_cut (O := O) hV head hk.acyclic).mpr _
      (hroute _ sub (hcard.trans (hsd.trans hod.symm)))
    refine ⟨R.toFinset, C.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp [V, hv]
    · intro v hv
      simp [V, hv]
    · have := C.toFinset_card_le
      omega
    · simpa using hr
    · simpa [Finset.subset_iff] using hsc
    · simpa using harc

private def Short (i : DefectiveSuperconcentratorInstance) (c : Cert) : Prop :=
  let (n, E, I, _) := i
  let (S, R, C, K, _, _) := c
  R.length ≤ I.length + E.length ∧
    (∀ v ∈ S, v < n) ∧ (∀ v ∈ R, v < n) ∧ (∀ v ∈ C, v < n) ∧ (∀ v ∈ K, v < n)

private theorem complete {i : DefectiveSuperconcentratorInstance} (hw : WellFormed i)
    (hf : DefectiveConcentratorFeasible i) : ∃ c, Pass i c ∧ Short i c := by
  obtain ⟨n, E, I, O⟩ := i
  obtain ⟨⟨hen, he⟩, ac, hi, ho, hvi, hvo, hdis, -⟩ := hw
  simp only [DefectiveConcentratorFeasible, IsConcentrator, not_forall, exists_prop] at hf
  obtain ⟨S, hsi, hs, hn⟩ := hf
  obtain ⟨K, hk, hkn⟩ := exists_ranked he ac
  let V := (I ++ E.map Prod.snd).toFinset
  have hV : S ⊆ V := fun x hx => List.mem_toFinset.mpr
    (List.mem_append_left _ (List.mem_toFinset.mp (hsi hx)))
  have head : ∀ e ∈ E, e.2 ∈ V := fun e ha => List.mem_toFinset.mpr
    (List.mem_append_right _ (List.mem_map_of_mem ha))
  have bound : ∀ v ∈ V, v < n := by
    intro v hv
    rcases List.mem_append.mp (List.mem_toFinset.mp hv) with h | h
    · exact hvi _ h
    · obtain ⟨e, ha, rfl⟩ := List.mem_map.mp h
      exact (he _ ha).2.1
  obtain ⟨R, C, hr, hc, hlt, hro, hsc, harc⟩ := (not_routing_iff_cut hV head ac).mp hn
  refine ⟨(S.toList, R.toList, C.toList, K, O.length, C.card), ?_, ?_⟩
  · simp only [Pass, Finset.nodup_toList, Finset.length_toList, Finset.mem_toList]
    exact ⟨hen, he, hk, hi, ho, hvi, hvo, fun _ h => hdis h, trivial, hs, trivial, trivial, hlt,
      fun _ h => List.mem_toFinset.mp (hsi h), hro, fun _ h => Finset.mem_union.mp (hsc h),
      fun e h hx => Finset.mem_union.mp (harc e h hx)⟩
  · simp only [Short, Finset.length_toList, Finset.mem_toList]
    refine ⟨?_, fun _ h => bound _ (hV h), fun _ h => bound _ (hr h),
      fun _ h => bound _ (hc h), hkn⟩
    simpa using (Finset.card_le_card hr).trans (I ++ E.map Prod.snd).toFinset_card_le

/-! ### Raw verifier -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open BanksWinner (nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw)
open MinimumEquivalentDigraph (arcOk arcOkRaw arcOkRaw_eq polyArcOkRaw)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw fdBelowRaw fdBelowRaw_eq
  polyFdBelowRaw)

private abbrev Bits := List Bool

/-- Compare a stored arc head and rank with the tail and rank of the next candidate. -/
private def rankStep (p e k : Bits) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) ||
    decide (decodeNat (afterFrame p) < decodeNat k)

private def rankRow (table e k : Bits) : Bool :=
  all2 rankStep (delimit (afterFrame e) ++ k) (firstFrame table) (afterFrame table)

private theorem ranks_iff {a b : Bits} {E : Edges} {K : List ℕ}
    (ha : bitDecode a = some E) (hb : bitDecode b = some K) :
    all2 rankRow (delimit a ++ b) a b = true ↔ Ranked E K := by
  let step (x i : ℕ) (e : ℕ × ℕ) (k : ℕ) := !decide (x = e.1) || decide (i < k)
  let row (e : ℕ × ℕ) (i : ℕ) := decide (E.length = K.length) &&
    (E.zip K).all fun q => step e.2 i q.1 q.2
  have hr : ∀ d k e i, bitDecode d = some e → bitDecode k = some i →
      rankRow (delimit a ++ b) d k = row e i := by
    intro d k e i hd hk
    rw [rankRow, firstFrame_delimit, afterFrame_delimit]
    refine all2_decode (Q := step e.2 i) ha hb ?_
    intro f j u v hf hj
    simp only [rankStep, step, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj (decode_pair_fields hd).2, Option.some.inj (decode_pair_fields hf).1,
      Option.some.inj hk, Option.some.inj hj]
  rw [all2_decode (Q := row) ha hb hr]
  simp only [Ranked, row, step, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, or_iff_not_imp_left, not_not]
  exact and_congr_right fun hl => by simp [hl]

/-- `p` stores the reachable side and the cut. -/
private def covered (p v : Bits) : Bool :=
  natMemRaw (firstFrame p) v || natMemRaw (afterFrame p) v

private def stays (p e : Bits) : Bool :=
  !natMemRaw (firstFrame p) (firstFrame e) || covered p (afterFrame e)

private def avoids (o v : Bits) : Bool := !natMemRaw o v

private def graphCheck (n a io k : Bits) : Bool :=
  nodupRaw false a && allF arcOkRaw n a && all2 rankRow (delimit a ++ k) a k &&
    nodupRaw true (firstFrame io) && nodupRaw true (afterFrame io) && fdBelowRaw n io &&
    allF avoids (afterFrame io) (firstFrame io)

private def cutCheck (a i o s r c d m : Bits) : Bool :=
  nodupRaw true s && frameCountEq d s && frameCountEq d o && frameCountEq m c && frameLt m s &&
    allF natMemRaw i s && allF avoids o r && allF covered (delimit r ++ c) s &&
    allF stays (delimit r ++ c) a

private def check (x w : Bits) : Bool :=
  let a := firstFrame (afterFrame x)
  let io := afterFrame (afterFrame x)
  let w₁ := afterFrame w
  let w₂ := afterFrame w₁
  let w₃ := afterFrame w₂
  let dm := afterFrame w₃
  graphCheck (firstFrame x) a io (firstFrame w₃) &&
    cutCheck a (firstFrame io) (afterFrame io) (firstFrame w) (firstFrame w₁) (firstFrame w₂)
      (firstFrame dm) (afterFrame dm)

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := DefectiveSuperconcentratorInstance) z.1).isSome &&
    (bitDecode (α := Cert) z.2).isSome && check z.1 z.2

private theorem avoids_iff {x y : Bits} {X Y : List ℕ}
    (hx : bitDecode x = some X) (hy : bitDecode y = some Y) :
    allF avoids y x = true ↔ ∀ v ∈ X, v ∉ Y := by
  rw [allF_decode hx (Q := fun v => !Y.contains v)]
  · simp [List.all_eq_true]
  · intro b v hb
    rw [avoids, natMemRaw_eq hy, Option.some.inj hb]

private theorem graphCheck_iff {u a io k : Bits} {n : ℕ} {E : Edges} {I O K : List ℕ}
    (hu : bitDecode u = some n) (ha : bitDecode a = some E) (hio : bitDecode io = some (I, O))
    (hk : bitDecode k = some K) :
    graphCheck u a io k = true ↔
      E.Nodup ∧ (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧ Ranked E K ∧
      I.Nodup ∧ O.Nodup ∧ (∀ v ∈ I, v < n) ∧ (∀ v ∈ O, v < n) ∧ (∀ v ∈ I, v ∉ O) := by
  obtain ⟨hi, ho⟩ := decode_pair_fields hio
  have arcs : allF arcOkRaw u a = E.all (arcOk (decodeNat u)) :=
    allF_decode ha fun _ _ h => arcOkRaw_eq _ h
  simp only [graphCheck, nodupRaw_pair ha, nodupRaw_nat hi, nodupRaw_nat ho, arcs,
    fdBelowRaw_eq u hio, Bool.and_eq_true, ranks_iff ha hk, avoids_iff hi ho, List.all_eq_true,
    arcOk, Option.some.inj hu, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    and_assoc]

private theorem cutCheck_iff {a i o s r c d m : Bits} {E : Edges} {I O S R C : List ℕ}
    (ha : bitDecode a = some E) (hi : bitDecode i = some I) (ho : bitDecode o = some O)
    (hs : bitDecode s = some S) (hr : bitDecode r = some R) (hc : bitDecode c = some C) :
    cutCheck a i o s r c d m = true ↔
      S.Nodup ∧ S.length = decodeNat d ∧ O.length = decodeNat d ∧ C.length = decodeNat m ∧
      decodeNat m < S.length ∧ (∀ v ∈ S, v ∈ I) ∧ (∀ v ∈ R, v ∉ O) ∧
      (∀ v ∈ S, v ∈ R ∨ v ∈ C) ∧ ∀ e ∈ E, e.1 ∈ R → e.2 ∈ R ∨ e.2 ∈ C := by
  have sub : allF natMemRaw i s = S.all I.contains := by
    refine allF_decode hs fun b v hb => ?_
    rw [natMemRaw_eq hi, Option.some.inj hb]
  have start : allF covered (delimit r ++ c) s = S.all fun v => R.contains v || C.contains v := by
    refine allF_decode hs fun b v hb => ?_
    rw [covered, firstFrame_delimit, afterFrame_delimit, natMemRaw_eq hr, natMemRaw_eq hc,
      Option.some.inj hb]
  have edge : allF stays (delimit r ++ c) a = E.all fun e =>
      !R.contains e.1 || (R.contains e.2 || C.contains e.2) := by
    refine allF_decode ha fun b e hb => ?_
    obtain ⟨hx, hy⟩ := decode_pair_fields hb
    simp only [stays, covered, firstFrame_delimit, afterFrame_delimit, natMemRaw_eq hr,
      natMemRaw_eq hc, Option.some.inj hx, Option.some.inj hy]
  simp only [cutCheck, nodupRaw_nat hs, frameCountEq_decode hs, frameCountEq_decode ho,
    frameCountEq_decode hc, frameLt_decode hs, sub, start, edge, Bool.and_eq_true, avoids_iff hr ho,
    decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, or_iff_not_imp_left, not_not, and_assoc]

private theorem check_iff {x w : Bits} {i : DefectiveSuperconcentratorInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    check x w = true ↔ Pass i c := by
  obtain ⟨n, E, I, O⟩ := i
  obtain ⟨S, R, C, K, d, m⟩ := c
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hio⟩ := decode_pair_fields hx'
  obtain ⟨hi, ho⟩ := decode_pair_fields hio
  obtain ⟨hs, hw'⟩ := decode_pair_fields hw
  obtain ⟨hr, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hc, hw'''⟩ := decode_pair_fields hw''
  obtain ⟨hk, hdm⟩ := decode_pair_fields hw'''
  obtain ⟨hd, hm⟩ := decode_pair_fields hdm
  simp only [check, Bool.and_eq_true, graphCheck_iff hn he hio hk, cutCheck_iff he hi ho hs hr hc,
    Option.some.inj hd, Option.some.inj hm, Pass, and_assoc]

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyGraph {n a io k : Bits → Bits} (hn : IsPolyTime n) (ha : IsPolyTime a)
    (hio : IsPolyTime io) (hk : IsPolyTime k) :
    IsPolyTime fun s => graphCheck (n s) (a s) (io s) (k s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have step : IsPolyTime fun s => rankStep (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyNatEq (F.comp F) ((A.comp F).comp F)))
      (polyNatLt (F.comp A) (A.comp A))
  have row : IsPolyTime fun s => rankRow (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 step (polyPack ((A.comp F).comp A) (A.comp A)) (F.comp F) (F.comp A)
  have i := hio.comp F
  have o := hio.comp A
  have h₁ := combine Bool.and (polyNodupRaw false ha) (polyAllF polyArcOkRaw hn ha)
  have h₂ := combine Bool.and h₁ (polyAll2 row (polyPack ha hk) ha hk)
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyNodupRaw true i)) (polyNodupRaw true o)
  exact combine Bool.and (combine Bool.and h₃ (polyFdBelowRaw hn hio))
    (polyAllF (P := avoids) (polyNotB (polyNatMemRaw F A)) o i)

private theorem polyCut {a i o s r c d m : Bits → Bits}
    (ha : IsPolyTime a) (hi : IsPolyTime i) (ho : IsPolyTime o) (hs : IsPolyTime s)
    (hr : IsPolyTime r) (hc : IsPolyTime c) (hd : IsPolyTime d) (hm : IsPolyTime m) :
    IsPolyTime fun z => cutCheck (a z) (i z) (o z) (s z) (r z) (c z) (d z) (m z) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have cov {v : Bits → Bits} (hv : IsPolyTime v) :
      IsPolyTime fun z => covered (firstFrame z) (v z) :=
    combine Bool.or (polyNatMemRaw (F.comp F) hv) (polyNatMemRaw (F.comp A) hv)
  have edge : IsPolyTime fun z => stays (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (polyNatMemRaw (F.comp F) (A.comp F))) (cov (A.comp A))
  have h₁ := combine Bool.and (polyNodupRaw true hs) (polyFrameCountEq hd hs)
  have h₂ := combine Bool.and (combine Bool.and h₁ (polyFrameCountEq hd ho))
    (polyFrameCountEq hm hc)
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyFrameLt hm hs))
    (polyAllF (polyNatMemRaw F A) hi hs)
  have h₄ := combine Bool.and h₃ (polyAllF (P := avoids) (polyNotB (polyNatMemRaw F A)) ho hr)
  exact combine Bool.and (combine Bool.and h₄ (polyAllF (cov A) (polyPack hr hc) hs))
    (polyAllF edge (polyPack hr hc) ha)

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := F.comp hu
  have w := A.comp hu
  have a := (x.comp A).comp F
  have io := (x.comp A).comp A
  have w₁ := w.comp A
  have w₂ := w₁.comp A
  have w₃ := w₂.comp A
  have dm := w₃.comp A
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have inst : PolyDecodable DefectiveSuperconcentratorInstance :=
    polyDecodable_prod n (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n n))
      (polyDecodable_prod l l))
  have cert : PolyDecodable Cert := polyDecodable_prod l (polyDecodable_prod l
    (polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod n n))))
  have graph := polyGraph (x.comp F) a io (w₃.comp F)
  have cut := polyCut a (io.comp F) (io.comp A) (w.comp F) (w₁.comp F) (w₂.comp F)
    (dm.comp F) (dm.comp A)
  have h := combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) (combine Bool.and graph cut)
  refine polyFromRaw h fun ⟨u, v⟩ => ?_
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify, check]

/-! ### Polynomial size on yes-instances -/

private theorem size_bound {x : Bits} {i : DefectiveSuperconcentratorInstance} {c : Cert}
    (hx : bitDecode x = some i) (hp : Pass i c) (hb : Short i c) :
    (bitEncode c).length ≤ 32 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, I, O⟩ := i
  obtain ⟨S, R, C, K, d, m⟩ := c
  simp only [Pass, Short] at hp hb
  obtain ⟨-, -, hk, -, -, -, -, -, -, hs, ho, hc, hlt, -⟩ := hp
  obtain ⟨hr, hsn, hrn, hcn, hkn⟩ := hb
  have he := decoded_middle_list_length_le hx
  have hio := (decode_pair_fields (decode_pair_fields hx).2).2
  have hrest := (length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x)
  have hi := (decoded_fst_list_length_le hio).trans hrest
  have hd := (decoded_snd_list_length_le hio).trans hrest
  have hn : n.size ≤ x.length := by
    obtain ⟨p, t, rfl, hn, -⟩ := decoded_pair_parts hx
    rw [← Option.some.inj hn, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append,
      length_delimit]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    omega
  have hlen := hk.1
  have bound (L : List ℕ) (h : ∀ v ∈ L, v < n) (hl : L.length ≤ 2 * x.length) :
      (bitEncode L).length ≤ 2 * x.length * (2 * x.length + 1) :=
    (list_nat_encode_length_le L x.length fun v hv =>
      (Nat.size_le_size (h v hv).le).trans hn).trans (Nat.mul_le_mul_right _ hl)
  have bs := bound S hsn (by omega)
  have br := bound R hrn (by omega)
  have bc := bound C hcn (by omega)
  have bk := bound K hkn (by omega)
  have bd : d.size ≤ x.length := Nat.size_le.mpr (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  have bm : m.size ≤ x.length := Nat.size_le.mpr (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  change (delimit (bitEncode S) ++ (delimit (bitEncode R) ++ (delimit (bitEncode C) ++
    (delimit (bitEncode K) ++ (delimit (bitEncode d) ++ bitEncode m))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith only [bs, br, bc, bk, bd, bm]

/-- **DEFECTIVE CONCENTRATOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem defectiveConcentrator_mem_NP :
    defectiveConcentratorDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DefectiveSuperconcentratorInstance) x with
  | none => simp [defectiveConcentratorDec, hx, verify]
  | some i =>
    simp only [defectiveConcentratorDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hp, hb⟩ := complete hw hf
      refine ⟨bitEncode c, by simpa using size_bound hx hp hb, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (check_iff hx (bitDecode_bitEncode c)).mpr hp
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at h
        exact sound ((check_iff hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.DefectiveConcentrator
