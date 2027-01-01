/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DefectiveConcentratorDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.List.Chain
import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# DEFECTIVE CONCENTRATOR belongs to NP

Hall's theorem gives a short obstruction to routing an input set `S`. A non-output vertex may
reserve itself (if unused) or its successor on a path; vertices of `S` cannot be reserved. If
there is no matching, a deficient set of vertices `R` and its boundary, including the inputs
outside `R`, certify the failure. Only inputs and arc heads need appear in either set.

The verifier is a Boolean program on the decoded instance and certificate. It checks the boundary
one arc at a time. It also checks acyclicity from ranks stored along the arcs: the rank of a vertex
is the entry at the first arc leaving it, or `0` if there is none, and every arc must lower the
rank. Neither check enumerates the vertices below the binary vertex count.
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

/-- The rank of `x` in a list `K` of ranks stored along the arcs of `E`: the entry of `K` at the
position of the first arc leaving `x`, or `0` if there is no such entry. -/
private def rank (E : Edges) (K : List ℕ) (x : ℕ) : ℕ := K.getD ((E.map Prod.fst).idxOf x) 0

private theorem acyclic_of_rank {E : Edges} {K : List ℕ}
    (h : ∀ e ∈ E, rank E K e.2 < rank E K e.1) (v : ℕ) :
    ¬ TransGen (fun x y => (x, y) ∈ E) v v := fun cycle => by
  have := cycle.lift (p := (· > ·)) (rank E K) fun _ _ he => h _ he
  rw [Function.onFun, Relation.transGen_eq_self] at this
  exact lt_irrefl _ this

private theorem exists_rank {E : Edges} {n : ℕ}
    (he : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (ac : ∀ v, ¬ TransGen (fun x y => (x, y) ∈ E) v v) :
    ∃ K : List ℕ, K.length = E.length ∧ (∀ i ∈ K, i ≤ n) ∧
      ∀ e ∈ E, rank E K e.2 < rank E K e.1 := by
  let G : Digraph (Fin n) := ⟨fun x y => (x.val, y.val) ∈ E⟩
  have dag : G.IsAcyclic := fun v path => ac v.val (path.lift Fin.val (fun _ _ h => h))
  obtain ⟨σ, hσ⟩ := dag.exists_isTopologicalOrder
  let k (x : ℕ) := if hx : x < n then n - (σ ⟨x, hx⟩).val else 0
  have hk (x : ℕ) (hx : x < n) : k x = n - (σ ⟨x, hx⟩).val := dite_eq_left hx
  have tail (x : ℕ) (hx : x ∈ E.map Prod.fst) : rank E (E.map fun e => k e.1) x = k x := by
    have hi := List.idxOf_lt_length_of_mem hx
    rw [rank, show (E.map fun e => k e.1) = (E.map Prod.fst).map k by simp,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf]
  refine ⟨E.map fun e => k e.1, List.length_map _, ?_, fun e h => ?_⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro e h
    rw [hk _ (he e h).1]
    exact Nat.sub_le _ _
  · obtain ⟨hx, hy, -⟩ := he e h
    have hn : (σ ⟨e.1, hx⟩).val < n := by simpa using (σ ⟨e.1, hx⟩).isLt
    rw [tail _ (List.mem_map_of_mem h), hk _ hx]
    by_cases ht : e.2 ∈ E.map Prod.fst
    · have := Fin.lt_def.mp (hσ (u := ⟨e.1, hx⟩) (v := ⟨e.2, hy⟩) h)
      rw [tail _ ht, hk _ hy]
      omega
    · simp [rank, List.idxOf_of_notMem ht, hn]

/-! ### The certificate check -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ

/-- The test of a certificate `(S, R, C, K)` for the instance `(n, E, I, O)`: the lists `E`, `I`,
`O` and `S` have no repeated entry; every arc joins two different vertices below `n`, lowers the
rank given by `K` and, if it leaves `R`, ends in `R` or `C`; the entries of `I` and `O` are below
`n`, and no entry of `I` is in `O`; `S` has as many entries as `O` and more than `C`, each of them
in `I` and in `R` or `C`; and no entry of `R` is in `O`. -/
private def check (z : DefectiveSuperconcentratorInstance × Cert) : Bool :=
  let n := z.1.1; let E := z.1.2.1; let I := z.1.2.2.1; let O := z.1.2.2.2
  let S := z.2.1; let R := z.2.2.1; let C := z.2.2.2.1; let K := z.2.2.2.2
  decide (E.dedup = E) && decide (I.dedup = I) && decide (O.dedup = O) && decide (S.dedup = S) &&
    E.all (fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
      decide (rank E K e.2 < rank E K e.1) &&
      (!decide (e.1 ∈ R) || decide (e.2 ∈ R) || decide (e.2 ∈ C))) &&
    I.all (fun v => decide (v < n) && !decide (v ∈ O)) && O.all (fun v => decide (v < n)) &&
    decide (S.length = O.length) && decide (C.length < S.length) &&
    S.all (fun v => decide (v ∈ I) && (decide (v ∈ R) || decide (v ∈ C))) &&
    R.all fun v => !decide (v ∈ O)

private theorem polyRaw_check : PolyRaw check := by
  unfold check rank
  fun_prop

private theorem sound {i : DefectiveSuperconcentratorInstance} {c : Cert}
    (h : check (i, c) = true) : WellFormed i ∧ DefectiveConcentratorFeasible i := by
  obtain ⟨n, E, I, O⟩ := i
  obtain ⟨S, R, C, K⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, and_assoc, or_assoc] at h
  obtain ⟨hen, hi, ho, hs, he, hvi, hvo, hsd, hlt, hsi, hr⟩ := h
  have ac := acyclic_of_rank fun e h => (he e h).2.2.2.1
  have hcard := List.toFinset_card_of_nodup hs
  have sub : S.toFinset ⊆ I.toFinset := fun x hx => List.mem_toFinset.mpr
    (hsi _ (List.mem_toFinset.mp hx)).1
  have hle := (Finset.card_le_card sub).trans I.toFinset_card_le
  refine ⟨⟨⟨hen, fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1⟩⟩, ac, hi, ho,
    fun v h => (hvi v h).1, hvo, fun v h => (hvi v h).2, ?_⟩, fun hroute => ?_⟩
  · change O.length ≤ I.length
    omega
  · let V := S.toFinset ∪ R.toFinset ∪ C.toFinset ∪ (E.map Prod.snd).toFinset
    have hV : S.toFinset ⊆ V := by simp [V]
    have head : ∀ e ∈ E, e.2 ∈ V := fun e ha => Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
    apply (not_routing_iff_cut (O := O) hV head ac).mpr _ (hroute _ sub (hcard.trans hsd))
    refine ⟨R.toFinset, C.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp [V, hv]
    · intro v hv
      simp [V, hv]
    · have := C.toFinset_card_le
      omega
    · simpa using hr
    · simpa [Finset.subset_iff] using fun v h => (hsi v h).2
    · simpa [imp_iff_not_or] using fun e h => (he e h).2.2.2.2

private theorem complete {i : DefectiveSuperconcentratorInstance}
    (hi : WellFormed i ∧ DefectiveConcentratorFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧
      (bitEncode c).length ≤ 7 * (bitEncode i).length ^ 2 + 3 := by
  obtain ⟨n, E, I, O⟩ := i
  obtain ⟨⟨⟨hen, he⟩, ac, hi, ho, hvi, hvo, hdis, -⟩, hf⟩ := hi
  simp only [DefectiveConcentratorFeasible, IsConcentrator, not_forall, exists_prop] at hf
  obtain ⟨S, hsi, hs, hn⟩ := hf
  obtain ⟨K, hkl, hkn, hk⟩ := exists_rank (E := E) he ac
  let V := (I ++ E.map Prod.snd).toFinset
  have hV : S ⊆ V := fun x hx => List.mem_toFinset.mpr
    (List.mem_append_left _ (List.mem_toFinset.mp (hsi hx)))
  have head : ∀ e ∈ E, e.2 ∈ V := fun e ha => List.mem_toFinset.mpr
    (List.mem_append_right _ (List.mem_map_of_mem ha))
  have below : ∀ v ∈ V, v ≤ n := by
    intro v hv
    rcases List.mem_append.mp (List.mem_toFinset.mp hv) with h | h
    · exact (hvi _ h).le
    · obtain ⟨e, ha, rfl⟩ := List.mem_map.mp h
      exact (he _ ha).2.1.le
  obtain ⟨R, C, hr, hc, hlt, hro, hsc, harc⟩ := (not_routing_iff_cut hV head ac).mp hn
  refine ⟨(S.toList, R.toList, C.toList, K), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, and_assoc, or_assoc,
      Finset.nodup_toList, Finset.length_toList, Finset.mem_toList]
    exact ⟨hen, hi, ho, trivial, fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2, hk e h,
      imp_iff_not_or.mp fun hx => Finset.mem_union.mp (harc e h hx)⟩, fun v h => ⟨hvi v h, hdis h⟩,
      hvo, hs, hlt, fun v h => ⟨List.mem_toFinset.mp (hsi h), Finset.mem_union.mp (hsc h)⟩, hro⟩
  · have hL : 2 * n.size + 1 + E.length + I.length + O.length ≤
        (bitEncode ((n, E, I, O) : DefectiveSuperconcentratorInstance)).length := by
      have h₁ := PolyRaw.length_le_encode_list E
      have h₂ := PolyRaw.length_le_encode_list I
      have h₃ := PolyRaw.length_le_encode_list O
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hrl : R.card ≤ I.length + E.length := by
      simpa using (Finset.card_le_card hr).trans (I ++ E.map Prod.snd).toFinset_card_le
    generalize (bitEncode ((n, E, I, O) : DefectiveSuperconcentratorInstance)).length = L at hL ⊢
    have bound (l : List ℕ) (h : ∀ v ∈ l, v ≤ n) (hl : l.length ≤ L) :
        (bitEncode l).length ≤ L ^ 2 :=
      (PolyRaw.length_encode_list_le l n.size fun v hv =>
        (BinaryNatEncoding.length_bitEncode v).trans_le (Nat.size_le_size (h v hv))).trans
        ((Nat.mul_le_mul hl (by omega)).trans_eq (sq L).symm)
    have bs := bound S.toList (fun v h => below v (hV (Finset.mem_toList.mp h))) (by simp; omega)
    have br := bound R.toList (fun v h => below v (hr (Finset.mem_toList.mp h))) (by simp; omega)
    have bc := bound C.toList (fun v h => below v (hc (Finset.mem_toList.mp h))) (by simp; omega)
    have bk := bound K hkn (by omega)
    simp only [PolyRaw.length_encode_prod]
    omega

/-- **DEFECTIVE CONCENTRATOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem defectiveConcentrator_mem_NP :
    defectiveConcentratorDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn))
      (polyCanonical_prod cl cl)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
      (polyDecodable_prod dl dl)))
    (polyCanonical_prod cl (polyCanonical_prod cl (polyCanonical_prod cl cl)))
    (polyDecodable_prod dl (polyDecodable_prod dl (polyDecodable_prod dl dl)))
    (P := fun i => WellFormed i ∧ DefectiveConcentratorFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (Polynomial.C 7 * Polynomial.X ^ 2 + Polynomial.C 3)
    fun i hi => by simpa using complete hi
  unfold defectiveConcentratorDec
  cases bitDecode (α := DefectiveSuperconcentratorInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.DefectiveConcentrator
