/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.Connectivity

/-!
# MINIMUM K-CONNECTED SUBGRAPH belongs to NP for fixed K ≥ 2

A certificate for an instance `(n, E, B)` is a list `T` of selected edges. The verifier checks
that the instance is well-formed, that `n ≤ |E| + 1`, and that `T` lists at most `B` input edges.
For every list of `K - 1` deleted vertices it then searches breadth-first from each surviving
vertex and requires that one of these searches reaches all survivors. Lists of length `K - 1` also
cover smaller sets of deleted vertices, since repeated entries and entries that are at least `n`
delete nothing more. The searches run over the numbers up to `|E|`, never up to a binary input
number, and for fixed `K` the number of lists of deleted vertices is polynomial in `|E|`.

For completeness, connectivity with no deletions bounds `n` by the edge budget plus one. The
certificate that `complete` builds is a sublist of the input edges, so its encoding is no longer
than that of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_sublist)
open MinimumKConnectedSubgraph (WellFormed MinimumKConnectedSubgraphFeasible)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-- Lists of ordered pairs of natural numbers used for input edges and selected edges. -/
public abbrev Pairs := List (ℕ × ℕ)

/-! ### Edge lists and spanning subgraphs -/

private theorem edge_bound (n : ℕ) (T : Pairs) : (edgeGraph n T).edgeSet.ncard ≤ T.length := by
  let U := T.toFinset.image fun e => s(e.1, e.2)
  have hu : U.card ≤ T.length := Finset.card_image_le.trans T.toFinset_card_le
  rw [← Set.ncard_coe_finset] at hu
  refine (Set.ncard_le_ncard_of_injOn (Sym2.map Fin.val) ?_
    (Sym2.map.injective Fin.val_injective).injOn).trans hu
  rintro ⟨u, v⟩ ⟨-, h | h⟩
  · exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr h, rfl⟩
  · exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

/-- Let the pairs in `E` be distinct and let the reverse of no pair in `E` be in `E`. If `H` is a
subgraph of the graph of `E` on `n` vertices, then the graph of some sublist of `E` with at most as
many pairs as `H` has edges contains `H`. -/
private theorem select_edges {n : ℕ} {E : Pairs} {H : SimpleGraph (Fin n)} (hE : E.Nodup)
    (hs : ∀ e ∈ E, (e.2, e.1) ∉ E) (h : H ≤ edgeGraph n E) :
    ∃ T : Pairs, T.Sublist E ∧ T.length ≤ H.edgeSet.ncard ∧ H ≤ edgeGraph n T := by
  classical
  refine ⟨E.filter fun e => decide (∃ u v : Fin n, H.Adj u v ∧ e = (u.val, v.val)),
    List.filter_sublist, ?_, fun u v huv => ?_⟩
  · rw [← List.toFinset_card_of_nodup (hE.filter _), ← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard_of_injOn (t := Sym2.map Fin.val '' H.edgeSet)
      (fun e => s(e.1, e.2)) ?_ ?_).trans Set.ncard_image_le
    · intro e he
      obtain ⟨-, u, v, huv, rfl⟩ := by simpa using he
      exact ⟨s(u, v), huv, rfl⟩
    · intro e he f hf hef
      simp only [List.coe_toFinset, List.mem_filter, Set.mem_ofPred_eq] at he hf
      rcases Sym2.eq_iff.mp hef with h | h
      · exact Prod.ext h.1 h.2
      · exact (hs e he.1 ((show (e.2, e.1) = f from Prod.ext h.2 h.1) ▸ hf.1)).elim
  · exact ⟨huv.ne, (h huv).2.imp
      (fun he => List.mem_filter.mpr ⟨he, decide_eq_true ⟨u, v, huv, rfl⟩⟩)
      fun he => List.mem_filter.mpr ⟨he, decide_eq_true ⟨v, u, huv.symm, rfl⟩⟩⟩

/-! ### Searching for a connecting root after deletions -/

/-- One round of breadth-first search on the vertices in `A`: those in `s` and those that a pair in
`T`, in either direction, joins to a vertex in `s`. -/
private def grow (A : List ℕ) (T : Pairs) (s : List ℕ) : List ℕ :=
  A.filter fun v => decide (v ∈ s) || s.any fun u => decide ((u, v) ∈ T) || decide ((v, u) ∈ T)

/-- Some vertex in `A` reaches every vertex in `A` within `k` rounds of `grow`. -/
private def joined (k : ℕ) (A : List ℕ) (T : Pairs) : Bool :=
  A.any fun r => A.all fun v => decide (v ∈ (grow A T)^[k] [r])

/-- If `n ≤ k + 1` and the entries of `A` are the numbers below `n` outside `D`, then `joined k A T`
decides whether the graph of `T` on `n` vertices is connected after the deletion of `D`. -/
private theorem joined_iff {n k : ℕ} {T : Pairs} {A D : List ℕ} (hn : n ≤ k + 1)
    (hA : ∀ a, a ∈ A ↔ a < n ∧ a ∉ D) :
    joined k A T = true ↔ ((edgeGraph n T).induce {v : Fin n | v.val ∉ D}).Connected := by
  classical
  let U := {v : Fin n | v.val ∉ D}
  let G := (edgeGraph n T).induce U
  have step (r : U) (j a : ℕ) :
      a ∈ (grow A T)^[j] [r.val.val] ↔ ∃ v ∈ G.bfsStep^[j] {r}, v.val.val = a := by
    induction j generalizing a with
    | zero => simp [eq_comm]
    | succ j ih =>
      simp only [Function.iterate_succ_apply', grow, List.mem_filter, hA, Bool.or_eq_true,
        List.any_eq_true, decide_eq_true_eq, ih, SimpleGraph.mem_bfsStep]
      constructor
      · rintro ⟨⟨ha, hD⟩, ⟨v, hv, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, he⟩⟩
        · exact ⟨v, .inl hv, rfl⟩
        · by_cases h : w.val.val = a
          · exact ⟨w, .inl hw, h⟩
          · exact ⟨⟨⟨a, ha⟩, hD⟩, .inr ⟨w, hw, fun e => h (congrArg Fin.val e), he⟩, rfl⟩
      · rintro ⟨v, hv | ⟨w, hw, he⟩, rfl⟩
        · exact ⟨⟨v.val.isLt, v.property⟩, .inl ⟨v, hv, rfl⟩⟩
        · exact ⟨⟨v.val.isLt, v.property⟩, .inr ⟨_, ⟨w, hw, rfl⟩, he.2⟩⟩
  have reach (r v : U) : v.val.val ∈ (grow A T)^[k] [r.val.val] ↔ G.Reachable r v := by
    have hc : Fintype.card U ≤ n := by simpa using Fintype.card_subtype_le (· ∈ U)
    rw [step]
    constructor
    · rintro ⟨w, hw, h⟩
      exact Subtype.ext (Fin.ext h) ▸ G.reachable_of_mem_iterate_bfsStep hw
    · exact fun h => h.elim_path fun p => ⟨v, G.iterate_bfsStep_subset_of_le
        (by have := p.2.length_lt; omega) (G.mem_iterate_bfsStep_of_walk p.1), rfl⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  simp only [joined, List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨⟨⟨r, ((hA r).mp hr).1⟩, ((hA r).mp hr).2⟩, fun v =>
      (reach _ v).mp (h v.val.val ((hA _).mpr ⟨v.val.isLt, v.property⟩))⟩
  · rintro ⟨r, h⟩
    exact ⟨r.val.val, (hA _).mpr ⟨r.val.isLt, r.property⟩, fun v hv =>
      (reach r ⟨⟨v, ((hA v).mp hv).1⟩, ((hA v).mp hv).2⟩).mpr (h _)⟩

/-! ### The verifier on decoded values -/

open Classical in
/-- The check of a list `T` of selected edges for the instance `(n, E, B)`; `check_iff` says when it
accepts. A list `D` of `K - 1` numbers, each equal to `n` or at most `|E|`, names the deleted
vertices, and its entries that are at least `n` delete nothing. -/
private noncomputable def check (K : ℕ) (z : MinimumKConnectedSubgraphFixedKInstance × Pairs) :
    Bool :=
  let V := z.1.2.1.length :: List.range z.1.2.1.length
  decide (WellFormed (withK K z.1)) && decide (z.1.1 ≤ z.1.2.1.length + 1) &&
    decide (z.2.length ≤ z.1.2.2) && z.2.all (fun e => decide (e ∈ z.1.2.1)) &&
    (List.replicate (K - 1) (z.1.1 :: V)).sections.all fun D =>
      joined z.1.2.1.length (V.filter fun v => decide (v < z.1.1) && !decide (v ∈ D)) z.2

private theorem mem_sections_replicate {V D : List ℕ} {k : ℕ} :
    D ∈ (List.replicate k V).sections ↔ D.length = k ∧ D ⊆ V := by
  induction k generalizing D with
  | zero => cases D <;> simp
  | succ k ih => cases D <;> simp [List.replicate_succ, ih, and_assoc, and_comm (a := _ ∈ V)]

/-- For `0 < K`, the check accepts `T` exactly when the instance `(n, E, K, B)` is well-formed,
`n ≤ |E| + 1`, and `T` is a list of at most `B` pairs in `E` whose graph on `n` vertices stays
connected after the deletion of any set of fewer than `K` vertices. -/
private theorem check_iff {K n B : ℕ} {E T : Pairs} (hK : 0 < K) :
    check K ((n, E, B), T) = true ↔ WellFormed (withK K (n, E, B)) ∧ n ≤ E.length + 1 ∧
      T.length ≤ B ∧ T ⊆ E ∧ ∀ S : Finset (Fin n), S.card < K →
        ((edgeGraph n T).induce (S : Set (Fin n))ᶜ).Connected := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hn => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  have key (D : List ℕ) := joined_iff (T := T) (D := D) hn fun a => show
    a ∈ (E.length :: List.range E.length).filter (fun v => decide (v < n) && !decide (v ∈ D)) ↔ _ by
      simp; omega
  simp only [key, mem_sections_replicate]
  constructor
  · intro h S hS
    have hS' : (S : Set (Fin n))ᶜ =
        {v | v.val ∉ S.toList.map Fin.val ++ List.replicate (K - 1 - S.card) n} := by
      ext v
      simp [Fin.val_inj, v.isLt.ne]
    rw [hS']
    refine h _ ⟨by simp; omega, fun a ha => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at ha
    simp only [List.mem_cons, List.mem_range]
    rcases ha with ⟨v, -, rfl⟩ | ⟨-, rfl⟩ <;> omega
  · rintro h D ⟨hl, -⟩
    let S := Finset.univ.filter fun v : Fin n => v.val ∈ D
    have hS : S.card ≤ D.length := (Finset.card_le_card_of_injOn (t := D.toFinset) Fin.val
      (fun v hv => by simpa [S] using hv) Fin.val_injective.injOn).trans D.toFinset_card_le
    have hS' : {v : Fin n | v.val ∉ D} = (S : Set (Fin n))ᶜ := by
      ext v
      simp [S]
    rw [hS']
    exact h S (by omega)

/-- For `2 ≤ K`, if the instance `(n, E, K, B)` is well-formed and feasible, then the check accepts
some sublist of `E`. -/
private theorem complete {K n B : ℕ} {E : Pairs} (hK : 2 ≤ K)
    (hw : WellFormed (withK K (n, E, B)))
    (hf : MinimumKConnectedSubgraphFeasible (withK K (n, E, B))) :
    ∃ T : Pairs, check K ((n, E, B), T) = true ∧ T.Sublist E := by
  obtain ⟨H, hsub, hsize, hc⟩ := hf
  change H.edgeSet.ncard ≤ B at hsize
  obtain ⟨T, ht, hl, hle⟩ := select_edges hw.1.1 (fun e he => (hw.1.2 e he).2.2.2) hsub
  have hconn : H.Connected := by
    apply H.induceUnivIso.connected_iff.mp
    have he := hc ∅ (show 0 < K by omega)
    rwa [Finset.coe_empty, Set.compl_empty] at he
  have hn := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, Nat.card_coe_set_eq] at hn
  have hBE : B ≤ E.length := hw.2.2.2.2
  exact ⟨T, (check_iff (by omega)).mpr ⟨hw, hn.trans (by omega), hl.trans hsize, ht.subset,
    fun S hS => (hc S hS).mono fun _ _ ha => hle ha⟩, ht⟩

section PolyTime

variable {α : Type} [BitstringEncoding α]

attribute [local fun_prop] PolyRaw.le

/-- If `E`, `T`, `A` and `r` are raw polynomial-time, then so is the search from `r a` on the
vertices in `A a` along the pairs in `T a` for as many rounds as `E a` has entries. -/
@[local fun_prop]
private theorem polySearch {E T : α → Pairs} {A : α → List ℕ} {r : α → ℕ} (hE : PolyRaw E)
    (hT : PolyRaw T) (hA : PolyRaw A) (hr : PolyRaw r) :
    PolyRaw fun a => (grow (A a) (T a))^[(E a).length] [r a] := by
  obtain ⟨p, hp⟩ := hA.length_bound
  have hs : PolyRaw fun a => [r a] := by fun_prop
  obtain ⟨q, hq⟩ := hs.length_bound
  refine PolyRaw.iterate_ctx (g := fun a => grow (A a) (T a)) hs hE
    (by unfold grow; fun_prop) (p + q) fun a t _ => ?_
  rw [Polynomial.eval_add]
  cases t with
  | zero => exact (hq a).trans (Nat.le_add_left _ _)
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact ((length_bitEncode_sublist List.filter_sublist).trans (hp a)).trans
      (Nat.le_add_right _ _)

/-- For fixed `k`, if `V` is raw polynomial-time, then so is the map sending `a` to all lists of `k`
entries of `V a`. -/
@[local fun_prop]
private theorem polySections (k : ℕ) {V : α → List ℕ} (hV : PolyRaw V) :
    PolyRaw fun a => (List.replicate k (V a)).sections := by
  induction k with
  | zero => exact PolyRaw.const _
  | succ k ih => simp only [List.replicate_succ, List.sections]; fun_prop

private theorem polyCheck (K : ℕ) : PolyRaw (check K) := by
  unfold check joined
  simp only [WellFormed, withK, ← List.dedup_eq_self, ↓List.decide_forall_mem, Bool.decide_and,
    ne_eq, decide_not]
  fun_prop

end PolyTime

/-! ### Compiling bounded predicates to checks on raw frames

`Field` and `Test` carry polynomial-time implementations that must work on *every* encoding
of the input value. In particular, the variable bound by a list quantifier is the frame as
read, not a re-encoding. A verifier built from them must separately check that its inputs decode.
-/

/-- A bit string represented by a list of Booleans. -/
public abbrev Bits := List Bool

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

/-- For types with bit-string encodings, `Field f` means that a polynomial-time function on
bit strings maps every string decoding to `a` to a string decoding to `f a`. -/
public def Field (f : A → B) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s a, bitDecode s = some a → bitDecode (F s) = some (f a)

/-- For a type with a bit-string encoding, `Test p` means that a polynomial-time Boolean test
on bit strings accepts each string decoding to `a` exactly when `p a` holds. Its behaviour on
undecodable strings is unrestricted. -/
public def Test (p : A → Prop) : Prop :=
  ∃ P : Bits → Bool, IsPolyTime P ∧ ∀ s a, bitDecode s = some a → (P s = true ↔ p a)

/-- The identity on any type with a bit-string encoding is a field. -/
public theorem fieldId : Field (fun a : A => a) := ⟨_, polyId, fun _ _ h => h⟩

/-- For types with bit-string encodings and any fixed output `b`, the function with constant
value `b` is a field. -/
public theorem fieldConst (b : B) : Field (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

/-- The first projection of a pair-valued field is a field. -/
public theorem Field.fst {f : A → B × C} (h : Field f) : Field fun a => (f a).1 := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨_, hF.comp polyFirstFrame, fun s a ha => (decode_pair_fields (hf s a ha)).1⟩

/-- The second projection of a pair-valued field is a field. -/
public theorem Field.snd {f : A → B × C} (h : Field f) : Field fun a => (f a).2 := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨_, hF.comp polyAfterFrame, fun s a ha => (decode_pair_fields (hf s a ha)).2⟩

private theorem Field.lift {f : A → B} (h : Field f) : Field fun a : A × C => f a.1 := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨_, polyFirstFrame.comp hF, fun _ _ ha => hf _ _ (decode_pair_fields ha).1⟩

public theorem rawPair {s t : Bits} {a : A} {b : B} (ha : bitDecode s = some a)
    (hb : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, ha, hb]

public theorem Field.pair {f : A → B} {g : A → C} (h : Field f) (k : Field g) :
    Field fun a => (f a, g a) := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  exact ⟨_, polyPack hF hG, fun _ _ ha => rawPair (hf _ _ ha) (hg _ _ ha)⟩

variable {p q : A → Prop}

/-- If two predicates on the same encoded type have polynomial-time tests on successful
decodes, so does their conjunction. -/
public theorem Test.and (h : Test p) (k : Test q) : Test fun a => p a ∧ q a := by
  obtain ⟨P, hP, hp⟩ := h
  obtain ⟨Q, hQ, hq⟩ := k
  exact ⟨_, combine Bool.and hP hQ, fun s a ha => by simp [hp s a ha, hq s a ha]⟩

/-- If two predicates on the same encoded type have polynomial-time tests on successful
decodes, so does their disjunction. -/
public theorem Test.or (h : Test p) (k : Test q) : Test fun a => p a ∨ q a := by
  obtain ⟨P, hP, hp⟩ := h
  obtain ⟨Q, hQ, hq⟩ := k
  exact ⟨_, combine Bool.or hP hQ, fun s a ha => by simp [hp s a ha, hq s a ha]⟩

/-- If a predicate has a polynomial-time test on successful decodes, so does its negation. -/
public theorem Test.not (h : Test p) : Test fun a => ¬p a := by
  obtain ⟨P, hP, hp⟩ := h
  exact ⟨_, polyNotB hP, fun s a ha => by simp [← hp s a ha]⟩

/-- Given a list-valued field `f` and a polynomial-time test for `r` on decoded pairs,
there is a polynomial-time test on decoded inputs `a` for `r (a, b)` holding for every `b` in
`f a`. -/
public theorem Field.all {f : A → List B} (h : Field f) {r : A × B → Prop} (k : Test r) :
    Test fun a => ∀ b ∈ f a, r (a, b) := by
  classical
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨P, hP, hp⟩ := k
  refine ⟨_, polyAllF (P := fun s t => P (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hP) polyId hF, fun s a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (r (a, b))) (hf s a ha) (fun t b hb =>
    Bool.eq_iff_iff.mpr ((hp _ _ (rawPair ha hb)).trans (by simp)))]
  simp

public theorem Field.any {f : A → List B} (h : Field f) {r : A × B → Prop} (k : Test r) :
    Test fun a => ∃ b ∈ f a, r (a, b) := by
  classical
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨P, hP, hp⟩ := k
  refine ⟨_, polyAnyF (P := fun s t => P (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hP) polyId hF, fun s a ha => ?_⟩
  rw [anyF_decode (Q := fun b => decide (r (a, b))) (hf s a ha) (fun t b hb =>
    Bool.eq_iff_iff.mpr ((hp _ _ (rawPair ha hb)).trans (by simp)))]
  simp

variable {m n : A → ℕ}

/-- Equality of two natural-number fields can be tested in polynomial time on decoded inputs. -/
public theorem Field.eq (h : Field m) (k : Field n) : Test fun a => m a = n a := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  exact ⟨_, polyNatEq hF hG, fun s a ha => by
    simp [Option.some.inj (hf s a ha), Option.some.inj (hg s a ha)]⟩

/-- For two natural-number fields, whether the first is strictly less than the second can be
tested in polynomial time on decoded inputs. -/
public theorem Field.lt (h : Field m) (k : Field n) : Test fun a => m a < n a := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  exact ⟨_, polyNatLt hF hG, fun s a ha => by
    simp [Option.some.inj (hf s a ha), Option.some.inj (hg s a ha)]⟩

public theorem Field.le (h : Field m) (k : Field n) : Test fun a => m a ≤ n a := by
  simpa only [not_lt] using (k.lt h).not

/-- For two natural-number fields and a field of lists of ordered pairs of natural numbers,
membership of the ordered pair of field values in the list can be tested in polynomial time on
decoded inputs. -/
public theorem Field.edge {l : A → Pairs} (h : Field m) (k : Field n) (hl : Field l) :
    Test fun a => (m a, n a) ∈ l a := by
  have hh := hl.any ((fieldId.snd.fst.eq h.lift).and (fieldId.snd.snd.eq k.lift))
  have he (e : ℕ × ℕ) (x y : ℕ) : (e.1 = x ∧ e.2 = y) ↔ e = (x, y) := by
    rw [Prod.ext_iff]
  simpa only [he, exists_eq_right] using hh

/-- Given a list-valued field and a natural-number field, equality of the list length and
the number can be tested in polynomial time on decoded inputs. -/
public theorem Field.count {l : A → List B} (h : Field l) (k : Field n) :
    Test fun a => (l a).length = n a := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  exact ⟨_, polyFrameCountEq hG hF, fun s a ha => by
    simp [frameCountEq_decode (hf s a ha), Option.some.inj (hg s a ha)]⟩

end

/-! ### Membership in NP -/

/-- **MINIMUM K-CONNECTED SUBGRAPH belongs to NP for every fixed `K ≥ 2`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumKConnectedSubgraphFixedK_mem_NP (K : ℕ) (hK : 2 ≤ K) :
    minimumKConnectedSubgraphFixedKDec K ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed (withK K i) ∧ MinimumKConnectedSubgraphFeasible (withK K i))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cp polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dp polyDecodable_nat)) cp dp
    (fun x => ?_) (polyCheck K) ?_ Polynomial.X ?_
  · cases h : bitDecode (α := MinimumKConnectedSubgraphFixedKInstance) x <;>
      simp [minimumKConnectedSubgraphFixedKDec, h]
  · rintro ⟨n, E, B⟩ T h
    obtain ⟨hw, -, hl, hs, hc⟩ := (check_iff (by omega)).mp h
    exact ⟨hw, edgeGraph n T, fun _ _ huv => ⟨huv.1, huv.2.imp (hs ·) (hs ·)⟩,
      (edge_bound n T).trans hl, hc⟩
  · rintro ⟨n, E, B⟩ ⟨hw, hf⟩
    obtain ⟨T, hT, hs⟩ := complete hK hw hf
    refine ⟨T, hT, (length_bitEncode_sublist hs).trans ?_⟩
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK
