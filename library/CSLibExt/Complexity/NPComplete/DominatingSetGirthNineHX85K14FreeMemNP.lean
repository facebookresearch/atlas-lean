/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# Sparse verification of DOMINATING SET with forbidden induced subgraphs

The vertex count is binary. Instead of listing the dominating set, list one edge from each
vertex **outside** it to a vertex inside it. Thus even exponentially many isolated vertices
cost nothing in the certificate. Likewise each vertex of each forbidden graph has a neighbour,
so only endpoints of input edges need be considered as its image.

We compose tests on decoded data, retaining a polynomial-time implementation on all raw strings
at every step. In particular, no re-encoding assumption is made about the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free

open DominatingSet BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

public abbrev Edge := ℕ × ℕ
public abbrev Edges := List Edge
public abbrev Bits := List Bool

/-! ## Tests on decoded inputs -/

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

@[expose] public def Reads (f : X → A) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → bitDecode (F s) = some (f x)

@[expose] public def Test (P : X → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → (F s = true ↔ P x)

public theorem readsId : Reads (fun x : X => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

public theorem readsConst (a : A) : Reads (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

public theorem Reads.fst {f : X → A × B} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨_, hp, he⟩ := h
  exact ⟨_, hp.comp polyFirstFrame, fun s x hs => (decode_pair_fields (he s x hs)).1⟩

public theorem Reads.snd {f : X → A × B} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨_, hp, he⟩ := h
  exact ⟨_, hp.comp polyAfterFrame, fun s x hs => (decode_pair_fields (he s x hs)).2⟩

public theorem Reads.weaken {f : X → A} (h : Reads f) : Reads (fun x : X × B => f x.1) := by
  obtain ⟨_, hp, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hp, fun _ _ hs => he _ _ (decode_pair_fields hs).1⟩

public theorem Reads.pair {f : X → A} {g : X → B} (hf : Reads f) (hg : Reads g) :
    Reads (fun x => (f x, g x)) := by
  obtain ⟨_, hp, he⟩ := hf
  obtain ⟨_, hq, hd⟩ := hg
  refine ⟨_, polyPack hp hq, fun s x hs => ?_⟩
  simp [bitDecode_prod_eq, undelimit_delimit, he s x hs, hd s x hs]

variable {P Q : X → Prop}

private theorem Test.congr (h : Test P) (he : ∀ x, P x ↔ Q x) : Test Q := by
  rwa [← show P = Q from funext fun x => propext (he x)]

public theorem Test.both (hp : Test P) (hq : Test Q) : Test (fun x => P x ∧ Q x) := by
  obtain ⟨_, hf, he⟩ := hp
  obtain ⟨_, hg, hd⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hf hg, fun s x hs =>
    by simp [he s x hs, hd s x hs]⟩

public theorem Test.neg (hp : Test P) : Test (fun x => ¬P x) := by
  obtain ⟨_, hf, he⟩ := hp
  exact ⟨_, polyNotB hf, fun s x hs => by simp [← he s x hs]⟩

public theorem Test.either (hp : Test P) (hq : Test Q) : Test (fun x => P x ∨ Q x) := by
  obtain ⟨_, hf, he⟩ := hp
  obtain ⟨_, hg, hd⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hf hg, fun s x hs =>
    by simp [he s x hs, hd s x hs]⟩

private theorem Test.fixed (p : Prop) : Test (fun _ : X => p) := by
  classical
  exact ⟨_, polyHead (polyConst [decide p]), fun _ _ _ => decide_eq_true_iff⟩

private theorem Test.every {V : Type} [Finite V] {R : X → V → Prop}
    (h : ∀ v, Test (fun x => R x v)) : Test (fun x => ∀ v, R x v) := by
  classical
  let _ := Fintype.ofFinite V
  suffices ∀ s : Finset V, Test (fun x => ∀ v ∈ s, R x v) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Test.fixed (X := X) True)
  | @insert a s _ ih => simpa using (h a).both ih

public theorem Reads.eq {f g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Test (fun x => f x = g x) := by
  obtain ⟨_, hp, he⟩ := hf
  obtain ⟨_, hq, hd⟩ := hg
  refine ⟨_, polyNatEq hp hq, fun s x hs => ?_⟩
  simp only [decide_eq_true_eq, Option.some.inj (he s x hs), Option.some.inj (hd s x hs)]

public theorem Reads.lt {f g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Test (fun x => f x < g x) := by
  obtain ⟨_, hp, he⟩ := hf
  obtain ⟨_, hq, hd⟩ := hg
  refine ⟨_, polyNatLt hp hq, fun s x hs => ?_⟩
  simp only [decide_eq_true_eq, Option.some.inj (he s x hs), Option.some.inj (hd s x hs)]

public theorem Reads.someEntry {l : X → List A} {R : X → A → Prop} (hl : Reads l)
    (hr : Test (fun x : X × A => R x.1 x.2)) : Test (fun x => ∃ a ∈ l x, R x a) := by
  classical
  obtain ⟨L, hp, he⟩ := hl
  obtain ⟨F, hF, hd⟩ := hr
  let check := fun c b => F (delimit c ++ b)
  have ht : IsPolyTime fun s => check (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hF
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := check) ht hi hp, fun s x hs => ?_⟩
  have h := anyF_decode (P := check) (c := s) (Q := fun a => decide (R x a)) (he s x hs)
    fun b a hb => Bool.eq_iff_iff.mpr ((hd (delimit s ++ b) (x, a)
      (by simp [bitDecode_prod_eq, undelimit_delimit, hs, hb])).trans decide_eq_true_iff.symm)
  simp [h]

public theorem Reads.allEntries {l : X → List A} {R : X → A → Prop} (hl : Reads l)
    (hr : Test (fun x : X × A => R x.1 x.2)) : Test (fun x => ∀ a ∈ l x, R x a) := by
  exact (hl.someEntry (R := fun x a => ¬ R x a) hr.neg).neg.congr fun x => by simp

/-! ## Searching for an induced copy -/

@[expose] public def Link (es : Edges) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)

private theorem Reads.arc {l : X → Edges} {u v : X → ℕ} (hl : Reads l) (hu : Reads u)
    (hv : Reads v) : Test (fun x => (u x, v x) ∈ l x) := by
  have edge := (readsId (X := X × Edge)).snd
  apply (hl.someEntry (R := fun x e => e.1 = u x ∧ e.2 = v x)
    ((edge.fst.eq hu.weaken).both (edge.snd.eq hv.weaken))).congr
  intro x
  simp

public theorem Reads.link {l : X → Edges} {u v : X → ℕ} (hl : Reads l) (hu : Reads u)
    (hv : Reads v) : Test (fun x => Link (l x) (u x) (v x)) :=
  (hu.eq hv).neg.both ((hl.arc hu hv).either (hl.arc hv hu))

variable {V : Type} [Finite V]

private def Matches (G : SimpleGraph V) (i : DominatingSetInstance) (f : V → ℕ) : Prop :=
  (∀ a, f a < i.1) ∧ ∀ a b, (f a = f b → a = b) ∧ (Link i.2.1 (f a) (f b) ↔ G.Adj a b)

private theorem testMatches (G : SimpleGraph V) {i : X → DominatingSetInstance}
    {f : X → V → ℕ} (hi : Reads i) (hf : ∀ a, Reads (fun x => f x a)) :
    Test (fun x => Matches G (i x) (f x)) := by
  refine Test.both (Test.every fun a => (hf a).lt hi.fst) (Test.every fun a =>
    Test.every fun b => Test.both ?_ ?_)
  · exact ((hf a).eq (hf b)).neg.either (Test.fixed (a = b)) |>.congr fun _ => by tauto
  · have h := hi.snd.fst.link (hf a) (hf b)
    by_cases hab : G.Adj a b
    · exact h.congr fun _ => by simp [hab]
    · exact h.neg.congr fun _ => by simp [hab]

-- Fill the positions in `s` with endpoints. Other positions keep their previous values.
private def Fill (G : SimpleGraph V) (s : Finset V) (i : DominatingSetInstance)
    (t : V → ℕ) : Prop :=
  ∃ f, Matches G i f ∧ (∀ a ∉ s, f a = t a) ∧
    ∀ a ∈ s, ∃ e ∈ i.2.1, f a = e.1 ∨ f a = e.2

omit [Finite V] in
private theorem fill_insert [DecidableEq V] (G : SimpleGraph V) (s : Finset V) (a : V)
    (ha : a ∉ s) (i : DominatingSetInstance) (t : V → ℕ) :
    Fill G (insert a s) i t ↔ ∃ e ∈ i.2.1,
      Fill G s i (Function.update t a e.1) ∨ Fill G s i (Function.update t a e.2) := by
  constructor
  · rintro ⟨f, hm, ht, he⟩
    obtain ⟨e, h, hv⟩ := he a (by simp)
    have fill : Fill G s i (Function.update t a (f a)) := by
      refine ⟨f, hm, ?_, fun b hb => he b (Finset.mem_insert_of_mem hb)⟩
      intro b hb
      by_cases hba : b = a
      · simp [hba]
      · rw [Function.update_of_ne hba, ht b (by simp [hb, hba])]
    refine ⟨e, h, ?_⟩
    rcases hv with h₁ | h₂
    · exact .inl (h₁ ▸ fill)
    · exact .inr (h₂ ▸ fill)
  · rintro ⟨e, he, h⟩
    have step (v : ℕ) (hv : v = e.1 ∨ v = e.2) (hf : Fill G s i (Function.update t a v)) :
        Fill G (insert a s) i t := by
      obtain ⟨f, hm, ht, hw⟩ := hf
      refine ⟨f, hm, ?_, ?_⟩
      · intro b hb
        simp only [Finset.mem_insert, not_or] at hb
        rw [ht b hb.2, Function.update_of_ne hb.1]
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨e, he, by simpa [ht b ha] using hv⟩
        · exact hw b hb
    exact h.elim (step _ (.inl rfl)) (step _ (.inr rfl))

-- Each recursive step adds just one scan of the edge list. The depth depends on the fixed
-- pattern alone, not the encoded instance or even the number of its vertices.
private theorem testFill (G : SimpleGraph V) (s : Finset V) :
    ∀ {Y : Type} [BitstringEncoding Y] {i : Y → DominatingSetInstance} {t : Y → V → ℕ},
      Reads i → (∀ a, Reads (fun x => t x a)) → Test (fun x => Fill G s (i x) (t x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Y _ i t hi ht
    apply (testMatches G hi ht).congr
    intro x
    constructor
    · exact fun h => ⟨t x, h, by simp, by simp⟩
    · rintro ⟨f, h, hf, -⟩
      rwa [← show f = t x from funext fun a => hf a (by simp)]
  | @insert a s ha ih =>
    intro Y _ i t hi ht
    have step {v : Y × Edge → ℕ} (hv : Reads v) :
        Test (fun p : Y × Edge => Fill G s (i p.1) (Function.update (t p.1) a (v p))) := by
      apply ih hi.weaken
      intro b
      by_cases hb : b = a
      · simpa [hb] using hv
      · simpa [hb] using (ht b).weaken (B := Edge)
    have e := (readsId (X := Y × Edge)).snd
    exact (hi.snd.fst.someEntry (R := fun x e =>
      Fill G s (i x) (Function.update (t x) a e.1) ∨
      Fill G s (i x) (Function.update (t x) a e.2))
      ((step e.fst).either (step e.snd))).congr fun x => (fill_insert G s a ha _ _).symm

private theorem testInduced (G : SimpleGraph V) (hG : ∀ a, ∃ b, G.Adj a b)
    {i : X → DominatingSetInstance} (hi : Reads i) :
    Test (fun x => G.IsIndContained (Graph (i x))) := by
  classical
  let _ := Fintype.ofFinite V
  apply (testFill G Finset.univ (t := fun _ _ => 0) hi (fun _ => readsConst 0)).congr
  intro x
  constructor
  · rintro ⟨f, ⟨hb, hm⟩, -, -⟩
    let g : V → Fin (i x).1 := fun a => ⟨f a, hb a⟩
    refine ⟨⟨⟨g, fun a b h => (hm a b).1 (congrArg Fin.val h)⟩, ?_⟩⟩
    intro a b
    change (Graph (i x)).Adj (g a) (g b) ↔ G.Adj a b
    simpa [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, g, Link,
      Fin.ext_iff] using (hm a b).2
  · rintro ⟨g⟩
    have hm (a b : V) : Link (i x).2.1 (g a) (g b) ↔ G.Adj a b := by
      have h : (Graph (i x)).Adj (g a) (g b) ↔ G.Adj a b := g.map_rel_iff
      simpa [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Link,
        Fin.ext_iff] using h
    refine ⟨fun a => (g a).val, ⟨fun a => (g a).isLt, fun a b =>
      ⟨fun h => g.injective (Fin.ext h), hm a b⟩⟩, by simp, ?_⟩
    intro a _
    obtain ⟨b, hab⟩ := hG a
    rcases ((hm a b).mpr hab).2 with h | h
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr rfl⟩

/-! ## Validating the graph and the budget -/

open GraphColoring.Verification in
-- Use the endpoints themselves as colours. This makes the colouring constraints automatic,
-- leaving precisely the checks on the graph, including duplicate and reversed edges.
private theorem simple_iff (n : ℕ) (es : Edges) :
    ok n n es es = true ↔ DominatingSet.WellFormed (n, es, n) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  have hr : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map es id
  rw [ok, hr, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, allPairs_iff,
    List.pairwise_map, List.all_eq_true, List.forall_mem_map]
  refine ⟨⟨⟨by simp, by simp; omega⟩, ?_⟩, hnd.pairwise_of_forall_ne ?_⟩
  · intro e he
    obtain ⟨ha, hb, hn, -⟩ := hw e he
    exact (single_iff ..).mpr ⟨ha, hb, ha, hb, hn, hn⟩
  · intro e he f hf hne
    refine (pairOk_iff ..).mpr ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    rintro ⟨h₁, h₂⟩
    have h : (e.2, e.1) = f := Prod.ext h₂ h₁
    exact (hw e he).2.2.2 (h.symm ▸ hf)

open GraphColoring.Verification in
public theorem testSimple {n : X → ℕ} {es : X → Edges} (hn : Reads n) (he : Reads es) :
    Test (fun x => DominatingSet.WellFormed (n x, es x, n x)) := by
  obtain ⟨I, hp, hi⟩ := hn.pair (he.pair hn)
  obtain ⟨E, hq, hg⟩ := he
  refine ⟨_, (polyPair hp hq).comp isPolyTime_gcCheck, fun s x hs => ?_⟩
  change gcCheck (I s) (E s) = true ↔ _
  rw [gcCheck, hi s x hs, hg s x hs]
  exact simple_iff _ _

private theorem testWellFormed {i : X → DominatingSetInstance} (hi : Reads i) :
    Test (fun x => WellFormed (i x)) := by
  have cycles := Test.every (V := Fin 6)
    (R := fun x k => ¬(SimpleGraph.cycleGraph (k.val + 3)).IsIndContained (Graph (i x)))
    fun k => by
      refine (testInduced _ ?_ hi).neg
      intro a
      refine ⟨a + 1, ?_⟩
      rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet]
      simp
  refine (testSimple hi.fst hi.snd.fst).both (((readsConst 0).lt hi.snd.snd).both
    (Test.both ((hi.fst.lt hi.snd.snd).neg.congr fun _ => not_lt) (Test.both ?_
      (Test.both (testInduced graphH ?_ hi).neg (Test.both (testInduced graphX85 ?_ hi).neg
        (testInduced (completeBipartiteGraph (Fin 1) (Fin 4)) ?_ hi).neg)))))
  · apply cycles.congr
    intro x
    constructor
    · intro h k hk h8
      have hc := h ⟨k - 3, by omega⟩
      change ¬(SimpleGraph.cycleGraph (k - 3 + 3)).IsIndContained (Graph (i x)) at hc
      rwa [Nat.sub_add_cancel hk] at hc
    · exact fun h k => h _ (by omega) (by omega)
  · simp only [graphH, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  · simp only [graphX85, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  · rintro (a | b)
    · exact ⟨.inr 0, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨.inl 0, .inr ⟨rfl, rfl⟩⟩

-- One unit of budget per omitted vertex. The PARTITION reduction writes the sum as its
-- first field, so this computes the binary bound without expanding the input bound in unary.
private theorem Reads.budget {k : X → ℕ} {l : X → Edges} (hk : Reads k) (hl : Reads l) :
    Reads (fun x => k x + (l x).length) := by
  obtain ⟨K, hp, he⟩ := hk
  obtain ⟨L, hq, hd⟩ := hl
  let units := blocks [] (fun _ => []) (fun _ => delimit (bitEncode (1 : ℕ)))
  have hu : IsPolyTime units := polyBlocks ..
  have hunit (bs : List Bits) : units (bs.map delimit).flatten =
      bitEncode (List.replicate bs.length (1 : ℕ)) := by
    induction bs with
    | nil => simp [units]; rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_cons, List.replicate_succ]
      change units _ = delimit (bitEncode (1 : ℕ)) ++ bitEncode (List.replicate bs.length (1 : ℕ))
      unfold units at *
      rw [blocks_frame, ih]
      simp
  refine ⟨_, ((polyPack hp (hq.comp hu)).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame, fun s x hs => ?_⟩
  have hh := hd s x hs
  change (undelimitBlocks (L s)).bind (List.mapM bitDecode) = some (l x) at hh
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hh
  have hlist : bitDecode (delimit (K s) ++ units (L s)) =
      some (k x :: List.replicate (l x).length 1) := by
    rw [blocks_decode_sound hb, hunit, decode_list_delimit, he s x hs,
      bitDecode_bitEncode, length_eq_of_mapM_eq_some _ hm]
    rfl
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, hlist,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  simpa using bitDecode_bitEncode (k x + (l x).length)

/-! ## Certificates -/

-- Each row points from one omitted vertex to its dominator. Simplicity and the functional
-- dependency together give distinct first coordinates, so counting rows suffices.
@[expose] public def Covers (i : DominatingSetInstance) (c : Edges) : Prop :=
  DominatingSet.WellFormed (i.1, c, i.1) ∧ i.1 ≤ i.2.2 + c.length ∧
    ∀ e ∈ c, Link i.2.1 e.1 e.2 ∧
      ∀ d ∈ c, e.2 ≠ d.1 ∧ (e.1 = d.1 → e.2 = d.2)

public theorem testCovers : Test (fun p : DominatingSetInstance × Edges => Covers p.1 p.2) := by
  have i := (readsId (X := DominatingSetInstance × Edges)).fst
  have c := (readsId (X := DominatingSetInstance × Edges)).snd
  have e := (readsId (X := (DominatingSetInstance × Edges) × Edge)).snd
  have d := (readsId (X := ((DominatingSetInstance × Edges) × Edge) × Edge)).snd
  refine (testSimple i.fst c).both (Test.both
    (((i.snd.snd.budget c).lt i.fst).neg.congr fun _ => not_lt) ?_)
  refine c.allEntries (Test.both (i.snd.fst.weaken.link e.fst e.snd) ?_)
  refine c.weaken.allEntries (Test.both (e.snd.weaken.eq d.fst).neg ?_)
  exact ((e.fst.weaken.eq d.fst).neg.either (e.snd.weaken.eq d.snd)).congr fun _ => by tauto

public theorem covers_sound {i : DominatingSetInstance} {c : Edges} (h : Covers i c) :
    DominatingSetFeasible i := by
  obtain ⟨⟨hnd, hw⟩, hk, hr⟩ := h
  have hd : (c.map Prod.fst).Nodup := hnd.map_on fun e he d hd heq =>
    Prod.ext heq (((hr e he).2 d hd).2 heq)
  let T := Finset.univ.filter fun v : Fin i.1 => v.val ∈ c.map Prod.fst
  have ht (v : Fin i.1) : v ∈ T ↔ v.val ∈ c.map Prod.fst := by simp [T]
  have hsize : c.length ≤ T.card := by
    have hsub : (c.map Prod.fst).toFinset ⊆ T.image Fin.val := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact Finset.mem_image.mpr ⟨⟨e.1, (hw e he).1⟩,
        (ht _).mpr (List.mem_map.mpr ⟨e, he, rfl⟩), rfl⟩
    simpa [List.toFinset_card_of_nodup hd] using
      (Finset.card_le_card hsub).trans Finset.card_image_le
  refine ⟨Tᶜ, by rw [Finset.card_compl, Fintype.card_fin]; omega, fun v => ?_⟩
  by_cases hv : v ∈ T
  · obtain ⟨e, he, h₁⟩ := List.mem_map.mp ((ht v).mp hv)
    let u : Fin i.1 := ⟨e.2, (hw e he).2.1⟩
    refine .inr ⟨u, Finset.mem_compl.mpr ?_, ?_⟩
    · intro hu
      obtain ⟨d, hd, h₂⟩ := List.mem_map.mp ((ht u).mp hu)
      exact ((hr e he).2 d hd).1 h₂.symm
    · apply SimpleGraph.Adj.symm
      have hl := (hr e he).1
      simpa [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff,
        Link, u, h₁] using hl
  · exact .inl (Finset.mem_compl.mpr hv)

public theorem covers_complete {i : DominatingSetInstance} (h : DominatingSetFeasible i) :
    ∃ c, Covers i c := by
  classical
  obtain ⟨S, hk, hs⟩ := h
  have hn (v : Fin i.1) : ∃ u, v ∉ S → u ∈ S ∧ (Graph i).Adj u v := by
    by_cases hv : v ∈ S
    · exact ⟨v, fun h => (h hv).elim⟩
    obtain ⟨u, hu⟩ := (hs v).resolve_left hv
    exact ⟨u, fun _ => hu⟩
  choose g hg using hn
  let row := fun v : Fin i.1 => (v.val, (g v).val)
  let c := Sᶜ.toList.map row
  have mem {e : Edge} (he : e ∈ c) : ∃ v ∉ S, row v = e := by
    simpa [c, List.mem_map] using he
  have sep {v : Fin i.1} (hv : v ∉ S) : (g v).val ≠ v.val :=
    fun h => hv (Fin.ext h ▸ (hg v hv).1)
  refine ⟨c, ⟨⟨List.Nodup.map (fun _ _ h => Fin.ext (congrArg Prod.fst h))
    (Finset.nodup_toList _), ?_⟩, ?_, ?_⟩⟩
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem he
    refine ⟨v.isLt, (g v).isLt, (sep hv).symm, fun hrev => ?_⟩
    obtain ⟨w, hw, hwv⟩ := mem hrev
    have hwg : w = g v := Fin.ext (congrArg Prod.fst hwv)
    exact hw (hwg.symm ▸ (hg v hv).1)
  · simp only [c, List.length_map, Finset.length_toList, Finset.card_compl, Fintype.card_fin]
    omega
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem he
    refine ⟨?_, fun d hd => ?_⟩
    · simpa [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff,
        Link, row] using (hg v hv).2.symm
    · obtain ⟨w, hw, rfl⟩ := mem hd
      exact ⟨fun h => hw (Fin.ext h ▸ (hg v hv).1), fun h => congrArg (fun u => (g u).val)
        (Fin.ext h)⟩

open Cslib.Complexity.FramedCNF in
public theorem covers_length {x : Bits} {i : DominatingSetInstance} {c : Edges}
    (hx : bitDecode x = some i) (h : Covers i c) :
    (bitEncode c).length ≤ 15 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨⟨hnd, hw⟩, -, hr⟩ := h
  have hl : c.length ≤ 2 * x.length := by
    have hsub : c ⊆ es ++ es.map Prod.swap := by
      rintro ⟨u, v⟩ he
      apply List.mem_append.mpr
      exact ((hr _ he).1).2.imp_right fun hv => List.mem_map.mpr ⟨(v, u), hv, rfl⟩
    have := hnd.length_le_of_subset hsub
    simp only [List.length_append, List.length_map] at this
    have hm := decoded_middle_list_length_le hx
    change c.length ≤ _ at this
    omega
  have hn : n.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have hf := length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, Option.some.inj hp, BinaryNatEncoding.length_encodeNat] at hf
    rw [List.length_append, length_delimit]
    omega
  rw [GraphColoring.Verification.encoded_pairs_length]
  apply le_trans (List.sum_le_length_nsmul _ (6 * x.length + 3) ?_)
  · rw [List.length_map, smul_eq_mul]
    nlinarith
  · intro m hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have hu := (Nat.size_le_size (hw e he).1.le).trans hn
    have hv := (Nat.size_le_size (hw e he).2.1.le).trans hn
    omega

-- Guard the combined test by decodability on the packed input. The test implementation only
-- needs to agree with the predicate when both the instance and certificate decode.
private theorem verifier_exists : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧ ∀ x w,
    R (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧
      WellFormed i ∧ Covers i c := by
  have check := (testWellFormed (readsId (X := DominatingSetInstance × Edges)).fst).both testCovers
  obtain ⟨f, hf, he⟩ := check
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have dec : PolyDecodable (DominatingSetInstance × Edges) :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod edges polyDecodable_nat)) edges
  let run := fun s => (bitDecode (α := DominatingSetInstance × Edges) s).isSome && f s
  have hp : IsPolyTime run := IsPolyTime.combine Bool.and
    (dec id ⟨Turing.idComputableInPolyTime bitEncode⟩) hf
  refine ⟨fun q => run (delimit q.1 ++ q.2), ?_, ?_⟩
  · have unpack : IsPolyTime unframeBits := polyBlocks ..
    apply polyFromRaw ((polyPack (polyFirstFrame.comp unpack)
      (polyAfterFrame.comp unpack)).comp hp)
    rintro ⟨x, w⟩
    change run (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
  · intro x w
    have hd := bitDecode_prod_eq (α := DominatingSetInstance) (β := Edges) (delimit x ++ w)
    rw [undelimit_delimit] at hd
    cases hi : bitDecode (α := DominatingSetInstance) x with
    | none => simp [run, hd, hi]
    | some i =>
      cases hc : bitDecode (α := Edges) w with
      | none => simp [run, hd, hi, hc]
      | some c =>
        have hv := he (delimit x ++ w) (i, c) (by simp [hd, hi, hc])
        simp [run, hd, hi, hc, hv]

/-- **DOMINATING SET on (C_4, C_5, C_6, C_7, C_8, H, X_85, triangle)-free ∩ K_1,4-free graphs
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem dominatingSetGirthNineHX85K14Free_mem_NP :
    dominatingSetGirthNineHX85K14FreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨R, hp, he⟩ := verifier_exists
  refine ⟨Polynomial.C 15 * (Polynomial.X + 1) ^ 2, R, hp, fun x => ?_⟩
  unfold dominatingSetGirthNineHX85K14FreeDec
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none => simp [he, hx]
  | some i =>
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc⟩ := covers_complete hf
      exact ⟨bitEncode c, by simpa using covers_length hx hc,
        (he _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hw, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨j, c, hj, -, hw, hc⟩ := (he x w).mp hv
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact ⟨hw, covers_sound hc⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free
