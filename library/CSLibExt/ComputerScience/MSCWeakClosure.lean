/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.MSCGraphs
public import Mathlib.Computability.NFA
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort

/-!
# Weak closure and weak realizability of message sequence charts

An MSC is the set of linearizations of a valid chart. A product run on a word consists of
synchronized local automaton runs and two-buffer runs, all reading their respective subsequences
of that word. Only a buffer can move silently. For a valid chart, FIFO matching supplies the
buffer runs and the total process orders fix the local words. Thus acceptance holds for one
linearization exactly when it holds for all. With arbitrary state sets, weak implication between
a set of MSCs and an MSC amounts to finding a matching local word in the set for each process.

## References

* [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
  (§§2.3 and 3.1)][alur2002realizability] (not read; unverified)
-/

@[expose] public section

namespace Cslib.MessageSequenceCharts

universe u v w

variable {P : Type u} {A : Type v}

/-- The process performing a label: the sender for a send and the recipient for a receive. -/
def Label.actor : Label P A → P
  | .send i _ _ => i
  | .receive _ j _ => j

/-- The ordered pair of endpoints, sender first, of either event of a message. -/
def Label.channel : Label P A → P × P
  | .send i j _ | .receive i j _ => (i, j)

open Classical in
/-- The subsequence of a word consisting of the actions performed by process `i`. -/
noncomputable def project (i : P) (x : List (Label P A)) : List (Label P A) :=
  x.filter fun l => decide (l.actor = i)

/-- On one channel, a run from pending and receive buffers to two empty buffers, reading the
specified list of visible actions. A silent step transfers the oldest pending message. The caller
selects the labels of the channel before applying this relation.

Source: [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
(§2.3)][alur2002realizability] (not read; unverified) -/
inductive BufferRun : List A → List A → List (Label P A) → Prop where
  | done : BufferRun [] [] []
  | send {i j : P} {a : A} {pending ready x} :
      BufferRun (pending ++ [a]) ready x → BufferRun pending ready (.send i j a :: x)
  | transfer {a : A} {pending ready x} :
      BufferRun pending (ready ++ [a]) x → BufferRun (a :: pending) ready x
  | receive {i j : P} {a : A} {pending ready x} :
      BufferRun pending ready x → BufferRun pending (a :: ready) (.receive i j a :: x)

/-- An implementation has one nondeterministic automaton per process, each with a single initial
state. State types need not be finite. `Implementation.AcceptsWord` feeds each machine only the
labels of actions performed by its process.

Source: [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
(§2.3)][alur2002realizability] (not read; unverified) -/
structure Implementation (P : Type u) (A : Type v) where
  /-- Each process has its own state type, with no finiteness restriction. -/
  State : P → Type w
  /-- The automaton at each process, over the common alphabet of event labels. -/
  machine : (i : P) → NFA (Label P A) (State i)
  /-- Each machine's set of initial states is a singleton. -/
  singleStart : ∀ i, ∃ q, (machine i).start = {q}

open Classical in
/-- Product acceptance of a word: each process runs from its start to an accepting state and
each channel runs from empty buffers to empty buffers. The common word synchronizes each visible
step of its actor and channel; silent transfers affect just that channel and can be interleaved
immediately before its next visible step or after its last one.

Source: [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
(§2.3)][alur2002realizability] (not read; unverified) -/
def Implementation.AcceptsWord (B : Implementation P A) (x : List (Label P A)) : Prop :=
  (∀ i, project i x ∈ (B.machine i).accepts) ∧
    ∀ c, BufferRun [] [] (x.filter fun l => decide (l.channel = c))

/-- An MSC, identified with its set of linearizations, has a valid chart representative. -/
abbrev MSC (P : Type u) (A : Type v) :=
  {W : Set (List (Label P A)) // ∃ M : ChartData P A, M.Valid ∧ W = M.linearizations}

/-- The product accepts an MSC if it accepts some linearization of that MSC.

Source: [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
(§2.3)][alur2002realizability] (not read; unverified) -/
def Implementation.Accepts (B : Implementation P A) (M : MSC P A) : Prop :=
  ∃ x ∈ M.val, B.AcceptsWord x

namespace ChartData

variable {M : ChartData P A}

private theorem events_of_mem {x : List (Label P A)} (hx : x ∈ M.linearizations) :
    ∃ es : List M.Event, (∀ e, e ∈ es) ∧ es.Pairwise (fun e f => ¬ M.Causal f e) ∧
      x = es.map M.label := by
  obtain ⟨order, ho, rank, hr, rfl⟩ := hx
  have hmono := ((@FinPoset.mem_linearExtensions M.Event _ order rank.toFun).mp hr).2
  refine ⟨List.ofFn rank.symm, fun e => List.mem_ofFn.mpr (rank.symm.surjective e),
    List.pairwise_ofFn.mpr ?_, by rw [List.map_ofFn]; rfl⟩
  intro i j hij h
  have hle : rank (rank.symm j) ≤ rank (rank.symm i) := hmono ((ho _ _).mpr h)
  exact hij.not_ge (by simpa using hle)

private theorem actor_label (hM : M.Valid) (e : M.Event) : (M.label e).actor = M.process e := by
  rcases e with s | r
  · obtain ⟨i, j, a, hs, hi, -, -⟩ := hM.labels s
    rw [hs, hi]; rfl
  · obtain ⟨s, rfl⟩ := M.matching.surjective r
    obtain ⟨i, j, a, -, -, hr, hj⟩ := hM.labels s
    rw [hr, hj]; rfl

/-- Any two linearizations of a valid chart have the same projection on each process. -/
theorem project_eq (hM : M.Valid) {x y : List (Label P A)} (hx : x ∈ M.linearizations)
    (hy : y ∈ M.linearizations) (i : P) : project i x = project i y := by
  classical
  obtain ⟨es, he, hoe, rfl⟩ := events_of_mem hx
  obtain ⟨fs, hf, hof, rfl⟩ := events_of_mem hy
  have nd : ∀ {l : List M.Event}, l.Pairwise (fun a b => ¬ M.Causal b a) → l.Nodup := by
    intro l hl
    exact hl.imp fun {a b} hab (h : a = b) => hab (.single (.inl (h ▸ hM.reflexive a)))
  have perm := (List.perm_ext_iff_of_nodup (nd hoe) (nd hof)).mpr fun e =>
    iff_of_true (he e) (hf e)
  have sorted : ∀ {l : List M.Event}, l.Pairwise (fun a b => ¬ M.Causal b a) →
      (l.filter fun e => decide (M.process e = i)).Pairwise M.processLE := by
    intro l hl
    apply List.pairwise_filter.mpr
    refine hl.imp fun {a b} hab ha hb => ?_
    exact (hM.total a b ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)).resolve_right
      fun h => hab (.single (.inl h))
  simp only [project, List.filter_map, Function.comp_def, actor_label hM]
  exact congrArg (List.map M.label) (List.Perm.eq_of_pairwise (fun a b _ _ => hM.antisymmetric a b)
    (sorted hoe) (sorted hof) (perm.filter _))

-- Keep the send identifiers, not merely the payloads: two messages may be identical.
private def sent (M : ChartData P A) (e : M.Event) : Option M.Send := e.getLeft?

private def received (M : ChartData P A) (e : M.Event) : Option M.Send :=
  e.getRight?.map M.matching.symm

private theorem sent_iff {e : M.Event} {s : M.Send} : M.sent e = some s ↔ e = .inl s := by
  cases e <;> simp [sent, Sum.getLeft?]

private theorem received_iff {e : M.Event} {s : M.Send} :
    M.received e = some s ↔ e = .inr (M.matching s) := by
  cases e <;> simp [received, Sum.getRight?, Equiv.symm_apply_eq]

-- On a single channel, sends and receives enumerate the same identifiers in the same order.
private theorem fifo_lists (hM : M.Valid) (c : P × P) (es : List M.Event)
    (hc : ∀ e, e ∈ es ↔ (M.label e).channel = c)
    (ho : es.Pairwise (fun e f => ¬ M.Causal f e)) :
    es.filterMap M.sent = es.filterMap M.received := by
  let before := fun s t : M.Send => ¬ M.processLE (.inl t) (.inl s)
  have ends (s : M.Send) : (M.label (.inl s)).channel =
      (M.process (.inl s), M.process (.inr (M.matching s))) ∧
      (M.label (.inr (M.matching s))).channel =
      (M.process (.inl s), M.process (.inr (M.matching s))) := by
    obtain ⟨i, j, a, hs, hi, hr, hj⟩ := hM.labels s
    rw [hs, hi, hr, hj]; exact ⟨rfl, rfl⟩
  have hs : (es.filterMap M.sent).Pairwise before := by
    refine ho.filterMap _ fun e f h s he t hf => ?_
    obtain rfl := sent_iff.mp he
    obtain rfl := sent_iff.mp hf
    exact fun hts => h (.single (.inl hts))
  have hr : (es.filterMap M.received).Pairwise before := by
    apply List.pairwise_filterMap.mpr
    refine ho.imp_of_mem fun {e f} he hf h s hes t hft => ?_
    obtain rfl := received_iff.mp hes
    obtain rfl := received_iff.mp hft
    have eq := ((ends t).2.symm.trans ((hc _).mp hf)).trans
      (((hc _).mp he).symm.trans (ends s).2)
    exact fun hts => h (.single (.inl (hM.fifo t s (congrArg Prod.fst eq)
      (congrArg Prod.snd eq) hts)))
  have nd : ∀ {l : List M.Send}, l.Pairwise before → l.Nodup := by
    intro l hl
    apply hl.imp
    rintro a b h rfl
    exact h (hM.reflexive _)
  have memS (s : M.Send) : s ∈ es.filterMap M.sent ↔
      (M.process (.inl s), M.process (.inr (M.matching s))) = c := by
    simp only [List.mem_filterMap, sent_iff, exists_eq_right, hc, (ends s).1]
  have memR (s : M.Send) : s ∈ es.filterMap M.received ↔
      (M.process (.inl s), M.process (.inr (M.matching s))) = c := by
    simp only [List.mem_filterMap, received_iff, exists_eq_right, hc, (ends s).2]
  refine List.Perm.eq_of_pairwise ?_ hs hr ((List.perm_ext_iff_of_nodup (nd hs) (nd hr)).mpr
    fun s => (memS s).trans (memR s).symm)
  intro a b ha hb hab hba
  have eq := congrArg Prod.fst (((memS a).mp ha).trans ((memR b).mp hb).symm)
  exact False.elim ((hM.total _ _ eq).elim hba hab)

-- Transfer each message as soon as it is sent. The ready queue followed by the future sends
-- must be exactly the future receives. A receive cannot take its own send from the future.
private theorem run_suffix (payload : M.Send → A)
    (hp : ∀ s, ∃ i j, M.label (.inl s) = .send i j (payload s) ∧
      M.label (.inr (M.matching s)) = .receive i j (payload s))
    (es : List M.Event) (ho : es.Pairwise (fun e f => ¬ M.Causal f e)) (q : List M.Send)
    (hq : q ++ es.filterMap M.sent = es.filterMap M.received) :
    BufferRun [] (q.map payload) (es.map M.label) := by
  induction es generalizing q with
  | nil =>
    simp only [List.filterMap_nil, List.append_nil] at hq
    subst q
    exact .done
  | cons e es ih =>
    obtain ⟨hn, ht⟩ := List.pairwise_cons.mp ho
    rw [List.map_cons]
    rcases e with s | r
    · obtain ⟨i, j, hs, -⟩ := hp s
      rw [hs]
      apply BufferRun.send
      apply BufferRun.transfer
      have hq' : (q ++ [s]) ++ es.filterMap M.sent = es.filterMap M.received := by
        rw [List.append_assoc]
        exact hq
      simpa only [List.map_append, List.map_cons, List.map_nil] using ih ht (q ++ [s]) hq'
    · obtain ⟨s, rfl⟩ := M.matching.surjective r
      obtain ⟨i, j, -, hr⟩ := hp s
      rw [hr]
      have hq' : q ++ es.filterMap M.sent = s :: es.filterMap M.received := by
        simpa only [List.filterMap_cons, sent, received, Sum.getLeft?, Sum.getRight?,
          Option.map_some, Equiv.symm_apply_apply] using hq
      cases q with
      | nil =>
        have hm : s ∈ es.filterMap M.sent := by rw [List.nil_append] at hq'; simp [hq']
        obtain ⟨e, he, hs⟩ := List.mem_filterMap.mp hm
        obtain rfl := sent_iff.mp hs
        exact (hn _ he (.single (.inr ⟨s, rfl, rfl⟩))).elim
      | cons t q =>
        obtain ⟨rfl, htail⟩ := List.cons.inj hq'
        exact .receive (ih ht q htail)

open Classical in
/-- Every linearization of a valid chart admits an empty-to-empty two-buffer run on each
channel, with transfers hidden. -/
theorem bufferRun (hM : M.Valid) {x : List (Label P A)} (hx : x ∈ M.linearizations) (c : P × P) :
    BufferRun [] [] (x.filter fun l => decide (l.channel = c)) := by
  obtain ⟨es, he, ho, rfl⟩ := events_of_mem hx
  have labels : ∀ s : M.Send, ∃ a i j, M.label (.inl s) = .send i j a ∧
      M.label (.inr (M.matching s)) = .receive i j a := by
    intro s
    obtain ⟨i, j, a, hs, -, hr, -⟩ := hM.labels s
    exact ⟨a, i, j, hs, hr⟩
  choose payload hp using labels
  rw [List.filter_map]
  refine run_suffix payload hp _ (ho.filter _) [] ?_
  refine fifo_lists hM c _ ?_ (ho.filter _)
  intro e
  simp [he]

end ChartData

namespace MSC

/-- Every MSC has a linearization, including when its event set is empty. -/
theorem nonempty (M : MSC P A) : M.val.Nonempty := by
  obtain ⟨D, hD, h⟩ := M.property
  obtain ⟨order, ho⟩ := hD.partialOrder
  obtain ⟨f, hf⟩ := @FinPoset.nonempty_linearExtensions D.Event _ order
  let rank := Equiv.ofBijective f ((@FinPoset.mem_linearExtensions D.Event _ order f).mp hf).1
  rw [h]
  exact ⟨_, order, ho, rank, hf, rfl⟩

/-- The local word at process `i` of an MSC, read from a chosen linearization. -/
noncomputable def view (M : MSC P A) (i : P) : List (Label P A) :=
  project i M.nonempty.choose

/-- Projecting any linearization of an MSC onto a process gives its local word. -/
theorem project_eq_view (M : MSC P A) {x : List (Label P A)} (hx : x ∈ M.val) (i : P) :
    project i x = M.view i := by
  obtain ⟨D, hD, h⟩ := M.property
  exact ChartData.project_eq hD (h ▸ hx) (h ▸ M.nonempty.choose_spec) i

end MSC

namespace Implementation

variable (B : Implementation P A) (M : MSC P A)

/-- For a linearization of an MSC, the product accepts the word exactly when each machine accepts
that MSC's local word at its process. -/
theorem acceptsWord_iff {x : List (Label P A)} (hx : x ∈ M.val) :
    B.AcceptsWord x ↔ ∀ i, M.view i ∈ (B.machine i).accepts := by
  obtain ⟨D, hD, h⟩ := M.property
  exact ⟨fun ha i => M.project_eq_view hx i ▸ ha.1 i,
    fun ha => ⟨fun i => by rw [M.project_eq_view hx]; exact ha i,
      ChartData.bufferRun hD (h ▸ hx)⟩⟩

/-- The product accepts an MSC exactly when each machine accepts its process's local word. -/
theorem accepts_iff : B.Accepts M ↔ ∀ i, M.view i ∈ (B.machine i).accepts := by
  obtain ⟨x, hx⟩ := M.nonempty
  exact ⟨fun ⟨_, hy, ha⟩ => (B.acceptsWord_iff M hy).mp ha,
    fun h => ⟨x, hx, (B.acceptsWord_iff M hx).mpr h⟩⟩

/-- The product accepts some linearization of an MSC if and only if it accepts every one. -/
theorem accepts_iff_forall : B.Accepts M ↔ ∀ x ∈ M.val, B.AcceptsWord x := by
  refine ⟨fun h x hx => (B.acceptsWord_iff M hx).mpr ((B.accepts_iff M).mp h), ?_⟩
  obtain ⟨x, hx⟩ := M.nonempty
  exact fun h => ⟨x, hx, h x hx⟩

end Implementation

/-- `L` weakly implies `M` if every product accepting all MSCs in `L` also accepts `M`.
The state universe here accommodates arbitrary languages over the labels; `WeaklyImplies.accepts`
extends the implication to implementations in any state universe.

Source: [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
(§3.1)][alur2002realizability] (not read; unverified) -/
def WeaklyImplies (L : Set (MSC P A)) (M : MSC P A) : Prop :=
  ∀ B : Implementation.{u, v, max u v} P A, (∀ N ∈ L, B.Accepts N) → B.Accepts M

private theorem accepts_of_views {L : Set (MSC P A)} {M : MSC P A}
    (h : ∀ i, ∃ N ∈ L, N.view i = M.view i) (B : Implementation P A)
    (hB : ∀ N ∈ L, B.Accepts N) : B.Accepts M := by
  apply (B.accepts_iff M).mpr
  intro i
  obtain ⟨N, hN, he⟩ := h i
  rw [← he]
  exact (B.accepts_iff N).mp (hB N hN) i

/-- A set of MSCs weakly implies an MSC exactly when, for each process, some member of the set
has the same local word there. The member may depend on the process.

Source: [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
(§3.1)][alur2002realizability] (not read; unverified) -/
theorem weaklyImplies_iff (L : Set (MSC P A)) (M : MSC P A) :
    WeaklyImplies L M ↔ ∀ i, ∃ N ∈ L, N.view i = M.view i := by
  refine ⟨fun h => ?_, fun h => accepts_of_views h⟩
  -- A left-quotient automaton recognizes each set of local words, even for infinite languages.
  let T (i : P) : Language (Label P A) := {x | ∃ N ∈ L, N.view i = x}
  let B : Implementation.{u, v, max u v} P A :=
    { State := fun i => Set.range (T i).leftQuotient
      machine := fun i => (T i).toDFA.toNFA
      singleStart := fun i => ⟨(T i).toDFA.start, rfl⟩ }
  have spec (i : P) : (B.machine i).accepts = T i :=
    (DFA.toNFA_correct _).trans (Language.accepts_toDFA _)
  have hB : ∀ N ∈ L, B.Accepts N := by
    intro N hN
    apply (B.accepts_iff N).mpr
    intro i
    rw [spec]
    exact ⟨N, hN, rfl⟩
  intro i
  have hi := (B.accepts_iff M).mp (h B hB) i
  rw [spec] at hi
  exact hi

/-- If `L` weakly implies `M`, a product in any state universe accepting every MSC of `L`
also accepts `M`. -/
theorem WeaklyImplies.accepts {L : Set (MSC P A)} {M : MSC P A} (h : WeaklyImplies L M)
    (B : Implementation P A) (hB : ∀ N ∈ L, B.Accepts N) : B.Accepts M :=
  accepts_of_views ((weaklyImplies_iff L M).mp h) B hB

/-- The weak closure of a set of MSCs consists of all MSCs it weakly implies.

Source: [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
(§3.1)][alur2002realizability] (not read; unverified) -/
def weakClosure (L : Set (MSC P A)) : Set (MSC P A) := {M | WeaklyImplies L M}

/-- A set of MSCs is weakly realizable when it equals its weak closure. There is no
finite-state or deadlock-freedom condition.

Source: [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
(§3.1)][alur2002realizability] (not read; unverified) -/
def WeaklyRealizable (L : Set (MSC P A)) : Prop := L = weakClosure L

namespace Graph

variable [inst : Fintype P] (G : Graph P A)

/-- The MSC language of a graph on finitely many processes, restricted to the MSC subtype. -/
def mscs : Set (MSC P A) := {M | M.val ∈ (mscGraphSemantics P A).mscLanguage G}

/-- For a graph on finitely many processes, forgetting the validity witnesses in `G.mscs`
recovers the entire MSC language of its accepting walks. -/
theorem image_val_mscs : Subtype.val '' G.mscs = (mscGraphSemantics P A).mscLanguage G := by
  refine Set.Subset.antisymm (by rintro _ ⟨M, h, rfl⟩; exact h) ?_
  intro W hW
  obtain ⟨k, path, _, rfl⟩ := ((mscGraphSemantics P A).mscLanguage_iff G W).mp hW
  have fold : ∀ l : List (ChartData P A), (∀ D ∈ l, D.Valid) →
      ∀ M : ChartData P A, M.Valid → (l.foldl ChartData.paste M).Valid := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons D l ih =>
      intro hl M hM
      exact ih (fun N h => hl N (List.mem_cons_of_mem _ h)) _
        ((mscGraphSemantics P A).paste_valid M D hM (hl D List.mem_cons_self))
  have hv : (G.pathChart k path).Valid := by
    refine fold _ ?_ _ (G.valid _)
    intro D hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact G.valid _
  exact ⟨⟨_, G.pathChart k path, hv, rfl⟩, hW, rfl⟩

/-- For finitely many processes, an MSC graph is weakly realizable when the set of MSCs of
its accepting walks equals its weak closure.

Source: [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
(§3.1)][alur2002realizability] (not read; unverified) -/
def WeaklyRealizable : Prop := MessageSequenceCharts.WeaklyRealizable G.mscs

end Graph

end Cslib.MessageSequenceCharts
