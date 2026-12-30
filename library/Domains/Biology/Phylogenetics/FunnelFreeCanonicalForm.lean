/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
import Cslib.Foundations.Relation.Termination
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
# Funnel suppression in weighted phylogenetic networks

Every finite rooted acyclic network without parallel edges, with taxon-labelled leaves and nonempty
sets of positive real edge lengths, reduces to a funnel-free network with the same displayed trees.
When distinct weighted paths with the same endpoints have different total lengths, the result is
unique up to isomorphism among canonical networks with that property.

## References

* [F. Pardi and C. Scornavacca, *Reconstructible Phylogenetic Networks: Do Not Distinguish the
  Indistinguishable* (Theorem 1, Corollaries 1–2 and Methods)][pardi2015reconstructible]
-/

namespace WantedExt.Biology.FunnelFreeCanonicalFormWanted

@[expose] public section

/-- A finite rooted acyclic directed multigraph with taxon-labelled leaves and nonempty
sets of positive real edge lengths. Parallel edges are retained during reduction.
Finite carriers are indexed by `Fin`; their indices are forgotten by isomorphism. -/
structure WeightedDAG (X : Type*) where
  vertexCount : ℕ
  edgeCount : ℕ
  source : Fin edgeCount → Fin vertexCount
  target : Fin edgeCount → Fin vertexCount
  root : Fin vertexCount
  leaf : X ↪ Fin vertexCount
  leaves : ∀ v, v ∈ Set.range leaf ↔ ∀ e, source e ≠ v
  lengths : Fin edgeCount → Set ℝ
  lengths_nonempty : ∀ e, (lengths e).Nonempty
  lengths_positive : ∀ e l, l ∈ lengths e → 0 < l
  acyclic : (Digraph.mk (fun u v => ∃ e, source e = u ∧ target e = v)).IsAcyclic
  root_source : ∀ e, target e ≠ root
  reachable : ∀ v,
    Relation.ReflTransGen (fun u w => ∃ e, source e = u ∧ target e = w) root v

/-- The underlying digraph forgets the identities of parallel edges. -/
def graph {X : Type*} (N : WeightedDAG X) : Digraph (Fin N.vertexCount) :=
  ⟨fun u v => ∃ e, N.source e = u ∧ N.target e = v⟩

/-- There is at most one edge for each ordered pair of vertices. -/
def NoParallel {X : Type*} (N : WeightedDAG X) : Prop :=
  Function.Injective (fun e => (N.source e, N.target e))

/-- A network is an ordinary rooted DAG; multigraphs occur only as reduction states. -/
abbrev Network (X : Type*) := {N : WeightedDAG X // NoParallel N}

/-- A funnel has at least one incoming edge and exactly one outgoing edge. -/
def IsFunnel {X : Type*} (N : WeightedDAG X) (v : Fin N.vertexCount) : Prop :=
  (∃ e, N.target e = v) ∧ ∃! e, N.source e = v

/-- Canonicality is the absence of funnels, including reticulation funnels. -/
def IsCanonical {X : Type*} (N : WeightedDAG X) : Prop :=
  ∀ v, ¬ IsFunnel N v

/-- An isomorphism preserves incidence, the root, taxon labels and entire length sets. -/
structure Iso {X : Type*} (N M : WeightedDAG X) where
  vertex : Fin N.vertexCount ≃ Fin M.vertexCount
  edge : Fin N.edgeCount ≃ Fin M.edgeCount
  source : ∀ e, vertex (N.source e) = M.source (edge e)
  target : ∀ e, vertex (N.target e) = M.target (edge e)
  root : vertex N.root = M.root
  leaf : ∀ x, vertex (N.leaf x) = M.leaf x
  lengths : ∀ e, N.lengths e = M.lengths (edge e)

/-- Each arrow records an edge and one permitted length on that edge. -/
@[instance_reducible]
def weightedQuiver {X : Type*} (N : WeightedDAG X) : Quiver (Fin N.vertexCount) where
  Hom u v := {p : Fin N.edgeCount × ℝ //
    N.source p.1 = u ∧ N.target p.1 = v ∧ p.2 ∈ N.lengths p.1}

/-- A weighted DAG has the NELP (no equally long paths) property when no two distinct weighted paths
with the same endpoints, each edge taken with one of its lengths, have the same total length (Pardi
and Scornavacca 2015, Definition 2). -/
def NELP {X : Type*} (N : WeightedDAG X) : Prop :=
  letI : Quiver (Fin N.vertexCount) := weightedQuiver N
  ∀ u v : Fin N.vertexCount,
    Function.Injective (Quiver.Path.addWeight
      (fun {a b} (e : (weightedQuiver N).Hom a b) => e.val.2) : Quiver.Path u v → ℝ)

/-- R1 at `v`: delete the funnel, keep every nonincident edge, and replace each incoming
edge by its composition with the unique outgoing edge. New parallel edges remain distinct. -/
def R1At {X : Type*} (N M : WeightedDAG X) (v : Fin N.vertexCount) : Prop :=
  (∃ e, N.target e = v) ∧
  ∃ out : Fin N.edgeCount, N.source out = v ∧
    (∀ e, N.source e = v → e = out) ∧
    ∃ vertex : Fin M.vertexCount ↪ Fin N.vertexCount,
      (∀ u, u ∈ Set.range vertex ↔ u ≠ v) ∧
      vertex M.root = N.root ∧
      (∀ x, vertex (M.leaf x) = N.leaf x) ∧
      ∃ edge : Fin M.edgeCount ≃
          ({e : Fin N.edgeCount // N.source e ≠ v ∧ N.target e ≠ v} ⊕
            {e : Fin N.edgeCount // N.target e = v}),
        ∀ e, match edge e with
        | .inl old =>
          vertex (M.source e) = N.source old.val ∧
          vertex (M.target e) = N.target old.val ∧ M.lengths e = N.lengths old.val
        | .inr incoming =>
          vertex (M.source e) = N.source incoming.val ∧
          vertex (M.target e) = N.target out ∧
          M.lengths e = Set.image2 (fun a b : ℝ => a + b)
            (N.lengths incoming.val) (N.lengths out)

/-- One funnel-suppression step. -/
def R1 {X : Type*} (N M : WeightedDAG X) : Prop :=
  ∃ v, R1At N M v

/-- R2 merges all edges of one parallel class, taking the union of their length sets. -/
def R2 {X : Type*} (N M : WeightedDAG X) : Prop :=
  ∃ u w : Fin N.vertexCount,
    (∃ e f : Fin N.edgeCount, e ≠ f ∧ N.source e = u ∧ N.target e = w ∧
      N.source f = u ∧ N.target f = w) ∧
    ∃ vertex : Fin M.vertexCount ≃ Fin N.vertexCount,
      vertex M.root = N.root ∧
      (∀ x, vertex (M.leaf x) = N.leaf x) ∧
      ∃ edge : Fin M.edgeCount ≃
          ({e : Fin N.edgeCount // ¬ (N.source e = u ∧ N.target e = w)} ⊕ Unit),
        ∀ e, match edge e with
        | .inl old =>
          vertex (M.source e) = N.source old.val ∧
          vertex (M.target e) = N.target old.val ∧ M.lengths e = N.lengths old.val
        | .inr _ =>
          vertex (M.source e) = u ∧ vertex (M.target e) = w ∧
          M.lengths e = ⋃ old : {e : Fin N.edgeCount // N.source e = u ∧ N.target e = w},
            N.lengths old.val

/-- An application of either reduction rule. -/
def Reduction {X : Type*} (N M : WeightedDAG X) : Prop :=
  R1 N M ∨ R2 N M

/-- A weighted tree has no reticulations or parallel edges and one length per edge. -/
def IsTree {X : Type*} (T : WeightedDAG X) : Prop :=
  (graph T).IsRootedTree T.root ∧ NoParallel T ∧
    ∀ e, (T.lengths e).Subsingleton

/-- Containment uses embeddings of vertices and edges, retaining the root and every taxon,
with each tree edge length chosen from the corresponding network edge. -/
def IsContained {X : Type*} (T N : WeightedDAG X) : Prop :=
  ∃ vertex : Fin T.vertexCount ↪ Fin N.vertexCount,
    ∃ edge : Fin T.edgeCount ↪ Fin N.edgeCount,
      vertex T.root = N.root ∧
      (∀ x, vertex (T.leaf x) = N.leaf x) ∧
      ∀ e, vertex (T.source e) = N.source (edge e) ∧
        vertex (T.target e) = N.target (edge e) ∧ T.lengths e ⊆ N.lengths (edge e)

/-- Displayed-tree suppression removes only vertices of indegree and outdegree one. -/
def TreeSuppression {X : Type*} (N M : WeightedDAG X) : Prop :=
  ∃ v, R1At N M v ∧ ∃! e, N.target e = v

/-- A displayed tree is a fully suppressed contained weighted tree, up to isomorphism. -/
def IsDisplayed {X : Type*} (N T : WeightedDAG X) : Prop :=
  IsTree T ∧ IsCanonical T ∧
    ∃ U V : WeightedDAG X, IsTree U ∧ IsContained U N ∧
      Relation.ReflTransGen TreeSuppression U V ∧ IsCanonical V ∧ Nonempty (Iso V T)

/-- Displayed weighted-tree families agree independently of vertex and edge indices. -/
def Indistinguishable {X : Type*} (N M : WeightedDAG X) : Prop :=
  ∀ T : WeightedDAG X, IsDisplayed N T ↔ IsDisplayed M T

/-- A canonical form is a funnel-free network with the same displayed weighted trees. -/
def IsCanonicalForm {X : Type*} (N C : Network X) : Prop :=
  IsCanonical C.val ∧ Indistinguishable N.val C.val

end

variable {X : Type*} {N M : WeightedDAG X}

private theorem noLoop (N : WeightedDAG X) (e : Fin N.edgeCount) : N.source e ≠ N.target e :=
  fun he => N.acyclic.irrefl _ ⟨e, rfl, he.symm⟩

-- Index a surviving edge by its original edge; a suppressed funnel reroutes its target.
private structure Supp (N M : WeightedDAG X) (v : Fin N.vertexCount) where
  out : Fin N.edgeCount
  outSrc : N.source out = v
  onlyOut : ∀ e, N.source e = v → e = out
  vert : Fin M.vertexCount ↪ Fin N.vertexCount
  keep : ∀ u, u ∈ Set.range vert ↔ u ≠ v
  root : vert M.root = N.root
  leaf : ∀ x, vert (M.leaf x) = N.leaf x
  edge : Fin M.edgeCount ↪ Fin N.edgeCount
  lookup : ∀ e, N.source e ≠ v → e ∈ Set.range edge
  src : ∀ a, vert (M.source a) = N.source (edge a)
  dst : ∀ a, vert (M.target a) = if N.target (edge a) = v then N.target out else N.target (edge a)
  len : ∀ a, M.lengths a = if N.target (edge a) = v then
    Set.image2 (fun x y : ℝ => x + y) (N.lengths (edge a)) (N.lengths out) else N.lengths (edge a)

private theorem mkSupp {v} (h : R1At N M v) : Nonempty (Supp N M v) := by
  classical
  obtain ⟨_, out, ho, uo, i, hr, hroot, hl, edges, spec⟩ := h
  let ori := Sum.elim (fun e : {e // N.source e ≠ v ∧ N.target e ≠ v} => e.val)
    (fun e : {e // N.target e = v} => e.val)
  have inj : Function.Injective ori := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (a.property.2 ((congrArg N.target h).trans b.property)).elim
    · exact (b.property.2 ((congrArg N.target h.symm).trans a.property)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  let em : Fin M.edgeCount ↪ Fin N.edgeCount := edges.toEmbedding.trans ⟨ori, inj⟩
  have sp (a) : i (M.source a) = N.source (em a) ∧
      i (M.target a) = (if N.target (em a) = v then N.target out else N.target (em a)) ∧
      M.lengths a = (if N.target (em a) = v then Set.image2 (fun x y : ℝ => x + y)
        (N.lengths (em a)) (N.lengths out) else N.lengths (em a)) := by
    specialize spec a
    cases he : edges a with
    | inl e =>
      have eq : em a = e.val := congrArg ori he
      rw [he] at spec
      simpa only [eq, ite_eq_right e.property.2] using spec
    | inr e =>
      have eq : em a = e.val := congrArg ori he
      rw [he] at spec
      simpa only [eq, ite_eq_left e.property] using spec
  refine ⟨⟨out, ho, uo, i, hr, hroot, hl, em, ?_, fun a => (sp a).1,
    fun a => (sp a).2.1, fun a => (sp a).2.2⟩⟩
  intro e hs
  by_cases ht : N.target e = v
  · exact ⟨edges.symm (.inr ⟨e, ht⟩), congrArg ori (edges.apply_symm_apply _)⟩
  · exact ⟨edges.symm (.inl ⟨e, hs, ht⟩), congrArg ori (edges.apply_symm_apply _)⟩

private theorem Supp.alive {v} (c : Supp N M v) (e) : c.edge e ≠ c.out := by
  intro he
  exact (c.keep _).mp ⟨M.source e, rfl⟩ ((c.src e).trans ((congrArg N.source he).trans c.outSrc))

private theorem r1_decreases (h : R1 N M) : M.edgeCount < N.edgeCount := by
  obtain ⟨v, step⟩ := h
  obtain ⟨c⟩ := mkSupp step
  have miss : ¬ Function.Surjective c.edge := fun surj => by
    obtain ⟨e, he⟩ := surj c.out
    exact c.alive e he
  simpa using Fintype.card_lt_of_injective_not_surjective _ c.edge.injective miss

private theorem r2_decreases (h : R2 N M) : M.edgeCount < N.edgeCount := by
  rcases h with ⟨u, w, ⟨e, e', hee', hes, het, hfs, hft⟩, _, _, _, edges, _⟩
  let f := Sum.elim (fun a : {a // ¬ (N.source a = u ∧ N.target a = w)} => a.val)
    (fun _ : Unit => e)
  have hinj : Function.Injective f := by
    rintro (i | i) (j | j) hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · exact (i.property ⟨(congrArg N.source hab).trans hes, (congrArg N.target hab).trans het⟩).elim
    · exact (j.property ⟨(congrArg N.source hab.symm).trans hes,
        (congrArg N.target hab.symm).trans het⟩).elim
    · rfl
  have hmiss : ¬ Function.Surjective (f ∘ edges) := by
    intro surj
    obtain ⟨a, ha⟩ := surj e'
    change f (edges a) = e' at ha
    revert ha
    rcases edges a with i | i <;> intro ha
    · exact i.property ⟨(congrArg N.source ha).trans hfs, (congrArg N.target ha).trans hft⟩
    · exact hee' ha
  simpa using Fintype.card_lt_of_injective_not_surjective _ (hinj.comp edges.injective) hmiss

private theorem existsTerminal (N : WeightedDAG X) : ∃ M : WeightedDAG X,
    Relation.ReflTransGen Reduction N M ∧ ∀ M', ¬ Reduction M M' := by
  have terminating : Relation.Terminating (Reduction (X := X)) :=
    Subrelation.wf (fun step => Or.elim step r1_decreases r2_decreases)
      (measure (WeightedDAG.edgeCount (X := X))).wf
  obtain ⟨M, path, normal⟩ := terminating.to_normalizing N
  exact ⟨M, path, (Relation.normal_iff _ _).mp normal⟩

-- Construct a reduction from a projection on vertices. An old edge projects to
-- a walk of length zero or one, and every new edge lifts to a nonempty old walk.
private def mkReduced (N : WeightedDAG X) {m n : ℕ}
    (i : Fin m ↪ Fin N.vertexCount) (p : Fin N.vertexCount → Fin m)
    (pi : ∀ v, p (i v) = v) (hr : i (p N.root) = N.root) (hl : ∀ x, i (p (N.leaf x)) = N.leaf x)
    (s t : Fin n → Fin m) (l : Fin n → Set ℝ) (hne : ∀ e, (l e).Nonempty)
    (hpos : ∀ e d, d ∈ l e → 0 < d)
    (ho : ∀ v, (∃ e, N.source e = i v) ↔ ∃ e, s e = v)
    (liftEdge : ∀ e, Relation.TransGen (graph N).Adj (i (s e)) (i (t e)))
    (projectEdge : ∀ e, p (N.source e) = p (N.target e) ∨
      ∃ a, s a = p (N.source e) ∧ t a = p (N.target e)) : WeightedDAG X where
  vertexCount := m
  edgeCount := n
  source := s
  target := t
  root := p N.root
  leaf := ⟨p ∘ N.leaf, fun {x y} h => N.leaf.injective <|
    (hl x).symm.trans ((congrArg i h).trans (hl y))⟩
  leaves v := by
    constructor
    · rintro ⟨x, rfl⟩ e he
      obtain ⟨f, hf⟩ := (ho _).mpr ⟨e, he⟩
      exact (N.leaves _).mp ⟨x, hl x |>.symm⟩ f hf
    · intro h
      have h' : ∀ e, N.source e ≠ i v := fun e he => by
        obtain ⟨a, ha⟩ := (ho _).mp ⟨e, he⟩
        exact h a ha
      obtain ⟨x, hx⟩ := (N.leaves _).mpr h'
      exact ⟨x, (congrArg p hx).trans (pi v)⟩
  lengths := l
  lengths_nonempty := hne
  lengths_positive := hpos
  acyclic v h := by
    apply N.acyclic (i v)
    exact h.lift' i (fun _ _ ⟨e, hs, ht⟩ => hs ▸ ht ▸ liftEdge e)
  root_source e he := by
    have h := liftEdge e
    rw [he, hr] at h
    obtain ⟨_, _, f, _, hf⟩ := Relation.TransGen.tail'_iff.mp h
    exact N.root_source f hf
  reachable v := by
    rw [← pi v]
    refine (N.reachable (i v)).lift' p ?_
    rintro _ _ ⟨f, rfl, rfl⟩
    rcases projectEdge f with he | he
    · rw [Function.onFun, he]
    · exact .single he

private theorem existsR2 (h : ¬ NoParallel N) : ∃ M, R2 N M := by
  classical
  unfold NoParallel Function.Injective at h
  push Not at h
  obtain ⟨e, f, hpair, hne⟩ := h
  obtain ⟨hs, ht⟩ := Prod.mk.inj hpair
  let P := fun a => N.source a = N.source e ∧ N.target a = N.target e
  let E := {a // ¬ P a} ⊕ Unit
  let idx := (Fintype.equivFin E).symm
  let rep : E → Fin N.edgeCount := Sum.elim Subtype.val (fun _ => e)
  let lab : E → Set ℝ := Sum.elim (fun a => N.lengths a.val)
    (fun _ => ⋃ a : {a // P a}, N.lengths a.val)
  have witness : P e := ⟨rfl, rfl⟩
  have nonempty : ∀ a, (lab a).Nonempty := by
    rintro (a | _)
    · exact N.lengths_nonempty a.val
    · obtain ⟨d, hd⟩ := N.lengths_nonempty e
      exact ⟨d, Set.mem_iUnion.mpr ⟨⟨e, witness⟩, hd⟩⟩
  have positive : ∀ a d, d ∈ lab a → 0 < d := by
    rintro (a | _) d hd
    · exact N.lengths_positive _ _ hd
    · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hd
      exact N.lengths_positive b.val d hb
  have repr (a) : ∃ b, N.source (rep (idx b)) = N.source a ∧
      N.target (rep (idx b)) = N.target a := by
    by_cases ha : P a
    · exact ⟨idx.symm (.inr ()), by simpa [rep] using ha.1.symm,
        by simpa [rep] using ha.2.symm⟩
    · exact ⟨idx.symm (.inl ⟨a, ha⟩), by simp [rep], by simp [rep]⟩
  let M := mkReduced N (Function.Embedding.refl _) id (fun _ => rfl) rfl (fun _ => rfl)
    (N.source ∘ rep ∘ idx) (N.target ∘ rep ∘ idx) (lab ∘ idx)
    (fun a => nonempty (idx a)) (fun a => positive (idx a)) (by
      intro v
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨b, hb, _⟩ := repr a
        exact ⟨b, hb⟩
      · rintro ⟨b, rfl⟩
        exact ⟨rep (idx b), rfl⟩) (fun a => .single ⟨rep (idx a), rfl, rfl⟩)
    (fun a => Or.inr (repr a))
  refine ⟨M, _, _, ⟨e, f, hne, rfl, rfl, hs.symm, ht.symm⟩,
    Equiv.refl _, rfl, fun _ => rfl, idx, ?_⟩
  intro a
  have hs' : M.source a = N.source (rep (idx a)) := rfl
  have ht' : M.target a = N.target (rep (idx a)) := rfl
  have hl' : M.lengths a = lab (idx a) := rfl
  cases ha : idx a <;> rw [ha] at hs' ht' hl' <;> exact ⟨hs', ht', hl'⟩

private theorem existsR1At {v : Fin N.vertexCount} (hf : IsFunnel N v) : ∃ M, R1At N M v := by
  classical
  obtain ⟨hin, out, hout, uniq⟩ := hf
  have hout' : N.target out ≠ v := fun h => noLoop N out (hout.trans h.symm)
  have hroot : N.root ≠ v := by
    obtain ⟨e, he⟩ := hin
    exact fun hr => N.root_source e (he.trans hr.symm)
  have hleaf (x) : N.leaf x ≠ v := fun h => (N.leaves _).mp ⟨x, rfl⟩ out (hout.trans h.symm)
  let V := {w : Fin N.vertexCount // w ≠ v}
  let vid := Fintype.equivFin V
  let i := vid.symm.toEmbedding.trans (Function.Embedding.subtype (· ≠ v))
  let p := fun w => vid (if h : w = v then ⟨N.target out, hout'⟩ else ⟨w, h⟩)
  have ine (z) : i z ≠ v := (vid.symm z).property
  have ip (w) (h : w ≠ v) : i (p w) = w := by
    change (vid.symm (p w)).val = w
    simp [p, h]
  have pi (z) : p (i z) = z := i.injective (ip _ (ine z))
  have pv : p v = p (N.target out) := by simp [p, hout']
  let O := {e : Fin N.edgeCount // N.source e ≠ v ∧ N.target e ≠ v}
  let I := {e : Fin N.edgeCount // N.target e = v}
  let idx := (Fintype.equivFin (O ⊕ I)).symm
  let old : O ⊕ I → Fin N.edgeCount := Sum.elim Subtype.val Subtype.val
  let dst : O ⊕ I → Fin N.vertexCount := Sum.elim (N.target ∘ Subtype.val) (fun _ => N.target out)
  let lab : O ⊕ I → Set ℝ := Sum.elim (N.lengths ∘ Subtype.val)
    (fun a => Set.image2 (fun x y : ℝ => x + y) (N.lengths a.val) (N.lengths out))
  have ds (a) : N.source (old a) ≠ v := by
    cases a with
    | inl b => exact b.property.1
    | inr b => exact fun h => noLoop N b.val (h.trans b.property.symm)
  have dt (a) : dst a ≠ v := by
    cases a with
    | inl b => exact b.property.2
    | inr b => exact hout'
  have nonempty : ∀ a, (lab a).Nonempty := by
    rintro (a | a)
    · exact N.lengths_nonempty a.val
    · exact (N.lengths_nonempty a.val).image2 (N.lengths_nonempty out)
  have positive : ∀ a d, d ∈ lab a → 0 < d := by
    rintro (a | a) d hd
    · exact N.lengths_positive _ _ hd
    · obtain ⟨x, hx, y, hy, rfl⟩ := hd
      exact add_pos (N.lengths_positive _ _ hx) (N.lengths_positive _ _ hy)
  have repr (e) (he : N.source e ≠ v) :
      ∃ a, old (idx a) = e ∧ p (dst (idx a)) = p (N.target e) := by
    by_cases h : N.target e = v
    · refine ⟨idx.symm (.inr ⟨e, h⟩), by simp [old], ?_⟩
      simpa [dst, h] using pv.symm
    · exact ⟨idx.symm (.inl ⟨e, he, h⟩), by simp [old], by simp [dst]⟩
  let s := fun a => p (N.source (old (idx a)))
  let t := fun a => p (dst (idx a))
  have hs (a) : i (s a) = N.source (old (idx a)) := ip _ (ds _)
  have ht (a) : i (t a) = dst (idx a) := ip _ (dt _)
  have liftEdge (a) : Relation.TransGen (graph N).Adj (i (s a)) (i (t a)) := by
    rw [hs, ht]
    cases idx a with
    | inl b => exact .single ⟨b.val, rfl, rfl⟩
    | inr b =>
      exact (Relation.TransGen.single (r := (graph N).Adj) ⟨b.val, rfl, b.property⟩).tail
        ⟨out, hout, rfl⟩
  let M := mkReduced N i p pi (ip _ hroot) (fun x => ip _ (hleaf x)) s t (lab ∘ idx)
    (fun a => nonempty (idx a)) (fun a => positive (idx a)) (by
      intro z
      constructor
      · rintro ⟨e, he⟩
        obtain ⟨a, ha, _⟩ := repr e (he ▸ ine z)
        exact ⟨a, ((hs a).trans ((congrArg N.source ha).trans he)) |> i.injective⟩
      · rintro ⟨a, rfl⟩
        exact ⟨_, (hs a).symm⟩) liftEdge (by
      intro e
      by_cases he : N.source e = v
      · obtain rfl := uniq e he
        exact Or.inl (he ▸ pv)
      · obtain ⟨a, ha, hb⟩ := repr e he
        exact Or.inr ⟨a, congrArg (p ∘ N.source) ha, hb⟩)
  refine ⟨M, hin, out, hout, uniq, i, ?_, ip _ hroot, fun x => ip _ (hleaf x), idx, ?_⟩
  · intro w
    exact ⟨fun ⟨a, ha⟩ => ha ▸ ine a, fun h => ⟨p w, ip w h⟩⟩
  · intro a
    have hs' : i (M.source a) = N.source (old (idx a)) := hs a
    have ht' : i (M.target a) = dst (idx a) := ht a
    have hl' : M.lengths a = lab (idx a) := rfl
    cases ha : idx a <;> rw [ha] at hs' ht' hl' <;> exact ⟨hs', ht', hl'⟩

private theorem terminal_iff (N : WeightedDAG X) :
    (∀ M : WeightedDAG X, ¬ Reduction N M) ↔ IsCanonical N ∧ NoParallel N := by
  constructor
  · intro done
    constructor
    · intro v hf
      obtain ⟨M, step⟩ := existsR1At hf
      exact done M (.inl ⟨v, step⟩)
    · by_contra hp
      obtain ⟨M, step⟩ := existsR2 hp
      exact done M (.inr step)
  · rintro ⟨hc, hp⟩ M (⟨v, hi, out, hs, hu, _⟩ | ⟨_, _, ⟨e, f, hef, hs, ht, hs', ht'⟩, _⟩)
    · exact hc v ⟨hi, out, hs, hu⟩
    · exact hef (hp (Prod.ext (hs.trans hs'.symm) (ht.trans ht'.symm)))

private theorem existsCanonicalTerminal (N : WeightedDAG X) : ∃ C : Network X,
    IsCanonical C.val ∧ Relation.ReflTransGen Reduction N C.val ∧
      ∀ M, ¬ Reduction C.val M := by
  obtain ⟨M, path, done⟩ := existsTerminal N
  obtain ⟨hc, hp⟩ := (terminal_iff M).mp done
  exact ⟨⟨M, hp⟩, hc, path, done⟩

private abbrev WPath (N : WeightedDAG X) := @Quiver.Path _ (weightedQuiver N)
private abbrev WArrow (N : WeightedDAG X) := (weightedQuiver N).Hom
private abbrev Token (N : WeightedDAG X) := Fin N.edgeCount × ℝ
private abbrev total {a b} (p : WPath N a b) :=
  letI _instWeighted : Quiver (Fin N.vertexCount) := weightedQuiver N
  Quiver.Path.addWeight (fun {_ _} (e : WArrow N _ _) => e.val.2) p

-- Record the last edge first, retaining both its identity and its chosen length.
private def word {a b} (p : WPath N a b) : List (Token N) :=
  letI _instWeighted : Quiver (Fin N.vertexCount) := weightedQuiver N
  match p with
  | .nil => []
  | .cons q e => e.val :: word q

private theorem word_injective {a b} : Function.Injective (word (N := N) (a := a) (b := b)) := by
  intro p
  induction p with
  | nil => rintro (_ | ⟨q, f⟩) h <;> cases h; rfl
  | cons p e ih =>
    rintro (_ | ⟨q, f⟩) h
    · cases h
    · obtain ⟨he, hw⟩ := List.cons.inj h
      obtain rfl := e.property.1.symm.trans ((congrArg (N.source ∘ Prod.fst) he).trans f.property.1)
      obtain rfl := ih hw
      obtain rfl := Subtype.ext he
      rfl

private theorem nelp_transfer (v : Fin M.vertexCount → Fin N.vertexCount)
    (decode : List (Token N) → List (Token M)) (h0 : decode [] = [])
    (extend : ∀ {a b c} (q : WPath N (v a) (v b)) (e : WArrow M b c),
      ∃ r : WPath N (v a) (v c), total r = total q + e.val.2 ∧
        decode (word r) = e.val :: decode (word q)) (hn : NELP N) : NELP M := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  have liftPath {a b} (p : WPath M a b) : ∃ q : WPath N (v a) (v b),
      total q = total p ∧ decode (word q) = word p := by
    induction p with
    | nil => exact ⟨.nil, by simp [total], h0⟩
    | cons p e ih =>
      obtain ⟨q, hq, hw⟩ := ih
      obtain ⟨r, hr, hd⟩ := extend q e
      refine ⟨r, ?_, hd.trans (congrArg (e.val :: ·) hw)⟩
      simpa only [total, Quiver.Path.addWeight_cons] using hr.trans (congrArg (· + e.val.2) hq)
  intro a b p p' h
  obtain ⟨q, hq, hw⟩ := liftPath p
  obtain ⟨q', hq', hw'⟩ := liftPath p'
  obtain rfl := hn _ _ (hq.trans (h.trans hq'.symm))
  exact word_injective (hw.symm.trans hw')

private theorem nelp_of_r2 (step : R2 N M) (hn : NELP N) : NELP M := by
  classical
  obtain ⟨u, w, _, v, _, _, edges, spec⟩ := step
  let P := fun e => N.source e = u ∧ N.target e = w
  let project := fun e => edges.symm (if h : P e then .inr () else .inl ⟨e, h⟩)
  have back (e) (l) (hl : l ∈ M.lengths e) : ∃ a, N.source a = v (M.source e) ∧
      N.target a = v (M.target e) ∧ l ∈ N.lengths a ∧ project a = e := by
    specialize spec e
    cases he : edges e with
    | inl old =>
      rw [he] at spec
      obtain ⟨hs, ht, hw⟩ := spec
      exact ⟨old.val, hs.symm, ht.symm, hw ▸ hl,
        by simp [project, show ¬ P old.val from old.property, ← he]⟩
    | inr one =>
      rw [he] at spec
      obtain ⟨hs, ht, hw⟩ := spec
      rw [hw] at hl
      obtain ⟨old, hl⟩ := Set.mem_iUnion.mp hl
      exact ⟨old.val, old.property.1.trans hs.symm, old.property.2.trans ht.symm, hl,
        by cases one; simp [project, show P old.val from old.property, ← he]⟩
  let decode (xs : List (Token N)) := xs.map (fun a => (project a.1, a.2))
  apply nelp_transfer v decode rfl _ hn
  intro a b c q e
  obtain ⟨f, hs, ht, hf, hproj⟩ := back _ _ e.property.2.2
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  let lift : WArrow N (v b) (v c) := ⟨⟨f, e.val.2⟩,
    hs.trans (congrArg v e.property.1), ht.trans (congrArg v e.property.2.1), hf⟩
  exact ⟨q.cons lift, by simp [total, lift], by simp [decode, word, lift, hproj]⟩

-- Decode a lifted path, reading backward. The outgoing edge of the removed
-- funnel marks a two-edge block, so the split between successive blocks is unique.
private def decodeFunnel (v : Fin N.vertexCount) (out : Fin N.edgeCount)
    (index : ({e : Fin N.edgeCount // N.source e ≠ v ∧ N.target e ≠ v} ⊕
      {e : Fin N.edgeCount // N.target e = v}) → Fin M.edgeCount) :
    List (Token N) → List (Token M)
  | [] => []
  | a :: xs =>
    if h : N.source a.1 ≠ v ∧ N.target a.1 ≠ v then
      (index (.inl ⟨a.1, h⟩), a.2) :: decodeFunnel v out index xs
    else if a.1 = out then match xs with
      | b :: bs => if k : N.target b.1 = v then
          (index (.inr ⟨b.1, k⟩), b.2 + a.2) :: decodeFunnel v out index bs else []
      | [] => []
    else []

private theorem nelp_of_r1 (step : R1 N M) (hn : NELP N) : NELP M := by
  obtain ⟨v, _, out, hout, _, i, _, _, _, edges, spec⟩ := step
  apply nelp_transfer i (decodeFunnel v out edges.symm) rfl _ hn
  intro a b c q e
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  obtain ⟨⟨f, l⟩, hs, ht, hl⟩ := e
  specialize spec f
  cases he : edges f with
  | inl old =>
    rw [he] at spec
    obtain ⟨hs', ht', hlen⟩ := spec
    let g : WArrow N (i b) (i c) := ⟨(old.val, l), hs'.symm.trans (congrArg i hs),
      ht'.symm.trans (congrArg i ht), hlen ▸ hl⟩
    refine ⟨q.cons g, by simp [total, g], ?_⟩
    change decodeFunnel v out edges.symm ((old.val, l) :: word q) = _
    rw [decodeFunnel.eq_def]
    simp [old.property, ← he]
  | inr incoming =>
    rw [he] at spec
    obtain ⟨hs', ht', hlen⟩ := spec
    rw [hlen] at hl
    obtain ⟨d, hd, d', hd', rfl⟩ := hl
    let g : WArrow N (i b) v :=
      ⟨(incoming.val, d), hs'.symm.trans (congrArg i hs), incoming.property, hd⟩
    let g' : WArrow N v (i c) := ⟨(out, d'), hout, ht'.symm.trans (congrArg i ht), hd'⟩
    refine ⟨(q.cons g).cons g', by simp [total, g, g', add_assoc], ?_⟩
    change decodeFunnel v out edges.symm ((out, d') :: (incoming.val, d) :: word q) = _
    rw [decodeFunnel]
    simp [hout, incoming.property, ← he]

private theorem nelp_of_reductions (path : Relation.ReflTransGen Reduction N M) :
    NELP N → NELP M := by
  intro hn
  induction path with
  | refl => exact hn
  | tail _ step ih => exact step.elim (nelp_of_r1 · ih) (nelp_of_r2 · ih)

variable {T : WeightedDAG X}

-- In a simple tree, edge injectivity follows from vertex injectivity and incidence.
-- Each nonempty subsingleton length set is specified by any one of its members.
private theorem tree_contained_iff (ht : IsTree T) : IsContained T N ↔
    ∃ v : Fin T.vertexCount ↪ Fin N.vertexCount,
      v T.root = N.root ∧ (∀ x, v (T.leaf x) = N.leaf x) ∧
      ∀ e, ∀ l ∈ T.lengths e, ∃ f, v (T.source e) = N.source f ∧
        v (T.target e) = N.target f ∧ l ∈ N.lengths f := by
  classical
  constructor
  · rintro ⟨v, edge, hr, hl, spec⟩
    exact ⟨v, hr, hl, fun e l he => ⟨edge e, (spec e).1, (spec e).2.1, (spec e).2.2 he⟩⟩
  · rintro ⟨v, hr, hl, each⟩
    choose w hw using T.lengths_nonempty
    choose f hs ht' hf using fun e => each e (w e) (hw e)
    have inj : Function.Injective f := by
      intro e e' h
      exact ht.2.1 (Prod.ext (v.injective ((hs e).trans ((congrArg N.source h).trans (hs e').symm)))
        (v.injective ((ht' e).trans ((congrArg N.target h).trans (ht' e').symm))))
    exact ⟨v, ⟨f, inj⟩, hr, hl, fun e => ⟨hs e, ht' e, fun _ h => ht.2.2 e h (hw e) ▸ hf e⟩⟩

private def permits (N : WeightedDAG X) (a b : Fin N.vertexCount) (l : ℝ) : Prop :=
  ∃ e, a = N.source e ∧ b = N.target e ∧ l ∈ N.lengths e

private theorem display_of_permits (v : Fin M.vertexCount ≃ Fin N.vertexCount)
    (hr : v M.root = N.root) (hl : ∀ x, v (M.leaf x) = N.leaf x)
    (hp : ∀ a b l, permits M a b l ↔ permits N (v a) (v b) l) : Indistinguishable N M := by
  have cont {U : WeightedDAG X} (h : IsTree U) : IsContained U N ↔ IsContained U M := by
    rw [tree_contained_iff h, tree_contained_iff h]
    constructor
    · rintro ⟨p, hroot, hleaf, hs⟩
      refine ⟨p.trans v.symm.toEmbedding, v.injective ?_, fun x => v.injective ?_, ?_⟩
      · simpa using hroot.trans hr.symm
      · simpa using (hleaf x).trans (hl x).symm
      · intro e l hw
        apply (hp _ _ _).mpr
        simpa [permits] using hs e l hw
    · rintro ⟨p, hroot, hleaf, hs⟩
      exact ⟨p.trans v.toEmbedding, (congrArg v hroot).trans hr,
        fun x => (congrArg v (hleaf x)).trans (hl x), fun e l hw => (hp _ _ _).mp (hs e l hw)⟩
  intro D
  constructor <;> rintro ⟨ht, hc, U, V, hU, hC, rest⟩
  · exact ⟨ht, hc, U, V, hU, (cont hU).mp hC, rest⟩
  · exact ⟨ht, hc, U, V, hU, (cont hU).mpr hC, rest⟩

private theorem display_of_iso (i : Iso N M) : Indistinguishable N M := by
  apply display_of_permits i.vertex.symm
  · exact i.vertex.symm_apply_eq.mpr i.root.symm
  · exact fun x => i.vertex.symm_apply_eq.mpr (i.leaf x).symm
  intro a b l
  constructor
  · rintro ⟨e, rfl, rfl, h⟩
    obtain ⟨f, rfl⟩ := i.edge.surjective e
    exact ⟨f, i.vertex.symm_apply_eq.mpr (i.source f).symm,
      i.vertex.symm_apply_eq.mpr (i.target f).symm, i.lengths f ▸ h⟩
  · rintro ⟨f, hs, ht, h⟩
    exact ⟨i.edge f, (i.vertex.symm_apply_eq.mp hs).trans (i.source f),
      (i.vertex.symm_apply_eq.mp ht).trans (i.target f), i.lengths f ▸ h⟩

private theorem display_of_r2 (step : R2 N M) : Indistinguishable N M := by
  obtain ⟨u, w, _, v, hr, hl, edges, spec⟩ := step
  apply display_of_permits v hr hl
  intro a b l
  constructor
  · rintro ⟨e, rfl, rfl, h⟩
    specialize spec e
    cases he : edges e with
    | inl old =>
      rw [he] at spec
      exact ⟨old.val, spec.1, spec.2.1, spec.2.2 ▸ h⟩
    | inr _ =>
      rw [he] at spec
      rw [spec.2.2] at h
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp h
      exact ⟨f.val, spec.1.trans f.property.1.symm, spec.2.1.trans f.property.2.symm, hf⟩
  · rintro ⟨e, hs, ht, he⟩
    by_cases h : N.source e = u ∧ N.target e = w
    · let f := edges.symm (.inr ())
      have hsp := spec f
      rw [show edges f = .inr () from edges.apply_symm_apply _] at hsp
      exact ⟨f, v.injective ((hs.trans h.1).trans hsp.1.symm),
        v.injective ((ht.trans h.2).trans hsp.2.1.symm), hsp.2.2 ▸ Set.mem_iUnion.mpr ⟨⟨e, h⟩, he⟩⟩
    · let f := edges.symm (.inl ⟨e, h⟩)
      have hsp := spec f
      rw [show edges f = .inl ⟨e, h⟩ from edges.apply_symm_apply _] at hsp
      exact ⟨f, v.injective (hs.trans hsp.1.symm), v.injective (ht.trans hsp.2.1.symm),
        hsp.2.2 ▸ he⟩

-- Subdividing a tree edge lifts a contained tree back through funnel suppression.
private theorem target_inj_tree (ht : IsTree T) : Function.Injective T.target := by
  intro e f h
  obtain ⟨_, _, hp⟩ := ht.1.2.2.1 (T.target e) (T.root_source e)
  exact ht.2.1 (Prod.ext ((hp _ ⟨e, rfl, rfl⟩).trans (hp _ ⟨f, rfl, h.symm⟩).symm) h)

private theorem tree_of_target_inj (h : Function.Injective T.target)
    (hl : ∀ e, (T.lengths e).Subsingleton) : IsTree T := by
  refine ⟨⟨T.acyclic, ?_, ?_, T.reachable⟩, fun _ _ he => h (Prod.mk.inj he).2, hl⟩
  · rintro _ ⟨e, _, he⟩
    exact T.root_source e he
  · intro v hv
    obtain he | hp := Relation.reflTransGen_iff_eq_or_transGen.mp (T.reachable v)
    · exact (hv he).elim
    obtain ⟨_, _, e, _, ht⟩ := Relation.TransGen.tail'_iff.mp hp
    exact ⟨T.source e, ⟨e, rfl, ht⟩, fun _ ⟨f, hs, ht'⟩ =>
        hs.symm.trans (congrArg T.source (h (ht'.trans ht.symm)))⟩

private theorem subdivide_contained (htree : IsTree T) (p : Fin T.vertexCount ↪ Fin N.vertexCount)
    (hr : p T.root = N.root) (hl : ∀ x, p (T.leaf x) = N.leaf x)
    (v : Fin N.vertexCount) (fresh : ∀ z, p z ≠ v) (k : Fin T.edgeCount) (d d' : ℝ)
    (len : T.lengths k = {d + d'})
    (first : permits N (p (T.source k)) v d) (last : permits N v (p (T.target k)) d')
    (rest : ∀ e, e ≠ k → ∀ l ∈ T.lengths e, permits N (p (T.source e)) (p (T.target e)) l) :
    ∃ U, IsTree U ∧ IsContained U N ∧ TreeSuppression U T := by
  classical
  let s : Fin (T.edgeCount + 1) → Fin (T.vertexCount + 1) :=
      Fin.cases 0 (fun e => (T.source e).succ)
  let t : Fin (T.edgeCount + 1) → Fin (T.vertexCount + 1) :=
    Fin.cases (T.target k).succ (fun e => if e = k then 0 else (T.target e).succ)
  let w : Fin (T.edgeCount + 1) → Set ℝ :=
      Fin.cases {d'} (fun e => if e = k then {d} else T.lengths e)
  let inc : Fin (T.vertexCount + 1) → Fin N.vertexCount := Fin.cases v p
  have incInj : Function.Injective inc := by
    intro a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [inc, fresh, Ne.symm (fresh _)]
  have wt (e) : (w e).Nonempty := by
    cases e using Fin.cases with
    | zero => exact ⟨d', rfl⟩
    | succ e => by_cases h : e = k <;> simp [w, h, T.lengths_nonempty]
  have wt1 (e) : (w e).Subsingleton := by
    cases e using Fin.cases with
    | zero => exact Set.subsingleton_singleton
    | succ e => by_cases h : e = k <;> simp [w, h, Set.subsingleton_singleton, htree.2.2]
  have ok (e) : ∀ l ∈ w e, permits N (inc (s e)) (inc (t e)) l := by
    cases e using Fin.cases with
    | zero => intro _ h; exact (Set.mem_singleton_iff.mp h) ▸ last
    | succ e =>
      by_cases he : e = k
      · subst e
        simpa [w, s, t, inc] using first
      · simpa [w, s, t, inc, he] using rest e he
  have incidence (e) : (graph N).Adj (inc (s e)) (inc (t e)) := by
    obtain ⟨l, hw⟩ := wt e
    obtain ⟨f, hs, ht, _⟩ := ok e l hw
    exact ⟨f, hs.symm, ht.symm⟩
  let G : Digraph (Fin (T.vertexCount + 1)) := ⟨fun a b => ∃ e, s e = a ∧ t e = b⟩
  have paths (z) : Relation.ReflTransGen G.Adj T.root.succ (Fin.succ z) := by
    refine (T.reachable z).lift' Fin.succ ?_
    rintro _ _ ⟨e, rfl, rfl⟩
    by_cases h : e = k
    · subst e
      exact (Relation.ReflTransGen.single (r := G.Adj) (b := 0) ⟨k.succ, rfl, by simp [t]⟩).tail
        ⟨0, rfl, rfl⟩
    · exact .single ⟨e.succ, rfl, by simp [t, h]⟩
  have treeInj := target_inj_tree htree
  have ts (e : Fin T.edgeCount) : t e.succ ≠ t 0 := by
    by_cases he : e = k
    · simpa only [t, Fin.cases_succ, Fin.cases_zero, ite_eq_left he] using
        (Ne.symm (Fin.succ_ne_zero (T.target k)))
    · simpa only [t, Fin.cases_succ, Fin.cases_zero, ite_eq_right he] using
        (fun h => he (treeInj (Fin.succ_inj.mp h)) : (T.target e).succ ≠ (T.target k).succ)
  have targetInj : Function.Injective t := by
    intro a b h
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ f => exact (ts f h.symm).elim
    | succ e =>
      cases b using Fin.cases with
      | zero => exact (ts e h).elim
      | succ f =>
        by_cases he : e = k <;> by_cases hf : f = k
        · exact congrArg Fin.succ (he.trans hf.symm)
        · exact (Fin.succ_ne_zero (T.target f) (by simpa [t, he, hf] using h.symm)).elim
        · simp [t, he, hf] at h
        · exact congrArg Fin.succ (treeInj (by simpa [t, he, hf] using h))
  let U : WeightedDAG X := {
    vertexCount := T.vertexCount + 1
    edgeCount := T.edgeCount + 1
    source := s
    target := t
    root := T.root.succ
    leaf := T.leaf.trans ⟨Fin.succ, Fin.succ_injective _⟩
    leaves := by
      intro z
      cases z using Fin.cases with
      | zero =>
        constructor
        · rintro ⟨x, hx⟩
          exact (Fin.succ_ne_zero _ hx).elim
        · intro hh
          exact (hh 0 rfl).elim
      | succ z =>
        change (∃ x, (T.leaf x).succ = z.succ) ↔ _
        simp only [Fin.succ_inj]
        rw [show (∃ x, T.leaf x = z) ↔ _ from T.leaves z]
        constructor
        · intro old e
          cases e using Fin.cases with
          | zero => exact Ne.symm (Fin.succ_ne_zero _)
          | succ e => exact fun h => old e (Fin.succ_inj.mp h)
        · exact fun hh e h => hh e.succ (congrArg Fin.succ h)
    lengths := w
    lengths_nonempty := wt
    lengths_positive := by
      intro e l hh
      obtain ⟨f, _, _, hf⟩ := ok e l hh
      exact N.lengths_positive f l hf
    acyclic := fun z h => N.acyclic (inc z)
        (h.lift inc (fun _ _ ⟨e, hs, ht⟩ => hs ▸ ht ▸ incidence e))
    root_source := by
      intro e he
      obtain ⟨f, _, hf⟩ := incidence e
      exact N.root_source f (hf.trans (congrArg inc he) |>.trans hr)
    reachable := by
      intro z
      cases z using Fin.cases with
      | zero => exact (paths (T.source k)).tail ⟨k.succ, rfl, by simp [t]⟩
      | succ z => exact paths z }
  have hU : IsTree U := tree_of_target_inj targetInj wt1
  have cont : IsContained U N := by
    let l e := (wt e).choose
    have hlen e := (wt e).choose_spec
    choose dest hs ht hw using fun e => ok e (l e) (hlen e)
    have inj : Function.Injective dest := by
      intro e f he
      exact targetInj (incInj ((ht e).trans ((congrArg N.target he).trans (ht f).symm)))
    exact ⟨⟨inc, incInj⟩, ⟨dest, inj⟩, hr, hl, fun e => ⟨hs e, ht e,
      fun _ h => (wt1 e h (hlen e)) ▸ hw e⟩⟩
  let extra : Fin U.vertexCount := (0 : Fin (T.vertexCount + 1))
  have hk : t k.succ = extra := by simp [t, extra]
  have htreduce : R1At U T extra := by
    let old := {e : Fin U.edgeCount // U.source e ≠ extra ∧ U.target e ≠ extra}
    let via := {e : Fin U.edgeCount // U.target e = extra}
    let index (e : Fin T.edgeCount) : old ⊕ via := if he : e = k then
      .inr ⟨e.succ, he ▸ hk⟩ else .inl ⟨e.succ, Fin.succ_ne_zero _, by simp [U, t, he, extra]⟩
    have orig (e) : (index e).elim Subtype.val Subtype.val = e.succ := by
      by_cases he : e = k <;> simp [index, he]
    have bij : Function.Bijective index := by
      constructor
      · intro e f hef
        exact Fin.succ_inj.mp ((orig e).symm.trans ((congrArg _ hef).trans (orig f)))
      · rintro (⟨e, hs, ht⟩ | ⟨e, ht⟩)
        · change s e ≠ extra at hs
          change t e ≠ extra at ht
          change Fin (T.edgeCount + 1) at e
          cases e using Fin.cases with
          | zero => exact (hs rfl).elim
          | succ e =>
            have ne : e ≠ k := fun he => ht (he ▸ hk)
            exact ⟨e, by simp [index, ne]⟩
        · change t e = extra at ht
          change Fin (T.edgeCount + 1) at e
          cases e using Fin.cases with
          | zero => exact (Fin.succ_ne_zero _ ht).elim
          | succ e =>
            by_cases he : e = k
            · exact ⟨e, by simp [index, he]⟩
            · simp [t, he, extra] at ht
    refine ⟨⟨k.succ, hk⟩, (0 : Fin (T.edgeCount + 1)), rfl, ?_,
      ⟨Fin.succ, Fin.succ_injective _⟩, ?_, rfl, fun _ => rfl,
      Equiv.ofBijective index bij, ?_⟩
    · intro e he
      change Fin (T.edgeCount + 1) at e
      cases e using Fin.cases with
      | zero => rfl
      | succ e => exact (Fin.succ_ne_zero _ he).elim
    · intro z
      change (∃ a, Fin.succ a = z) ↔ z ≠ (0 : Fin (T.vertexCount + 1))
      cases z using Fin.cases <;> simp
    · intro e
      simp only [Equiv.ofBijective_apply]
      by_cases he : e = k
      · subst e
        simp [index, U, w, t, s, len]
      · simp [index, U, w, t, s, he]
  exact ⟨U, hU, cont, extra, htreduce, k.succ, hk, fun e he => targetInj (he.trans hk.symm)⟩

private theorem displayed_before_r1 (step : R1 N M) (h : IsDisplayed M T) : IsDisplayed N T := by
  classical
  obtain ⟨tTree, tCanon, U, D, tree, ⟨vert, em, root, leaves, edgeSpec⟩, chain, canon, iso⟩ := h
  obtain ⟨v, _, out, hout, _, i, range, iroot, ileaves, edges, spec⟩ := step
  let p := vert.trans i
  have hr : p U.root = N.root := (congrArg i root).trans iroot
  have hl x : p (U.leaf x) = N.leaf x := (congrArg i (leaves x)).trans (ileaves x)
  have fresh (z) : p z ≠ v := (range _).mp ⟨vert z, rfl⟩
  let via e := ∃ f, edges (em e) = Sum.inr f
  have unchanged e (hv : ¬ via e) : ∀ l ∈ U.lengths e,
      permits N (p (U.source e)) (p (U.target e)) l := by
    have sp := spec (em e)
    obtain ⟨hs, ht, hw⟩ := edgeSpec e
    cases he : edges (em e) with
    | inr f => exact (hv ⟨f, he⟩).elim
    | inl f =>
      rw [he] at sp
      exact fun l h => ⟨f.val, (congrArg i hs).trans sp.1, (congrArg i ht).trans sp.2.1,
        sp.2.2 ▸ hw h⟩
  by_cases used : ∃ k, via k
  · obtain ⟨k, f, hfk⟩ := used
    have sp := spec (em k)
    rw [hfk] at sp
    obtain ⟨hs, ht, hw⟩ := edgeSpec k
    have tailEq : p (U.target k) = N.target out := (congrArg i ht).trans sp.2.1
    have unused (e) (hne : e ≠ k) : ¬ via e := by
      rintro ⟨f', he⟩
      have sp' := spec (em e)
      rw [he] at sp'
      exact hne (target_inj_tree tree (p.injective
        (((congrArg i (edgeSpec e).2.1).trans sp'.2.1).trans tailEq.symm)))
    obtain ⟨l, hlen⟩ := U.lengths_nonempty k
    have hlen' := hw hlen
    rw [sp.2.2] at hlen'
    obtain ⟨d, hd, d', hd', eq⟩ := hlen'
    have only : U.lengths k = {d + d'} := by
      ext x
      exact ⟨fun hx => (tree.2.2 k hx hlen).trans eq.symm,
          fun hx => (Set.mem_singleton_iff.mp hx).trans eq ▸ hlen⟩
    obtain ⟨B, hb, hc, first⟩ := subdivide_contained tree p hr hl v fresh k d d' only
      ⟨f.val, (congrArg i hs).trans sp.1, f.property.symm, hd⟩ ⟨out, hout.symm, tailEq, hd'⟩
      (fun e he => unchanged e (unused e he))
    exact ⟨tTree, tCanon, B, D, hb, hc, chain.head first, canon, iso⟩
  · exact ⟨tTree, tCanon, U, D, tree,
      (tree_contained_iff tree).mpr ⟨p, hr, hl, fun e => unchanged e (fun h => used ⟨e, h⟩)⟩,
      chain, canon, iso⟩

private theorem incoming_iff {v : Fin N.vertexCount} : (∃ e, N.target e = v) ↔ v ≠ N.root := by
  refine ⟨fun ⟨e, he⟩ => fun h => N.root_source e (he.trans h), fun hr => ?_⟩
  obtain he | hp := Relation.reflTransGen_iff_eq_or_transGen.mp (N.reachable v)
  · exact (hr he).elim
  obtain ⟨_, _, e, _, he⟩ := Relation.TransGen.tail'_iff.mp hp
  exact ⟨e, he⟩

private theorem Supp.funnel {v} (c : Supp N M v) (u) : IsFunnel M u ↔ IsFunnel N (c.vert u) := by
  have avoid : c.vert u ≠ v := (c.keep _).mp ⟨u, rfl⟩
  have corresponding (e) : M.source e = u ↔ N.source (c.edge e) = c.vert u := by
    rw [← c.src, c.vert.injective.eq_iff]
  have cover (e) (h : N.source e = c.vert u) := c.lookup e (h ▸ avoid)
  simp only [IsFunnel, incoming_iff, ne_eq, ← c.root, c.vert.injective.eq_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a, ha, huniq⟩
    refine ⟨c.edge a, (corresponding a).mp ha, ?_⟩
    rintro e he
    obtain ⟨a', rfl⟩ := cover e he
    exact congrArg c.edge (huniq a' ((corresponding a').mpr he))
  · rintro ⟨a, ha, huniq⟩
    obtain ⟨b, rfl⟩ := cover a ha
    exact ⟨b, (corresponding b).mpr ha,
        fun e h => c.edge.injective (huniq _ ((corresponding _).mp h))⟩

-- Follow an edge through funnels until its first nonsuppressible target.
private inductive Finish (N : WeightedDAG X) : Fin N.edgeCount → Fin N.vertexCount → ℝ → Prop where
  | stop (e) {d} : ¬ IsFunnel N (N.target e) → d ∈ N.lengths e → Finish N e (N.target e) d
  | next (e f) {z d l} : IsFunnel N (N.target e) → N.source f = N.target e → d ∈ N.lengths e →
      Finish N f z l → Finish N e z (d + l)

private theorem Finish.unique (ht : IsTree N) {e a b d l} (p : Finish N e a d) :
    Finish N e b l → a = b ∧ d = l := by
  induction p generalizing b l with
  | stop e nh hd =>
    rintro (⟨_, _, hl⟩ | ⟨_, _, hh, _, _, _⟩)
    · exact ⟨rfl, ht.2.2 _ hd hl⟩
    · exact (nh hh).elim
  | next e f h hf hd _ ih =>
    rintro (⟨_, nh, _⟩ | ⟨_, f', _, hf', hd', rest⟩)
    · exact (nh h).elim
    · obtain ⟨_, _, uniq⟩ := h.2
      obtain rfl := (uniq f hf).trans (uniq f' hf').symm
      obtain ⟨hz, hlen⟩ := ih rest
      exact ⟨hz, congrArg₂ (· + ·) (ht.2.2 _ hd hd') hlen⟩

private theorem Supp.finish {v} (c : Supp N M v) (hv : IsFunnel N v)
    {a z l} (p : Finish M a z l) : Finish N (c.edge a) (c.vert z) l := by
  induction p with
  | stop e nh hd =>
    have hh := fun hf => nh ((c.funnel _).mpr hf)
    have ht := c.dst e
    have hl := c.len e
    by_cases h : N.target (c.edge e) = v
    · rw [ite_eq_left h] at ht hl
      rw [ht] at hh ⊢
      rw [hl] at hd
      obtain ⟨d, hd, d', hd', rfl⟩ := hd
      exact .next _ c.out (by rwa [h]) (c.outSrc.trans h.symm) hd (.stop _ hh hd')
    · rw [ite_eq_right h] at ht hl
      rw [ht] at hh ⊢
      exact .stop _ hh (hl ▸ hd)
  | next e f hh hsrc hd rest ih =>
    have hh' := (c.funnel _).mp hh
    have hs := (c.src f).symm.trans (congrArg _ hsrc)
    have ht := c.dst e
    have hl := c.len e
    by_cases h : N.target (c.edge e) = v
    · rw [ite_eq_left h] at ht hl
      rw [ht] at hh' hs
      rw [hl] at hd
      obtain ⟨d, hd, d', hd', rfl⟩ := hd
      rw [add_assoc]
      exact .next _ c.out (by rwa [h]) (c.outSrc.trans h.symm) hd (.next _ _ hh' hs hd' ih)
    · rw [ite_eq_right h] at ht hl
      rw [ht] at hh' hs
      exact .next _ _ hh' hs (hl ▸ hd) ih

-- Track all surviving branch vertices and the lengths to the next branch or leaf.
private structure Collapse (A B : WeightedDAG X) where
  vert : Fin B.vertexCount ↪ Fin A.vertexCount
  root : vert B.root = A.root
  leaf : ∀ x, vert (B.leaf x) = A.leaf x
  important : ∀ z, ¬ IsFunnel A z → z ∈ Set.range vert
  funnel : ∀ z, IsFunnel B z ↔ IsFunnel A (vert z)
  edge : Fin B.edgeCount ↪ Fin A.edgeCount
  src : ∀ e, vert (B.source e) = A.source (edge e)
  lookup : ∀ e, A.source e ∈ Set.range vert → e ∈ Set.range edge
  finish : ∀ {e z l}, Finish B e z l → Finish A (edge e) (vert z) l

private def Collapse.refl (A : WeightedDAG X) : Collapse A A where
  vert := .refl _
  root := rfl
  leaf _ := rfl
  important z _ := ⟨z, rfl⟩
  funnel _ := Iff.rfl
  edge := .refl _
  src _ := rfl
  lookup e _ := ⟨e, rfl⟩
  finish p := p

private def Collapse.trans {A B C : WeightedDAG X} (f : Collapse A B) (g : Collapse B C) :
    Collapse A C where
  vert := g.vert.trans f.vert
  root := (congrArg f.vert g.root).trans f.root
  leaf x := (congrArg f.vert (g.leaf x)).trans (f.leaf x)
  important z nh := by
    obtain ⟨a, rfl⟩ := f.important z nh
    obtain ⟨b, rfl⟩ := g.important a (fun h => nh ((f.funnel _).mp h))
    exact ⟨b, rfl⟩
  funnel z := (g.funnel z).trans (f.funnel (g.vert z))
  edge := g.edge.trans f.edge
  src e := (congrArg f.vert (g.src e)).trans (f.src _)
  lookup e h := by
    obtain ⟨z, hz⟩ := h
    obtain ⟨a, rfl⟩ := f.lookup e ⟨g.vert z, hz⟩
    obtain ⟨b, rfl⟩ := g.lookup a ⟨z, f.vert.injective (hz.trans (f.src a).symm)⟩
    exact ⟨b, rfl⟩
  finish p := f.finish (g.finish p)

private theorem collapse_of_seq (h : Relation.ReflTransGen TreeSuppression N M) :
    Nonempty (Collapse N M) := by
  induction h with
  | refl => exact ⟨.refl _⟩
  | tail _ h ih =>
    obtain ⟨prev⟩ := ih
    obtain ⟨v, step, _⟩ := h
    obtain ⟨c⟩ := mkSupp step
    have hv : IsFunnel _ v := ⟨step.1, c.out, c.outSrc, c.onlyOut⟩
    exact ⟨prev.trans {
      vert := c.vert, root := c.root, leaf := c.leaf, edge := c.edge, src := c.src,
      important := fun z nh => (c.keep z).mpr (fun he => nh (he ▸ hv)), funnel := c.funnel,
      lookup := fun e ⟨z, hz⟩ => c.lookup e ((c.keep _).mp ⟨z, hz⟩), finish := c.finish hv }⟩

private theorem core_iso {A B C : WeightedDAG X} (t : IsTree A) (cb : IsCanonical B)
    (cc : IsCanonical C) (f : Collapse A B) (g : Collapse A C) : Nonempty (Iso B C) := by
  classical
  have hv (z) := g.important (f.vert z) (fun hh => cb z ((f.funnel z).mpr hh))
  choose j hj using hv
  have jInj : Function.Injective j := fun x y h =>
      f.vert.injective ((hj x).symm.trans ((congrArg g.vert h).trans (hj y)))
  have jSurj : Function.Surjective j := by
    intro z
    obtain ⟨x, hx⟩ := f.important (g.vert z) (fun hh => cc z ((g.funnel z).mpr hh))
    exact ⟨x, g.vert.injective ((hj x).trans hx)⟩
  let vertex := Equiv.ofBijective j ⟨jInj, jSurj⟩
  have hem (e) := g.lookup (f.edge e) ⟨j (B.source e), (hj _).trans (f.src _)⟩
  choose k hk using hem
  have kInj : Function.Injective k := fun x y h =>
      f.edge.injective ((hk x).symm.trans ((congrArg g.edge h).trans (hk y)))
  have kSurj : Function.Surjective k := by
    intro y
    obtain ⟨z, hz⟩ := jSurj (C.source y)
    obtain ⟨x, hx⟩ := f.lookup (g.edge y)
        ⟨z, (hj z).symm.trans ((congrArg g.vert hz).trans (g.src y))⟩
    exact ⟨x, g.edge.injective ((hk x).trans hx)⟩
  have same (e) {l l'} (h : l ∈ B.lengths e) (h' : l' ∈ C.lengths (k e)) :
      f.vert (B.target e) = g.vert (C.target (k e)) ∧ l = l' := by
    have p := f.finish (.stop e (cb _) h)
    have q := g.finish (.stop (k e) (cc _) h')
    rw [hk] at q
    exact p.unique t q
  refine ⟨⟨vertex, Equiv.ofBijective k ⟨kInj, kSurj⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e
    exact g.vert.injective (((hj _).trans (f.src _)).trans
        ((congrArg A.source (hk e).symm).trans (g.src _).symm))
  · intro e
    obtain ⟨l, hl⟩ := B.lengths_nonempty e
    obtain ⟨l', hl'⟩ := C.lengths_nonempty (k e)
    exact g.vert.injective ((hj _).trans (same e hl hl').1)
  · exact g.vert.injective (((hj _).trans f.root).trans g.root.symm)
  · intro x
    exact g.vert.injective (((hj _).trans (f.leaf x)).trans (g.leaf x).symm)
  · intro e
    ext l
    constructor
    · intro hl
      obtain ⟨l', hl'⟩ := C.lengths_nonempty (k e)
      exact (same e hl hl').2 ▸ hl'
    · intro hl
      obtain ⟨l', hl'⟩ := B.lengths_nonempty e
      exact (same e hl' hl).2 ▸ hl'

private theorem Supp.tree {v} (c : Supp N M v) (ht : IsTree N) : IsTree M := by
  have inj := target_inj_tree ht
  have ti : Function.Injective M.target := by
    intro e f h
    have eq := (c.dst e).symm.trans ((congrArg c.vert h).trans (c.dst f))
    by_cases he : N.target (c.edge e) = v <;> by_cases hf : N.target (c.edge f) = v
    · exact c.edge.injective (inj (he.trans hf.symm))
    · rw [ite_eq_left he, ite_eq_right hf] at eq
      exact (c.alive f (inj eq.symm)).elim
    · rw [ite_eq_right he, ite_eq_left hf] at eq
      exact (c.alive e (inj eq)).elim
    · rw [ite_eq_right he, ite_eq_right hf] at eq
      exact c.edge.injective (inj eq)
  apply tree_of_target_inj ti
  intro a
  rw [c.len]
  split
  · rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
    exact congrArg₂ (· + ·) (ht.2.2 _ hx hx') (ht.2.2 _ hy hy')
  · exact ht.2.2 _

private theorem normalize_tree (T : WeightedDAG X) (h : IsTree T) :
    ∃ D, Relation.ReflTransGen TreeSuppression T D ∧ IsCanonical D := by
  induction n : T.edgeCount using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hc : IsCanonical T
    · exact ⟨T, .refl, hc⟩
    · obtain ⟨v, hv⟩ : ∃ v, IsFunnel T v := by simpa [IsCanonical] using hc
      obtain ⟨M, hM⟩ := existsR1At hv
      obtain ⟨c⟩ := mkSupp hM
      obtain ⟨D, path, canon⟩ := ih M.edgeCount (n ▸ r1_decreases ⟨v, hM⟩) M (c.tree h) rfl
      obtain ⟨e, he⟩ := hv.1
      exact ⟨D, path.head ⟨v, hM, e, he, fun f hf => target_inj_tree h (hf.trans he.symm)⟩, canon⟩

private theorem factor_away {v} (c : Supp N M v) {α : Type*} (p : α ↪ Fin N.vertexCount)
    (avoid : ∀ x, p x ≠ v) : ∃ j : α ↪ Fin M.vertexCount, ∀ x, c.vert (j x) = p x := by
  choose pre hpre using fun x => (c.keep _).mpr (avoid x)
  exact ⟨⟨pre, fun x y he => p.injective
      ((hpre x).symm.trans ((congrArg c.vert he).trans (hpre y)))⟩, hpre⟩

private theorem transfer_away {v} (c : Supp N M v) {U : WeightedDAG X}
    (p : Fin U.vertexCount ↪ Fin N.vertexCount) (avoid : ∀ x, p x ≠ v)
    (em : Fin U.edgeCount ↪ Fin N.edgeCount) (hr : p U.root = N.root)
        (hl : ∀ x, p (U.leaf x) = N.leaf x)
    (spec : ∀ e, p (U.source e) = N.source (em e) ∧ p (U.target e) = N.target (em e) ∧
      U.lengths e ⊆ N.lengths (em e)) : IsContained U M := by
  obtain ⟨j, hj⟩ := factor_away c p avoid
  choose k hk using fun e => c.lookup (em e) ((spec e).1 ▸ avoid _)
  refine ⟨j, ⟨k, fun x y he => em.injective
      ((hk x).symm.trans ((congrArg c.edge he).trans (hk y)))⟩,
    c.vert.injective (((hj _).trans hr).trans c.root.symm),
    fun x => c.vert.injective (((hj _).trans (hl x)).trans (c.leaf x).symm), ?_⟩
  intro e
  obtain ⟨hs, ht, hw⟩ := spec e
  have valid : N.target (em e) ≠ v := ht ▸ avoid _
  have hdst := c.dst (k e)
  rw [hk, ite_eq_right valid] at hdst
  exact ⟨c.vert.injective (((hj _).trans hs).trans
      ((congrArg N.source (hk e).symm).trans (c.src _).symm)),
    c.vert.injective (((hj _).trans ht).trans hdst.symm), by
      change U.lengths e ⊆ M.lengths (k e)
      simpa only [c.len, hk, ite_eq_right valid] using hw⟩

private theorem transfer_through {U B : WeightedDAG X} {z v} (f : Supp U B z) (g : Supp N M v)
    (p : Fin U.vertexCount ↪ Fin N.vertexCount) (hz : p z = v)
        (em : Fin U.edgeCount ↪ Fin N.edgeCount)
    (hr : p U.root = N.root) (hl : ∀ x, p (U.leaf x) = N.leaf x)
    (spec : ∀ e, p (U.source e) = N.source (em e) ∧ p (U.target e) = N.target (em e) ∧
      U.lengths e ⊆ N.lengths (em e)) : IsContained B M := by
  have neq (a) : p (f.vert a) ≠ v := fun he =>
      (f.keep _).mp ⟨a, rfl⟩ (p.injective (he.trans hz.symm))
  obtain ⟨j, hj⟩ := factor_away g (f.vert.trans p) neq
  have hs (e) := (congrArg p (f.src e)).trans (spec (f.edge e)).1
  choose k hk using fun e => g.lookup (em (f.edge e)) ((hs e) ▸ neq _)
  have outEq : em f.out = g.out :=
      g.onlyOut _ ((spec f.out).1.symm.trans ((congrArg p f.outSrc).trans hz))
  refine ⟨j, ⟨k, fun a b he => f.edge.injective
      (em.injective ((hk a).symm.trans ((congrArg g.edge he).trans (hk b))))⟩,
    g.vert.injective ((hj _).trans ((congrArg p f.root).trans (hr.trans g.root.symm))),
    fun x => g.vert.injective ((hj _).trans
        ((congrArg p (f.leaf x)).trans ((hl x).trans (g.leaf x).symm))), ?_⟩
  intro e
  refine ⟨g.vert.injective ((hj _).trans ((hs e).trans
      ((congrArg N.source (hk e).symm).trans (g.src _).symm))), ?_⟩
  have hdst := g.dst (k e)
  have hlen := g.len (k e)
  rw [hk] at hdst hlen
  have ft := f.dst e
  have fl := f.len e
  by_cases he : U.target (f.edge e) = z
  · have he' := (spec _).2.1.symm.trans ((congrArg p he).trans hz)
    rw [ite_eq_left he'] at hdst hlen
    rw [ite_eq_left he] at ft fl
    refine ⟨g.vert.injective ((hj _).trans ((congrArg p ft).trans
      ((spec f.out).2.1.trans ((congrArg N.target outEq).trans hdst.symm)))), ?_⟩
    change B.lengths e ⊆ M.lengths (k e)
    rw [fl, hlen, ← outEq]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, (spec _).2.2 hx, y, (spec _).2.2 hy, rfl⟩
  · have he' : N.target (em (f.edge e)) ≠ v :=
      fun hh => he (p.injective (((spec _).2.1.trans hh).trans hz.symm))
    rw [ite_eq_right he'] at hdst hlen
    rw [ite_eq_right he] at ft fl
    refine ⟨g.vert.injective ((hj _).trans ((congrArg p ft).trans
        ((spec _).2.1.trans hdst.symm))), ?_⟩
    change B.lengths e ⊆ M.lengths (k e)
    rw [fl, hlen]
    exact (spec _).2.2

private def transIso {A B C : WeightedDAG X} (f : Iso A B) (g : Iso B C) : Iso A C where
  vertex := f.vertex.trans g.vertex
  edge := f.edge.trans g.edge
  root := (congrArg g.vertex f.root).trans g.root
  leaf x := (congrArg g.vertex (f.leaf x)).trans (g.leaf x)
  source e := (congrArg g.vertex (f.source e)).trans (g.source _)
  target e := (congrArg g.vertex (f.target e)).trans (g.target _)
  lengths e := (f.lengths e).trans (g.lengths _)

private theorem displayed_after_r1 (step : R1 N M) (h : IsDisplayed N T) : IsDisplayed M T := by
  classical
  obtain ⟨hc, ht, U, V, hU, ⟨p, em, hr, hl, spec⟩, path, hV, ⟨iV⟩⟩ := h
  obtain ⟨v, hs⟩ := step
  obtain ⟨c⟩ := mkSupp hs
  by_cases used : ∃ z, p z = v
  · obtain ⟨z, hz⟩ := used
    have nonleaf : z ∉ Set.range U.leaf := by
      rintro ⟨x, rfl⟩
      exact (N.leaves _).mp ⟨x, rfl⟩ c.out (c.outSrc.trans (hz.symm.trans (hl x)))
    have available : ∃ a, U.source a = z := by simpa [U.leaves] using nonleaf
    obtain ⟨a, ha⟩ := available
    have only (e) (he : U.source e = z) : em e = c.out := c.onlyOut _
      ((spec e).1.symm.trans ((congrArg p he).trans hz))
    have inz : ∃ e, U.target e = z := incoming_iff.mpr (fun he => by
      obtain ⟨old, ho⟩ := hs.1
      exact N.root_source old (ho.trans (hz.symm.trans ((congrArg p he).trans hr))))
    have funnel : IsFunnel U z := ⟨inz, a, ha,
        fun e he => em.injective ((only e he).trans (only a ha).symm)⟩
    obtain ⟨B, hb⟩ := existsR1At funnel
    obtain ⟨g⟩ := mkSupp hb
    have hB := g.tree hU
    have inc := transfer_through g c p hz em hr hl spec
    obtain ⟨D, hD, dcanon⟩ := normalize_tree B hB
    obtain ⟨b, htarget⟩ := inz
    have sub : TreeSuppression U B := ⟨z, hb, b, htarget,
        fun e he => target_inj_tree hU (he.trans htarget.symm)⟩
    obtain ⟨f⟩ := collapse_of_seq (hD.head sub)
    obtain ⟨g'⟩ := collapse_of_seq path
    obtain ⟨d⟩ := core_iso hU dcanon hV f g'
    exact ⟨hc, ht, B, D, hB, inc, hD, dcanon, ⟨transIso d iV⟩⟩
  · exact ⟨hc, ht, U, V, hU, transfer_away c p (fun z h => used ⟨z, h⟩) em hr hl spec,
      path, hV, ⟨iV⟩⟩

private theorem display_of_r1 (step : R1 N M) : Indistinguishable N M :=
  fun _ => ⟨displayed_after_r1 step, displayed_before_r1 step⟩

-- A switching selects one weighted incoming edge at every nonroot vertex.
private structure Switching (N : WeightedDAG X) where
  pick : ∀ v, v ≠ N.root → Fin N.edgeCount × ℝ
  ends : ∀ v h, N.target (pick v h).1 = v
  weight : ∀ v h, (pick v h).2 ∈ N.lengths (pick v h).1

private def Switching.uses (c : Switching N) (e : Fin N.edgeCount × ℝ) : Prop :=
  c.pick (N.target e.1) (N.root_source _) = e

private def Switching.adj (c : Switching N) (a b : Fin N.vertexCount) : Prop :=
  ∃ e, c.uses e ∧ N.source e.1 = a ∧ N.target e.1 = b

private theorem Switching.usesPick (c : Switching N) (z h) : c.uses (c.pick z h) := by
  unfold uses
  congr 1
  exact c.ends _ _

private theorem Switching.rooted (c : Switching N) (b) : Relation.ReflTransGen c.adj N.root b := by
  induction b using ((graph N).isAcyclic_iff_wellFounded.mp N.acyclic).induction with
  | h b ih =>
    by_cases h : b = N.root
    · exact h ▸ .refl
    · let e := c.pick b h
      exact (ih (N.source e.1) ⟨e.1, rfl, c.ends _ _⟩).tail ⟨e, c.usesPick _ _, rfl, c.ends _ _⟩

private theorem exists_taxon (N : WeightedDAG X) : Nonempty X := by
  classical
  let _nonempty : Nonempty (Fin N.vertexCount) := ⟨N.root⟩
  obtain ⟨v, hv⟩ := Digraph.IsAcyclic.leaves_nonempty (G := graph N) N.acyclic
  obtain ⟨x, _⟩ := (N.leaves v).mpr (fun e hs => (graph N).mem_leaves.mp hv _ ⟨e, hs, rfl⟩)
  exact ⟨x⟩

private def Switching.keep (c : Switching N) (v : Fin N.vertexCount) : Prop :=
  ∃ x : X, Relation.ReflTransGen c.adj v (N.leaf x)

private theorem Switching.keepLeaf (c : Switching N) (x : X) : c.keep (N.leaf x) := ⟨x, .refl⟩

-- Delete precisely the vertices with no chosen path to any labelled leaf. Every
-- selected edge ending at a surviving vertex belongs to the resulting contained tree.
private theorem Switching.realize (c : Switching N) : ∃ (U : WeightedDAG X)
    (j : Fin U.vertexCount ↪ Fin N.vertexCount), IsTree U ∧ IsContained U N ∧
    j U.root = N.root ∧ (∀ x, j (U.leaf x) = N.leaf x) ∧
    (∀ z, z ∈ Set.range j ↔ c.keep z) ∧
    ∀ (z : Fin U.vertexCount) (h : j z ≠ N.root), ∃ f, U.target f = z ∧
      j (U.source f) = N.source (c.pick (j z) h).1 ∧ U.lengths f = {(c.pick (j z) h).2} := by
  classical
  let V := {z // c.keep z}
  let E := {z : V // z.val ≠ N.root}
  let vid := Fintype.equivFin V
  let eid := Fintype.equivFin E
  let j := vid.symm.toEmbedding.trans (Function.Embedding.subtype c.keep)
  have jvid (z : V) : j (vid z) = z.val := congrArg Subtype.val (vid.symm_apply_apply z)
  have keepSrc {a b} (hab : c.adj a b) (hb : c.keep b) : c.keep a := by
    obtain ⟨x, hp⟩ := hb
    exact ⟨x, hp.head hab⟩
  let tok (e : Fin (Fintype.card E)) := c.pick (eid.symm e).val.val (eid.symm e).property
  let edge (e : Fin (Fintype.card E)) := (tok e).1
  let tip (e : Fin (Fintype.card E)) := vid (eid.symm e).val
  have hat (e) : c.adj (N.source (edge e)) (eid.symm e).val.val :=
    ⟨tok e, c.usesPick _ _, rfl, c.ends _ _⟩
  let start (e) := vid ⟨N.source (edge e), keepSrc (hat e) (eid.symm e).val.property⟩
  have js (e) : j (start e) = N.source (edge e) := jvid _
  have jt (e) : j (tip e) = N.target (edge e) := (jvid _).trans (c.ends _ _).symm
  have eqt (e) : j (tip e) = (eid.symm e).val.val := jvid _
  have tinj : Function.Injective tip := vid.injective.comp (Subtype.val_injective.comp
      eid.symm.injective)
  have einj : Function.Injective edge := fun _ _ h =>
    tinj (j.injective ((jt _).trans ((congrArg N.target h).trans (jt _).symm)))
  obtain ⟨x⟩ := exists_taxon N
  let r := vid ⟨N.root, x, c.rooted _⟩
  have jr : j r = N.root := jvid _
  let leaf (x : X) := vid ⟨N.leaf x, c.keepLeaf x⟩
  have jl (x) : j (leaf x) = N.leaf x := jvid _
  let G : Digraph (Fin (Fintype.card V)) := ⟨fun u v => ∃ e, start e = u ∧ tip e = v⟩
  have incoming (z : V) (h : z.val ≠ N.root) : ∃ e, tip e = vid z ∧ tok e = c.pick z.val h := by
    refine ⟨eid ⟨z, h⟩, ?_, ?_⟩ <;> simp [tip, tok]
  have oldStep {a b} (h : c.adj a b) (hb : c.keep b) :
      ∃ e, j (start e) = a ∧ j (tip e) = b := by
    obtain ⟨e, hu, hs, ht⟩ := h
    subst b
    obtain ⟨f, hf, htok⟩ := incoming ⟨_, hb⟩ (N.root_source e.1)
    have eq : tok f = e := htok.trans hu
    exact ⟨f, (js f).trans ((congrArg (N.source ∘ Prod.fst) eq).trans hs),
      (jt f).trans (congrArg (N.target ∘ Prod.fst) eq)⟩
  have reachable (v : Fin (Fintype.card V)) : Relation.ReflTransGen G.Adj r v := by
    have liftPath {a} (p : Relation.ReflTransGen c.adj N.root a) : ∀ z, j z = a →
        Relation.ReflTransGen G.Adj r z := by
      induction p with
      | refl => intro z hz; exact j.injective (hz.trans jr.symm) ▸ .refl
      | tail _ h ih =>
        intro z hz
        have kept : c.keep (j z) := (vid.symm z).property
        obtain ⟨f, hf, ht⟩ := oldStep h (hz ▸ kept)
        exact (ih (start f) hf).tail ⟨f, rfl, j.injective (ht.trans hz.symm)⟩
    exact liftPath (c.rooted _) v rfl
  let U : WeightedDAG X := {
    vertexCount := Fintype.card V
    edgeCount := Fintype.card E
    source := start
    target := tip
    root := r
    leaf := ⟨leaf, fun a b h => N.leaf.injective ((jl a).symm.trans ((congrArg j h).trans (jl b)))⟩
    leaves := by
      intro z
      constructor
      · rintro ⟨x, rfl⟩ f hf
        exact (N.leaves _).mp ⟨x, rfl⟩ (edge f) ((js f).symm.trans ((congrArg j hf).trans (jl x)))
      · intro hh
        obtain ⟨x, hx⟩ : c.keep (j z) := (vid.symm z).property
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hx with hz | hp
        · exact ⟨x, j.injective ((jl x).trans hz)⟩
        · obtain ⟨b, hab, path⟩ := Relation.TransGen.head'_iff.mp hp
          obtain ⟨f, hf, _⟩ := oldStep hab ⟨x, path⟩
          exact (hh f (j.injective hf)).elim
    lengths := fun f => {(tok f).2}
    lengths_nonempty _ := Set.singleton_nonempty _
    lengths_positive := fun e _ h => (Set.mem_singleton_iff.mp h) ▸ N.lengths_positive _ _
        (c.weight _ _)
    acyclic := fun z h => N.acyclic (j z) (h.lift j (fun _ _ ⟨f, hs, ht⟩ =>
        ⟨edge f, (js f).symm.trans (congrArg j hs), (jt f).symm.trans (congrArg j ht)⟩))
    root_source := fun e he => N.root_source (edge e) ((jt e).symm.trans ((congrArg j he).trans jr))
    reachable := reachable }
  have tU : IsTree U := tree_of_target_inj tinj (fun _ => Set.subsingleton_singleton)
  have contained : IsContained U N := ⟨j, ⟨edge, einj⟩, jr, jl, fun e => ⟨js e, jt e,
    fun _ h => (Set.mem_singleton_iff.mp h) ▸ c.weight _ _⟩⟩
  refine ⟨U, j, tU, contained, jr, jl, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨a, rfl⟩
      exact (vid.symm a).property
    · exact fun hz => ⟨vid ⟨z, hz⟩, jvid ⟨z, hz⟩⟩
  · intro z hz
    obtain ⟨f, hf, htok⟩ := incoming (vid.symm z) hz
    refine ⟨f, hf.trans (vid.apply_symm_apply _), (js f).trans (congrArg (N.source ∘ Prod.fst)
        htok), ?_⟩
    exact congrArg (fun tok : Fin N.edgeCount × ℝ => ({tok.2} : Set ℝ)) htok

private theorem nonempty_path {a b : Fin N.vertexCount} (h : Relation.ReflTransGen (graph N).Adj a
    b) : Nonempty (WPath N a b) := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  induction h with
  | refl => exact ⟨.nil⟩
  | tail _ h ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨e, hs, ht⟩ := h
    obtain ⟨l, hl⟩ := N.lengths_nonempty e
    exact ⟨p.cons ⟨(e, l), hs, ht, hl⟩⟩

private theorem path_reach {a b} (p : WPath N a b) : Relation.ReflTransGen (graph N).Adj a b := by
  induction p with
  | nil => exact .refl
  | cons p e ih => exact ih.tail ⟨_, e.property.1, e.property.2.1⟩

private theorem path_pos_reach {a b c} (p : WPath N a b) (e : WArrow N b c) :
    Relation.TransGen (graph N).Adj a c :=
  Relation.TransGen.trans_right (path_reach p) (.single ⟨_, e.property.1, e.property.2.1⟩)

private theorem trees_path_unique (h : IsTree T) {a b} (p q : WPath T a b) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q e => exact (T.acyclic _ (path_pos_reach q e)).elim
  | cons p e ih =>
    cases q with
    | nil => exact (T.acyclic _ (path_pos_reach p e)).elim
    | cons q f =>
      have hid := target_inj_tree h (e.property.2.1.trans f.property.2.1.symm)
      obtain rfl := e.property.1.symm.trans ((congrArg T.source hid).trans f.property.1)
      have hd : e.val.2 = f.val.2 := h.2.2 _ e.property.2.2 (hid ▸ f.property.2.2)
      obtain rfl := Subtype.ext (Prod.ext hid hd)
      rw [ih q]

-- On a tree the distance from the root is a potential for every edge length.
private def Potential (N : WeightedDAG X) (d : Fin N.vertexCount → ℝ) :=
  d N.root = 0 ∧ ∀ e l, l ∈ N.lengths e → d (N.target e) = d (N.source e) + l

private theorem existsPotential (h : IsTree T) : ∃ d, Potential T d := by
  classical
  let _instT : Quiver (Fin T.vertexCount) := weightedQuiver T
  let p v := (nonempty_path (N := T) (T.reachable v)).some
  refine ⟨fun v => total (p v), ?_, ?_⟩
  · simp only [trees_path_unique h (p T.root) .nil, total, Quiver.Path.addWeight_nil]
  · intro e l hl
    let f : WArrow T (T.source e) (T.target e) := ⟨(e, l), rfl, rfl, hl⟩
    have := trees_path_unique h (p (T.target e)) ((p (T.source e)).cons f)
    simpa only [total, Quiver.Path.addWeight_cons] using congrArg total this

private theorem potential_value {d} (h : Potential T d) {a b} (p : WPath T a b) :
    d b = d a + total p := by
  induction p with
  | nil => simp [total]
  | cons p e ih =>
    have hh := h.2 _ _ e.property.2.2
    rw [e.property.1, e.property.2.1] at hh
    simpa only [total, Quiver.Path.addWeight_cons, add_assoc] using hh.trans (congrArg (· + e.val.2)
        ih)

private def Spectrum (N : WeightedDAG X) (x : X) (l : ℝ) := ∃ p : WPath N N.root (N.leaf x),
    total p = l

private theorem potential_spectrum {d} (h : Potential T d) (x l) : Spectrum T x l ↔
    d (T.leaf x) = l := by
  constructor
  · rintro ⟨p, rfl⟩
    simpa only [h.1, zero_add] using potential_value h p
  · rintro rfl
    obtain ⟨p⟩ := nonempty_path (N := T) (T.reachable (T.leaf x))
    exact ⟨p, by simpa only [h.1, zero_add] using (potential_value h p).symm⟩

private theorem Supp.potential {v} (c : Supp N M v) {d} (hd : Potential N d) :
    Potential M (d ∘ c.vert) := by
  refine ⟨(congrArg d c.root).trans hd.1, ?_⟩
  intro e l hl
  simp only [Function.comp_apply, c.src, c.dst]
  rw [c.len] at hl
  split at hl <;> rename_i hh
  · obtain ⟨a, ha, b, hb, rfl⟩ := hl
    rw [ite_eq_left hh, hd.2 _ _ hb, c.outSrc, ← congrArg d hh, hd.2 _ _ ha, add_assoc]
  · rw [ite_eq_right hh, hd.2 _ _ hl]

private theorem spectrum_contract {v} (c : Supp N M v) (tree : IsTree N) (x l) : Spectrum N x l ↔
    Spectrum M x l := by
  obtain ⟨d, hd⟩ := existsPotential tree
  have hm := c.potential hd
  rw [potential_spectrum hd, potential_spectrum hm, Function.comp_apply, c.leaf]

private theorem spectrum_seq (tree : IsTree N) (p : Relation.ReflTransGen TreeSuppression N M) :
    IsTree M ∧ ∀ x l, Spectrum N x l ↔ Spectrum M x l := by
  induction p with
  | refl => exact ⟨tree, fun _ _ => Iff.rfl⟩
  | tail _ h ih =>
    obtain ⟨v, hs, _⟩ := h
    obtain ⟨c⟩ := mkSupp hs
    exact ⟨c.tree ih.1, fun x l => (ih.2 x l).trans (spectrum_contract c ih.1 x l)⟩

private theorem spectrum_embed (i : IsContained T N) {x l} : Spectrum T x l → Spectrum N x l := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  obtain ⟨j, k, hr, hl, hh⟩ := i
  rintro ⟨p, rfl⟩
  have liftPath {a b} (q : WPath T a b) : ∃ r : WPath N (j a) (j b), total r = total q := by
    induction q with
    | nil => exact ⟨.nil, by simp [total]⟩
    | cons q e ih =>
      obtain ⟨r, he⟩ := ih
      let f : WArrow N _ _ := ⟨(k e.val.1, e.val.2),
        (hh _).1.symm.trans (congrArg j e.property.1), (hh _).2.1.symm.trans
            (congrArg j e.property.2.1), (hh _).2.2 e.property.2.2⟩
      refine ⟨r.cons f, ?_⟩
      simpa only [total, Quiver.Path.addWeight_cons] using congrArg (· + e.val.2) he
  have result := liftPath p
  rwa [hr, hl] at result

private theorem spectrum_displayed (h : IsDisplayed N T) (x l) : Spectrum T x l →
    Spectrum N x l := by
  obtain ⟨_, _, U, V, tree, inc, path, _, ⟨iso⟩⟩ := h
  have isoInc : IsContained T V := ⟨iso.vertex.symm.toEmbedding, iso.edge.symm.toEmbedding,
    iso.vertex.symm_apply_eq.mpr iso.root.symm, fun x => iso.vertex.symm_apply_eq.mpr
        (iso.leaf x).symm, by
      intro e
      obtain ⟨f, rfl⟩ := iso.edge.surjective e
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
      exact ⟨iso.vertex.symm_apply_eq.mpr (iso.source f).symm, iso.vertex.symm_apply_eq.mpr
          (iso.target f).symm, (iso.lengths f).symm.subset⟩⟩
  exact fun hp => spectrum_embed inc ((spectrum_seq tree path).2 _ _ |>.mpr (spectrum_embed isoInc
      hp))

private theorem word_reach {a b} (p : WPath N a b) {e} (h : e ∈ word p) :
    Relation.ReflTransGen (graph N).Adj (N.target e.1) b := by
  induction p with
  | nil => cases h
  | cons p f ih =>
    rcases List.mem_cons.mp h with rfl | hp
    · rw [f.property.2.1]
    · exact (ih hp).tail ⟨_, f.property.1, f.property.2.1⟩

private theorem word_valid {a b} (p : WPath N a b) {e} (h : e ∈ word p) : e.2 ∈ N.lengths e.1 := by
  induction p with
  | nil => cases h
  | cons p f ih =>
    rcases List.mem_cons.mp h with rfl | hp
    · exact f.property.2.2
    · exact ih hp

private theorem word_targets_unique {a b} (p : WPath N a b) {e f} (he : e ∈ word p) (hf :
    f ∈ word p)
    (ht : N.target e.1 = N.target f.1) : e = f := by
  induction p with
  | nil => cases he
  | cons p g ih =>
    have fresh {s} (h : s ∈ word p) : N.target g.val.1 ≠ N.target s.1 := by
      intro eq
      have hp := word_reach p h
      exact N.acyclic _ (Relation.TransGen.trans_right hp (.single ⟨g.val.1, g.property.1, eq⟩))
    rcases List.mem_cons.mp he with rfl | he <;> rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    · exact (fresh hf ht).elim
    · exact (fresh he ht.symm).elim
    · exact ih he hf

private theorem switch_prescribe (S : Set (Token N)) (valid : ∀ e ∈ S, e.2 ∈ N.lengths e.1)
    (agree : ∀ a ∈ S, ∀ b ∈ S, N.target a.1 = N.target b.1 → a = b) :
    ∃ c : Switching N, ∀ e ∈ S, c.uses e := by
  classical
  have chooseOne (v : Fin N.vertexCount) (hv : v ≠ N.root) : ∃ e : Token N,
      N.target e.1 = v ∧ e.2 ∈ N.lengths e.1 ∧ ∀ f ∈ S, N.target f.1 = v → e = f := by
    by_cases h : ∃ e ∈ S, N.target e.1 = v
    · obtain ⟨e, he, ht⟩ := h
      exact ⟨e, ht, valid e he, fun f hf hf' => agree e he f hf (ht.trans hf'.symm)⟩
    · obtain ⟨e, he⟩ := incoming_iff.mpr hv
      obtain ⟨l, hl⟩ := N.lengths_nonempty e
      exact ⟨(e, l), he, hl, fun f hf ht => (h ⟨f, hf, ht⟩).elim⟩
  choose pick ht hw hh using chooseOne
  exact ⟨⟨pick, ht, hw⟩, fun e he => hh _ _ e he rfl⟩

private theorem lift_chosen {U : WeightedDAG X} (c : Switching N)
    (j : Fin U.vertexCount ↪ Fin N.vertexCount)
    (each : ∀ (z : Fin U.vertexCount) (h : j z ≠ N.root), ∃ f, U.target f = z ∧
      j (U.source f) = N.source (c.pick (j z) h).1 ∧ U.lengths f = {(c.pick (j z) h).2})
    {a b} (p : WPath N a b) (use : ∀ e ∈ word p, c.uses e)
    {z} (hz : j z = b) : ∃ y, j y = a ∧ ∃ q : WPath U y z, total q = total p := by
  let _instU : Quiver (Fin U.vertexCount) := weightedQuiver U
  induction p generalizing z with
  | nil => exact ⟨z, hz, .nil, by simp [total]⟩
  | cons p e ih =>
    have eq := hz.trans e.property.2.1.symm
    have ne : j z ≠ N.root := eq ▸ N.root_source _
    obtain ⟨f, hf, hs, hl⟩ := each z ne
    have use' : c.pick (j z) ne = e.val := by
      have used := use e.val (.head _)
      unfold Switching.uses at used
      convert used using 1
      congr 1
    rw [use'] at hs hl
    obtain ⟨y, hy, q, hq⟩ := ih (fun f hf => use f (.tail _ hf)) (hs.trans e.property.1)
    let g : WArrow U (U.source f) z := ⟨(f, e.val.2), rfl, hf, hl ▸ rfl⟩
    refine ⟨y, hy, q.cons g, ?_⟩
    simpa only [total, Quiver.Path.addWeight_cons] using congrArg (· + e.val.2) hq

private def identityIso (T : WeightedDAG X) : Iso T T :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩

private theorem display_spectrum {x l} (h : Spectrum N x l) : ∃ T, IsDisplayed N T ∧
    Spectrum T x l := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨c, hc⟩ := switch_prescribe (N := N) {e | e ∈ word p} (fun _ he => word_valid p he)
    (fun _ he _ hf => word_targets_unique p he hf)
  obtain ⟨U, j, tree, inc, hr, hl, _, each⟩ := c.realize
  obtain ⟨u, hu, q, hq⟩ := lift_chosen c j each p hc (hl x)
  obtain rfl := j.injective (hu.trans hr.symm)
  obtain ⟨V, path, canon⟩ := normalize_tree U tree
  obtain ⟨treeV, trans⟩ := spectrum_seq tree path
  exact ⟨V, ⟨treeV, canon, U, V, tree, inc, path, canon, ⟨identityIso _⟩⟩, (trans x _).mp ⟨q, hq⟩⟩

private theorem same_spectrum (h : Indistinguishable N M) (x l) : Spectrum N x l ↔
    Spectrum M x l := by
  constructor <;> intro hp <;> obtain ⟨D, hD, hl⟩ := display_spectrum hp
  · exact spectrum_displayed ((h D).mp hD) _ _ hl
  · exact spectrum_displayed ((h D).mpr hD) _ _ hl

private theorem has_leaf_below (N : WeightedDAG X) (z : Fin N.vertexCount) :
    ∃ x, Relation.ReflTransGen (graph N).Adj z (N.leaf x) := by
  classical
  obtain ⟨rank, hr⟩ := N.acyclic.exists_isTopologicalOrder
  let reachable := Finset.univ.filter (Relation.ReflTransGen (graph N).Adj z)
  have mem (v) : v ∈ reachable ↔ Relation.ReflTransGen (graph N).Adj z v := by simp [reachable]
  obtain ⟨v, hv, maximal⟩ := reachable.exists_max_image rank ⟨z, (mem z).mpr .refl⟩
  have path := (mem v).mp hv
  obtain ⟨x, rfl⟩ := (N.leaves v).mpr (fun e he => by
    have step : (graph N).Adj v (N.target e) := ⟨e, he, rfl⟩
    exact (hr step).not_ge (maximal _ ((mem _).mpr (path.tail step))))
  exact ⟨x, path⟩

private def symmIso {A B : WeightedDAG X} (i : Iso A B) : Iso B A where
  vertex := i.vertex.symm
  edge := i.edge.symm
  root := i.vertex.symm_apply_eq.mpr i.root.symm
  leaf x := i.vertex.symm_apply_eq.mpr (i.leaf x).symm
  source e := i.vertex.symm_apply_eq.mpr (by simp [i.source])
  target e := i.vertex.symm_apply_eq.mpr (by simp [i.target])
  lengths e := by simp [i.lengths]

private def Reaches (N : WeightedDAG X) := Relation.ReflTransGen (graph N).Adj

-- A fork records two distinct branches of a tree and their labelled descendant leaves.
private def Branches (N : WeightedDAG X) (z : Fin N.vertexCount) (x y : X) :=
  ∃ e f, e ≠ f ∧ N.source e = z ∧ N.source f = z ∧
    Reaches N (N.target e) (N.leaf x) ∧ Reaches N (N.target f) (N.leaf y)

private def Fork (N : WeightedDAG X) (x y : X) (u v t : ℝ) :=
  ∃ d, Potential N d ∧ d (N.leaf x) = u ∧ d (N.leaf y) = v ∧ ∃ z, d z = t ∧ Branches N z x y

private theorem Supp.project {v} (c : Supp N M v) : ∃ p : Fin N.vertexCount → Fin M.vertexCount,
    (∀ z, p (c.vert z) = z) ∧ (∀ z, z ≠ v → c.vert (p z) = z) ∧
    p v = p (N.target c.out) ∧ (∀ e, p (N.source (c.edge e)) = M.source e) ∧
    (∀ e, p (N.target (c.edge e)) = M.target e) ∧
    (∀ a b, Reaches N a b → Reaches M (p a) (p b)) := by
  classical
  have away : N.target c.out ≠ v := fun h => noLoop N c.out (c.outSrc.trans h.symm)
  let moved z := if z = v then N.target c.out else z
  have ne (z) : moved z ≠ v := by by_cases h : z = v <;> simp [moved, h, away]
  choose p hp using fun z => (c.keep _).mpr (ne z)
  have pj (z) : p (c.vert z) = z := c.vert.injective ((hp _).trans (ite_eq_right ((c.keep _).mp ⟨z,
      rfl⟩)))
  have jp (z) (h : z ≠ v) : c.vert (p z) = z := (hp _).trans (ite_eq_right h)
  have pv : p v = p (N.target c.out) := c.vert.injective ((hp v).trans (by simp [moved, jp _ away]))
  have ps (e) := (congrArg p (c.src e).symm).trans (pj _)
  have pt (e) : p (N.target (c.edge e)) = M.target e :=
      c.vert.injective ((hp _).trans (c.dst _).symm)
  refine ⟨p, pj, jp, pv, ps, pt, ?_⟩
  intro a b path
  apply Relation.ReflTransGen.lift' p _ _ _ path
  rintro _ _ ⟨e, rfl, rfl⟩
  by_cases he : N.source e = v
  · obtain rfl := c.onlyOut _ he
    change Reaches M (p (N.source c.out)) (p (N.target c.out))
    rw [c.outSrc, pv]
    exact .refl
  · obtain ⟨f, rfl⟩ := c.lookup _ he
    exact .single ⟨f, (ps f).symm, (pt f).symm⟩

private theorem Supp.liftReach {v} (c : Supp N M v) {a b} (p : Reaches M a b) :
    Reaches N (c.vert a) (c.vert b) := by
  apply Relation.ReflTransGen.lift' c.vert _ _ _ p
  rintro _ _ ⟨e, rfl, rfl⟩
  change Reaches N (c.vert (M.source e)) (c.vert (M.target e))
  rw [c.src, c.dst]
  split <;> rename_i h
  · exact (Relation.ReflTransGen.single (r := (graph N).Adj) ⟨c.edge e, rfl, h⟩).tail ⟨c.out,
      c.outSrc, rfl⟩
  · exact .single ⟨c.edge e, rfl, rfl⟩

private theorem Supp.branches {v} (c : Supp N M v) {z x y} : Branches M z x y ↔
    Branches N (c.vert z) x y := by
  obtain ⟨p, pj, _, _, ps, pt, project⟩ := c.project
  have pl (x) := (congrArg p (c.leaf x).symm).trans (pj _)
  have lift (e) (x : X) : Reaches M (M.target e) (M.leaf x) → Reaches N (N.target (c.edge e))
      (N.leaf x) := by
    intro path
    have h := c.liftReach path
    rw [c.leaf, c.dst] at h
    split at h <;> rename_i he
    · exact h.head ⟨c.out, c.outSrc.trans he.symm, rfl⟩
    · exact h
  have away : c.vert z ≠ v := (c.keep _).mp ⟨z, rfl⟩
  constructor
  · rintro ⟨e, f, hn, he, hf, hx, hy⟩
    exact ⟨c.edge e, c.edge f, c.edge.injective.ne hn, (c.src _).symm.trans (congrArg _ he),
      (c.src _).symm.trans (congrArg _ hf), lift _ _ hx, lift _ _ hy⟩
  · rintro ⟨e, f, hn, he, hf, hx, hy⟩
    obtain ⟨e, rfl⟩ := c.lookup e (he ▸ away)
    obtain ⟨f, rfl⟩ := c.lookup f (hf ▸ away)
    refine ⟨e, f, fun eq => hn (congrArg c.edge eq), c.vert.injective ((c.src e).trans he),
      c.vert.injective ((c.src f).trans hf), ?_, ?_⟩
    · simpa only [pt, pl] using project _ _ hx
    · simpa only [pt, pl] using project _ _ hy

private theorem potential_unique {d d'} (hd : Potential N d) (hd' : Potential N d') : d = d' := by
  funext z
  obtain ⟨p⟩ := nonempty_path (N := N) (N.reachable z)
  exact (potential_value hd p).trans ((by simp only [hd.1, hd'.1] :
      d N.root + total p = d' N.root + total p).trans (potential_value hd' p).symm)

private theorem fork_contract {v} (c : Supp N M v) (tree : IsTree N) {x y u w t} :
    Fork N x y u w t ↔ Fork M x y u w t := by
  constructor
  · rintro ⟨d, hd, hx, hy, z, hz, branch⟩
    have away : z ≠ v := by
      rintro rfl
      obtain ⟨e, f, hn, he, hf, _⟩ := branch
      exact hn ((c.onlyOut _ he).trans (c.onlyOut _ hf).symm)
    obtain ⟨z, rfl⟩ := (c.keep z).mpr away
    exact ⟨d ∘ c.vert, c.potential hd, (congrArg d (c.leaf x)).trans hx,
        (congrArg d (c.leaf y)).trans hy, z, hz, c.branches.mpr branch⟩
  · rintro ⟨d', hd', hx, hy, z, hz, branch⟩
    obtain ⟨d, hd⟩ := existsPotential tree
    obtain rfl := potential_unique (c.potential hd) hd'
    exact ⟨d, hd, (congrArg d (c.leaf x)).symm.trans hx, (congrArg d (c.leaf y)).symm.trans hy,
        c.vert z, hz, c.branches.mp branch⟩

private theorem fork_seq (tree : IsTree N) (p : Relation.ReflTransGen TreeSuppression N M)
    {x y u v t} : Fork N x y u v t ↔ Fork M x y u v t := by
  induction p with
  | refl => exact Iff.rfl
  | tail path step ih =>
    obtain ⟨v, hs, _⟩ := step
    obtain ⟨c⟩ := mkSupp hs
    exact ih.trans (fork_contract c (spectrum_seq tree path).1)

private theorem fork_iso (i : Iso N M) {x y u v t} : Fork M x y u v t → Fork N x y u v t := by
  rintro ⟨d, hd, hx, hy, z, hz, e, f, hn, he, hf, hp, hq⟩
  let j := symmIso i
  have path {a b} (p : Reaches M a b) : Reaches N (j.vertex a) (j.vertex b) := by
    refine Relation.ReflTransGen.lift j.vertex ?_ _ _ p
    rintro _ _ ⟨f, rfl, rfl⟩
    exact ⟨j.edge f, (j.source f).symm, (j.target f).symm⟩
  have hd' : Potential N (d ∘ i.vertex) := by
    refine ⟨(congrArg d i.root).trans hd.1, ?_⟩
    intro f l hf
    simpa only [Function.comp_apply, i.source, i.target] using hd.2 _ l (i.lengths f ▸ hf)
  refine ⟨d ∘ i.vertex, hd', (congrArg d (i.leaf x)).trans hx, (congrArg d (i.leaf y)).trans hy,
      j.vertex z, ?_, j.edge e, j.edge f, j.edge.injective.ne hn,
    (j.source _).symm.trans (congrArg _ he), (j.source _).symm.trans (congrArg _ hf), ?_, ?_⟩
  · simpa [j, symmIso] using hz
  · simpa only [j.target, j.leaf] using path hp
  · simpa only [j.target, j.leaf] using path hq

private def Observes (N : WeightedDAG X) (x y : X) (u v t : ℝ) :=
  ∃ T, IsTree T ∧ IsContained T N ∧ Fork T x y u v t

private theorem observes_iff {x y u v t} : Observes N x y u v t ↔ ∃ T, IsDisplayed N T ∧
    Fork T x y u v t := by
  constructor
  · rintro ⟨U, tree, inc, hf⟩
    obtain ⟨V, path, hcan⟩ := normalize_tree U tree
    exact ⟨V, ⟨(spectrum_seq tree path).1, hcan, U, V, tree, inc, path, hcan, ⟨identityIso _⟩⟩,
        (fork_seq tree path).mp hf⟩
  · rintro ⟨D, ⟨_, _, U, V, tree, inc, path, _, ⟨i⟩⟩, hf⟩
    exact ⟨U, tree, inc, (fork_seq tree path).mpr (fork_iso i hf)⟩

private theorem same_forks (h : Indistinguishable N M) {x y u v t} : Observes N x y u v t ↔
    Observes M x y u v t := by
  simp only [observes_iff]
  exact exists_congr fun T => and_congr (h T) Iff.rfl

-- A history is a rooted weighted path recorded in reverse edge order. This
-- makes prefixes suffixes of lists and hides all endpoint transports.
private def Hist (N : WeightedDAG X) := {w : List (Token N) // ∃ z, ∃ p : WPath N N.root z,
    word p = w}

private def endOf (N : WeightedDAG X) : List (Token N) → Fin N.vertexCount
  | [] => N.root
  | e :: _ => N.target e.1

private def dist {N : WeightedDAG X} (w : List (Token N)) : ℝ := (w.map Prod.snd).sum

private theorem dist_word {a b} (p : WPath N a b) : dist (word p) = total p := by
  induction p with
  | nil => simp [word, dist, total]
  | cons p e ih => simpa [word, dist, total, add_comm] using congrArg (e.val.2 + ·) ih

private theorem end_word {z} (p : WPath N N.root z) : endOf N (word p) = z := by
  cases p with
  | nil => rfl
  | cons q e => exact e.property.2.1

private theorem Hist.path (p : Hist N) : ∃ q : WPath N N.root (endOf N p.val), word q = p.val := by
  obtain ⟨z, q, h⟩ := p.property
  rw [← h, end_word]
  exact ⟨q, rfl⟩

private def rootHist (N : WeightedDAG X) : Hist N :=
  ⟨[], N.root, @Quiver.Path.nil _ (weightedQuiver N) N.root, rfl⟩

private def histOf {z} (p : WPath N N.root z) : Hist N := ⟨word p, _, p, rfl⟩

private theorem word_comp {a b c} (p : WPath N a b) (q : WPath N b c) :
    word (@Quiver.Path.comp _ (weightedQuiver N) _ _ _ p q) = word q ++ word p := by
  induction q with
  | nil => rfl
  | cons q e ih => exact congrArg (e.val :: ·) ih

private theorem Hist.push_valid (p : Hist N) (e : Token N) (hs : N.source e.1 = endOf N p.val)
    (hl : e.2 ∈ N.lengths e.1) : ∃ q : Hist N, q.val = e :: p.val := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  obtain ⟨r, hr⟩ := p.path
  let f : WArrow N _ (N.target e.1) := ⟨e, hs, rfl, hl⟩
  exact ⟨histOf (r.cons f), congrArg (e :: ·) hr⟩

private theorem suffixHistory {p : Hist N} {w : List (Token N)} (h : w <:+ p.val) : ∃ q :
    Hist N, q.val = w := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  obtain ⟨z, r, hr⟩ := p.property
  rw [← hr] at h
  clear hr p
  induction r generalizing w with
  | nil =>
    obtain rfl := List.suffix_nil.mp h
    exact ⟨rootHist N, rfl⟩
  | cons r e ih =>
    rcases List.suffix_cons_iff.mp h with hw | hw
    · exact ⟨histOf (r.cons e), hw.symm⟩
    · exact ih hw

private theorem dist_append (u v : List (Token N)) : dist (u ++ v) = dist u + dist v := by simp
    [dist]

private theorem dist_nonneg {p : Hist N} {u : List (Token N)} (hs : ∀ e ∈ u, e ∈ p.val) :
    0 ≤ dist u := by
  obtain ⟨z, r, hr⟩ := p.property
  induction u with
  | nil => simp [dist]
  | cons a u ih =>
    exact add_nonneg (N.lengths_positive _ _ (word_valid r (hr ▸ hs a (.head _)))).le
      (ih (fun e he => hs e (.tail _ he)))

private theorem dist_suffix_strict {p : Hist N} {u : List (Token N)} (h : u <:+ p.val) (ne :
    u ≠ p.val) : dist u < dist p.val := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨z, r, hr⟩ := p.property
  cases v with
  | nil => exact (ne (by simpa using hv)).elim
  | cons e v =>
    have he : e ∈ p.val := hv ▸ List.mem_cons_self
    have hn := dist_nonneg (p := p) (u := v) (fun a ha => hv ▸ List.mem_cons_of_mem _
        (List.mem_append_left _ ha))
    have pos := N.lengths_positive _ _ (word_valid r (hr ▸ he))
    rw [← hv, dist_append]
    change dist u < (e.2 + dist v) + dist u
    exact lt_add_of_pos_left _ (add_pos_of_pos_of_nonneg pos hn)

private def LKey (X : Type*) := X × ℝ
private def hasKey (p : Hist N) (k : LKey X) := endOf N p.val = N.leaf k.1 ∧ dist p.val = k.2
private def Extends (p : Hist N) (k : LKey X) := ∃ q : Hist N, hasKey q k ∧ p.val <:+ q.val

private theorem histKey_unique (hn : NELP N) {k : LKey X} {p q : Hist N} (hp : hasKey p k) (hq :
    hasKey q k) : p = q := by
  obtain ⟨a, ha⟩ := p.path
  obtain ⟨b, hb⟩ := q.path
  have qa : ∃ r : WPath N N.root (N.leaf k.1), word r = p.val := hp.1 ▸ ⟨a, ha⟩
  have qb : ∃ r : WPath N N.root (N.leaf k.1), word r = q.val := hq.1 ▸ ⟨b, hb⟩
  obtain ⟨a, ha⟩ := qa
  obtain ⟨b, hb⟩ := qb
  have eq : total a = total b := by rw [← dist_word, ← dist_word, ha, hb, hp.2, hq.2]
  exact Subtype.ext (ha.symm.trans ((congrArg word (hn _ _ eq)).trans hb))

private theorem extExists (p : Hist N) : ∃ k, Extends p k := by
  obtain ⟨z, r, hr⟩ := p.property
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  obtain ⟨x, hx⟩ := has_leaf_below N z
  obtain ⟨s⟩ := nonempty_path (N := N) hx
  exact ⟨(x, total (r.comp s)), histOf (r.comp s), ⟨end_word _, dist_word _⟩,
      word s, by simp [histOf, word_comp, hr]⟩

private def Compatible (p q : Hist N) := ∀ a ∈ p.val, ∀ b ∈ q.val, N.target a.1 = N.target b.1 →
    a = b

-- Two compatible leaf histories witness a fork when they split at a common prefix.
private def Diagram (N : WeightedDAG X) (x y : LKey X) (t : ℝ) :=
  ∃ h p q : Hist N, hasKey p x ∧ hasKey q y ∧ dist h.val = t ∧ Compatible p q ∧
    ∃ a b : Token N, a.1 ≠ b.1 ∧ a :: h.val <:+ p.val ∧ b :: h.val <:+ q.val

private theorem contained_map_hist {U : WeightedDAG X}
    {j : Fin U.vertexCount ↪ Fin N.vertexCount} {k : Fin U.edgeCount ↪ Fin N.edgeCount}
    (root : j U.root = N.root)
    (spec : ∀ e, j (U.source e) = N.source (k e) ∧ j (U.target e) = N.target (k e) ∧
        U.lengths e ⊆ N.lengths (k e))
    (h : Hist U) : ∃ m : Hist N, m.val = h.val.map (fun a => (k a.1, a.2)) := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  have liftPath {a b} (p : WPath U a b) : ∃ q : WPath N (j a) (j b), word q = (word p).map (fun e =>
      (k e.1, e.2)) := by
    induction p with
    | nil => exact ⟨.nil, rfl⟩
    | cons p e ih =>
      obtain ⟨q, hq⟩ := ih
      let f : WArrow N _ _ := ⟨(k e.val.1, e.val.2), (spec _).1.symm.trans
          (congrArg j e.property.1),
        (spec _).2.1.symm.trans (congrArg j e.property.2.1), (spec _).2.2 e.property.2.2⟩
      exact ⟨q.cons f, congrArg (f.val :: ·) hq⟩
  obtain ⟨p, hp⟩ := h.path
  have res := liftPath p
  rw [root, hp] at res
  obtain ⟨q, hq⟩ := res
  exact ⟨histOf q, hq⟩

private theorem diagram_of_observes {x y : LKey X} {t} (obs : Observes N x.1 y.1 x.2 y.2 t) :
    Diagram N x y t := by
  obtain ⟨U, tree, ⟨j, k, root, leaf, spec⟩, d, hd, hx, hy, z, hz, e, f, hne, hes, hfs, hpx, hpy⟩ :=
      obs
  let _instU : Quiver (Fin U.vertexCount) := weightedQuiver U
  obtain ⟨r⟩ := nonempty_path (N := U) (U.reachable z)
  obtain ⟨p⟩ := nonempty_path (N := U) hpx
  obtain ⟨q⟩ := nonempty_path (N := U) hpy
  obtain ⟨l, hl⟩ := U.lengths_nonempty e
  obtain ⟨l', hl'⟩ := U.lengths_nonempty f
  let a : WArrow U z (U.target e) := ⟨(e, l), hes, rfl, hl⟩
  let b : WArrow U z (U.target f) := ⟨(f, l'), hfs, rfl, hl'⟩
  let pr := (r.cons a).comp p
  let qr := (r.cons b).comp q
  let mapTok := fun (v : Token U) => (k v.1, v.2)
  have maps (w : Hist U) := contained_map_hist root spec w
  obtain ⟨base, hb⟩ := maps (histOf r)
  obtain ⟨P, hP⟩ := maps (histOf pr)
  obtain ⟨Q, hQ⟩ := maps (histOf qr)
  have pt {z} (p : WPath U U.root z) : endOf N ((word p).map mapTok) = j z := by
    cases p with
    | nil => exact root.symm
    | cons _ g => exact (spec _).2.1.symm.trans (congrArg j g.property.2.1)
  have dt {z} (p : WPath U U.root z) : dist ((word p).map mapTok) = d z := by
    have ds := potential_value hd p
    simpa [dist, mapTok, Function.comp_def, hd.1, ← dist_word] using ds.symm
  have key {x : X} {dx} (hf : d (U.leaf x) = dx) (p : WPath U U.root (U.leaf x)) {H : Hist N}
      (hH : H.val = (word p).map mapTok) : hasKey H (x, dx) := by
    exact ⟨hH ▸ (pt p).trans (leaf x), hH ▸ (dt p).trans hf⟩
  refine ⟨base, P, Q, key hx pr hP, key hy qr hQ, hb ▸ (dt r).trans hz, ?_, mapTok a.val,
      mapTok b.val, k.injective.ne hne, ?_, ?_⟩
  · intro s hs s' hs' ht
    rw [hP] at hs
    rw [hQ] at hs'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs'
    have et := target_inj_tree tree (j.injective (((spec _).2.1.trans ht).trans (spec _).2.1.symm))
    have ew : v.2 = w.2 := tree.2.2 _ (word_valid pr hv) (et ▸ word_valid qr hw)
    exact Prod.ext (congrArg k et) ew
  · refine ⟨(word p).map mapTok, ?_⟩
    simp [hb, hP, histOf, pr, word_comp, word, mapTok]
  · refine ⟨(word q).map mapTok, ?_⟩
    simp [hb, hQ, histOf, qr, word_comp, word, mapTok]

private theorem path_cut {a b} (p : WPath N a b) (xs ys : List (Token N)) (h : word p = xs ++ ys) :
    ∃ z, ∃ r : WPath N a z, ∃ s : WPath N z b, word r = ys ∧ word s = xs := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  induction p generalizing xs ys with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨_, .nil, .nil, rfl, rfl⟩
  | cons p e ih =>
    cases xs with
    | nil => exact ⟨_, p.cons e, .nil, h, rfl⟩
    | cons t xs =>
      obtain ⟨ht, hp⟩ := List.cons.inj h
      obtain ⟨z, r, s, hr, hs⟩ := ih _ _ hp
      exact ⟨z, r, s.cons e, hr, congrArg₂ List.cons ht hs⟩

private theorem cut_after {h H : Hist N} {e : Token N} (he : e :: h.val <:+ H.val) :
    N.source e.1 = endOf N h.val ∧ e.2 ∈ N.lengths e.1 ∧
    ∃ s : WPath N (N.target e.1) (endOf N H.val), ∀ a ∈ word s, a ∈ H.val := by
  obtain ⟨L, hw⟩ := he
  obtain ⟨p, hp⟩ := H.path
  obtain ⟨z, r, s, hr, hs⟩ := path_cut p L _ (hp.trans hw.symm)
  cases r with
  | nil => cases hr
  | cons r f =>
    obtain ⟨hf, hr⟩ := List.cons.inj hr
    have src := f.property.1
    have tgt := f.property.2.1
    have wt := f.property.2.2
    rw [hf] at src tgt wt
    refine ⟨src.trans ((end_word r).symm.trans (congrArg _ hr)), wt, ?_⟩
    rw [tgt]
    exact ⟨s, fun a ha => hw ▸ List.mem_append_left _ (hs ▸ ha)⟩

private theorem observes_of_diagram {x y : LKey X} {t} (h : Diagram N x y t) :
    Observes N x.1 y.1 x.2 y.2 t := by
  classical
  obtain ⟨base, P, Q, kP, kQ, dh, compat, a, b, ne, ha, hb⟩ := h
  let S : Set (Token N) := {e | e ∈ P.val ∨ e ∈ Q.val}
  have uniq (w : Hist N) {e f} (he : e ∈ w.val) (hf : f ∈ w.val) : N.target e.1 = N.target f.1 →
      e = f := by
    obtain ⟨z, p, hp⟩ := w.property
    exact word_targets_unique p (hp ▸ he) (hp ▸ hf)
  have valid (w : Hist N) {e} (he : e ∈ w.val) : e.2 ∈ N.lengths e.1 := by
    obtain ⟨z, p, hp⟩ := w.property
    exact word_valid p (hp ▸ he)
  obtain ⟨c, hc⟩ := switch_prescribe S (fun e h => h.elim (valid P) (valid Q)) (by
    rintro e (he | he) f (hf | hf) ht
    · exact uniq P he hf ht
    · exact compat _ he _ hf ht
    · exact (compat _ hf _ he ht.symm).symm
    · exact uniq Q he hf ht)
  obtain ⟨U, j, tt, inc, jr, jl, _, each⟩ := c.realize
  obtain ⟨d, hd⟩ := existsPotential tt
  have height {w : Hist N} (hw : ∀ e ∈ w.val, c.uses e) (z) (hz : j z = endOf N w.val) :
      d z = dist w.val := by
    obtain ⟨p, hp⟩ := w.path
    obtain ⟨r, hr, q, hq⟩ := lift_chosen c j each p (fun e he => hw e (hp ▸ he)) hz
    obtain rfl := j.injective (hr.trans jr.symm)
    simpa only [hd.1, zero_add, hq, ←dist_word, hp] using potential_value hd q
  have leg (k : LKey X) (w : Hist N) (key : hasKey w k) (e : Token N) (pre :
      e :: base.val <:+ w.val)
      (use : ∀ f ∈ w.val, c.uses f) : ∃ f, j (U.source f) = endOf N base.val ∧
          j (U.target f) = N.target e.1 ∧ Reaches U (U.target f) (U.leaf k.1) := by
    obtain ⟨hs, _, s, hs'⟩ := cut_after pre
    obtain ⟨z, hz, q, _⟩ := lift_chosen c j each s (fun f hf => use f (hs' f hf))
        ((jl k.1).trans key.1.symm)
    have neRoot : j z ≠ N.root := hz ▸ N.root_source _
    obtain ⟨f, ht, hsf, _⟩ := each z neRoot
    have used := use e (pre.mem (.head _))
    unfold Switching.uses at used
    have eq : c.pick (j z) neRoot = e := by convert used using 1; congr 1
    exact ⟨f, hsf.trans ((congrArg (N.source ∘ Prod.fst) eq).trans hs), (congrArg j ht).trans hz,
        ht ▸ path_reach q⟩
  have useP := fun e he => hc e (Or.inl he)
  have useQ := fun e he => hc e (Or.inr he)
  obtain ⟨f, hsf, htf, hf⟩ := leg x P kP a ha useP
  obtain ⟨g, hsg, htg, hg⟩ := leg y Q kQ b hb useQ
  have diff : f ≠ g := by
    intro eq
    have tgt := htf.symm.trans ((congrArg (j ∘ U.target) eq).trans htg)
    exact ne (congrArg Prod.fst (compat a (ha.mem (.head _)) b (hb.mem (.head _)) tgt))
  exact ⟨U, tt, inc, d, hd, (height useP _ ((jl _).trans kP.1.symm)).trans kP.2,
    (height useQ _ ((jl _).trans kQ.1.symm)).trans kQ.2, U.source f,
    (height (w := base) (fun e he => useP e (ha.mem (.tail _ he))) _ hsf).trans dh,
    f, g, diff, rfl, j.injective (hsg.trans hsf.symm), hf, hg⟩

private theorem diagram_iff (h : Indistinguishable N M) (x y : LKey X) (t : ℝ) : Diagram N x y t ↔
    Diagram M x y t :=
  ⟨fun p => diagram_of_observes ((same_forks h).mp (observes_of_diagram p)), fun q =>
      diagram_of_observes ((same_forks h).mpr (observes_of_diagram q))⟩

private abbrev plen {a b} (p : WPath N a b) := @Quiver.Path.length _ (weightedQuiver N) _ _ p

private theorem path_bound {a b} (p : WPath N a b) : plen p ≤ N.vertexCount := by
  obtain ⟨rank, hr⟩ := N.acyclic.exists_isTopologicalOrder
  suffices plen p + (rank a).val ≤ (rank b).val by
    have hb := (rank b).isLt
    simp only [Fintype.card_fin] at hb
    omega
  unfold plen
  induction p with
  | nil => simp
  | cons p e ih =>
    have h := hr (show (graph N).Adj _ _ from ⟨e.val.1, e.property.1, e.property.2.1⟩)
    rw [Fin.lt_def] at h
    simp only [Quiver.Path.length_cons]
    omega

private def Attained (N : WeightedDAG X) (a : Fin N.vertexCount) (n : ℕ) :=
  ∃ x, ∃ p : WPath N a (N.leaf x), plen p = n

private noncomputable def Ht (N : WeightedDAG X) (a : Fin N.vertexCount) : ℕ := by
  classical
  exact Nat.findGreatest (Attained N a) N.vertexCount

private theorem ht_max {a b n} (p : WPath N a (N.leaf b)) (h : plen p = n) : n ≤ Ht N a := by
  classical
  exact Nat.le_findGreatest (h ▸ path_bound p) (show Attained N a n from ⟨b, p, h⟩)

private theorem ht_attained (a : Fin N.vertexCount) : Attained N a (Ht N a) := by
  classical
  obtain ⟨x, h⟩ := has_leaf_below N a
  obtain ⟨p⟩ := nonempty_path (N := N) h
  exact Nat.findGreatest_spec (path_bound p) (show Attained N a (plen p) from ⟨x, p, rfl⟩)

private theorem ht_edge (N : WeightedDAG X) (e : Fin N.edgeCount) :
    Ht N (N.target e) < Ht N (N.source e) := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  obtain ⟨x, p, hp⟩ := ht_attained (N.target e)
  obtain ⟨l, hl⟩ := N.lengths_nonempty e
  let f : WArrow N (N.source e) (N.target e) := ⟨(e, l), rfl, rfl, hl⟩
  have h := ht_max (f.toPath.comp p) rfl
  change Quiver.Path.length _ = _ at hp
  simp only [plen, Quiver.Path.length_comp, Quiver.Path.length_toPath, hp] at h
  omega

private theorem ht_reach {a b} (h : Reaches N a b) : Ht N b ≤ Ht N a := by
  induction h with
  | refl => rfl
  | tail _ h ih => obtain ⟨e, rfl, rfl⟩ := h; exact (ht_edge N e).le.trans ih

private theorem ht_leaf (N : WeightedDAG X) (x) : Ht N (N.leaf x) = 0 := by
  obtain ⟨y, p, h⟩ := ht_attained (N.leaf x)
  by_contra hn
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  change Quiver.Path.length p = _ at h
  obtain ⟨a, f, q, _, _⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p (n := Ht N (N.leaf x)-1)
      (by omega)
  exact (N.leaves _).mp ⟨x, rfl⟩ f.val.1 f.property.1

private theorem leaf_of_ht_zero (h : Hist N) (hz : Ht N (endOf N h.val) = 0) : ∃ k, hasKey h k := by
  obtain ⟨x, hx⟩ := (N.leaves _).mpr (fun e he => Nat.not_lt_zero _ ((he ▸ ht_edge N e) |> fun ht =>
      hz ▸ ht))
  exact ⟨(x, dist h.val), hx.symm, rfl⟩

private theorem ht_mem {p : Hist N} {e} (he : e ∈ p.val) : Ht N (endOf N p.val) ≤ Ht N
    (N.target e.1) := by
  obtain ⟨r, hr⟩ := p.path
  exact ht_reach (word_reach r (by rwa [hr]))

private theorem choose_child (N : Network X) (hc : IsCanonical N.val) {v : Fin N.val.vertexCount}
    (vr : v ≠ N.val.root)
    (h : Ht N.val v ≠ 0) (avoid : Fin N.val.vertexCount) : ∃ e, N.val.source e = v ∧
        N.val.target e ≠ avoid := by
  by_contra! no
  have outgoing : ∃ e, N.val.source e = v := by
    by_contra! none
    obtain ⟨x, hx⟩ := (N.val.leaves _).mpr none
    exact h (hx ▸ ht_leaf N.val x)
  obtain ⟨e, he⟩ := outgoing
  exact hc v ⟨incoming_iff.mpr vr, e, he, fun f hf => N.property (Prod.ext (hf.trans he.symm)
      ((no _ hf).trans (no _ he).symm))⟩

private theorem Hist.ok (p : Hist N) : Compatible p p := by
  obtain ⟨r, hr⟩ := p.path
  exact fun _ he _ hf => word_targets_unique r (by rwa [hr]) (by rwa [hr])

private theorem Compatible.symm {p q : Hist N} (h : Compatible p q) : Compatible q p :=
  fun _ ha _ hb ht => (h _ hb _ ha ht.symm).symm

-- While growing two histories, every interior vertex on either arm precedes the
-- opposite tip in descending height order. Extend the higher tip first.
private def Safe (p q : Hist N) := Compatible p q ∧ endOf N p.val ≠ endOf N q.val ∧
  (∀ e ∈ p.val, N.target e.1 ≠ endOf N p.val → Ht N (endOf N q.val) ≤ Ht N (N.target e.1)) ∧
  (∀ e ∈ q.val, N.target e.1 ≠ endOf N q.val → Ht N (endOf N p.val) ≤ Ht N (N.target e.1))

private theorem Safe.symm {p q : Hist N} (s : Safe p q) : Safe q p := ⟨s.1.symm, s.2.1.symm,
    s.2.2.2, s.2.2.1⟩

private theorem safe_next {N : Network X} (hc : IsCanonical N.val) {p q : Hist N.val}
    (s : Safe p q) (ord : Ht N.val (endOf N.val q.val) ≤ Ht N.val (endOf N.val p.val))
    (hp : endOf N.val p.val ≠ N.val.root) (hn : Ht N.val (endOf N.val p.val) ≠ 0) :
    ∃ p' : Hist N.val, p.val <:+ p'.val ∧ Safe p' q ∧
      Ht N.val (endOf N.val p'.val) < Ht N.val (endOf N.val p.val) ∧
          endOf N.val p'.val ≠ N.val.root := by
  obtain ⟨e, he, away⟩ := choose_child N hc hp hn (endOf N.val q.val)
  obtain ⟨l, hl⟩ := N.val.lengths_nonempty e
  obtain ⟨p', hnew⟩ := p.push_valid (e, l) he hl
  have tip : endOf N.val p'.val = N.val.target e := by rw [hnew]; rfl
  have lt : Ht N.val (N.val.target e) < Ht N.val (endOf N.val p.val) := he ▸ ht_edge N.val e
  refine ⟨p', ⟨[(e, l)], hnew.symm⟩, ⟨?_, tip ▸ away, ?_, ?_⟩, tip ▸ lt, tip ▸ N.val.root_source e⟩
  · intro a ha b hb eq
    rw [hnew] at ha
    rcases List.mem_cons.mp ha with rfl | old
    · by_cases eq' : N.val.target b.1 = endOf N.val q.val
      · exact (away (eq.trans eq')).elim
      · exact (lt.not_ge (eq ▸ s.2.2.2 b hb eq')).elim
    · exact s.1 a old b hb eq
  · intro a ha ne
    rw [hnew] at ha
    rcases List.mem_cons.mp ha with rfl | old
    · exact (ne tip.symm).elim
    · exact ord.trans (ht_mem old)
  · intro b hb ne
    rw [tip]
    exact lt.le.trans (s.2.2.2 b hb ne)

private theorem safe_complete {N : Network X} (hc : IsCanonical N.val) (p q : Hist N.val)
    (hp : endOf N.val p.val ≠ N.val.root) (hq : endOf N.val q.val ≠ N.val.root) (safe : Safe p q) :
    ∃ P Q : Hist N.val, ∃ x y, p.val <:+ P.val ∧ q.val <:+ Q.val ∧ hasKey P x ∧ hasKey Q y ∧
        Compatible P Q := by
  induction n : Ht N.val (endOf N.val p.val) + Ht N.val (endOf N.val q.val)
      using Nat.strong_induction_on generalizing p q with
  | _ m ih =>
    by_cases h0 : m = 0
    · obtain ⟨x, hx⟩ := leaf_of_ht_zero p (by omega)
      obtain ⟨y, hy⟩ := leaf_of_ht_zero q (by omega)
      exact ⟨p, q, x, y, ⟨[], rfl⟩, ⟨[], rfl⟩, hx, hy, safe.1⟩
    · by_cases ord : Ht N.val (endOf N.val q.val) ≤ Ht N.val (endOf N.val p.val)
      · obtain ⟨p', pre, hs, lt, hr⟩ := safe_next hc safe ord hp (by omega)
        obtain ⟨P, Q, x, y, hp', hq', hx, hy, hc'⟩ := ih _ (by omega) p' q hr hq hs rfl
        exact ⟨P, Q, x, y, pre.trans hp', hq', hx, hy, hc'⟩
      · obtain ⟨q', pre, hs, lt, hr⟩ := safe_next hc safe.symm (by omega) hq (by omega)
        obtain ⟨P, Q, x, y, hp', hq', hx, hy, hc'⟩ := ih _ (by omega) p q' hp hr hs.symm rfl
        exact ⟨P, Q, x, y, hp', pre.trans hq', hx, hy, hc'⟩

private def Cover (h p : Hist N) (e : Token N) := p.val = e :: h.val

private theorem Cover.tip {h p : Hist N} {e} (c : Cover h p e) :
    endOf N p.val = N.target e.1 := by rw [c]; rfl

private theorem Cover.src {h p : Hist N} {e} (c : Cover h p e) : N.source e.1 = endOf N h.val :=
  (cut_after (h := h) (H := p) ⟨[], c.symm⟩).1

private theorem Cover.lt {h p : Hist N} {e} (c : Cover h p e) : Ht N (endOf N p.val) < Ht N
    (endOf N h.val) :=
  c.tip ▸ c.src ▸ ht_edge N e.1

private theorem Cover.gt {h p : Hist N} {e} (c : Cover h p e) : dist h.val < dist p.val :=
  dist_suffix_strict ⟨[e], c.symm⟩ (by intro he; have hh := congrArg List.length (he.trans c); simp
      at hh)

private theorem fork_children {N : Network X} (canon : IsCanonical N.val) {h p q : Hist N.val} {e f}
    (a : Cover h p e) (b : Cover h q f) (diff : N.val.target e.1 ≠ N.val.target f.1) :
    ∃ x y, Extends p x ∧ Extends q y ∧ Diagram N.val x y (dist h.val) := by
  have safe : Safe p q := by
    refine ⟨?_, a.tip ▸ b.tip ▸ diff, ?_, ?_⟩
    · intro s hs s' ht eq
      rw [a] at hs
      rw [b] at ht
      rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp ht with rfl | ht
      · exact (diff eq).elim
      · exact (a.lt.not_ge (a.tip ▸ eq ▸ ht_mem ht)).elim
      · exact (b.lt.not_ge (b.tip ▸ eq.symm ▸ ht_mem hs)).elim
      · exact h.ok _ hs _ ht eq
    · intro s hs ne
      rw [a] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact (ne a.tip.symm).elim
      · exact b.lt.le.trans (ht_mem hs)
    · intro s hs ne
      rw [b] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact (ne b.tip.symm).elim
      · exact a.lt.le.trans (ht_mem hs)
  obtain ⟨P, Q, x, y, hp, hq, kx, ky, comp⟩ := safe_complete canon p q (a.tip ▸ N.val.root_source
      e.1) (b.tip ▸ N.val.root_source f.1) safe
  exact ⟨x, y, ⟨P, kx, hp⟩, ⟨Q, ky, hq⟩, h, P, Q, kx, ky, rfl, comp, e, f, fun eq =>
      diff (congrArg N.val.target eq), a ▸ hp, b ▸ hq⟩

private theorem extCases {h : Hist N} {k} (hExt : Extends h k) : hasKey h k ∨ ∃ c e, Cover h c e ∧
    Extends c k := by
  obtain ⟨P, hP, pre, hpre⟩ := hExt
  rcases List.eq_nil_or_concat pre with rfl | ⟨l, e, rfl⟩
  · exact Or.inl ((Subtype.ext (by simpa using hpre) : h = P) ▸ hP)
  · have hh : l ++ (e :: h.val) = P.val := by simpa using hpre
    obtain ⟨c, hc⟩ := suffixHistory (p := P) (w := e :: h.val) ⟨l, hh⟩
    exact Or.inr ⟨c, e, hc, P, hP, l, hc ▸ hh⟩

-- Connect leaf observations if their paths can split at or beyond a specified depth.
private def Related (N : WeightedDAG X) (t : ℝ) := Relation.EqvGen (fun x y => ∃ s, t ≤ s ∧
    Diagram N x y s)

private theorem related_mono {a b} (hab : a ≤ b) {x y} (h : Related N b x y) : Related N a x y :=
  Relation.EqvGen.mono (fun _ _ ⟨s, hs, d⟩ => ⟨s, hab.trans hs, d⟩) _ _ h

private theorem related_connected {N : Network X} (canon : IsCanonical N.val) (h : Hist N.val)
    (nr : endOf N.val h.val ≠ N.val.root) {x y} (hx : Extends h x) (hy : Extends h y) :
        Related N.val (dist h.val) x y := by
  induction n : Ht N.val (endOf N.val h.val) using Nat.strong_induction_on generalizing h x y with
  | _ m ih =>
    by_cases hn : m = 0
    · have noChild {c e} (a : Cover h c e) : False := by have hh := a.lt; omega
      obtain kx | ⟨_, _, hh, _⟩ := extCases hx
      · obtain ky | ⟨_, _, hh, _⟩ := extCases hy
        · have eq := Prod.ext (N.val.leaf.injective (kx.1.symm.trans ky.1)) (kx.2.symm.trans ky.2)
          exact eq ▸ Relation.EqvGen.refl x
        · exact (noChild hh).elim
      · exact (noChild hh).elim
    have child {k} (hext : Extends h k) : ∃ c e, Cover h c e ∧ Extends c k := by
      obtain key | branch := extCases hext
      · have hz := (congrArg (Ht N.val) key.1).trans (ht_leaf _ _)
        omega
      · exact branch
    obtain ⟨p, e, a, cx⟩ := child hx
    obtain ⟨q, f, b, cy⟩ := child hy
    have link {p q : Hist N.val} {e f : Token N.val} {k l} (a : Cover h p e) (b : Cover h q f)
        (diff : N.val.target e.1 ≠ N.val.target f.1) (ck : Extends p k) (cl : Extends q l) :
            Related N.val (dist h.val) k l := by
      obtain ⟨k', l', ck', cl', fork⟩ := fork_children canon a b diff
      have left := ih _ (n ▸ a.lt) p (a.tip ▸ N.val.root_source _) ck ck' rfl
      have right := ih _ (n ▸ b.lt) q (b.tip ▸ N.val.root_source _) cl' cl rfl
      exact Relation.EqvGen.trans _ _ _ (related_mono a.gt.le left)
        (.trans _ _ _ (.rel _ _ ⟨_, le_rfl, fork⟩) (related_mono b.gt.le right))
    by_cases diff : N.val.target e.1 = N.val.target f.1
    · obtain ⟨g, hs, ht⟩ := choose_child N canon nr (by omega) (N.val.target e.1)
      obtain ⟨l, hl⟩ := N.val.lengths_nonempty g
      obtain ⟨R, cR⟩ := h.push_valid (g, l) hs hl
      obtain ⟨z, cz⟩ := extExists R
      exact Relation.EqvGen.trans _ _ _ (link a cR ht.symm cx cz) (link cR b (diff ▸ ht) cz cy)
    · exact link a b diff cx cy

private theorem suffix_of_weight {p q r : Hist N} (hp : p.val <:+ r.val) (hq : q.val <:+ r.val)
    (h : dist p.val ≤ dist q.val) : p.val <:+ q.val := by
  rcases List.suffix_or_suffix_of_suffix hp hq with h' | h'
  · exact h'
  by_contra hn
  have ne : q.val ≠ p.val := fun eq => hn (eq ▸ List.suffix_refl _)
  exact (dist_suffix_strict h' ne).not_ge h

private theorem extends_related {h : Hist N} (hn : NELP N) {x y} (r : Related N (dist h.val) x y) :
    Extends h x ↔ Extends h y := by
  induction r with
  | rel x y rel =>
    obtain ⟨s, hs, b, p, q, kp, kq, hb, _, e, f, _, hp, hq⟩ := rel
    have pre {T : Hist N} (j : Token N) (hh : j :: b.val <:+ T.val) : b.val <:+ T.val :=
      (show b.val <:+ j :: b.val from ⟨[j], rfl⟩).trans hh
    have shared {k : LKey X} {T : Hist N} (ht : hasKey T k) (pp : b.val <:+ T.val) : Extends h k ↔
        h.val <:+ b.val := by
      constructor
      · rintro ⟨R, hr, hh⟩
        obtain rfl := histKey_unique hn hr ht
        exact suffix_of_weight hh pp (hb ▸ hs)
      · exact fun hh => ⟨T, ht, hh.trans pp⟩
    exact (shared kp (pre e hp)).trans (shared kq (pre f hq)).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem same_related (h : Indistinguishable N M) {t x y} : Related N t x y ↔
    Related M t x y := by
  constructor <;> apply Relation.EqvGen.mono <;> rintro _ _ ⟨s, hs, rel⟩
  · exact ⟨s, hs, (diagram_iff h _ _ _).mp rel⟩
  · exact ⟨s, hs, (diagram_iff h _ _ _).mpr rel⟩

private theorem Hist.atRoot (h : Hist N) (hr : endOf N h.val = N.root) : h = rootHist N := by
  obtain ⟨p, hp⟩ := h.path
  generalize eq : endOf N h.val = z at p hp hr
  cases p with
  | nil => exact Subtype.ext hp.symm
  | cons p e => exact (N.root_source _ (e.property.2.1.trans hr)).elim

private theorem key_spectrum {k : LKey X} : (∃ p : Hist N, hasKey p k) ↔ Spectrum N k.1 k.2 := by
  constructor
  · rintro ⟨p, ht, hd⟩
    obtain ⟨r, hr⟩ : ∃ r : WPath N N.root (N.leaf k.1), word r = p.val := ht ▸ p.path
    exact ⟨r, (dist_word r).symm.trans ((congrArg dist hr).trans hd)⟩
  · rintro ⟨p, hp⟩
    exact ⟨histOf p, end_word _, (dist_word _).trans hp⟩

private theorem root_ext (N : WeightedDAG X) (k) : Extends (rootHist N) k ↔ Spectrum N k.1 k.2 := by
  rw [← key_spectrum]
  exact ⟨fun ⟨p, hp, _⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p, hp, p.val, List.append_nil _⟩⟩

private theorem key_iff_ext {h : Hist N} {k} : hasKey h k ↔ Extends h k ∧ dist h.val = k.2 := by
  refine ⟨fun key => ⟨⟨h, key, List.suffix_refl _⟩, key.2⟩, ?_⟩
  rintro ⟨⟨p, hp, pre⟩, hd⟩
  by_cases eq : h.val = p.val
  · exact (Subtype.ext eq : h = p) ▸ hp
  · exact ((dist_suffix_strict pre eq).ne (hd.trans hp.2.symm)).elim

private theorem leaf_ext {h : Hist N} {k : LKey X} (hk : hasKey h k) (l : LKey X) : Extends h l ↔
    l = k := by
  constructor
  · intro ex
    obtain kl | ⟨c, e, cov, _⟩ := extCases ex
    · exact Prod.ext (N.leaf.injective (kl.1.symm.trans hk.1)) (kl.2.symm.trans hk.2)
    · exact ((N.leaves _).mp ⟨k.1, rfl⟩ e.1 (cov.src.trans hk.1)).elim
  · rintro rfl; exact ⟨h, hk, List.suffix_refl _⟩

-- A rooted history is identified by its length and the leaf observations extending it.
private def Match (p : Hist N) (q : Hist M) : Prop := dist p.val = dist q.val ∧ ∀ k, Extends p k ↔
    Extends q k

private theorem Match.symm {p : Hist N} {q : Hist M} (h : Match p q) : Match q p :=
    ⟨h.1.symm, fun k => (h.2 k).symm⟩

private theorem common_prefix (hn : NELP N) {p q : Hist N} {k} (a : Extends p k) (b : Extends q k)
    (hd : dist p.val ≤ dist q.val) : p.val <:+ q.val := by
  obtain ⟨A, ha, pa⟩ := a
  obtain ⟨B, hb, pb⟩ := b
  obtain rfl := histKey_unique hn ha hb
  exact suffix_of_weight pa pb hd

private theorem Match.unique (hm : NELP M) {p : Hist N} {q r : Hist M} (a : Match p q) (b :
    Match p r) : q = r := by
  obtain ⟨k, hk⟩ := extExists p
  have qk := (a.2 _).mp hk
  have rk := (b.2 _).mp hk
  have eq := a.1.symm.trans b.1
  have pre := common_prefix hm qk rk eq.le
  exact Subtype.ext (pre.eq_of_length (le_antisymm pre.length_le (common_prefix hm rk qk
      eq.ge).length_le))

private theorem nonroot_pos {p : Hist N} (nr : endOf N p.val ≠ N.root) : 0 < dist p.val := by
  apply dist_suffix_strict (u := (rootHist N).val) (p := p) ⟨p.val, List.append_nil _⟩
  exact fun h => nr ((congrArg (endOf N) h).symm)

private theorem exists_match {N M : Network X} (cn : IsCanonical N.val) (cm : IsCanonical M.val)
    (hn : NELP N.val) (hm : NELP M.val) (obs : Indistinguishable N.val M.val) (h : Hist N.val) :
        ∃ g : Hist M.val, Match h g := by
  by_cases root : endOf N.val h.val = N.val.root
  · obtain rfl := h.atRoot root
    exact ⟨rootHist M.val, rfl, fun k => (root_ext _ _).trans ((same_spectrum obs _ _).trans
        (root_ext _ _).symm)⟩
  by_cases z : Ht N.val (endOf N.val h.val) = 0
  · obtain ⟨k, hk⟩ := leaf_of_ht_zero h z
    obtain ⟨g, hg⟩ := key_spectrum.mpr ((same_spectrum obs _ _).mp (key_spectrum.mp ⟨h, hk⟩))
    exact ⟨g, hk.2.trans hg.2.symm, fun l => (leaf_ext hk l).trans (leaf_ext hg l).symm⟩
  obtain ⟨e, hs, _⟩ := choose_child N cn root z N.val.root
  obtain ⟨f, hs', diff⟩ := choose_child N cn root z (N.val.target e)
  obtain ⟨l, hl⟩ := N.val.lengths_nonempty e
  obtain ⟨l', hl'⟩ := N.val.lengths_nonempty f
  obtain ⟨p, hp⟩ := h.push_valid (e, l) hs hl
  obtain ⟨q, hq⟩ := h.push_valid (f, l') hs' hl'
  obtain ⟨x, y, ⟨P, kP, eP⟩, _, diagram⟩ := fork_children cn (show Cover h p (e, l) from hp) hq
      diff.symm
  have xh : Extends h x := ⟨P, kP, (show h.val <:+ p.val from ⟨[(e, l)], hp.symm⟩).trans eP⟩
  obtain ⟨g, A, _, kA, _, hd, _, a, _, _, pre, _⟩ := (diagram_iff obs _ _ _).mp diagram
  have xg : Extends g x := ⟨A, kA, (show g.val <:+ a :: g.val from ⟨[a], rfl⟩).trans pre⟩
  have nr : endOf M.val g.val ≠ M.val.root := by
    intro eq
    have hh := nonroot_pos root
    rw [g.atRoot eq] at hd
    exact hh.ne hd
  refine ⟨g, hd.symm, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · have rel := (same_related obs).mp (related_connected cn h root xh hk)
    exact (extends_related hm (hd ▸ rel)).mp xg
  · have rel := (same_related obs).mpr (related_connected cm g nr xg hk)
    exact (extends_related hn (hd ▸ rel)).mp xh

private structure Unfold (N M : WeightedDAG X) where
  hist : Hist N ≃ Hist M
  match_hist : ∀ h, Match h (hist h)
  order : ∀ p q, p.val <:+ q.val ↔ (hist p).val <:+ (hist q).val
  root : hist (rootHist N) = rootHist M

private def Unfold.symm (u : Unfold N M) : Unfold M N where
  hist := u.hist.symm
  match_hist h := by simpa using (u.match_hist (u.hist.symm h)).symm
  order p q := by simpa using (u.order (u.hist.symm p) (u.hist.symm q)).symm
  root := u.hist.symm_apply_eq.mpr u.root.symm

private theorem unfold_network {N M : Network X} (cn : IsCanonical N.val) (cm : IsCanonical M.val)
    (hn : NELP N.val) (hm : NELP M.val) (obs : Indistinguishable N.val M.val) :
        Nonempty (Unfold N.val M.val) := by
  choose f hf using exists_match cn cm hn hm obs
  have inj : Function.Injective f := fun _ _ eq => (hf _).symm.unique hn (eq ▸ (hf _).symm)
  have sur : Function.Surjective f := by
    intro m
    obtain ⟨n, h⟩ := exists_match cm cn hm hn (fun D => (obs D).symm) m
    exact ⟨n, (hf _).unique hm h.symm⟩
  have ord {A B : WeightedDAG X} (hb : NELP B) {p q : Hist A} {p' q' : Hist B} (fp :
      Match p p') (fq : Match q q') (le : p.val <:+ q.val) : p'.val <:+ q'.val := by
    obtain ⟨k, Q, kQ, pre⟩ := extExists q
    by_cases eq : p.val = q.val
    · obtain rfl := Subtype.ext eq
      rw [fp.unique hb fq]
    · exact common_prefix hb ((fp.2 _).mp ⟨Q, kQ, le.trans pre⟩) ((fq.2 _).mp ⟨Q, kQ, pre⟩)
        (fp.1 ▸ fq.1 ▸ (dist_suffix_strict le eq).le)
  exact ⟨⟨Equiv.ofBijective f ⟨inj, sur⟩, hf, fun p q => ⟨ord hm (hf p) (hf q), ord hn (hf p).symm
      (hf q).symm⟩,
    (hf _).unique hm ⟨rfl, fun k => (root_ext _ _).trans ((same_spectrum obs _ _).trans
        (root_ext _ _).symm)⟩⟩⟩

private theorem lifted_cover {p q : Hist N} {e} (c : Cover p q e) (u : Unfold N M) :
    ∃ f, Cover (u.hist p) (u.hist q) f ∧ f.2 = e.2 := by
  have pre := (u.order p q).mp (show p.val <:+ q.val from ⟨[e], c.symm⟩)
  obtain ⟨xs, hxs⟩ := pre
  have diff : u.hist p ≠ u.hist q := u.hist.injective.ne (fun he => by
    have eq := congrArg Subtype.val he
    have lt := c.gt
    exact lt.ne (congrArg dist eq))
  cases xs with
  | nil => exact (diff (Subtype.ext (by simpa using hxs))).elim
  | cons f xs =>
    cases xs with
    | nil =>
      have cov : Cover (u.hist p) (u.hist q) f := hxs.symm
      have eq := (u.match_hist q).1
      rw [c, cov] at eq
      change e.2 + dist p.val = f.2 + dist (u.hist p).val at eq
      rw [(u.match_hist p).1] at eq
      exact ⟨f, cov, (add_right_cancel eq).symm⟩
    | cons g xs =>
      let tail := (g :: xs) ++ (u.hist p).val
      obtain ⟨m, hm⟩ := suffixHistory (p := u.hist q) (w := tail) ⟨[f], hxs⟩
      let r := u.hist.symm m
      have mid : u.hist r = m := u.hist.apply_symm_apply m
      have l : p.val <:+ r.val := (u.order _ _).mpr (mid ▸ hm ▸ (show (u.hist p).val <:+ tail from
          ⟨g :: xs, rfl⟩))
      have rr : r.val <:+ q.val := (u.order _ _).mpr (mid ▸ hm ▸ (show tail <:+ (u.hist q).val from
          ⟨[f], hxs⟩))
      have h1 : p.val.length ≠ r.val.length := by
        intro he
        obtain eq := congrArg (fun z : Hist N => (u.hist z).val.length) (Subtype.ext
            (l.eq_of_length he))
        simp [mid, hm, tail] at eq
        omega
      have h2 : r.val.length ≠ q.val.length := by
        intro he
        have eq := congrArg (fun z : Hist N => (u.hist z).val.length) (Subtype.ext
            (rr.eq_of_length he))
        simp [mid, hm, ←hxs, tail] at eq
      have a := l.length_le
      have b := rr.length_le
      have co := congrArg List.length c
      simp only [List.length_cons] at co
      omega

private theorem u_key (u : Unfold N M) (p : Hist N) (k) : hasKey p k ↔ hasKey (u.hist p) k := by
  simp only [key_iff_ext, (u.match_hist p).1, (u.match_hist p).2 k]

private theorem u_len (u : Unfold N M) (h : Hist N) : (u.hist h).val.length = h.val.length := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  obtain ⟨z, p, hp⟩ := h.property
  suffices (u.hist (histOf p)).val.length = (word p).length by
    simpa only [show histOf p = h from Subtype.ext hp, hp] using this
  clear hp h
  induction p with
  | nil => rw [show histOf _ = rootHist N from rfl, u.root]; rfl
  | cons p e ih =>
    obtain ⟨f, hf, _⟩ := lifted_cover (show Cover (histOf p) (histOf (p.cons e)) e.val from rfl) u
    rw [hf, List.length_cons, ih]
    rfl

private theorem word_len {a b} (p : WPath N a b) : (word p).length = plen p := by
  induction p with
  | nil => rfl
  | cons p e ih => exact congrArg (· + 1) ih

private theorem path_of_extension {p q : Hist N} (L : List (Token N)) (eq : L ++ p.val = q.val) :
    ∃ r : WPath N (endOf N p.val) (endOf N q.val), word r = L := by
  obtain ⟨s, hs⟩ := q.path
  obtain ⟨v, a, b, ha, hb⟩ := path_cut s L _ (hs.trans eq.symm)
  have eq' : endOf N p.val = v := (congrArg (endOf N) ha).symm.trans (end_word _)
  exact eq' ▸ ⟨b, hb⟩

private theorem extend_word (p : Hist N) {b} (s : WPath N (endOf N p.val) b) : ∃ q : Hist N,
    q.val = word s ++ p.val ∧ endOf N q.val = b := by
  let _instN : Quiver (Fin N.vertexCount) := weightedQuiver N
  obtain ⟨r, hr⟩ := p.path
  exact ⟨histOf (r.comp s), (word_comp _ _).trans (congrArg (word s ++ ·) hr), end_word _⟩

private theorem u_ht (u : Unfold N M) (h : Hist N) : Ht N (endOf N h.val) = Ht M (endOf M
    (u.hist h).val) := by
  have one {A B : WeightedDAG X} (F : Unfold A B) (p : Hist A) :
      Ht A (endOf A p.val) ≤ Ht B (endOf B (F.hist p).val) := by
    obtain ⟨x, s, hs⟩ := ht_attained (endOf A p.val)
    obtain ⟨q, hq, ht⟩ := extend_word p s
    have k := (u_key F q (x, dist q.val)).mp ⟨ht, rfl⟩
    obtain ⟨L, hL⟩ := (F.order _ _).mp (show p.val <:+ q.val from ⟨_, hq.symm⟩)
    obtain ⟨r, hr⟩ := path_of_extension _ hL
    have hlength : plen r = plen s := by
      have h1 := congrArg List.length hL
      have h2 := congrArg List.length hq
      simp only [List.length_append, u_len] at h1 h2
      rw [← word_len, ←word_len, hr]
      omega
    have atLeaf : ∃ s' : WPath B (endOf B (F.hist p).val) (B.leaf x), plen s' = Ht A
        (endOf A p.val) :=
      k.1 ▸ ⟨r, hlength.trans hs⟩
    obtain ⟨s', hs'⟩ := atLeaf
    exact ht_max s' hs'
  apply le_antisymm (one u h)
  simpa only [Unfold.symm, Equiv.symm_apply_apply] using one u.symm (u.hist h)

private theorem hist_arrive (N : WeightedDAG X) (z) : ∃ p : Hist N, endOf N p.val = z := by
  obtain ⟨p⟩ := nonempty_path (N := N) (N.reachable z)
  exact ⟨histOf p, end_word p⟩

private theorem same_segment (hn : NELP N) {p q A B : Hist N} (L L' : List (Token N)) (hL :
    L ++ p.val = A.val)
    (hL' : L' ++ q.val = B.val) (src : endOf N p.val = endOf N q.val) (dst :
        endOf N A.val = endOf N B.val)
    (we : dist L = dist L') : L = L' := by
  obtain ⟨r, hr⟩ := path_of_extension L hL
  obtain ⟨s, hs⟩ := path_of_extension L' hL'
  have aligned : ∃ s' : WPath N (endOf N p.val) (endOf N A.val), word s' = L' := src ▸ dst ▸ ⟨s, hs⟩
  obtain ⟨s', hs'⟩ := aligned
  have eq : total r = total s' := by rw [← dist_word, ←dist_word, hr, hs', we]
  exact hr.symm.trans ((congrArg word (hn _ _ eq)).trans hs')

private theorem extend_at (p : Hist N) {a b} (h : endOf N p.val = a) (r : WPath N a b) :
    ∃ q : Hist N, q.val = word r ++ p.val ∧ endOf N q.val = b := by
  subst a
  exact extend_word p r

-- At two occurrences of the same parent vertex, a common weighted outgoing
-- edge has the same image: append one fixed continuation to a labelled leaf,
-- then use NELP on the two continuations starting at the image parent.
private theorem rebase_edge (u : Unfold N M) (hm : NELP M) {p q a b : Hist N} {e} (pa :
    Cover p a e) (qb : Cover q b e)
    (same : endOf M (u.hist p).val = endOf M (u.hist q).val) : endOf M (u.hist a).val = endOf M
        (u.hist b).val := by
  obtain ⟨f, hf, _⟩ := lifted_cover pa u
  obtain ⟨g, hg, _⟩ := lifted_cover qb u
  obtain ⟨x, path⟩ := has_leaf_below N (N.target e.1)
  obtain ⟨r⟩ := nonempty_path (N := N) path
  obtain ⟨A, hA', ta⟩ := extend_at a pa.tip r
  obtain ⟨B, hB', tb⟩ := extend_at b qb.tip r
  have kA := (u_key u A (x, dist A.val)).mp ⟨ta, rfl⟩
  have kB := (u_key u B (x, dist B.val)).mp ⟨tb, rfl⟩
  obtain ⟨S, hS⟩ := (u.order _ _).mp (show a.val <:+ A.val from ⟨_, hA'.symm⟩)
  obtain ⟨R, hR⟩ := (u.order _ _).mp (show b.val <:+ B.val from ⟨_, hB'.symm⟩)
  have xs : (S ++ [f]) ++ (u.hist p).val = (u.hist A).val := by rw [hf] at hS; simpa
      [List.append_assoc] using hS
  have ys : (R ++ [g]) ++ (u.hist q).val = (u.hist B).val := by rw [hg] at hR; simpa
      [List.append_assoc] using hR
  have weightEq : dist (S ++ [f]) = dist (R ++ [g]) := by
    have x1 := congrArg dist xs
    have x2 := congrArg dist ys
    rw [dist_append, ← (u.match_hist p).1, ← (u.match_hist A).1, hA', dist_append (word r),
        pa] at x1
    rw [dist_append, ← (u.match_hist q).1, ← (u.match_hist B).1, hB', dist_append (word r),
        qb] at x2
    change _ + dist p.val = dist (word r) + (e.2 + dist p.val) at x1
    change _ + dist q.val = dist (word r) + (e.2 + dist q.val) at x2
    rw [← add_assoc] at x1 x2
    exact (add_right_cancel x1).trans (add_right_cancel x2).symm
  have hfg := List.append_inj_right' (same_segment hm _ _ xs ys same (kA.1.trans kB.1.symm)
      weightEq) (by simp)
  exact hf.tip.trans ((congrArg (M.target ∘ Prod.fst) (List.cons.inj hfg).1).trans hg.tip.symm)

private theorem comp_pre {p q a b : Hist N} (h : Compatible p q) (ha : a.val <:+ p.val) (hb :
    b.val <:+ q.val) : Compatible a b :=
  fun _ hx _ hy => h _ (ha.mem hx) _ (hb.mem hy)

private theorem hist_cases (p : Hist N) : p = rootHist N ∨ ∃ q e, Cover q p e := by
  cases he : p.val with
  | nil => exact Or.inl (Subtype.ext he)
  | cons e l =>
    obtain ⟨q, hq⟩ := suffixHistory (p := p) (w := l) ⟨[e], he.symm⟩
    exact Or.inr ⟨q, e, he.trans (congrArg (e :: ·) hq.symm)⟩

private theorem Cover.pre {p q : Hist N} {e} (c : Cover p q e) : p.val <:+ q.val := ⟨[e], c.symm⟩

private theorem comp_end (p q : Hist N) (h : Compatible p q) (e : endOf N p.val = endOf N q.val) :
    p = q := by
  induction n : p.val.length using Nat.strong_induction_on generalizing p q with
  | _ m ih =>
    obtain rfl | ⟨a, f, ca⟩ := hist_cases p
    · exact (q.atRoot e.symm).symm
    obtain rfl | ⟨b, g, cb⟩ := hist_cases q
    · exact p.atRoot e
    have fg := h f (ca ▸ List.mem_cons_self) g (cb ▸ List.mem_cons_self) (ca.tip.symm.trans
        (e.trans cb.tip))
    obtain rfl := fg
    have size := congrArg List.length ca
    simp only [List.length_cons] at size
    have ab := ih a.val.length (by omega) a b (comp_pre h ca.pre cb.pre) (ca.src.symm.trans cb.src)
        rfl
    exact Subtype.ext (ca.trans ((congrArg (fun z : Hist N => f :: z.val) ab).trans cb.symm))

private theorem ht_pre {p q : Hist N} (h : p.val <:+ q.val) : Ht N (endOf N q.val) ≤ Ht N
    (endOf N p.val) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨r, _⟩ := path_of_extension L hL
  exact ht_reach (path_reach r)

private theorem mem_at_tip {p : Hist N} {e} (he : e ∈ p.val) : ∃ (q : Hist N) (l : List (Token N)),
    q.val <:+ p.val ∧ q.val = e :: l := by
  obtain ⟨xs, ys, eq⟩ := List.mem_iff_append.mp he
  obtain ⟨q, hq⟩ := suffixHistory (p := p) (w := e :: ys) ⟨xs, eq.symm⟩
  exact ⟨q, ys, hq ▸ ⟨xs, eq.symm⟩, hq⟩

private theorem difference_suffix {α : Type*} (xs ys : List α) (hx : ¬ xs <:+ ys) (hy :
    ¬ ys <:+ xs) :
    ∃ l a b, a ≠ b ∧ a :: l <:+ xs ∧ b :: l <:+ ys := by
  classical
  induction n : xs.length using Nat.strong_induction_on generalizing xs ys with
  | _ m ih =>
    obtain rfl | ⟨x, a, rfl⟩ := List.eq_nil_or_concat xs
    · exact (hx ⟨ys, List.append_nil _⟩).elim
    obtain rfl | ⟨y, b, rfl⟩ := List.eq_nil_or_concat ys
    · exact (hy ⟨_, List.append_nil _⟩).elim
    by_cases eq : a = b
    · subst b
      have extend {a : α} {x y : List α} : x <:+ y → x.concat a <:+ y.concat a := by
        rintro ⟨w, rfl⟩
        exact ⟨w, by simp⟩
      obtain ⟨l, c, d, hcd, ⟨w, hw⟩, ⟨w', hw'⟩⟩ := ih x.length (by simp at n; omega) x y (fun h =>
          hx (extend h)) (fun h => hy (extend h)) rfl
      exact ⟨l.concat a, c, d, hcd, ⟨w, by simp [← hw]⟩, ⟨w', by simp [← hw']⟩⟩
    · exact ⟨[], a, b, eq, ⟨x, by simp⟩, ⟨y, by simp⟩⟩

private theorem diagram_of_comp (hn : NELP N) {p q : Hist N} {x y} (px : hasKey p x) (qy :
    hasKey q y)
    (ne : p ≠ q) (h : Compatible p q) : ∃ t, Diagram N x y t := by
  have notPre {A B : Hist N} {x y} (xA : hasKey A x) (yB : hasKey B y) (diff : A ≠ B) :
      ¬ A.val <:+ B.val := by
    intro pre
    obtain rfl := (leaf_ext xA y).mp ⟨B, yB, pre⟩
    exact diff (histKey_unique hn xA yB)
  obtain ⟨l, a, b, diff, ha, hb⟩ := difference_suffix p.val q.val (notPre px qy ne)
      (notPre qy px ne.symm)
  obtain ⟨H, hH⟩ := suffixHistory (p := p) ((show l <:+ a :: l from ⟨[a], rfl⟩).trans ha)
  exact ⟨dist H.val, H, p, q, px, qy, rfl, h, a, b, fun eq =>
      diff (h _ (ha.mem (.head _)) _ (hb.mem (.head _)) (congrArg N.target eq)), hH ▸ ha, hH ▸ hb⟩

private theorem comp_leaves (u : Unfold N M) (hn : NELP N) (hm : NELP M) (obs :
    Indistinguishable N M)
    {P Q : Hist N} {x y} (px : hasKey P x) (qy : hasKey Q y) (h : Compatible (u.hist P) (u.hist Q))
        : Compatible P Q := by
  by_cases eq : P = Q
  · subst Q; exact P.ok
  obtain ⟨t, d⟩ := diagram_of_comp hm ((u_key _ _ _).mp px) ((u_key _ _ _).mp qy)
      (u.hist.injective.ne eq) h
  obtain ⟨_, P', Q', px', qy', _, comp, _⟩ := (diagram_iff obs _ _ _).mpr d
  obtain rfl := histKey_unique hn px px'
  obtain rfl := histKey_unique hn qy qy'
  exact comp

-- Identify endpoints in descending height order, where height counts edges to a furthest leaf.
private def Above (u : Unfold N M) (h : ℕ) := ∀ (a b : Hist N), h < Ht N (endOf N a.val) →
    h < Ht N (endOf N b.val) →
  (endOf N a.val = endOf N b.val ↔ endOf M (u.hist a).val = endOf M (u.hist b).val)

private theorem Above.symm {u : Unfold N M} {h} (ha : Above u h) : Above u.symm h := by
  intro a b hA hB
  have h₁ := u_ht u.symm a
  have h₂ := u_ht u.symm b
  simpa only [Unfold.symm, Equiv.apply_symm_apply] using (ha (u.hist.symm a) (u.hist.symm b)
      (h₁ ▸ hA) (h₂ ▸ hB)).symm

private theorem comp_above {u : Unfold N M} {h} (ha : Above u h) {a b : Hist N}
    (ac : h < Ht N (endOf N a.val)) (bc : h < Ht N (endOf N b.val)) (cmp : Compatible a b) :
        Compatible (u.hist a) (u.hist b) := by
  intro e he f hf eq
  obtain ⟨A, l, preA, valA⟩ := mem_at_tip he
  obtain ⟨B, l', preB, valB⟩ := mem_at_tip hf
  obtain ⟨r, rfl⟩ := u.hist.surjective A
  obtain ⟨s, rfl⟩ := u.hist.surjective B
  have ra := (u.order _ _).mpr preA
  have sb := (u.order _ _).mpr preB
  have tip := (ha r s (ac.trans_le (ht_pre ra)) (bc.trans_le (ht_pre sb))).mpr
    (show endOf M (u.hist r).val = endOf M (u.hist s).val by rw [valA, valB]; exact eq)
  have rs := comp_end r s (comp_pre cmp ra sb) tip
  exact (List.cons.inj (valA.symm.trans ((congrArg (fun z : Hist N => (u.hist z).val) rs).trans
      valB))).1

private theorem chosen_hist (c : Switching N) (z) : ∃ h : Hist N, endOf N h.val = z ∧ ∀ e ∈ h.val,
    c.uses e := by
  induction c.rooted z with
  | refl => exact ⟨rootHist N, rfl, fun _ he => by cases he⟩
  | tail _ step ih =>
    obtain ⟨p, hp, ok⟩ := ih
    obtain ⟨e, hc, hs, ht⟩ := step
    have valid := c.weight (N.target e.1) (N.root_source e.1)
    rw [show c.pick _ _ = e from hc] at valid
    obtain ⟨q, hq⟩ := p.push_valid e (hs.trans hp.symm) valid
    refine ⟨q, (show Cover p q e from hq).tip.trans ht, ?_⟩
    intro f hf
    rw [hq] at hf
    exact (List.mem_cons.mp hf).elim (fun he => he ▸ hc) (ok _)

private theorem together_parents (N : WeightedDAG X) (v w) : ∃ p q : Hist N, endOf N p.val = v ∧
    endOf N q.val = w ∧ Compatible p q := by
  obtain ⟨c, _⟩ := switch_prescribe (N := N) ∅ (by simp) (by simp)
  obtain ⟨p, hp, pa⟩ := chosen_hist c v
  obtain ⟨q, hq, qa⟩ := chosen_hist c w
  refine ⟨p, q, hp, hq, ?_⟩
  intro e he f hf eq
  have p' := pa e he
  have q' := qa f hf
  unfold Switching.uses at p' q'
  have matchPick : c.pick _ (N.root_source e.1) = c.pick _ (N.root_source f.1) := by congr 1
  exact p'.symm.trans (matchPick.trans q')

private theorem safe_level {p q A B : Hist N} {e f} (pe : Cover p A e) (qf : Cover q B f) (parents :
    Compatible p q)
    (eq : Ht N (endOf N A.val) = Ht N (endOf N B.val)) (ne : endOf N A.val ≠ endOf N B.val) :
        Safe A B := by
  refine ⟨?_, ne, fun g hg _ => eq ▸ ht_mem hg, fun g hg _ => eq ▸ ht_mem hg⟩
  intro a ha b hb ht
  rw [pe] at ha
  rw [qf] at hb
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
  · exact (ne (pe.tip.trans (ht.trans qf.tip.symm))).elim
  · have hh := qf.lt.trans_le (ht_mem hb)
    exact (lt_irrefl _ ((pe.tip.trans ht) ▸ eq ▸ hh)).elim
  · have hh := pe.lt.trans_le (ht_mem ha)
    exact (lt_irrefl _ ((qf.tip.trans ht.symm) ▸ eq ▸ hh)).elim
  · exact parents a ha b hb ht

private theorem fold_level {N M : Network X} (cn : IsCanonical M.val) (hn : NELP N.val) (hm :
    NELP M.val)
    (obs : Indistinguishable N.val M.val) (u : Unfold N.val M.val) (h : ℕ) (above : Above u h)
    (s t : Hist N.val) (hs : Ht N.val (endOf N.val s.val) = h) (same :
        endOf N.val s.val = endOf N.val t.val) :
    endOf M.val (u.hist s).val = endOf M.val (u.hist t).val := by
  by_cases root : endOf N.val s.val = N.val.root
  · rw [s.atRoot root, t.atRoot (same.symm.trans root)]
  obtain eq | ⟨p, e, cp⟩ := hist_cases s
  · exact (root (eq ▸ rfl)).elim
  obtain eq | ⟨q, f, cq⟩ := hist_cases t
  · exact (root (same.trans (eq ▸ rfl))).elim
  have ph : h < Ht N.val (endOf N.val p.val) := hs ▸ cp.lt
  have qh : h < Ht N.val (endOf N.val q.val) := hs ▸ same ▸ cq.lt
  obtain ⟨P, Q, pP, qQ, cmp⟩ := together_parents N.val (endOf N.val p.val) (endOf N.val q.val)
  obtain ⟨A, pA⟩ := P.push_valid e (cp.src.trans pP.symm) ((cut_after (h := p) (H :=
      s) ⟨[], cp.symm⟩).2.1)
  obtain ⟨B, qB⟩ := Q.push_valid f (cq.src.trans qQ.symm) ((cut_after (h := q) (H :=
      t) ⟨[], cq.symm⟩).2.1)
  have ca : Cover P A e := pA
  have cb : Cover Q B f := qB
  have aa := rebase_edge u hm cp ca ((above p P ph (pP ▸ ph)).mp pP.symm)
  have bb := rebase_edge u hm cq cb ((above q Q qh (qQ ▸ qh)).mp qQ.symm)
  rw [aa, bb]
  have ef : N.val.target e.1 = N.val.target f.1 := cp.tip.symm.trans (same.trans cq.tip)
  by_cases equal : e = f
  · obtain rfl := equal
    have equalP := comp_end _ _ cmp (ca.src.symm.trans cb.src)
    exact congrArg (fun H : Hist N.val => endOf M.val (u.hist H).val)
      (Subtype.ext (pA.trans ((congrArg (fun z : Hist N.val => e :: z.val) equalP).trans qB.symm)))
  by_contra ne
  obtain ⟨e', pa, _⟩ := lifted_cover ca u
  obtain ⟨f', qb, _⟩ := lifted_cover cb u
  have heights := (u_ht u A).symm.trans ((congrArg (Ht N.val) (ca.tip.trans
      (ef.trans cb.tip.symm))).trans (u_ht u B))
  have safe := safe_level pa qb (comp_above above (pP ▸ ph) (qQ ▸ qh) cmp) heights ne
  obtain ⟨C, D, x, y, hC, hD, kC, kD, co⟩ := safe_complete cn _ _ (pa.tip ▸ M.val.root_source _)
      (qb.tip ▸ M.val.root_source _) safe
  obtain ⟨C, rfl⟩ := u.hist.surjective C
  obtain ⟨D, rfl⟩ := u.hist.surjective D
  have full := comp_leaves u hn hm obs ((u_key u C x).mpr kC) ((u_key u D y).mpr kD) co
  have localComp := comp_pre full ((u.order _ _).mpr hC) ((u.order _ _).mpr hD)
  exact equal (localComp e (ca ▸ List.mem_cons_self) f (cb ▸ List.mem_cons_self) ef)

private theorem fold_all {N M : Network X} (cn : IsCanonical N.val) (cm : IsCanonical M.val)
    (hn : NELP N.val) (hm : NELP M.val) (obs : Indistinguishable N.val M.val) (u :
        Unfold N.val M.val) (a b : Hist N.val) :
    endOf N.val a.val = endOf N.val b.val ↔ endOf M.val (u.hist a).val = endOf M.val
        (u.hist b).val := by
  have bound (p : Hist N.val) : Ht N.val (endOf N.val p.val) ≤ N.val.vertexCount := by
    obtain ⟨_, r, hr⟩ := ht_attained (endOf N.val p.val)
    exact hr ▸ path_bound r
  have classify (n : ℕ) : ∀ a b : Hist N.val, N.val.vertexCount - Ht N.val (endOf N.val a.val) = n →
      (endOf N.val a.val = endOf N.val b.val ↔ endOf M.val (u.hist a).val = endOf M.val
          (u.hist b).val) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b rank
      let h := Ht N.val (endOf N.val a.val)
      have higher : Above u h := by
        intro p q hp _
        have ba := bound p
        have ba' := bound a
        change Ht N.val (endOf N.val a.val) < _ at hp
        exact ih _ (by omega) p q rfl
      constructor
      · exact fold_level cm hn hm obs u h higher a b rfl
      · intro eq
        have heightA := u_ht u a
        have result := fold_level cn hm hn (fun D => (obs D).symm) u.symm h higher.symm
          (u.hist a) (u.hist b) heightA.symm eq
        simpa only [Unfold.symm, Equiv.symm_apply_apply] using result
  exact classify _ a b rfl

private theorem canonical_rigidity {N M : Network X} (cn : IsCanonical N.val) (cm :
    IsCanonical M.val)
    (hn : NELP N.val) (hm : NELP M.val) (obs : Indistinguishable N.val M.val) :
        Nonempty (Iso N.val M.val) := by
  classical
  obtain ⟨u⟩ := unfold_network cn cm hn hm obs
  choose rep hrep using hist_arrive N.val
  let v (z) := endOf M.val (u.hist (rep z)).val
  have ends (p : Hist N.val) : v (endOf N.val p.val) = endOf M.val (u.hist p).val :=
    (fold_all cn cm hn hm obs u _ _).mp (hrep _)
  have vinj : Function.Injective v := fun a b eq =>
      (hrep a).symm.trans (((fold_all cn cm hn hm obs u _ _).mpr eq).trans (hrep b))
  have vsur : Function.Surjective v := by
    intro z
    obtain ⟨p, hp⟩ := hist_arrive M.val z
    obtain ⟨p, rfl⟩ := u.hist.surjective p
    exact ⟨_, (ends p).trans hp⟩
  let vertex := Equiv.ofBijective v ⟨vinj, vsur⟩
  have ends' (p : Hist M.val) : vertex.symm (endOf M.val p.val) = endOf N.val (u.hist.symm p).val :=
      by
    apply vertex.symm_apply_eq.mpr
    change endOf M.val p.val = v _
    simpa only [Equiv.apply_symm_apply] using (ends (u.hist.symm p)).symm
  have correspondence {A B : WeightedDAG X} (F : Unfold A B) (V :
      Fin A.vertexCount ≃ Fin B.vertexCount)
      (H : ∀ p : Hist A, V (endOf A p.val) = endOf B (F.hist p).val) (e) (l : ℝ) (hl :
          l ∈ A.lengths e) :
      ∃ f, V (A.source e) = B.source f ∧ V (A.target e) = B.target f ∧ l ∈ B.lengths f := by
    obtain ⟨p, hp⟩ := hist_arrive A (A.source e)
    obtain ⟨q, hq⟩ := p.push_valid (e, l) hp.symm hl
    have c : Cover p q (e, l) := hq
    obtain ⟨f, hf, hlen⟩ := lifted_cover c F
    exact ⟨f.1, (congrArg V hp.symm).trans ((H p).trans hf.src.symm),
      (congrArg V c.tip.symm).trans ((H q).trans hf.tip), by
        have valid := (cut_after (h := F.hist p) (H := F.hist q) (e := f) ⟨[], hf.symm⟩).2.1
        rwa [show f.2 = l from hlen] at valid⟩
  have forward := correspondence u vertex ends
  have backward := correspondence u.symm vertex.symm ends'
  choose edge src tgt w using fun e => forward e (N.val.lengths_nonempty e).choose
      (N.val.lengths_nonempty e).choose_spec
  have matchE e f (hs : vertex (N.val.source e) = M.val.source f) (ht :
      vertex (N.val.target e) = M.val.target f) : edge e = f :=
    M.property (Prod.ext ((src e).symm.trans hs) ((tgt e).symm.trans ht))
  have einj : Function.Injective edge := fun a b eq => N.property (Prod.ext
    (vertex.injective ((src a).trans ((congrArg M.val.source eq).trans (src b).symm)))
    (vertex.injective ((tgt a).trans ((congrArg M.val.target eq).trans (tgt b).symm))))
  have esur : Function.Surjective edge := by
    intro f
    obtain ⟨l, hl⟩ := M.val.lengths_nonempty f
    obtain ⟨e, hs, ht, _⟩ := backward _ _ hl
    exact ⟨e, matchE _ _ (vertex.symm_apply_eq.mp hs).symm (vertex.symm_apply_eq.mp ht).symm⟩
  refine ⟨⟨vertex, Equiv.ofBijective edge ⟨einj, esur⟩, src, tgt, ?_, ?_, ?_⟩⟩
  · have eq := ends (rootHist N.val)
    rw [u.root] at eq
    exact eq
  · intro x
    obtain ⟨p, hp⟩ := hist_arrive N.val (N.val.leaf x)
    have key := (u_key u p (x, dist p.val)).mp ⟨hp, rfl⟩
    exact (congrArg v hp.symm).trans ((ends p).trans key.1)
  · intro e
    change N.val.lengths e = M.val.lengths (edge e)
    ext l
    constructor
    · intro hl
      obtain ⟨f, hs, ht, hf⟩ := forward _ _ hl
      exact matchE _ _ hs ht ▸ hf
    · intro hl
      obtain ⟨e', hs, ht, he⟩ := backward _ _ hl
      have eq := matchE e' (edge e) (vertex.symm_apply_eq.mp hs).symm (vertex.symm_apply_eq.mp
          ht).symm
      exact einj eq ▸ he

/-- Every finite phylogenetic network has an indistinguishable funnel-free canonical form
obtained by R1 and R2 until neither applies. Every reachable terminal reduction state has
no parallel edges and is a canonical form. If the input has NELP, every such result has
NELP, and its canonical NELP form is unique up to isomorphism.

Two NELP networks are indistinguishable if and only if their canonical NELP forms are
isomorphic. A canonical NELP network is itself the unique canonical NELP network, up to
isomorphism, with its displayed weighted trees, and is therefore reconstructible from them.

The finite rooted-DAG convention is explicit in `WeightedDAG`; edge-length sets need not
be finite. Ordinary networks have no parallel edges, while reduction states retain them
until R2. All finite vertex and edge carriers are represented by `Fin` indices, and
isomorphisms preserve roots, taxon labels, incidence and length sets.

Source: F. Pardi and C. Scornavacca, "Reconstructible phylogenetic networks: do not
distinguish the indistinguishable", PLoS Computational Biology 11 (2015), e1004135,
Theorem 1, Corollaries 1–2 and Methods (R1–R2), https://doi.org/10.1371/journal.pcbi.1004135. -/
public theorem funnelFreeCanonicalForm (X : Type*) (N : Network X) :
    (∃ C : Network X, IsCanonicalForm N C ∧
      Relation.ReflTransGen Reduction N.val C.val ∧
      (∀ M : WeightedDAG X, ¬ Reduction C.val M) ∧
      (NELP N.val → NELP C.val ∧
        ∀ D : Network X, IsCanonicalForm N D → NELP D.val →
          Nonempty (Iso C.val D.val))) ∧
    (∀ M : WeightedDAG X, Relation.ReflTransGen Reduction N.val M →
      (∀ M' : WeightedDAG X, ¬ Reduction M M') →
      ∃ h : NoParallel M, IsCanonicalForm N ⟨M, h⟩ ∧ (NELP N.val → NELP M)) ∧
    (∀ N₂ C₁ C₂ : Network X, NELP N.val → NELP N₂.val →
      IsCanonicalForm N C₁ → IsCanonicalForm N₂ C₂ → NELP C₁.val → NELP C₂.val →
      (Indistinguishable N.val N₂.val ↔ Nonempty (Iso C₁.val C₂.val))) ∧
    (IsCanonical N.val → NELP N.val →
      ∀ D : Network X, IsCanonical D.val → NELP D.val →
        Indistinguishable N.val D.val → Nonempty (Iso N.val D.val)) := by
  have displayed {A B : WeightedDAG X} (path : Relation.ReflTransGen Reduction A B) :
      Indistinguishable A B := by
    intro T
    induction path with
    | refl => exact Iff.rfl
    | tail _ step ih => exact ih.trans (step.elim display_of_r1 display_of_r2 T)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hc, path, done⟩ := existsCanonicalTerminal N.val
    refine ⟨C, ⟨hc, displayed path⟩, path, done, fun hn => ⟨nelp_of_reductions path hn, ?_⟩⟩
    intro D hd hdn
    exact canonical_rigidity hc hd.1 (nelp_of_reductions path hn) hdn
      (fun T => ((displayed path T).symm).trans (hd.2 T))
  · intro M path done
    obtain ⟨hc, hp⟩ := (terminal_iff M).mp done
    exact ⟨hp, ⟨hc, displayed path⟩, nelp_of_reductions path⟩
  · intro N₂ C₁ C₂ _ _ hc₁ hc₂ hn₁ hn₂
    constructor
    · intro h
      exact canonical_rigidity hc₁.1 hc₂.1 hn₁ hn₂
        (fun T => ((hc₁.2 T).symm.trans (h T)).trans (hc₂.2 T))
    · rintro ⟨i⟩ T
      exact ((hc₁.2 T).trans (display_of_iso i T)).trans (hc₂.2 T).symm
  · intro hc hn D hd hdn
    exact canonical_rigidity hc hd hn hdn

end WantedExt.Biology.FunnelFreeCanonicalFormWanted
