/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.MarkedPathFlowBounds

/-!
# Max-flow bounds for marked-path abundance

The OR-Quant interval and its reduction to two maximum-flow oracle calls.

The interval and its attained endpoints come from
`MathlibExt.Combinatorics.Graph.ArcNetwork.attainableMarkedWeights_bounds`, once `U` is
identified with the net outflow at `s`. The rest is bookkeeping for the program.
`copyVertices` charges three steps per vertex and one more, `splitArcs` three steps per
marked arc, four per unmarked arc and one more, and one further step comes before the first
query and one before the final subtraction. With duplicate-free complete listings this is
at most `3 |V| + 4 |E| + 4`, and the program makes exactly two queries. The first query lists the
unmarked arcs in input order with both endpoints embedded by `some`. Its arc positions
correspond bijectively to the unmarked labels, and the extra vertex `none` meets no arc, so
its value is `maximumAvoidingFlow`. The second query lists every arc, with the heads of
marked arcs sent to `none`; its positions correspond bijectively to all labels, so its
value is `maximumFirstHitFlow`.

Source: H. Zheng, C. Ma and C. Kingsford, *Deriving ranges of optimal estimated transcript
expression due to nonidentifiability*, Journal of Computational Biology 29(2):121–139
(2022), §2.4.1, <https://doi.org/10.1089/cmb.2021.0444>.
-/

@[expose] public section

namespace WantedExt.Biology.ORQuantBoundsWanted

open MathlibExt.Combinatorics.Graph.ArcNetwork

/-- A labeled input arc with a stored marking bit; capacities are real-valued. -/
structure ArcRecord (V E : Type) where
  label : E
  tail : V
  head : V
  capacity : ℝ
  marked : Bool

/-- An explicitly listed network supplied to a maximum-flow oracle. Arc positions retain
parallel arcs separately; the label field records their original identities. -/
structure FlowQuery (V E : Type) where
  vertices : List V
  arcs : List (ArcRecord V E)
  source : V
  sink : V

/-- Mathematical semantics of a maximum-flow query, using the existing arc-flow model. -/
noncomputable def queryValue {V E : Type} [Fintype V] [DecidableEq V]
    (q : FlowQuery V E) : ℝ :=
  maximumArcFlowValue (fun i : Fin q.arcs.length => (q.arcs.get i).tail)
    (fun i => (q.arcs.get i).head) (fun i => (q.arcs.get i).capacity) q.source q.sink

/-- An oracle program. A `step` charges one constant-size record read, marking-bit test,
record/list-cell write, or scalar subtraction in a unit-cost real RAM model. Oracle calls
are separate instructions; their running times are excluded from these local steps. -/
inductive FlowProgram (V E : Type) where
  | result : ℝ × ℝ → FlowProgram V E
  | step : FlowProgram V E → FlowProgram V E
  | maxFlow : FlowQuery V E → (ℝ → FlowProgram V E) → FlowProgram V E

/-- Execute a program with an oracle, returning its answer, local steps, and query count. -/
def execute {V E : Type} (oracle : FlowQuery V E → ℝ) :
    FlowProgram V E → (ℝ × ℝ) × ℕ × ℕ
  | .result bounds => (bounds, 0, 0)
  | .step p =>
      let r := execute oracle p
      (r.1, r.2.1 + 1, r.2.2)
  | .maxFlow q next =>
      let r := execute oracle (next (oracle q))
      (r.1, r.2.1, r.2.2 + 1)

/-- Copy the old vertices into `Option V`, charging a read, embedding, and list-cell write
per vertex. The empty-list case charges one termination step. -/
def copyVertices {V E : Type} : List V →
    (List (Option V) → FlowProgram (Option V) E) → FlowProgram (Option V) E
  | [], next => .step (next [])
  | v :: vs, next =>
      .step (copyVertices vs (fun rest => .step (.step (next (some v :: rest)))))

/-- Scan tagged arc records once. Each iteration charges a read and a marking-bit test,
then one redirected-record write and, for unmarked arcs, one avoiding-record write.
Both output records retain the original label, tail, and capacity. -/
def splitArcs {V E : Type} : List (ArcRecord V E) →
    (List (ArcRecord (Option V) E) → List (ArcRecord (Option V) E) →
      FlowProgram (Option V) E) → FlowProgram (Option V) E
  | [], next => .step (next [] [])
  | a :: arcs, next =>
      .step (.step (splitArcs arcs (fun minus plus =>
        if a.marked then
          .step (next minus (⟨a.label, some a.tail, none, a.capacity, false⟩ :: plus))
        else
          let b : ArcRecord (Option V) E :=
            ⟨a.label, some a.tail, some a.head, a.capacity, false⟩
          .step (.step (next (b :: minus) (b :: plus))))))

/-- Construct the deletion and head-redirection networks, call maximum flow on each,
and subtract the avoiding value from the supplied total flow. Input marking bits are
already stored in the arc records, so testing a mark costs one step. -/
def orQuantProgram {V E : Type} (vertices : List V) (arcs : List (ArcRecord V E))
    (s t : V) (U : ℝ) : FlowProgram (Option V) E :=
  copyVertices vertices (fun vs => splitArcs arcs (fun minus plus =>
    .step (.maxFlow ⟨vs, minus, some s, some t⟩ (fun avoiding =>
      .maxFlow ⟨none :: vs, plus, some s, none⟩ (fun firstHit =>
        .step (.result (U - avoiding, firstHit)))))))

/-! ### Executing the oracle program -/

-- `copyVertices` charges three steps per vertex and one more, and passes on the vertices
-- embedded by `some`.
private theorem execute_copyVertices {V E : Type} (oracle : FlowQuery (Option V) E → ℝ) :
    ∀ (vs : List V) (next : List (Option V) → FlowProgram (Option V) E),
      execute oracle (copyVertices vs next) =
        ((execute oracle (next (vs.map some))).1,
          (execute oracle (next (vs.map some))).2.1 + (3 * vs.length + 1),
          (execute oracle (next (vs.map some))).2.2)
  | [], next => by simp [copyVertices, execute]
  | v :: vs, next => by
    rw [copyVertices, execute, execute_copyVertices oracle vs]
    simp only [execute, List.map_cons, List.length_cons]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only
    omega

-- The arcs that `splitArcs` keeps for the deletion network.
private def minusOf {V E : Type} (arcs : List (ArcRecord V E)) : List (ArcRecord (Option V) E) :=
  arcs.filterMap fun a => if a.marked then none
    else some ⟨a.label, some a.tail, some a.head, a.capacity, false⟩

-- The arcs that `splitArcs` builds for the redirection network.
private def plusOf {V E : Type} (arcs : List (ArcRecord V E)) : List (ArcRecord (Option V) E) :=
  arcs.map fun a => if a.marked then ⟨a.label, some a.tail, none, a.capacity, false⟩
    else ⟨a.label, some a.tail, some a.head, a.capacity, false⟩

-- The local steps that `splitArcs` charges.
private def splitCost {V E : Type} (arcs : List (ArcRecord V E)) : ℕ :=
  (arcs.map fun a => if a.marked then 3 else 4).sum + 1

-- `splitArcs` passes on `minusOf` and `plusOf` and charges `splitCost`.
private theorem execute_splitArcs {V E : Type} (oracle : FlowQuery (Option V) E → ℝ) :
    ∀ (arcs : List (ArcRecord V E))
      (next : List (ArcRecord (Option V) E) → List (ArcRecord (Option V) E) →
        FlowProgram (Option V) E),
      execute oracle (splitArcs arcs next) =
        ((execute oracle (next (minusOf arcs) (plusOf arcs))).1,
          (execute oracle (next (minusOf arcs) (plusOf arcs))).2.1 + splitCost arcs,
          (execute oracle (next (minusOf arcs) (plusOf arcs))).2.2)
  | [], next => by simp [splitArcs, execute, minusOf, plusOf, splitCost]
  | a :: arcs, next => by
    rw [splitArcs, execute, execute, execute_splitArcs oracle arcs]
    by_cases ha : a.marked = true
    · simp only [ha, ite_true, execute, minusOf, plusOf, splitCost, List.filterMap_cons,
        List.map_cons, List.sum_cons]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      simp only
      omega
    · simp only [ha, Bool.false_eq_true, ite_false, execute, minusOf, plusOf, splitCost,
        List.filterMap_cons, List.map_cons, List.sum_cons]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      simp only
      omega

-- At most four steps per arc, and one more.
private theorem splitCost_le {V E : Type} (arcs : List (ArcRecord V E)) :
    splitCost arcs ≤ 4 * arcs.length + 1 := by
  induction arcs with
  | nil => simp [splitCost]
  | cons a arcs ih =>
    simp only [splitCost, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    split_ifs <;> omega

-- The answer, the local steps and the query count of the whole program.
private theorem execute_orQuantProgram {V E : Type} (oracle : FlowQuery (Option V) E → ℝ)
    (vertices : List V) (arcs : List (ArcRecord V E)) (s t : V) (U : ℝ) :
    execute oracle (orQuantProgram vertices arcs s t U) =
      ((U - oracle ⟨vertices.map some, minusOf arcs, some s, some t⟩,
          oracle ⟨none :: vertices.map some, plusOf arcs, some s, none⟩),
        2 + splitCost arcs + (3 * vertices.length + 1), 2) := by
  rw [orQuantProgram, execute_copyVertices, execute_splitArcs]
  simp only [execute]

-- Relabeling the arcs by a bijection does not change the maximum flow value.
private theorem maximumArcFlowValue_bijective {V E₁ E₂ : Type*} [Fintype V] [DecidableEq V]
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] (σ : E₁ → E₂)
    (hσ : Function.Bijective σ) (tail head : E₂ → V) (cap : E₂ → ℝ) (s t : V) :
    maximumArcFlowValue (fun i => tail (σ i)) (fun i => head (σ i)) (fun i => cap (σ i)) s t =
      maximumArcFlowValue tail head cap s t := by
  let τ := Equiv.ofBijective σ hσ
  have hbal : ∀ (g : E₂ → ℝ) (v : V),
      (incidenceMatrix (fun i => tail (σ i)) (fun i => head (σ i))).mulVec (fun i => g (σ i)) v =
        (incidenceMatrix tail head).mulVec g v := by
    intro g v
    simp only [Matrix.mulVec, dotProduct, incidenceMatrix]
    exact Equiv.sum_comp τ (fun e => ((if head e = v then (1 : ℝ) else 0) -
      (if tail e = v then 1 else 0)) * g e)
  have hστ : ∀ e, σ (τ.symm e) = e := fun e => τ.apply_symm_apply e
  unfold maximumArcFlowValue
  congr 1
  ext r
  constructor
  · rintro ⟨g, ⟨hg0, hgc, hgb⟩, rfl⟩
    have hg : (fun i => g (τ.symm (σ i))) = g :=
      funext fun i => congrArg g (τ.symm_apply_apply i)
    refine ⟨fun e => g (τ.symm e), ⟨fun e => hg0 _, fun e => ?_, fun v hvs hvt => ?_⟩, ?_⟩
    · have h := hgc (τ.symm e)
      simp only [hστ] at h
      exact h
    · rw [← hbal, hg]
      exact hgb v hvs hvt
    · simp only
      rw [← hbal, hg]
  · rintro ⟨g, ⟨hg0, hgc, hgb⟩, rfl⟩
    refine ⟨fun i => g (σ i), ⟨fun i => hg0 _, fun i => hgc _, fun v hvs hvt => ?_⟩, ?_⟩
    · rw [hbal]
      exact hgb v hvs hvt
    · simp only
      rw [hbal]

-- Embedding the vertices by `some` does not change the maximum flow value.
private theorem maximumArcFlowValue_some {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (tail head : E → V) (cap : E → ℝ) (s t : V) :
    maximumArcFlowValue (fun e => some (tail e)) (fun e => some (head e)) cap (some s) (some t) =
      maximumArcFlowValue tail head cap s t := by
  have hbal : ∀ (g : E → ℝ) (v : V),
      (incidenceMatrix (fun e => some (tail e)) (fun e => some (head e))).mulVec g (some v) =
        (incidenceMatrix tail head).mulVec g v := by
    intro g v
    simp only [Matrix.mulVec, dotProduct, incidenceMatrix, Option.some.injEq]
  have hnone : ∀ (g : E → ℝ),
      (incidenceMatrix (fun e => some (tail e)) (fun e => some (head e))).mulVec g none = 0 := by
    intro g
    simp [Matrix.mulVec, dotProduct, incidenceMatrix]
  unfold maximumArcFlowValue
  congr 1
  ext r
  constructor
  · rintro ⟨g, ⟨hg0, hgc, hgb⟩, rfl⟩
    refine ⟨g, ⟨hg0, hgc, fun v hvs hvt => ?_⟩, by simp only [hbal]⟩
    rw [← hbal]
    exact hgb (some v) (fun h => hvs (Option.some_injective _ h))
      (fun h => hvt (Option.some_injective _ h))
  · rintro ⟨g, ⟨hg0, hgc, hgb⟩, rfl⟩
    refine ⟨g, ⟨hg0, hgc, fun u hus hut => ?_⟩, by simp only [hbal]⟩
    cases u with
    | none => exact hnone g
    | some v =>
      rw [hbal]
      exact hgb v (fun h => hus (by rw [h])) (fun h => hut (by rw [h]))

-- A query whose records are, one for one, the arcs `σ i` of a network computes that
-- network's maximum flow value.
private theorem queryValue_eq {V E E' : Type} [Fintype V] [DecidableEq V] [Fintype E']
    [DecidableEq E'] (q : FlowQuery V E) (σ : Fin q.arcs.length → E')
    (hσ : Function.Bijective σ) (tail head : E' → V) (cap : E' → ℝ)
    (ht : ∀ i, (q.arcs.get i).tail = tail (σ i)) (hh : ∀ i, (q.arcs.get i).head = head (σ i))
    (hc : ∀ i, (q.arcs.get i).capacity = cap (σ i)) :
    queryValue q = maximumArcFlowValue tail head cap q.source q.sink := by
  unfold queryValue
  rw [← maximumArcFlowValue_bijective σ hσ tail head cap]
  congr 1 <;> funext i
  · exact ht i
  · exact hh i
  · exact hc i

-- The deletion records of the input records are those of the unmarked labels, in order.
private theorem minusOf_map {V E : Type} [DecidableEq E] (tail head : E → V) (f : E → ℝ)
    (M : Finset E) (edges : List E) :
    minusOf (edges.map (fun e => (⟨e, tail e, head e, f e, decide (e ∈ M)⟩ : ArcRecord V E))) =
      (edges.filter (fun e => decide (e ∉ M))).map
        (fun e => (⟨e, some (tail e), some (head e), f e, false⟩ : ArcRecord (Option V) E)) := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    by_cases he : e ∈ M
    · simp only [minusOf, List.map_cons, List.filterMap_cons, he, decide_true, ite_true,
        List.filter_cons, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at ih ⊢
      exact ih
    · simp only [minusOf, List.map_cons, List.filterMap_cons, he, decide_false,
        Bool.false_eq_true, ite_false, List.filter_cons, not_false_eq_true, decide_true,
        ite_true, List.map_cons] at ih ⊢
      rw [ih]

-- The redirection records of the input records redirect the marked labels to `none`.
private theorem plusOf_map {V E : Type} [DecidableEq E] (tail head : E → V) (f : E → ℝ)
    (M : Finset E) (edges : List E) :
    plusOf (edges.map (fun e => (⟨e, tail e, head e, f e, decide (e ∈ M)⟩ : ArcRecord V E))) =
      edges.map (fun e =>
        (⟨e, some (tail e), redirectedHead M head e, f e, false⟩ : ArcRecord (Option V) E)) := by
  simp only [plusOf, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  by_cases he : e ∈ M <;> simp [he, redirectedHead]

-- The deletion query computes the maximum avoiding flow.
private theorem queryValue_minus {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (tail head : E → V) (f : E → ℝ) (M : Finset E) (s t : V)
    (vs : List (Option V)) (edges : List E) (hedges : edges.Nodup) (hE : ∀ e, e ∈ edges) :
    queryValue (⟨vs, minusOf (edges.map
      (fun e => (⟨e, tail e, head e, f e, decide (e ∈ M)⟩ : ArcRecord V E))), some s, some t⟩ :
        FlowQuery (Option V) E) = maximumAvoidingFlow tail head f s t M := by
  rw [minusOf_map]
  set L := (edges.filter (fun e => decide (e ∉ M))).map
    (fun e => (⟨e, some (tail e), some (head e), f e, false⟩ : ArcRecord (Option V) E)) with hL
  have hmem : ∀ i : Fin L.length, ∃ e, e ∉ M ∧
      L.get i = ⟨e, some (tail e), some (head e), f e, false⟩ := by
    intro i
    obtain ⟨e, he, hei⟩ := List.mem_map.mp (List.get_mem L i)
    rw [List.mem_filter] at he
    exact ⟨e, by simpa using he.2, hei.symm⟩
  have hnd : (L.map ArcRecord.label).Nodup := by
    rw [hL, List.map_map]
    exact (hedges.filter _).map_on fun _ _ _ _ h => h
  let σ : Fin L.length → {e : E // e ∉ M} := fun i => ⟨(L.get i).label, by
    obtain ⟨e, he, hi⟩ := hmem i
    rw [hi]
    exact he⟩
  have hσ : Function.Bijective σ := by
    constructor
    · intro i j hij
      have h1 : (L.get i).label = (L.get j).label := congrArg Subtype.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd (hi := by simp) (hj := by simp)).mp
        (by simpa using h1))
    · rintro ⟨e, he⟩
      have hm : (⟨e, some (tail e), some (head e), f e, false⟩ : ArcRecord (Option V) E) ∈ L :=
        List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hE e, by simpa using he⟩, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
      exact ⟨i, Subtype.ext (by simp only [σ, hi])⟩
  rw [queryValue_eq _ σ hσ (fun e => some (tail e.1)) (fun e => some (head e.1)) (fun e => f e.1)
    (fun i => by obtain ⟨e, -, hi⟩ := hmem i; simp only [σ, hi])
    (fun i => by obtain ⟨e, -, hi⟩ := hmem i; simp only [σ, hi])
    (fun i => by obtain ⟨e, -, hi⟩ := hmem i; simp only [σ, hi])]
  exact maximumArcFlowValue_some _ _ _ s t

-- The redirection query computes the maximum first-hit flow.
private theorem queryValue_plus {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (tail head : E → V) (f : E → ℝ) (M : Finset E) (s : V)
    (vs : List (Option V)) (edges : List E) (hedges : edges.Nodup) (hE : ∀ e, e ∈ edges) :
    queryValue (⟨vs, plusOf (edges.map
      (fun e => (⟨e, tail e, head e, f e, decide (e ∈ M)⟩ : ArcRecord V E))), some s, none⟩ :
        FlowQuery (Option V) E) = maximumFirstHitFlow tail head f s M := by
  rw [plusOf_map]
  set L := edges.map (fun e =>
    (⟨e, some (tail e), redirectedHead M head e, f e, false⟩ : ArcRecord (Option V) E)) with hL
  have hmem : ∀ i : Fin L.length, ∃ e,
      L.get i = ⟨e, some (tail e), redirectedHead M head e, f e, false⟩ := by
    intro i
    obtain ⟨e, -, hei⟩ := List.mem_map.mp (List.get_mem L i)
    exact ⟨e, hei.symm⟩
  have hlabel : L.map ArcRecord.label = edges := by
    rw [hL, List.map_map]
    exact List.map_id' edges
  have hnd : (L.map ArcRecord.label).Nodup := by
    rw [hlabel]
    exact hedges
  let σ : Fin L.length → E := fun i => (L.get i).label
  have hσ : Function.Bijective σ := by
    constructor
    · intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd (hi := by simp) (hj := by simp)).mp
        (by simpa [σ] using hij))
    · intro e
      have hm : e ∈ L.map ArcRecord.label := by
        rw [hlabel]
        exact hE e
      obtain ⟨r, hr, hre⟩ := List.mem_map.mp hm
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
      exact ⟨i, by simp only [σ, hi, hre]⟩
  exact queryValue_eq _ σ hσ (fun e => some (tail e)) (redirectedHead M head) f
    (fun i => by obtain ⟨e, hi⟩ := hmem i; simp only [σ, hi])
    (fun i => by obtain ⟨e, hi⟩ := hmem i; simp only [σ, hi])
    (fun i => by obtain ⟨e, hi⟩ := hmem i; simp only [σ, hi])

/-- **Max-flow bounds on good flow over all decompositions (OR-Quant).** In a finite DAG
with distinct source `s` and sink `t`, nonnegative real arc loads `f`, and conservation
away from the terminals, the attainable good-flow values form the closed interval
`[U - maximumAvoidingFlow, maximumFirstHitFlow]`, where `U` is the net outflow of `f` at `s`
(the total flow, since no arc enters `s`), with both endpoints attained.
The source/sink convention is explicit: no arc enters `s` and no arc leaves `t`.
A strictly increasing natural-number rank expresses acyclicity. Existing walk
and traversal-volume definitions therefore describe paths and edge-membership loads;
`markedPathWeight` counts each good path's coefficient once, even with several marked arcs.

The reduction is also specified on duplicate-free vertex and arc listings, with a stored
marking bit per input arc. Its unit-cost real RAM oracle program constructs both auxiliary
networks in at most `3 |V| + 4 |E| + 4` local steps (including final subtraction), and makes
exactly two maximum-flow queries. An oracle must return the existing mathematical maximum
flow of the network it receives; no correctness or complexity conclusion is assumed.
Thus the remaining running time is that of these two maximum-flow computations.

For transcript quantification, this interval is the range of total abundance of transcripts
using at least one selected splice junction, among decompositions explaining the same flow.

Source: H. Zheng, C. Ma and C. Kingsford, *Deriving ranges of optimal estimated transcript
expression due to nonidentifiability*, Journal of Computational Biology 29(2):121–139
(2022), §2.4.1, Definitions 2–6, Lemma 2 and Theorems 1, 3 (Diff-Flow), 4 (Split-Flow),
<https://doi.org/10.1089/cmb.2021.0444>. -/
public theorem orQuant_eq_maxFlow_interval
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (s t : V) (hst : s ≠ t)
    (rank : V → ℕ) (hdag : ∀ e, rank (tail e) < rank (head e))
    (hsource : ∀ e, head e ≠ s) (hsink : ∀ e, tail e ≠ t)
    (f : E → ℝ) (hnonneg : ∀ e, 0 ≤ f e)
    (hconservation : ∀ v, v ≠ s → v ≠ t → (incidenceMatrix tail head).mulVec f v = 0)
    (M : Finset E) (U : ℝ) (hU : U = -((incidenceMatrix tail head).mulVec f s))
    (vertices : List V) (hvertices : vertices.Nodup) (hV : ∀ v, v ∈ vertices)
    (edges : List E) (hedges : edges.Nodup) (hE : ∀ e, e ∈ edges)
    (arcs : List (ArcRecord V E))
    (harcs : arcs = edges.map (fun e => ⟨e, tail e, head e, f e, decide (e ∈ M)⟩))
    (oracle : FlowQuery (Option V) E → ℝ)
    (horacle : ∀ q, oracle q = queryValue q) :
    let attainable := attainableMarkedWeights tail head s t f M
    let lower := U - maximumAvoidingFlow tail head f s t M
    let upper := maximumFirstHitFlow tail head f s M
    attainable = Set.Icc lower upper ∧
      IsLeast attainable lower ∧ IsGreatest attainable upper ∧
      let run := execute oracle (orQuantProgram vertices arcs s t U)
      run.1 = (lower, upper) ∧
        run.2.1 ≤ 3 * Fintype.card V + 4 * Fintype.card E + 4 ∧ run.2.2 = 2 := by
  intro attainable lower upper
  obtain ⟨hlohi, hIcc⟩ := attainableMarkedWeights_bounds tail head s t hst hsource hsink rank
    hdag f hnonneg hconservation M
  have hlow : lower =
      -((incidenceMatrix tail head).mulVec f s) - maximumAvoidingFlow tail head f s t M := by
    simp only [lower, hU]
  have hI : attainable = Set.Icc lower upper := by
    rw [hlow]
    exact hIcc
  have hle : lower ≤ upper := by
    rw [hlow]
    exact hlohi
  refine ⟨hI, ⟨?_, fun z hz => ?_⟩, ⟨?_, fun z hz => ?_⟩, ?_⟩
  · rw [hI]
    exact ⟨le_rfl, hle⟩
  · rw [hI] at hz
    exact hz.1
  · rw [hI]
    exact ⟨hle, le_rfl⟩
  · rw [hI] at hz
    exact hz.2
  · intro run
    rw [show run = _ from execute_orQuantProgram oracle vertices arcs s t U]
    have hn : vertices.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hvertices, ← Finset.card_univ]
      congr 1
      exact Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (hV v)
    have hm : arcs.length = Fintype.card E := by
      rw [harcs, List.length_map, ← List.toFinset_card_of_nodup hedges, ← Finset.card_univ]
      congr 1
      exact Finset.eq_univ_of_forall fun e => List.mem_toFinset.mpr (hE e)
    refine ⟨?_, ?_, rfl⟩
    · rw [horacle, horacle, harcs, queryValue_minus tail head f M s t _ edges hedges hE,
        queryValue_plus tail head f M s _ edges hedges hE]
    · have hc := splitCost_le arcs
      dsimp only
      omega

end WantedExt.Biology.ORQuantBoundsWanted
