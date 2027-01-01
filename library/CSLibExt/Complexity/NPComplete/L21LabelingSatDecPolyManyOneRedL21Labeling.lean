/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Complexity.NPComplete.L21LabelingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to L(2,1)-LABELING

We use the Hamiltonian-path connection credited in `L21LabelingDefs`. Take the complement
of the input graph, add a universal vertex, and set the span bound to the new vertex count.
The universal vertex forces all labels to be distinct. Removing its label and one unused
slot gives a permutation in which consecutive vertices must be adjacent in the input.

The vertex count is binary. Before enumerating pairs we check that the input is well formed
and that the number of vertices is at most twice the edge count plus one: every vertex of a
Hamiltonian path except its first occurs on an edge. The polynomial-time construction uses
`PolyRaw` to work with decoded data, including on noncanonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.L21Labeling

open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible
  hamiltonianPathUndirectedDec satDec_polyManyOneRed_hamiltonianPathUndirected)
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)

/-! ### The graph construction -/

private def missing (es : Edges) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < e.2) && decide (es.count e = 0) && decide (es.count (e.2, e.1) = 0)

private def build (s : ℕ) (es : Edges) : L21LabelingInstance :=
  (s, ((List.range s).product (List.range s)).filter (missing es), s)

private theorem mem_build {s a b : ℕ} {es : Edges} :
    (a, b) ∈ (build s es).2.1 ↔ a < s ∧ b < s ∧ a < b ∧ (a, b) ∉ es ∧ (b, a) ∉ es := by
  simp [build, missing, List.count_eq_zero, and_assoc]

private theorem build_wellFormed {s : ℕ} (hs : 0 < s) (es : Edges) : WellFormed (build s es) := by
  refine ⟨hs, ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, hs⟩
  rintro ⟨a, b⟩ he
  obtain ⟨ha, hb, hab, -⟩ := mem_build.mp he
  exact ⟨ha, hb, hab.ne, fun h => hab.asymm (mem_build.mp h).2.2.1⟩

private theorem adj_build {s : ℕ} {es : Edges} {x y : Fin s} :
    (Graph (build s es)).Adj x y ↔ x ≠ y ∧ (x.val, y.val) ∉ es ∧ (y.val, x.val) ∉ es := by
  change x ≠ y ∧ ((x.val, y.val) ∈ (build s es).2.1 ∨ (y.val, x.val) ∈ (build s es).2.1) ↔ _
  rw [mem_build, mem_build]
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [h, h.not_gt, x.isLt, y.isLt]
  · simp [Fin.ext h]
  · simp [h, h.not_gt, x.isLt, y.isLt, and_comm]

private theorem adj_last {n : ℕ} {es : Edges} (hw : HamiltonianPathUndirected.WellFormed (n, es))
    (x : Fin n) : (Graph (build (n + 1) es)).Adj x.castSucc (Fin.last n) := by
  refine adj_build.mpr ⟨Fin.castSucc_ne_last x, fun h => ?_, fun h => ?_⟩
  · exact (lt_irrefl n) (hw.2.2 _ h).2.1
  · exact (lt_irrefl n) (hw.2.2 _ h).1

private theorem adj_old {n : ℕ} {es : Edges} {x y : Fin n} :
    (Graph (build (n + 1) es)).Adj x.castSucc y.castSucc ↔
      x ≠ y ∧ ¬(edgeGraph n es).Adj x y := by
  rw [adj_build, edgeGraph, SimpleGraph.fromRel_adj]
  simp only [Fin.castSucc_inj, Fin.val_castSucc, ne_eq]
  tauto

/-! ### Passing between a path and positions in a permutation -/

private theorem path_iff_positions (n : ℕ) (es : Edges) :
    HamiltonianPathUndirectedFeasible (n, es) ↔
      ∃ r : Fin n → Fin n, Function.Injective r ∧
        ∀ x y, (r x).val + 1 = (r y).val → (edgeGraph n es).Adj x y := by
  constructor
  · rintro ⟨p, -, hl, hm, ha⟩
    have hi (v : Fin n) : p.idxOf v < p.length := List.idxOf_lt_length_of_mem (hm v)
    let r : Fin n → Fin n := fun v => ⟨p.idxOf v, lt_of_lt_of_eq (hi v) hl⟩
    refine ⟨r, ?_, ?_⟩
    · intro x y he
      exact (List.idxOf_inj (hm x)).mp (congrArg Fin.val he)
    · intro x y h
      change p.idxOf x + 1 = p.idxOf y at h
      have hp := ha (p.idxOf x) (h.symm ▸ hi y)
      simp only [h, List.getElem_idxOf] at hp
      exact hp
  · rintro ⟨r, hr, ha⟩
    let e := Equiv.ofBijective r ⟨hr, Finite.surjective_of_injective hr⟩
    refine ⟨List.ofFn e.symm, List.nodup_ofFn.mpr e.symm.injective, List.length_ofFn,
      fun v => List.mem_ofFn.mpr (e.symm.surjective v), ?_⟩
    intro j hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    apply ha
    change (e (e.symm _)).val + 1 = (e (e.symm _)).val
    rw [e.apply_symm_apply, e.apply_symm_apply]

private theorem labels_of_path {n : ℕ} {es : Edges}
    (hp : HamiltonianPathUndirectedFeasible (n, es)) : L21LabelingFeasible (build (n + 1) es) := by
  obtain ⟨r, hr, ha⟩ := (path_iff_positions n es).mp hp
  let f : Fin (n + 1) → ℕ := Fin.lastCases 0 (fun x => (r x).val + 2)
  have sep (x y : Fin n) (hne : x ≠ y) : (r x).val ≠ (r y).val :=
    fun h => hne (hr (Fin.ext h))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro v
    change f v ≤ n + 1
    cases v using Fin.lastCases <;> simp [f]
  · intro x y h
    cases x using Fin.lastCases <;> cases y using Fin.lastCases
    · exact (h.ne rfl).elim
    · simp [f, le_abs]
    · simp [f, le_abs]
    · rename_i x y
      obtain ⟨hne, hnot⟩ := adj_old.mp h
      have := sep x y hne
      have h₁ := mt (ha x y) hnot
      have h₂ := mt (ha y x) (fun h => hnot h.symm)
      simp only [f, Fin.lastCases_castSucc, le_abs]
      omega
  · intro x y h
    have hne : x ≠ y := by rintro rfl; simp at h
    cases x using Fin.lastCases <;> cases y using Fin.lastCases
    · exact (hne rfl).elim
    · simp [f, le_abs]; omega
    · simp [f, le_abs]; omega
    · rename_i x y
      have := sep x y fun he => hne (congrArg Fin.castSucc he)
      simp only [f, Fin.lastCases_castSucc, le_abs]
      omega

private theorem path_of_labels {n : ℕ} {es : Edges}
    (hw : HamiltonianPathUndirected.WellFormed (n, es))
    (hf : L21LabelingFeasible (build (n + 1) es)) : HamiltonianPathUndirectedFeasible (n, es) := by
  obtain ⟨f, hb, ha, hd⟩ := hf
  let a (v : Fin n) := f v.castSucc
  let c := f (Fin.last n)
  have hc : c ≤ n + 1 := hb _
  have gap (v : Fin n) : a v + 2 ≤ c ∨ c + 2 ≤ a v := by
    have h : 2 ≤ |(a v : ℤ) - c| := ha _ _ (adj_last hw v)
    rw [le_abs] at h
    omega
  have distinct (x y : Fin n) (hne : x ≠ y) : a x ≠ a y := by
    by_cases h : (Graph (build (n + 1) es)).Adj x.castSucc y.castSucc
    · have h' : 2 ≤ |(a x : ℤ) - a y| := ha _ _ h
      intro he
      simp [he] at h'
    · have hd₂ : (Graph (build (n + 1) es)).edist x.castSucc y.castSucc = 2 :=
        SimpleGraph.edist_eq_two_iff.mpr ⟨(Fin.castSucc_injective n).ne hne, h, Fin.last n,
          (SimpleGraph.mem_commonNeighbors _).mpr ⟨adj_last hw x, adj_last hw y⟩⟩
      have h' : 1 ≤ |(a x : ℤ) - a y| :=
        hd x.castSucc y.castSucc (by simp [SimpleGraph.dist, hd₂])
      intro he
      simp [he] at h'
  -- Close two slots at the universal vertex. The two sides are still separated by at least
  -- two positions, so consecutive positions always came from consecutive labels.
  let r (v : Fin n) : Fin n := ⟨if a v < c then a v else a v - 2, by
    have := gap v
    have hv : a v ≤ n + 1 := hb _
    split <;> omega⟩
  refine (path_iff_positions n es).mpr ⟨r, ?_, ?_⟩
  · intro x y he
    by_contra hne
    have := distinct x y hne
    have hx := gap x
    have hy := gap y
    have h := congrArg Fin.val he
    simp only [r] at h
    split_ifs at h <;> omega
  · intro x y he
    have hne : x ≠ y := by rintro rfl; omega
    by_contra h
    have hadj : 2 ≤ |(a x : ℤ) - a y| := ha _ _ (adj_old.mpr ⟨hne, h⟩)
    rw [le_abs] at hadj
    have hx := gap x
    have hy := gap y
    simp only [r] at he
    split_ifs at he <;> omega

/-! ### Rejecting malformed or too sparse inputs before enumeration -/

private theorem order_bound {g : HamiltonianPathUndirectedInstance} (hn : 0 < g.1)
    (hp : HamiltonianPathUndirectedFeasible g) : g.1 ≤ 2 * g.2.length + 1 := by
  obtain ⟨p, hnd, hl, -, ha⟩ := hp
  have h0 : 0 < p.length := hl.symm ▸ hn
  have hsub : p.map Fin.val ⊆ p[0].val :: (g.2.map Prod.fst ++ g.2.map Prod.snd) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    cases j with
    | zero => exact List.mem_cons_self
    | succ j =>
      apply List.mem_cons_of_mem
      rw [List.mem_append]
      rcases (ha j hj).2 with he | he
      · exact Or.inr (List.mem_map.mpr ⟨_, he, rfl⟩)
      · exact Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩)
  simpa [hl, two_mul] using (hnd.map Fin.val_injective).length_le_of_subset hsub

-- Requiring the reverse edge to occur zero times also excludes self-loops.
private def badEdge (g : HamiltonianPathUndirectedInstance) (e : ℕ × ℕ) : Bool :=
  !(decide (e.1 < g.1) && decide (e.2 < g.1) && decide (g.2.count e = 1) &&
    decide (g.2.count (e.2, e.1) = 0))

private def valid (g : HamiltonianPathUndirectedInstance) : Bool :=
  decide (0 < g.1) && decide ((g.2.filter (badEdge g)).length = 0) &&
    decide (g.1 < (g.2 ++ g.2).length + 2)

private theorem valid_iff (g : HamiltonianPathUndirectedInstance) : valid g = true ↔
    HamiltonianPathUndirected.WellFormed g ∧ g.1 ≤ 2 * g.2.length + 1 := by
  simp only [valid, badEdge, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff,
    List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false, List.count_eq_zero,
    List.length_append, two_mul, Nat.lt_succ_iff, and_assoc]
  constructor
  · rintro ⟨hn, h, hb⟩
    refine ⟨⟨hn, List.nodup_iff_count_eq_one.mpr fun e he => (h e he).2.2.1, ?_⟩, hb⟩
    rintro ⟨x, y⟩ he
    obtain ⟨hx, hy, -, hr⟩ := h _ he
    refine ⟨hx, hy, ?_, hr⟩
    change x ≠ y
    rintro rfl
    exact hr he
  · rintro ⟨⟨hn, hd, hw⟩, hb⟩
    exact ⟨hn, fun e he => ⟨(hw e he).1, (hw e he).2.1,
      List.nodup_iff_count_eq_one.mp hd e he, (hw e he).2.2.2⟩, hb⟩

private def vertexCount (g : HamiltonianPathUndirectedInstance) : ℕ :=
  if valid g then g.1 + 1 else 0

private def transform (g : HamiltonianPathUndirectedInstance) : L21LabelingInstance :=
  build (vertexCount g) g.2

private theorem correct (g : HamiltonianPathUndirectedInstance) :
    (HamiltonianPathUndirected.WellFormed g ∧ HamiltonianPathUndirectedFeasible g) ↔
      WellFormed (transform g) ∧ L21LabelingFeasible (transform g) := by
  by_cases h : valid g = true
  · have hw := ((valid_iff g).mp h).1
    rw [transform, vertexCount, ite_eq_left h]
    exact ⟨fun hp => ⟨build_wellFormed (Nat.succ_pos _) _, labels_of_path hp.2⟩,
      fun hf => ⟨hw, path_of_labels hw hf.2⟩⟩
  · rw [transform, vertexCount, ite_eq_right h]
    exact ⟨fun hp => (h ((valid_iff g).mpr ⟨hp.1, order_bound hp.1.1 hp.2⟩)).elim,
      fun hf => (lt_irrefl 0 hf.1.1).elim⟩

/-! ### Polynomial time on the binary encoding -/

open PolyRaw (comp pair fst snd boolOp natEq natLt const)

private theorem polyFilter {α : Type} [enc : BitstringEncoding α] {l : α → Edges}
    {p : α → ℕ × ℕ → Bool} (hl : PolyRaw l) (hp : PolyRaw fun q : α × ℕ × ℕ => p q.1 q.2) :
    PolyRaw fun a => (l a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a e => if p a e then [e] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton snd) PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons e es ih => cases he : p a e <;> simp [he, ih]

private theorem polyCount : PolyRaw fun q : Edges × ℕ × ℕ => q.1.count q.2 := by
  have heq : PolyRaw fun q : (Edges × ℕ × ℕ) × ℕ × ℕ => q.2 == q.1.2 := by
    have h₁ : PolyRaw fun q : (Edges × ℕ × ℕ) × ℕ × ℕ => q.1.2 := comp fst snd
    have h₂ : PolyRaw fun q : (Edges × ℕ × ℕ) × ℕ × ℕ => q.2 := snd
    refine (boolOp (· && ·) (comp (pair (comp h₂ fst) (comp h₁ fst)) natEq)
      (comp (pair (comp h₂ snd) (comp h₁ snd)) natEq)).congr fun q => ?_
    rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, Prod.ext_iff]
    simp
  exact (comp (polyFilter (l := fun q => q.1) (p := fun q e => e == q.2) fst heq)
    PolyRaw.length).congr fun _ => List.count_eq_length_filter.symm

-- The input check and the output filter both count the two orientations of the same pair.
private theorem polyPairTests :
    (PolyRaw fun q : HamiltonianPathUndirectedInstance × ℕ × ℕ => badEdge q.1 q.2) ∧
    (PolyRaw fun q : HamiltonianPathUndirectedInstance × ℕ × ℕ => missing q.1.2 q.2) := by
  have hn : PolyRaw fun q : HamiltonianPathUndirectedInstance × ℕ × ℕ => q.1.1 := comp fst fst
  have hes : PolyRaw fun q : HamiltonianPathUndirectedInstance × ℕ × ℕ => q.1.2 := comp fst snd
  have hx : PolyRaw fun q : HamiltonianPathUndirectedInstance × ℕ × ℕ => q.2.1 := comp snd fst
  have hy : PolyRaw fun q : HamiltonianPathUndirectedInstance × ℕ × ℕ => q.2.2 := comp snd snd
  have hb := boolOp (· && ·) (comp (pair hx hn) natLt) (comp (pair hy hn) natLt)
  have hc (k : ℕ) := comp (pair (comp (pair hes snd) polyCount) (const k)) natEq
  have hr := comp (pair (comp (pair hes (pair hy hx)) polyCount) (const 0)) natEq
  exact ⟨boolOp (fun a b => !(a && b)) (boolOp (· && ·) hb (hc 1)) hr,
    boolOp (· && ·) (boolOp (· && ·) (comp (pair hx hy) natLt) (hc 0)) hr⟩

private theorem polyVertexCount : PolyRaw vertexCount := by
  have hn : PolyRaw fun g : HamiltonianPathUndirectedInstance => g.1 := fst
  have hes : PolyRaw fun g : HamiltonianPathUndirectedInstance => g.2 := snd
  have hbad := polyFilter (p := badEdge) hes polyPairTests.1
  have hcheck := comp (pair (comp hbad PolyRaw.length) (const 0)) natEq
  have hlim := comp (comp (comp (PolyRaw.append hes hes) PolyRaw.length) PolyRaw.succ) PolyRaw.succ
  have hpos := comp (pair (const 0) hn) natLt
  have hsmall := comp (pair hn hlim) natLt
  have hv : PolyRaw valid := boolOp (· && ·) (boolOp (· && ·) hpos hcheck) hsmall
  exact PolyRaw.ite hv (comp hn PolyRaw.succ) (const 0)

private theorem polyVertices : PolyRaw fun g => List.range (vertexCount g) := by
  refine PolyRaw.range polyVertexCount (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) fun g => ?_
  simp only [vertexCount, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, PolyRaw.encode_prod g, List.length_append]
  split
  · rename_i h
    have := ((valid_iff g).mp h).2
    have := PolyRaw.length_le_encode_list g.2
    omega
  · exact Nat.zero_le _

private theorem polyTransform : PolyRaw transform := by
  have hprod : PolyRaw fun g => (List.range (vertexCount g)).product (List.range (vertexCount g)) :=
    PolyRaw.listFlatMap (f := fun g i => (List.range (vertexCount g)).map (Prod.mk i))
      polyVertices (PolyRaw.listMap (f := fun q j => (q.2, j)) (comp fst polyVertices)
        (pair (comp fst snd) snd))
  have hfilter := polyFilter (p := fun g => missing g.2) hprod polyPairTests.2
  exact pair polyVertexCount (pair hfilter polyVertexCount)

/-- **Validated complement for undirected Hamiltonian path.** For an input graph on `n` vertices
with `m` listed edges, return the graph on the same vertices listing its nonedges in increasing
orientation. Return the empty graph instead if the input is malformed or `n > 2 * m + 1`. -/
public def validatedComplement (g : HamiltonianPathUndirectedInstance) :
    HamiltonianPathUndirectedInstance :=
  let n := if valid g then g.1 else 0
  (n, (build n g.2).2.1)

/-- **Hamiltonian paths as orders avoiding nonedges.** The validated complement has at most
`2 * g.2.length + 1` vertices and lists each nonedge on these vertices once, smaller endpoint
first. The input is well formed and has a Hamiltonian path exactly when the output is nonempty
and has a permutation in which no listed pair occupies consecutive positions in either order. -/
public theorem validatedComplement_spec (g : HamiltonianPathUndirectedInstance) :
    let n := (validatedComplement g).1
    let es := (validatedComplement g).2
    n ≤ 2 * g.2.length + 1 ∧ es.Nodup ∧
      (∀ u v, (u, v) ∈ es ↔ u < v ∧ v < n ∧ (u, v) ∉ g.2 ∧ (v, u) ∉ g.2) ∧
      ((HamiltonianPathUndirected.WellFormed g ∧ HamiltonianPathUndirectedFeasible g) ↔
        0 < n ∧ ∃ r : Fin n → Fin n, Function.Injective r ∧ ∀ u v : Fin n, (u.val, v.val) ∈ es →
          (r u).val + 1 ≠ (r v).val ∧ (r v).val + 1 ≠ (r u).val) := by
  simp only [validatedComplement]
  refine ⟨?_, (List.nodup_range.product List.nodup_range).filter _, ?_, ?_⟩
  · split
    · exact ((valid_iff g).mp ‹valid g = true›).2
    · exact Nat.zero_le _
  · intro u v
    rw [mem_build]
    exact ⟨fun h => ⟨h.2.2.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1.trans h.2.1, h.2.1, h.1, h.2.2⟩⟩
  by_cases h : valid g = true
  · have hw := ((valid_iff g).mp h).1
    rw [ite_eq_left h, and_iff_right hw, and_iff_right hw.1, path_iff_positions g.1 g.2]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    constructor
    · intro ha u v huv
      obtain ⟨_, _, _, h₁, h₂⟩ := mem_build.mp huv
      exact ⟨fun h => (ha u v h).2.elim h₁ h₂, fun h => (ha v u h).2.elim h₂ h₁⟩
    · intro ha u v h
      have hne : u ≠ v := by rintro rfl; omega
      refine ⟨hne, ?_⟩
      by_contra! hno
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact (ha u v (mem_build.mpr ⟨u.isLt, v.isLt, hlt, hno⟩)).1 h
      · exact (ha v u (mem_build.mpr ⟨v.isLt, u.isLt, hlt, hno.2, hno.1⟩)).2 h
  · rw [ite_eq_right h]
    exact ⟨fun hp => (h ((valid_iff g).mpr ⟨hp.1, order_bound hp.1.1 hp.2⟩)).elim,
      fun hf => (lt_irrefl 0 hf.1).elim⟩

/-- **Computing the validated complement.** On canonical encodings the vertex list and the
ordered nonedges of the validated complement can be produced in polynomial time. -/
public theorem polyValidatedComplement : PolyRaw fun g =>
    (List.range (validatedComplement g).1, (validatedComplement g).2) := by
  have hn : PolyRaw fun g => (validatedComplement g).1 := by
    refine (PolyRaw.ite (comp (pair polyVertexCount (const 0)) natEq) (const 0)
      (fst (α := ℕ) (β := Edges))).congr fun g => ?_
    cases h : valid g <;> simp [vertexCount, validatedComplement, h]
  have hv : PolyRaw fun g => List.range (validatedComplement g).1 := by
    refine PolyRaw.range hn (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun g => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, PolyRaw.encode_prod g, List.length_append]
    have hsize : (validatedComplement g).1 ≤ 2 * g.2.length + 1 := (validatedComplement_spec g).1
    have := PolyRaw.length_le_encode_list g.2
    omega
  have hprod : PolyRaw fun g => (List.range (validatedComplement g).1).product
      (List.range (validatedComplement g).1) :=
    PolyRaw.listFlatMap (f := fun g i => (List.range (validatedComplement g).1).map (Prod.mk i)) hv
      (PolyRaw.listMap (f := fun q j => (q.2, j)) (comp fst hv) (pair (comp fst snd) snd))
  have ho := polyFilter (p := fun g => missing g.2) hprod polyPairTests.2
  exact pair hv ho

private def reducePath (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := HamiltonianPathUndirectedInstance) x).elim (0, [], 0) transform)

private theorem reducePath_poly : IsPolyTime reducePath :=
  (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    polyTransform (0, [], 0)).comp KeyTheorems.PHCollapse.polyEncode

private theorem reducePath_correct (x : List Bool) :
    hamiltonianPathUndirectedDec x = l21LabelingDec (reducePath x) := by
  rw [Bool.eq_iff_iff]
  cases h : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [hamiltonianPathUndirectedDec, reducePath, l21LabelingDec, h, WellFormed]
  | some g =>
    simpa [hamiltonianPathUndirectedDec, reducePath, l21LabelingDec, h] using correct g

/-- **SAT reduces to L(2,1)-LABELING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Griggs and Yeh (1992); Fiala, Kloks and Kratochvíl (2001).
-/
public theorem satDec_polyManyOneRed_l21Labeling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec l21LabelingDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_hamiltonianPathUndirected
    ⟨reducePath, reducePath_poly, reducePath_correct⟩

end MetaMathlibExt.Complexity.NPComplete.L21Labeling
