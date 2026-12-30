/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CHROMATIC NUMBER for graphs of thickness at most k is NP-complete, for every fixed k ≥ 1

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (comment:
NP-complete for `K = 3` and planar graphs with no vertex degree exceeding 4);
L. Stockmeyer, "Planar 3-colorability is polynomial complete", ACM SIGACT News 5(3) (1973),
19-25, doi:10.1145/1008293.1008294;
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 6 (1985), 434-451,
doi:10.1016/0196-6774(85)90012-4, Table 1 (CHROMATIC NUMBER on thickness-`k` graphs: NP-complete).

The first proof is credited to L. Stockmeyer, "Planar 3-colorability is polynomial complete" (1973),
for planar graphs and `K = 3`. This formalization makes no claim of independence or priority.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorabilitySatDecPolyManyOneRedPlanarDegreeFourThreeColorability
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTestingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.GraphTheory.PlanarQueueNumber.GenericDrawing

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThicknessChromaticNumber

/-!
# CHROMATIC NUMBER for graphs of thickness at most k is NP-complete, for every fixed k ≥ 1

Fix `k`. INSTANCE: a graph `G = (V, E)` of thickness at most `k` and a positive integer
`K ≤ |V|`. QUESTION: is the chromatic number of `G` at most `K`, i.e., is `G` `K`-colorable?

This is GRAPH K-COLORABILITY ([GT4], `GraphColoringDefs`) restricted to graphs of thickness at
most `k`. Planar graphs are exactly the graphs of thickness at most `1`, and GRAPH
K-COLORABILITY is NP-complete for `K = 3` on planar graphs (Stockmeyer 1973; the [GT4] comment).
Johnson's Table 1 records the thickness-`k` entry (`k` fixed) as NP-complete.

The instance, its simple-edge-list conditions and the question are those of `GraphColoringDefs`
(`GraphColoring.GraphColoringInstance`: vertex count, edge list, `K`;
`GraphColoring.GraphColoringFeasible`: Mathlib's `SimpleGraph.Colorable K`). [GT4]'s bound
`0 < K ≤ |V|` is added to `WellFormed`.

Thickness: a graph has thickness at most `k` when its edges can be partitioned into `k` classes
each spanning a planar subgraph on all the vertices. This is the question of `GraphThicknessDefs`
(GRAPH THICKNESS, Mansfield 1983) for the bound `k`, reused unchanged as
`GraphThickness.GraphThicknessFeasible (n, E, k)`: a map `f` from the edges to `Fin k` whose classes
`GraphThickness.edgeClass` each give a graph satisfying the shared planarity predicate
`SimpleGraph.IsPlanar` (a crossing-free straight-line drawing; by Fáry's theorem, planarity of
finite simple graphs).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).

A certificate for membership consists of a certificate for GRAPH K-COLORABILITY and of `k` lists of
arcs, each with a certificate for UPWARD PLANARITY TESTING, such that every edge occurs in one of
the lists in some direction. These certificates are checked by the verifiers of
`GraphColoring.Verification.graphColoringDec_mem_NP` and
`UpwardPlanarityTesting.upwardPlanarityTesting_mem_NP`. NP-hardness uses the reduction from SAT to
the 3-colorability of planar graphs of maximum degree 4.
-/

/-- Well-formedness of an instance for the thickness bound `k`: a well-formed GRAPH K-COLORABILITY
instance (a simple edge list on `0, ..., n - 1`) whose graph has thickness at most `k`, with `0 < K
≤ n`. -/
def WellFormed (k : ℕ) (i : GraphColoring.GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ GraphThickness.GraphThicknessFeasible (i.1, i.2.1, k) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- CHROMATIC NUMBER for graphs of thickness at most `k`, as a decision problem over
bitstrings. -/
noncomputable def thicknessChromaticNumberDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoring.GraphColoringInstance) x with
  | some i => decide (WellFormed k i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Decoded (listSize list_bound pairSize pair_bound)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_le_length_bitEncode)
open GraphColoring (GraphColoringInstance GraphColoringFeasible)
open GraphThickness (GraphThicknessFeasible edgeClass)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open MinimumCycleBasisSpanningTree (bounded_verifier)
open UpwardPlanarityTesting (upwardPlanarityTestingDec)
open PlanarQueueNumber.Geometry (CrossingFree eq_start_of_mem_two_sides generic_drawing_near
  segment_rev separated_of_free)
open SimpleGraph (Segment)

/-! ### Upward orientations of planar graphs -/

-- A planar graph has a crossing-free drawing in which the heights of the vertices are distinct and
-- no segment between two vertices contains a third vertex.
private theorem exists_drawing {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsPlanar) :
    ∃ f : Fin n → ℝ × ℝ, Function.Injective f ∧ (∀ u v, u ≠ v → (f u).2 ≠ (f v).2) ∧
      CrossingFree G f ∧ ∀ u v w, u ≠ v → f w ∈ Segment (f u) (f v) → w = u ∨ w = v := by
  rcases n with _ | n
  · exact ⟨fun _ => 0, fun u => u.elim0, fun u => u.elim0, fun u => u.elim0, fun u => u.elim0⟩
  obtain ⟨D⟩ := FiveColor.drawing_of_planar h
  have hi : Function.Injective D.point := fun u v h => D.xinj (congrArg Prod.fst h)
  have near : ∀ᶠ g in nhds D.point, ∀ u v, u ≠ v → (g u).1 ≠ (g v).1 :=
    Filter.eventually_all.mpr fun u => Filter.eventually_all.mpr fun v =>
      Filter.eventually_imp_distrib_left.mpr fun huv =>
        (isOpen_ne_fun (continuous_apply u).fst (continuous_apply v).fst).mem_nhds (D.xinj.ne huv)
  obtain ⟨g, hx, hg, hf, ht⟩ := generic_drawing_near (separated_of_free hi D.meet) near
  -- Exchange the coordinates.
  have seg {a b p : ℝ × ℝ} (hp : p ∈ Segment a.swap b.swap) : p.swap ∈ Segment a b :=
    let ⟨t, h₀, h₁, hx, hy⟩ := hp
    ⟨t, h₀, h₁, hy, hx⟩
  refine ⟨fun v => (g v).swap, Prod.swap_injective.comp hg, hx, ?_, ?_⟩
  · intro u v x y huv hxy hne p hp
    have h := hf huv hxy hne ⟨seg hp.1, seg hp.2⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff,
      Prod.fst_swap, Prod.snd_swap] at h ⊢
    tauto
  · intro u v w huv hw
    by_contra! hn
    exact hn.1 (hg (eq_start_of_mem_two_sides (ht u v w huv hn.1.symm hn.2.symm) (seg hw)
      ⟨1, zero_le_one, le_rfl, by simp, by simp⟩))

-- If the graph of a sublist `l` of the edges of a simple graph is planar, then the edges in `l`
-- have an orientation `A` that is upward planar.
private theorem exists_upward {n K : ℕ} {E l : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, E, K)) (hl : l.Sublist E) (hp : (edgeGraph n l).IsPlanar) :
    ∃ A : List (ℕ × ℕ), A.length ≤ E.length ∧ (∀ e ∈ l, e ∈ A ∨ e.swap ∈ A) ∧
      (∀ a ∈ A, a.1 < n ∧ a.2 < n) ∧ upwardPlanarityTestingDec (bitEncode (n, A)) = true := by
  obtain ⟨f, hi, hh, hc, hv⟩ := exists_drawing hp
  -- The height of a vertex, and an edge directed towards its higher end.
  let y (u : ℕ) : ℝ := if hu : u < n then (f ⟨u, hu⟩).2 else 0
  have hy {u : ℕ} (hu : u < n) : y u = (f ⟨u, hu⟩).2 := dite_eq_left hu
  let o (e : ℕ × ℕ) := if y e.1 < y e.2 then e else e.swap
  have ho (e : ℕ × ℕ) : o e = e ∨ o e = e.swap := by unfold o; split_ifs <;> simp
  have key : ∀ a ∈ l.map o, (a ∈ l ∨ a.swap ∈ l) ∧ (a.1 < n ∧ a.2 < n) ∧ y a.1 < y a.2 := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e (hl.subset he)
    have hne : y e.1 ≠ y e.2 := by
      rw [hy h₁, hy h₂]
      exact hh _ _ fun h => h₃ (congrArg Fin.val h)
    unfold o
    split_ifs with h
    · exact ⟨.inl he, ⟨h₁, h₂⟩, h⟩
    · exact ⟨.inr he, ⟨h₂, h₁⟩, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩
  have up {u v : Fin n} (h : (UpwardPlanarityTesting.Graph (n, l.map o)).Adj u v) :
      (f u).2 < (f v).2 ∧ (edgeGraph n l).Adj u v := by
    obtain ⟨h₁, -, h₂⟩ := key _ h
    rw [hy u.isLt, hy v.isLt] at h₂
    exact ⟨h₂, fun e => h₂.ne (e ▸ rfl), h₁⟩
  refine ⟨l.map o, by simpa using hl.length_le, fun e he => ?_, fun a ha => (key a ha).2.1, ?_⟩
  · exact (ho e).imp (fun h => List.mem_map.mpr ⟨e, he, h⟩) fun h => List.mem_map.mpr ⟨e, he, h⟩
  · simp only [upwardPlanarityTestingDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨(hw.1.sublist hl).map_on fun a ha b hb h => ?_, fun a ha => (key a ha).2.1,
      fun v h => ?_⟩, f, hi, fun _ _ h => (up h).1, fun _ _ _ _ h₁ h₂ => hc (up h₁).2 (up h₂).2,
      fun u v w h => hv u v w (up h).2.ne⟩
    · -- `l` does not contain an edge in both orientations.
      have no {e : ℕ × ℕ} (he : e ∈ l) (h : e.swap ∈ l) : a = b :=
        ((hw.2 e (hl.subset he)).2.2.2 (hl.subset h)).elim
      rcases ho a with h₁ | h₁ <;> rcases ho b with h₂ | h₂ <;> rw [h₁, h₂] at h
      · exact h
      · exact no hb (h ▸ ha)
      · exact no ha (h ▸ hb)
      · exact Prod.swap_injective h
    · have h := h.lift (p := (· < ·)) (fun u => (f u).2) fun _ _ h => (up h).1
      rw [Relation.transGen_eq_self] at h
      exact lt_irrefl _ h

-- Conversely, the graph of an upward planar list of arcs is planar.
private theorem planar_of_upward {n : ℕ} {A : List (ℕ × ℕ)}
    (h : upwardPlanarityTestingDec (bitEncode (n, A)) = true) : (edgeGraph n A).IsPlanar := by
  simp only [upwardPlanarityTestingDec, bitDecode_bitEncode, decide_eq_true_eq] at h
  obtain ⟨-, f, hi, -, hc, -⟩ := h
  refine .inr ⟨f, hi, fun _ _ h => hi.ne h.ne, fun u v x y huv hxy hne => ?_⟩
  rcases huv.2 with h₁ | h₁ <;> rcases hxy.2 with h₂ | h₂
  · exact hc h₁ h₂ hne
  · rw [segment_rev (f x), Set.pair_comm (f x)]
    exact hc h₁ h₂ (by rwa [Set.pair_comm y x])
  · rw [segment_rev (f u), Set.pair_comm (f u)]
    exact hc h₁ h₂ (by rwa [Set.pair_comm v u])
  · rw [segment_rev (f u), Set.pair_comm (f u), segment_rev (f x), Set.pair_comm (f x)]
    exact hc h₁ h₂ (by rwa [Set.pair_comm v u, Set.pair_comm y x])

/-! ### Membership in NP -/

-- A graph has thickness at most `k` when `k` planar graphs together contain its edges.
private theorem thickness_of_cover {n k : ℕ} {E : List (ℕ × ℕ)} {A : List (List (ℕ × ℕ))}
    (hk : A.length = k) (hc : ∀ e ∈ E, ∃ l ∈ A, e ∈ l ∨ e.swap ∈ l)
    (hp : ∀ l ∈ A, (edgeGraph n l).IsPlanar) : GraphThicknessFeasible (n, E, k) := by
  subst hk
  have hi (j : Fin E.length) :
      ∃ c : Fin A.length, E.get j ∈ A.get c ∨ (E.get j).swap ∈ A.get c := by
    obtain ⟨l, hl, h⟩ := hc _ (E.get_mem j)
    obtain ⟨c, rfl⟩ := List.mem_iff_get.mp hl
    exact ⟨c, h⟩
  choose f hf using hi
  refine ⟨f, fun c => FiveColor.planar_of_injective_hom (hp _ (A.get_mem c))
    (.ofLE fun u v h => ⟨h.1, ?_⟩) fun _ _ h => h⟩
  have key {e : ℕ × ℕ} (he : e ∈ edgeClass (n, E, A.length) f c) :
      e ∈ A.get c ∨ e.swap ∈ A.get c := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have : f j = c := by simpa using (List.mem_filter.mp hj).2
    exact this ▸ hf j
  exact h.2.elim key fun h => (key h).symm

private theorem thicknessChromaticNumber_mem_NP (k : ℕ) : thicknessChromaticNumberDec k ∈ NP := by
  obtain ⟨p, (C : List Bool × List Bool → Bool), hC, hCs, hCc⟩ :=
    bounded_verifier GraphColoring.Verification.graphColoringDec_mem_NP
  obtain ⟨q, (U : List Bool × List Bool → Bool), hU, hUs, hUc⟩ :=
    bounded_verifier UpwardPlanarityTesting.upwardPlanarityTesting_mem_NP
  have hcol (i : GraphColoringInstance) : GraphColoring.graphColoringDec (bitEncode i) = true ↔
      GraphColoring.WellFormed i ∧ GraphColoringFeasible i := by
    simp [GraphColoring.graphColoringDec, bitDecode_bitEncode]
  -- A certificate is a certificate for the coloring together with `k` lists of arcs, each with a
  -- certificate that it is upward planar.
  let V (x : GraphColoringInstance × List Bool × List (List (ℕ × ℕ) × List Bool)) : Bool :=
    C (bitEncode x.1, x.2.1) && decide (0 < x.1.2.2) && !decide (x.1.1 < x.1.2.2) &&
      decide (x.2.2.length = k) &&
      x.1.2.1.all (fun e => x.2.2.any fun l => decide (e ∈ l.1) || decide ((e.2, e.1) ∈ l.1)) &&
      x.2.2.all fun l => U (bitEncode (x.1.1, l.1), l.2)
  have hV : PolyRaw V := by
    have hC := PolyRaw.of_bitsPair hC
    have hU := PolyRaw.of_bitsPair hU
    have h₁ : PolyRaw fun i : GraphColoringInstance => bitEncode i := ⟨_, polyEncode, fun _ => rfl⟩
    have h₂ : PolyRaw fun i : ℕ × List (ℕ × ℕ) => bitEncode i := ⟨_, polyEncode, fun _ => rfl⟩
    unfold V
    fun_prop
  have cN := polyCanonical_nat
  have dN := polyDecodable_nat
  have cE := polyCanonical_list (polyCanonical_prod cN cN)
  have dE := polyDecodable_list (polyDecodable_prod dN dN)
  have cB := polyCanonical_list polyCanonical_bool
  have dB := polyDecodable_list polyDecodable_bool
  -- A bound on the length of the encoding of a list of arcs.
  let s : Polynomial ℕ := listSize Polynomial.X (pairSize Polynomial.X Polynomial.X)
  refine mem_NP_of_polyRaw (polyCanonical_prod cN (polyCanonical_prod cE cN))
    (polyDecodable_prod dN (polyDecodable_prod dE dN))
    (polyCanonical_prod cB (polyCanonical_list (polyCanonical_prod cE cB)))
    (polyDecodable_prod dB (polyDecodable_list (polyDecodable_prod dE dB)))
    (P := fun i => WellFormed k i ∧ GraphColoringFeasible i) (fun x => ?_) hV ?_
    (pairSize (3 * p) (listSize k (pairSize s (3 * q.comp (pairSize Polynomial.X s))))) ?_
  · cases h : bitDecode (α := GraphColoringInstance) x <;> simp [thicknessChromaticNumberDec, h]
  · rintro ⟨n, E, K⟩ ⟨w, l⟩ h
    simp only [V, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at h
    obtain ⟨⟨⟨⟨⟨hc, h₀⟩, h₁⟩, hk⟩, he⟩, hl⟩ := h
    have hf := (hcol _).mp (hCs _ _ hc)
    refine ⟨⟨hf.1, thickness_of_cover (A := l.map Prod.fst) (by simpa using hk) (fun e h => ?_)
      fun a ha => ?_, h₀, h₁⟩, hf.2⟩
    · obtain ⟨a, ha, h⟩ := he e h
      exact ⟨a.1, List.mem_map_of_mem ha, h⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact planar_of_upward (hUs _ _ (hl b hb))
  · rintro ⟨n, E, K⟩ ⟨⟨hw, ⟨f, hp⟩, h₀, h₁⟩, hf⟩
    obtain ⟨w, hwl, hc⟩ := hCc _ ((hcol _).mpr ⟨hw, hf⟩)
    have sub (c : Fin k) : (edgeClass (n, E, k) f c).Sublist E :=
      (List.filter_sublist.map E.get).trans (by rw [List.map_get_finRange])
    choose A hA₁ hA₂ hA₃ hA₄ using fun c => exists_upward hw (sub c) (hp c)
    choose v hv₁ hv₂ using fun c => hUc _ (hA₄ c)
    refine ⟨(w, List.ofFn fun c => (A c, v c)), ?_, ?_⟩
    · simp only [V, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt, List.length_ofFn,
        List.forall_mem_ofFn_iff]
      refine ⟨⟨⟨⟨⟨hc, h₀⟩, h₁⟩, trivial⟩, fun e he => ?_⟩, hv₂⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
      exact ⟨_, List.mem_ofFn.mpr ⟨f j, rfl⟩, hA₂ _ _ (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨List.mem_finRange j, by simp⟩))⟩
    · have hN := length_bitEncode_prod ((n, E, K) : GraphColoringInstance)
      have hE := length_bitEncode_prod (E, K)
      have hl := length_le_length_bitEncode E
      set N := (bitEncode ((n, E, K) : GraphColoringInstance)).length
      dsimp only at hN hE
      have hn : (bitEncode n).length ≤ N := by omega
      have hA (c : Fin k) : (bitEncode (A c)).length ≤ listSize N (pairSize N N) :=
        list_bound ((hA₁ c).trans (by omega)) fun a ha => pair_bound
          ((PolyRaw.length_encode_nat_mono (hA₃ c a ha).1.le).trans hn)
          ((PolyRaw.length_encode_nat_mono (hA₃ c a ha).2.le).trans hn)
      have hv (c : Fin k) : (bitEncode (v c)).length ≤
          3 * q.eval (pairSize N (listSize N (pairSize N N))) := by
        rw [length_bitEncode_bits]
        exact Nat.mul_le_mul_left 3
          ((hv₁ c).trans (TM2Composition.eval_mono q (pair_bound hn (hA c))))
      have h := pair_bound ((length_bitEncode_bits w).trans_le (Nat.mul_le_mul_left 3 hwl))
        (list_bound (List.length_ofFn (f := fun c => (A c, v c))).le
          (List.forall_mem_ofFn_iff.mpr fun c => pair_bound (hA c) (hv c)))
      simpa [s, pairSize, listSize] using h

/-! ### Hardness -/

-- The outputs of the reduction from SAT to planar 3-colorability are planar and have at least three
-- vertices, so they are well-formed instances here with `K = 3`.
private theorem satDec_polyManyOneRed {k : ℕ} (hk : 1 ≤ k) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (thicknessChromaticNumberDec k) := by
  obtain ⟨f, hf, h⟩ := PlanarDegreeFourThreeColorability.Internal.exists_satDec_reduction_wellFormed
  have hr : PolyRaw fun i : ℕ × List (ℕ × ℕ) => ((i.1, i.2, 3) : GraphColoringInstance) := by
    fun_prop
  refine ⟨_, (hf.comp hr.isPolyTime).comp polyEncode, fun x => ?_⟩
  obtain ⟨hw, hn, hs⟩ := h x
  rw [Bool.eq_iff_iff, hs]
  simp only [Function.comp_apply, thicknessChromaticNumberDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact (and_iff_right ⟨hw.1, .of_isPlanar hk hw.2.1, Nat.succ_pos 2, hn⟩).symm

/-- **CHROMATIC NUMBER for graphs of thickness at most `k` is NP-complete, for every fixed `k ≥
1`.** Source: Garey and Johnson (1979), [GT4]; Stockmeyer (1973); Johnson (1985), Table 1. -/
public theorem thicknessChromaticNumber_npComplete (k : ℕ) (hk : 1 ≤ k) :
    thicknessChromaticNumberDec k ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L (thicknessChromaticNumberDec k) :=
  ⟨thicknessChromaticNumber_mem_NP k, Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard (satDec_polyManyOneRed hk)⟩

end MetaMathlibExt.Complexity.NPComplete.ThicknessChromaticNumber
