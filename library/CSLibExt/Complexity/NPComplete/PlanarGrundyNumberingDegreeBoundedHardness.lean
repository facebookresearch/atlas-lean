/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBoundedDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Complete
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Combinatorics.MaximumNimJosephus

/-!
# SAT reduces to GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds

SAT (`Cslib.CookLevin.satDec`) has a polynomial-time many-one reduction to GRAPH GRUNDY
NUMBERING restricted to digraphs whose underlying graph is planar and in which every vertex has
total degree at most `3`, in-degree at most `2` and out-degree at most `2`
(`planarGrundyNumberingDegreeBoundedDec`).

For the underlying NP-hardness result: Garey and Johnson (1979), [GT56]; Fraenkel (1981); both
are cited below. The result is formalized here. This formalisation makes no claim of independence
or priority.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT56];
A. S. Fraenkel, "Planar kernel and Grundy with d ≤ 3, dout ≤ 2, din ≤ 2 are NP-complete",
Discrete Applied Mathematics 3 (1981), 257-262, doi:10.1016/0166-218X(81)90003-2.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBounded

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open PlanarKernelDegreeBounded

/-- The vertices that a Grundy numbering sends to `0` form a kernel. -/
private theorem kernel_of_grundy {i : Kernel.KernelInstance}
    (h : GraphGrundyNumbering.GraphGrundyNumberingFeasible i) : Kernel.KernelFeasible i := by
  obtain ⟨f, hf⟩ := h
  refine ⟨Finset.univ.filter fun v => f v = 0, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact (hf u).1 ⟨v, huv, hv.trans hu.symm⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_contra hne
    push Not at hne
    have h0 : (0 : ℕ) ∈ (f '' {w | (GraphGrundyNumbering.Graph i).Adj u w})ᶜ := by
      rintro ⟨w, hw, hw0⟩
      exact hne w hw0 hw
    exact hu (Nat.le_zero.mp ((hf u).2 h0))

private theorem mex_spec (s : Finset ℕ) : IsLeast (↑s)ᶜ (maximumNimMex s) := by
  obtain ⟨h, hlt⟩ := (maximumNimMex_eq_iff s _).mp rfl
  exact ⟨h, fun n hn => not_lt.mp fun h' => hn (hlt n h')⟩

/-! ### Grundy numberings of the kernel arrays -/

/-- The order in which the numbering of an array is computed: the label itself, except that
slot `38` of a cell counts as slot `36` of the same cell. -/
private def level (x : ℕ) : ℕ := if x % 40 = 38 then x - 2 else x

variable (g : Grid.ArrayData) {r c : ℕ}

private theorem level_label (r c : ℕ) {i : ℕ} (hi : i < 40) (h : i ≠ 38) :
    level (g.label r c i) = g.label r c i := by
  have e : g.label r c i % 40 = i := by
    simp only [Grid.ArrayData.label]
    omega
  simp [level, e, h]

private theorem level_label_38 (r c : ℕ) : level (g.label r c 38) = g.label r c 36 := by
  have e : g.label r c 38 % 40 = 38 := by
    simp only [Grid.ArrayData.label]
    omega
  simp only [level, e, ↓reduceIte]
  simp only [Grid.ArrayData.label]
  omega

private theorem out_36 (hr : 0 < g.rows) (hc : c < g.cols) {y : ℕ}
    (h : (g.label 0 c 36, y) ∈ g.arcs) : y = g.label 0 c 0 := by
  rcases (g.outgoing hr hc (by decide)).mp h with ⟨j, hj, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rcases hj with hj | ⟨_, hj⟩ | ⟨_, hj⟩
    · have := (Tile.earlier hj).2.2
      simp at this
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
      obtain rfl : j = 0 := by omega
      rfl
    · simp at hj
  · omega
  · omega

private theorem out_38 (hr : r < g.rows) (hc : c < g.cols) {y : ℕ}
    (h : (g.label r c 38, y) ∈ g.arcs) : y = g.label r c 39 := by
  rcases (g.outgoing hr hc (by decide)).mp h with ⟨j, hj, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rcases hj with hj | ⟨_, hj⟩ | ⟨_, hj⟩
    · have := (Tile.earlier hj).2.2
      simp at this
    · simp at hj
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
      obtain rfl : j = 39 := by omega
      rfl
  · omega
  · omega

private theorem out_39 (hr : r < g.rows) (hc : c < g.cols) {y : ℕ}
    (h : (g.label r c 39, y) ∈ g.arcs) : y = g.label r c 37 := by
  rcases (g.outgoing hr hc (by decide)).mp h with ⟨j, hj, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rcases hj with hj | ⟨_, hj⟩ | ⟨_, hj⟩
    · have := (Tile.earlier hj).2.2
      simp at this
    · simp at hj
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
      obtain rfl : j = 37 := by omega
      rfl
  · omega
  · omega

variable {g} {K : ℕ → Prop}

/-- In a kernel, slot `0` of a top cell is in the kernel unless slot `36` is. -/
private theorem top_zero (ha : ∀ ⦃x⦄, x < g.size → ¬ K x → ∃ y, (x, y) ∈ g.arcs ∧ K y)
    (hr : 0 < g.rows) (hc : c < g.cols) (h : ¬ K (g.label 0 c 36)) : K (g.label 0 c 0) := by
  obtain ⟨y, hy, ky⟩ := ha (g.label_lt hr hc (by decide)) h
  rwa [out_36 g hr hc hy] at ky

variable (hi : ∀ ⦃x y⦄, (x, y) ∈ g.arcs → K x → ¬ K y)
  (ha : ∀ ⦃x⦄, x < g.size → ¬ K x → ∃ y, (x, y) ∈ g.arcs ∧ K y)
include hi ha

/-- In a kernel, slot `39` of a cell on the right edge is in the kernel. -/
private theorem right_corner (hr : r < g.rows) (hc : c + 1 = g.cols) : K (g.label r c 39) := by
  have hc' : c < g.cols := by omega
  by_contra h39
  obtain ⟨y, hy, ky⟩ := ha (g.label_lt hr hc' (by decide)) h39
  rw [out_39 g hr hc' hy] at ky
  have k38 : K (g.label r c 38) := by
    by_contra h38
    obtain ⟨z, hz, kz⟩ := ha (g.label_lt hr hc' (by decide)) h38
    rw [out_38 g hr hc' hz] at kz
    exact h39 kz
  refine hi ((g.outgoing hr hc' (by decide)).mpr (.inl ⟨38, .inr (.inr ⟨hc, ?_⟩), rfl⟩)) ky k38
  simp

/-- Along an arc between two vertices outside a kernel, the level decreases. -/
private theorem level_lt {x y : ℕ} (h : (x, y) ∈ g.arcs) (hx : ¬ K x) (hy : ¬ K y) :
    level y < level x := by
  obtain ⟨r, hr, c, hc, (⟨e, he, he'⟩ | ⟨hd, he'⟩ | ⟨hs, he'⟩)⟩ := g.arc_iff.mp h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    rcases he with he | ⟨rfl, he⟩ | ⟨hcol, he⟩
    · obtain ⟨_, h1, h2⟩ := Tile.earlier he
      rw [level_label g _ _ (by omega) (by omega), level_label g _ _ (by omega) (by omega)]
      simp only [Grid.ArrayData.label]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact absurd (top_zero ha hr hc hy) hx
      · exact absurd (top_zero ha hr hc hx) hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · rw [level_label_38, level_label g _ _ (by decide) (by decide)]
        simp only [Grid.ArrayData.label]
        omega
      · exact absurd (right_corner hi ha hr hcol) hy
      · exact absurd (right_corner hi ha hr hcol) hx
      · rw [level_label g _ _ (by decide) (by decide), level_label g _ _ (by decide) (by decide)]
        simp only [Grid.ArrayData.label]
        omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    rw [level_label g _ _ (by decide) (by decide), level_label g _ _ (by decide) (by decide)]
    simp only [Grid.ArrayData.label]
    omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    rw [level_label g _ _ (by decide) (by decide), level_label g _ _ (by decide) (by decide)]
    simp only [Grid.ArrayData.label, Nat.mul_succ]
    omega

omit hi ha

/-- The heads of the arcs leaving `x` that lie outside `K` and have smaller level. -/
private def below (g : Grid.ArrayData) (K : ℕ → Prop) [DecidablePred K] (x : ℕ) : Finset ℕ :=
  ((g.arcs.filter fun e => e.1 = x ∧ ¬ K e.2 ∧ level e.2 < level x).map Prod.snd).toFinset

variable [DecidablePred K]

private theorem mem_below {x y : ℕ} :
    y ∈ below g K x ↔ (x, y) ∈ g.arcs ∧ ¬ K y ∧ level y < level x := by
  simp only [below, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨he, rfl, hk, hl⟩, rfl⟩
    exact ⟨he, hk, hl⟩
  · rintro ⟨he, hk, hl⟩
    exact ⟨(x, y), ⟨he, rfl, hk, hl⟩, rfl⟩

/-- The numbering that is `0` on `K` and, elsewhere, the least number that is neither `0` nor
the value at a vertex of `below`. -/
private noncomputable def value (g : Grid.ArrayData) (K : ℕ → Prop) [DecidablePred K]
    (x : ℕ) : ℕ :=
  if K x then 0 else
    maximumNimMex (insert 0 ((below g K x).attach.image fun y => value g K y.1))
termination_by level x
decreasing_by exact (mem_below.mp y.2).2.2

private theorem value_eq (x : ℕ) :
    value g K x =
      if K x then 0 else maximumNimMex (insert 0 ((below g K x).image (value g K))) := by
  have e : ((below g K x).attach.image fun y => value g K y.1) =
      (below g K x).image (value g K) := by
    ext m
    simp
  rw [value, e]

include hi ha in
/-- For a kernel `K` of an array graph, `value` is a Grundy numbering. -/
private theorem value_spec {x : ℕ} (hx : x < g.size) :
    IsLeast (value g K '' {y | (x, y) ∈ g.arcs})ᶜ (value g K x) := by
  by_cases kx : K x
  · rw [value_eq]
    simp only [kx, ↓reduceIte]
    refine ⟨?_, fun _ _ => Nat.zero_le _⟩
    rintro ⟨y, hy, h0⟩
    rw [value_eq] at h0
    simp only [hi hy kx, ↓reduceIte] at h0
    exact (mex_spec _).1 (by rw [h0]; exact Finset.mem_insert_self 0 _)
  · rw [value_eq]
    simp only [kx, ↓reduceIte]
    have e : value g K '' {y | (x, y) ∈ g.arcs} =
        ↑(insert 0 ((below g K x).image (value g K))) := by
      ext m
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_image,
        Set.mem_insert_iff, Finset.mem_coe]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases ky : K y
        · rw [value_eq]
          simp [ky]
        · exact .inr ⟨y, mem_below.mpr ⟨hy, ky, level_lt hi ha hy kx ky⟩, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · obtain ⟨y, hy, ky⟩ := ha hx kx
          refine ⟨y, hy, ?_⟩
          rw [value_eq]
          simp only [ky, ↓reduceIte]
        · exact ⟨y, (mem_below.mp hy).1, rfl⟩
    rw [e]
    exact mex_spec _

omit [DecidablePred K] in
/-- An array graph with a kernel has a Grundy numbering. -/
private theorem grundy_of_kernel (h : Kernel.KernelFeasible g.graph) :
    GraphGrundyNumbering.GraphGrundyNumberingFeasible g.graph := by
  classical
  obtain ⟨S, hS, hA⟩ := h
  let K : ℕ → Prop := fun x => ∃ h : x < g.size, (⟨x, h⟩ : Fin g.size) ∈ S
  have hi : ∀ ⦃x y⦄, (x, y) ∈ g.arcs → K x → ¬ K y := by
    rintro x y hxy ⟨hx, kx⟩ ⟨hy, ky⟩
    exact hS _ kx _ ky hxy
  have ha : ∀ ⦃x⦄, x < g.size → ¬ K x → ∃ y, (x, y) ∈ g.arcs ∧ K y := by
    intro x hx kx
    obtain ⟨v, hv, hxv⟩ := hA ⟨x, hx⟩ fun h => kx ⟨hx, h⟩
    exact ⟨v, hxv, v.2, hv⟩
  refine ⟨fun v => value g K v, fun v => ?_⟩
  have e : (fun u : Fin g.graph.1 => value g K u) ''
      {u | (GraphGrundyNumbering.Graph g.graph).Adj v u} =
        value g K '' {y | (v.val, y) ∈ g.arcs} := by
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, (g.kernel_wf.2 _ hy).2.1⟩, hy, rfl⟩
  rw [e]
  exact value_spec hi ha v.2

/-- The decision problems for kernels and for Grundy numberings agree on the instances that the
planar kernel reduction writes. -/
private theorem dec_fromFormula (x : List Bool) :
    planarKernelDegreeBoundedDec (fromFormula x) =
      planarGrundyNumberingDegreeBoundedDec (fromFormula x) := by
  unfold planarKernelDegreeBoundedDec planarGrundyNumberingDegreeBoundedDec fromFormula
  rw [bitDecode_bitEncode]
  refine decide_eq_decide.mpr ?_
  cases bitDecode (α := MonotoneThreeSat.MonotoneThreeSatInstance) x with
  | none => simp [PlanarKernelDegreeBounded.WellFormed, Kernel.WellFormed, WellFormed,
      GraphGrundyNumbering.WellFormed]
  | some p =>
    simp only [Option.elim_some, Emit.reduce]
    split
    · exact and_congr Iff.rfl ⟨grundy_of_kernel, kernel_of_grundy⟩
    · simp [PlanarKernelDegreeBounded.WellFormed, Kernel.WellFormed, WellFormed,
        GraphGrundyNumbering.WellFormed]

/-- **SAT reduces to GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT56]; Fraenkel (1981). -/
public theorem satDec_polyManyOneRed_planarGrundyNumberingDegreeBounded :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec planarGrundyNumberingDegreeBoundedDec := by
  refine (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fromFormula, ?_, fun x => (fromFormula_correct x).trans (dec_fromFormula x)⟩
  exact (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_bool)))) Emit.raw_reduce (1, [(0,0)])).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

end MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBounded
