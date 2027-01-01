/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-! # When a closed graph over the real line is connected -/

public section
open Set Filter Function Topology
namespace ClosedRealGraph

/-- **For a closed graph, a compact local range tests continuity at a point.**
Let $f:X\to Y$ have closed graph in $X\times Y$, where $X$ is a topological space and every
point of $Y$ has a compact neighborhood. At a point $x\in X$, the function $f$ is continuous
if and only if a neighborhood of $x$ is mapped into some compact subset of $Y$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.33, p. 111, which states a global real-valued equivalence. -/
theorem continuousAt_iff_compact_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace Y] {f : X → Y} (hg : IsClosed f.graph) (x : X) :
    ContinuousAt f x ↔ ∃ K : Set Y, IsCompact K ∧ f ⁻¹' K ∈ 𝓝 x := by
  constructor
  · intro h; obtain ⟨K, hc, hn⟩ := exists_compact_mem_nhds (f x)
    exact ⟨K, hc, h hn⟩
  · rintro ⟨K, hc, hn⟩
    have : CompactSpace K := isCompact_iff_compactSpace.mp hc
    let g (t : f ⁻¹' K) : K := ⟨f t.val, t.property⟩
    have eq : g.graph = (Prod.map Subtype.val Subtype.val) ⁻¹' f.graph := by
      ext p; change (g p.1 = p.2) ↔ f p.1.val = p.2.val; exact Subtype.ext_iff
    have cg : Continuous g := continuous_of_isClosed_graph (eq ▸ hg.preimage
      (continuous_subtype_val.prodMap continuous_subtype_val))
    have hOn : ContinuousOn f (f ⁻¹' K) := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val : Continuous (Subtype.val : K → Y)).comp cg)
    exact (hOn x (mem_of_mem_nhds hn)).continuousAt hn

/-- **A connected real graph takes all intermediate values on each closed interval.**
If the graph of a function $f:\mathbb R\to\mathbb R$ is connected, then the image of every
nonempty closed interval $[a,b]$ under $f$ is connected. The graph need not be closed and $f$
is not assumed continuous.

Source: Derived here for the connected-graph implication in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.33, p. 111. -/
theorem connected_image_Icc {f : ℝ → ℝ} (hc : IsConnected f.graph) {a b : ℝ} (hab : a ≤ b) :
    IsConnected (f '' Icc a b) := by
  classical
  let p (z : f.graph) := z.val.1
  let v (z : f.graph) := z.val.2
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have cv : Continuous v := continuous_snd.comp continuous_subtype_val
  have val (z : f.graph) : f (p z) = v z := z.property
  let hi (z : f.graph) := if b ≤ p z then f b else v z
  have chi : Continuous hi := continuous_const.if_le cv continuous_const cp fun z e =>
    (congrArg f e).trans (val z)
  let clip (z : f.graph) := if p z ≤ a then f a else hi z
  have cc : Continuous clip := continuous_const.if_le chi cp continuous_const fun z e => by
    dsimp [hi]; split
    · rename_i h; rw [e] at h; rw [le_antisymm hab h]
    · exact (congrArg f e.symm).trans (val z)
  have eq : range clip = f '' Icc a b := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; dsimp [clip, hi]; split
      · exact mem_image_of_mem _ (left_mem_Icc.mpr hab)
      · rename_i hl; split
        · exact mem_image_of_mem _ (right_mem_Icc.mpr hab)
        · rename_i hr; exact ⟨p z, ⟨(not_le.mp hl).le, (not_le.mp hr).le⟩, val z⟩
    · rintro ⟨x, hx, rfl⟩; refine ⟨⟨(x, f x), rfl⟩, ?_⟩
      change (if x ≤ a then f a else if b ≤ x then f b else f x) = f x
      split_ifs with h k
      · exact congrArg f (le_antisymm hx.1 h)
      · exact congrArg f (le_antisymm k hx.2)
      · rfl
  have : ConnectedSpace f.graph := isConnected_iff_connectedSpace.mp hc
  exact eq ▸ isConnected_range cc

private lemma bounded_of_connected {f : ℝ → ℝ} (hg : IsClosed f.graph) (hc : IsConnected f.graph)
    (x : ℝ) : ∃ R : ℝ, ∀ᶠ y in 𝓝 x, |f y| ≤ R := by
  let lo := f x - 1
  let hi := f x + 1
  have hl : lo < f x := by dsimp [lo]; linarith
  have hh : f x < hi := by dsimp [hi]; linarith
  have closed (c : ℝ) : IsClosed (f ⁻¹' {c}) :=
    hg.preimage (continuous_id.prodMk (continuous_const (y := c)))
  have N := inter_mem ((closed lo).isOpen_compl.mem_nhds hl.ne')
    ((closed hi).isOpen_compl.mem_nhds hh.ne)
  obtain ⟨δ, hd, sub⟩ := Metric.mem_nhds_iff.mp N
  let J := Icc (x - δ / 2) (x + δ / 2)
  have bounds : x - δ / 2 ≤ x + δ / 2 := by linarith
  have jin : J ⊆ Metric.ball x δ := by
    rintro y ⟨h₁, h₂⟩; change |y - x| < δ; rw [abs_lt]; constructor <;> linarith
  have jn : J ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have fx : f x ∈ f '' J := mem_image_of_mem _ (mem_of_mem_nhds jn)
  have iv := (connected_image_Icc hc bounds).isPreconnected.ordConnected
  have miss (c : ℝ) (e : c = lo ∨ c = hi) : c ∉ f '' J := by
    rintro ⟨y, hy, eq⟩; have both := sub (jin hy)
    rcases e with rfl | rfl
    · exact both.1 eq
    · exact both.2 eq
  refine ⟨max (-lo) hi, ?_⟩; filter_upwards [jn] with y hy
  have fy := mem_image_of_mem f hy
  have lower : lo < f y := lt_of_not_ge fun le => miss lo (.inl rfl) (iv.out fy fx ⟨le, hl.le⟩)
  have upper : f y < hi := lt_of_not_ge fun le => miss hi (.inr rfl) (iv.out fx fy ⟨hh.le, le⟩)
  rw [abs_le]; constructor
  · linarith [le_max_left (-lo) hi]
  · exact upper.le.trans (le_max_right _ _)

/-- **Continuity, local boundedness, connectedness and path connectedness of a closed real graph.**
Let $f:\mathbb R\to\mathbb R$ have closed graph in the ordinary product plane. The following
are equivalent: $f$ is continuous; each point has a neighborhood on which $|f|$ is bounded;
the graph is connected; and the graph is path connected. The graph carries its subspace topology.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.33, p. 111. -/
theorem four_iff {f : ℝ → ℝ} (hg : IsClosed f.graph) :
    [Continuous f, ∀ x, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, |f y| ≤ R, IsConnected f.graph,
      IsPathConnected f.graph].TFAE := by
  tfae_have 1 → 4 := fun hf => by
    have e : range (fun x => (x, f x)) = f.graph := by ext ⟨x,y⟩; simp [Function.graph]
    exact e ▸ isPathConnected_range (continuous_id.prodMk hf)
  tfae_have 4 → 3 := fun h => h.isConnected
  tfae_have 3 → 2 := bounded_of_connected hg
  tfae_have 2 → 1 := fun hb => continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨R, hR⟩ := hb x
    exact (continuousAt_iff_compact_range hg x).mpr ⟨Icc (-R) R, isCompact_Icc,
      hR.mono fun y hy => abs_le.mp hy⟩
  tfae_finish

end ClosedRealGraph
