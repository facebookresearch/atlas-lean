/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The locally finite one-sided ladder as an interval graph -/

noncomputable section
open Set Function Topology Metric Filter
open scoped unitInterval Topology
namespace HalfLadder

/-- **The one-sided integral ladder graph.** The rails are the two horizontal half-lines
at heights zero and one. At every nonnegative integer a closed vertical interval joins
the rails. We use the subspace topology from the real plane.

Source: Constructed here for the connected graph requested in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 5, p. 86. -/
@[expose] public def carrier : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 ∈ Icc 0 1 ∧
  (p.1 ∈ range (Nat.cast : ℕ → ℝ) ∨ p.2 = 0 ∨ p.2 = 1)}

private lemma closed : IsClosed carrier :=
  (isClosed_Ici.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
    ((Nat.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_fst).union
      ((isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const))))

@[expose] public def origin : carrier := ⟨(0, 0), by simp [carrier]⟩

-- For each integer use the rung, the bottom edge to its right, and the top edge to its right.
private def frame (n : ℕ) (i : Fin 3) (t : ℝ) : ℝ × ℝ :=
  ![((n : ℝ), t), (n + t, 0), (n + t, 1)] i
private lemma frame_cont (n : ℕ) (i : Fin 3) : Continuous (frame n i) := by
  fin_cases i
  · exact continuous_const.prodMk continuous_id
  · exact (continuous_const.add continuous_id).prodMk continuous_const
  · exact (continuous_const.add continuous_id).prodMk continuous_const
private lemma frame_mem (n : ℕ) (i : Fin 3) (t : I) : frame n i t ∈ carrier := by
  fin_cases i <;> simp [frame, carrier, t.2.1, t.2.2, add_nonneg (Nat.cast_nonneg _) t.2.1]

public def edge (n : ℕ) (i : Fin 3) : C(I, carrier) :=
  ⟨fun t ↦ ⟨frame n i t, frame_mem n i t⟩,
    ((frame_cont n i).comp continuous_subtype_val).subtype_mk _⟩

private lemma frame_bounds (n : ℕ) (i : Fin 3) (t : I) :
    n ≤ (edge n i t).val.1 ∧ (edge n i t).val.1 ≤ (n : ℝ) + 1 := by
  fin_cases i <;> simp [edge, frame, t.2.1, t.2.2]

private lemma onto (p : carrier) : ∃ n i t, edge n i t = p := by
  let x := p.val.1; let y := p.val.2
  have hx := p.2.1; have hy := p.2.2.1
  rcases p.2.2.2 with ⟨n, hn⟩ | hb | ht
  · exact ⟨n, 0, ⟨y, hy⟩, Subtype.ext (Prod.ext hn rfl)⟩
  all_goals
    let n := ⌊x⌋₊
    let t : I := ⟨x - n, sub_nonneg.mpr (Nat.floor_le hx), by
      have := Nat.lt_floor_add_one x; dsimp [n]; linarith⟩
    have he : (n : ℝ) + (t : ℝ) = x := add_sub_cancel _ _
  · exact ⟨n, 1, t, Subtype.ext (Prod.ext he hb.symm)⟩
  · exact ⟨n, 2, t, Subtype.ext (Prod.ext he ht.symm)⟩

/-- **The half-ladder has the weak topology of its locally finite interval edges.**
The disjoint family of closed unit edges maps onto the planar ladder by a quotient map.
Around any point only finitely many closed edges meet a suitable neighborhood. Thus
continuity out of this graph can be checked edge by edge even at the vertices.

Source: Derived for the graph constructed for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 5, p. 86. -/
public theorem edge_presentation :
    LocallyFinite (fun a : ℕ × Fin 3 ↦ range (edge a.1 a.2)) ∧
    IsQuotientMap (fun z : (ℕ × Fin 3) × I ↦ edge z.1.1 z.1.2 z.2) := by
  have lf : LocallyFinite (fun a : ℕ × Fin 3 ↦ range (edge a.1 a.2)) := by
    intro p; obtain ⟨N, hN⟩ := exists_nat_gt p.val.1
    let U : Set carrier := (fun q : carrier ↦ q.val.1) ⁻¹' Iio (N : ℝ)
    refine ⟨U, (isOpen_Iio.preimage continuous_subtype_val.fst).mem_nhds hN, ?_⟩
    apply ((finite_Iio N).prod (finite_univ : (univ : Set (Fin 3)).Finite)).subset
    rintro ⟨n, i⟩ ⟨_, ⟨t, rfl⟩, ht⟩
    exact ⟨by exact_mod_cast (frame_bounds n i t).1.trans_lt ht, trivial⟩
  let q (z : (ℕ × Fin 3) × I) := edge z.1.1 z.1.2 z.2
  have cont : Continuous q := continuous_prod_of_discrete_left.mpr fun a ↦ (edge a.1 a.2).continuous
  refine ⟨lf, IsClosedMap.isQuotientMap ?_ cont (fun p ↦ ?_)⟩
  · intro S hS
    let cell (a : ℕ × Fin 3) := edge a.1 a.2 '' ((fun t : I ↦ (a, t)) ⁻¹' S)
    have eq : q '' S = ⋃ a, cell a := by
      ext p; constructor
      · rintro ⟨⟨a, t⟩, ht, rfl⟩; exact mem_iUnion.mpr ⟨a, t, ht, rfl⟩
      · intro hp; obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.mp hp; exact ⟨(a, t), ht, rfl⟩
    rw [eq]; apply (lf.subset (fun _ ↦ image_subset_range ..)).isClosed_iUnion
    intro a; exact ((hS.preimage (continuous_const.prodMk continuous_id)).isCompact.image
      (edge a.1 a.2).continuous).isClosed
  · obtain ⟨n, i, t, ht⟩ := onto p; exact ⟨((n, i), t), ht⟩

private def axis (x : ℝ) (h : 0 ≤ x) (b : ℝ) (hb : b = 0 ∨ b = 1) : carrier :=
  ⟨(x, b), h, by rcases hb with rfl | rfl <;> simp, Or.inr hb⟩
private def alongRail (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hy : y = 0 ∨ y = 1) :
    Path (axis 0 le_rfl y hy) (axis x hx y hy) where
  toFun t := axis (t * x) (mul_nonneg t.2.1 hx) y hy
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.mul continuous_const).prodMk continuous_const
  source' := Subtype.ext (Prod.ext (zero_mul _) rfl)
  target' := Subtype.ext (Prod.ext (one_mul _) rfl)

public instance instPathConnected : PathConnectedSpace carrier := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have toRail (x y : ℝ) (hx : 0 ≤ x) (hy : y = 0 ∨ y = 1) : Joined origin (axis x hx y hy) := by
    have start : Joined origin (axis 0 le_rfl y hy) := by
      rcases hy with rfl | rfl
      · exact Joined.refl _
      · exact ⟨((PathConnectedSpace.somePath (0 : I) 1).map (edge 0 0).continuous).cast
          (Subtype.ext (Prod.ext Nat.cast_zero.symm rfl))
          (Subtype.ext (Prod.ext Nat.cast_zero.symm rfl))⟩
    exact start.trans ⟨alongRail x hx y hy⟩
  refine { nonempty := ⟨origin⟩, joined := fun x y ↦ ?_ }
  suffices ∀ p : carrier, Joined origin p from (this x).symm.trans (this y)
  intro p; obtain ⟨n, i, t, rfl⟩ := onto p
  fin_cases i
  · exact (toRail n 0 (Nat.cast_nonneg _) (Or.inl rfl)).trans
      ⟨(PathConnectedSpace.somePath (0 : I) t).map (edge n 0).continuous⟩
  · exact toRail _ 0 (add_nonneg (Nat.cast_nonneg n) t.2.1) (Or.inl rfl)
  · exact toRail _ 1 (add_nonneg (Nat.cast_nonneg n) t.2.1) (Or.inr rfl)

/- The right shift by a nonnegative integral number of squares. -/
@[expose] public def advance (k : ℕ) : C(carrier, carrier) where
  toFun p := ⟨(p.val.1 + k, p.val.2), add_nonneg p.2.1 (Nat.cast_nonneg _), p.2.2.1,
    p.2.2.2.imp (fun ⟨n, hn⟩ ↦ ⟨n + k, by rw [Nat.cast_add, hn]⟩) id⟩
  continuous_toFun := by fun_prop

/- The left shift, truncated at the initial rung rather than leaving the ladder. -/
@[expose] public def retreat (k : ℕ) : C(carrier, carrier) where
  toFun p := ⟨(max (p.val.1 - k) 0, p.val.2), le_max_right _ _, p.2.2.1,
    p.2.2.2.imp (fun ⟨n, hn⟩ ↦ ⟨n - k, by
      by_cases h : k ≤ n
      · rw [Nat.cast_sub h, ← hn, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
      · have h' : n ≤ k := Nat.le_of_not_ge h
        rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, ← hn,
          max_eq_right (sub_nonpos.mpr (by exact_mod_cast h'))]⟩) id⟩
  continuous_toFun := by fun_prop

@[simp] public theorem retreat_advance (k : ℕ) (p : carrier) : retreat k (advance k p) = p := by
  apply Subtype.ext; refine Prod.ext ?_ rfl
  change max (p.val.1 + k - k) 0 = p.val.1; rw [add_sub_cancel_right, max_eq_left p.2.1]

@[simp] public theorem retreat_origin (k : ℕ) : retreat k origin = origin := by
  apply Subtype.ext; refine Prod.ext ?_ rfl
  change max (0 - (k : ℝ)) 0 = 0; simp

public theorem retreat_add (m n : ℕ) : retreat (m + n) = (retreat m).comp (retreat n) := by
  ext1 p; apply Subtype.ext; refine Prod.ext ?_ rfl
  change max (p.val.1 - ↑(m + n)) 0 = max (max (p.val.1 - n) 0 - m) 0
  rw [Nat.cast_add]; have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  by_cases h : 0 ≤ p.val.1 - n
  · rw [max_eq_left h]; congr 1; ring
  · rw [max_eq_right (le_of_not_ge h), zero_sub, max_eq_right (neg_nonpos.mpr hm),
      max_eq_right (by linarith : p.val.1 - (m + n) ≤ 0)]

private lemma proper (f : C(carrier, carrier)) (k : ℕ) (bound : ∀ p, p.val.1 ≤ (f p).val.1 + k) :
    IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨f.continuous, fun K hK ↦ ?_⟩
  obtain ⟨M, hM⟩ := (hK.image continuous_subtype_val.fst).bddAbove
  let box : Set (ℝ × ℝ) := Icc (0 : ℝ) (M + k) ×ˢ Icc (0 : ℝ) 1
  have compact : IsCompact ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' box) :=
    closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
      (isCompact_Icc.prod isCompact_Icc)
  refine compact.of_isClosed_subset (hK.isClosed.preimage f.continuous) fun p hp ↦ ?_
  exact ⟨⟨p.2.1, (bound p).trans (add_le_add_left (hM ⟨f p, hp, rfl⟩) _)⟩, p.2.2.1⟩

/-- **The two proper half-ladder shifts compose strictly to the identity in one order.**
For every nonnegative integer $k$, right translation $(x,y)\mapsto(x+k,y)$ and truncated left
translation $(x,y)\mapsto(\max(x-k,0),y)$ are proper self-maps of the half-ladder. Right
translation followed by truncated left translation is the identity on all points.

Source: Derived here in the construction for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 5, p. 86, which asks for the one-sided inverse without properness. -/
public theorem proper_split (k : ℕ) : IsProperMap (advance k) ∧ IsProperMap (retreat k) ∧
    (retreat k).comp (advance k) = ContinuousMap.id _ := by
  refine ⟨proper _ 0 (fun p ↦ ?_), proper _ k (fun p ↦ ?_), ContinuousMap.ext (retreat_advance k)⟩
  · change p.val.1 ≤ p.val.1 + k + (0 : ℕ); simp
  · change p.val.1 ≤ max (p.val.1 - k) 0 + k; linarith [le_max_left (p.val.1 - k) 0]

@[simp] public theorem edge_rung (n : ℕ) (t : I) : (edge n 0 t).val = ((n : ℝ), (t : ℝ)) := by rfl
@[simp] public theorem edge_bottom (n : ℕ) (t : I) : (edge n 1 t).val = ((n : ℝ) + t, 0) := by rfl
@[simp] public theorem edge_top (n : ℕ) (t : I) : (edge n 2 t).val = ((n : ℝ) + t, 1) := by rfl

/-! ### The one-dimensional CW structure on the given planar subset -/

private def Cells : ℕ → Type
  | 0 => ℕ × Bool
  | 1 => ℕ × Fin 3
  | _ + 2 => Empty

private def vertex (v : ℕ × Bool) : ℝ × ℝ := (v.1, if v.2 then 1 else 0)
private def param (u : Fin 1 → ℝ) := (u 0 + 1) / 2
private def along (n : ℕ) (i : Fin 3) (z : ℝ × ℝ) : ℝ := if i = 0 then z.2 else z.1 - n
private lemma along_frame (n : ℕ) (i : Fin 3) (t : ℝ) : along n i (frame n i t) = t := by
  fin_cases i <;> simp [along, frame]

private def coords (a : ℕ × Fin 3) (u : Fin 1 → ℝ) : ℝ × ℝ := frame a.1 a.2 (param u)
private def inverse (a : ℕ × Fin 3) (z : ℝ × ℝ) : Fin 1 → ℝ := fun _ ↦ 2 * along a.1 a.2 z - 1
private lemma inv_coords (a) : LeftInverse (inverse a) (coords a) := by
  intro u; funext i; fin_cases i; change 2 * along _ _ (frame _ _ (param u)) - 1 = _
  rw [along_frame]; dsimp [param]; ring

private def restricted {D Y : Type*} (s : Set D) (f : D → Y) (g : Y → D) (h : LeftInverse g f) :
    PartialEquiv D Y where
  toFun := f
  invFun := g
  source := s
  target := f '' s
  map_source' z hz := ⟨z, hz, rfl⟩
  map_target' := by rintro _ ⟨z, hz, rfl⟩; simpa [h z] using hz
  left_inv' z _ := h z
  right_inv' := by rintro _ ⟨z, _, rfl⟩; rw [h]

private def chart : (d : ℕ) → Cells d → PartialEquiv (Fin d → ℝ) (ℝ × ℝ)
  | 0, v => restricted (ball 0 1) (fun _ ↦ vertex v) (fun _ ↦ 0) (fun _ ↦ Subsingleton.elim ..)
  | 1, a => restricted (ball 0 1) (coords a) (inverse a) (inv_coords a)
  | _ + 2, a => nomatch a

private lemma norm1 (u : Fin 1 → ℝ) : ‖u‖ = |u 0| := by
  have e : u = fun _ ↦ u 0 := funext fun i ↦ congrArg u (Subsingleton.elim i 0)
  calc ‖u‖ = ‖fun _ : Fin 1 ↦ u 0‖ := congrArg norm e
    _ = _ := pi_norm_const _
private lemma ball_param (u : Fin 1 → ℝ) (hu : u ∈ ball (0 : Fin 1 → ℝ) 1) : param u ∈ Ioo 0 1 := by
  obtain ⟨a, b⟩ := abs_lt.mp ((norm1 u) ▸ mem_ball_zero_iff.mp hu)
  dsimp [param]; constructor <;> linarith
private lemma closed_param (u : Fin 1 → ℝ) (hu : u ∈ closedBall (0 : Fin 1 → ℝ) 1) :
    param u ∈ Icc 0 1 := by
  obtain ⟨a, b⟩ := abs_le.mp ((norm1 u) ▸ mem_closedBall_zero_iff.mp hu)
  dsimp [param]; constructor <;> linarith
private lemma reaches (t : I) : ∃ u ∈ closedBall (0 : Fin 1 → ℝ) 1, param u = t := by
  refine ⟨fun _ ↦ 2 * t - 1, ?_, by dsimp [param]; ring⟩
  rw [mem_closedBall_zero_iff, norm1, abs_le]; constructor <;> linarith [t.2.1, t.2.2]

private def label (z : ℝ × ℝ) : Σ n, Cells n :=
  let n := ⌊z.1⌋₊
  if z.1 = n then
    if z.2 = 0 then ⟨0, n, false⟩ else if z.2 = 1 then ⟨0, n, true⟩ else ⟨1, n, 0⟩
  else if z.2 = 0 then ⟨1, n, 1⟩ else ⟨1, n, 2⟩

private lemma label_chart : ∀ (d) (a : Cells d) u, u ∈ ball (0 : Fin d → ℝ) 1 →
    label (chart d a u) = ⟨d, a⟩
  | 0, (n, b), _, _ => by cases b <;> simp [chart, restricted, vertex, label]
  | 1, (n, i), u, hu => by
    have ht := ball_param u hu
    have hf : ⌊(n : ℝ) + param u⌋₊ = n :=
      (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg n) ht.1.le)).mpr
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ne : (n : ℝ) + param u ≠ n := by linarith [ht.1]
    change label (frame n i (param u)) = _
    fin_cases i <;> simp [frame, label, hf, ht.1.ne', ht.2.ne, ne]
  | _ + 2, a, _, _ => nomatch a

private lemma close_edge (a : ℕ × Fin 3) : chart 1 a '' closedBall 0 1 =
    (Subtype.val : carrier → ℝ × ℝ) '' range (edge a.1 a.2) := by
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩; use edge a.1 a.2 ⟨param u, closed_param u hu⟩
    exact ⟨mem_range_self _, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; obtain ⟨u, hu, he⟩ := reaches t
    exact ⟨u, hu, congrArg (frame a.1 a.2) he⟩

private lemma attach (a : ℕ × Fin 3) : ∃ S : Finset (Cells 0),
    ∀ u ∈ sphere (0 : Fin 1 → ℝ) 1, ∃ v ∈ S, chart 1 a u = vertex v := by
  rcases a with ⟨n, i⟩
  let S : Finset (ℕ × Bool) := { (n, false), (n, true), (n+1, false), (n+1, true) }
  refine ⟨S, fun u hu ↦ ?_⟩
  have eh : |u 0| = 1 := (norm1 u).symm.trans (mem_sphere_zero_iff_norm.mp hu)
  have endpt : param u = 0 ∨ param u = 1 := by
    rcases (abs_eq zero_le_one).mp eh with h | h <;> simp [param, h]
  change ∃ v ∈ S, frame n i (param u) = vertex v
  rcases endpt with e | e <;> rw [e] <;> fin_cases i
  · exact ⟨(n, false), by simp [S], by simp [frame, vertex]⟩
  · exact ⟨(n, false), by simp [S], by simp [frame, vertex]⟩
  · exact ⟨(n, true), by simp [S], by simp [frame, vertex]⟩
  · exact ⟨(n, true), by simp [S], by simp [frame, vertex]⟩
  · exact ⟨(n+1, false), by simp [S], by simp [frame, vertex]⟩
  · exact ⟨(n+1, true), by simp [S], by simp [frame, vertex]⟩

@[instance_reducible] private def structureOn : CWComplex carrier where
  cell := Cells
  map := chart
  source_eq := by rintro (_ | _ | n) a <;> first | rfl | exact nomatch a
  continuousOn := by
    rintro (_ | _ | n) a
    · exact continuousOn_const
    · have hp : Continuous param := by unfold param; fun_prop
      exact ((frame_cont a.1 a.2).comp hp).continuousOn
    · exact nomatch a
  continuousOn_symm := by
    rintro (_ | _ | n) a
    · exact continuousOn_const
    · change ContinuousOn (inverse a) _
      apply Continuous.continuousOn; unfold inverse along
      split <;> fun_prop
    · exact nomatch a
  pairwiseDisjoint' := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro ⟨d, a⟩ _ ⟨k, b⟩ _ ⟨z, ⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩
    exact (label_chart d a u hu).symm.trans ((congrArg label (eu.trans ev.symm)).trans
      (label_chart k b v hv))
  mapsTo' := by
    rintro (_ | _ | n) a
    · refine ⟨fun _ ↦ ∅, fun u hu ↦ ?_⟩
      have e : u = 0 := Subsingleton.elim ..
      have hn := mem_sphere_zero_iff_norm.mp hu
      rw [e, norm_zero] at hn; exact (zero_ne_one hn).elim
    · obtain ⟨S, hS⟩ := attach a
      let T : (m : ℕ) → Finset (Cells m) | 0 => S | _+1 => ∅
      refine ⟨T, fun u hu ↦ ?_⟩; obtain ⟨v, hv, e⟩ := hS u hu
      exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨Nat.zero_lt_one, mem_iUnion.mpr ⟨v,
        mem_iUnion.mpr ⟨hv, 0, mem_closedBall_self zero_le_one, e.symm⟩⟩⟩⟩
    · exact nomatch a
  closed' S hS h := by
    apply (closed.isClosedEmbedding_subtypeVal.isClosed_iff_preimage_isClosed ?_).mpr
    · let inc := (Subtype.val : carrier → ℝ × ℝ)
      have cover : inc ⁻¹' S = ⋃ a : ℕ × Fin 3, (inc ⁻¹' S ∩ range (edge a.1 a.2)) := by
        ext z; constructor
        · intro hz; obtain ⟨n, i, t, e⟩ := onto z; exact mem_iUnion.mpr ⟨(n, i), hz, t, e⟩
        · intro hz; exact (mem_iUnion.mp hz).choose_spec.1
      rw [cover]; apply (edge_presentation.1.subset (fun _ ↦ inter_subset_right)).isClosed_iUnion
      intro a; have hc := h 1 a; rw [close_edge] at hc
      have eq : inc ⁻¹' (S ∩ inc '' range (edge a.1 a.2)) = inc ⁻¹' S ∩ range (edge a.1 a.2) :=
        (preimage_inter (f := inc)).trans (congrArg (fun T : Set carrier ↦ inc ⁻¹' S ∩ T)
          (Set.preimage_image_eq (range (edge a.1 a.2))
            (show Injective inc from Subtype.val_injective)))
      exact eq ▸ hc.preimage (show Continuous inc from continuous_subtype_val)
    · simpa using hS
  union' := by
    apply Subset.antisymm
    · refine iUnion_subset fun d ↦ iUnion_subset fun a ↦ ?_
      rcases d with _ | _ | n
      · rintro _ ⟨u, _, rfl⟩; rcases a with ⟨n, b⟩
        cases b <;> simp [chart, restricted, vertex, carrier]
      · change chart 1 a '' closedBall 0 1 ⊆ carrier
        rw [close_edge (a : ℕ × Fin 3)]; exact fun _ ⟨z, _, hz⟩ ↦ hz ▸ z.2
      · exact nomatch a
    · intro z hz; obtain ⟨n, i, t, e⟩ := onto ⟨z, hz⟩
      apply mem_iUnion.mpr; refine ⟨1, mem_iUnion.mpr ⟨(n, i), ?_⟩⟩; rw [close_edge]
      exact ⟨⟨z, hz⟩, ⟨t, e⟩, rfl⟩

@[instance_reducible] public def graph : CWComplex carrier := structureOn

/-- **The planar half-ladder is a classical one-dimensional CW complex.**
Its zero-cells are the two marked vertices at each nonnegative integer and its one-cells are the
vertical rung and the following bottom and top edges. There are no cells of higher
dimension. This structure uses the given subspace of the plane, not a new topology.

Source: Constructed here for the connected graph in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 5, p. 86. -/
public theorem graph_cells : letI := graph
    Nonempty (RelCWComplex.cell carrier 0 ≃ (ℕ × Bool)) ∧
    Nonempty (RelCWComplex.cell carrier 1 ≃ (ℕ × Fin 3)) ∧
    ∀ n, IsEmpty (RelCWComplex.cell carrier (n + 2)) := by
  exact ⟨⟨Equiv.refl _⟩, ⟨Equiv.refl _⟩, fun _ ↦ inferInstanceAs (IsEmpty Empty)⟩

end HalfLadder
end
