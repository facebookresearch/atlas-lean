/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AcyclicPresentation.Polygon
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic.FinCases

/-!
# A finite-sheeted cover of the two-polygon presentation space

Take the Cayley graph of the matrix generators, and fill every translated relator polygon.
Use flag triangles, colored by dimension: an old vertex, an edge midpoint, a face center.
Left translation acts freely even on the filled faces. The quotient has two directed edge
orbits and two polygon orbits; the two boundary words have different abelian and nonabelian data.
-/

@[expose] public noncomputable section

open Convexity Topology Set
open scoped Topology

namespace AcyclicPresentation.Polyhedron

structure Flag where
  face : Bool
  slot : Slot face
  tip : Bool

abbrev Name := Fin 3 × Sheet × Bool
abbrev Δ := StdSimplex ℝ (Fin 3)
abbrev Ambient := StdSimplex ℝ Name

def tag (f : Flag) : Fin 3 → Sheet × Bool :=
  ![(if f.tip then after f.face f.slot else corner f.face f.slot, false),
    (source f.face f.slot, (side f.face f.slot).1), (1, f.face)]

def node (s : Sheet) (f : Flag) (c : Fin 3) : Name := (c, s * (tag f c).1, (tag f c).2)

abbrev Total := {x : Ambient // ∃ (s : Sheet) (f : Flag), x ∈ range (StdSimplex.map (node s f))}

def chart (s : Sheet) (f : Flag) : C(Δ, Total) where
  toFun w := ⟨w.map (node s f), s, f, w, rfl⟩
  continuous_toFun := (StdSimplex.continuous_map ℝ _).subtype_mk _

def shift (g : Sheet) (n : Name) : Name := (n.1, g * n.2.1, n.2.2)

lemma shift_node (g s : Sheet) (f : Flag) (c : Fin 3) :
    shift g (node s f c) = node (g * s) f c := by simp [shift, node, mul_assoc]

instance action : MulAction Sheet Total where
  smul g x := ⟨x.val.map (shift g), by
    obtain ⟨s,f,w,h⟩ := x.property; rw [← h, StdSimplex.map_map]
    exact ⟨g * s, f, w, by simp [shift_node]⟩⟩
  one_smul x := Subtype.ext (by
    change x.val.map (shift 1) = _
    rw [show shift 1 = id by funext n; simp [shift]]; exact x.val.map_id)
  mul_smul g h x := Subtype.ext (by
    change x.val.map (shift (g*h)) = (x.val.map (shift h)).map (shift g)
    rw [StdSimplex.map_map]; congr 1; funext n; simp [shift, mul_assoc])

lemma smul_chart (g s : Sheet) (f : Flag) (w : Δ) : g • chart s f w = chart (g*s) f w := by
  apply Subtype.ext; change (w.map _).map _ = _; rw [StdSimplex.map_map]; simp [shift_node, chart]

instance continuousAction : ContinuousConstSMul Sheet Total where
  continuous_const_smul g := ((StdSimplex.continuous_map ℝ (shift g)).comp
    continuous_subtype_val).subtype_mk _

def firstFlag (e : Bool) (t : Bool) : Flag :=
  ⟨e, ⟨0, by cases e <;> decide⟩, t⟩

private lemma first_nodes (e : Bool) (t : Bool) : tag (firstFlag e t) 0 =
    (if t then step e else 1, false) ∧ tag (firstFlag e t) 1 = (1, e) := by
  cases e <;> cases t <;> decide +kernel

def vertex (s : Sheet) : Total := chart s (firstFlag false false) (.single 0)

lemma vertex_val (s : Sheet) : (vertex s).val = .single (0, s, false) := by
  change StdSimplex.map _ (.single _) = _
  rw [StdSimplex.map_single]; simp [node, (first_nodes false false).1]

private lemma chart_zero (s : Sheet) (f : Flag) : chart s f (.single 0) =
    vertex (s * (tag f 0).1) := by
  apply Subtype.ext; rw [vertex_val]; change StdSimplex.map _ (.single _) = _
  rw [StdSimplex.map_single]; rfl

private lemma step_joined (s : Sheet) (e : Bool) : Joined (vertex s) (vertex (s * step e)) := by
  let c := fun t => chart s (firstFlag e t)
  have h (t : Bool) := (PathConnectedSpace.joined (StdSimplex.single 0 : Δ) (.single 1)).map
    (c t).continuous
  have hm : c false (.single 1) = c true (.single 1) := by
    apply Subtype.ext; change (StdSimplex.single 1).map _ = (StdSimplex.single 1).map _
    rw [StdSimplex.map_single, StdSimplex.map_single]; simp [node, (first_nodes e _).2]
  have hf := h false; have ht := h true; rw [hm] at hf
  simpa [c, chart_zero, (first_nodes e _).1] using hf.trans ht.symm

private lemma equiv_vertex (g s : Sheet) : g • vertex s = vertex (g * s) := smul_chart ..

private lemma to_vertex (s : Sheet) : Joined (vertex 1) (vertex s) := by
  let S : Subgroup Sheet :=
    { carrier := {x | Joined (vertex 1) (vertex x)}
      one_mem' := Joined.refl _
      mul_mem' := fun {x y} hx hy => hx.trans (by
        have h := hy.map (continuous_const_smul (T := Total) x)
        simpa [equiv_vertex] using h)
      inv_mem' := fun {x} hx => by
        have h := hx.symm.map (continuous_const_smul (T := Total) x⁻¹)
        simpa [equiv_vertex] using h }
  obtain ⟨p,rfl⟩ := binary_onto s
  apply PresentedGroup.generated_by _ (S.comap binary) _ p
  intro e; change Joined _ (vertex (binary (gen e))); rw [binary_gen]
  simpa using step_joined 1 e

instance pathConnected : PathConnectedSpace Total where
  nonempty := ⟨vertex 1⟩
  joined a b := by
    have h (x : Total) : Joined (vertex 1) x := by
      obtain ⟨s,f,w,hw⟩ := x.2
      have e : chart s f w = x := Subtype.ext hw
      have h := (PathConnectedSpace.joined (.single 0 : Δ) w).map (chart s f).continuous
      rw [e, chart_zero] at h; exact (to_vertex _).trans h
    exact (h a).symm.trans (h b)

abbrev Space := Quotient (MulAction.orbitRel Sheet Total)
abbrev project : Total → Space := Quotient.mk _

private lemma named (s : Sheet) (f : Flag) (w : Δ) (n : Name)
    (h : (chart s f w).val.weights n ≠ 0) : n ∈ range (node s f) := by
  have hr : w.map (node s f) ∈ range (StdSimplex.map (R := ℝ) (node s f)) := ⟨w,rfl⟩
  exact not_not.mp fun hn => h ((StdSimplex.mem_range_map_iff (node s f) _).mp hr n hn)

private lemma star_disjoint (g : Sheet) (y : Total) (n : Name) (hy : y.val.weights n ≠ 0)
    (hg : (g • y).val.weights n ≠ 0) : g = 1 := by
  obtain ⟨s,f,w,hw⟩ := y.property
  have e : chart s f w = y := Subtype.ext hw
  rw [← e] at hy hg; rw [smul_chart] at hg
  obtain ⟨i,hi⟩ := named s f w n hy; obtain ⟨j,hj⟩ := named (g*s) f w n hg
  have hij : i = j := congrArg Prod.fst (hi.trans hj.symm); subst j
  have eq := congrArg (fun v : Name => v.2.1) (hj.trans hi.symm)
  change g * s * (tag f i).1 = s * (tag f i).1 at eq
  exact mul_right_cancel (b := s) ((mul_right_cancel eq).trans (one_mul s).symm)

/-- **A covering of the quotient for the freely reduced relators.** Fill the translated Cayley
polygons for the freely reduced words $a^5b^{-3}$ and $b^2a^{-1}b^{-1}a^{-1}$ in
$\mathrm{SL}_2(\mathbb F_5)$. Projection onto the quotient of this filled space by left
translation is a quotient covering with $\mathrm{SL}_2(\mathbb F_5)$ as its sheet group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the rotation obstruction. The
matrix covering for the freely reduced words is constructed here. -/
theorem covering : IsQuotientCoveringMap project Sheet where
  __ := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint x := by
    obtain ⟨n,hn⟩ := x.val.support_weights_nonempty
    let U : Set Total := {y | y.val.weights n ≠ 0}
    have ho : IsOpen U := isOpen_ne.preimage ((StdSimplex.continuous_weights_apply ℝ n).comp
      continuous_subtype_val)
    refine ⟨U, ho.mem_nhds (Finsupp.mem_support_iff.mp hn), ?_⟩
    rintro g ⟨_, ⟨y,hy,rfl⟩, hg⟩; exact star_disjoint g y n hy hg

abbrev root := project (vertex 1)

def monodromy : FundamentalGroup Space root →* Sheetᵐᵒᵖ :=
  covering.fundamentalGroupToMulOpposite ⟨vertex 1, rfl⟩

lemma project_vertex (s : Sheet) : project (vertex s) = root := by
  simpa [equiv_vertex] using covering.map_smul (e := vertex 1) s

def projectedLoop {s : Sheet} (p : Path (vertex 1) (vertex s)) : Path root root :=
  (p.map covering.continuous).cast rfl (project_vertex s).symm

/-- **Reading the sheet of a lifted loop in the polygon quotient.** Project a path from
sheet one at the old vertex to sheet $s$ at that vertex. The resulting loop has monodromy
$s$ in the opposite matrix group. This formula applies to each of the two marked generator
paths and to paths whose endpoints differ by the central sign.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the nonabelian loop
obstruction. Reading the matrix endpoint through the covering is derived here. -/
theorem read_loop {s : Sheet} (p : Path (vertex 1) (vertex s)) :
    monodromy (.of (.mk (projectedLoop p))) = MulOpposite.op s := by
  apply covering.fundamentalGroupToMulOpposite_apply_mk_eq (Γ := p.toContinuousMap)
  · rfl
  · exact p.source
  · simp [equiv_vertex]

lemma generator_path (e : Bool) : Nonempty (Path (vertex 1) (vertex (step e))) := by
  change Joined _ _; simpa using step_joined 1 e

/-- **Noncontractibility detected by the polygon covering.** The fundamental group of the
quotient of the filled Cayley polygons for $a^5b^{-3}$ and $b^2a^{-1}b^{-1}a^{-1}$ surjects
onto the opposite of $\mathrm{SL}_2(\mathbb F_5)$ by monodromy. In particular, this
topological quotient is not contractible.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the rotation obstruction. The
obstruction via monodromy of this matrix covering is derived here. -/
theorem noncontractible : Function.Surjective monodromy ∧ ¬ ContractibleSpace Space := by
  have hs := covering.fundamentalGroupToMulOpposite_surjective (⟨vertex 1,rfl⟩ : project ⁻¹' {root})
  refine ⟨hs, fun h => ?_⟩
  have := h
  have := hs.subsingleton
  have he : Subsingleton Sheet := MulOpposite.opEquiv.symm.surjective.subsingleton
  have hc : Nat.card Sheet = 1 := Nat.card_unique
  rw [card_sheet] at hc; omega

end AcyclicPresentation.Polyhedron
