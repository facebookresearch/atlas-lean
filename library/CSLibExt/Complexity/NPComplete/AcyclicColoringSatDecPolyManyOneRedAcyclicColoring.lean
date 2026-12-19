/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import MathlibExt.GraphTheory.AcyclicColoringSubquadratic

import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# SAT reduces to ACYCLIC COLORING

`satDec_polyManyOneRed_acyclicColoring`: a polynomial-time many-one reduction from SAT to
ACYCLIC COLORING.

SAT is first reduced to 3-COLOR by `Cslib.Complexity.Karp.reduceCol`. A graph on `n` vertices is
then sent to the graph on `n + 3n²` vertices that has, for every pair `u < v` of adjacent
vertices, three gadget vertices `n + 3(nv + u) + t` (`t < 3`), each joined to both `u` and `v`,
and no other edges; the bound is `K = 3`. If `u` and `v` had the same color in an acyclic
3-coloring, two of the three gadget vertices would share a color and close a two-colored
4-cycle. Conversely, a proper 3-coloring extends by giving each gadget vertex the third color;
then every gadget vertex has at most one neighbor in each two-colored subgraph, every edge has a
gadget endpoint, and so every two color classes induce a forest. The target instance is emitted
with bounded loops over unary counters.

Source:
T. F. Coleman and J.-Y. Cai, "The cyclic coloring problem and estimation of sparse Hessian
matrices", SIAM Journal on Algebraic and Discrete Methods 7(2) (1986), 221-235,
doi:10.1137/0607026, Theorem 3.1;
A. V. Kostochka, *Upper bounds of chromatic functions of graphs* (in Russian), doctoral thesis,
Novosibirsk (1978);
Shalu M. A. and C. Antony, "Hardness transitions and uniqueness of acyclic colouring", Discrete
Applied Mathematics 345 (2024), 77-98, doi:10.1016/j.dam.2023.11.030, Section 1.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicColoring

open GraphColoring (GraphColoringInstance Graph)
open MathlibExt.GraphTheory.AcyclicChromaticMaxDegreeErdosProblem797Wanted (IsAcyclicColoring)

/-- Well-formedness of an instance: well-formed for GRAPH COLORING (the edge list describes a
simple graph on `Fin n`), and `0 < K`. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2

/-- The graph has an acyclic coloring with `K` colors: a proper coloring by `Fin K` in which
every two color classes induce a forest. -/
def AcyclicColoringFeasible (i : GraphColoringInstance) : Prop :=
  ∃ f : Fin i.1 → Fin i.2.2, IsAcyclicColoring (Graph i) f

open Classical in
/-- ACYCLIC COLORING as a decision problem over bitstrings. -/
noncomputable def acyclicColoringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ AcyclicColoringFeasible i)
  | none => false

section Helpers

open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

/-! ### Two graph lemmas -/

private theorem isAcyclic_of_unique {W : Type*} (H : SimpleGraph W)
    (h : ∀ x y, H.Adj x y → (∀ z, H.Adj x z → z = y) ∨ (∀ z, H.Adj y z → z = x)) :
    H.IsAcyclic := by
  intro u p hp
  have two : ∀ w ∈ p.support, ∃ a b, a ≠ b ∧ H.Adj w a ∧ H.Adj w b := by
    intro w hw
    obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.mp (hp.ncard_neighborSet_toSubgraph_eq_two hw)
    have ha : a ∈ p.toSubgraph.neighborSet w := by rw [he]; simp
    have hb : b ∈ p.toSubgraph.neighborSet w := by rw [he]; simp
    exact ⟨a, b, hab, p.toSubgraph.adj_sub ha, p.toSubgraph.adj_sub hb⟩
  rcases h _ _ (p.adj_snd hp.not_nil) with hu | hs
  · obtain ⟨a, b, hab, ha, hb⟩ := two u p.start_mem_support
    exact hab ((hu a ha).trans (hu b hb).symm)
  · obtain ⟨a, b, hab, ha, hb⟩ := two _ (p.getVert_mem_support 1)
    exact hab ((hs a ha).trans (hs b hb).symm)

private theorem not_acyclic_square {W : Type*} {G : SimpleGraph W} {a b p q : W}
    (hab : a ≠ b) (hpq : p ≠ q) (hap : G.Adj a p) (hpb : G.Adj p b) (haq : G.Adj a q)
    (hqb : G.Adj q b) : ¬ G.IsAcyclic := by
  intro hG
  have h1 : (SimpleGraph.Walk.cons hap (SimpleGraph.Walk.cons hpb .nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, hab, G.ne_of_adj hap, G.ne_of_adj hpb]
  have h2 : (SimpleGraph.Walk.cons haq (SimpleGraph.Walk.cons hqb .nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, hab, G.ne_of_adj haq, G.ne_of_adj hqb]
  have h := congrArg (fun r : G.Path a b => r.1.getVert 1)
    ((hG.subsingleton_path a b).elim ⟨_, h1⟩ ⟨_, h2⟩)
  exact hpq (by simpa using h)

/-! ### The gadget graph -/

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Bool := decide ((u, v) ∈ es ∨ (v, u) ∈ es)

private def gv (n u v t : ℕ) : ℕ := n + 3 * (n * v + u) + t

private def gad (n u v : ℕ) : List (ℕ × ℕ) :=
  [(u, gv n u v 0), (v, gv n u v 0), (u, gv n u v 1), (v, gv n u v 1), (u, gv n u v 2),
    (v, gv n u v 2)]

private def gadRow (n v : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range v).filter fun u => adj es u v).flatMap fun u => gad n u v

private def edgesT (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => gadRow n v es

private abbrev target (n : ℕ) (es : List (ℕ × ℕ)) : GraphColoringInstance :=
  (n + 3 * (n * n), edgesT n es, 3)

private theorem gv_sub_div (n u v t : ℕ) (ht : t < 3) : (gv n u v t - n) / 3 = n * v + u := by
  unfold gv
  omega

private theorem mod_eq (n u v : ℕ) (hu : u < n) : (n * v + u) % n = u := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

private theorem div_eq (n u v : ℕ) (hu : u < n) : (n * v + u) / n = v := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hu, Nat.zero_add]

private theorem gv_inj {n u v t u' v' t' : ℕ} (hu : u < n) (hu' : u' < n) (ht : t < 3)
    (ht' : t' < 3) (h : gv n u v t = gv n u' v' t') : u = u' ∧ v = v' ∧ t = t' := by
  have h1 : n * v + u = n * v' + u' := by
    rw [← gv_sub_div n u v t ht, ← gv_sub_div n u' v' t' ht', h]
  have hu2 : u = u' := by rw [← mod_eq n u v hu, ← mod_eq n u' v' hu', h1]
  have hv2 : v = v' := by rw [← div_eq n u v hu, ← div_eq n u' v' hu', h1]
  subst hu2 hv2
  refine ⟨rfl, rfl, ?_⟩
  unfold gv at h
  omega

private theorem gv_lt {n u v t : ℕ} (hu : u < n) (hv : v < n) (ht : t < 3) :
    gv n u v t < n + 3 * (n * n) := by
  have h : n * (v + 1) ≤ n * n := Nat.mul_le_mul_left n hv
  rw [Nat.mul_succ] at h
  unfold gv
  omega

private theorem gv_ge (n u v t : ℕ) : n ≤ gv n u v t := by
  unfold gv
  omega

private theorem mem_gad (n u v a b : ℕ) :
    (a, b) ∈ gad n u v ↔ ∃ t, t < 3 ∧ b = gv n u v t ∧ (a = u ∨ a = v) := by
  simp only [gad, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨0, by omega, rfl, Or.inl rfl⟩, ⟨0, by omega, rfl, Or.inr rfl⟩,
      ⟨1, by omega, rfl, Or.inl rfl⟩, ⟨1, by omega, rfl, Or.inr rfl⟩,
      ⟨2, by omega, rfl, Or.inl rfl⟩, ⟨2, by omega, rfl, Or.inr rfl⟩]
  · rintro ⟨t, ht, rfl, rfl | rfl⟩ <;>
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> simp

private theorem mem_gadRow (n v a b : ℕ) (es : List (ℕ × ℕ)) :
    (a, b) ∈ gadRow n v es ↔
      ∃ u t, u < v ∧ adj es u v = true ∧ t < 3 ∧ b = gv n u v t ∧ (a = u ∨ a = v) := by
  simp only [gadRow, List.mem_flatMap, List.mem_filter, List.mem_range, mem_gad]
  constructor
  · rintro ⟨u, ⟨hu, hadj⟩, t, ht, hb, ha⟩
    exact ⟨u, t, hu, hadj, ht, hb, ha⟩
  · rintro ⟨u, t, hu, hadj, ht, hb, ha⟩
    exact ⟨u, ⟨hu, hadj⟩, t, ht, hb, ha⟩

private theorem mem_edgesT (n a b : ℕ) (es : List (ℕ × ℕ)) :
    (a, b) ∈ edgesT n es ↔ ∃ v u t, v < n ∧ u < v ∧ adj es u v = true ∧ t < 3 ∧
      b = gv n u v t ∧ (a = u ∨ a = v) := by
  simp only [edgesT, List.mem_flatMap, List.mem_range, mem_gadRow]
  constructor
  · rintro ⟨v, hv, u, t, hu, hadj, ht, hb, ha⟩
    exact ⟨v, u, t, hv, hu, hadj, ht, hb, ha⟩
  · rintro ⟨v, u, t, hv, hu, hadj, ht, hb, ha⟩
    exact ⟨v, hv, u, t, hu, hadj, ht, hb, ha⟩

private theorem nodup_gad (n u v : ℕ) (huv : u < v) : (gad n u v).Nodup := by
  simp [gad, gv, List.nodup_cons, huv.ne, huv.ne']

private theorem nodup_edgesT (n : ℕ) (es : List (ℕ × ℕ)) : (edgesT n es).Nodup := by
  apply List.nodup_flatMap.2
  refine ⟨fun v hv => ?_, List.nodup_range.pairwise_of_forall_ne fun v hv v' hv' hne => ?_⟩
  · have hv := List.mem_range.1 hv
    apply List.nodup_flatMap.2
    refine ⟨fun u hu => nodup_gad n u v (List.mem_range.1 (List.mem_filter.1 hu).1),
      (List.nodup_range.filter _).pairwise_of_forall_ne fun u hu u' hu' hne => ?_⟩
    have hu := List.mem_range.1 (List.mem_filter.1 hu).1
    have hu' := List.mem_range.1 (List.mem_filter.1 hu').1
    apply List.disjoint_left.2
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨t, ht, hb, -⟩ := (mem_gad n u v a b).1 h1
    obtain ⟨t', ht', hb', -⟩ := (mem_gad n u' v a b).1 h2
    exact hne (gv_inj (by omega) (by omega) ht ht' (hb.symm.trans hb')).1
  · have hv := List.mem_range.1 hv
    have hv' := List.mem_range.1 hv'
    apply List.disjoint_left.2
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨u, t, hu, -, ht, hb, -⟩ := (mem_gadRow n v a b es).1 h1
    obtain ⟨u', t', hu', -, ht', hb', -⟩ := (mem_gadRow n v' a b es).1 h2
    exact hne (gv_inj (by omega) (by omega) ht ht' (hb.symm.trans hb')).2.1

private theorem wellFormed_target (n : ℕ) (es : List (ℕ × ℕ)) : WellFormed (target n es) := by
  refine ⟨⟨nodup_edgesT n es, ?_⟩, Nat.zero_lt_succ 2⟩
  rintro ⟨a, b⟩ h
  obtain ⟨v, u, t, hv, hu, -, ht, rfl, ha⟩ := (mem_edgesT n a _ es).1 h
  have hlt := gv_lt (u := u) (by omega) hv ht
  have hge := gv_ge n u v t
  refine ⟨by change a < n + 3 * (n * n); omega, hlt, by change a ≠ gv n u v t; omega,
    fun h' => ?_⟩
  obtain ⟨v', u', t', hv', hu', -, -, -, ha'⟩ := (mem_edgesT n _ a es).1 h'
  change gv n u v t = u' ∨ gv n u v t = v' at ha'
  omega

/-! ### Correctness of the gadget graph -/

section Correct

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem adjT (x y : Fin (n + 3 * (n * n))) :
    (Graph (target n es)).Adj x y ↔
      x ≠ y ∧ ((x.1, y.1) ∈ edgesT n es ∨ (y.1, x.1) ∈ edgesT n es) := by
  simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj]

private theorem adj_cases {x y : Fin (n + 3 * (n * n))} (h : (Graph (target n es)).Adj x y) :
    ∃ u v t, u < v ∧ v < n ∧ adj es u v = true ∧ t < 3 ∧
      ((y.1 = gv n u v t ∧ (x.1 = u ∨ x.1 = v)) ∨ (x.1 = gv n u v t ∧ (y.1 = u ∨ y.1 = v))) := by
  obtain ⟨-, h | h⟩ := (adjT x y).1 h
  · obtain ⟨v, u, t, hv, hu, hadj, ht, hb, ha⟩ := (mem_edgesT n _ _ es).1 h
    exact ⟨u, v, t, hu, hv, hadj, ht, Or.inl ⟨hb, ha⟩⟩
  · obtain ⟨v, u, t, hv, hu, hadj, ht, hb, ha⟩ := (mem_edgesT n _ _ es).1 h
    exact ⟨u, v, t, hu, hv, hadj, ht, Or.inr ⟨hb, ha⟩⟩

private theorem nbr_gadget {x y : Fin (n + 3 * (n * n))} (h : (Graph (target n es)).Adj x y)
    {u v t : ℕ} (huv : u < v) (hv : v < n) (ht : t < 3) (hy : y.1 = gv n u v t) :
    x.1 = u ∨ x.1 = v := by
  obtain ⟨-, h | h⟩ := (adjT x y).1 h
  · obtain ⟨v', u', t', hv', hu', -, ht', hb, ha⟩ := (mem_edgesT n _ _ es).1 h
    rw [hy] at hb
    obtain ⟨rfl, rfl, -⟩ := gv_inj (by omega) (by omega) ht ht' hb
    exact ha
  · obtain ⟨v', u', t', hv', hu', -, -, -, ha⟩ := (mem_edgesT n _ _ es).1 h
    have := gv_ge n u v t
    omega

private def third (a b : Fin 3) : Fin 3 := if a = b then a + 1 else -(a + b)

private theorem third_ne : ∀ a b : Fin 3, third a b ≠ a ∧ third a b ≠ b := by decide

private theorem third_pig : ∀ a b i j : Fin 3, a ≠ b → (a = i ∨ a = j) → (b = i ∨ b = j) →
    (third a b = i ∨ third a b = j) → False := by decide

private theorem pig3 : ∀ c x y z : Fin 3, x ≠ c → y ≠ c → z ≠ c → x = y ∨ x = z ∨ y = z := by
  decide

private def gcol (n : ℕ) (c : ℕ → Fin 3) (x : ℕ) : Fin 3 :=
  if x < n then c x else third (c ((x - n) / 3 % n)) (c ((x - n) / 3 / n))

private theorem gcol_lt (c : ℕ → Fin 3) {x : ℕ} (hx : x < n) : gcol n c x = c x := by
  simp only [gcol, hx, ↓reduceIte]

private theorem gcol_gv (c : ℕ → Fin 3) {u v t : ℕ} (hu : u < n) (ht : t < 3) :
    gcol n c (gv n u v t) = third (c u) (c v) := by
  have hge := gv_ge n u v t
  have hn : ¬ gv n u v t < n := by omega
  simp only [gcol, hn, ↓reduceIte]
  rw [gv_sub_div n u v t ht, mod_eq n u v hu, div_eq n u v hu]

private theorem gcol_acyclic (c : ℕ → Fin 3)
    (hc : ∀ u v, u < v → v < n → adj es u v = true → c u ≠ c v) :
    IsAcyclicColoring (Graph (target n es))
      (fun x : Fin (n + 3 * (n * n)) => gcol n c x.1) := by
  refine ⟨fun x y h => ?_, fun i j => ?_⟩
  · obtain ⟨u, v, t, huv, hv, hadj, ht, h | h⟩ := adj_cases h
    · change gcol n c x.1 ≠ gcol n c y.1
      rw [h.1, gcol_gv c (by omega) ht]
      rcases h.2 with hx | hx <;> rw [hx, gcol_lt c (by omega)]
      · exact (third_ne _ _).1.symm
      · exact (third_ne _ _).2.symm
    · change gcol n c x.1 ≠ gcol n c y.1
      rw [h.1, gcol_gv c (by omega) ht]
      rcases h.2 with hy | hy <;> rw [hy, gcol_lt c (by omega)]
      · exact (third_ne _ _).1
      · exact (third_ne _ _).2
  · have uniq : ∀ (w x z : Fin (n + 3 * (n * n))) (u v t : ℕ), u < v → v < n →
        adj es u v = true → t < 3 → w.1 = gv n u v t → (Graph (target n es)).Adj w x →
        (Graph (target n es)).Adj w z → (gcol n c x.1 = i ∨ gcol n c x.1 = j) →
        (gcol n c z.1 = i ∨ gcol n c z.1 = j) → (gcol n c w.1 = i ∨ gcol n c w.1 = j) →
        z = x := by
      intro w x z u v t huv hv hadj ht hw hx hz hxS hzS hwS
      have hx' := nbr_gadget hx.symm huv hv ht hw
      have hz' := nbr_gadget hz.symm huv hv ht hw
      rw [hw, gcol_gv c (by omega) ht] at hwS
      have hne := hc u v huv hv hadj
      apply Fin.ext
      rcases hx' with hx' | hx' <;> rcases hz' with hz' | hz'
      · omega
      · exfalso
        rw [hx', gcol_lt c (by omega)] at hxS
        rw [hz', gcol_lt c hv] at hzS
        exact third_pig _ _ _ _ hne hxS hzS hwS
      · exfalso
        rw [hz', gcol_lt c (by omega)] at hzS
        rw [hx', gcol_lt c hv] at hxS
        exact third_pig _ _ _ _ hne hzS hxS hwS
      · omega
    apply isAcyclic_of_unique
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    change (Graph (target n es)).Adj x y at hxy
    obtain ⟨u, v, t, huv, hv, hadj, ht, h | h⟩ := adj_cases hxy
    · right
      rintro ⟨z, hz⟩ hyz
      change (Graph (target n es)).Adj y z at hyz
      exact Subtype.ext (uniq y x z u v t huv hv hadj ht h.1 hxy.symm hyz hx hz hy)
    · left
      rintro ⟨z, hz⟩ hxz
      change (Graph (target n es)).Adj x z at hxz
      exact Subtype.ext (uniq x y z u v t huv hv hadj ht h.1 hxy hxz hy hz hx)

private theorem forced (f : Fin (n + 3 * (n * n)) → Fin 3)
    (hf : IsAcyclicColoring (Graph (target n es)) f) {a b : ℕ} (hab : a < b) (hb : b < n)
    (hadj : adj es a b = true) :
    f ⟨a, by omega⟩ ≠ f ⟨b, by omega⟩ := by
  intro heq
  have ha : a < n + 3 * (n * n) := by omega
  have hb' : b < n + 3 * (n * n) := by omega
  have hg : ∀ t, t < 3 → gv n a b t < n + 3 * (n * n) := fun t ht => gv_lt (by omega) hb ht
  have hge : ∀ t, n ≤ gv n a b t := fun t => gv_ge n a b t
  have hag : ∀ t (ht : t < 3), (Graph (target n es)).Adj ⟨a, ha⟩ ⟨gv n a b t, hg t ht⟩ := by
    intro t ht
    refine (adjT (es := es) ⟨a, ha⟩ ⟨gv n a b t, hg t ht⟩).2 ⟨fun e => ?_,
      Or.inl ((mem_edgesT n _ _ es).2 ⟨b, a, t, hb, hab, hadj, ht, rfl, Or.inl rfl⟩)⟩
    have h1 := hge t
    have h2 := congrArg Fin.val e
    simp only at h2
    omega
  have hbg : ∀ t (ht : t < 3), (Graph (target n es)).Adj ⟨gv n a b t, hg t ht⟩ ⟨b, hb'⟩ := by
    intro t ht
    refine (adjT (es := es) ⟨gv n a b t, hg t ht⟩ ⟨b, hb'⟩).2 ⟨fun e => ?_,
      Or.inr ((mem_edgesT n _ _ es).2 ⟨b, a, t, hb, hab, hadj, ht, rfl, Or.inr rfl⟩)⟩
    have h1 := hge t
    have h2 := congrArg Fin.val e
    simp only at h2
    omega
  have two : ∀ s t (hs : s < 3) (ht : t < 3), s ≠ t →
      f ⟨gv n a b s, hg s hs⟩ = f ⟨gv n a b t, hg t ht⟩ → False := by
    intro s t hs ht hst hc
    let S : Set (Fin (n + 3 * (n * n))) :=
      {w | f w = f ⟨a, ha⟩ ∨ f w = f ⟨gv n a b s, hg s hs⟩}
    refine not_acyclic_square (G := (Graph (target n es)).induce S)
      (a := ⟨⟨a, ha⟩, Or.inl rfl⟩) (b := ⟨⟨b, hb'⟩, Or.inl heq.symm⟩)
      (p := ⟨⟨gv n a b s, hg s hs⟩, Or.inr rfl⟩) (q := ⟨⟨gv n a b t, hg t ht⟩, Or.inr hc.symm⟩)
      ?_ ?_ (hag s hs) (hbg s hs) (hag t ht) (hbg t ht) (hf.2 _ _)
    · intro h
      have := congrArg (fun w : S => w.1.1) h
      simp only at this
      omega
    · intro h
      have := congrArg (fun w : S => w.1.1) h
      simp only at this
      exact hst (gv_inj (by omega) (by omega) hs ht this).2.2
  have h0 := hf.1 _ _ (hag 0 (by omega))
  have h1 := hf.1 _ _ (hag 1 (by omega))
  have h2 := hf.1 _ _ (hag 2 (by omega))
  rcases pig3 _ _ _ _ (Ne.symm h0) (Ne.symm h1) (Ne.symm h2) with h | h | h
  · exact two 0 1 (by omega) (by omega) (by omega) h
  · exact two 0 2 (by omega) (by omega) (by omega) h
  · exact two 1 2 (by omega) (by omega) (by omega) h

private theorem target_feasible :
    AcyclicColoringFeasible (target n es) ↔ (edgeGraph n es).Colorable 3 := by
  constructor
  · rintro ⟨f, hf⟩
    have hx : ∀ x : Fin n, x.1 < n + 3 * (n * n) := fun x => by have := x.isLt; omega
    refine ⟨SimpleGraph.Coloring.mk (fun x => f ⟨x.1, hx x⟩) fun {u v} h => ?_⟩
    simp only [edgeGraph, SimpleGraph.fromRel_adj] at h
    obtain ⟨hne, h⟩ := h
    have hne' : (u : ℕ) ≠ v := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne hne' with hl | hl
    · exact forced f hf hl v.isLt (by simp [adj, h])
    · exact (forced f hf hl u.isLt (by simp [adj, h.symm])).symm
  · rintro ⟨c⟩
    let c' : ℕ → Fin 3 := fun i => if h : i < n then c ⟨i, h⟩ else 0
    refine ⟨_, gcol_acyclic c' fun u v huv hv hadj => ?_⟩
    simp only [c', hv, show u < n by omega, ↓reduceDIte]
    apply c.valid
    simp only [adj, decide_eq_true_eq] at hadj
    simp only [edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun e => ?_, hadj⟩
    have := congrArg Fin.val e
    simp only at this
    omega

end Correct

private theorem dec_target (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    acyclicColoringDec (bitEncode (target n es)) = col3Dec (encodeE n es) := by
  classical
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb]
  simp only [acyclicColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (wellFormed_target n es)]
  exact target_feasible

/-! ### Polynomial-time loops -/


private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

/-! ### Reading the unary graph format -/

-- Reframe the unary graph as a count followed by a list of pairs of unary words.
private def readBit : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def readGraph := scan readBit (fun _ => [])

private def rawPair (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

private def rawEdges (es : List (ℕ × ℕ)) : Bits := ((es.map rawPair).map delimit).flatten

private theorem readSecond (v : ℕ) (r : Bits) :
    readGraph (some true) (List.replicate v true ++ false :: r) =
      delimit (unary v) ++ readGraph (some false) r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    unfold readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem readPair (u v : ℕ) (r : Bits) :
    readGraph (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) =
      delimit (rawPair (u, v)) ++ readGraph (some false) r := by
  induction u with
  | zero => exact congrArg (fun l => true :: false :: l) (readSecond v r)
  | succ u ih =>
    unfold readGraph rawPair unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem read_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph none (encodeE n es) = delimit (unary n) ++ rawEdges es := by
  induction n with
  | zero =>
    suffices h : readGraph (some false) (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        rawEdges es from congrArg (false :: ·) h
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [readPair, ih]
      rfl
  | succ n ih =>
    unfold encodeE readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

/-! ### Emitting the target instance -/

private def equalSize (x y : Bits) : Bool :=
  decide (x.length ≤ y.length) && decide (y.length ≤ x.length)

private theorem polyEqualSize {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => equalSize (a s) (b s)) :=
  IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
    ((polyPair ha hb).comp polyLengthLe)

private def sameEdge (c b : Bits) : Bool :=
  (equalSize (firstFrame c) (firstFrame b) && equalSize (afterFrame c) (afterFrame b)) ||
  (equalSize (firstFrame c) (afterFrame b) && equalSize (afterFrame c) (firstFrame b))

private theorem polySameEdge :
    IsPolyTime (fun s => sameEdge (firstFrame s) (afterFrame s)) := by
  have hu := polyFirstFrame.comp polyFirstFrame
  have hv := polyFirstFrame.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyEqualSize hu ha) (polyEqualSize hv hb))
    (IsPolyTime.combine Bool.and (polyEqualSize hu hb) (polyEqualSize hv ha))

private theorem hasEdge (u v : ℕ) (es : List (ℕ × ℕ)) :
    anyF sameEdge (rawPair (u, v)) (rawEdges es) = adj es u v := by
  rw [Bool.eq_iff_iff, adj, decide_eq_true_iff]
  simp only [anyF, rawEdges, undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨b, ⟨⟨i, j⟩, he, rfl⟩, h⟩
    simp only [sameEdge, rawPair, firstFrame_delimit, afterFrame_delimit, equalSize, unary,
      List.length_replicate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · left
      rwa [show u = i by omega, show v = j by omega]
    · right
      rwa [show v = i by omega, show u = j by omega]
  · rintro (h | h)
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, equalSize]⟩
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, rawPair, equalSize]⟩


private theorem encode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem length_unary (i : ℕ) : (unary i).length = i := List.length_replicate

-- Repeat the first frame of the context once per loop index.
private def rep (t : Bits) : Bits := firstFrame (afterFrame t)

private theorem polyRep : IsPolyTime rep := polyAfterFrame.comp polyFirstFrame

private theorem length_collect_rep (m : ℕ) (a y : Bits) :
    (collect rep m (delimit a ++ y)).length = m * a.length := by
  unfold collect
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.succ_mul]
    simp [rep, firstFrame_delimit, afterFrame_delimit]

private def pr (x y : Bits) : Bits := delimit (delimit (bitEncode x.length) ++ bitEncode y.length)

private theorem polyPr {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => pr (x s) (y s)) :=
  (polyPack (hx.comp polyNumber) (hy.comp polyNumber)).comp polyDelimit

-- With `u`, `v`, `m` unary, `blk` has length `m * v + u` and `bas` has length `m + 3(mv + u)`.
private def blk (u v m : Bits) : Bits := collect rep v.length (delimit m ++ []) ++ u

private def bas (u v m : Bits) : Bits := m ++ (blk u v m ++ (blk u v m ++ blk u v m))

private def gadOut (u v m : Bits) : Bits :=
  pr u (bas u v m) ++ (pr v (bas u v m) ++ (pr u (bas u v m ++ [false]) ++
    (pr v (bas u v m ++ [false]) ++ (pr u (bas u v m ++ [false, false]) ++
      pr v (bas u v m ++ [false, false])))))

private theorem polyGadOut {u v m : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (hm : IsPolyTime m) : IsPolyTime (fun s => gadOut (u s) (v s) (m s)) := by
  have hc : IsPolyTime (fun s => collect rep (v s).length (delimit (m s) ++ [])) := by
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hv (polyPack hm (polyConst []))).comp (polyCollect polyRep)
  have hk : IsPolyTime (fun s => blk (u s) (v s) (m s)) := polyAppend hc hu
  have hb : IsPolyTime (fun s => bas (u s) (v s) (m s)) :=
    polyAppend hm (polyAppend hk (polyAppend hk hk))
  have hb1 := polyAppend hb (polyConst [false])
  have hb2 := polyAppend hb (polyConst [false, false])
  exact polyAppend (polyPr hu hb) (polyAppend (polyPr hv hb) (polyAppend (polyPr hu hb1)
    (polyAppend (polyPr hv hb1) (polyAppend (polyPr hu hb2) (polyPr hv hb2)))))

private theorem gadOut_eq (n u v : ℕ) :
    gadOut (unary u) (unary v) (unary n) = bitEncode (gad n u v) := by
  have hb : (bas (unary u) (unary v) (unary n)).length = gv n u v 0 := by
    simp only [bas, blk, List.length_append, length_collect_rep, length_unary, gv]
    rw [Nat.mul_comm v n]
    omega
  have h1 : (bas (unary u) (unary v) (unary n) ++ [false]).length = gv n u v 1 := by
    rw [List.length_append, hb]
    rfl
  have h2 : (bas (unary u) (unary v) (unary n) ++ [false, false]).length = gv n u v 2 := by
    rw [List.length_append, hb]
    rfl
  simp only [gadOut, pr, hb, h1, h2, length_unary]
  change _ = (((gad n u v).map bitEncode).map delimit).flatten
  simp only [gad, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  rfl

-- The context is `u`, `v`, `n` (all unary) and the raw edges.
private def emit (s : Bits) : Bits :=
  if anyF sameEdge (delimit (firstFrame s) ++ firstFrame (afterFrame s))
      (afterFrame (afterFrame (afterFrame s))) then
    gadOut (firstFrame s) (firstFrame (afterFrame s)) (firstFrame (afterFrame (afterFrame s)))
  else []

private def row (s : Bits) := collect emit (firstFrame s).length s

private theorem emit_eq (u v n : ℕ) (es : List (ℕ × ℕ)) :
    emit (delimit (unary u) ++ (delimit (unary v) ++ (delimit (unary n) ++ rawEdges es))) =
      if adj es u v then bitEncode (gad n u v) else [] := by
  have h := hasEdge u v es
  unfold rawPair at h
  simp only [emit, firstFrame_delimit, afterFrame_delimit, h, gadOut_eq]

private theorem row_eq (v n : ℕ) (es : List (ℕ × ℕ)) :
    row (delimit (unary v) ++ (delimit (unary n) ++ rawEdges es)) = bitEncode (gadRow n v es) := by
  rw [row, firstFrame_delimit, length_unary, collect, gadRow]
  generalize List.range v = us
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatMap_cons, emit_eq, ih, List.filter_cons]
    by_cases h : adj es u v = true
    · simp only [h, ↓reduceIte, List.flatMap_cons, encode_append]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.nil_append]

private def convertGraph (s : Bits) : Bits :=
  delimit (bitEncode (firstFrame s ++ (collect rep (firstFrame s).length s ++
      (collect rep (firstFrame s).length s ++ collect rep (firstFrame s).length s))).length) ++
    (delimit (collect row (firstFrame s).length s) ++ bitEncode (3 : ℕ))

private theorem polyConvert : IsPolyTime convertGraph := by
  have hu := polyFirstFrame
  have hv := polyAfterFrame.comp polyFirstFrame
  have hm := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have he : IsPolyTime emit :=
    polyIte (polyAnyF polySameEdge (polyPack hu hv)
      ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))
      (polyGadOut hu hv hm) (polyConst [])
  have hr : IsPolyTime row := by
    unfold row
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hu polyId).comp (polyCollect he)
  have hM : IsPolyTime fun s => collect rep (firstFrame s).length s := by
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hu polyId).comp (polyCollect polyRep)
  have hR : IsPolyTime fun s => collect row (firstFrame s).length s := by
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hu polyId).comp (polyCollect hr)
  exact polyPack ((polyAppend hu (polyAppend hM (polyAppend hM hM))).comp polyNumber)
    (polyPack hR (polyConst _))

private theorem convert_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (delimit (unary n) ++ rawEdges es) = bitEncode (target n es) := by
  have h : collect row n (delimit (unary n) ++ rawEdges es) = bitEncode (edgesT n es) := by
    unfold collect edgesT
    generalize List.range n = vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons, row_eq, ih, List.flatMap_cons]
      exact (encode_append _ _).symm
  have hl : (unary n ++ (collect rep n (delimit (unary n) ++ rawEdges es) ++
      (collect rep n (delimit (unary n) ++ rawEdges es) ++
        collect rep n (delimit (unary n) ++ rawEdges es)))).length = n + 3 * (n * n) := by
    simp only [List.length_append, length_collect_rep, length_unary]
    omega
  rw [convertGraph, firstFrame_delimit, length_unary, h, hl]
  rfl

/-! ### The reduction -/

private def reduce (x : Bits) : Bits := convertGraph (readGraph none (reduceCol x))

private theorem polyReduce : IsPolyTime reduce :=
  isPolyTime_reduceCol.comp ((polyScan readBit (fun _ => []) none).comp polyConvert)

private theorem reduce_encodeE (x : Bits) (n : ℕ) (es : List (ℕ × ℕ))
    (h : reduceCol x = encodeE n es) : reduce x = bitEncode (target n es) := by
  rw [reduce, h, read_encodeE, convert_eq]

private theorem reduce_correct (x : Bits) :
    Cslib.CookLevin.satDec x = acyclicColoringDec (reduce x) := by
  rw [satDec_eq_col3Dec_reduceCol]
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    have hx : reduceCol x = encodeE (colSt φ).next (colSt φ).em.reverse := by
      simp only [reduceCol, hd, toCol]
    rw [reduce_encodeE x _ _ hx, hx]
    refine (dec_target _ _ fun e he => ?_).symm
    have h := (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
    exact ⟨h.1, h.2.1⟩
  | none =>
    have hx : reduceCol x = encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by
      simp only [reduceCol, hd, noCol]
    rw [reduce_encodeE x _ _ hx, hx]
    exact (dec_target _ _ (by decide)).symm

end Helpers

/-- **SAT reduces to ACYCLIC COLORING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Coleman and Cai (1986), Theorem 3.1; Kostochka (1978);
Shalu and Antony (2024). -/
public theorem satDec_polyManyOneRed_acyclicColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec acyclicColoringDec
    := ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.AcyclicColoring
