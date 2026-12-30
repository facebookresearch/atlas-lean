/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExpanderLimitPercolationThresholdAMR99Problem0027
import MathlibExt.GroupTheory.FreeBasisCayleyTree
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.NormNum

/-! # Locality of the bond threshold and finite-graph checks of the proof ingredients -/

namespace MathlibExtTest.Probability.ExpanderLimitPercolationThresholdAMR99Problem0027

open MathlibExt.Probability.ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open MathlibExt.Probability.PercolationLocality

-- Apply the theorem to the original hypotheses and check its literal convergence conclusion.
open Filter Topology MathlibExt.Probability.ProductBondPercolation in
example (V : ℕ → Type) (Gs : ∀ n, SimpleGraph (V n)) [∀ n, DecidableEq (V n)]
    [∀ n, Countable (V n)] [∀ n, (Gs n).LocallyFinite]
    (W : Type) (G : SimpleGraph W) [Countable W] [G.LocallyFinite]
    (hs : ∀ n, Infinite (V n) ∧ (Gs n).Connected ∧ (Gs n).IsVertexTransitive)
    (hi : Infinite W) (hc : G.Connected) (ht : G.IsVertexTransitive)
    (hρ : ∃ c < 1, ∀ᶠ n in atTop, ∀ o : V n, spectralRadius (Gs n) o ≤ c)
    (hloc : ConvergesLocally Gs G) :
    Tendsto (fun n => criticalProb (Gs n)) atTop (𝓝 (criticalProb G)) :=
  expanderLimitPercolationThreshold_holds V Gs W G hs hi hc ht hρ hloc

private abbrev triangle := (⊤ : SimpleGraph (Fin 3))

private theorem neighbors (i : Fin 3) : triangle.neighborFinset i = {i}ᶜ :=
  SimpleGraph.neighborFinset_top _

private theorem degree_two (i : Fin 3) : triangle.degree i = 2 := by
  rw [← triangle.card_neighborFinset_eq_degree, neighbors, Finset.card_compl]
  simp

example : closedWalkBall triangle 0 1 = Finset.univ := by
  simp [closedWalkBall]

example : walkProb triangle 0 2 0 = 1 / 2 := by
  have h₀ : triangle.neighborFinset 0 = {1, 2} := by rw [neighbors]; decide
  have h₁ : ({1}ᶜ : Finset (Fin 3)) = {0, 2} := by decide
  have h₂ : ({2}ᶜ : Finset (Fin 3)) = {0, 1} := by decide
  norm_num [walkProb, h₀, h₁, h₂, degree_two]

example : walkProb (⊥ : SimpleGraph Bool) false 2 false = 0 := by
  simp [walkProb]

-- Distinguishing the two vertices by their marks destroys the transitivity of the unmarked edge.
example : ¬MarkTransitive (⊤ : SimpleGraph Bool) (fun x _ => x) := by
  intro h
  obtain ⟨e, he, hm⟩ := h false true
  exact Bool.false_ne_true ((hm false false).trans he)

open scoped NNReal
open MathlibExt.Probability.ProductBondPercolation

-- No bond parameter can connect the distinct vertices of the empty graph.
example (p : ℝ≥0) (hp : p ≤ 1) : twoPoint (⊥ : SimpleGraph Bool) p hp false true = 0 := by
  have hempty : {ω | true ∈ gcluster (⊥ : SimpleGraph Bool) ω false} = ∅ := by
    ext ω
    simp [gcluster, openSubgraph]
  simp [twoPoint, hempty]

-- Both edges incident to a singleton point out of that set in the triangle.
example : boundaryPairs triangle {0} = {(0, 1), (0, 2)} := by
  ext ⟨x, y⟩
  rw [mem_boundaryPairs]
  decide +revert

-- Closing every edge of a two-vertex graph isolates the root from the exterior of its singleton.
example : dryVertices (⊥ : SimpleGraph Bool) {false} = {false} := by
  ext x
  cases x <;> simp [dryVertices, Escapes]

-- With constant unit weights no positive height is reachable, at any bond density.
example (p : ℝ≥0) (hp : p ≤ 1) : halfSpaceProb triangle (fun _ _ => 1) 0 p hp 1 = 0 := by
  have hempty : halfSpaceEvent triangle (fun _ _ => 1) 0 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨y, hy, _⟩
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).not_ge hy
  simp [halfSpaceProb, hempty]

-- For the event that at least one of two bonds opens the real-power comparison can be strict.
private def twoBonds : Set (Bool → Bool) := (Set.univ.pi (fun _ => ({false} : Set Bool)))ᶜ

private theorem twoBonds_mass (p : ℝ≥0) (hp : p ≤ 1) :
    (StatMech.bernoulliProductMeasure p hp).real twoBonds = 1 - (1 - (p : ℝ)) ^ 2 := by
  let μ := StatMech.bernoulliProductMeasure (E := Bool) p hp
  have hset : MeasurableSet (Set.univ.pi (fun _ : Bool => ({false} : Set Bool))) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_singleton false)
  have hu : μ.real Set.univ = 1 := by simp [MeasureTheory.Measure.real, μ]
  rw [twoBonds, MeasureTheory.measureReal_compl hset, hu]
  congr 1
  change (μ (Set.univ.pi (fun _ : Bool => ({false} : Set Bool)))).toReal = _
  rw [← Finset.coe_univ, show μ _ = ∏ _i : Bool, StatMech.bernoulliMeasure p hp {false} from
    MeasureTheory.Measure.infinitePi_pi (s := (Finset.univ : Finset Bool)) _
      (fun _ _ => measurableSet_singleton false)]
  have he : (p : ENNReal) ≤ 1 := by exact_mod_cast hp
  simp [StatMech.bernoulliMeasure_apply_false, ENNReal.toReal_sub_of_le he (by simp)]

example : (StatMech.bernoulliProductMeasure (1/4) (by change (1 / 4 : ℝ) ≤ 1; norm_num)).real
      twoBonds = 7/16 ∧
    (StatMech.bernoulliProductMeasure (1/2) (by change (1 / 2 : ℝ) ≤ 1; norm_num)).real
      twoBonds ^ 2 = 9/16 := by
  norm_num [twoBonds_mass]

-- Closing all bonds on the triangle discovers only the root but tests both incident bonds.
example : (terminalRecord triangle 0 (fun _ => false)).tested = {s(0, 1), s(0, 2)} ∧
    (terminalRecord triangle 0 (fun _ => false)).opened = ∅ := by
  classical
  have hk : gcluster triangle (fun _ => false) 0 = {0} := by
    ext z
    simp [gcluster, openSubgraph, eq_comm]
  have hcarrier : finiteCarrier triangle 0 (fun _ => false) = {0} := by
    unfold finiteCarrier
    have hf : (gcluster triangle (fun _ => false) 0).Finite := hk ▸ Set.finite_singleton _
    rw [dite_eq_left hf]
    apply Finset.coe_inj.mp
    rw [hf.coe_toFinset, Finset.coe_singleton, hk]
  have ht : touching triangle {0} = {s(0, 1), s(0, 2)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      rw [mem_touching]; decide +revert
  simp [terminalRecord, hcarrier, ht]

-- Both orientations of each of the triangle's three unit-weight edges contribute.
example : (∑' x : Fin 3, ∑ y ∈ triangle.neighborFinset x,
    (if s(x, y) ∈ triangle.edgeFinset then (1 : ENNReal) else 0)) = 6 := by
  rw [sum_all_incident triangle triangle.edgeFinset (fun e he => triangle.mem_edgeFinset.mp he)
    (fun _ => (1 : ENNReal))]
  have hcard : triangle.edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  simp only [Finset.sum_const, nsmul_eq_mul, hcard]
  norm_num

-- Even with every triangle bond open, unit modular weights give finite cluster mass.
example (ω : Sym2 (Fin 3) → Bool) : ω ∉ heavyEvent triangle (fun _ _ => 1) 0 := by
  change (∑' z, (gcluster triangle ω 0).indicator (fun _ => ENNReal.ofReal 1) z) ≠ ⊤
  rw [tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro z _
  by_cases hz : z ∈ gcluster triangle ω 0 <;> simp [hz]

-- The three leaves of a star witness equality in the one-patch terminal count.
private def claw : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j => i = 0 ∧ j ≠ 0

example : ThreeTerminalBranches claw {0} {1, 2, 3} := by
  have hg : withinGraph claw ({0} : Set (Fin 4))ᶜ = ⊥ := by
    ext x y
    simp only [withinGraph_adj, claw, SimpleGraph.fromRel_adj, Set.mem_compl_iff,
      Set.mem_singleton_iff, SimpleGraph.bot_adj, iff_false]
    tauto
  unfold ThreeTerminalBranches
  rw [hg]
  refine ⟨1, by decide, 2, by decide, 3, by decide, ?_⟩
  simp only [Set.mem_singleton_iff, SimpleGraph.reachable_bot]
  decide

-- Opening only the prescribed coordinate leaves the other bit untouched.
example : fixPattern ({false} : Finset Bool) (fun _ => true) (fun _ => false) false = true ∧
    fixPattern ({false} : Finset Bool) (fun _ => true) (fun _ => false) true = false := by
  decide

namespace RegularTree

open SimpleGraph Filter Topology

private abbrev Vertex := FreeGroup Bool
private abbrev tree := mulCayley (Set.range (FreeGroup.of : Bool → Vertex))

private def step (v : Vertex) : Bool × Bool ↪ Vertex where
  toFun a := v * FreeGroup.mk [a]
  inj' := by
    intro a b h
    have hw := congrArg FreeGroup.toWord (mul_left_cancel h)
    simpa using hw

private theorem step_mem {v x : Vertex} :
    x ∈ Finset.univ.map (step v) ↔ tree.Adj v x := by
  rw [Finset.mem_map, mulCayley_adj']
  constructor
  · rintro ⟨⟨a,b⟩, -, rfl⟩
    refine ⟨?_, FreeGroup.of a, ⟨a,rfl⟩, ?_⟩
    · intro h
      have he : (1 : Vertex) = FreeGroup.mk [(a,b)] := mul_left_cancel ((mul_one v).trans h)
      simpa using congrArg FreeGroup.toWord he
    · cases b
      · right; exact (inv_mul_cancel_right v (FreeGroup.of a)).symm
      · exact Or.inl rfl
  · rintro ⟨-, _, ⟨a,rfl⟩, h | h⟩
    · exact ⟨(a,true), Finset.mem_univ _, h⟩
    · exact ⟨(a,false), Finset.mem_univ _, (mul_inv_eq_iff_eq_mul.mpr h)⟩

private instance treeLocallyFinite : tree.LocallyFinite := fun v =>
  Fintype.ofFinset (Finset.univ.map (step v)) fun _ => step_mem

private theorem tree_neighbors (v : Vertex) : tree.neighborFinset v = Finset.univ.map (step v) :=
  Finset.ext fun x => (tree.mem_neighborFinset v x).trans step_mem.symm

private theorem tree_degree (v : Vertex) : tree.degree v = 4 := by
  rw [← tree.card_neighborFinset_eq_degree, tree_neighbors, Finset.card_map, Finset.card_univ]
  decide

private theorem tree_transitive : tree.IsVertexTransitive := by
  intro u v
  let e : tree ≃g tree :=
    { Equiv.mulLeft (v * u⁻¹) with map_rel_iff' := mulCayley_adj_mul_iff_right }
  exact ⟨e, inv_mul_cancel_right v u⟩

private theorem tree_connected : tree.Connected :=
  (FreeGroupBasis.isTree_mulCayley (FreeGroupBasis.ofFreeGroup Bool)).connected

private instance vertexCountable : Countable Vertex := FreeGroup.toWord_injective.countable

private theorem vertex_infinite : Infinite Vertex := by
  apply Infinite.of_injective (fun n : ℕ => FreeGroup.of false ^ n)
  intro n m h
  simpa [FreeGroup.toWord_of_pow] using congrArg (fun x : Vertex => x.toWord.length) h

-- Radial weight 2⁻ˡ, where l is reduced word length. Translating the root gives a bound
-- on the whole transition kernel, not just on returns to the identity.
private noncomputable def weight (v : Vertex) : ℝ := (1 / 2 : ℝ) ^ v.toWord.length

-- At most one letter cancels; the other three lengthen the word. At the empty word all four do.
private theorem step_weight (z : Vertex) :
    (∑ a : Bool × Bool, weight (step z a)) ≤ (7 / 2) * weight z := by
  change (∑ a : Bool × Bool, (1 / 2 : ℝ) ^ (z * FreeGroup.mk [a]).toWord.length) ≤ _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, FreeGroup.toWord_mul_mk_eq]
  cases h : z.toWord.getLast? with
  | none => norm_num [List.getLast?_eq_none_iff.mp h, List.concat_eq_append]
  | some a =>
    obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.mp h
    rcases a with ⟨i, b⟩
    cases i <;> cases b <;> simp [hw, List.concat_eq_append, pow_succ] <;> linarith

private theorem walk_bound (o y : Vertex) (k : ℕ) :
    walkProb tree o k y ≤ (7 / 8 : ℝ) ^ k * weight (o⁻¹ * y) := by
  induction k generalizing y with
  | zero =>
    by_cases h : y = o
    · simp [walkProb, h, weight]
    · simp [walkProb, h, weight, pow_nonneg]
  | succ k ih =>
    simp only [walkProb, tree_neighbors, Finset.sum_map, tree_degree, Nat.cast_ofNat,
      ← Finset.sum_div]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ ≤ ∑ a : Bool × Bool, (7 / 8 : ℝ) ^ k * weight (o⁻¹ * step y a) :=
        Finset.sum_le_sum fun a _ => ih (step y a)
      _ = (7 / 8 : ℝ) ^ k * ∑ a : Bool × Bool, weight (step (o⁻¹ * y) a) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => congrArg ((7 / 8 : ℝ) ^ k * weight ·)
          (mul_assoc o⁻¹ y (FreeGroup.mk [a])).symm
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left (step_weight (o⁻¹ * y))
          (by positivity : 0 ≤ (7 / 8 : ℝ) ^ k)
        rw [pow_succ]; linarith

private theorem tree_radius (o : Vertex) : spectralRadius tree o ≤ 7 / 8 := by
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n =>
    Real.rpow_nonneg (walkProb_nonneg tree o (2 * n) o) _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hb : walkProb tree o (2 * n) o ≤ (7 / 8 : ℝ) ^ (2 * n) := by
    simpa [weight] using walk_bound o o (2 * n)
  have hr := Real.rpow_le_rpow (walkProb_nonneg tree o _ _) hb
    (by positivity : 0 ≤ ((2 * n : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by norm_num) (by omega : 2 * n ≠ 0)] at hr
  simpa only [Nat.cast_mul, Nat.cast_ofNat, one_div] using hr

-- Constant sequences of the four-regular tree satisfy the spectral hypothesis with c = 7/8.
private theorem constant_tree_thresholds_converge :
    Tendsto (fun _ : ℕ => criticalProb tree) atTop (𝓝 (criticalProb tree)) := by
  apply expanderLimitPercolationThreshold_holds (fun _ => Vertex) (fun _ => tree) Vertex tree
    (fun _ => ⟨vertex_infinite, tree_connected, tree_transitive⟩)
    vertex_infinite tree_connected tree_transitive
  · exact ⟨7 / 8, by norm_num, Eventually.of_forall fun _ => tree_radius⟩
  · intro r
    refine ⟨0, fun _ _ u v => ?_⟩
    obtain ⟨e, he⟩ := tree_transitive u v
    obtain ⟨b, hb, _⟩ := markedBallMatch_of_iso e he (m := fun _ _ => ())
      (s := fun _ _ => ()) (fun _ _ => rfl) r
    exact ⟨b, hb⟩

end RegularTree

end MathlibExtTest.Probability.ExpanderLimitPercolationThresholdAMR99Problem0027
