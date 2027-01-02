/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LocalSpectralExpander
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of local spectral expanders

A single edge is one-sided with parameter zero but not two-sided for any parameter, because its
walk has the eigenvalue `-1`. The boundary of a triangle is two-sided with parameter `1 / 2`. Two
disjoint edges fail connectedness. In dimension zero only the range of the parameter is left.
A constant sequence and the complete graphs show that a bounded-degree family needs growing vertex
sets and bounded degrees.
-/

open MathlibExt.Combinatorics MathlibExt.Combinatorics.PureWeightedComplex
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

namespace LocalSpectralExpanderTest

-- A repeated largest eigenvalue is also the second one, as for a disconnected graph.
example : secondEigenvalue (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  have h : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.roots = {1, 1} := by
    rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal, Fin.prod_univ_two,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C]
    rfl
  rw [secondEigenvalue, Matrix.charpoly_toLin', h]
  have hs : (({1, 1} : Multiset ℝ).sort (· ≥ ·)) = [1, 1] :=
    List.mergeSort_of_pairwise (by simp)
  rw [hs]
  rfl

-- With fewer than two real eigenvalues the value is the convention zero.
example : secondEigenvalue (Matrix.toLin' (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
  have h : (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly.roots = {1} := by
    rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal, Fin.prod_univ_one,
      Polynomial.roots_X_sub_C]
  rw [secondEigenvalue, Matrix.charpoly_toLin', h, Multiset.sort_singleton]
  rfl

-- The empty face is the only face of cardinality zero.
private theorem eq_empty {K : Finset (Finset ℕ)} (h : ∅ ∈ facesOfCard K 0) (τ : facesOfCard K 0) :
    τ = ⟨∅, h⟩ :=
  Subtype.ext (Finset.card_eq_zero.mp (Finset.mem_filter.mp τ.property).2)

-- In dimension zero no link is tested.
example {K : Finset (Finset ℕ)} (X : PureWeightedComplex K 0) (lam : ℝ) :
    X.IsTwoSidedLocalSpectralExpander lam ↔ 0 ≤ lam ∧ lam < 1 :=
  ⟨fun h => h.1.1, fun h => ⟨⟨h, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
    fun _ hk => absurd hk (Nat.not_lt_zero _)⟩⟩

-- Each row of the walk on a link of a complex sums to one.
private theorem sum_operator {K : Finset (Finset ℕ)} {d k : ℕ} (X : PureWeightedComplex K d)
    (τ : facesOfCard K k) (hk : k < d) (u) : ∑ v, (X.link τ hk).operator u v = 1 := by
  have h := ((X.link τ hk).walk u).tsum_coe
  rw [tsum_fintype] at h
  change ∑ v, ((X.link τ hk).walk u v).toReal = 1
  rw [← ENNReal.toReal_sum fun v _ => ((X.link τ hk).walk u).apply_ne_top v, h, ENNReal.toReal_one]

-- A walk never moves between vertices that span no edge.
private theorem operator_eq_zero {K : Finset (Finset ℕ)} {d k : ℕ} (X : PureWeightedComplex K d)
    (τ : facesOfCard K k) (hk : k < d) {u v} (h : (X.link τ hk).graph u v = 0) :
    (X.link τ hk).operator u v = 0 := by
  change ((X.link τ hk).graph u v * (∑' t, (X.link τ hk).graph u t)⁻¹).toReal = 0
  rw [h, zero_mul, ENNReal.toReal_zero]

section Edge

private def edge := ({0, 1} : Finset ℕ).powerset
private def root : facesOfCard edge 0 := ⟨∅, by decide⟩
private abbrev E := link edge root.val
private def a : facesOfCard E 1 := ⟨{0}, by decide⟩
private def b : facesOfCard E 1 := ⟨{1}, by decide⟩

private theorem edge_univ : (Finset.univ : Finset (facesOfCard E 1)) = {a, b} := by decide
private theorem edge_cases : ∀ u : facesOfCard E 1, u = a ∨ u = b := by decide

private theorem edge_connected : (underlyingGraph E).Connected := by
  have h : (underlyingGraph E).Adj a b := (SimpleGraph.fromRel_adj _ a b).mpr (by decide)
  have : Nonempty (facesOfCard E 1) := ⟨a⟩
  refine ⟨fun u v => ?_⟩
  rcases edge_cases u with rfl | rfl <;> rcases edge_cases v with rfl | rfl
  exacts [.rfl, h.reachable, h.reachable.symm, .rfl]

variable (X : PureWeightedComplex edge 1)

-- The walk on a single edge exchanges its two ends.
private theorem edge_walk (f : facesOfCard E 1 → ℝ) :
    Matrix.toLin' (X.link root Nat.one_pos).operator f a = f b ∧
      Matrix.toLin' (X.link root Nat.one_pos).operator f b = f a := by
  have ha₀ := operator_eq_zero X root Nat.one_pos (u := a) (v := a) rfl
  have hb₀ := operator_eq_zero X root Nat.one_pos (u := b) (v := b) rfl
  have ha := sum_operator X root Nat.one_pos a
  have hb := sum_operator X root Nat.one_pos b
  rw [edge_univ, Finset.sum_pair (by decide)] at ha hb
  rw [ha₀, zero_add] at ha
  rw [hb₀, add_zero] at hb
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [edge_univ, Finset.sum_pair (by decide), Finset.sum_pair (by decide), ha, hb, ha₀, hb₀]
  constructor <;> ring

-- The second eigenvalue is a root of `μ² = 1` other than `1`.
example : X.IsOneSidedLocalSpectralExpander 0 := by
  refine ⟨by norm_num, fun k hk τ => ?_⟩
  obtain rfl := Nat.lt_one_iff.mp hk
  obtain rfl : τ = root := eq_empty _ τ
  refine ⟨edge_connected, ?_⟩
  obtain ⟨⟨hμ, hμ₁⟩, _⟩ := X.isGreatest_secondEigenvalue_link hk root edge_connected
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  obtain ⟨ha, hb⟩ := edge_walk X f
  rw [hf.apply_eq_smul, Pi.smul_apply, smul_eq_mul] at ha hb
  have hfa : f a ≠ 0 := fun h₀ => hf.2 <| by
    ext u
    rcases edge_cases u with rfl | rfl
    · exact h₀
    · rw [← ha, h₀, mul_zero]
      rfl
  have h := mul_right_cancel₀ hfa (by rw [mul_assoc, ha, hb, one_mul] : _ * _ * f a = 1 * f a)
  rw [(mul_self_eq_one_iff.mp h).resolve_left hμ₁]
  norm_num

example (lam : ℝ) : ¬ X.IsTwoSidedLocalSpectralExpander lam := by
  intro h
  have hv : Module.End.HasEigenvalue (Matrix.toLin' (X.link root Nat.one_pos).operator) (-1) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun u => if u = a then 1 else -1)
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩)
    · obtain ⟨ha, hb⟩ := edge_walk X fun u => if u = a then 1 else -1
      ext u
      rcases edge_cases u with rfl | rfl
      · simpa [show b ≠ a by decide] using ha
      · simpa [show b ≠ a by decide] using hb
    · exact fun h => one_ne_zero (α := ℝ) (by simpa using congrFun h a)
  have := h.2 0 Nat.one_pos root (-1) hv (by norm_num)
  norm_num at this
  exact absurd h.1.1.2 (not_lt.mpr this)

end Edge

section Triangle

private def triangle := ({0, 1, 2} : Finset ℕ).powerset.erase {0, 1, 2}
private def base : facesOfCard triangle 0 := ⟨∅, by decide⟩
private abbrev T := link triangle base.val

private noncomputable def fair : PureWeightedComplex triangle 1 :=
  PureWeightedComplex.uniform (by unfold IsSimplicialComplex; decide) (by decide)
    ⟨{0, 1}, by decide⟩

private theorem triangle_connected : (underlyingGraph T).Connected := by
  have h : ∀ u v : facesOfCard T 1, u ≠ v → (underlyingGraph T).Adj u v := fun u v h =>
    (SimpleGraph.fromRel_adj _ u v).mpr ⟨h, by revert u v; decide⟩
  have : Nonempty (facesOfCard T 1) := ⟨⟨{0}, by decide⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · exact huv ▸ .rfl
  · exact (h u v huv).reachable

-- With uniform weights the walk moves to each of the other two vertices with probability `1 / 2`.
private theorem triangle_operator (u v : facesOfCard T 1) :
    (fair.link base Nat.one_pos).operator u v = if u = v then 0 else 1 / 2 := by
  let Z := fair.link base Nat.one_pos
  have hdiag (u) : Z.operator u u = 0 :=
    operator_eq_zero _ _ _ (dite_eq_right (by revert u; decide))
  have hedge : ∃ c, ∀ u v, u ≠ v → Z.graph u v = c := by
    refine ⟨(Fintype.card (facesOfCard triangle 2) : ENNReal)⁻¹ *
      (∑' s, fair.topLaw (linkAmbientFacet base Nat.one_pos s))⁻¹, fun u v huv => ?_⟩
    have he : u.val ∪ v.val ∈ facesOfCard T 2 := by revert u v; decide
    refine (dite_eq_left he).trans ?_
    change Z.complex.faceLaw (le_refl 2) ⟨_, he⟩ = _
    rw [PureWeightedComplexOfRank.faceLaw_top]
    rfl
  obtain ⟨c, hc⟩ := hedge
  split_ifs with h
  · exact h ▸ hdiag u
  obtain ⟨t, htu, htv, huniv⟩ : ∃ t, t ≠ u ∧ t ≠ v ∧ Finset.univ = {u, v, t} := by
    revert u v; decide
  have heq : Z.operator u t = Z.operator u v := by
    change (Z.graph u t * _).toReal = (Z.graph u v * _).toReal
    rw [hc u t htu.symm, hc u v h]
  have hsum := sum_operator fair base Nat.one_pos u
  rw [huniv, Finset.sum_insert (by simp [h, htu.symm]), Finset.sum_pair htv.symm] at hsum
  change Z.operator u u + (Z.operator u v + Z.operator u t) = 1 at hsum
  rw [hdiag, heq] at hsum
  change Z.operator u v = 1 / 2
  linarith

-- The only eigenvalues are `1` and `-1 / 2`, the latter counted twice.
private theorem triangle_eigenvalue {μ : ℝ} (hμ : Module.End.HasEigenvalue
    (Matrix.toLin' (fair.link base Nat.one_pos).operator) μ) (hμ₁ : μ ≠ 1) : μ = -1 / 2 := by
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  have h (u) : (μ + 1 / 2) * f u = (∑ v, f v) / 2 := by
    have := congrFun hf.apply_eq_smul u
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, triangle_operator, ite_mul,
      zero_mul, Pi.smul_apply, smul_eq_mul] at this
    rw [add_mul, ← this, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ f (Finset.mem_univ u), ite_eq_left rfl,
      Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv).symm,
      ← Finset.mul_sum]
    ring
  by_contra hne
  have hS := Finset.sum_congr (rfl : (Finset.univ : Finset (facesOfCard T 1)) = _) fun u _ => h u
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    show Fintype.card (facesOfCard T 1) = 3 by decide] at hS
  have h₀ : ∑ v, f v = 0 := by
    refine (mul_eq_zero.mp (?_ : (μ - 1) * ∑ v, f v = 0)).resolve_left (sub_ne_zero.mpr hμ₁)
    rw [nsmul_eq_mul, Nat.cast_ofNat] at hS
    linear_combination hS
  refine hf.2 (funext fun u => (mul_eq_zero.mp ((h u).trans ?_)).resolve_left fun h => hne ?_)
  · rw [h₀, zero_div]
  · linarith

example : fair.IsTwoSidedLocalSpectralExpander (1 / 2) := by
  refine ⟨⟨by norm_num, fun k hk τ => ?_⟩, fun k hk τ μ hμ hμ₁ => ?_⟩
  all_goals
    obtain rfl := Nat.lt_one_iff.mp hk
    obtain rfl : τ = base := eq_empty _ τ
  · refine ⟨triangle_connected, ?_⟩
    obtain ⟨hμ, hμ₁⟩ := (fair.isGreatest_secondEigenvalue_link hk base triangle_connected).1
    rw [triangle_eigenvalue hμ hμ₁]
    norm_num
  · rw [triangle_eigenvalue hμ hμ₁]
    norm_num

end Triangle

section Disconnected

private def pairs := ({0, 1} : Finset ℕ).powerset ∪ ({2, 3} : Finset ℕ).powerset
private def bottom : facesOfCard pairs 0 := ⟨∅, by decide⟩

-- No walk along edges leaves the pair `{0, 1}`.
example (X : PureWeightedComplex pairs 1) (lam : ℝ) : ¬ X.IsOneSidedLocalSpectralExpander lam := by
  intro h
  have hG := (h.2 0 Nat.one_pos bottom).1
  have hstep : ∀ u v : facesOfCard (link pairs bottom.val) 1,
      u.val ⊆ {0, 1} → (u.val ∪ v.val ∈ link pairs bottom.val ∨
        v.val ∪ u.val ∈ link pairs bottom.val) → v.val ⊆ {0, 1} := by decide
  have hreach (v) (hv : (underlyingGraph (link pairs bottom.val)).Reachable ⟨{0}, by decide⟩ v) :
      v.val ⊆ {0, 1} := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => decide
    | tail _ huv ih => exact hstep _ _ ih ((SimpleGraph.fromRel_adj _ _ _).mp huv).2
  exact absurd (hreach ⟨{2}, by decide⟩ (hG.preconnected _ _)) (by decide)

end Disconnected

section Family

-- The number of vertices must grow.
example (X : PureWeightedComplex triangle 1) :
    ¬ IsBoundedDegreeExpanderFamily fun _ : ℕ => X :=
  fun h => Filter.not_tendsto_const_atTop _ _ h.1

-- Growing sets of isolated points satisfy the definition in dimension zero.
private def points (n : ℕ) := (Finset.range (n + 1)).powerset.filter fun s => s.card ≤ 1

private theorem card_points (n : ℕ) : (facesOfCard (points n) 1).card = n + 1 := by
  have h : facesOfCard (points n) 1 = (Finset.range (n + 1)).powersetCard 1 := by
    ext s
    simp only [facesOfCard, points, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  rw [h, Finset.card_powersetCard, Finset.card_range, Nat.choose_one_right]

example (X : ∀ n, PureWeightedComplex (points n) 0) : IsBoundedDegreeExpanderFamily X := by
  refine ⟨?_, ⟨0, fun n => ⟨by norm_num, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩⟩, 1,
    fun n v hv => Finset.card_le_one.mpr fun s hs t ht => ?_⟩
  · simp only [card_points]
    exact Filter.tendsto_add_atTop_nat 1
  · have (s) (hs : s ∈ (facesOfCard (points n) 1).filter (v ⊆ ·)) : v = s :=
      Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hs).2 (by
        rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2, (Finset.mem_filter.mp hv).2])
    exact (this s hs).symm.trans (this t ht)

-- In the complete graphs the degrees are not bounded.
private def complete (n : ℕ) := (Finset.range (n + 2)).powerset.filter fun s => s.card ≤ 2

example (X : ∀ n, PureWeightedComplex (complete n) 1) : ¬ IsBoundedDegreeExpanderFamily X := by
  rintro ⟨_, _, C, hC⟩
  refine absurd (hC (C + 1) {0} ?_) (not_le.mpr ?_)
  · simp [facesOfCard, complete]
  calc C < (Finset.range (C + 1)).card := by simp
    _ = ((Finset.range (C + 1)).image fun i => ({0, i + 1} : Finset ℕ)).card := by
      refine (Finset.card_image_of_injOn fun i _ j _ h => ?_).symm
      have : i + 1 ∈ ({0, j + 1} : Finset ℕ) := h ▸ by simp
      simpa using this
    _ ≤ _ := Finset.card_le_card fun s hs => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      have hi := Finset.mem_range.mp hi
      have hc : ({0, i + 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      simp only [facesOfCard, complete, Finset.mem_filter, Finset.mem_powerset, hc,
        Finset.singleton_subset_iff, Finset.mem_insert_self, and_true, le_refl]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · rw [Finset.mem_singleton.mp hx, Finset.mem_range]
        omega

end Family

end LocalSpectralExpanderTest
