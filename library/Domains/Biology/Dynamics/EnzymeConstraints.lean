/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ElementaryModes
public import Mathlib.Analysis.Convex.Extreme

import MathlibExt.Geometry.LinearProgramming
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Elementary flux modes under enzyme-pool constraints

At fixed concentrations the objective is the sum of the normalized mode coefficients.
A bound on this sum bounds each nonnegative coefficient, so the coefficient program admits
an optimal vertex. At a vertex the positive modes have independent costs when restricted to
the tight pools: a dependence would give a feasible perturbation in both directions.

## References

* [D. H. de Groot et al., *The number of active metabolic pathways is bounded by the number
  of cellular constraints at maximal metabolic rates* (Theorem 1 and Corollary 2)][deGroot2019]
* [M. T. Wortel et al., *Metabolic states with maximal specific rate carry flux through an
  elementary flux mode*][wortel2014]
-/

namespace WantedExt.Biology.EnzymeConstraintsWanted

open WantedExt.Biology.ElementaryModesWanted
open scoped BigOperators

@[expose] public section

/-- A network of `m` metabolites and reactions `0, …, r` with stoichiometric matrix `N`, turnover
numbers `k_cat,j > 0`, saturation functions `f_j(x_E, x_I) > 0` of the external concentrations
`x_E ∈ X_E` and the internal concentrations `x_I ∈ X_I`, and `K` enzyme pools with weights
`w_{kj} ≥ 0`. -/
structure EnzymeModel (m r K : ℕ) (X_E X_I : Type*) where
  /-- The stoichiometric matrix: entry `(i, j)` is the net amount of metabolite `i` made by
  reaction `j`. -/
  N : Matrix (Fin m) (Fin (r + 1)) ℝ
  /-- The turnover number `k_cat,j` of the enzyme of reaction `j`. -/
  kcat : Fin (r + 1) → ℝ
  /-- The saturation `f_j(x_E, x_I)` of reaction `j` at external concentrations `x_E` and internal
  concentrations `x_I`. -/
  saturation : X_E → X_I → Fin (r + 1) → ℝ
  /-- The weight `w_{kj}` of the enzyme of reaction `j` in pool `k`. -/
  weight : Fin K → Fin (r + 1) → ℝ
  /-- Every turnover number is positive. -/
  kcat_pos : ∀ j, 0 < kcat j
  /-- Every saturation is positive. -/
  saturation_pos : ∀ x_E x_I j, 0 < saturation x_E x_I j
  /-- Every pool weight is nonnegative. -/
  weight_nonneg : ∀ k j, 0 ≤ weight k j

/-- The enzyme levels `e_j = v_j / (k_cat,j f_j(x_E, x_I))` of a flux `v` at concentrations
`x_E`, `x_I`. -/
noncomputable def enzymeLevels {m r K : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E) (x_I : X_I)
    (v : Fin (r + 1) → ℝ) : Fin (r + 1) → ℝ :=
  fun j => v j / (S.kcat j * S.saturation x_E x_I j)

/-- `(v, e)` is feasible at concentrations `x_E`, `x_I`: `v` lies in the flux cone of `N` with
every reaction irreversible (`N v = 0` and `v ≥ 0`), `e ≥ 0`, `v_j = e_j k_cat,j f_j(x_E, x_I)`
for every reaction `j`, and `∑_j w_{kj} e_j ≤ 1` for every pool `k`. -/
def IsFeasible {m r K : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E) (x_I : X_I)
    (v e : Fin (r + 1) → ℝ) : Prop :=
  v ∈ fluxCone S.N Set.univ ∧ (∀ j, 0 ≤ e j) ∧
    (∀ j, v j = e j * S.kcat j * S.saturation x_E x_I j) ∧
    ∀ k, ∑ j, S.weight k j * e j ≤ 1

/-- `(v, e)` is feasible at `x_E`, `x_I`, and its objective flux `v_r` is at least `v'_r` for
every `(v', e')` feasible at the same `x_E` and any internal concentrations `x_I'`. -/
def IsOptimal {m r K : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E) (x_I : X_I)
    (v e : Fin (r + 1) → ℝ) : Prop :=
  IsFeasible S x_E x_I v e ∧
    ∀ x_I' v' e', IsFeasible S x_E x_I' v' e' → v' (Fin.last r) ≤ v (Fin.last r)

/-- The linear combination `∑_i c_i V_i` of the vectors `V_i` with coefficients `c_i`. -/
noncomputable def modeCombination {a r : ℕ}
    (V : Fin a → Fin (r + 1) → ℝ) (c : Fin a → ℝ) : Fin (r + 1) → ℝ :=
  fun j => ∑ i, c i * V i j

/-- The costs `d_{ik} = ∑_j w_{kj} V_{ij} / (k_cat,j f_j(x_E, x_I))` of the vectors `V_i` in
the pools `k` at concentrations `x_E`, `x_I`. -/
noncomputable def modeCost {m r K a : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E) (x_I : X_I)
    (V : Fin a → Fin (r + 1) → ℝ) : Fin a → Fin K → ℝ :=
  fun i k => ∑ j, S.weight k j * V i j / (S.kcat j * S.saturation x_E x_I j)

/-- The coefficient vectors `c` with `c_i ≥ 0` for every `i` and `∑_i d_{ik} c_i ≤ 1` for every
pool `k`. -/
def coefficientPolyhedron {a K : ℕ} (d : Fin a → Fin K → ℝ) : Set (Fin a → ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ ∀ k, ∑ i, d i k * c i ≤ 1}

/-- `c` lies in the coefficient polyhedron of `d` (`coefficientPolyhedron`) and maximizes
`∑_i c_i` over it. -/
def IsLPOptimal {a K : ℕ} (d : Fin a → Fin K → ℝ) (c : Fin a → ℝ) : Prop :=
  c ∈ coefficientPolyhedron d ∧
    ∀ z ∈ coefficientPolyhedron d, ∑ i, z i ≤ ∑ i, c i

/-- The indices `i` with `c_i > 0`. -/
noncomputable def positiveSupport {a : ℕ} (c : Fin a → ℝ) : Finset (Fin a) :=
  Finset.univ.filter (fun i => 0 < c i)

/-- `p = (p₁, p₂)` has nonnegative entries and, for some internal concentrations `x_I`, the flux
`v = ∑_i p₁ᵢ V_i + ∑_i p₂ᵢ U_i` with its enzyme levels (`enzymeLevels`) is optimal (`IsOptimal`)
at `x_E`, `x_I`. -/
def IsOptimalCombination {m r K a b : ℕ} {X_E X_I : Type*}
    (S : EnzymeModel m r K X_E X_I) (x_E : X_E)
    (V : Fin a → Fin (r + 1) → ℝ) (U : Fin b → Fin (r + 1) → ℝ)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) : Prop :=
  (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧
    ∃ x_I, let v := modeCombination V p.1 + modeCombination U p.2
      IsOptimal S x_E x_I v (enzymeLevels S x_E x_I v)

end

open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry

-- A bound on the objective bounds the entire feasible region, even when some costs vanish.
private theorem exists_vertex {a K : ℕ} (d : Fin a → Fin K → ℝ) (B : ℝ)
    (hB : ∀ c ∈ coefficientPolyhedron d, ∑ i, c i ≤ B) :
    ∃ c, IsLPOptimal d c ∧ c ∈ (coefficientPolyhedron d).extremePoints ℝ := by
  let lp : LinearProgram a K := ⟨1, 1, fun k i => d i k⟩
  have hset : lp.feasible = coefficientPolyhedron d := by
    ext c
    exact and_comm
  have hobj (c) : lp.objective c = ∑ i, c i := by simp [LinearProgram.objective, lp, dotProduct]
  have hbdd : Bornology.IsBounded (coefficientPolyhedron d) := by
    refine (Metric.isBounded_Icc (0 : Fin a → ℝ) (fun _ => B)).subset fun c hc => ?_
    exact ⟨hc.1, fun i => (Finset.single_le_sum (fun j _ => hc.1 j)
      (Finset.mem_univ i)).trans (hB c hc)⟩
  have hz : (0 : Fin a → ℝ) ∈ coefficientPolyhedron d := ⟨fun _ => le_rfl, by simp⟩
  obtain ⟨c, hc, hm, he⟩ := simplex_algorithm lp (hset ▸ ⟨0, hz⟩) (hset ▸ hbdd)
  rw [hset] at hc hm he
  exact ⟨c, ⟨hc, fun z hz => by simpa only [← hobj] using isMaxOn_iff.mp hm z hz⟩, he⟩

open Filter Topology
open scoped Matrix

private noncomputable def tightPools {a K : ℕ} (d : Fin a → Fin K → ℝ) (c : Fin a → ℝ) :
    Finset (Fin K) :=
  Finset.univ.filter fun k => ∑ i, d i k * c i = 1

-- A direction that preserves all binding equalities is feasible near zero in both signs.
private theorem direction_eq_zero {a K : ℕ} {d : Fin a → Fin K → ℝ} {c w : Fin a → ℝ}
    (he : c ∈ (coefficientPolyhedron d).extremePoints ℝ)
    (hoff : ∀ i, c i = 0 → w i = 0) (ht : ∀ k ∈ tightPools d c, ∑ i, d i k * w i = 0) :
    w = 0 := by
  let A : Matrix (Fin K) (Fin a) ℝ := fun k i => d i k
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ c i + t * w i := by
    apply eventually_all.mpr
    intro i
    rcases (he.1.1 i).eq_or_lt with hi | hi
    · exact .of_forall fun t => by simp [hoff i hi.symm, hi.symm]
    · have h : Continuous (fun t : ℝ => c i + t * w i) := by fun_prop
      exact ((h.tendsto' 0 _ (by simp)).eventually_const_lt hi).mono fun _ h => h.le
  have hp : ∀ᶠ t : ℝ in 𝓝 0, ∀ k, (A *ᵥ c) k + t * (A *ᵥ w) k ≤ 1 := by
    apply eventually_all.mpr
    intro k
    have hcap : (A *ᵥ c) k ≤ 1 := he.1.2 k
    rcases hcap.eq_or_lt with hk | hk
    · have hk' : ∑ i, d i k * c i = 1 := hk
      have hz : (A *ᵥ w) k = 0 := ht k (by simpa [tightPools] using hk')
      exact .of_forall fun t => by simp [hz, hk]
    · have h : Continuous (fun t : ℝ => (A *ᵥ c) k + t * (A *ᵥ w) k) := by fun_prop
      exact ((h.tendsto' 0 _ (by simp)).eventually_lt_const hk).mono fun _ h => h.le
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, c + t • w ∈ coefficientPolyhedron d := by
    filter_upwards [hn, hp] with t ht₁ ht₂
    exact ⟨ht₁, show A *ᵥ (c + t • w) ≤ 1 by rw [Matrix.mulVec_add, Matrix.mulVec_smul]; exact ht₂⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hdist : dist (ε / 2) 0 < ε := by
    simpa [Real.dist_eq, abs_of_pos hε] using half_lt_self hε
  have hminus := hball (y := -(ε / 2)) (by simpa [Real.dist_eq] using hdist)
  rw [neg_smul, ← sub_eq_add_neg] at hminus
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  have heq := he.2 (hball hdist) hminus (mem_openSegment_add_sub (𝕜 := ℝ) c ((ε / 2) • w))
  exact (smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left (half_pos hε).ne'

-- Restrict a putative cost dependence to the positive coordinates. On tight pools it leaves
-- the load unchanged, so extremality forces every coefficient of the dependence to vanish.
private theorem vertex_costs_independent {a K : ℕ} {d : Fin a → Fin K → ℝ} {c : Fin a → ℝ}
    (he : c ∈ (coefficientPolyhedron d).extremePoints ℝ) :
    LinearIndepOn ℝ (fun i (k : tightPools d c) => d i k) ↑(positiveSupport c) := by
  classical
  apply linearIndepOn_finset_iff.mpr
  intro u hu i hi
  let w (j : Fin a) := if 0 < c j then u j else 0
  have hz : w = 0 := by
    apply direction_eq_zero he (fun j hj => by simp [w, hj])
    intro k hk
    have h := congrFun hu (⟨k, hk⟩ : tightPools d c)
    simpa [w, positiveSupport, Finset.sum_filter, Finset.sum_apply, mul_ite, mul_comm] using h
  have hp := (Finset.mem_filter.mp hi).2
  simpa [w, hp] using congrFun hz i

private theorem vertex_support {a K : ℕ} {d : Fin a → Fin K → ℝ} {c : Fin a → ℝ}
    (he : c ∈ (coefficientPolyhedron d).extremePoints ℝ) :
    (positiveSupport c).card ≤ K ∧
    (positiveSupport c : Set (Fin a)).Pairwise (fun i j => d i ≠ d j) ∧
    ((positiveSupport c).card = K → ∀ k, ∑ i, d i k * c i = 1) := by
  have h := vertex_costs_independent he
  have hdim : (positiveSupport c).card ≤ (tightPools d c).card := by
    simpa using h.fintype_card_le_finrank
  have hK : (tightPools d c).card ≤ K := (tightPools d c).card_le_univ.trans_eq (Fintype.card_fin K)
  refine ⟨hdim.trans hK, fun i hi j hj hij hd => hij (h.injOn hi hj ?_), ?_⟩
  · exact funext fun k => congrFun hd k
  · intro hcard k
    have hall := (tightPools d c).eq_univ_of_card (by
      simpa only [Fintype.card_fin] using hK.antisymm (hcard.symm.trans_le hdim))
    have hk : k ∈ tightPools d c := hall ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp hk).2

variable {m r K a b : ℕ} {X_E X_I : Type*}
  {S : EnzymeModel m r K X_E X_I} {x_E : X_E} {x_I : X_I}
  {V : Fin a → Fin (r + 1) → ℝ} {U : Fin b → Fin (r + 1) → ℝ}

private theorem combination_mem {N : Matrix (Fin m) (Fin (r + 1)) ℝ}
    (hV : ∀ i, V i ∈ fluxCone N Set.univ) {c : Fin a → ℝ} (hc : ∀ i, 0 ≤ c i) :
    modeCombination V c ∈ fluxCone N Set.univ := by
  have h : modeCombination V c = ∑ i, c i • V i := by
    ext j
    simp [modeCombination, Finset.sum_apply]
  rw [h]
  exact (fluxCone N Set.univ).sum_mem fun i _ => (fluxCone N Set.univ).smul_mem (hc i) (hV i)

-- Summing enzyme use by reaction or by mode gives the same total load for each pool.
private theorem pool_load (S : EnzymeModel m r K X_E X_I) (x_E : X_E) (x_I : X_I)
    (V : Fin a → Fin (r + 1) → ℝ) (c : Fin a → ℝ) (k : Fin K) :
    ∑ j, S.weight k j * enzymeLevels S x_E x_I (modeCombination V c) j =
      ∑ i, modeCost S x_E x_I V i k * c i := by
  simp only [enzymeLevels, modeCombination, modeCost, div_eq_mul_inv, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem feasible_levels {v e : Fin (r + 1) → ℝ} (hf : IsFeasible S x_E x_I v e) :
    enzymeLevels S x_E x_I v = e := by
  funext j
  apply (div_eq_iff (mul_pos (S.kcat_pos j) (S.saturation_pos x_E x_I j)).ne').mpr
  simpa only [mul_assoc] using hf.2.2.1 j

private theorem feasible_of_coefficients (hV : ∀ i, V i ∈ fluxCone S.N Set.univ)
    {c : Fin a → ℝ} (hc : c ∈ coefficientPolyhedron (modeCost S x_E x_I V)) :
    IsFeasible S x_E x_I (modeCombination V c) (enzymeLevels S x_E x_I (modeCombination V c)) := by
  have hv := combination_mem hV hc.1
  refine ⟨hv, fun j => div_nonneg (hv.2 j (Set.mem_univ j))
    (mul_pos (S.kcat_pos j) (S.saturation_pos x_E x_I j)).le, ?_, ?_⟩
  · intro j
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (mul_pos (S.kcat_pos j) (S.saturation_pos x_E x_I j)).ne').symm
  · intro k
    rw [pool_load]
    exact hc.2 k

-- Dropping objective-zero modes only decreases the enzyme level in each reaction.
private theorem coefficients_of_feasible {v e : Fin (r + 1) → ℝ} (hf : IsFeasible S x_E x_I v e)
    {c : Fin a → ℝ} (hc : ∀ i, 0 ≤ c i) (hle : modeCombination V c ≤ v) :
    c ∈ coefficientPolyhedron (modeCost S x_E x_I V) := by
  refine ⟨hc, fun k => ?_⟩
  rw [← pool_load]
  apply le_trans _ (hf.2.2.2 k)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (S.weight_nonneg k j)
  rw [← feasible_levels hf]
  exact div_le_div_of_nonneg_right (hle j) (mul_pos (S.kcat_pos j) (S.saturation_pos x_E x_I j)).le

private theorem objective_eq_sum (hV : ∀ i, V i (Fin.last r) = 1) (c : Fin a → ℝ) :
    modeCombination V c (Fin.last r) = ∑ i, c i := by simp [modeCombination, hV]

-- A global optimum bounds the coefficient objective at *every* internal concentration.
private theorem coefficient_bound {y : X_I} {v e : Fin (r + 1) → ℝ}
    (ho : IsOptimal S x_E y v e) (hV : ∀ i, V i ∈ fluxCone S.N Set.univ)
    (hobj : ∀ i, V i (Fin.last r) = 1) (c : Fin a → ℝ)
    (hc : c ∈ coefficientPolyhedron (modeCost S x_E x_I V)) : ∑ i, c i ≤ v (Fin.last r) := by
  rw [← objective_eq_sum hobj]
  exact ho.2 x_I _ _ (feasible_of_coefficients hV hc)

private theorem vertex_realization {v e : Fin (r + 1) → ℝ} (ho : IsOptimal S x_E x_I v e)
    (hV : ∀ i, V i ∈ fluxCone S.N Set.univ) (hobj : ∀ i, V i (Fin.last r) = 1)
    (hU : ∀ i, U i ∈ fluxCone S.N Set.univ) (hzero : ∀ i, U i (Fin.last r) = 0)
    (hgen : ∃ c₀ : Fin a → ℝ, ∃ z : Fin b → ℝ, (∀ i, 0 ≤ c₀ i) ∧ (∀ i, 0 ≤ z i) ∧
      v = modeCombination V c₀ + modeCombination U z)
    (hvertex : ∃ c, IsLPOptimal (modeCost S x_E x_I V) c ∧
      c ∈ (coefficientPolyhedron (modeCost S x_E x_I V)).extremePoints ℝ) :
    ∃ c, IsLPOptimal (modeCost S x_E x_I V) c ∧
      c ∈ (coefficientPolyhedron (modeCost S x_E x_I V)).extremePoints ℝ ∧
      (∑ i, c i) = v (Fin.last r) ∧
      IsOptimal S x_E x_I (modeCombination V c) (enzymeLevels S x_E x_I (modeCombination V c)) := by
  obtain ⟨c₀, z, hc₀, hz, hv⟩ := hgen
  obtain ⟨c, hc, he⟩ := hvertex
  refine ⟨c, hc, he, ?_⟩
  have hle : modeCombination V c₀ ≤ v := by
    rw [hv]
    exact le_add_of_nonneg_right fun j => (combination_mem hU hz).2 j (Set.mem_univ j)
  have hlast : v (Fin.last r) = ∑ i, c₀ i := by simp [hv, modeCombination, hobj, hzero]
  have heq := le_antisymm (coefficient_bound ho hV hobj c hc.1)
    (hlast.trans_le (hc.2 c₀ (coefficients_of_feasible ho.1 hc₀ hle)))
  refine ⟨heq, feasible_of_coefficients hV hc.1, fun y v' e' hf => ?_⟩
  rw [objective_eq_sum hobj, heq]
  exact ho.2 y v' e' hf

/-- At any globally optimal internal concentrations, the coefficient LP has a vertex optimum
with the same objective value and a globally optimal kinetic realization. Every vertex optimum
uses at most `K` elementary modes with pairwise distinct cost vectors. If it uses exactly `K`,
every pool inequality is an equality. If the globally optimal EFM coefficient combination is
unique, every globally optimal flux has such a sparse, non-equivalent representation.

`hV`, `hU`, and `hgenerate` specify a finite generating family of elementary rays of the
irreversible flux cone: objective-carrying modes are normalized to one, while objective-zero
modes are retained separately. The latter may be discarded for vertex attainment because
weights and fluxes are nonnegative; uniqueness concerns the full combination, including them.
`hattained` explicitly assumes a global maximum exists. Arbitrary positive saturation functions
do not imply its existence. No sparsity or pool-activation assertion is made for general
non-vertex optima. Equality of cost vectors at the chosen concentrations is EFM equivalence.

Sources: D. H. de Groot, C. van Boxtel, R. Planqué, F. J. Bruggeman, and B. Teusink,
"The number of active metabolic pathways is bounded by the number of cellular constraints at
maximal metabolic rates", PLoS Computational Biology 15 (2019), e1006858, Eqs. (1)–(9),
Definition 1, Theorem 1 and Corollary 2, https://doi.org/10.1371/journal.pcbi.1006858;
M. T. Wortel, H. Peters, J. Hulshof, B. Teusink, and F. J. Bruggeman, "Metabolic states with
maximal specific rate carry flux through an elementary flux mode", FEBS Journal 281 (2014),
1547–1555, https://doi.org/10.1111/febs.12722. -/
public theorem optimalFlux_uses_at_most_enzymeConstraints
    (m r K a b : ℕ) (X_E X_I : Type*) (S : EnzymeModel m r K X_E X_I) (x_E : X_E)
    (V : Fin a → Fin (r + 1) → ℝ) (U : Fin b → Fin (r + 1) → ℝ)
    (hV : ∀ i, IsElementaryMode (fluxCone S.N Set.univ) (V i) ∧ V i (Fin.last r) = 1)
    (hU : ∀ i, IsElementaryMode (fluxCone S.N Set.univ) (U i) ∧ U i (Fin.last r) = 0)
    (hgenerate : ∀ v ∈ fluxCone S.N Set.univ,
      ∃ c : Fin a → ℝ, ∃ z : Fin b → ℝ,
        (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ z i) ∧
          v = modeCombination V c + modeCombination U z)
    (hattained : ∃ x_I v e, IsOptimal S x_E x_I v e) :
    let d := fun x_I => modeCost S x_E x_I V
    (∀ x_I v e, IsOptimal S x_E x_I v e →
      ∃ c : Fin a → ℝ,
        IsLPOptimal (d x_I) c ∧
        c ∈ (coefficientPolyhedron (d x_I)).extremePoints ℝ ∧
        (∑ i, c i) = v (Fin.last r) ∧
        IsOptimal S x_E x_I (modeCombination V c)
          (enzymeLevels S x_E x_I (modeCombination V c))) ∧
    (∀ x_I c, IsLPOptimal (d x_I) c →
      c ∈ (coefficientPolyhedron (d x_I)).extremePoints ℝ →
      (positiveSupport c).card ≤ K ∧
      (positiveSupport c : Set (Fin a)).Pairwise (fun i j => d x_I i ≠ d x_I j) ∧
      ((positiveSupport c).card = K → ∀ k, ∑ i, d x_I i k * c i = 1)) ∧
    ((∃! p : (Fin a → ℝ) × (Fin b → ℝ), IsOptimalCombination S x_E V U p) →
      ∀ x_I v e, IsOptimal S x_E x_I v e →
      ∃ c : Fin a → ℝ,
        v = modeCombination V c ∧
        IsLPOptimal (d x_I) c ∧
        c ∈ (coefficientPolyhedron (d x_I)).extremePoints ℝ ∧
        (positiveSupport c).card ≤ K ∧
        (positiveSupport c : Set (Fin a)).Pairwise (fun i j => d x_I i ≠ d x_I j)) := by
  obtain ⟨y, v₀, e₀, h₀⟩ := hattained
  have hmem := fun i => (hV i).1.1
  have hobj := fun i => (hV i).2
  have vertexAt (x_I : X_I) := exists_vertex (modeCost S x_E x_I V) (v₀ (Fin.last r))
    (coefficient_bound h₀ hmem hobj)
  have realize (x_I : X_I) (v e) (ho : IsOptimal S x_E x_I v e) :=
    vertex_realization ho hmem hobj (fun i => (hU i).1.1) (fun i => (hU i).2)
      (hgenerate v ho.1.1) (vertexAt x_I)
  refine ⟨realize, fun _ _ _ he => vertex_support he, ?_⟩
  intro huniq x_I v e ho
  obtain ⟨c, hc, he, _, hreal⟩ := realize x_I v e ho
  obtain ⟨u, z, hu, hz, hv⟩ := hgenerate v ho.1.1
  have hzero : modeCombination U 0 = 0 := by ext j; simp [modeCombination]
  have hfull : IsOptimalCombination S x_E V U (u, z) := by
    refine ⟨hu, hz, x_I, ?_⟩
    simpa only [← hv, feasible_levels ho.1] using ho
  have hsparse : IsOptimalCombination S x_E V U (c, 0) := by
    exact ⟨hc.1.1, fun _ => le_rfl, x_I, by simpa only [hzero, add_zero] using hreal⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq.unique hfull hsparse)
  exact ⟨u, by simpa only [hzero, add_zero] using hv, hc, he,
    (vertex_support he).1, (vertex_support he).2.1⟩

end WantedExt.Biology.EnzymeConstraintsWanted
