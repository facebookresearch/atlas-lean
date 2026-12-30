/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Biology.ComputationalBiology.GeneralMarkovFlattening
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbUnrooted
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import MathlibExt.Combinatorics.SimpleGraph.TreeTripod

/-!
# Identifying a tree and its transition matrices from the leaf law

Suppose two tree Markov fields satisfy `SatisfiesChangConditions` for a common class
reconstructible from rows. If their leaf laws agree, there is a graph isomorphism that
fixes the leaf labels and matches every directed edge transition matrix.

## References

* [J. T. Chang, *Full reconstruction of Markov models on evolutionary trees:
  identifiability and consistency* (§2, §4, definition of reconstructibility from rows and
  Theorem 4.1)][chang1996reconstruction] (not read; unverified).
-/

public section

namespace WantedExt.Biology.ComputationalBiology.GeneralMarkovIdentifiabilityWanted

open WantedExt.Biology.ComputationalBiology.GeneralMarkovFlatteningWanted
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

variable {X K : Type} [Fintype K] [DecidableEq K]

/-- `μ`, a distribution of the states at all nodes of `T`, is a **Markov random field on the
tree** in root form: for some node `m`, a probability vector at `m` and Markov matrices on the
edges directed away from `m` multiply to `μ`. -/
@[expose]
def IsTreeMarkovField (T : UnrootedPhyloTree X) (μ : (T.V → K) → ℝ) : Prop :=
  ∃ (m : T.V) (π : K → ℝ) (M : T.V → T.V → Matrix K K ℝ),
    IsStochastic T.G m π M ∧ μ = treeJoint T.G m π M

open Classical in
/-- The marginal `π^s(i) = P{X_s = i}`. -/
@[expose]
noncomputable def marginal {V : Type} [Fintype V] (μ : (V → K) → ℝ) (s : V) (i : K) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : V → K => σ s = i), μ σ

open Classical in
/-- The transition from vertex `r` to vertex `s`, not necessarily adjacent. Entry `(i, j)`
is the joint mass of states `i` at `r` and `j` at `s` divided by the marginal mass of `i`
at `r`. A zero denominator gives a zero row. -/
@[expose]
noncomputable def transition {V : Type} [Fintype V] (μ : (V → K) → ℝ) (r s : V) :
    Matrix K K ℝ :=
  fun i j => (∑ σ ∈ Finset.univ.filter (fun σ : V → K => σ r = i ∧ σ s = j), μ σ) /
    marginal μ r i

open Classical in
/-- The joint distribution of the states at the terminal nodes: the probability that the leaf of
each taxon `x` has state `u x`. -/
@[expose]
noncomputable def terminalDist (T : UnrootedPhyloTree X) (μ : (T.V → K) → ℝ) (u : X → K) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : T.V → K => ∀ x, σ (T.label x) = u x), μ σ

/-- A class of matrices is **reconstructible from rows**: no nontrivial row permutation of a
member is a member. -/
@[expose]
def ReconstructibleFromRows (𝓜 : Set (Matrix K K ℝ)) : Prop :=
  ∀ M ∈ 𝓜, ∀ R : Equiv.Perm K, R ≠ 1 → M.submatrix R id ∉ 𝓜

/-- For the field `μ` on `T`, at least one vertex has strictly positive marginal mass for
every state. On each edge, both directed transition matrices belong to `𝓜`, have nonzero
determinant and are not permutation matrices.

Source: [J. T. Chang, *Full reconstruction of Markov models on evolutionary trees:
identifiability and consistency* (Theorem 4.1)][chang1996reconstruction] (not read; unverified). -/
@[expose]
def SatisfiesChangConditions (T : UnrootedPhyloTree X) (μ : (T.V → K) → ℝ)
    (𝓜 : Set (Matrix K K ℝ)) : Prop :=
  (∃ m, ∀ i, 0 < marginal μ m i) ∧
    ∀ r s, T.G.Adj r s → IsUnit (transition μ r s).det ∧
      (∀ R : Equiv.Perm K, transition μ r s ≠ R.permMatrix ℝ) ∧ transition μ r s ∈ 𝓜

open SimpleGraph Finset Matrix

variable {T T' : UnrootedPhyloTree X} {μ : (T.V → K) → ℝ} {μ' : (T'.V → K) → ℝ}
  {𝓜 : Set (Matrix K K ℝ)}

/-! ### Betweenness and medians -/

section Paths

variable {V : Type} {G : SimpleGraph V} {a b c m : V}

private def Via (G : SimpleGraph V) (a m b : V) : Prop :=
  ∀ p : G.Walk a b, m ∈ p.support

private theorem Via.symm (h : Via G a m b) : Via G b m a := fun p => by
  simpa using h p.reverse

private theorem Via.split (h : Via G a m b) (x : V) : Via G a m x ∨ Via G b m x := by
  by_cases ha : Via G a m x
  · exact .inl ha
  obtain ⟨p, hp⟩ := not_forall.mp ha
  exact .inr (Via.symm fun q => ((p.mem_support_append_iff q).mp (h _)).resolve_left hp)

private theorem via_of_path (hG : G.IsTree) {p : G.Walk a b} (hp : p.IsPath)
    (hm : m ∈ p.support) : Via G a m b := by
  classical
  intro q
  apply q.support_toPath_subset_support
  rw [(hG.isAcyclic.subsingleton_path a b).elim q.toPath ⟨p, hp⟩]
  exact hm

private theorem exists_median (hG : G.IsTree) (a b c : V) :
    ∃ m, Via G a m b ∧ Via G a m c ∧ Via G b m c := by
  classical
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath a b
  obtain ⟨q, hq⟩ := hG.connected.exists_isPath a c
  obtain ⟨r, hr⟩ := hG.connected.exists_isPath b c
  let P := {v | v ∈ p.support}
  let Q := {v | v ∈ q.support}
  let R := {v | v ∈ r.support}
  have conn : ∀ S ∈ ({P, Q, R} : Finset (Set V)), (G.induce S).Connected := by
    simp only [mem_insert, mem_singleton]
    rintro _ (rfl | rfl | rfl)
    · exact p.connected_induce_support
    · exact q.connected_induce_support
    · exact r.connected_induce_support
  have pair : ∀ S ∈ ({P, Q, R} : Finset (Set V)), ∀ U ∈ ({P, Q, R} : Finset (Set V)),
      (S ∩ U).Nonempty := by
    simp only [mem_insert, mem_singleton]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;>
      first | exact ⟨a, Walk.start_mem_support _, Walk.start_mem_support _⟩
            | exact ⟨b, p.end_mem_support, r.start_mem_support⟩
            | exact ⟨b, r.start_mem_support, p.end_mem_support⟩
            | exact ⟨c, Walk.end_mem_support _, Walk.end_mem_support _⟩
  obtain ⟨m, hm⟩ := hG.exists_forall_mem_of_pairwise_inter_nonempty _ conn pair
  exact ⟨m, via_of_path hG hp (hm P (by simp)), via_of_path hG hq (hm Q (by simp)),
    via_of_path hG hr (hm R (by simp))⟩

private theorem via_of_disconnected (h : ¬(G.deleteIncidenceSet m).Reachable a b) :
    Via G a m b := by
  intro p
  by_contra hp
  apply h
  clear h
  induction p with
  | nil => exact .refl _
  | @cons u v w huv p ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hp
    have hstep : (G.deleteIncidenceSet m).Adj u v :=
      deleteIncidenceSet_adj.mpr ⟨huv, Ne.symm hp.1, fun e => hp.2 (e ▸ p.start_mem_support)⟩
    exact hstep.reachable.trans (ih hp.2)

private theorem leaf_median (T : UnrootedPhyloTree X) (m : T.V) :
    ∃ a b c : X, Via T.G (T.label a) m (T.label b) ∧ Via T.G (T.label a) m (T.label c) ∧
      Via T.G (T.label b) m (T.label c) := by
  by_cases hm : m ∈ Set.range T.label
  · obtain ⟨x, rfl⟩ := hm
    exact ⟨x, x, x, Walk.start_mem_support, Walk.start_mem_support, Walk.start_mem_support⟩
  obtain ⟨l, -, hl, hs⟩ := StatMech.Percolation.ftt_finite_tree_tripod T.G T.isTree
    (T.three_le_degree m hm)
  obtain ⟨a, ha⟩ := (T.degree_eq_one_iff _).mp (hl 0)
  obtain ⟨b, hb⟩ := (T.degree_eq_one_iff _).mp (hl 1)
  obtain ⟨c, hc⟩ := (T.degree_eq_one_iff _).mp (hl 2)
  refine ⟨a, b, c, ?_⟩
  rw [ha, hb, hc]
  exact ⟨via_of_disconnected (hs 0 1 (by decide)), via_of_disconnected (hs 0 2 (by decide)),
    via_of_disconnected (hs 1 2 (by decide))⟩

private theorem first_step (hG : G.IsTree) (hne : a ≠ b) :
    ∃ c, G.Adj a c ∧ Via G a c b ∧ G.dist c b < G.dist a b := by
  obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist a b
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ c _ hac p =>
    refine ⟨c, hac, via_of_path hG hp (by simp), ?_⟩
    rw [← hlen, Walk.length_cons]
    exact Nat.lt_succ_of_le (G.dist_le p)

private theorem adj_iff_via (hG : G.IsTree) (a b : V) :
    G.Adj a b ↔ a ≠ b ∧ ∀ m, Via G a m b → m = a ∨ m = b := by
  constructor
  · exact fun h => ⟨h.ne, fun m hm => by simpa using hm (.cons h .nil)⟩
  · rintro ⟨hne, h⟩
    obtain ⟨c, hc, hv, -⟩ := first_step hG hne
    rwa [← (h c hv).resolve_left hc.ne']

end Paths

/-! ### Conditioning at a separating vertex -/

private structure Model (T : UnrootedPhyloTree X) (μ : (T.V → K) → ℝ)
    (𝓜 : Set (Matrix K K ℝ)) : Prop where
  field : IsTreeMarkovField T μ
  conditions : SatisfiesChangConditions T μ 𝓜

private theorem Model.nonneg (h : Model T μ 𝓜) (σ : T.V → K) : 0 ≤ μ σ := by
  classical
  obtain ⟨r, π, M, hs, he⟩ := h.field
  rw [he, treeJoint]
  exact mul_nonneg (hs.1 _) (prod_nonneg fun e he' => (hs.2.2 _ _ (mem_filter.mp he').2).1 _ _)

private theorem Model.pos (h : Model T μ 𝓜) (a : T.V) (i : K) : 0 < marginal μ a i := by
  refine lt_of_le_of_ne (sum_nonneg fun σ _ => h.nonneg σ) fun hz => ?_
  obtain ⟨r, hr⟩ := h.conditions.1
  by_cases he : a = r
  · exact (hr i).ne (he ▸ hz)
  obtain ⟨b, hb, -⟩ := first_step T.isTree he
  apply (h.conditions.2 _ _ hb).1.ne_zero
  exact det_eq_zero_of_row_eq_zero i fun j => by simp [transition, ← hz]

private theorem Model.stochastic (h : Model T μ 𝓜) (a b : T.V) :
    transition μ a b ∈ rowStochastic ℝ K := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i _ => div_nonneg (sum_nonneg fun σ _ => h.nonneg σ) (h.pos a i).le, ?_⟩
  intro i
  simp only [transition, ← Finset.sum_div, ← Finset.filter_filter, sum_fiberwise]
  exact div_self (h.pos a i).ne'

private theorem Model.self (h : Model T μ 𝓜) (a : T.V) : transition μ a a = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [transition, marginal, one_apply] using div_self (h.pos a i).ne'
  have no (σ : T.V → K) : ¬ (σ a = i ∧ σ a = j) := fun e => hij (e.1.symm.trans e.2)
  simp [transition, hij, no]

open Classical in
private noncomputable def mix (G : SimpleGraph T.V) (m b : T.V) (σ τ : T.V → K) (x : T.V) : K :=
  if Via G x m b then σ x else τ x

omit [Fintype K] [DecidableEq K] in
private theorem mix_end (m b : T.V) {σ τ : T.V → K} (h : σ m = τ m) :
    mix T.G m b σ τ b = τ b := by
  unfold mix
  split
  · rename_i hv
    have he : m = b := by simpa using hv .nil
    exact he ▸ h
  · rfl

private theorem via_step {a b m x : T.V} (hadj : T.G.Adj a x) (ha : Via T.G a m b)
    (hne : a ≠ m) : Via T.G x m b := by
  intro p
  exact (List.mem_cons.mp (ha (.cons hadj p))).resolve_left (Ne.symm hne)

-- Exchange the branch of b in two configurations that agree at m. Each edge factor
-- stays put or is interchanged with its counterpart, even when a factor is zero.
omit [DecidableEq K] in
private theorem mix_weight (hf : IsTreeMarkovField T μ) (m b : T.V) (σ τ : T.V → K)
    (hm : σ m = τ m) : μ σ * μ τ = μ (mix T.G m b σ τ) * μ (mix T.G m b τ σ) := by
  classical
  obtain ⟨r, π, M, _, rfl⟩ := hf
  simp only [treeJoint, mul_mul_mul_comm (π _), ← prod_mul_distrib]
  congr 1
  · by_cases hr : Via T.G r m b <;> simp [mix, hr, mul_comm]
  apply prod_congr rfl
  rintro ⟨a, x⟩ he
  have hadj := (mem_filter.mp he).2.1
  by_cases ha : Via T.G a m b
  · by_cases hx : Via T.G x m b
    · simp [mix, ha, hx]
    have h : a = m := by_contra fun hn => hx (via_step hadj ha hn)
    subst a
    simp [mix, ha, hx, hm, mul_comm]
  by_cases hx : Via T.G x m b
  · have h : x = m := by_contra fun hn => ha (via_step hadj.symm hx hn)
    subst x
    simp [mix, ha, hx, hm, mul_comm]
  simp [mix, ha, hx, mul_comm]

open Classical in
private theorem Model.condition (h : Model T μ 𝓜) (m b : T.V) (i j : K)
    (P : (T.V → K) → Prop) [DecidablePred P]
    (hP : ∀ σ τ, P σ → P (mix T.G m b σ τ)) :
    (∑ σ ∈ univ.filter (fun σ : T.V → K => P σ ∧ σ m = i ∧ σ b = j), μ σ) =
      (∑ σ ∈ univ.filter (fun σ : T.V → K => P σ ∧ σ m = i), μ σ) * transition μ m b i j := by
  rw [transition, ← mul_div_assoc, eq_div_iff (h.pos m i).ne', marginal,
    sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
  let f := fun t : (T.V → K) × (T.V → K) => (mix T.G m b t.1 t.2, mix T.G m b t.2 t.1)
  have inv (t) : f (f t) = t := by
    apply Prod.ext <;> funext v <;> by_cases hv : Via T.G v m b <;> simp [f, mix, hv]
  have hstart : Via T.G m m b := Walk.start_mem_support
  refine sum_bij' (fun t _ => f t) (fun t _ => f t) ?_ ?_ (fun t _ => inv t) (fun t _ => inv t) ?_
  · rintro ⟨σ, τ⟩ ht
    simp only [mem_product, mem_filter, mem_univ, true_and] at ht ⊢
    obtain ⟨⟨hp, hσ, hj⟩, hτ⟩ := ht
    exact ⟨⟨hP σ τ hp, by simp [f, mix, hstart, hσ]⟩, by simp [f, mix, hstart, hτ],
      (mix_end m b (hτ.trans hσ.symm)).trans hj⟩
  · rintro ⟨σ, τ⟩ ht
    simp only [mem_product, mem_filter, mem_univ, true_and] at ht ⊢
    obtain ⟨⟨hp, hσ⟩, hτ, hj⟩ := ht
    exact ⟨⟨hP σ τ hp, by simp [f, mix, hstart, hσ], (mix_end m b (hσ.trans hτ.symm)).trans hj⟩,
      by simp [f, mix, hstart, hτ]⟩
  · rintro ⟨σ, τ⟩ ht
    simp only [mem_product, mem_filter, mem_univ, true_and] at ht
    exact mix_weight h.field m b σ τ (ht.1.2.1.trans ht.2.symm)

open Classical in
private theorem Model.expand (h : Model T μ 𝓜) (m b : T.V) (j : K)
    (P : (T.V → K) → Prop) [DecidablePred P]
    (hP : ∀ σ τ, P σ → P (mix T.G m b σ τ)) :
    (∑ σ ∈ univ.filter (fun σ : T.V → K => P σ ∧ σ b = j), μ σ) =
      ∑ i, (∑ σ ∈ univ.filter (fun σ : T.V → K => P σ ∧ σ m = i), μ σ) * transition μ m b i j := by
  rw [← sum_fiberwise _ (fun σ : T.V → K => σ m)]
  refine sum_congr rfl fun i _ => ?_
  rw [← h.condition m b i j P hP]
  refine sum_congr ?_ fun _ _ => rfl
  ext
  simp [and_comm, and_left_comm]

private theorem Model.via (h : Model T μ 𝓜) {a m b : T.V} (hab : Via T.G a m b) :
    transition μ a b = transition μ a m * transition μ m b := by
  ext i j
  rw [transition, h.expand m b j (fun σ => σ a = i) (by simp [mix, hab]), Finset.sum_div]
  simp only [Matrix.mul_apply, transition, div_mul_eq_mul_div]

private theorem Model.unit (h : Model T μ 𝓜) (a b : T.V) : IsUnit (transition μ a b) := by
  by_cases he : a = b
  · rw [he, h.self]; exact isUnit_one
  obtain ⟨c, hadj, hv, hd⟩ := first_step T.isTree he
  rw [h.via hv]
  exact ((isUnit_iff_isUnit_det _).mpr (h.conditions.2 a c hadj).1).mul (h.unit c b)
termination_by T.G.dist a b

-- The (i,j) entry retains the event that the third vertex c has state k.
open Classical in
private noncomputable def slice {V : Type} [Fintype V] (p : (V → K) → ℝ) (a b c : V) (k : K) :
    Matrix K K ℝ := fun i j =>
  (∑ σ ∈ univ.filter (fun σ : V → K => (σ a = i ∧ σ c = k) ∧ σ b = j), p σ) / marginal p a i

private theorem Model.slice_eq (h : Model T μ 𝓜) {a m b c : T.V} (hab : Via T.G a m b)
    (hac : Via T.G a m c) (hbc : Via T.G b m c) (k : K) :
    slice μ a b c k = transition μ a m * diagonal (fun i => transition μ m c i k) *
      transition μ m b := by
  classical
  ext i j
  rw [slice, h.expand m b j (fun σ => σ a = i ∧ σ c = k)
    (by simp [mix, hab, hbc.symm]), Finset.sum_div, Matrix.mul_apply]
  refine sum_congr rfl fun t _ => ?_
  have eq : (∑ σ ∈ univ.filter (fun σ : T.V → K => (σ a = i ∧ σ c = k) ∧ σ m = t), μ σ) =
      (∑ σ ∈ univ.filter (fun σ : T.V → K => σ a = i ∧ σ m = t), μ σ) * transition μ m c t k := by
    rw [← h.condition m c t k (fun σ => σ a = i) (by simp [mix, hac])]
    refine sum_congr ?_ fun _ _ => rfl
    ext
    simp [and_left_comm, and_comm]
  rw [eq, mul_diagonal]
  simp only [transition, div_mul_eq_mul_div]

/-! ### Observable probabilities -/

open Classical in
omit [DecidableEq K] in
private theorem observable (heq : terminalDist T μ = terminalDist T' μ') (P : (X → K) → Prop)
    [DecidablePred P] :
    (∑ σ ∈ univ.filter (fun σ : T.V → K => P (σ ∘ T.label)), μ σ) =
      ∑ σ ∈ univ.filter (fun σ : T'.V → K => P (σ ∘ T'.label)), μ' σ := by
  have : Finite X := Finite.of_injective T.label T.label_injective
  let _ := Fintype.ofFinite X
  have obs (U : UnrootedPhyloTree X) (p : (U.V → K) → ℝ) :
      (∑ σ ∈ univ.filter (fun σ : U.V → K => P (σ ∘ U.label)), p σ) =
        ∑ u ∈ univ.filter P, terminalDist U p u := by
    rw [← sum_fiberwise_of_maps_to (t := univ.filter P) (g := fun σ : U.V → K => σ ∘ U.label)
      (fun σ hσ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2⟩)]
    refine sum_congr rfl fun u hu => sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [mem_filter, mem_univ, true_and, ← Function.comp_apply (f := σ) (g := U.label),
      ← funext_iff]
    exact and_iff_right_of_imp fun e => e.symm ▸ (mem_filter.mp hu).2
  rw [obs T μ, obs T' μ', heq]

private theorem observed_transition (heq : terminalDist T μ = terminalDist T' μ') (a b : X) :
    transition μ (T.label a) (T.label b) = transition μ' (T'.label a) (T'.label b) := by
  ext i j
  exact congrArg₂ (· / ·) (observable heq fun u => u a = i ∧ u b = j)
    (observable heq fun u => u a = i)

private theorem observed_slice (heq : terminalDist T μ = terminalDist T' μ') (a b c : X) (k : K) :
    slice μ (T.label a) (T.label b) (T.label c) k =
      slice μ' (T'.label a) (T'.label b) (T'.label c) k := by
  ext i j
  exact congrArg₂ (· / ·) (observable heq fun u => (u a = i ∧ u c = k) ∧ u b = j)
    (observable heq fun u => u a = i)

/-! ### Two ways to recognise a permutation matrix -/

private theorem row_inj {A : Matrix K K ℝ} (h : IsUnit A) : Function.Injective A := by
  intro i j hij
  exact by_contra fun hn => ((isUnit_iff_isUnit_det _).mp h).ne_zero (det_zero_of_row_eq hn hij)

private theorem perm_of_sparse {A : Matrix K K ℝ} (hu : IsUnit A) (hone : A *ᵥ 1 = 1)
    (hs : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) :
    ∃ R : Equiv.Perm K, A = R.permMatrix ℝ := by
  have hsum (i : K) : ∑ j, A i j = 1 := by simpa [mulVec, dotProduct] using congrFun hone i
  have hex (i : K) : ∃ j, A i j ≠ 0 := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero ((hsum i).trans_ne one_ne_zero)
    exact ⟨j, hj⟩
  choose f hf using hex
  have hrow (i j : K) : A i j = if f i = j then 1 else 0 := by
    split
    · subst j
      rw [← hsum i, sum_eq_single_of_mem (f i) (mem_univ _)]
      exact fun k _ hk => by_contra fun hn => hk (hs i k _ hn (hf i))
    · next h => exact by_contra fun hn => h (hs i _ j (hf i) hn)
  have inj : Function.Injective f := by
    intro i k hik
    exact row_inj hu (funext fun j => by rw [hrow, hrow, hik])
  let R : Equiv.Perm K := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨R, ?_⟩
  rw [← Matrix.mul_one (R.permMatrix ℝ), PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  change A i j = (1 : Matrix K K ℝ) (R i) j
  rw [Matrix.one_apply]
  exact hrow i j

-- Nonnegativity makes each off-diagonal summand of A B = I vanish. Every row of B
-- selected by row i of A is then supported on i alone, so at most one can be selected.
private theorem perm_of_stochastic_inverse {A B : Matrix K K ℝ}
    (ha : A ∈ rowStochastic ℝ K) (hb : B ∈ rowStochastic ℝ K) (he : A * B = 1) :
    ∃ R : Equiv.Perm K, A = R.permMatrix ℝ := by
  have hrow (i j : K) (hij : A i j ≠ 0) : B j = (1 : Matrix K K ℝ) i := by
    have hz (k : K) (hk : k ≠ i) : B j k = 0 := by
      have hsum : ∑ l, A i l * B l k = 0 := by
        rw [← Matrix.mul_apply, he, Matrix.one_apply, ite_eq_right hk.symm]
      have hzero := (sum_eq_zero_iff_of_nonneg fun l _ =>
        mul_nonneg (ha.1 i l) (hb.1 l k)).mp hsum j (mem_univ _)
      exact (mul_eq_zero.mp hzero).resolve_left hij
    funext k
    by_cases hk : k = i
    · subst k
      have hs := sum_row_of_mem_rowStochastic hb j
      rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ => hz k)] at hs
      simp [hs]
    rw [hz k hk, Matrix.one_apply, ite_eq_right (Ne.symm hk)]
  apply perm_of_sparse ((isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse he)) ha.2
  intro i j k hij hik
  exact row_inj ((isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse he))
    ((hrow i j hij).trans (hrow i k hik).symm)

-- Two factorizations of all slices give a change of basis S intertwining the diagonal
-- matrices for each state k. Distinct rows of C' force at most one nonzero per row of S.
private theorem perm_of_slices {A B C A' B' C' : Matrix K K ℝ}
    (ha : IsUnit A) (ha' : IsUnit A') (hb' : IsUnit B') (hc' : IsUnit C')
    (hs : A ∈ rowStochastic ℝ K) (hs' : A' ∈ rowStochastic ℝ K) (he : A * B = A' * B')
    (he' : ∀ k, A * diagonal (fun i => C i k) * B = A' * diagonal (fun i => C' i k) * B') :
    ∃ R : Equiv.Perm K, A' = A * R.permMatrix ℝ ∧ B = R.permMatrix ℝ * B' := by
  let S := A⁻¹ * A'
  have hA : A * S = A' := by
    unfold S
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ha), Matrix.one_mul]
  have hB : B = S * B' := ha.mul_left_cancel (by rw [← Matrix.mul_assoc, hA, he])
  have hS : S *ᵥ 1 = 1 := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr ha)
    rw [mulVec_mulVec, hA, hs'.2, hs.2]
  have hC (i j : K) (hij : S i j ≠ 0) : C i = C' j := by
    funext k
    have eq : diagonal (fun t => C t k) * S = S * diagonal (fun t => C' t k) := by
      apply ha.mul_left_cancel
      apply hb'.mul_right_cancel
      simpa only [hB, ← Matrix.mul_assoc, hA] using he' k
    have e := congrArg (fun M => M i j) eq
    simp only [diagonal_mul, mul_diagonal] at e
    exact mul_right_cancel₀ hij (e.trans (mul_comm _ _))
  obtain ⟨R, hR⟩ := perm_of_sparse ((isUnit_nonsing_inv_iff.mpr ha).mul ha') hS
    (fun i j l hj hl => row_inj hc' ((hC i j hj).symm.trans (hC i l hl)))
  exact ⟨R, hR ▸ hA.symm, hR ▸ hB⟩

/-! ### Matching the medians of corresponding leaf triples -/

-- At most one of the three branches can be missed on each side. Thus we can always
-- extend two paths past the matched vertices to leaves with a common label.
private theorem common_branch {m : T.V} {m' : T'.V} {a b c : X}
    (hab : Via T.G (T.label a) m (T.label b)) (hac : Via T.G (T.label a) m (T.label c))
    (hbc : Via T.G (T.label b) m (T.label c)) (hab' : Via T'.G (T'.label a) m' (T'.label b))
    (hac' : Via T'.G (T'.label a) m' (T'.label c))
    (hbc' : Via T'.G (T'.label b) m' (T'.label c)) (u : T.V) (u' : T'.V) :
    ∃ x, (x = a ∨ x = b ∨ x = c) ∧ Via T.G (T.label x) m u ∧ Via T'.G (T'.label x) m' u' := by
  by_cases ha : Via T.G (T.label a) m u
  · by_cases ha' : Via T'.G (T'.label a) m' u'
    · exact ⟨a, .inl rfl, ha, ha'⟩
    rcases hbc.split u with hb | hc
    · exact ⟨b, .inr (.inl rfl), hb, (hab'.split u').resolve_left ha'⟩
    · exact ⟨c, .inr (.inr rfl), hc, (hac'.split u').resolve_left ha'⟩
  rcases hbc'.split u' with hb | hc
  · exact ⟨b, .inr (.inl rfl), (hab.split u).resolve_left ha, hb⟩
  · exact ⟨c, .inr (.inr rfl), (hac.split u).resolve_left ha, hc⟩

private structure Matches (T : UnrootedPhyloTree X) (μ : (T.V → K) → ℝ)
    (T' : UnrootedPhyloTree X) (μ' : (T'.V → K) → ℝ) (m : T.V) (m' : T'.V) (R : Equiv.Perm K) :
    Prop where
  profile : ∀ x, transition μ m (T.label x) = R.permMatrix ℝ * transition μ' m' (T'.label x)
  beyond : ∀ u u', ∃ x, Via T.G u m (T.label x) ∧ Via T'.G u' m' (T'.label x)

private theorem match_vertex (h : Model T μ 𝓜) (h' : Model T' μ' 𝓜)
    (heq : terminalDist T μ = terminalDist T' μ') (m : T.V) :
    ∃ m' R, Matches T μ T' μ' m m' R := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := leaf_median T m
  obtain ⟨m', hab', hac', hbc'⟩ := exists_median T'.isTree (T'.label a) (T'.label b) (T'.label c)
  have e := observed_transition heq a b
  rw [h.via hab, h'.via hab'] at e
  have slices := observed_slice heq a b c
  simp only [h.slice_eq hab hac hbc, h'.slice_eq hab' hac' hbc'] at slices
  obtain ⟨R, hA, hB⟩ := perm_of_slices (h.unit _ _) (h'.unit _ _) (h'.unit _ _) (h'.unit _ _)
    (h.stochastic _ _) (h'.stochastic _ _) e slices
  -- A known inward transition identifies each outward one across the median, and conversely.
  let Inward (x : X) := transition μ' (T'.label x) m' = transition μ (T.label x) m * R.permMatrix ℝ
  let Outward (x : X) := transition μ m (T.label x) = R.permMatrix ℝ * transition μ' m' (T'.label x)
  have transfer (x y : X) (hv : Via T.G (T.label x) m (T.label y))
      (hv' : Via T'.G (T'.label x) m' (T'.label y)) : Inward x ↔ Outward y := by
    have exy := observed_transition heq x y
    rw [h.via hv, h'.via hv'] at exy
    constructor
    · intro hx
      apply (h.unit (T.label x) m).mul_left_cancel
      rw [exy, ← Matrix.mul_assoc, ← show _ = _ from hx]
    · intro hy
      apply (h'.unit m' (T'.label y)).mul_right_cancel
      rw [← exy, Matrix.mul_assoc, ← show _ = _ from hy]
  have hC := (transfer a c hac hac').mp hA
  have hb := (transfer b c hbc hbc').mpr hC
  have hc := (transfer c b hbc.symm hbc'.symm).mpr hB
  have common := common_branch hab hac hbc hab' hac' hbc'
  refine ⟨m', R, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx, hv, hv'⟩ := common (T.label y) (T'.label y)
    apply (transfer x y hv hv').mp
    rcases hx with rfl | rfl | rfl
    · exact hA
    · exact hb
    · exact hc
  · intro u u'
    obtain ⟨x, -, hv, hv'⟩ := common u u'
    exact ⟨x, hv.symm, hv'.symm⟩

variable {a b m : T.V} {a' b' m' : T'.V} {R S U : Equiv.Perm K}

private theorem Matches.symm (h : Matches T μ T' μ' a a' R) : Matches T' μ' T μ a' a R⁻¹ := by
  constructor
  · intro x
    rw [h.profile, ← Matrix.mul_assoc, ← permMatrix_mul, mul_inv_cancel, permMatrix_one,
      Matrix.one_mul]
  intro u' u
  obtain ⟨x, hx⟩ := h.beyond u u'
  exact ⟨x, hx.symm⟩

private theorem Matches.transport (ha : Matches T μ T' μ' a a' R)
    (hb : Matches T μ T' μ' b b' S) (h : Model T μ 𝓜) (h' : Model T' μ' 𝓜) :
    transition μ a b * S.permMatrix ℝ = R.permMatrix ℝ * transition μ' a' b' := by
  obtain ⟨x, hv, hv'⟩ := hb.beyond a a'
  apply (h'.unit b' (T'.label x)).mul_right_cancel
  rw [Matrix.mul_assoc, ← hb.profile, ← h.via hv, ha.profile, h'.via hv', Matrix.mul_assoc]

/-! ### Detecting detours and recovering adjacency -/

private theorem Model.eq_of_inverse (h : Model T μ 𝓜) {B : Matrix K K ℝ}
    (hs : B ∈ rowStochastic ℝ K) (he : transition μ a b * B = 1) : a = b := by
  by_contra hn
  obtain ⟨c, hac, hv, -⟩ := first_step T.isTree hn
  rw [h.via hv, Matrix.mul_assoc] at he
  obtain ⟨R, hR⟩ := perm_of_stochastic_inverse (h.stochastic a c)
    ((rowStochastic ℝ K).mul_mem (h.stochastic c b) hs) he
  exact (h.conditions.2 a c hac).2.1 R hR

-- A route from a to b via m backtracks from the median v to m and back. If its
-- transition is that of the direct path, the excursion has stochastic inverse.
private theorem Model.via_of_mul (h : Model T μ 𝓜)
    (he : transition μ a b = transition μ a m * transition μ m b) : Via T.G a m b := by
  obtain ⟨v, hab, ham, hbm⟩ := exists_median T.isTree a b m
  rw [h.via hab, h.via ham, h.via hbm.symm] at he
  have hinv : transition μ v m * transition μ m v = 1 := by
    apply (h.unit a v).mul_left_cancel
    apply (h.unit v b).mul_right_cancel
    simpa only [Matrix.mul_one, Matrix.mul_assoc] using he.symm
  rwa [← h.eq_of_inverse (h.stochastic _ _) hinv]

private theorem Matches.eq (ha : Matches T μ T' μ' a a' R) (hb : Matches T μ T' μ' b a' S)
    (h : Model T μ 𝓜) (h' : Model T' μ' 𝓜) : a = b := by
  apply h.eq_of_inverse (B := S.permMatrix ℝ * (R⁻¹).permMatrix ℝ)
    ((rowStochastic ℝ K).mul_mem permMatrix_mem_rowStochastic permMatrix_mem_rowStochastic)
  rw [← Matrix.mul_assoc, ha.transport hb h h', h'.self, Matrix.mul_one, ← permMatrix_mul,
    inv_mul_cancel, permMatrix_one]

private theorem Matches.via (ha : Matches T μ T' μ' a a' R) (hm : Matches T μ T' μ' m m' U)
    (hb : Matches T μ T' μ' b b' S) (h : Model T μ 𝓜) (h' : Model T' μ' 𝓜) (hv : Via T.G a m b) :
    Via T'.G a' m' b' := by
  have hu : IsUnit (R.permMatrix ℝ) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse (B := (R⁻¹).permMatrix ℝ)
      (by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]))
  apply h'.via_of_mul
  apply hu.mul_left_cancel
  rw [← ha.transport hb h h', h.via hv, Matrix.mul_assoc, hm.transport hb h h',
    ← Matrix.mul_assoc, ha.transport hm h h', Matrix.mul_assoc]

private theorem matched_iso (h : Model T μ 𝓜) (h' : Model T' μ' 𝓜)
    (heq : terminalDist T μ = terminalDist T' μ') :
    ∃ (e : T.G ≃g T'.G) (P : T.V → Equiv.Perm K), ∀ v, Matches T μ T' μ' v (e v) (P v) := by
  choose f P hf using match_vertex h h' heq
  have hinj : Function.Injective f := by
    intro a b he
    have hb := hf b
    rw [← he] at hb
    exact (hf a).eq hb h h'
  have hsurj : Function.Surjective f := by
    intro a'
    obtain ⟨a, _, ha⟩ := match_vertex h' h heq.symm a'
    exact ⟨a, (hf a).symm.eq ha h' h⟩
  have hadj (a b : T.V) : T'.G.Adj (f a) (f b) ↔ T.G.Adj a b := by
    rw [adj_iff_via T.isTree, adj_iff_via T'.isTree, hinj.ne_iff]
    apply and_congr_right
    intro _
    constructor
    · intro hall m hv
      exact (hall (f m) ((hf a).via (hf m) (hf b) h h' hv)).imp (fun e => hinj e) (fun e => hinj e)
    · intro hall m' hv
      obtain ⟨m, rfl⟩ := hsurj m'
      exact (hall m ((hf a).symm.via (hf m).symm (hf b).symm h' h hv)).imp
        (congrArg f) (congrArg f)
  exact ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {a b} => hadj a b⟩, P, hf⟩

/-- **Full identifiability of the general Markov model.** Consider two finite trees with the
same taxa labelling all leaves bijectively and all other degrees at least three. Each tree
carries a Markov field on the same finite state space. In each field some vertex has positive
probability for every state. For both directions of every edge in either tree, the transition
matrix is invertible, is not a permutation matrix and belongs to a common class `𝓜` in which
no nonidentity row permutation of a member belongs to the class. If the two laws on leaf
states agree, there is a label-preserving graph isomorphism matching every directed edge
transition matrix.

Source: [J. T. Chang, *Full reconstruction of Markov models on evolutionary trees:
identifiability and consistency* (Theorem 4.1)][chang1996reconstruction] (not read; unverified). -/
public theorem identifiable_of_reconstructibleFromRows (𝓜 : Set (Matrix K K ℝ))
    (h𝓜 : ReconstructibleFromRows 𝓜) (T T' : UnrootedPhyloTree X)
    (μ : (T.V → K) → ℝ) (μ' : (T'.V → K) → ℝ)
    (hμ : IsTreeMarkovField T μ) (hμ' : IsTreeMarkovField T' μ')
    (hc : SatisfiesChangConditions T μ 𝓜) (hc' : SatisfiesChangConditions T' μ' 𝓜)
    (heq : terminalDist T μ = terminalDist T' μ') :
    ∃ e : T.G ≃g T'.G, (∀ x, e (T.label x) = T'.label x) ∧
      ∀ r s, T.G.Adj r s → transition μ r s = transition μ' (e r) (e s) := by
  have h : Model T μ 𝓜 := ⟨hμ, hc⟩
  have h' : Model T' μ' 𝓜 := ⟨hμ', hc'⟩
  obtain ⟨e, P, hp⟩ := matched_iso h h' heq
  have leaf (x : X) : e (T.label x) = T'.label x ∧ (P (T.label x)).permMatrix ℝ = 1 := by
    have hx := (hp (T.label x)).profile x
    rw [h.self] at hx
    have he := h'.eq_of_inverse permMatrix_mem_rowStochastic (mul_eq_one_comm.mp hx.symm)
    rw [he, h'.self, Matrix.mul_one] at hx
    exact ⟨he, hx.symm⟩
  -- The state names are fixed at the leaves. Across an edge pointing towards an
  -- already fixed vertex, only rows can differ, and the class then fixes those too.
  have step (r s : T.V) (hadj : T.G.Adj r s) (hs : (P s).permMatrix ℝ = 1) :
      (P r).permMatrix ℝ = 1 := by
    have ht := (hp r).transport (hp s) h h'
    rw [hs, Matrix.mul_one, PEquiv.toMatrix_toPEquiv_mul] at ht
    have hr : P r = 1 := by
      by_contra hn
      apply h𝓜 _ (hc'.2 _ _ (e.map_rel_iff.mpr hadj)).2.2 (P r) hn
      rw [← ht]
      exact (hc.2 _ _ hadj).2.2
    rw [hr, permMatrix_one]
  have fixed (r : T.V) : (P r).permMatrix ℝ = 1 := by
    obtain ⟨x, -⟩ := leaf_median T r
    obtain ⟨p⟩ := T.isTree.connected r (T.label x)
    have along {a b : T.V} (q : T.G.Walk a b) (hb : (P b).permMatrix ℝ = 1) :
        (P a).permMatrix ℝ = 1 := by
      induction q with
      | nil => exact hb
      | cons hadj _ ih => exact step _ _ hadj (ih hb)
    exact along p (leaf x).2
  refine ⟨e, fun x => (leaf x).1, fun r s _ => ?_⟩
  simpa only [fixed, Matrix.mul_one, Matrix.one_mul] using (hp r).transport (hp s) h h'

end WantedExt.Biology.ComputationalBiology.GeneralMarkovIdentifiabilityWanted
