/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.Dynamics.SystemsBiology
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Laplacian dynamics and matrix-tree steady states of regulatory microstates

The Laplacian of nonnegative transition rates conserves mass along master-equation
trajectories. In-tree weights describe irreducible stationary distributions, individual
reversible edges give path products, and terminal components describe stationary support.

Source: T. Ahsendorf, F. Wong, R. Eils, J. Gunawardena, "A framework for modelling gene
regulation which accommodates non-equilibrium mechanisms", BMC Biology (2014), Results,
"Laplacian dynamics" (Eqs. 1–4), "At thermodynamic equilibrium" (Eqs. 5–6), "Away from
equilibrium" (Eq. 7), "Non-strongly connected graphs",
https://doi.org/10.1186/s12915-014-0102-4.
-/

@[expose] public section

namespace WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted

open Matrix Finset
open MathlibExt.Biology.Dynamics.SystemsBiology
open scoped BigOperators

/-- The rate matrix of the summed transition rates `W`: `Q i j = W i j` for `i ≠ j` and
`Q i i = -∑_{k ≠ i} W i k`. -/
noncomputable def rateMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : Matrix V V ℝ :=
  fun i j => if i = j then -∑ k ∈ Finset.univ.erase i, W i k else W i j

/-- The Laplacian `𝓛(G)` of the summed transition rates `W`: `𝓛 j i = W i j` for `j ≠ i` and
`𝓛 i i = -∑_{k ≠ i} W i k`. Parallel edges are summed in `W`. -/
noncomputable def laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : Matrix V V ℝ :=
  fun j i => if j = i then -∑ k ∈ Finset.univ.erase i, W i k else W i j

/-- The Laplacian is the transpose of the rate matrix: `𝓛(G) = Qᵀ`, so `𝓛(G) u = 0` is
`u Q = 0`. -/
theorem laplacian_eq_transpose_rateMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : laplacian W = (rateMatrix W)ᵀ := by
  ext j i
  by_cases h : j = i
  · subst h
    simp [laplacian, rateMatrix]
  · simp [laplacian, rateMatrix, h, Ne.symm h]

/-- `u` is a trajectory of the master equation `du/dt = 𝓛(G) u`: each coordinate has
derivative given by the Laplacian applied to the current distribution. -/
def IsMasterSolution {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (u : ℝ → V → ℝ) : Prop :=
  ∀ t j, HasDerivAt (fun s => u s j) ((laplacian W *ᵥ (u t)) j) t

/-- Every positive-rate edge has a positive-rate reverse edge. -/
def Reversible {V : Type*} (W : V → V → ℝ) : Prop :=
  ∀ i j, 0 < W i j → 0 < W j i

/-- A path of `n` positive-rate edges from `r` to `j`, as vertices `v 0, …, v n`. -/
def IsPath {V : Type*} (W : V → V → ℝ) (r j : V) (n : ℕ) (v : Fin (n + 1) → V) : Prop :=
  v 0 = r ∧ v (Fin.last n) = j ∧ ∀ k : Fin n, 0 < W (v k.castSucc) (v k.succ)

/-- The detailed-balance product `∏_{k} W(v_k, v_{k+1}) / W(v_{k+1}, v_k)` along a path. -/
noncomputable def pathWeight {V : Type*} (W : V → V → ℝ) (n : ℕ) (v : Fin (n + 1) → V) : ℝ :=
  ∏ k : Fin n, W (v k.castSucc) (v k.succ) / W (v k.succ) (v k.castSucc)

/-- `rev` pairs each directed edge with its reverse: it swaps endpoints and is an involution. -/
def IsEdgeReversal {V E : Type*} (src tgt : E → V) (rev : E → E) : Prop :=
  (∀ e, src (rev e) = tgt e) ∧ (∀ e, tgt (rev e) = src e) ∧ ∀ e, rev (rev e) = e

/-- For a finite edge type `E` and vertices with decidable equality, `rate` sums to `W` if for
all `i ≠ j`, `W i j` is the sum of `rate e` over the edges `e` from `i` to `j`.

Sources: Feliu and Wiuf (2012), §8, parallel edge labels after (8.4), doi:10.1137/110847305. -/
def IsSummedRates {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (rate : E → ℝ) (W : V → V → ℝ) : Prop :=
  ∀ i j, i ≠ j → W i j = ∑ e ∈ Finset.univ.filter (fun e => src e = i ∧ tgt e = j), rate e

/-- An edge-path of `n` edges from `r` to `j`: vertices `v 0, …, v n` with `v 0 = r` and
`v n = j`, each step `k` realized by the edge `e k` from `v k` to `v (k+1)`. -/
def IsEdgePath {V E : Type*} (src tgt : E → V) (r j : V) (n : ℕ)
    (v : Fin (n + 1) → V) (e : Fin n → E) : Prop :=
  v 0 = r ∧ v (Fin.last n) = j ∧
    ∀ k : Fin n, src (e k) = v k.castSucc ∧ tgt (e k) = v k.succ

/-- The detailed-balance product `∏_{k} rate(e_k) / rate(rev e_k)` along an edge-path. -/
noncomputable def edgePathWeight {E : Type*} (rate : E → ℝ) (rev : E → E)
    (n : ℕ) (e : Fin n → E) : ℝ :=
  ∏ k : Fin n, rate (e k) / rate (rev (e k))

/-- `i` and `j` reach each other through positive-rate edges: they lie in the same strongly
connected component. -/
def SameSCC {V : Type*} (W : V → V → ℝ) (i j : V) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < W a b) i j ∧
    Relation.ReflTransGen (fun a b => 0 < W a b) j i

/-- `C` is a strongly connected component: nonempty, pairwise mutually reachable, maximal. -/
def IsSCC {V : Type*} (W : V → V → ℝ) (C : Set V) : Prop :=
  C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, SameSCC W i j) ∧
    ∀ i ∈ C, ∀ k, SameSCC W i k → k ∈ C

/-- `C` is a terminal strongly connected component: an SCC with no positive-rate edge leaving it. -/
def IsTerminal {V : Type*} (W : V → V → ℝ) (C : Set V) : Prop :=
  IsSCC W C ∧ ∀ i ∈ C, ∀ k, 0 < W i k → k ∈ C

/-- The matrix-tree weight within `C` at `r`: for `r ∈ C`, the tree weight `treeWeight` at `r` of
the rate matrix `Q` restricted to `C` (its submatrix on the rows and columns of `C`), that is,
the sum over spanning in-trees `t` of `C` rooted at `r` of `∏_{i ∈ C, i ≠ r} Q i (t i)`; `0` for
`r ∉ C`. -/
noncomputable def treeWeightOn {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (C : Set V) (r : V) : ℝ := by
  classical
  exact if h : r ∈ C then
    treeWeight ((rateMatrix W).submatrix (Subtype.val : C → V) Subtype.val) ⟨r, h⟩ else 0

/-- The vector of a set `C` of microstates: the within-`C` tree weights `treeWeightOn` on `C` and
`0` elsewhere. -/
noncomputable def terminalBasis {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (C : Set V) : V → ℝ := by
  classical
  exact fun j => if j ∈ C then treeWeightOn W C j else 0

private theorem rate_off_diag {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) {i j : V} (h : i ≠ j) : rateMatrix W i j = W i j := by
  simp [rateMatrix, h]

private theorem rate_rows {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (i : V) : ∑ j, rateMatrix W i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [rateMatrix, ↓reduceIte]
  have h : ∑ j ∈ Finset.univ.erase i,
      (if i = j then -∑ k ∈ Finset.univ.erase i, W i k else W i j) =
      ∑ j ∈ Finset.univ.erase i, W i j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Ne.symm (Finset.ne_of_mem_erase hj)]
  rw [h, neg_add_cancel]

/-- For a finite vertex type with decidable equality and nonnegative real weights `W i j`,
`rateMatrix W` has nonnegative off-diagonal entries and each row sums to zero. Its diagonal is
minus the sum of outgoing off-diagonal weights; the input diagonal is ignored.

Sources: Feliu and Wiuf (2012), §2, the transpose of the labelled graph Laplacian,
https://doi.org/10.1137/110847305. -/
theorem rate_valid {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    ProbabilityTheory.IsRateMatrix (rateMatrix W) := by
  exact ⟨fun {i j} hij => by rw [rate_off_diag W hij]; exact hW i j, rate_rows W⟩

private theorem laplacian_columns {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (i : V) : ∑ j, laplacian W j i = 0 := by
  simpa only [laplacian_eq_transpose_rateMatrix W, Matrix.transpose_apply] using rate_rows W i

private theorem laplacian_vecMul {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (u : V → ℝ) : laplacian W *ᵥ u = u ᵥ* rateMatrix W := by
  rw [laplacian_eq_transpose_rateMatrix W, Matrix.mulVec_transpose]

private theorem laplacian_sum {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (u : V → ℝ) : ∑ j, (laplacian W *ᵥ u) j = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, laplacian_columns W, zero_mul]
  simp

private theorem mass_conserved {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (u : ℝ → V → ℝ) (hu : IsMasterSolution W u)
    (t₁ t₂ : ℝ) : ∑ j, u t₁ j = ∑ j, u t₂ j := by
  have hd (t : ℝ) : HasDerivAt (fun s => ∑ j, u s j) 0 t := by
    have hsum := laplacian_sum W (u t)
    simpa only [hsum] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hu t j)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t₁ t₂

private theorem irreducible_stationary {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hirr : IsIrreducible (rateMatrix W)) :
    (∀ j, 0 < treeWeight (rateMatrix W) j) ∧
    laplacian W *ᵥ treeWeight (rateMatrix W) = 0 ∧
    (∀ u, laplacian W *ᵥ u = 0 → ∃ c, ∀ j, u j = c * treeWeight (rateMatrix W) j) ∧
    ∃! u : V → ℝ, (∀ j, 0 < u j) ∧ ∑ j, u j = 1 ∧ laplacian W *ᵥ u = 0 ∧
      ∀ j, u j = treeWeight (rateMatrix W) j / ∑ k, treeWeight (rateMatrix W) k := by
  have hQ := rate_valid W hW
  have hp := treeWeight_pos hQ hirr
  have hk : laplacian W *ᵥ treeWeight (rateMatrix W) = 0 := by
    rw [laplacian_vecMul]
    exact treeWeight_vecMul_eq_zero hQ.sum_row
  refine ⟨hp, hk, ?_, ?_⟩
  · intro u hu
    rw [laplacian_vecMul] at hu
    obtain ⟨c, hc⟩ := eq_smul_treeWeight_of_vecMul_eq_zero hQ hirr hu
    exact ⟨c, fun j => by simpa using congrFun hc j⟩
  · let z := ∑ k, treeWeight (rateMatrix W) k
    have hz : 0 < z := Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty
    let p : V → ℝ := fun j => treeWeight (rateMatrix W) j / z
    refine ⟨p, ⟨fun j => div_pos (hp j) hz, ?_, ?_, fun _ => rfl⟩, ?_⟩
    · dsimp [p]
      rw [← Finset.sum_div]
      exact div_self hz.ne'
    · have he : p = z⁻¹ • treeWeight (rateMatrix W) := by
        ext j
        simp [p, div_eq_mul_inv, mul_comm]
      rw [he, Matrix.mulVec_smul, hk, smul_zero]
    · intro q hq
      funext j
      exact hq.2.2.2 j

private theorem detailed_path {V E : Type*} (src tgt : E → V) (rate : E → ℝ)
    (rev : E → E) (hrate : ∀ e, 0 < rate e) (rho : V → ℝ)
    (hbalance : ∀ e, rho (src e) * rate e = rho (tgt e) * rate (rev e))
    (n : ℕ) (v : Fin (n + 1) → V) (e : Fin n → E)
    (hstep : ∀ k, src (e k) = v k.castSucc ∧ tgt (e k) = v k.succ) :
    rho (v (Fin.last n)) = rho (v 0) * edgePathWeight rate rev n e := by
  induction n with
  | zero => simp [edgePathWeight]
  | succ n ih =>
    let v' : Fin (n + 1) → V := fun k => v k.castSucc
    let e' : Fin n → E := fun k => e k.castSucc
    have hs : ∀ k, src (e' k) = v' k.castSucc ∧ tgt (e' k) = v' k.succ := by
      intro k
      exact hstep k.castSucc
    have hi := ih v' e' hs
    have hb := hbalance (e (Fin.last n))
    rw [(hstep (Fin.last n)).1, (hstep (Fin.last n)).2] at hb
    have he : rho (v (Fin.last (n + 1))) =
        rho (v' (Fin.last n)) * (rate (e (Fin.last n)) / rate (rev (e (Fin.last n)))) := by
      rw [← mul_div_assoc]
      apply (eq_div_iff (hrate (rev (e (Fin.last n)))).ne').2
      simpa [v', mul_div_assoc] using hb.symm
    rw [he, hi]
    simp only [edgePathWeight, Fin.prod_univ_castSucc, e', v', Fin.castSucc_zero]
    ring

private theorem tree_characterization {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    IsIrreducible (rateMatrix W) ↔
      ∀ j, ∃ t, IsInTree j t ∧ ∀ i, i ≠ j → 0 < rateMatrix W i (t i) := by
  classical
  have hQ := rate_valid W hW
  constructor
  · intro hirr j
    have hn : ∀ t ∈ Finset.univ.filter (IsInTree j),
        ∀ i ∈ Finset.univ.erase j, 0 ≤ rateMatrix W i (t i) := by
      intro t ht i hi
      have hit : i ≠ t i := by
        intro he
        have htree := (Finset.mem_filter.mp ht).2
        obtain ⟨n, hn⟩ := htree.2 i
        rw [Function.iterate_fixed he.symm] at hn
        exact Finset.ne_of_mem_erase hi hn
      exact hQ.nonneg_of_ne hit
    have hp := treeWeight_pos hQ hirr j
    unfold treeWeight at hp
    obtain ⟨t, ht, hprod⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun t ht => Finset.prod_nonneg (hn t ht))).1 hp
    refine ⟨t, (Finset.mem_filter.mp ht).2, fun i hi => ?_⟩
    have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hne : rateMatrix W i (t i) ≠ 0 := by
      intro hz
      exact hprod.ne' (Finset.prod_eq_zero hmem hz)
    exact lt_of_le_of_ne (hn t ht i hmem) (Ne.symm hne)
  · intro htree i j
    obtain ⟨t, ht, hp⟩ := htree j
    have hiter (n : ℕ) : ∀ i, t^[n] i = j →
        Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < rateMatrix W a b) i j := by
      induction n with
      | zero => intro i hi; simpa using hi ▸ Relation.ReflTransGen.refl (a := i)
      | succ n ih =>
        intro i hi
        by_cases hij : i = j
        · subst i; exact Relation.ReflTransGen.refl
        · have hit : i ≠ t i := by
            intro he
            have hpos := hp i hij
            rw [← he] at hpos
            exact (not_lt_of_ge (hQ.diag_nonpos i)) hpos
          exact (Relation.ReflTransGen.single ⟨hit, hp i hij⟩).trans
            (ih (t i) (by simpa only [Function.iterate_succ_apply] using hi))
    obtain ⟨n, hn⟩ := ht.2 i
    exact hiter n i hn

private theorem terminal_disjoint {V : Type*} (W : V → V → ℝ) (C D : Set V)
    (hC : IsTerminal W C) (hD : IsTerminal W D) (hne : C ≠ D) : Disjoint C D := by
  rw [Set.disjoint_left]
  intro i hiC hiD
  apply hne
  apply Set.Subset.antisymm
  · intro j hj
    exact hD.1.2.2 i hiD j (hC.1.2.1 i hiC j hj)
  · intro j hj
    exact hC.1.2.2 i hiC j (hD.1.2.1 i hiD j hj)

private theorem reaches_terminal {V : Type*} [Finite V]
    (W : V → V → ℝ) (r : V) : ∃ C, IsTerminal W C ∧
      ∃ k ∈ C, Relation.ReflTransGen (fun a b => 0 < W a b) r k := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let R : V → Finset V := fun i => Finset.univ.filter
    (Relation.ReflTransGen (fun a b => 0 < W a b) i)
  have hr : r ∈ R r := Finset.mem_filter.mpr
    ⟨Finset.mem_univ r, Relation.ReflTransGen.refl⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (R r) (fun i => (R i).card) ⟨r, hr⟩
  have hback : ∀ l, Relation.ReflTransGen (fun a b => 0 < W a b) k l →
      Relation.ReflTransGen (fun a b => 0 < W a b) l k := by
    intro l hkl
    have hsub : R l ⊆ R k := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        hkl.trans (Finset.mem_filter.mp hj).2⟩
    have hl : l ∈ R r := Finset.mem_filter.mpr ⟨Finset.mem_univ l,
      (Finset.mem_filter.mp hk).2.trans hkl⟩
    have he : R l = R k := Finset.eq_of_subset_of_card_le hsub (hmin l hl)
    have hkk : k ∈ R k := Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, Relation.ReflTransGen.refl⟩
    exact (Finset.mem_filter.mp (he ▸ hkk)).2
  let C : Set V := {i | Relation.ReflTransGen (fun a b => 0 < W a b) k i}
  refine ⟨C, ⟨⟨⟨k, Relation.ReflTransGen.refl⟩, ?_, ?_⟩, ?_⟩,
    k, Relation.ReflTransGen.refl, (Finset.mem_filter.mp hk).2⟩
  · intro i hi j hj
    exact ⟨(hback i hi).trans hj, (hback j hj).trans hi⟩
  · intro i hi j hij
    exact hi.trans hij.1
  · intro i hi j hij
    exact hi.trans (Relation.ReflTransGen.single hij)

private theorem abs_stationary {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (u : V → ℝ)
    (hu : laplacian W *ᵥ u = 0) : laplacian W *ᵥ (fun i => |u i|) = 0 := by
  have hQ := rate_valid W hW
  have hn (j : V) : 0 ≤ (laplacian W *ᵥ (fun i => |u i|)) j := by
    have he := congrFun hu j
    rw [laplacian_vecMul] at he
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at he
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at he
    have hsum : ∑ i ∈ Finset.univ.erase j, u i * rateMatrix W i j =
        -(u j * rateMatrix W j j) := by linarith
    have htri := Finset.abs_sum_le_sum_abs (fun i => u i * rateMatrix W i j)
      (Finset.univ.erase j)
    have ha : ∑ i ∈ Finset.univ.erase j, |u i * rateMatrix W i j| =
        ∑ i ∈ Finset.univ.erase j, |u i| * rateMatrix W i j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_nonneg (hQ.nonneg_of_ne (Finset.ne_of_mem_erase hi))]
    rw [hsum, abs_neg, abs_mul, abs_of_nonpos (hQ.diag_nonpos j), ha] at htri
    rw [laplacian_vecMul]
    simp only [Matrix.vecMul, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    linarith
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).1
    (laplacian_sum W (fun i => |u i|))
  exact funext fun j => he j (Finset.mem_univ j)

open scoped Classical in
private theorem terminal_column {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (C : Set V)
    (hC : IsTerminal W C) (i : V) (hi : i ∈ C) :
    ∑ j ∈ Finset.univ.filter (fun j => j ∈ C), rateMatrix W i j = 0 := by
  classical
  rw [← rate_rows W i]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j _ hj
  have hjC : j ∉ C := by simpa using hj
  have hij : i ≠ j := fun he => hjC (he ▸ hi)
  rw [rate_off_diag W hij]
  exact le_antisymm (le_of_not_gt (fun hp => hjC (hC.2 i hi j hp))) (hW i j)

private theorem terminal_incoming {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (u : V → ℝ)
    (hu : laplacian W *ᵥ u = 0) (hn : ∀ i, 0 ≤ u i) (C : Set V)
    (hC : IsTerminal W C) (i j : V) (hi : i ∉ C) (hj : j ∈ C)
    (hij : 0 < W i j) : u i = 0 := by
  classical
  let s := Finset.univ.filter (fun j => j ∈ C)
  have hcoef (k : V) : 0 ≤ ∑ l ∈ s, rateMatrix W k l := by
    by_cases hk : k ∈ C
    · rw [terminal_column W hW C hC k hk]
    · apply Finset.sum_nonneg
      intro l hl
      have hlC := (Finset.mem_filter.mp hl).2
      rw [rate_off_diag W (fun he : k = l => hk (he.symm ▸ hlC))]
      exact hW k l
  have hsum : ∑ k, u k * (∑ l ∈ s, rateMatrix W k l) = 0 := by
    have he : ∑ l ∈ s, (laplacian W *ᵥ u) l = 0 := by simp [hu]
    rw [laplacian_vecMul] at he
    simp only [Matrix.vecMul, dotProduct] at he
    rw [Finset.sum_comm] at he
    simpa only [Finset.mul_sum] using he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (hn k) (hcoef k))).1 hsum i (Finset.mem_univ i)
  have hnon : ∀ l ∈ s, 0 ≤ rateMatrix W i l := by
    intro l hl
    have hlC := (Finset.mem_filter.mp hl).2
    rw [rate_off_diag W (fun he : i = l => hi (he.symm ▸ hlC))]
    exact hW i l
  have hp : 0 < ∑ l ∈ s, rateMatrix W i l := by
    apply (Finset.sum_pos_iff_of_nonneg hnon).2
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, ?_⟩
    rwa [rate_off_diag W (fun he : i = j => hi (he.symm ▸ hj))]
  exact (mul_eq_zero.mp hz).resolve_right hp.ne'

private theorem zero_predecessor {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, W i i = 0)
    (u : V → ℝ) (hu : laplacian W *ᵥ u = 0) (hn : ∀ i, 0 ≤ u i)
    (i j : V) (hj : u j = 0) (hij : 0 < W i j) : u i = 0 := by
  have hne : i ≠ j := by intro he; subst j; simp [hdiag i] at hij
  have he := congrFun hu j
  rw [laplacian_vecMul] at he
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at he
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, zero_mul, zero_add] at he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk =>
    mul_nonneg (hn k) ((rate_valid W hW).nonneg_of_ne (Finset.ne_of_mem_erase hk)))).1 he
  have hi := hz i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
  rw [rate_off_diag W hne] at hi
  exact (mul_eq_zero.mp hi).resolve_right hij.ne'

private theorem nonterminal_zero {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, W i i = 0)
    (u : V → ℝ) (hu : laplacian W *ᵥ u = 0) (hn : ∀ i, 0 ≤ u i)
    (r : V) (hr : ∀ C, IsTerminal W C → r ∉ C) : u r = 0 := by
  obtain ⟨C, hC, k, hk, hpath⟩ := reaches_terminal W r
  have hz : ∀ i, Relation.ReflTransGen (fun a b => 0 < W a b) i k →
      i ∉ C → u i = 0 := by
    intro i hp
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => intro hi; exact (hi hk).elim
    | @head a b hab _ ih =>
      intro ha
      by_cases hb : b ∈ C
      · exact terminal_incoming W hW u hu hn C hC a b ha hb hab
      · exact zero_predecessor W hW hdiag u hu hn a b (ih hb) hab
  exact hz r hpath (hr C hC)

private theorem stationary_support {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, W i i = 0)
    (u : V → ℝ) (hu : laplacian W *ᵥ u = 0)
    (j : V) (hj : ∀ C, IsTerminal W C → j ∉ C) : u j = 0 := by
  have he := nonterminal_zero W hW hdiag (fun i => |u i|)
    (abs_stationary W hW u hu) (fun i => abs_nonneg (u i)) j hj
  exact abs_eq_zero.mp he

open scoped Classical in
private theorem terminal_rate {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (C : Set V)
    (hC : IsTerminal W C) : ProbabilityTheory.IsRateMatrix
      ((rateMatrix W).submatrix (Subtype.val : C → V) (Subtype.val : C → V)) := by
  classical
  refine ⟨fun {i j} hij => (rate_valid W hW).nonneg_of_ne ?_, ?_⟩
  · exact fun he => hij (Subtype.ext he)
  · intro i
    change ∑ j : C, rateMatrix W i j = 0
    rw [← Finset.sum_subtype (p := fun j => j ∈ C) (F := inferInstance)
      (Finset.univ.filter (fun j => j ∈ C)) (by simp)
      (fun j => rateMatrix W i j)]
    exact terminal_column W hW C hC i i.property

open scoped Classical in
private theorem scc_irreducible {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hdiag : ∀ i, W i i = 0) (C : Set V)
    (hC : IsSCC W C) : IsIrreducible
      ((rateMatrix W).submatrix (Subtype.val : C → V) (Subtype.val : C → V)) := by
  intro i j
  have hlift : ∀ (a : V) (ha : a ∈ C),
      Relation.ReflTransGen (fun a b => 0 < W a b) a j →
      Relation.ReflTransGen (fun a b : C => a ≠ b ∧ 0 < rateMatrix W a b) ⟨a, ha⟩ j := by
    intro a ha hp
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab hbj ih =>
      have hb : b ∈ C := hC.2.2 a ha b
        ⟨Relation.ReflTransGen.single hab, hbj.trans (hC.2.1 a ha j j.property).2⟩
      have hne : a ≠ b := by intro he; subst b; simp [hdiag a] at hab
      exact (Relation.ReflTransGen.single
        ⟨fun he => hne (congrArg Subtype.val he), by rwa [rate_off_diag W hne]⟩).trans (ih hb)
  exact hlift i i.property (hC.2.1 i i.property j j.property).1

private theorem terminal_basis_zero {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (C : Set V) (j : V) (hj : j ∉ C) :
    terminalBasis W C j = 0 := by
  simp [terminalBasis, hj]

private theorem terminal_basis_stationary {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (C : Set V)
    (hC : IsTerminal W C) : laplacian W *ᵥ terminalBasis W C = 0 := by
  classical
  let A : Matrix C C ℝ := (rateMatrix W).submatrix (Subtype.val : C → V) (Subtype.val : C → V)
  have hk : treeWeight A ᵥ* A = 0 :=
    treeWeight_vecMul_eq_zero (terminal_rate W hW C hC).sum_row
  let s := Finset.univ.filter (fun i => i ∈ C)
  have he (j : V) : (terminalBasis W C ᵥ* rateMatrix W) j =
      ∑ i ∈ s, terminalBasis W C i * rateMatrix W i j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    rw [terminal_basis_zero W C i (by simpa [s] using hi), zero_mul]
  rw [laplacian_vecMul]
  ext j
  rw [he]
  by_cases hj : j ∈ C
  · rw [Finset.sum_subtype (p := fun i => i ∈ C) (F := inferInstance) s (by simp [s])
      (fun i => terminalBasis W C i * rateMatrix W i j)]
    have hb (i : C) : terminalBasis W C i = treeWeight A i := by
      simp [terminalBasis, treeWeightOn, i.property, A]
    simpa only [hb, Matrix.vecMul, dotProduct, A, Matrix.submatrix_apply, Pi.zero_apply]
      using congrFun hk (⟨j, hj⟩ : C)
  · apply Finset.sum_eq_zero
    intro i hi
    have hiC := (Finset.mem_filter.mp hi).2
    have hij : i ≠ j := fun he => hj (he ▸ hiC)
    have hz : W i j = 0 := le_antisymm
      (le_of_not_gt (fun hp => hj (hC.2 i hiC j hp))) (hW i j)
    rw [rate_off_diag W hij, hz, mul_zero]

private theorem terminal_basis_positive {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, W i i = 0)
    (C : Set V) (hC : IsTerminal W C) (j : V) (hj : j ∈ C) :
    0 < terminalBasis W C j := by
  classical
  have hp := treeWeight_pos (terminal_rate W hW C hC)
    (scc_irreducible W hdiag C hC.1) (⟨j, hj⟩ : C)
  simpa [terminalBasis, treeWeightOn, hj] using hp

open scoped Classical in
private theorem terminal_restrict {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (u : V → ℝ)
    (hu : laplacian W *ᵥ u = 0) (C : Set V) (hC : IsTerminal W C) :
    (fun i : C => u i) ᵥ*
      ((rateMatrix W).submatrix (Subtype.val : C → V) (Subtype.val : C → V)) = 0 := by
  classical
  have ha := abs_stationary W hW u hu
  ext j
  change (∑ i : C, u i * rateMatrix W i j) = 0
  rw [← Finset.sum_subtype (p := fun i => i ∈ C) (F := inferInstance)
    (Finset.univ.filter (fun i => i ∈ C)) (by simp)
    (fun i => u i * rateMatrix W i j)]
  have he := congrFun hu j
  rw [laplacian_vecMul] at he
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at he
  rw [← he]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  have hiC : i ∉ C := by simpa using hi
  have hij : i ≠ j.val := fun he => hiC (he.symm ▸ j.property)
  rw [rate_off_diag W hij]
  by_cases hz : W i j = 0
  · rw [hz, mul_zero]
  · have hp : 0 < W i j := lt_of_le_of_ne (hW i j) (Ne.symm hz)
    have hiu := terminal_incoming W hW (fun i => |u i|) ha
      (fun i => abs_nonneg (u i)) C hC i j hiC j.property hp
    rw [abs_eq_zero.mp hiu, zero_mul]

private theorem terminal_proportional {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, W i i = 0)
    (u : V → ℝ) (hu : laplacian W *ᵥ u = 0) (C : Set V) (hC : IsTerminal W C) :
    ∃ c, ∀ j ∈ C, u j = c * terminalBasis W C j := by
  classical
  obtain ⟨c, hc⟩ := eq_smul_treeWeight_of_vecMul_eq_zero (terminal_rate W hW C hC)
    (scc_irreducible W hdiag C hC.1) (terminal_restrict W hW u hu C hC)
  refine ⟨c, fun j hj => ?_⟩
  simpa [terminalBasis, treeWeightOn, hj] using congrFun hc (⟨j, hj⟩ : C)

/-- **Laplacian dynamics and matrix-tree steady states of regulatory microstates.**

Microstates are a finite nonempty type `V` (`[Fintype V]`, `[Nonempty V]`) with reference `r`
(the source's microstate `1`); `W i j ≥ 0` with `W i i = 0` is the summed transition rate from
`i` to `j` (an edge exactly when positive). The Laplacian is `laplacian`, the transpose of the rate
matrix `Q = rateMatrix W` (`laplacian_eq_transpose_rateMatrix`); steady states are
`laplacian W *ᵥ u = 0`, and `∑ j, 𝓛 j i = 0` is `𝟙ᵀ 𝓛 = 0`. Trajectories `IsMasterSolution`
satisfy `du/dt = 𝓛(G) u` coordinatewise via `HasDerivAt` and conserve total probability between
any two times. When the graph is strongly connected (`IsIrreducible Q`), the kernel is spanned by
the positive matrix-tree weights `treeWeight Q`; the normalized weights are the unique
steady-state probabilities. At
equilibrium, when the graph is strongly connected (`IsIrreducible Q`), take individual edges `E`
with endpoints `src`, `tgt` and no loops (`src e ≠ tgt e`), positive rates `rate` and reverse
pairing `rev` (`IsEdgeReversal`, summing to `W` via `IsSummedRates`), and a steady state `rho`
with `rho j > 0` for every `j` and `rho r = 1` whose edges are pairwise balanced
(`rho (src e) * rate e = rho (tgt e) * rate (rev e)` for every `e`). Then `rho j` equals the
reversible edge-path product `edgePathWeight` along every edge path from `r` to `j`, hence is
path-independent. A graph is strongly
connected iff every vertex is the root of a spanning in-tree (`IsInTree`) of positive-rate
edges. Each terminal component contributes the
basis vector `terminalBasis` (tree formula within, zero elsewhere); every steady state vanishes
outside terminal components and is a per-component multiple of these. Finiteness and nonemptiness
supply the source's `1, …, n` vertices.

Source: T. Ahsendorf, F. Wong, R. Eils, J. Gunawardena, "A framework for modelling gene
regulation which accommodates non-equilibrium mechanisms", BMC Biology (2014), Results,
"Laplacian dynamics" (Eqs. 1–4), "At thermodynamic equilibrium" (Eqs. 5–6), "Away from
equilibrium" (Eq. 7), "Non-strongly connected graphs",
https://doi.org/10.1186/s12915-014-0102-4. -/
public theorem laplacian_dynamics_matrix_tree_steady_states
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (r : V) (W : V → V → ℝ)
    (hW_diag : ∀ i, W i i = 0)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) :
    (∀ i, ∑ j, laplacian W j i = 0) ∧
    (∀ u : ℝ → V → ℝ, IsMasterSolution W u → ∀ t₁ t₂ : ℝ, ∑ j, u t₁ j = ∑ j, u t₂ j) ∧
    (IsIrreducible (rateMatrix W) →
      (∀ j, 0 < treeWeight (rateMatrix W) j) ∧
      laplacian W *ᵥ treeWeight (rateMatrix W) = 0 ∧
      (∀ u, laplacian W *ᵥ u = 0 → ∃ c, ∀ j, u j = c * treeWeight (rateMatrix W) j) ∧
      ∃! u : V → ℝ, (∀ j, 0 < u j) ∧ ∑ j, u j = 1 ∧ laplacian W *ᵥ u = 0 ∧
        ∀ j, u j = treeWeight (rateMatrix W) j / ∑ k, treeWeight (rateMatrix W) k) ∧
    (IsIrreducible (rateMatrix W) ↔
      ∀ j, ∃ t, IsInTree j t ∧ ∀ i, i ≠ j → 0 < rateMatrix W i (t i)) ∧
    (IsIrreducible (rateMatrix W) →
      ∀ (E : Type*) [Fintype E] [DecidableEq E] (src tgt : E → V) (rate : E → ℝ) (rev : E → E),
        (∀ e, 0 < rate e) →
        (∀ e, src e ≠ tgt e) →
        IsEdgeReversal src tgt rev →
        IsSummedRates src tgt rate W →
        ∀ rho : V → ℝ, (∀ j, 0 < rho j) → rho r = 1 →
          laplacian W *ᵥ rho = 0 →
          (∀ e, rho (src e) * rate e = rho (tgt e) * rate (rev e)) →
          ∀ j, ∀ n : ℕ, ∀ v : Fin (n + 1) → V, ∀ f : Fin n → E,
            IsEdgePath src tgt r j n v f → rho j = edgePathWeight rate rev n f) ∧
    (∃ C, IsTerminal W C) ∧
    (∀ C₁ C₂, IsTerminal W C₁ → IsTerminal W C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
    (∀ C, IsTerminal W C →
      (∀ j ∈ C, 0 < terminalBasis W C j) ∧
      (∀ j, j ∉ C → terminalBasis W C j = 0) ∧
      laplacian W *ᵥ terminalBasis W C = 0) ∧
    (∀ u, laplacian W *ᵥ u = 0 →
      ∀ j, (∀ C, IsTerminal W C → j ∉ C) → u j = 0) ∧
    ∀ u, laplacian W *ᵥ u = 0 →
      ∀ C, IsTerminal W C → ∃ c, ∀ j ∈ C, u j = c * terminalBasis W C j
    := by
  refine ⟨laplacian_columns W, fun u hu => mass_conserved W u hu,
    irreducible_stationary W hW_nonneg, tree_characterization W hW_nonneg,
    ?_, ?_, terminal_disjoint W, ?_, stationary_support W hW_nonneg hW_diag,
    terminal_proportional W hW_nonneg hW_diag⟩
  · intro _ E _ _ src tgt rate rev hrate _ _ _ rho _ hrr _ hbalance j n v f hp
    obtain ⟨hv0, hvn, hstep⟩ := hp
    simpa only [hvn, hv0, hrr, one_mul] using
      detailed_path src tgt rate rev hrate rho hbalance n v f hstep
  · obtain ⟨C, hC, _⟩ := reaches_terminal W r
    exact ⟨C, hC⟩
  · intro C hC
    exact ⟨terminal_basis_positive W hW_nonneg hW_diag C hC,
      terminal_basis_zero W C, terminal_basis_stationary W hW_nonneg C hC⟩

end WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted
