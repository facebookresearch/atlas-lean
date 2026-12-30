/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Finite
import MathlibExt.Combinatorics.SimpleGraph.DependentRandomChoice
import MathlibExt.Combinatorics.SimpleGraph.MinDegreePathsCycles

/-!
# Turán exponents of bipartite graphs of given minimum degree (Erdős Problem 147)

Erdős Problem 147: if `H` is bipartite with minimum degree `r`, is there `ε = ε(H) > 0` such that
`ex(n; H) ≫ n^{2 - 1/(r-1) + ε}`?

`H` is a finite nonempty bipartite graph with `r ≥ 2` (for `r = 1` the exponent is undefined);
`ex(n; H)` is Mathlib's `SimpleGraph.extremalNumber`, and `≫` is `=O` in the reverse direction.

The answer is no, already for `r = 3`. The graph used here is the prism over a cycle of length `34`,
written on two copies of `ZMod 34` with `i` joined to `i - 1`, `i` and `i + 1` in the other copy. It
is bipartite and `3`-regular, and for no `ε > 0` does `ex(n; H) ≫ n^{3/2 + ε}` hold for it.

## References

The proof is derived here. It does not give the bounds for Janzer's graphs that the docstring of
the theorem records.

* T. F. Bloom, Erdős Problems, Problem #147, https://www.erdosproblems.com/147
  (not read; unverified). Problem statement adapted from the UnsolvedMath dataset
  (ulamai/UnsolvedMath v1.8.0, record UM-30006741, `EP-147`), CC BY 4.0.
* O. Janzer, *Disproof of a conjecture of Erdős and Simonovits on the Turán number of graphs with
  minimum degree 3*, Int. Math. Res. Not. IMRN (2023), 8478–8494 (not read; unverified).
* O. Janzer, *Rainbow Turán number of even cycles, repeated patterns and blow-ups of cycles*,
  Israel J. Math. (2023), 813–840 (not read; unverified).
-/

namespace MathlibExt.GraphTheory.BipartiteMinDegreeTuranErdosProblem147Wanted

open Filter Asymptotics

@[expose] public section

/-- Erdős Problem 147: for every finite bipartite graph `H` with minimum degree `r ≥ 2` there is
`ε > 0` with `ex(n; H) ≫ n^{2 - 1/(r - 1) + ε}`. -/
def bipartiteMinDegreeTuranExponent : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj],
    H.IsBipartite → 2 ≤ H.minDegree → ∃ ε : ℝ, 0 < ε ∧
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / ((H.minDegree : ℝ) - 1) + ε)) =O[atTop]
        fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ)

end

open Finset

/-! ### The cubic graph -/

/-- The bipartite graph on two copies of `ZMod 34` in which `i` is joined to `i - 1`, `i` and
`i + 1` in the other copy. -/
private def ladder : SimpleGraph (ZMod 34 × Bool) where
  Adj a b := a.2 ≠ b.2 ∧ (b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)
  symm := ⟨fun a b h => ⟨h.1.symm, by rcases h.2 with h | h | h <;> simp [h]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma ladder_adj {a b : ZMod 34 × Bool} : ladder.Adj a b ↔
    a.2 ≠ b.2 ∧ (b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) := Iff.rfl

private lemma ladder_bipartite : ladder.IsBipartite :=
  (SimpleGraph.Coloring.mk (G := ladder) (fun a => a.2) fun h => (ladder_adj.1 h).1).colorable

open scoped Classical in
private lemma ladder_degree (a : ZMod 34 × Bool) : ladder.degree a = 3 := by
  have h : ladder.neighborFinset a =
      ({a.1, a.1 + 1, a.1 - 1} : Finset (ZMod 34)).image fun i => (i, !a.2) := by
    ext ⟨j, b⟩
    rw [SimpleGraph.mem_neighborFinset, ladder_adj]
    simp only [mem_image, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨j, ?_, rfl, ?_⟩
      · rcases h' with h' | h' | h'
        · exact .inl h'
        · exact .inr (.inl h')
        · exact .inr (.inr (by rw [h']; ring))
      · revert h; cases a.2 <;> cases b <;> simp
    · rintro ⟨i, hi, rfl, rfl⟩
      refine ⟨by cases a.2 <;> simp, ?_⟩
      rcases hi with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (by rw [h]; ring))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_image_of_injective _
    (fun i j h => (Prod.mk.inj h).1), card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · rw [mem_singleton, eq_sub_iff_add_eq, add_assoc, add_eq_left]; decide
  · simp only [mem_insert, mem_singleton, not_or]
    refine ⟨by rw [left_eq_add]; decide, ?_⟩
    rw [eq_sub_iff_add_eq, add_eq_left]; decide

/-! ### Sums over adjacent pairs -/

section Adjacency

variable {V : Type*} {G G' : SimpleGraph V}

/-- The adjacency indicator of `G`. -/
private noncomputable def ad (G : SimpleGraph V) (x y : V) : ℝ := by
  classical exact if G.Adj x y then 1 else 0

private lemma ad_of_adj {x y : V} (h : G.Adj x y) : ad G x y = 1 := ite_eq_left h

private lemma ad_of_not_adj {x y : V} (h : ¬ G.Adj x y) : ad G x y = 0 := ite_eq_right h

private lemma ad_congr {x y x' y' : V} (h : G.Adj x y ↔ G'.Adj x' y') :
    ad G x y = ad G' x' y' := by
  by_cases h' : G.Adj x y
  · rw [ad_of_adj h', ad_of_adj (h.1 h')]
  · rw [ad_of_not_adj h', ad_of_not_adj (mt h.2 h')]

private lemma ad_comm (G : SimpleGraph V) (x y : V) : ad G x y = ad G y x :=
  ad_congr (G.adj_comm x y)

private lemma ad_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ ad G x y := by
  unfold ad; split_ifs <;> norm_num

private lemma ad_le_one (G : SimpleGraph V) (x y : V) : ad G x y ≤ 1 := by
  unfold ad; split_ifs <;> norm_num

private lemma ad_mul_self (G : SimpleGraph V) (x y : V) : ad G x y * ad G x y = ad G x y := by
  unfold ad; split_ifs <;> norm_num

/-- The number of adjacent ordered pairs in `U × W`. -/
private noncomputable def arcs (G : SimpleGraph V) (U W : Finset V) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ W, ad G x y

private lemma arcs_comm (G : SimpleGraph V) (U W : Finset V) : arcs G U W = arcs G W U := by
  unfold arcs; rw [sum_comm]; simp only [ad_comm G]

private lemma arcs_mono (G : SimpleGraph V) {U U' W W' : Finset V} (hU : U ⊆ U') (hW : W ⊆ W') :
    arcs G U W ≤ arcs G U' W' :=
  (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hW fun y _ _ => ad_nonneg G x y).trans
    (sum_le_sum_of_subset_of_nonneg hU fun x _ _ => sum_nonneg fun y _ => ad_nonneg G x y)

variable [Fintype V]

/-- The degree of `x`. -/
private noncomputable def wt (G : SimpleGraph V) (x : V) : ℝ := ∑ y, ad G x y

private lemma wt_nonneg (G : SimpleGraph V) (x : V) : 0 ≤ wt G x :=
  sum_nonneg fun y _ => ad_nonneg G x y

private lemma wt_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    wt G x = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter, Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : G.Adj x y
  · simp [ad_of_adj hy, hy]
  · simp [ad_of_not_adj hy, hy]

private lemma sum_wt (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x, wt G x = 2 * #G.edgeFinset := by
  rw [sum_congr rfl fun x _ => wt_eq_degree G x]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- A graph with an edge has a nonempty induced subgraph whose degrees are at least half of the
average degree. -/
private lemma exists_min_degree (hG : 0 < ∑ x, wt G x) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ x ∈ S,
      (∑ x, wt G x) / (2 * Fintype.card V) ≤ ∑ y ∈ S, ad G x y := by
  classical
  have hE : G.edgeSet.Nonempty := by
    rw [sum_wt] at hG
    have h : 0 < #G.edgeFinset := by exact_mod_cast (pos_of_mul_pos_right hG (by norm_num))
    exact SimpleGraph.edgeFinset_nonempty.1 (card_pos.1 h) |> SimpleGraph.edgeSet_nonempty.2
  obtain ⟨H, hH, hle⟩ := G.exists_subgraph_edgesPerVertex_lt_minDegree hE
  have havg : (∑ x, wt G x) / (2 * Fintype.card V) = (G.edgesPerVertex : ℝ) := by
    rw [sum_wt, SimpleGraph.edgesPerVertex, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card,
      mul_div_mul_left _ _ two_ne_zero]
    push_cast; rfl
  have hne : Nonempty H.verts := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [SimpleGraph.minDegree_of_subsingleton] at hH
    have : 0 ≤ H.coe.edgesPerVertex := by unfold SimpleGraph.edgesPerVertex; positivity
    exact absurd hH (by push_cast; exact not_lt.2 this)
  refine ⟨H.verts.toFinset, by simpa using Set.nonempty_coe_sort.1 hne, fun x hx => ?_⟩
  have hx' : x ∈ H.verts := by simpa using hx
  have h1 : (G.edgesPerVertex : ℝ) ≤ H.coe.minDegree := by exact_mod_cast hle.trans hH.le
  have h2 : (H.coe.minDegree : ℝ) ≤ wt H.coe ⟨x, hx'⟩ := by
    rw [wt_eq_degree]; exact Nat.cast_le.2 (H.coe.minDegree_le_degree _)
  rw [havg, sum_subtype H.verts.toFinset (p := (· ∈ H.verts)) (by simp) (ad G x)]
  refine h1.trans (h2.trans (sum_le_sum fun y _ => ?_))
  by_cases h : H.coe.Adj ⟨x, hx'⟩ y
  · rw [ad_of_adj h, ad_of_adj (H.adj_sub h)]
  · rw [ad_of_not_adj h]; exact ad_nonneg G x y

end Adjacency

/-! ### Vertices that carry points -/

section Hit

variable {α V : Type*}

/-- The indicator of the vertices whose set contains `v`. -/
private noncomputable def hit (inc : α → Finset V) (v : V) (e : α) : ℝ := by
  classical exact if v ∈ inc e then 1 else 0

private lemma hit_of_mem {inc : α → Finset V} {v : V} {e : α} (h : v ∈ inc e) :
    hit inc v e = 1 := ite_eq_left h

private lemma hit_of_notMem {inc : α → Finset V} {v : V} {e : α} (h : v ∉ inc e) :
    hit inc v e = 0 := ite_eq_right h

private lemma hit_nonneg (inc : α → Finset V) (v : V) (e : α) : 0 ≤ hit inc v e := by
  unfold hit; split_ifs <;> norm_num

private lemma hit_mul_self (inc : α → Finset V) (v : V) (e : α) :
    hit inc v e * hit inc v e = hit inc v e := by
  unfold hit; split_ifs <;> norm_num

private lemma sum_hit [Fintype V] (inc : α → Finset V) (e : α) :
    ∑ v, hit inc v e = #(inc e) := by
  classical simp [hit]

end Hit

/-! ### Closed walks without conflicts -/

section ClosedWalks

open Matrix

variable {α : Type*} [Fintype α]

/-- The adjacency matrix of `Γ`, weighted by the inverse square roots of the degrees. -/
private noncomputable def walkMatrix (Γ : SimpleGraph α) : Matrix α α ℝ :=
  of fun e f => ad Γ e f * ((√(wt Γ e))⁻¹ * (√(wt Γ f))⁻¹)

private lemma walkMatrix_apply (Γ : SimpleGraph α) (e f : α) :
    walkMatrix Γ e f = ad Γ e f * ((√(wt Γ e))⁻¹ * (√(wt Γ f))⁻¹) := rfl

private lemma walkMatrix_transpose (Γ : SimpleGraph α) : (walkMatrix Γ)ᵀ = walkMatrix Γ := by
  ext e f; rw [transpose_apply, walkMatrix_apply, walkMatrix_apply, ad_comm, mul_comm (√_)⁻¹]

/-- Restricting the weighted adjacency matrix to the vertices that contain `v` shrinks it. -/
private lemma walkMatrix_hit {V : Type*} (Γ : SimpleGraph α) (inc : α → Finset V) {δ s : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hdeg : ∀ e, δ ≤ wt Γ e) (v : V)
    (hcod : ∀ e, ∑ f, ad Γ e f * hit inc v f ≤ s) (z : α → ℝ) :
    ∑ e', (∑ e, walkMatrix Γ e' e * (hit inc v e * z e)) ^ 2 ≤
      s / δ * ∑ e, hit inc v e * z e ^ 2 := by
  have hd (e) : 0 < wt Γ e := hδ.trans_le (hdeg e)
  have hσ (e) : (√(wt Γ e))⁻¹ ^ 2 = (wt Γ e)⁻¹ := by rw [inv_pow, Real.sq_sqrt (hd e).le]
  have hsq (e' e : α) : (ad Γ e' e * hit inc v e) ^ 2 = ad Γ e' e * hit inc v e := by
    rw [mul_pow, sq, sq, ad_mul_self, hit_mul_self]
  have step (e' : α) : (∑ e, walkMatrix Γ e' e * (hit inc v e * z e)) ^ 2 ≤
      s / δ * ∑ e, ad Γ e' e * (hit inc v e * ((wt Γ e)⁻¹ * z e ^ 2)) := by
    have h1 : ∑ e, walkMatrix Γ e' e * (hit inc v e * z e) = (√(wt Γ e'))⁻¹ *
        ∑ e, ad Γ e' e * hit inc v e * (ad Γ e' e * hit inc v e * ((√(wt Γ e))⁻¹ * z e)) := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [← mul_assoc (ad Γ e' e * _), ← sq, hsq, walkMatrix_apply]; ring
    have h2 : ∑ e, (ad Γ e' e * hit inc v e * ((√(wt Γ e))⁻¹ * z e)) ^ 2 =
        ∑ e, ad Γ e' e * (hit inc v e * ((wt Γ e)⁻¹ * z e ^ 2)) :=
      sum_congr rfl fun e _ => by rw [mul_pow, hsq, mul_pow, hσ, mul_assoc]
    have h3 := sum_mul_sq_le_sq_mul_sq univ (fun e => ad Γ e' e * hit inc v e)
      (fun e => ad Γ e' e * hit inc v e * ((√(wt Γ e))⁻¹ * z e))
    rw [h2, sum_congr rfl fun e _ => hsq e' e] at h3
    set A := ∑ e, ad Γ e' e * (hit inc v e * ((wt Γ e)⁻¹ * z e ^ 2))
    have h4 : 0 ≤ A := sum_nonneg fun e _ => mul_nonneg (ad_nonneg _ _ _)
      (mul_nonneg (hit_nonneg _ _ _) (mul_nonneg (inv_pos.2 (hd e)).le (sq_nonneg _)))
    rw [h1, mul_pow, hσ]
    calc _ ≤ (wt Γ e')⁻¹ * (s * A) := mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_mul_of_nonneg_right (hcod e') h4)) (inv_pos.2 (hd e')).le
      _ ≤ δ⁻¹ * (s * A) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hdeg e')) (mul_nonneg hs h4)
      _ = _ := by ring
  refine (sum_le_sum fun e' _ => step e').trans ?_
  rw [← mul_sum, sum_comm]
  refine le_of_eq (congrArg _ (sum_congr rfl fun e _ => ?_))
  rw [← sum_mul, sum_congr rfl fun e' _ => ad_comm Γ e' e, ← wt]
  field_simp [(hd e).ne']

section Powers

variable [DecidableEq α]

/-- Ordered product of the first `n` matrices of a sequence. -/
private def seqProd (M : ℕ → Matrix α α ℝ) : ℕ → Matrix α α ℝ
  | 0 => 1
  | n + 1 => seqProd M n * M n

private lemma seqProd_apply (M : ℕ → Matrix α α ℝ) (n : ℕ) (a b : α) :
    seqProd M n a b = ∑ c : Fin (n + 1) → α, if c 0 = a ∧ c (Fin.last n) = b then
      ∏ i : Fin n, M i (c i.castSucc) (c i.succ) else 0 := by
  induction n generalizing b with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    simp only [seqProd, univ_eq_empty, prod_empty]
    rw [Finset.sum_eq_single a (by intro x _ hx; simp [hx]) (by simp), Matrix.one_apply]
    simp
  | succ n ih =>
    have h1 : seqProd M (n + 1) a b = ∑ x, seqProd M n a x * M n x b := rfl
    rw [h1, ← (Fin.snocEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    simp only [ih, sum_mul]
    rw [sum_comm]
    symm
    rw [Finset.sum_eq_single b]
    · refine sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (c (Fin.last n))]
      · have h0 : (Fin.snocEquiv fun _ => α) (b, c) 0 = c 0 := by
          change Fin.snoc (α := fun _ => α) c b 0 = c 0
          rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
        have h2 : (Fin.snocEquiv fun _ => α) (b, c) (Fin.last (n + 1)) = b :=
          Fin.snoc_last (α := fun _ => α) b c
        have h3 (i : Fin (n + 1)) : (Fin.snocEquiv fun _ => α) (b, c) i.castSucc = c i :=
          Fin.snoc_castSucc (α := fun _ => α) b c i
        have h4 (i : Fin n) : (Fin.snocEquiv fun _ => α) (b, c) i.castSucc.succ = c i.succ := by
          rw [← h3, Fin.succ_castSucc]
        rw [h0, h2, Fin.prod_univ_castSucc]
        simp only [h3, h4, Fin.succ_last, h2, Fin.val_castSucc, Fin.val_last]
        by_cases h : c 0 = a <;> simp [h]
      · intro x _ hx; rw [ite_eq_right (fun h => hx h.2.symm), zero_mul]
      · simp
    · intro x _ hx
      refine sum_eq_zero fun c _ => ite_eq_right fun h => hx ?_
      rw [← h.2]; exact (Fin.snoc_last (α := fun _ => α) x c).symm
    · simp

private lemma seqProd_const (B : Matrix α α ℝ) (n : ℕ) : seqProd (fun _ => B) n = B ^ n := by
  induction n with
  | zero => simp [seqProd]
  | succ n ih => rw [seqProd, ih, pow_succ]

private lemma seqProd_two (P B : Matrix α α ℝ) {i j : ℕ} (hij : i < j) (n : ℕ) :
    seqProd (fun t => if t = i ∨ t = j then P * B else B) n =
      if n ≤ i then B ^ n else if n ≤ j then B ^ i * P * B ^ (n - i) else
        B ^ i * P * B ^ (j - i) * P * B ^ (n - j) := by
  induction n with
  | zero => simp [seqProd]
  | succ n ih =>
    rw [seqProd, ih]
    rcases lt_trichotomy n i with h | rfl | h
    · rw [ite_eq_left h.le, ite_eq_right (by omega), ite_eq_left (by omega), pow_succ]
    · rw [ite_eq_left le_rfl, ite_eq_left (.inl rfl), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      simp [mul_assoc]
    · rw [ite_eq_right (by omega : ¬ n ≤ i), ite_eq_right (by omega : ¬ n + 1 ≤ i)]
      rcases lt_trichotomy n j with h' | rfl | h'
      · rw [ite_eq_left h'.le, ite_eq_right (by omega), ite_eq_left (by omega), mul_assoc,
          ← pow_succ, show n - i + 1 = n + 1 - i by omega]
      · rw [ite_eq_left le_rfl, ite_eq_left (.inr rfl), ite_eq_right (by omega)]
        simp [mul_assoc]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_assoc,
          ← pow_succ, show n - j + 1 = n + 1 - j by omega]

/-- Spectral data of a real symmetric matrix. -/
private lemma exists_spectral {B : Matrix α α ℝ} (hB : Bᵀ = B) :
    ∃ (U : Matrix α α ℝ) (θ : α → ℝ), Uᵀ * U = 1 ∧
      ∀ n : ℕ, B ^ n = U * diagonal (fun a => θ a ^ n) * Uᵀ := by
  obtain ⟨U, θ, h1, h3⟩ : ∃ (U : Matrix α α ℝ) (θ : α → ℝ), Uᵀ * U = 1 ∧
      B = U * diagonal θ * Uᵀ := by
    have hH : B.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hB]
    refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_⟩
    · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    · conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      rfl
  refine ⟨U, θ, h1, fun n => ?_⟩
  induction n with
  | zero => simp [mul_eq_one_comm.1 h1]
  | succ n ih =>
    rw [pow_succ, ih]
    nth_rw 1 [h3]
    calc U * diagonal (fun a => θ a ^ n) * Uᵀ * (U * diagonal θ * Uᵀ)
        = U * diagonal (fun a => θ a ^ n) * (Uᵀ * U) * diagonal θ * Uᵀ := by
          simp only [mul_assoc]
      _ = _ := by
        rw [h1, mul_one, mul_assoc U, diagonal_mul_diagonal]
        simp only [pow_succ]

/-- A form of the rearrangement inequality for two powers. -/
private lemma pow_mix (x y : ℝ) {j l : ℕ} (hj : 2 ≤ j) (hl : 2 ≤ l) :
    x ^ j * y ^ l + x ^ l * y ^ j ≤ x ^ 2 * |y| ^ (j + l - 2) + |x| ^ (j + l - 2) * y ^ 2 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : 0 ≤ (|x| ^ p - |y| ^ p) * (|x| ^ q - |y| ^ q) := by
    rcases le_total |x| |y| with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonpos.2 (pow_le_pow_left₀ (abs_nonneg _) h _))
    · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonneg.2 (pow_le_pow_left₀ (abs_nonneg _) h _))
  have h1 : x ^ (2 + p) * y ^ (2 + q) + x ^ (2 + q) * y ^ (2 + p) ≤
      |x| ^ (2 + p) * |y| ^ (2 + q) + |x| ^ (2 + q) * |y| ^ (2 + p) := by
    rw [← abs_pow, ← abs_pow, ← abs_mul, ← abs_pow, ← abs_pow, ← abs_mul]
    exact add_le_add (le_abs_self _) (le_abs_self _)
  refine h1.trans ?_
  rw [show 2 + p + (2 + q) - 2 = p + q + 2 by omega, ← sq_abs x, ← sq_abs y]
  have h2 := mul_nonneg (mul_nonneg (sq_nonneg |x|) (sq_nonneg |y|)) key
  have h3 : |x| ^ 2 * |y| ^ (p + q + 2) + |x| ^ (p + q + 2) * |y| ^ 2 -
      (|x| ^ (2 + p) * |y| ^ (2 + q) + |x| ^ (2 + q) * |y| ^ (2 + p)) =
      |x| ^ 2 * |y| ^ 2 * ((|x| ^ p - |y| ^ p) * (|x| ^ q - |y| ^ q)) := by ring
  linarith

/-- For a diagonal projection `P`, the weight of closed walks meeting `P` twice is largest when
the two visits are two steps apart. -/
private lemma trace_mix {B : Matrix α α ℝ} (hB : Bᵀ = B) (f : α → ℝ) {j l N : ℕ}
    (hj : 2 ≤ j) (hl : 2 ≤ l) (hN : j + l = 2 * N + 2) :
    trace (diagonal f * B ^ j * diagonal f * B ^ l) ≤
      trace (diagonal f * B ^ 2 * diagonal f * B ^ (2 * N)) := by
  obtain ⟨U, θ, -, hpow⟩ := exists_spectral hB
  set Q := Uᵀ * diagonal f * U with hQ
  have hQs (a b) : Q a b = Q b a := by
    have : Qᵀ = Q := by simp [hQ, transpose_mul, mul_assoc]
    rw [← this, transpose_apply, this]
  have key (j l : ℕ) : trace (diagonal f * B ^ j * diagonal f * B ^ l) =
      ∑ a, ∑ b, Q a b ^ 2 * (θ a ^ j * θ b ^ l) := by
    rw [hpow, hpow]
    calc _ = trace ((diagonal f * U * diagonal (fun a => θ a ^ j) * Uᵀ * diagonal f * U *
          diagonal (fun a => θ a ^ l)) * Uᵀ) := by simp only [mul_assoc]
      _ = trace (Q * diagonal (fun a => θ a ^ j) * Q * diagonal (fun a => θ a ^ l)) := by
        rw [trace_mul_comm, hQ]; simp only [mul_assoc]
      _ = _ := by
        simp only [trace, diag_apply, mul_diagonal, Matrix.mul_apply (N := Q), sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [hQs b a]; ring
  rw [key, key]
  have sym (j l : ℕ) : 2 * ∑ a, ∑ b, Q a b ^ 2 * (θ a ^ j * θ b ^ l) =
      ∑ a, ∑ b, Q a b ^ 2 * (θ a ^ j * θ b ^ l + θ a ^ l * θ b ^ j) := by
    have : ∑ a, ∑ b, Q a b ^ 2 * (θ a ^ j * θ b ^ l) =
        ∑ a, ∑ b, Q a b ^ 2 * (θ a ^ l * θ b ^ j) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hQs b a]; ring
    rw [two_mul]
    nth_rw 2 [this]
    simp only [← sum_add_distrib, mul_add]
  have : 2 * ∑ a, ∑ b, Q a b ^ 2 * (θ a ^ j * θ b ^ l) ≤
      2 * ∑ a, ∑ b, Q a b ^ 2 * (θ a ^ 2 * θ b ^ (2 * N)) := by
    rw [sym, sym]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have := pow_mix (θ a) (θ b) hj hl
    rwa [hN, Nat.add_sub_cancel, (even_two_mul N).pow_abs, (even_two_mul N).pow_abs] at this
  linarith

/-- Consecutive even power traces of a symmetric matrix. -/
private lemma trace_ratio {B : Matrix α α ℝ} (hB : Bᵀ = B) {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hcard : (Fintype.card α : ℝ) ≤ R ^ N) (h1 : 1 ≤ trace (B ^ (2 * (N + 1)))) :
    trace (B ^ (2 * N)) ≤ (R + 1) * trace (B ^ (2 * (N + 1))) := by
  obtain ⟨U, θ, h, hpow⟩ := exists_spectral hB
  have key (n : ℕ) : trace (B ^ n) = ∑ a, θ a ^ n := by
    rw [hpow, trace_mul_comm, ← mul_assoc, h, one_mul, trace_diagonal]
  have h2 : ∑ a, θ a ^ (2 * N) ≤ ∑ a, (R * θ a ^ (2 * (N + 1)) + (R ^ N)⁻¹) := by
    refine sum_le_sum fun a _ => ?_
    have h0 : 0 ≤ θ a ^ 2 := sq_nonneg _
    rw [pow_mul, pow_mul, pow_succ (θ a ^ 2)]
    rcases le_total 1 (R * θ a ^ 2) with h | h
    · have : (θ a ^ 2) ^ N * 1 ≤ (θ a ^ 2) ^ N * (R * θ a ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have : 0 < (R ^ N)⁻¹ := by positivity
      nlinarith
    · have h3 : θ a ^ 2 ≤ R⁻¹ := by rw [← one_div, le_div_iff₀ hR]; linarith
      have h4 := pow_le_pow_left₀ h0 h3 N
      rw [inv_pow] at h4
      have : 0 ≤ R * ((θ a ^ 2) ^ N * θ a ^ 2) := by positivity
      linarith
  rw [key, key] at *
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have h3 : (Fintype.card α : ℝ) * (R ^ N)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hcard
  linarith

private lemma pow_even_diag {B : Matrix α α ℝ} (hB : Bᵀ = B) (N : ℕ) (e : α) :
    (B ^ (2 * N)) e e = ∑ c, (B ^ N) e c ^ 2 := by
  have hN : (B ^ N)ᵀ = B ^ N := by rw [transpose_pow, hB]
  rw [two_mul, pow_add, Matrix.mul_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [sq, ← transpose_apply (B ^ N) c e, hN]

/-- A symmetric matrix with a nonzero fixed vector has even power traces at least one. -/
private lemma one_le_trace {B : Matrix α α ℝ} (hB : Bᵀ = B) {u : α → ℝ} (hu : B *ᵥ u = u)
    (hu0 : 0 < ∑ e, u e ^ 2) (n : ℕ) : 1 ≤ trace (B ^ (2 * n)) := by
  have hn : B ^ n *ᵥ u = u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, hu, ih]
  have h : ∑ e, u e ^ 2 ≤ trace (B ^ (2 * n)) * ∑ e, u e ^ 2 := by
    rw [trace, sum_mul]
    refine sum_le_sum fun e _ => ?_
    have h3 := sum_mul_sq_le_sq_mul_sq univ (fun f => (B ^ n) e f) u
    have h4 : ∑ f, (B ^ n) e f * u f = u e := congrFun hn e
    rwa [h4, ← pow_even_diag hB] at h3
  by_contra! hlt
  nlinarith

/-- If a diagonal weight `f` shrinks `B` by a factor `C`, then so are the closed walks that meet it
twice, two steps apart. -/
private lemma visit_bound {B : Matrix α α ℝ} (hB : Bᵀ = B) (f : α → ℝ) {C : ℝ}
    (hC : ∀ z : α → ℝ, ∑ e', (∑ e, B e' e * (f e * z e)) ^ 2 ≤ C * ∑ e, f e * z e ^ 2) (N : ℕ) :
    trace (diagonal f * B ^ 2 * diagonal f * B ^ (2 * N)) ≤
      C * ∑ e, f e * (B ^ (2 * N)) e e := by
  have hN : (B ^ N)ᵀ = B ^ N := by rw [transpose_pow, hB]
  have h1 : trace (diagonal f * B ^ 2 * diagonal f * B ^ (2 * N)) =
      ∑ c, ∑ e', (∑ e, B e' e * (f e * (B ^ N) e c)) ^ 2 := by
    calc _ = trace ((diagonal f * B ^ 2 * diagonal f * B ^ N) * B ^ N) := by
          rw [two_mul, pow_add]; simp only [mul_assoc]
      _ = trace ((B * (diagonal f * B ^ N))ᵀ * (B * (diagonal f * B ^ N))) := by
          rw [trace_mul_comm, transpose_mul, transpose_mul, hN, hB, diagonal_transpose, sq]
          simp only [mul_assoc]
      _ = _ := by
          rw [trace]
          refine sum_congr rfl fun c _ => ?_
          rw [diag_apply, Matrix.mul_apply]
          refine sum_congr rfl fun e' _ => ?_
          rw [transpose_apply, ← sq, Matrix.mul_apply]
          simp only [diagonal_mul]
  rw [h1]
  refine (sum_le_sum fun c _ => hC fun e => (B ^ N) e c).trans ?_
  rw [← mul_sum, sum_comm]
  refine le_of_eq (congrArg _ (sum_congr rfl fun e _ => ?_))
  rw [pow_even_diag hB, mul_sum]

private lemma closed_succ {β : Type*} {n : ℕ} (c : Fin (n + 2) → β)
    (hc : c 0 = c (Fin.last (n + 1))) (i : Fin (n + 1)) : c (i + 1).castSucc = c i.succ := by
  induction i using Fin.lastCases with
  | last => rw [Fin.last_add_one, Fin.castSucc_zero, Fin.succ_last, hc]
  | cast j => rw [Fin.coeSucc_eq_succ, Fin.succ_castSucc]

/-- If every closed walk of length `N` meets some point at two different times, then the total
weight of these walks is at most the sum over the times and the points. -/
private lemma trace_le_visits {V : Type*} [Fintype V] {B : Matrix α α ℝ} (hB : ∀ e f, 0 ≤ B e f)
    (inc : α → Finset V) (N : ℕ)
    (hcon : ∀ c : Fin (N + 1) → α, c 0 = c (Fin.last N) →
      (∀ i : Fin N, B (c i.castSucc) (c i.succ) ≠ 0) →
      ∃ i j : Fin N, i < j ∧ ¬ Disjoint (inc (c i.castSucc)) (inc (c j.castSucc))) :
    trace (B ^ N) ≤ ∑ p ∈ range N ×ˢ range N with p.1 < p.2, ∑ v,
      trace (diagonal (hit inc v) * B ^ (p.2 - p.1) * diagonal (hit inc v) *
        B ^ (N - (p.2 - p.1))) := by
  let M (p : ℕ × ℕ) (v : V) (t : ℕ) : Matrix α α ℝ :=
    if t = p.1 ∨ t = p.2 then diagonal (hit inc v) * B else B
  have hM (p v t e g) :
      M p v t e g = (if t = p.1 ∨ t = p.2 then hit inc v e else 1) * B e g := by
    simp only [M]; split_ifs
    · rw [diagonal_mul]
    · rw [one_mul]
  have hM0 (p v t e g) : 0 ≤ M p v t e g := by
    rw [hM]; refine mul_nonneg ?_ (hB e g)
    split_ifs
    · exact hit_nonneg inc v e
    · exact zero_le_one
  have hvisit (p : ℕ × ℕ) (hp : p ∈ {p ∈ range N ×ˢ range N | p.1 < p.2}) (v : V) :
      trace (diagonal (hit inc v) * B ^ (p.2 - p.1) * diagonal (hit inc v) *
        B ^ (N - (p.2 - p.1))) = ∑ a, ∑ c : Fin (N + 1) → α, if c 0 = a ∧ c (Fin.last N) = a then
          ∏ i : Fin N, M p v i (c i.castSucc) (c i.succ) else 0 := by
    simp only [mem_filter, mem_product, mem_range] at hp
    simp only [← seqProd_apply]
    change _ = trace (seqProd (M p v) N)
    rw [seqProd_two _ _ hp.2, ite_eq_right (by omega), ite_eq_right (by omega),
      show N - (p.2 - p.1) = N - p.2 + p.1 by omega, pow_add, ← mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  rw [sum_congr rfl fun p hp => sum_congr rfl fun v _ => hvisit p hp v,
    sum_congr rfl fun p _ => sum_comm, sum_comm, ← seqProd_const, trace]
  refine sum_le_sum fun a _ => ?_
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm, diag_apply, seqProd_apply]
  refine sum_le_sum fun c _ => ?_
  have hnn (p : ℕ × ℕ) (v : V) : 0 ≤ (if c 0 = a ∧ c (Fin.last N) = a then
      ∏ i : Fin N, M p v i (c i.castSucc) (c i.succ) else 0) := by
    split_ifs
    · exact prod_nonneg fun i _ => hM0 _ _ _ _ _
    · exact le_rfl
  have hnn' (p : ℕ × ℕ) := sum_nonneg fun v (_ : v ∈ univ) => hnn p v
  by_cases hc : c 0 = a ∧ c (Fin.last N) = a
  swap
  · rw [ite_eq_right hc]; exact sum_nonneg fun p _ => hnn' p
  by_cases hz : ∀ i : Fin N, B (c i.castSucc) (c i.succ) ≠ 0
  swap
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    rw [ite_eq_left hc, prod_eq_zero (mem_univ i) hi]
    exact sum_nonneg fun p _ => hnn' p
  obtain ⟨i, j, hij, hv⟩ := hcon c (hc.1.trans hc.2.symm) hz
  obtain ⟨v, hvi, hvj⟩ := not_disjoint_iff.1 hv
  have hI : ((i : ℕ), (j : ℕ)) ∈ {p ∈ range N ×ˢ range N | p.1 < p.2} := by
    simp only [mem_filter, mem_product, mem_range]; exact ⟨⟨i.2, j.2⟩, hij⟩
  refine le_trans ?_ (single_le_sum (fun p _ => hnn' p) hI)
  refine le_trans (le_of_eq ?_) (single_le_sum (fun v _ => hnn _ v) (mem_univ v))
  rw [ite_eq_left hc, ite_eq_left hc]
  refine prod_congr rfl fun t _ => ?_
  rw [hM]
  split_ifs with ht
  · rcases ht with ht | ht
    · rw [Fin.ext ht, hit_of_mem hvi, one_mul]
    · rw [Fin.ext ht, hit_of_mem hvj, one_mul]
  · rw [one_mul]

private lemma one_le_trace_walkMatrix [Nonempty α] (Γ : SimpleGraph α) (hΓ : ∀ e, 0 < wt Γ e)
    (n : ℕ) : 1 ≤ trace (walkMatrix Γ ^ (2 * n)) := by
  refine one_le_trace (walkMatrix_transpose Γ) (u := fun e => √(wt Γ e)) ?_ ?_ _
  · ext e
    have h (f : α) : walkMatrix Γ e f * √(wt Γ f) = ad Γ e f * (√(wt Γ e))⁻¹ := by
      rw [walkMatrix_apply, mul_assoc, mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_pos.2 (hΓ f)).ne', mul_one]
    change ∑ f, walkMatrix Γ e f * √(wt Γ f) = √(wt Γ e)
    rw [sum_congr rfl fun f _ => h f, ← sum_mul, ← wt, ← div_eq_mul_inv, Real.div_sqrt]
  · exact sum_pos (fun e _ => by rw [Real.sq_sqrt (hΓ e).le]; exact hΓ e) univ_nonempty

end Powers

/-- Let each vertex `e` of `Γ` carry a set `inc e` of at most two points, disjoint for adjacent
vertices. If the minimum degree is large compared with the number of neighbours of a vertex whose
set contains a given point, then `Γ` has a closed walk of length `34` with pairwise disjoint
sets. -/
private lemma exists_closed_walk {V : Type*} [Finite V] [Nonempty α] (Γ : SimpleGraph α)
    (inc : α → Finset V) (hinc : ∀ e, #(inc e) ≤ 2)
    (hdisj : ∀ e f, Γ.Adj e f → Disjoint (inc e) (inc f))
    {δ s R : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hR : 1 ≤ R) (hdeg : ∀ e, δ ≤ wt Γ e)
    (hcod : ∀ e v, ∑ f, ad Γ e f * hit inc v f ≤ s)
    (hcard : (Fintype.card α : ℝ) ≤ R ^ 16) (hsmall : 2 * 34 ^ 2 * (s / δ) * (R + 1) < 1) :
    ∃ c : ZMod 34 → α, (∀ i, Γ.Adj (c i) (c (i + 1))) ∧
      ∀ i j, i ≠ j → Disjoint (inc (c i)) (inc (c j)) := by
  classical
  have := Fintype.ofFinite V
  set B := walkMatrix Γ with hBdef
  have hB : Bᵀ = B := walkMatrix_transpose Γ
  have ht1 : 1 ≤ trace (B ^ (2 * (16 + 1))) :=
    one_le_trace_walkMatrix Γ (fun e => hδ.trans_le (hdeg e)) _
  have hratio := trace_ratio hB (zero_lt_one.trans_le hR) 16 hcard ht1
  have hC : 0 ≤ s / δ := div_nonneg hs hδ.le
  have hdiag (e : α) : 0 ≤ (B ^ (2 * 16)) e e := by
    rw [pow_even_diag hB]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hPBP (v : V) : diagonal (hit inc v) * B * diagonal (hit inc v) = 0 := by
    ext e g
    rw [mul_diagonal, diagonal_mul, hBdef, walkMatrix_apply]
    change _ = (0 : ℝ)
    by_cases h1 : v ∈ inc e
    · by_cases h : Γ.Adj e g
      · rw [hit_of_notMem (disjoint_left.1 (hdisj e g h) h1), mul_zero]
      · rw [ad_of_not_adj h, zero_mul, mul_zero, zero_mul]
    · rw [hit_of_notMem h1, zero_mul, zero_mul]
  -- closed walks visiting a point at two times `t` steps apart
  have hpair (v : V) {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 33) :
      trace (diagonal (hit inc v) * B ^ t * diagonal (hit inc v) * B ^ (34 - t)) ≤
        s / δ * ∑ e, hit inc v e * (B ^ (2 * 16)) e e := by
    have h0 : 0 ≤ s / δ * ∑ e, hit inc v e * (B ^ (2 * 16)) e e :=
      mul_nonneg hC (sum_nonneg fun e _ => mul_nonneg (hit_nonneg inc v e) (hdiag e))
    rcases eq_or_lt_of_le ht with rfl | h2
    · rwa [pow_one, hPBP, zero_mul, trace_zero]
    rcases eq_or_lt_of_le ht' with rfl | h3
    · rwa [mul_assoc (diagonal (hit inc v) * B ^ 33), trace_mul_comm, ← mul_assoc,
        show 34 - 33 = 1 from rfl, pow_one, hPBP, zero_mul, trace_zero]
    · exact (trace_mix hB _ h2 (by omega) (by omega)).trans
        (visit_bound hB _ (walkMatrix_hit Γ inc hδ hs hdeg v fun e => hcod e v) 16)
  have hpairs {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 33) :
      ∑ v, trace (diagonal (hit inc v) * B ^ t * diagonal (hit inc v) * B ^ (34 - t)) ≤
        2 * (s / δ) * trace (B ^ (2 * 16)) := by
    refine (sum_le_sum fun v _ => hpair v ht ht').trans ?_
    rw [← mul_sum, sum_comm, mul_comm (2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [trace, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul, diag_apply, sum_hit]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hinc e) (hdiag e)
  by_contra! hcon
  have hB0 (e f : α) : 0 ≤ B e f := mul_nonneg (ad_nonneg Γ e f) (by positivity)
  have key := trace_le_visits hB0 inc 34 fun c hc hz => by
    obtain ⟨i, j, hij, hv⟩ : ∃ i j : Fin 34, i ≠ j ∧
        ¬ Disjoint (inc (c i.castSucc)) (inc (c j.castSucc)) :=
      hcon (fun i => c (Fin.castSucc (n := 34) i)) fun i => by
        refine (closed_succ c hc i).symm ▸ ?_
        by_contra h
        exact hz i (by rw [hBdef, walkMatrix_apply, ad_of_not_adj h, zero_mul])
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, hv⟩
    · exact ⟨j, i, h, fun h' => hv h'.symm⟩
  have hsum := key.trans (sum_le_card_nsmul _ _ (2 * (s / δ) * trace (B ^ (2 * 16)))
    fun p hp => by
      simp only [mem_filter, mem_product, mem_range] at hp
      exact hpairs (by omega) (by omega))
  rw [nsmul_eq_mul] at hsum
  have hI : ((#{p ∈ range 34 ×ˢ range 34 | p.1 < p.2} : ℕ) : ℝ) ≤ 34 ^ 2 := by
    have : #{p ∈ range 34 ×ˢ range 34 | p.1 < p.2} ≤ 34 * 34 :=
      (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have ht0 : 0 ≤ trace (B ^ (2 * 16)) := sum_nonneg fun e _ => hdiag e
  change 1 ≤ trace (B ^ 34) at ht1
  change _ ≤ (R + 1) * trace (B ^ 34) at hratio
  have h1 : trace (B ^ 34) ≤ 34 ^ 2 * (2 * (s / δ) * ((R + 1) * trace (B ^ 34))) :=
    hsum.trans (mul_le_mul hI (mul_le_mul_of_nonneg_left hratio (by positivity))
      (by positivity) (by positivity))
  have h2 : (2 * 34 ^ 2 * (s / δ) * (R + 1)) * trace (B ^ 34) < 1 * trace (B ^ 34) :=
    mul_lt_mul_of_pos_right hsmall (by linarith)
  linarith

end ClosedWalks

/-! ### Graphs that are sparse at every scale -/

section Sparse

variable {V : Type*}

/-- The graph `G` has few edges inside every vertex set, at all scales. -/
private def Sparse (G : SimpleGraph V) (q β : ℝ) : Prop :=
  ∀ U : Finset V, arcs G U U ≤ 2 * q * (#U : ℝ) ^ (2 - β)

private lemma Sparse.pair {G : SimpleGraph V} {q β : ℝ} (h : Sparse G q β) (hq : 0 ≤ q)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) {U : Finset V} (hU : U.Nonempty) (W : Finset V) :
    arcs G U W ≤ 8 * q * (#W + #U) * (#U : ℝ) ^ (1 - β) := by
  classical
  have hu : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have hpow : 0 ≤ (#U : ℝ) ^ (1 - β) := by positivity
  have small (W : Finset V) (hW : #W ≤ #U) : arcs G U W ≤ 8 * q * #U * (#U : ℝ) ^ (1 - β) := by
    have h1 : (#(U ∪ W) : ℝ) ≤ 2 * #U := by
      have : #(U ∪ W) ≤ 2 * #U := (card_union_le U W).trans (by omega)
      exact_mod_cast this
    calc arcs G U W ≤ arcs G (U ∪ W) (U ∪ W) := arcs_mono G subset_union_left subset_union_right
      _ ≤ 2 * q * (#(U ∪ W) : ℝ) ^ (2 - β) := h _
      _ ≤ 2 * q * (2 * #U) ^ (2 - β) := by gcongr; linarith
      _ = 2 * q * (2 ^ (2 - β) * (#U * (#U : ℝ) ^ (1 - β))) := by
        rw [Real.mul_rpow (by norm_num) hu.le, show 2 - β = 1 + (1 - β) by ring,
          Real.rpow_add hu, Real.rpow_one]
      _ ≤ 2 * q * (2 ^ (2 : ℝ) * (#U * (#U : ℝ) ^ (1 - β))) := by
        gcongr
        · norm_num
        · linarith
      _ = _ := by norm_num; ring
  induction hn : #W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    rcases le_or_gt #W #U with hW | hW
    · refine (small W hW).trans ?_
      gcongr
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · obtain ⟨W', hW', hc⟩ := exists_subset_card_eq hW.le
      have h1 : arcs G U W = arcs G U (W \ W') + arcs G U W' := by
        unfold arcs; rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ => (sum_sdiff hW').symm
      have h2 : #(W \ W') = n - #U := by rw [card_sdiff_of_subset hW', hn, hc]
      have h3 := ih (n - #U) (by have := hU.card_pos; omega) (W \ W') h2
      have h4 := small W' hc.le
      rw [Nat.cast_sub (by omega)] at h3
      rw [h1]
      nlinarith

variable [Fintype V]

/-- The number of common neighbours of `x` and `x'`. -/
private noncomputable def cod (G : SimpleGraph V) (x x' : V) : ℝ := ∑ y, ad G x y * ad G x' y

private lemma cod_nonneg (G : SimpleGraph V) (x x' : V) : 0 ≤ cod G x x' :=
  sum_nonneg fun y _ => mul_nonneg (ad_nonneg G x y) (ad_nonneg G x' y)

private lemma cod_comm (G : SimpleGraph V) (x x' : V) : cod G x x' = cod G x' x :=
  sum_congr rfl fun _ _ => mul_comm _ _

/-- Heavy partners of a vertex contribute little to the codegree square sum. -/
private lemma heavy_sum {G : SimpleGraph V} {q β D W : ℝ} (h : Sparse G q β) (hq : 0 < q)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2) (x : V) (hx : wt G x ≤ W) (hW : 1 ≤ W)
    (hD : 16 * q * W ^ (1 - β) ≤ D) :
    ∑ x' with D < cod G x x', cod G x x' ^ 2 ≤
      256 * q ^ 2 * wt G x ^ 2 * (W ^ (1 - 2 * β) * (1 + Real.log W)) := by
  classical
  set H : Finset V := {x' | D < cod G x x'} with hH
  set N : Finset V := {y | G.Adj x y} with hN
  have hN1 (y) (hy : y ∈ N) : ad G x y = 1 := ad_of_adj (mem_filter.1 hy).2
  have hN0 (y) (hy : y ∉ N) : ad G x y = 0 :=
    ad_of_not_adj fun h => hy (mem_filter.2 ⟨mem_univ y, h⟩)
  have hw : wt G x = #N := by
    rw [wt, ← sum_subset (subset_univ N) fun y _ hy => hN0 y hy, sum_congr rfl hN1]; simp
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hcodN (x') : cod G x x' = ∑ y ∈ N, ad G x' y := by
    rw [cod, ← sum_subset (subset_univ N) fun y _ hy => by rw [hN0 y hy, zero_mul]]
    exact sum_congr rfl fun y hy => by rw [hN1 y hy, one_mul]
  have harcs (A : Finset V) : ∑ x' ∈ A, cod G x x' = arcs G A N :=
    sum_congr rfl fun x' _ => hcodN x'
  -- there are at most `deg x` heavy partners
  have hHN : #H ≤ #N := by
    by_contra! hlt
    have hHne : H.Nonempty := card_pos.1 (by omega)
    have hNne : N.Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h0
      obtain ⟨x', hx'⟩ := hHne
      have : D < cod G x x' := (mem_filter.1 hx').2
      rw [hcodN, h0, sum_empty] at this
      linarith
    have h1 : D * #H < arcs G H N := by
      rw [← harcs, mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_lt_sum_of_nonempty hHne fun x' hx' => (mem_filter.1 hx').2
    have h2 := h.pair hq.le hβ (by linarith) hNne H
    rw [arcs_comm] at h1
    have h3 : (#N : ℝ) ≤ #H := by exact_mod_cast hlt.le
    have h4 : (#N : ℝ) ^ (1 - β) ≤ W ^ (1 - β) := by
      rw [← hw]; exact Real.rpow_le_rpow (wt_nonneg G x) hx (by linarith)
    have h5 : 8 * q * (#H + #N) * (#N : ℝ) ^ (1 - β) ≤ D * #H := by
      calc _ ≤ 8 * q * (#H + #H) * W ^ (1 - β) := by gcongr
        _ = 16 * q * W ^ (1 - β) * #H := by ring
        _ ≤ _ := by gcongr
    linarith
  -- sum over the heavy partners in decreasing order
  have hsum (n : ℕ) (A : Finset V) (hA : A ⊆ H) (hn : #A = n) :
      ∑ x' ∈ A, cod G x x' ^ 2 ≤
        256 * q ^ 2 * wt G x ^ 2 * ∑ i ∈ range n, ((i + 1 : ℕ) : ℝ) ^ (-(2 * β)) := by
    induction n generalizing A with
    | zero => rw [card_eq_zero.1 hn]; simp
    | succ n ih =>
      have hAne : A.Nonempty := card_pos.1 (by omega)
      obtain ⟨a, ha, hmin⟩ := exists_min_image A (cod G x) hAne
      have h1 : ((n + 1 : ℕ) : ℝ) * cod G x a ≤ arcs G A N := by
        rw [← harcs, ← hn, ← nsmul_eq_mul]
        exact card_nsmul_le_sum A _ _ hmin
      have h2 := h.pair hq.le hβ (by linarith) hAne N
      have h3 : (#A : ℝ) ≤ #N := by exact_mod_cast (card_le_card hA).trans hHN
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [hn] at h2 h3
      have h4 : cod G x a ≤ 16 * q * wt G x * ((n + 1 : ℕ) : ℝ) ^ (-β) := by
        have h5 : ((n + 1 : ℕ) : ℝ) * cod G x a ≤
            ((n + 1 : ℕ) : ℝ) * (16 * q * wt G x * ((n + 1 : ℕ) : ℝ) ^ (-β)) := by
          calc _ ≤ 8 * q * (#N + (n + 1 : ℕ)) * ((n + 1 : ℕ) : ℝ) ^ (1 - β) := h1.trans h2
            _ ≤ 8 * q * (#N + #N) * ((n + 1 : ℕ) : ℝ) ^ (1 - β) := by gcongr
            _ = _ := by
              rw [hw, sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]; ring
        exact le_of_mul_le_mul_left h5 hpos
      have h6 : cod G x a ^ 2 ≤
          256 * q ^ 2 * wt G x ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(2 * β)) := by
        calc _ ≤ (16 * q * wt G x * ((n + 1 : ℕ) : ℝ) ^ (-β)) ^ 2 :=
              pow_le_pow_left₀ (cod_nonneg G x a) h4 2
          _ = _ := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ (-β)), ← Real.rpow_mul hpos.le,
              show -β * ((2 : ℕ) : ℝ) = -(2 * β) by push_cast; ring]
            ring
      have h7 := ih (A.erase a) ((erase_subset _ _).trans hA) (by rw [card_erase_of_mem ha]; omega)
      rw [← add_sum_erase A _ ha, sum_range_succ, mul_add]
      linarith
  refine (hsum _ H Subset.rfl rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases Nat.eq_zero_or_pos #H with h0 | h0
  · rw [h0, sum_range_zero]
    have := Real.log_nonneg hW
    positivity
  have h1 : (1 : ℝ) ≤ #H := by exact_mod_cast h0
  have h2 : (#H : ℝ) ≤ W := le_trans (by exact_mod_cast hHN) (hw ▸ hx)
  have h3 : ∑ i ∈ range #H, ((i + 1 : ℕ) : ℝ) ^ (-(2 * β)) ≤
      (#H : ℝ) ^ (1 - 2 * β) * ∑ i ∈ range #H, (((i + 1 : ℕ) : ℝ))⁻¹ := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hpos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have : ((i + 1 : ℕ) : ℝ) ≤ #H := by exact_mod_cast mem_range.1 hi
    calc _ = ((i + 1 : ℕ) : ℝ) ^ (1 - 2 * β) * (((i + 1 : ℕ) : ℝ))⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring
      _ ≤ _ := by gcongr; linarith
  refine h3.trans ?_
  have h4 : ∑ i ∈ range #H, (((i + 1 : ℕ) : ℝ))⁻¹ ≤ 1 + Real.log #H := by
    have := harmonic_le_one_add_log #H
    rwa [harmonic, Rat.cast_sum, sum_congr rfl fun i _ => by rw [Rat.cast_inv, Rat.cast_natCast]]
      at this
  have h5 : Real.log #H ≤ Real.log W := Real.log_le_log (by linarith) h2
  have h6 := Real.log_nonneg h1
  gcongr
  · linarith
  · linarith

private lemma sum_cod (G : SimpleGraph V) : ∑ x, ∑ x', cod G x x' = ∑ y, wt G y ^ 2 := by
  unfold cod wt
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sq, sum_mul_sum]
  simp only [ad_comm G _ y]

private lemma codegree_sq_sum_lower (G : SimpleGraph V) :
    (∑ x, wt G x ^ 2) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * ∑ x, ∑ x', cod G x x' ^ 2 := by
  rw [← sum_cod, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (V × V)))
    (f := fun p => cod G p.1 p.2)
  rwa [card_univ, Fintype.card_prod, Nat.cast_mul, ← sq] at this

end Sparse

/-! ### Opposite edges of light four-cycles -/

section Rungs

variable {V : Type*} [Fintype V]

private lemma sum_pairs (G : SimpleGraph V) [Fintype {p : V × V // G.Adj p.1 p.2}]
    (F : V → V → ℝ) :
    ∑ p : {p : V × V // G.Adj p.1 p.2}, F p.1.1 p.1.2 = ∑ x, ∑ y, ad G x y * F x y := by
  classical
  rw [← Finset.sum_subtype ({p : V × V | G.Adj p.1 p.2} : Finset (V × V)) (by simp)
    (fun p => F p.1 p.2), sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rw [ad_of_adj h, one_mul]
  · rw [ad_of_not_adj h, zero_mul]

/-- Two vertices are light partners if they are distinct with at most `D` common neighbours. -/
private def Light (G : SimpleGraph V) (D : ℝ) (x x' : V) : Prop := x ≠ x' ∧ cod G x x' ≤ D

/-- The indicator of light partners. -/
private noncomputable def light (G : SimpleGraph V) (D : ℝ) (x x' : V) : ℝ := by
  classical exact if Light G D x x' then 1 else 0

private lemma light_nonneg (G : SimpleGraph V) (D : ℝ) (x x' : V) : 0 ≤ light G D x x' := by
  unfold light; split_ifs <;> norm_num

private lemma light_le_one (G : SimpleGraph V) (D : ℝ) (x x' : V) : light G D x x' ≤ 1 := by
  unfold light; split_ifs <;> norm_num

/-- The edges of `G` as ordered pairs, two being adjacent when they are opposite edges of a
four-cycle whose diagonals are light. -/
private def rungs (G : SimpleGraph V) (D : ℝ) :
    SimpleGraph {p : V × V // G.Adj p.1 p.2} where
  Adj p p' := G.Adj p.1.1 p'.1.2 ∧ G.Adj p'.1.1 p.1.2 ∧ Light G D p.1.1 p'.1.1 ∧
    Light G D p.1.2 p'.1.2
  symm := ⟨fun p p' h => ⟨h.2.1, h.1, ⟨h.2.2.1.1.symm, by rw [cod_comm]; exact h.2.2.1.2⟩,
    ⟨h.2.2.2.1.symm, by rw [cod_comm]; exact h.2.2.2.2⟩⟩⟩
  loopless := ⟨fun p h => h.2.2.1.1 rfl⟩

private lemma ad_rungs (G : SimpleGraph V) (D : ℝ) (p p' : {p : V × V // G.Adj p.1 p.2}) :
    ad (rungs G D) p p' = ad G p.1.1 p'.1.2 * ad G p'.1.1 p.1.2 *
      (light G D p.1.1 p'.1.1 * light G D p.1.2 p'.1.2) := by
  have h : (rungs G D).Adj p p' ↔ G.Adj p.1.1 p'.1.2 ∧ G.Adj p'.1.1 p.1.2 ∧
      Light G D p.1.1 p'.1.1 ∧ Light G D p.1.2 p'.1.2 := Iff.rfl
  unfold ad light
  by_cases h1 : G.Adj p.1.1 p'.1.2 <;> by_cases h2 : G.Adj p'.1.1 p.1.2 <;>
    by_cases h3 : Light G D p.1.1 p'.1.1 <;> by_cases h4 : Light G D p.1.2 p'.1.2 <;>
    simp [h, h1, h2, h3, h4]

/-- Contribution of the pairs that are not light to the codegree square sum. -/
private lemma not_light_sum {G : SimpleGraph V} {q β D W : ℝ} (h : Sparse G q β) (hq : 0 < q)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2) (hx : ∀ x, wt G x ≤ W) (hW : 1 ≤ W)
    (hD : 16 * q * W ^ (1 - β) ≤ D) :
    ∑ x, ∑ x', cod G x x' ^ 2 * (1 - light G D x x') ≤
      (256 * q ^ 2 * (W ^ (1 - 2 * β) * (1 + Real.log W)) + 1) * ∑ x, wt G x ^ 2 := by
  classical
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h1 := heavy_sum h hq hβ hβ' x (hx x) hW hD
  have h2 : cod G x x = wt G x := sum_congr rfl fun y _ => ad_mul_self G x y
  have h3 : ∑ x', cod G x x' ^ 2 * (1 - light G D x x') ≤
      ∑ x', ((if D < cod G x x' then cod G x x' ^ 2 else 0) +
        if x' = x then cod G x x' ^ 2 else 0) := by
    refine sum_le_sum fun x' _ => ?_
    have h0 := sq_nonneg (cod G x x')
    by_cases hl : Light G D x x'
    · rw [light, ite_eq_left hl, sub_self, mul_zero]; split_ifs <;> positivity
    · rw [light, ite_eq_right hl, sub_zero, mul_one]
      by_cases he : x' = x
      · rw [ite_eq_left he]; split_ifs <;> linarith
      · have : D < cod G x x' := by
          by_contra! hle; exact hl ⟨Ne.symm he, hle⟩
        rw [ite_eq_left this, ite_eq_right he, add_zero]
  rw [sum_add_distrib, ← sum_filter, sum_ite_eq' univ x, ite_eq_left (mem_univ x), h2] at h3
  linarith

/-- The four-cycles with a diagonal that is not light are few. -/
private lemma rungs_count {G : SimpleGraph V} [Fintype {p : V × V // G.Adj p.1 p.2}]
    {q β D W : ℝ} (h : Sparse G q β) (hq : 0 < q)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2) (hx : ∀ x, wt G x ≤ W) (hW : 1 ≤ W)
    (hD : 16 * q * W ^ (1 - β) ≤ D) :
    ∑ x, ∑ x', cod G x x' ^ 2 -
      2 * ((256 * q ^ 2 * (W ^ (1 - 2 * β) * (1 + Real.log W)) + 1) * ∑ x, wt G x ^ 2) ≤
      ∑ p, wt (rungs G D) p := by
  -- the weight of the closed walk `x, y, x', y'`
  let c (x x' y y' : V) : ℝ := ad G x y * ad G x' y * (ad G x y' * ad G x' y')
  have hc (x x' y y' : V) : 0 ≤ c x x' y y' :=
    mul_nonneg (mul_nonneg (ad_nonneg _ _ _) (ad_nonneg _ _ _))
      (mul_nonneg (ad_nonneg _ _ _) (ad_nonneg _ _ _))
  have hcod (x x' : V) : cod G x x' ^ 2 = ∑ y, ∑ y', c x x' y y' := by rw [sq, cod, sum_mul_sum]
  have hZ : ∑ p, wt (rungs G D) p =
      ∑ x, ∑ x', ∑ y, ∑ y', c x x' y y' * (light G D x x' * light G D y y') := by
    have h2 (p : {p : V × V // G.Adj p.1 p.2}) : wt (rungs G D) p = ∑ x', ∑ y', ad G x' y' *
        (ad G p.1.1 y' * ad G x' p.1.2 * (light G D p.1.1 x' * light G D p.1.2 y')) := by
      rw [wt, ← sum_pairs]; exact sum_congr rfl fun p' _ => ad_rungs G D p p'
    rw [sum_congr rfl fun p _ => h2 p, sum_pairs G fun x y => ∑ x', ∑ y', ad G x' y' *
      (ad G x y' * ad G x' y * (light G D x x' * light G D y y'))]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    ring
  have hbad := not_light_sum h hq hβ hβ' hx hW hD
  have hb1 : ∑ x, ∑ x', cod G x x' ^ 2 * (1 - light G D x x') =
      ∑ x, ∑ x', ∑ y, ∑ y', c x x' y y' * (1 - light G D x x') := by
    simp only [hcod, sum_mul]
  have hb2 : ∑ x, ∑ x', cod G x x' ^ 2 * (1 - light G D x x') =
      ∑ x, ∑ x', ∑ y, ∑ y', c x x' y y' * (1 - light G D y y') := by
    rw [hb1]
    calc _ = ∑ y, ∑ y', ∑ x, ∑ x', c x x' y y' * (1 - light G D y y') := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => sum_congr rfl fun y _ =>
            sum_congr rfl fun y' _ => ?_
          simp only [c]
          rw [ad_comm G x y, ad_comm G x' y, ad_comm G x y', ad_comm G x' y']
          ring
      _ = _ := by
          rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
  have hmain : ∑ x, ∑ x', cod G x x' ^ 2 ≤ ∑ p, wt (rungs G D) p +
      ∑ x, ∑ x', cod G x x' ^ 2 * (1 - light G D x x') +
      ∑ x, ∑ x', cod G x x' ^ 2 * (1 - light G D x x') := by
    nth_rw 2 [hb2]
    rw [hZ, hb1]
    simp only [hcod, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun x' _ => sum_le_sum fun y _ =>
      sum_le_sum fun y' _ => ?_
    rw [← mul_add, ← mul_add]
    refine le_mul_of_one_le_right (hc x x' y y') ?_
    nlinarith [light_le_one G D x x', light_le_one G D y y']
  linarith

/-- The two ends of an edge. -/
private noncomputable def ends (G : SimpleGraph V) (p : {p : V × V // G.Adj p.1 p.2}) :
    Finset V := by
  classical exact {p.1.1, p.1.2}

omit [Fintype V] in
private lemma mem_ends {G : SimpleGraph V} {p : {p : V × V // G.Adj p.1 p.2}} {v : V} :
    v ∈ ends G p ↔ v = p.1.1 ∨ v = p.1.2 := by
  classical simp [ends]

private lemma rungs_codegree {G : SimpleGraph V} [Fintype {p : V × V // G.Adj p.1 p.2}] {D : ℝ}
    (hD : 0 ≤ D) (p : {p : V × V // G.Adj p.1 p.2}) (v : V) :
    ∑ p', ad (rungs G D) p p' * hit (ends G) v p' ≤ 2 * D := by
  classical
  have hlight (x : V) : cod G x v * light G D x v ≤ D := by
    unfold light; split_ifs with h
    · rw [mul_one]; exact h.2
    · rwa [mul_zero]
  have h0 (a b c d : V) : ad G a b * light G D c d ≤ 1 :=
    (mul_le_of_le_one_left (light_nonneg _ _ _ _) (ad_le_one _ _ _)).trans (light_le_one _ _ _ _)
  let F (x y : V) : ℝ := ad G p.1.1 y * ad G x p.1.2 * (light G D p.1.1 x * light G D p.1.2 y)
  have h1 : ∑ y, ad G v y * F v y ≤ D := by
    refine le_trans ?_ (hlight p.1.1)
    rw [cod, sum_mul]
    refine sum_le_sum fun y _ => ?_
    calc _ = ad G p.1.1 y * ad G v y * light G D p.1.1 v *
          (ad G v p.1.2 * light G D p.1.2 y) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (ad_nonneg _ _ _)
          (ad_nonneg _ _ _)) (light_nonneg _ _ _ _)) (h0 _ _ _ _)
  have h2 : ∑ x, ad G x v * F x v ≤ D := by
    refine le_trans ?_ (hlight p.1.2)
    rw [cod, sum_mul]
    refine sum_le_sum fun x _ => ?_
    calc _ = ad G p.1.2 x * ad G v x * light G D p.1.2 v *
          (ad G p.1.1 v * light G D p.1.1 x) := by
          simp only [F]; rw [ad_comm G x v, ad_comm G x p.1.2]; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (ad_nonneg _ _ _)
          (ad_nonneg _ _ _)) (light_nonneg _ _ _ _)) (h0 _ _ _ _)
  calc _ ≤ ∑ p' : {p : V × V // G.Adj p.1 p.2}, F p'.1.1 p'.1.2 *
        ((if p'.1.1 = v then 1 else 0) + if p'.1.2 = v then 1 else 0) := by
        refine sum_le_sum fun p' _ => ?_
        rw [ad_rungs]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
          (mul_nonneg (ad_nonneg _ _ _) (ad_nonneg _ _ _))
          (mul_nonneg (light_nonneg _ _ _ _) (light_nonneg _ _ _ _)))
        by_cases hv : v ∈ ends G p'
        · rw [hit_of_mem hv]
          rcases mem_ends.1 hv with h | h
          · rw [ite_eq_left h.symm]; split_ifs <;> norm_num
          · rw [ite_eq_left (c := p'.1.2 = v) h.symm]; split_ifs <;> norm_num
        · rw [hit_of_notMem hv]; split_ifs <;> norm_num
    _ = ∑ y, ad G v y * F v y + ∑ x, ad G x v * F x v := by
        rw [sum_pairs G fun x y => F x y *
          ((if x = v then 1 else 0) + if y = v then 1 else 0)]
        simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
        rw [sum_comm]
        simp
    _ ≤ _ := by linarith

/-- A closed walk of length `34` in the graph of rungs with disjoint rungs gives the cubic graph. -/
private lemma ladder_of_walk {G : SimpleGraph V} {D : ℝ}
    (c : ZMod 34 → {p : V × V // G.Adj p.1 p.2}) (hc : ∀ i, (rungs G D).Adj (c i) (c (i + 1)))
    (hc' : ∀ i j, i ≠ j → Disjoint (ends G (c i)) (ends G (c j))) :
    SimpleGraph.IsContained ladder G := by
  have hcross {i j : ZMod 34} (hij : j = i ∨ j = i + 1 ∨ i = j + 1) :
      G.Adj (c i).1.1 (c j).1.2 := by
    rcases hij with rfl | rfl | rfl
    · exact (c j).2
    · exact (hc i).1
    · exact (hc j).2.1
  let φ (a : ZMod 34 × Bool) : V := if a.2 then (c a.1).1.2 else (c a.1).1.1
  have hφmem (a) : φ a ∈ ends G (c a.1) := by
    simp only [φ, mem_ends]; split_ifs <;> simp
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
  · rintro ⟨i, b⟩ ⟨j, b'⟩ hab
    rw [ladder_adj] at hab
    cases b <;> cases b' <;> simp only [ne_eq, not_true_eq_false, false_and] at hab
    · exact hcross hab.2
    · refine (hcross (i := j) (j := i) ?_).symm
      rcases hab.2 with h | h | h
      · exact .inl h.symm
      · exact .inr (.inr h)
      · exact .inr (.inl h)
  · rintro ⟨i, b⟩ ⟨j, b'⟩ hab
    have hab : φ (i, b) = φ (j, b') := hab
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hc' i j hij) (hφmem (i, b)) (hab ▸ hφmem (j, b'))
    have hne := (c i).2.ne
    cases b <;> cases b'
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl

/-- A sparse graph with bounded degrees in which light four-cycles are numerous contains the cubic
graph. -/
private lemma contains_ladder (G : SimpleGraph V) {q β D W R : ℝ}
    (h : Sparse G q β) (hq : 0 < q) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2)
    (hx : ∀ x, wt G x ≤ W) (hW : 1 ≤ W) (hD : 16 * q * W ^ (1 - β) ≤ D) (hR : 1 ≤ R)
    (hcard : (Fintype.card V : ℝ) ^ 2 ≤ R ^ 16) (hS : 0 < ∑ x, wt G x ^ 2)
    (htail : 4 * (256 * q ^ 2 * (W ^ (1 - 2 * β) * (1 + Real.log W)) + 1) *
      (Fintype.card V : ℝ) ^ 2 ≤ ∑ x, wt G x ^ 2)
    (hgain : 2 * 34 ^ 2 * (2 * D) * (R + 1) * (4 * ∑ x, wt G x) * (Fintype.card V : ℝ) ^ 2
      < (∑ x, wt G x ^ 2) ^ 2) :
    SimpleGraph.IsContained ladder G := by
  classical
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  have hZ := rungs_count h hq hβ hβ' hx hW hD
  have hlow := codegree_sq_sum_lower G
  set S := ∑ x, wt G x ^ 2 with hSdef
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set Z := ∑ p, wt (rungs G D) p with hZdef
  -- many light four-cycles
  have hZlow : S ^ 2 ≤ 2 * n ^ 2 * Z := by
    set C := ∑ x, ∑ x', cod G x x' ^ 2
    set E := 256 * q ^ 2 * (W ^ (1 - 2 * β) * (1 + Real.log W)) + 1
    have h1 : 4 * E * n ^ 2 * S ≤ S * S := mul_le_mul_of_nonneg_right htail hS.le
    have h2 : n ^ 2 * (C - 2 * (E * S)) ≤ n ^ 2 * Z := mul_le_mul_of_nonneg_left hZ (by positivity)
    linarith
  have hZ0 : 0 < Z := by
    have h1 : 0 < S ^ 2 := by positivity
    by_contra! hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * n ^ 2) hle]
  have hn0 : 0 < 2 * n ^ 2 := by
    by_contra! hle
    have h1 : 0 < S ^ 2 := by positivity
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hZ0.le]
  have hNcard : (Fintype.card {p : V × V // G.Adj p.1 p.2} : ℝ) = ∑ x, wt G x := by
    have := sum_pairs G (fun _ _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    exact this
  obtain ⟨T, hT, hTdeg⟩ := exists_min_degree hZ0
  rw [← hZdef, hNcard] at hTdeg
  set N := ∑ x, wt G x with hNdef
  have hN0 : 0 < N := by
    rw [← hNcard]
    obtain ⟨p, -⟩ := hT
    exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p⟩)
  have : Nonempty T := hT.to_subtype
  obtain ⟨c, hc, hc'⟩ := exists_closed_walk ((rungs G D).comap (Subtype.val : T → _))
    (fun p => ends G p.1) (δ := Z / (2 * N)) (s := 2 * D) (R := R) (fun p => card_le_two)
    (fun p p' hp => by
      have hp : (rungs G D).Adj p.1 p'.1 := hp
      refine disjoint_left.2 fun v hv hv' => ?_
      rcases mem_ends.1 hv with rfl | rfl <;> rcases mem_ends.1 hv' with h | h
      · exact hp.2.2.1.1 h
      · exact hp.1.ne h
      · exact hp.2.1.ne h.symm
      · exact hp.2.2.2.1 h)
    (by positivity) (by positivity) hR
    (fun p => (hTdeg p.1 p.2).trans (le_of_eq (sum_coe_sort T (ad (rungs G D) p.1)).symm))
    (fun p v => by
      refine le_trans ?_ (rungs_codegree hD0 p.1 v)
      refine (le_of_eq (sum_coe_sort T fun p' => ad (rungs G D) p.1 p' * hit (ends G) v p')).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun p' _ _ =>
          mul_nonneg (ad_nonneg _ _ _) (hit_nonneg _ _ _)))
    (by
      refine le_trans ?_ hcard
      have h1 : Fintype.card T ≤ Fintype.card V ^ 2 := by
        refine (Fintype.card_subtype_le _).trans ((Fintype.card_subtype_le _).trans ?_)
        rw [Fintype.card_prod, sq]
      rw [hn]; exact_mod_cast h1)
    (by
      have h1 : 2 * 34 ^ 2 * (2 * D / (Z / (2 * N))) * (R + 1) =
          2 * 34 ^ 2 * (2 * D) * (R + 1) * (2 * N) / Z := by field_simp
      rw [h1, div_lt_one hZ0]
      refine lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ hZlow) hn0.le
      calc _ = 2 * 34 ^ 2 * (2 * D) * (R + 1) * (4 * N) * n ^ 2 := by ring
        _ < _ := hgain)
  exact ladder_of_walk (fun i => (c i).1) hc hc'

/-- Deleting the edges at vertices of large degree. -/
private lemma truncate (G : SimpleGraph V) {q β W : ℝ} (h : Sparse G q β) (hq : 0 < q)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 2) (hW : 0 < W) :
    ∃ G' ≤ G, (∀ x, wt G' x ≤ W) ∧ Sparse G' q β ∧
      ∑ x, wt G x - 32 * q * Fintype.card V * ((∑ x, wt G x) / W) ^ (1 - β) ≤ ∑ x, wt G' x := by
  classical
  let U : Finset V := {x | W < wt G x}
  let G' : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∉ U ∧ y ∉ U
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have hle : G' ≤ G := fun x y h => h.1
  have had (x y) : ad G' x y ≤ ad G x y := by
    by_cases h1 : G'.Adj x y
    · rw [ad_of_adj h1, ad_of_adj (hle h1)]
    · rw [ad_of_not_adj h1]; exact ad_nonneg G x y
  refine ⟨G', hle, fun x => ?_, fun A => ?_, ?_⟩
  · by_cases hx : x ∈ U
    · have : wt G' x = 0 := sum_eq_zero fun y _ => ad_of_not_adj fun h => h.2.1 hx
      rw [this]; exact hW.le
    · refine (sum_le_sum fun y _ => had x y).trans ?_
      by_contra! hlt; exact hx (mem_filter.2 ⟨mem_univ _, hlt⟩)
  · exact (sum_le_sum fun x _ => sum_le_sum fun y _ => had x y).trans (h A)
  · have h1 : ∑ x, wt G x ≤ ∑ x, wt G' x + 2 * arcs G U univ := by
      have h2 : arcs G U univ = ∑ x, ∑ y, if x ∈ U then ad G x y else 0 := by
        simp only [arcs, sum_ite_irrel, sum_const_zero]
        rw [← sum_filter]; simp
      have h3 : arcs G U univ = ∑ x, ∑ y, if y ∈ U then ad G x y else 0 := by
        rw [arcs_comm, arcs]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter]; simp
      rw [two_mul]
      nth_rw 1 [h2]
      rw [h3]
      unfold wt
      simp only [← sum_add_distrib]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      have h0 := ad_nonneg G x y
      by_cases hx : x ∈ U
      · rw [ite_eq_left hx]; have := ad_nonneg G' x y; split_ifs <;> linarith
      by_cases hy : y ∈ U
      · rw [ite_eq_left hy, ite_eq_right hx]; have := ad_nonneg G' x y; linarith
      have : ad G' x y = ad G x y := ad_congr ⟨fun h => h.1, fun h => ⟨h, hx, hy⟩⟩
      rw [this, ite_eq_right hx, ite_eq_right hy]; linarith
    have hNW : 0 ≤ (∑ x, wt G x) / W := div_nonneg (sum_nonneg fun x _ => wt_nonneg G x) hW.le
    have h4 : arcs G U univ ≤ 16 * q * Fintype.card V * ((∑ x, wt G x) / W) ^ (1 - β) := by
      rcases U.eq_empty_or_nonempty with hU | hU
      · rw [hU, arcs, sum_empty]; positivity
      have h5 := h.pair hq.le hβ (by linarith) hU univ
      have h6 : (#U : ℝ) ≤ (∑ x, wt G x) / W := by
        rw [le_div_iff₀ hW, ← nsmul_eq_mul, ← sum_const]
        exact (sum_le_sum fun x hx => (mem_filter.1 hx).2.le).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => wt_nonneg G x)
      have h7 : (#U : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ U
      rw [card_univ] at h5
      calc _ ≤ _ := h5
        _ ≤ 8 * q * (Fintype.card V + Fintype.card V) * ((∑ x, wt G x) / W) ^ (1 - β) := by
          gcongr; linarith
        _ = _ := by ring
    linarith

end Rungs

/-! ### Extremal graphs of record density -/

section Extremal

private lemma eventually_tail {κ C : ℝ} (hκ : 0 < κ) (hC : 1 ≤ C) :
    ∀ᶠ x : ℝ in atTop, 1024 * ((2 * C * x ^ (19 / 24 : ℝ)) ^ κ *
      (1 + Real.log (2 * C * x ^ (19 / 24 : ℝ)))) + 4 ≤ x ^ κ := by
  have hy : Tendsto (fun x : ℝ => 2 * C * x ^ (19 / 24 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity)
  have h1 : ∀ᶠ y : ℝ in atTop, 1 + Real.log y ≤ y ^ (κ / 24) := by
    have h := (isLittleO_log_rpow_atTop (r := κ / 24) (by positivity)).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 := (tendsto_rpow_atTop (y := κ / 24) (by positivity)).eventually_ge_atTop 2
    filter_upwards [h, h2, eventually_ge_atTop 1] with y h h2 h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h3),
      abs_of_nonneg (by positivity)] at h
    linarith
  have h2 := (tendsto_rpow_atTop (y := κ * (101 / 576)) (by positivity)).eventually_ge_atTop
    (1028 * (2 * C) ^ (κ * (25 / 24)))
  filter_upwards [hy.eventually h1, h2, hy.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with x h1 h2 h3 h4
  set y := 2 * C * x ^ (19 / 24 : ℝ) with hydef
  have hx : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h5 : y ^ κ * (1 + Real.log y) ≤ y ^ (κ * (25 / 24)) := by
    rw [show κ * (25 / 24) = κ + κ / 24 by ring, Real.rpow_add hy0]; gcongr
  have h6 : (1 : ℝ) ≤ y ^ (κ * (25 / 24)) := Real.one_le_rpow h3 (by positivity)
  have h7 : y ^ (κ * (25 / 24)) = (2 * C) ^ (κ * (25 / 24)) * x ^ (κ * (475 / 576)) := by
    rw [hydef, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le]
    congr 2; ring
  calc _ ≤ 1028 * y ^ (κ * (25 / 24)) := by linarith
    _ = (1028 * (2 * C) ^ (κ * (25 / 24))) * x ^ (κ * (475 / 576)) := by rw [h7]; ring
    _ ≤ x ^ (κ * (101 / 576)) * x ^ (κ * (475 / 576)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

/-- All the numerical inequalities, for large `n`, uniformly in the normalised density `q`. -/
private lemma eventually_inequalities {β C : ℝ} (hβ : 1 / 4 ≤ β) (hβ' : β < 1 / 2) (hC : 1 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ q T S W : ℝ, 1 ≤ q →
      q * x ^ (2 - β) ≤ C * x ^ (5 / 3 : ℝ) →
      W = 2 * q * x ^ (1 - β + 1 / 8) →
      2 * q * x ^ (2 - β) - 32 * q * x * (2 * q * x ^ (2 - β) / W) ^ (1 - β) ≤ T →
      T ^ 2 ≤ x * S →
      1 ≤ W ∧ 0 < S ∧
      4 * (256 * q ^ 2 * (W ^ (1 - 2 * β) * (1 + Real.log W)) + 1) * x ^ 2 ≤ S ∧
      2 * 34 ^ 2 * (2 * (16 * q * W ^ (1 - β))) * (x ^ (1 / 8 : ℝ) + 1) * (4 * T) *
        x ^ 2 < S ^ 2 := by
  have hE := (tendsto_rpow_atTop (y := 1 / 16) (by norm_num)).eventually_gt_atTop 1183744
  filter_upwards [hE, eventually_tail (κ := 1 - 2 * β) (by linarith) hC, eventually_ge_atTop 1]
    with x hE htail hx1 q T S W hq hqC hW hT hTS
  have hx : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hW1 : 1 ≤ W := by
    have : 1 ≤ x ^ (1 - β + 1 / 8) := Real.one_le_rpow hx1 (by linarith)
    rw [hW]; nlinarith
  -- lower bound on the number of edges kept
  have hTlow : q * x ^ (2 - β) ≤ T := by
    have h1 : 2 * q * x ^ (2 - β) / W = x ^ (7 / 8 : ℝ) := by
      rw [hW, mul_div_mul_left _ _ (by positivity), ← Real.rpow_sub hx]; congr 1; ring
    have h2 : x ^ (2 - β) = x * (x ^ (7 / 8 : ℝ)) ^ (1 - β) * x ^ ((1 - β) / 8) := by
      rw [← Real.rpow_mul hx.le]
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
    have h3 : x ^ (1 / 16 : ℝ) ≤ x ^ ((1 - β) / 8) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h4 : 32 * (x * (x ^ (7 / 8 : ℝ)) ^ (1 - β)) ≤ x ^ (2 - β) := by
      rw [h2, mul_comm]; gcongr; linarith
    rw [h1] at hT
    have h5 := mul_le_mul_of_nonneg_left h4 hq0.le
    linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hTlow
  have hS0 : 0 < S := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos hx.le hle
    have : 0 < T ^ 2 := by positivity
    linarith
  refine ⟨hW1, hS0, ?_, ?_⟩
  · have h1 : W ≤ 2 * C * x ^ (19 / 24 : ℝ) := by
      have h2 : x ^ (1 - β + 1 / 8) = x ^ (2 - β) * x ^ (-(7 / 8) : ℝ) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      have h3 : x ^ (19 / 24 : ℝ) = x ^ (5 / 3 : ℝ) * x ^ (-(7 / 8) : ℝ) := by
        rw [← Real.rpow_add hx]; congr 1; norm_num
      rw [hW, h2, h3]
      have := mul_le_mul_of_nonneg_right hqC (Real.rpow_nonneg hx.le (-(7 / 8)))
      linarith
    have h2 : W ^ (1 - 2 * β) * (1 + Real.log W) ≤
        (2 * C * x ^ (19 / 24 : ℝ)) ^ (1 - 2 * β) *
          (1 + Real.log (2 * C * x ^ (19 / 24 : ℝ))) := by
      have h3 := Real.log_nonneg hW1
      have h4 := Real.log_le_log (by linarith) h1
      gcongr
      linarith
    set L := W ^ (1 - 2 * β) * (1 + Real.log W)
    have h3 : 1024 * L + 4 ≤ x ^ (1 - 2 * β) := by linarith
    have h4 : x * (q ^ 2 * (x ^ (1 - 2 * β) * x ^ 2)) ≤ x * S := by
      refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (by positivity) hTlow 2).trans hTS)
      rw [mul_pow, ← Real.rpow_natCast (x ^ (2 - β)), ← Real.rpow_mul hx.le,
        ← Real.rpow_natCast x, ← Real.rpow_add hx, mul_left_comm]
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]; congr 2; push_cast; ring
    have h5 := le_of_mul_le_mul_left h4 hx
    have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
    calc _ = (1024 * L * q ^ 2 + 4 * 1) * x ^ 2 := by ring
      _ ≤ (1024 * L * q ^ 2 + 4 * q ^ 2) * x ^ 2 := by gcongr
      _ = q ^ 2 * ((1024 * L + 4) * x ^ 2) := by ring
      _ ≤ q ^ 2 * (x ^ (1 - 2 * β) * x ^ 2) := by gcongr
      _ ≤ S := h5
  · have hWp : W ^ (1 - β) ≤ 2 * q * x ^ ((1 - β + 1 / 8) * (1 - β)) := by
      rw [hW, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le]
      gcongr
      exact Real.rpow_le_self_of_one_le (by linarith) (by linarith)
    have hR : x ^ (1 / 8 : ℝ) + 1 ≤ 2 * x ^ (1 / 8 : ℝ) := by
      have : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      linarith
    have hexp : x ^ ((1 - β + 1 / 8) * (1 - β)) * x ^ (1 / 8 : ℝ) * x ^ 4 * x ^ (1 / 16 : ℝ) ≤
        (x ^ (2 - β)) ^ 3 := by
      rw [← Real.rpow_natCast x, ← Real.rpow_natCast (x ^ (2 - β)), ← Real.rpow_mul hx.le,
        ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      push_cast; nlinarith
    -- compare with the cube of the number of edges
    have h1 : 2 * 34 ^ 2 * (2 * (16 * q * W ^ (1 - β))) * (x ^ (1 / 8 : ℝ) + 1) * 4 * x ^ 4 <
        T ^ 3 := by
      set P := x ^ ((1 - β + 1 / 8) * (1 - β)) with hP
      have hP0 : 0 < P := by positivity
      calc _ ≤ 2 * 34 ^ 2 * (2 * (16 * q * (2 * q * P))) * (2 * x ^ (1 / 8 : ℝ)) * 4 * x ^ 4 := by
            gcongr
        _ = q ^ 2 * (P * x ^ (1 / 8 : ℝ) * x ^ 4 * 1183744) := by ring
        _ < q ^ 2 * (P * x ^ (1 / 8 : ℝ) * x ^ 4 * x ^ (1 / 16 : ℝ)) := by gcongr
        _ ≤ q ^ 2 * (x ^ (2 - β)) ^ 3 := by gcongr
        _ ≤ q ^ 3 * (x ^ (2 - β)) ^ 3 := by gcongr; norm_num
        _ = (q * x ^ (2 - β)) ^ 3 := by ring
        _ ≤ T ^ 3 := by gcongr
    have h2 : (T ^ 2) ^ 2 ≤ (x * S) ^ 2 := by gcongr
    have h3 : x ^ 2 * (2 * 34 ^ 2 * (2 * (16 * q * W ^ (1 - β))) * (x ^ (1 / 8 : ℝ) + 1) *
        (4 * T) * x ^ 2) < x ^ 2 * S ^ 2 := by
      calc _ = (2 * 34 ^ 2 * (2 * (16 * q * W ^ (1 - β))) * (x ^ (1 / 8 : ℝ) + 1) * 4 * x ^ 4) *
            T := by ring
        _ < T ^ 3 * T := by gcongr
        _ = (T ^ 2) ^ 2 := by ring
        _ ≤ _ := h2
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left h3 (by positivity)

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma arcs_self_le {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V} (h : H.Free G)
    (U : Finset V) : arcs G U U ≤ 2 * SimpleGraph.extremalNumber #U H := by
  classical
  have h0 : arcs G U U = ∑ x, wt (G.induce (U : Set V)) x := by
    rw [arcs, ← sum_coe_sort U]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_coe_sort U]
    rfl
  have h1 := SimpleGraph.card_edgeFinset_le_extremalNumber (G := G.induce (U : Set V))
    (H := H) fun h' => h (h'.trans ⟨SimpleGraph.Copy.induce G _⟩)
  rw [show Fintype.card (U : Set V) = #U by simp] at h1
  rw [h0, sum_wt]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (by norm_num)
  convert h1

/-- An extremal graph of record density is sparse at every scale. -/
private lemma extremal_sparse {β q : ℝ} {n : ℕ}
    (hq : (SimpleGraph.extremalNumber n ladder : ℝ) = q * (n : ℝ) ^ (2 - β))
    (hrec : ∀ m < n, (SimpleGraph.extremalNumber m ladder : ℝ) / (m : ℝ) ^ (2 - β) < q)
    (hβ : β < 2) :
    ∃ G : SimpleGraph (Fin n), ladder.Free G ∧ Sparse G q β ∧
      ∑ x, wt G x = 2 * q * (n : ℝ) ^ (2 - β) := by
  classical
  have hne : ladder ≠ ⊥ := by
    intro h
    have h1 : ladder.Adj (0, true) (0, false) := ladder_adj.2 ⟨by simp, .inl rfl⟩
    rw [h] at h1; exact h1
  obtain ⟨G, hdec, hG⟩ := SimpleGraph.exists_isExtremal_free (V := Fin n) hne
  have hcard := SimpleGraph.card_edgeFinset_of_isExtremal_free hG
  rw [Fintype.card_fin] at hcard
  have hsum : ∑ x, wt G x = 2 * q * (n : ℝ) ^ (2 - β) := by
    rw [sum_wt, mul_assoc, ← hq, ← hcard]
  refine ⟨G, hG.1, fun U => ?_, hsum⟩
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp only [arcs, sum_empty, card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by linarith), mul_zero]
  rcases eq_or_ne #U n with hUn | hUn
  · have : U = univ := (card_eq_iff_eq_univ U).1 (by rw [hUn, Fintype.card_fin])
    rw [hUn, ← hsum, this]; rfl
  · have hlt : #U < n := lt_of_le_of_ne (by simpa using card_le_univ U) hUn
    have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
    have h1 := (div_lt_iff₀ (by positivity)).1 (hrec _ hlt)
    have h2 := arcs_self_le hG.1 U
    linarith

/-- The bounded-degree Turán bound for the cubic graph. -/
private lemma extremal_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
    (SimpleGraph.extremalNumber n ladder : ℝ) ≤ C * (n : ℝ) ^ (5 / 3 : ℝ) := by
  classical
  let e : ZMod 34 ⊕ ZMod 34 ≃ ZMod 34 × Bool :=
    { toFun := Sum.elim (fun i => (i, false)) fun i => (i, true)
      invFun := fun a => if a.2 then .inr a.1 else .inl a.1
      left_inv := by rintro (i | i) <;> simp
      right_inv := by rintro ⟨i, _ | _⟩ <;> simp }
  let H : SimpleGraph (ZMod 34 ⊕ ZMod 34) := ladder.comap e
  have iso : H ≃g ladder := SimpleGraph.Iso.comap e ladder
  have hdeg (b : ZMod 34) : H.degree (.inr b) ≤ 3 := by
    have h := iso.degree_eq (.inr b)
    have h2 := ladder_degree (iso (.inr b))
    refine le_of_eq ?_
    rw [← h]; convert h2
  have hbip : H ≤ completeBipartiteGraph (ZMod 34) (ZMod 34) := by
    rintro (i | i) (j | j) h
    · exact absurd rfl (ladder_adj.1 h).1
    · simp
    · simp
    · exact absurd rfl (ladder_adj.1 h).1
  have key (n : ℕ) (hn : 0 < n) :=
    SimpleGraph.extremalNumber_bipartite_bounded_degree H (r := 3) (by norm_num) hbip
      (fun b => by convert hdeg b) hn
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      (SimpleGraph.extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / ((3 : ℕ) : ℝ)) := ⟨_, key⟩
  refine ⟨max 1 C, le_max_left _ _, fun n hn => ?_⟩
  rw [← SimpleGraph.extremalNumber_congr_right iso]
  refine (hC n hn).trans ?_
  rw [show (2 : ℝ) - 1 / ((3 : ℕ) : ℝ) = 5 / 3 by norm_num]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- For every `ε > 0`, the extremal number of the cubic graph is not of order `n^{3/2 + ε}`. -/
private lemma not_isBigO_extremalNumber_ladder {ε : ℝ} (hε : 0 < ε) :
    ¬ (fun n : ℕ => (n : ℝ) ^ (3 / 2 + ε)) =O[atTop]
      fun n : ℕ => (SimpleGraph.extremalNumber n ladder : ℝ) := by
  intro hO
  obtain ⟨C, hC, hCn⟩ := extremal_upper
  obtain ⟨K, hK, hO⟩ := hO.exists_pos
  set η := min (ε / 2) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 4 := min_le_right _ _
  have hη2 : η ≤ ε / 2 := min_le_left _ _
  set β := 1 / 2 - η with hβ
  let u (n : ℕ) : ℝ := (SimpleGraph.extremalNumber n ladder : ℝ) / (n : ℝ) ^ (2 - β)
  have hu : Tendsto u atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => K⁻¹ * (n : ℝ) ^ (ε / 2)) atTop atTop :=
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (inv_pos.2 hK)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hO.bound, eventually_ge_atTop 1] with n hn hn1
    have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hx : (0 : ℝ) < n := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at hn
    simp only [u]
    rw [le_div_iff₀ (by positivity), mul_assoc, ← Real.rpow_add hx, inv_mul_le_iff₀ hK]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_) hn
    linarith
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_inequalities (β := β) (C := C) (by linarith) (by linarith) hC)
  obtain ⟨n, hrec, hnum, hu1, hn⟩ := ((frequently_high_scores hu).and_eventually
    (hev.and ((hu.eventually_ge_atTop 1).and (eventually_gt_atTop 0)))).exists
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (SimpleGraph.extremalNumber n ladder : ℝ) = u n * (n : ℝ) ^ (2 - β) :=
    (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨G, hfree, hsp, hsum⟩ := extremal_sparse hq hrec (by linarith)
  set q := u n
  have hq0 : 0 < q := by linarith
  set W := 2 * q * (n : ℝ) ^ (1 - β + 1 / 8) with hW
  obtain ⟨G', hle, hmax, hsp', htr⟩ := truncate G hsp hq0 (by linarith) (by linarith)
    (show 0 < W by positivity)
  rw [hsum, Fintype.card_fin] at htr
  have hcs : (∑ x, wt G' x) ^ 2 ≤ n * ∑ x, wt G' x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := wt G')
    rwa [card_univ, Fintype.card_fin] at this
  obtain ⟨hW1, hS, htail, hgain⟩ := hnum q (∑ x, wt G' x) (∑ x, wt G' x ^ 2) W hu1
    (hq ▸ hCn n hn) hW htr hcs
  refine hfree ((contains_ladder G' hsp' hq0 (by linarith) (by linarith) hmax hW1 le_rfl
    (R := (n : ℝ) ^ (1 / 8 : ℝ)) (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)) ?_ hS
    ?_ ?_).trans ⟨SimpleGraph.Copy.ofLE _ _ hle⟩)
  · rw [Fintype.card_fin, ← Real.rpow_natCast _ 16, ← Real.rpow_mul hx.le]
    norm_num
  · rwa [Fintype.card_fin]
  · rwa [Fintype.card_fin]

end Extremal

/--
Resolved false: Janzer constructed, for every `ε > 0`, a `3`-regular bipartite `H` with `ex(n; H) ≪
n^{4/3 + ε}`, below `n^{3/2}`, and for even `r ≥ 4` an `r`-regular bipartite `H` with `ex(n; H) ≪
n^{2 - 2/r + ε}`, below `n^{2 - 1/(r-1)}`; erdosproblems.com/147 lists the problem as disproved.
Source: T. F. Bloom, Erdős Problems, Problem #147, https://www.erdosproblems.com/147 (status
DISPROVED (LEAN)); resolution: O. Janzer, Disproof of a conjecture of Erdős and Simonovits on the
Turán number of graphs with minimum degree 3, Int. Math. Res. Not. IMRN (2023), 8478-8494; O.
Janzer, Rainbow Turán number of even cycles, repeated patterns and blow-ups of cycles, Israel J.
Math. (2023), 813-840, erdosproblems.com/147: for every ε > 0 a 3-regular bipartite H with ex(n; H)
≪ n^{4/3 + ε}; for even r ≥ 4, r-regular bipartite H with ex(n; H) ≪ n^{2 - 2/r + ε}.
-/
public theorem bipartiteMinDegreeTuranExponent_refuted : ¬ bipartiteMinDegreeTuranExponent := by
  classical
  intro h
  have hd : ladder.minDegree = 3 := by
    obtain ⟨v, hv⟩ := ladder.exists_minimal_degree_vertex
    rw [hv]; convert ladder_degree v
  obtain ⟨ε, hε, hO⟩ := h _ ladder ladder_bipartite (by omega)
  refine not_isBigO_extremalNumber_ladder hε ?_
  convert hO using 3
  rw [hd]; norm_num

end MathlibExt.GraphTheory.BipartiteMinDegreeTuranErdosProblem147Wanted
