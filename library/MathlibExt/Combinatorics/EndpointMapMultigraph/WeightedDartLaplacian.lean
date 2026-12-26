/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.DartLaplacian
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weighted dart Laplacian in degree-minus-adjacency form

For a simple graph `G` and edge weights `w : Sym2 V → ℝ`, place weight `w e / 2` on each dart
over `e`. The resulting `EndpointMapMultigraph.laplacian` is `D - W`: entries
`∑_{y ~ u} w s(u, y)` on the diagonal and `-w s(u, v)` on adjacent pairs (Spielman,
*Spectral and Algebraic Graph Theory*, draft of 2 April 2025, §1.2.3 and §3.1). For weights
nonnegative on the edges it is positive semidefinite, and its kernel and rank are read off the
components of the graph keeping only the positive-weight edges.
-/

@[expose] public section

namespace EndpointMapMultigraph

open Matrix SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem dart_eq_of_fst_snd {W : Type*} (H : SimpleGraph W) {d : H.Dart} {u v : W}
    (h1 : d.fst = u) (h2 : d.snd = v) (h : H.Adj u v) : d = ⟨(u, v), h⟩ := by
  obtain ⟨⟨a, b⟩, hab⟩ := d
  have ha : a = u := h1
  have hb : b = v := h2
  subst ha; subst hb
  rfl

private theorem sum_fst_snd (c : Sym2 V → ℝ) (u v : V) :
    (∑ d : G.Dart, (c d.edge / 2) * (if d.fst = u then (1:ℝ) else 0) *
      (if d.snd = v then 1 else 0)) = if G.Adj u v then c s(u, v) / 2 else 0 := by
  by_cases h : G.Adj u v
  · simp only [h, ↓reduceIte]
    rw [Fintype.sum_eq_single (⟨(u, v), h⟩ : G.Dart)]
    · simp
    · intro d hd
      by_cases h1 : d.fst = u
      · have h2 : d.snd ≠ v := by
          intro h2
          exact hd (dart_eq_of_fst_snd G h1 h2 h)
        simp [h1, h2]
      · simp [h1]
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro d _
    by_cases h1 : d.fst = u
    · have h2 : d.snd ≠ v := fun h2 => h (by rw [← h1, ← h2]; exact d.adj)
      simp [h1, h2]
    · simp [h1]

private theorem sum_fst_fst (c : Sym2 V → ℝ) (u v : V) :
    (∑ d : G.Dart, (c d.edge / 2) * (if d.fst = u then (1:ℝ) else 0) *
      (if d.fst = v then 1 else 0)) =
      if u = v then ∑ y ∈ G.neighborFinset u, c s(u, y) / 2 else 0 := by
  by_cases huv : u = v
  · subst huv
    have hstep : (∑ d : G.Dart, (c d.edge / 2) * (if d.fst = u then (1:ℝ) else 0) *
        (if d.fst = u then 1 else 0)) =
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = u), c d.edge / 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : d.fst = u <;> simp [h1]
    rw [ite_eq_left rfl, hstep]
    refine Finset.sum_bij (fun d : G.Dart => fun _ => d.snd) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact (SimpleGraph.mem_neighborFinset G u d.snd).mpr (hd ▸ d.adj)
    · intro d₁ hd₁ d₂ hd₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      ext <;> simp [hd₁, hd₂, h]
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact ⟨⟨(u, y), hy⟩, by simp, rfl⟩
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      have he : d.edge = s(u, d.snd) := by
        change s(d.fst, d.snd) = s(u, d.snd)
        rw [hd]
      rw [he]
  · simp only [huv, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro d _
    by_cases h1 : d.fst = u
    · have h2 : d.fst ≠ v := fun h2 => huv (h1.symm.trans h2)
      rw [ite_eq_left h1, ite_eq_right h2, mul_one, mul_zero]
    · rw [ite_eq_right h1]; simp

private theorem sum_snd_snd (c : Sym2 V → ℝ) (u v : V) :
    (∑ d : G.Dart, (c d.edge / 2) * (if d.snd = u then (1:ℝ) else 0) *
      (if d.snd = v then 1 else 0)) =
      if u = v then ∑ y ∈ G.neighborFinset u, c s(u, y) / 2 else 0 := by
  rw [← sum_fst_fst G c u v]
  exact Fintype.sum_equiv (SimpleGraph.Dart.symm_involutive (G := G)).toPerm _ _
    (fun d => by simp [SimpleGraph.Dart.edge_symm])

/-- **Entries of the weighted dart Laplacian.** With weight `w(d.edge) / 2` on each dart, the
diagonal entry at `u` is `∑_{y ~ u} w s(u, y)`, an entry at adjacent `u ≠ v` is `-w s(u, v)`,
every other entry is `0`. -/
theorem laplacian_dart_apply (w : Sym2 V → ℝ) (u v : V) :
    laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => w d.edge / 2) u v =
      if u = v then ∑ y ∈ G.neighborFinset u, w s(u, y)
      else if G.Adj u v then -w s(u, v) else 0 := by
  rw [laplacian_apply]
  simp only [orientedIncidence_apply]
  have hexpand : ∀ d : G.Dart, (w d.edge / 2) *
      ((if d.fst = u then (1:ℝ) else 0) - (if d.snd = u then 1 else 0)) *
      ((if d.fst = v then (1:ℝ) else 0) - (if d.snd = v then 1 else 0)) =
      (w d.edge / 2) * (if d.fst = u then (1:ℝ) else 0) * (if d.fst = v then 1 else 0) -
        (w d.edge / 2) * (if d.fst = u then (1:ℝ) else 0) *
          (if d.snd = v then 1 else 0) -
        (w d.edge / 2) * (if d.fst = v then (1:ℝ) else 0) *
          (if d.snd = u then 1 else 0) +
        (w d.edge / 2) * (if d.snd = u then (1:ℝ) else 0) *
          (if d.snd = v then 1 else 0) := fun d => by ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_fst_fst G w u v, sum_fst_snd G w u v, sum_fst_snd G w v u, sum_snd_snd G w u v]
  by_cases huv : u = v
  · subst huv
    have hirr : ¬ G.Adj u u := fun h => G.irrefl h
    simp only [↓reduceIte, hirr, ↓reduceIte, sub_zero]
    have h2 : (∑ y ∈ G.neighborFinset u, w s(u, y) / 2) +
        (∑ y ∈ G.neighborFinset u, w s(u, y) / 2) = ∑ y ∈ G.neighborFinset u, w s(u, y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  · simp only [huv, ↓reduceIte]
    by_cases hadj : G.Adj u v
    · have hadj' : G.Adj v u := G.adj_comm u v |>.mp hadj
      simp only [hadj, hadj', ↓reduceIte]
      rw [show s(v, u) = s(u, v) from Sym2.eq_swap]
      ring
    · have hadj' : ¬ G.Adj v u := fun h => hadj (G.adj_comm v u |>.mp h)
      simp only [hadj, hadj', ↓reduceIte]
      ring

/-- **Degree-minus-adjacency form.** The weighted dart Laplacian is `D - W`, `W u v = w s(u, v)` on
adjacent pairs and `0` otherwise, `D` the diagonal of weighted degrees `∑_v W u v` (D. A. Spielman,
*Spectral and Algebraic Graph Theory*, draft of 2 April 2025, §1.2.3 and the remark after (3.3)). No
sign condition; values of `w` off the edges of `G` do not matter. -/
theorem laplacian_dart_eq_diagonal_sub (w : Sym2 V → ℝ) :
    laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => w d.edge / 2) =
      diagonal (fun u => ∑ v, if G.Adj u v then w s(u, v) else 0) -
        of fun u v => if G.Adj u v then w s(u, v) else 0 := by
  ext u v
  rw [laplacian_dart_apply]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    have hirr : ¬ G.Adj u u := fun h => G.irrefl h
    simp only [↓reduceIte, hirr, ↓reduceIte, sub_zero]
    have h1 : (∑ y ∈ G.neighborFinset u, (if G.Adj u y then w s(u, y) else 0)) =
        ∑ y ∈ G.neighborFinset u, w s(u, y) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [SimpleGraph.mem_neighborFinset] at hy
      simp [hy]
    have h2 : (∑ y ∈ G.neighborFinset u, (if G.Adj u y then w s(u, y) else 0)) =
        ∑ v, if G.Adj u v then w s(u, v) else 0 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp only [SimpleGraph.mem_neighborFinset] at hv
      simp [hv]
    rw [← h2, ← h1]
  · simp only [huv, ↓reduceIte]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      ring
    · simp only [hadj, ↓reduceIte]
      ring

/-- **Positive semidefiniteness.** Weights nonnegative on the edges of `G` give a positive
semidefinite Laplacian (D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of 2 April
2025, Fact 1.3.3, stated there for positive weights). -/
theorem posSemidef_laplacian_dart {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => w d.edge / 2)).PosSemidef := by
  apply posSemidef_laplacian
  intro d
  exact div_nonneg (hw d.edge d.edge_mem) (by norm_num)

/-- **Kernel, zero weights allowed.** For `w` nonnegative on the edges of `G`, `L x = 0` iff `x` is
constant on each component of `G.deleteEdges {e | w e ≤ 0}`, the positive-weight edges. Generalizes
the kernel step of the proof of Lemma 3.1.1 of D. A. Spielman, *Spectral and Algebraic Graph
Theory*, draft of 2 April 2025. -/
theorem laplacian_dart_mulVec_eq_zero_iff {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (x : V → ℝ) :
    laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => w d.edge / 2) *ᵥ x = 0 ↔
      ∀ u v, (G.deleteEdges {e | w e ≤ 0}).Reachable u v → x u = x v := by
  set L := laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => w d.edge / 2)
  have hPSD : L.PosSemidef := posSemidef_laplacian_dart G hw
  have hzero : x ⬝ᵥ (L *ᵥ x) = 0 ↔ L *ᵥ x = 0 := by
    have h := hPSD.dotProduct_mulVec_zero_iff (x := x)
    rwa [star_trivial] at h
  have hquad : x ⬝ᵥ (L *ᵥ x) = ∑ d : G.Dart, (w d.edge / 2) * (x d.fst - x d.snd) ^ 2 :=
    dotProduct_mulVec_laplacian _ _ _ x
  have hnonneg : ∀ d ∈ (Finset.univ : Finset G.Dart),
      0 ≤ (w d.edge / 2) * (x d.fst - x d.snd) ^ 2 := fun d _ =>
    mul_nonneg (div_nonneg (hw d.edge d.edge_mem) (by norm_num)) (sq_nonneg _)
  constructor
  · intro hLx u v hreach
    have hq0 : x ⬝ᵥ (L *ᵥ x) = 0 := by rw [hLx, dotProduct_zero]
    have hq0sum : ∑ d : G.Dart, (w d.edge / 2) * (x d.fst - x d.snd) ^ 2 = 0 := by
      rwa [hquad] at hq0
    have hterm : ∀ d ∈ (Finset.univ : Finset G.Dart),
        (w d.edge / 2) * (x d.fst - x d.snd) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hq0sum
    rw [reachable_iff_reflTransGen] at hreach
    refine Relation.ReflTransGen.head_induction_on (motive := fun a _ => x a = x v) hreach
      ?_ ?_
    · exact rfl
    · intro a c hadj _ ih
      rw [deleteEdges_adj] at hadj
      obtain ⟨hadj, hmem⟩ := hadj
      have hpos : 0 < w s(a, c) := not_le.1 hmem
      have hd : (w s(a, c) / 2) * (x a - x c) ^ 2 = 0 :=
        hterm ⟨(a, c), hadj⟩ (Finset.mem_univ _)
      have hsq : (x a - x c) ^ 2 = 0 := by
        rcases mul_eq_zero.1 hd with h | h
        · have hne : w s(a, c) / 2 ≠ 0 := ne_of_gt (by linarith)
          exact absurd h hne
        · exact h
      have hac : x a = x c := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
      exact hac.trans ih
  · intro hconst
    rw [← hzero, hquad]
    refine Finset.sum_eq_zero fun d _ => ?_
    change (w d.edge / 2) * (x d.fst - x d.snd) ^ 2 = 0
    by_cases hle : w d.edge ≤ 0
    · have hw0 : w d.edge = 0 := le_antisymm hle (hw d.edge d.edge_mem)
      simp [hw0]
    · rw [not_le] at hle
      have hadj' : (G.deleteEdges {e | w e ≤ 0}).Adj d.fst d.snd := by
        rw [deleteEdges_adj]
        exact ⟨d.adj, not_le.mpr hle⟩
      have heq : x d.fst = x d.snd := hconst d.fst d.snd hadj'.reachable
      simp [heq]

/-- **Rank.** For `w` nonnegative on the edges of `G`, rank plus the number of components of
`G.deleteEdges {e | w e ≤ 0}` is `|V|`. With unit weights this is
`card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix` read through rank–nullity. -/
theorem rank_laplacian_dart_add_card_connectedComponent {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => w d.edge / 2)).rank +
      Nat.card (G.deleteEdges {e | w e ≤ 0}).ConnectedComponent = Fintype.card V := by
  classical
  set L := laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
    (fun d => w d.edge / 2) with hL
  set Gp := G.deleteEdges {e | w e ≤ 0} with hGp
  have hker0 : ∀ x : V → ℝ, L *ᵥ x = 0 ↔
      ∀ u v, Gp.Reachable u v → x u = x v := fun x =>
    laplacian_dart_mulVec_eq_zero_iff G hw x
  have hker_eq : L.mulVecLin.ker = (Gp.lapMatrix ℝ).toLin'.ker := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.toLin'_apply]
    rw [hker0 x, SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  have hfin : Module.finrank ℝ L.mulVecLin.ker
      = Module.finrank ℝ (Gp.lapMatrix ℝ).toLin'.ker := by
    rw [hker_eq]
  have hcard : Fintype.card Gp.ConnectedComponent
      = Module.finrank ℝ (Gp.lapMatrix ℝ).toLin'.ker :=
    SimpleGraph.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix Gp
  have hV : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_pi ℝ
  have hrn := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  rw [hV] at hrn
  have hrank : L.rank = Module.finrank ℝ L.mulVecLin.range :=
    (Matrix.finrank_range_mulVecLin L).symm
  rw [hrank, Nat.card_eq_fintype_card, hcard, ← hfin]
  exact hrn

/-- **Kernel span.** For `w` nonnegative on the edges of `G`, the kernel is spanned by the
indicators of the components of `G.deleteEdges {e | w e ≤ 0}`. -/
theorem ker_mulVecLin_laplacian_dart {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    LinearMap.ker
        (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => w d.edge / 2)).mulVecLin =
      Submodule.span ℝ (Set.range fun c : (G.deleteEdges {e | w e ≤ 0}).ConnectedComponent =>
        Set.indicator {v | (G.deleteEdges {e | w e ≤ 0}).connectedComponentMk v = c} 1) := by
  classical
  set Gp := G.deleteEdges {e | w e ≤ 0} with hGp
  have hker : ∀ x : V → ℝ, x ∈ LinearMap.ker
      (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
        (fun d => w d.edge / 2)).mulVecLin ↔
      ∀ u v, Gp.Reachable u v → x u = x v := by
    intro x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact laplacian_dart_mulVec_eq_zero_iff G hw x
  apply le_antisymm
  · intro x hx
    rw [hker] at hx
    choose rep hrep using fun c : Gp.ConnectedComponent => Quot.exists_rep c
    have hrep' : ∀ c, Gp.connectedComponentMk (rep c) = c := hrep
    have hsum : (∑ c : Gp.ConnectedComponent,
        x (rep c) • Set.indicator {v | Gp.connectedComponentMk v = c} 1) = x := by
      funext v
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (Gp.connectedComponentMk v)]
      · have h1 : v ∈ {v' | Gp.connectedComponentMk v' = Gp.connectedComponentMk v} := rfl
        rw [Set.indicator_of_mem h1]
        simp only [Pi.one_apply, mul_one]
        exact hx _ _ (SimpleGraph.ConnectedComponent.exact (hrep' _))
      · intro c _ hne
        have h0 : v ∉ {v' | Gp.connectedComponentMk v' = c} := fun h => hne h.symm
        rw [Set.indicator_of_notMem h0]
        simp
      · intro hcon
        simp at hcon
    rw [← hsum]
    refine Submodule.sum_mem _ fun c _ => ?_
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Set.mem_range_self c)
  · rw [Submodule.span_le]
    intro g hg
    obtain ⟨c, rfl⟩ := hg
    change Set.indicator {v | Gp.connectedComponentMk v = c} 1 ∈ LinearMap.ker
      (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
        (fun d => w d.edge / 2)).mulVecLin
    rw [hker]
    intro u v hreach
    have hcc : Gp.connectedComponentMk u = Gp.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound hreach
    by_cases hu : Gp.connectedComponentMk u = c
    · have hv : Gp.connectedComponentMk v = c := by rwa [← hcc]
      have hu' : u ∈ {v' | Gp.connectedComponentMk v' = c} := hu
      have hv' : v ∈ {v' | Gp.connectedComponentMk v' = c} := hv
      simp only [Set.indicator_of_mem hu', Set.indicator_of_mem hv', Pi.one_apply]
    · have hv : Gp.connectedComponentMk v ≠ c := by rwa [← hcc]
      have hu' : u ∉ {v' | Gp.connectedComponentMk v' = c} := hu
      have hv' : v ∉ {v' | Gp.connectedComponentMk v' = c} := hv
      simp only [Set.indicator_of_notMem hu', Set.indicator_of_notMem hv']

end EndpointMapMultigraph
