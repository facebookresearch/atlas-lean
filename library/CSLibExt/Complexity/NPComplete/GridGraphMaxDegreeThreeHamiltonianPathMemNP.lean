/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP

A certificate is a list of points of `ℤ²`, meant as the points of the instance in the order of a
Hamiltonian path. As in the instance, each coordinate is an integer `a - b` given as the pair
`(a, b)` of natural numbers. The verifier `Accepts` checks on the decoded instance and certificate
that

1. the instance is nonempty and lists pairwise distinct sites,
2. no listed site has all four of its neighbours in `ℤ²` listed, which for distinct sites says that
   every vertex has degree at most `3` (`degree_le_three_iff`),
3. the certificate is as long as the instance and contains each of its points, and
4. the sites of consecutive points of the certificate are adjacent in
   `StatMech.Lattice.hypercubicLattice 2`.

Sites are compared through the canonical codes `canon`, which use natural numbers only. The
certificate that completeness builds is a permutation of the instance, so its encoding is as long as
the canonical encoding of the instance. Derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance site gridEdges)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedFeasible)
open StatMech.Lattice (hypercubicLattice hypercubicLattice_adj)

/-! ### Grid graph structure and degree bound -/

private theorem mem_gridEdges_iff (i : GridGraphHamiltonianCircuitInstance) (u v : ℕ) :
    (u, v) ∈ gridEdges i ↔
      u < i.length ∧ v < i.length ∧ u < v ∧
        (hypercubicLattice 2).Adj
          (site (i.getD u ((0, 0), (0, 0)))) (site (i.getD v ((0, 0), (0, 0)))) := by
  simp [gridEdges]

private theorem gridEdges_nodup (i : GridGraphHamiltonianCircuitInstance) :
    (gridEdges i).Nodup := by
  unfold gridEdges
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
  · refine List.nodup_range.imp_of_mem fun {u₁ u₂} _ _ hne e he₁ he₂ => ?_
    obtain ⟨v₁, -, rfl⟩ := List.mem_map.mp he₁
    obtain ⟨v₂, -, heq⟩ := List.mem_map.mp he₂
    exact hne (Prod.mk.inj heq).1.symm

private theorem hamiltonianPath_wellFormed_iff (i : GridGraphHamiltonianCircuitInstance) :
    HamiltonianPathUndirected.WellFormed (i.length, gridEdges i) ↔ i ≠ [] := by
  refine ⟨fun h => List.ne_nil_of_length_pos h.1, fun h =>
    ⟨List.length_pos_of_ne_nil h, gridEdges_nodup i, fun ⟨u, v⟩ he => ?_⟩⟩
  simp only [mem_gridEdges_iff] at he ⊢
  exact ⟨he.1, he.2.1, he.2.2.1.ne, fun h => he.2.2.1.asymm h.2.2.1⟩

private theorem gridGraph_adj_iff (i : GridGraphHamiltonianCircuitInstance) (u v : Fin i.length) :
    (HamiltonianPathUndirected.Graph (i.length, gridEdges i)).Adj u v ↔
      (hypercubicLattice 2).Adj (site (i.get u)) (site (i.get v)) := by
  change u ≠ v ∧ ((u.val, v.val) ∈ gridEdges i ∨ (v.val, u.val) ∈ gridEdges i) ↔ _
  simp only [mem_gridEdges_iff, u.isLt, v.isLt, true_and, List.getD_eq_getElem, List.get_eq_getElem]
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    exacts [h, h.symm]
  · intro h
    have hne : u ≠ v := by
      rintro rfl
      exact h.ne rfl
    exact ⟨hne, (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).imp (⟨·, h⟩) (⟨·, h.symm⟩)⟩

/-- Points encoding the four neighbours in `ℤ²` of the site encoded by `p`. -/
private def around (p : (ℕ × ℕ) × (ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((p.1.1 + 1, p.1.2), p.2), ((p.1.1, p.1.2 + 1), p.2),
    (p.1, (p.2.1 + 1, p.2.2)), (p.1, (p.2.1, p.2.2 + 1))]

private theorem adj_iff (p q : (ℕ × ℕ) × (ℕ × ℕ)) :
    (hypercubicLattice 2).Adj (site p) (site q) ↔ site q ∈ (around p).map site := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  simp only [around, site, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  omega

private theorem around_nodup (p : (ℕ × ℕ) × (ℕ × ℕ)) : ((around p).map site).Nodup := by
  simp only [around, site, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

open Classical in
-- If the listed sites are pairwise distinct, then a vertex has degree at most `3` exactly when not
-- all four neighbours of its site are listed.
private theorem degree_le_three_iff {i : GridGraphHamiltonianCircuitInstance}
    (hnd : (i.map site).Nodup) (v : Fin i.length) :
    (HamiltonianPathUndirected.Graph (i.length, gridEdges i)).degree v ≤ 3 ↔
      ¬ ∀ s ∈ (around (i.get v)).map site, s ∈ i.map site := by
  have hinj : Function.Injective fun u => site (i.get u) := by
    rw [← List.map_get_finRange i, List.map_map] at hnd
    exact fun a b h => List.inj_on_of_nodup_map hnd (List.mem_finRange a) (List.mem_finRange b) h
  have himg : ((HamiltonianPathUndirected.Graph (i.length, gridEdges i)).neighborFinset v).image
      (fun u => site (i.get u)) =
        ((around (i.get v)).map site).toFinset.filter (· ∈ i.map site) := by
    ext s
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, gridGraph_adj_iff, adj_iff,
      Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, List.mem_map_of_mem (i.get_mem u)⟩
    · rintro ⟨hs, hi⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      obtain ⟨u, rfl⟩ := List.get_of_mem hp
      exact ⟨u, hs, rfl⟩
  have h4 : ((around (i.get v)).map site).toFinset.card = 4 :=
    List.toFinset_card_of_nodup (around_nodup _)
  have hle := Finset.card_filter_le ((around (i.get v)).map site).toFinset (· ∈ i.map site)
  have heq := Finset.card_filter_eq_iff (s := ((around (i.get v)).map site).toFinset)
    (p := (· ∈ i.map site))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ hinj, himg]
  simp only [List.mem_toFinset] at heq
  rw [← heq]
  omega

-- The grid graph has a Hamiltonian path exactly when the listed points can be ordered so that the
-- sites of consecutive points are adjacent.
private theorem feasible_iff (i : GridGraphHamiltonianCircuitInstance) :
    HamiltonianPathUndirectedFeasible (i.length, gridEdges i) ↔
      ∃ c : GridGraphHamiltonianCircuitInstance, c.Perm i ∧
        c.IsChain fun p q => (hypercubicLattice 2).Adj (site p) (site q) := by
  have hperm (path : List (Fin i.length)) : path.Perm (List.finRange i.length) ↔
      path.Nodup ∧ path.length = i.length ∧ ∀ v, v ∈ path :=
    ⟨fun h => ⟨h.nodup_iff.mpr (List.nodup_finRange _), by simpa using h.length_eq,
      fun v => h.mem_iff.mpr (List.mem_finRange v)⟩, fun h =>
      (List.perm_ext_iff_of_nodup h.1 (List.nodup_finRange _)).mpr fun v => by simp [h.2.2 v]⟩
  have hc (c : GridGraphHamiltonianCircuitInstance) : c.Perm i ↔
      ∃ path : List (Fin i.length), c = path.map i.get ∧ path.Perm (List.finRange i.length) := by
    conv_lhs => rw [← List.map_get_finRange i]
    exact (iff_of_eq (congrFun₂ (List.eq_map_comp_perm i.get) c _)).symm
  simp only [hc, hperm]
  constructor
  · rintro ⟨path, h₁, h₂, h₃, h₄⟩
    refine ⟨_, ⟨path, rfl, h₁, h₂, h₃⟩, (List.isChain_map _).mpr (List.isChain_iff_getElem.mpr ?_)⟩
    exact fun j hj => (gridGraph_adj_iff i _ _).mp (h₄ j hj)
  · rintro ⟨_, ⟨path, rfl, h₁, h₂, h₃⟩, h₄⟩
    exact ⟨path, h₁, h₂, h₃, fun j hj => (gridGraph_adj_iff i _ _).mpr
      (List.isChain_iff_getElem.mp ((List.isChain_map _).mp h₄) j hj)⟩

/-! ### The verifier -/

/-- The canonical code of the site encoded by `p`: an integer coordinate given as `(a, b)` becomes
the pair of the truncated differences `a - b` and `b - a` of natural numbers. -/
private def canon (p : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((p.1.1 - p.1.2, p.1.2 - p.1.1), (p.2.1 - p.2.2, p.2.2 - p.2.1))

private theorem canon_eq_iff {p q : (ℕ × ℕ) × (ℕ × ℕ)} : canon p = canon q ↔ site p = site q := by
  simp only [canon, site, Prod.mk.injEq, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

/-- The check of a certificate `c` for the instance `i`: the instance is nonempty, its points have
pairwise distinct sites, none of them has all four neighbours of its site listed, `c` is as long as
`i` and contains every point of `i`, and the sites of consecutive points of `c` are adjacent. -/
private def Accepts (i c : GridGraphHamiltonianCircuitInstance) : Prop :=
  i ≠ [] ∧ (i.map canon).Nodup ∧
    (∀ p ∈ i, ¬ ∀ t ∈ around p, canon t ∈ i.map canon) ∧
    c.length = i.length ∧ (∀ p ∈ i, p ∈ c) ∧
    ∀ e ∈ c.zip (c.drop 1), canon e.2 ∈ (around e.1).map canon

attribute [local fun_prop] PolyRaw.zip in
open Classical in
private theorem polyAccepts : PolyRaw fun z : GridGraphHamiltonianCircuitInstance ×
    GridGraphHamiltonianCircuitInstance => decide (Accepts z.1 z.2) := by
  unfold Accepts canon around
  simp only [← List.dedup_eq_self, Bool.decide_and, decide_not, List.decide_forall_mem, ne_eq]
  fun_prop

-- Canonical codes decide whether a site is listed.
private theorem mem_map_canon {p : (ℕ × ℕ) × (ℕ × ℕ)} {l : List ((ℕ × ℕ) × (ℕ × ℕ))} :
    canon p ∈ l.map canon ↔ site p ∈ l.map site := by
  simp only [List.mem_map, canon_eq_iff]

private theorem chain_iff {α : Type} {R : α → α → Prop} (l : List α) :
    (∀ e ∈ l.zip (l.drop 1), R e.1 e.2) ↔ l.IsChain R := by
  induction l using List.twoStepInduction <;> simp_all

-- A certificate is accepted exactly when the instance is well formed and the certificate is a
-- permutation of it in which the sites of consecutive points are adjacent.
private theorem accepts_iff (i c : GridGraphHamiltonianCircuitInstance) :
    Accepts i c ↔ WellFormed i ∧ c.Perm i ∧
      c.IsChain fun p q => (hypercubicLattice 2).Adj (site p) (site q) := by
  have hsite : (i.map canon).Nodup ↔ (i.map site).Nodup := by
    simp only [List.Nodup, List.pairwise_map, ne_eq, canon_eq_iff]
  rw [Accepts, chain_iff (R := fun p q => canon q ∈ (around p).map canon)]
  simp only [WellFormed, GridGraphHamiltonianCircuit.WellFormed, hamiltonianPath_wellFormed_iff,
    hsite, mem_map_canon, ← adj_iff]
  constructor
  · rintro ⟨h0, hnd, hdeg, hlen, hsub, hc⟩
    refine ⟨⟨hnd, h0, fun v => (degree_le_three_iff hnd v).mpr ?_⟩, ?_, hc⟩
    · simpa only [List.forall_mem_map] using hdeg _ (i.get_mem v)
    · exact ((List.subperm_of_subset hnd.of_map hsub).perm_of_length_le hlen.le).symm
  · rintro ⟨⟨hnd, h0, hdeg⟩, hp, hc⟩
    refine ⟨h0, hnd, fun p hi => ?_, hp.length_eq, fun p => hp.mem_iff.mpr, hc⟩
    obtain ⟨v, rfl⟩ := List.get_of_mem hi
    simpa only [List.forall_mem_map] using (degree_le_three_iff hnd v).mp (hdeg v)

/-! ### Membership in NP -/

/-- **HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem gridGraphMaxDegreeThreeHamiltonianPath_mem_NP :
    gridGraphMaxDegreeThreeHamiltonianPathDec ∈ Cslib.Complexity.NP := by
  classical
  have cz := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dz := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ci := polyCanonical_list (polyCanonical_prod cz cz)
  have di := polyDecodable_list (polyDecodable_prod dz dz)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ HamiltonianPathUndirectedFeasible (i.length, gridEdges i))
    ci di ci di (fun x => ?_) polyAccepts (fun i c h => ?_) Polynomial.X fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := GridGraphHamiltonianCircuitInstance) x <;>
      simp [gridGraphMaxDegreeThreeHamiltonianPathDec, hx]
  · obtain ⟨hw, hc⟩ := (accepts_iff i c).mp (of_decide_eq_true h)
    exact ⟨hw, (feasible_iff i).mpr ⟨c, hc⟩⟩
  · obtain ⟨c, hc⟩ := (feasible_iff i).mp hf
    refine ⟨c, decide_eq_true ((accepts_iff i c).mpr ⟨hw, hc⟩), ?_⟩
    rw [Polynomial.eval_X, PolyRaw.encode_list, PolyRaw.encode_list]
    exact ((hc.1.map _).map _).flatten.length_eq.le

end MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath
