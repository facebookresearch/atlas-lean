/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Parter–Wiener vertex deletion for a real symmetric tree matrix

A nonzero eigenvector vanishing at a selected vertex has a nearest nonzero coordinate.
Its neighbor towards the selected vertex separates branches. Truncation to a branch gives
a deleted eigenvector that couples nontrivially to the removed row. Symmetry then forces
every eigenvector of the original matrix for that same eigenvalue $μ$ to vanish at the
separating vertex.
-/

public section

open SimpleGraph LinearMap Module Finset Matrix

namespace Matrix
namespace ParterWiener

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Rest (v : V) := {i : V // i ≠ v}
private abbrev forest (G : SimpleGraph V) (v : V) := G.induce {i | i ≠ v}
private abbrev del (A : Matrix V V ℝ) (v : V) : Matrix (Rest v) (Rest v) ℝ :=
  A.submatrix Subtype.val Subtype.val
private abbrev space {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (μ : ℝ) :=
  Module.End.eigenspace A.mulVecLin μ

omit [Fintype V] [DecidableEq V] in
private lemma unique_neighbor {G : SimpleGraph V} (tree : G.IsTree) (v : V) {a b : Rest v}
    (ha : G.Adj v a.val) (hb : G.Adj v b.val)
    (same : (forest G v).connectedComponentMk a = (forest G v).connectedComponentMk b) : a = b := by
  refine (ConnectedComponent.exact same).elim_path fun p ↦ ?_
  let e : forest G v ↪g G := SimpleGraph.Embedding.induce _
  let q := p.val.map e.toHom
  have path : q.IsPath := p.prop.map e.injective
  have avoid : v ∉ q.support := by
    change v ∉ (p.val.map e.toHom).support; rw [Walk.support_map]
    rintro hv; obtain ⟨j, _, hj⟩ := List.mem_map.mp hv; exact j.prop hj
  have whole : (Walk.cons ha q).IsPath := path.cons avoid
  have eq := tree.isAcyclic.eq_snd_of_adj_start whole hb (Walk.cons ha q).end_mem_support
  exact Subtype.ext ((Walk.snd_cons q ha).symm.trans eq.symm)

private lemma split_sum (v : V) (f : V → ℝ) : ∑ i, f i = f v + ∑ j : Rest v, f j.val := by
  rw [← add_sum_erase _ _ (mem_univ v)]
  congr 1; exact sum_subtype _ (by simp) f

private lemma row_split (A : Matrix V V ℝ) (x : V → ℝ) (v : V) (i : Rest v) :
    (A *ᵥ x) i = A i v * x v + (del A v *ᵥ (fun j ↦ x j.val)) i := split_sum v _

private def link (A : Matrix V V ℝ) (v : V) : (Rest v → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Rest v, A v i * x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

private lemma delete_mem (A : Matrix V V ℝ) {μ : ℝ} {x : V → ℝ} (hx : x ∈ space A μ)
    (v : V) (hz : x v = 0) : (fun i : Rest v ↦ x i.val) ∈ space (del A v) μ := by
  apply Module.End.mem_eigenspace_iff.mpr; funext i
  have eq := congrFun (Module.End.mem_eigenspace_iff.mp hx) i.val
  change (A *ᵥ x) i.val = μ * x i.val at eq
  rwa [row_split A x v i, hz, mul_zero, zero_add] at eq

private lemma link_zero (A : Matrix V V ℝ) {μ : ℝ} {x : V → ℝ} (hx : x ∈ space A μ)
    (v : V) (hz : x v = 0) : link A v (fun i ↦ x i.val) = 0 := by
  have eq := congrFun (Module.End.mem_eigenspace_iff.mp hx) v
  change (∑ i, A v i * x i) = μ * x v at eq
  rw [split_sum v, hz, mul_zero, mul_zero, zero_add] at eq; exact eq

private def extend (v : V) (u : Rest v → ℝ) (i : V) := if h : i = v then 0 else u ⟨i, h⟩

private lemma extend_mem (A : Matrix V V ℝ) (v : V) {μ : ℝ} {u : Rest v → ℝ}
    (hu : u ∈ space (del A v) μ) (zero : link A v u = 0) : extend v u ∈ space A μ := by
  have away : (fun j : Rest v ↦ extend v u j.val) = u := funext fun j ↦ dite_eq_right j.prop
  apply Module.End.mem_eigenspace_iff.mpr; funext i
  by_cases hi : i = v
  · subst i; change (∑ i, A v i * extend v u i) = μ * extend v u v
    rw [split_sum v]; simp only [show extend v u v = 0 by simp [extend], mul_zero, zero_add]
    change (link A v) (fun j : Rest v ↦ extend v u j.val) = 0
    rwa [away]
  · let j : Rest v := ⟨i, hi⟩
    have eq := row_split A (extend v u) v j
    rw [away, show extend v u v = 0 by simp [extend], mul_zero, zero_add] at eq
    have huj := congrFun (Module.End.mem_eigenspace_iff.mp hu) j
    change (A *ᵥ extend v u) i = μ * extend v u i
    rw [show extend v u i = u j from dite_eq_right hi]; exact eq.trans huj

private lemma gain (A : Matrix V V ℝ) (sym : A.IsSymm) (v : V) (μ : ℝ)
    (w : space (del A v) μ) (couples : link A v w ≠ 0) :
    (∀ x ∈ space A μ, x v = 0) ∧ finrank ℝ (space (del A v) μ) = finrank ℝ (space A μ) + 1 := by
  classical
  let B := del A v
  have vanish (x : V → ℝ) (hx : x ∈ space A μ) : x v = 0 := by
    let u : Rest v → ℝ := fun i ↦ x i.val
    let b : Rest v → ℝ := fun i ↦ A v i
    have eq : B *ᵥ u = μ • u - x v • b := by
      funext j; have e := congrFun (Module.End.mem_eigenspace_iff.mp hx) j.val
      change (A *ᵥ x) j.val = μ * x j.val at e
      rw [row_split A x v j, sym.apply v j] at e
      change (B *ᵥ u) j = μ * x j.val - x v * A v j; linarith
    have ew : B *ᵥ w.val = μ • w.val := Module.End.mem_eigenspace_iff.mp w.prop
    have id := dotProduct_transpose_mulVec B w.val u
    rw [(sym.submatrix Subtype.val).eq, eq, ew, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_comm u w.val] at id
    have z : x v * (link A v w.val) = 0 := by
      have flip : w.val ⬝ᵥ b = link A v w.val := dotProduct_comm ..
      simp only [smul_eq_mul, flip] at id; linarith
    exact (mul_eq_zero.mp z).resolve_right couples
  refine ⟨vanish, ?_⟩
  let L := (link A v).comp (space B μ).subtype
  have notzero : L ≠ 0 := fun h ↦ couples (congrArg (fun f : space B μ →ₗ[ℝ] ℝ ↦ f w) h)
  let res : space A μ →ₗ[ℝ] LinearMap.ker L :=
    { toFun := fun x ↦ ⟨⟨fun i ↦ x.val i.val, delete_mem A x.prop v (vanish _ x.prop)⟩,
        link_zero A x.prop v (vanish _ x.prop)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have bij : Function.Bijective res := by
    constructor
    · intro x y eq; apply Subtype.ext; funext i; by_cases e : i = v
      · subst i; exact (vanish _ x.prop).trans (vanish _ y.prop).symm
      · exact congrArg (fun u : LinearMap.ker L ↦ u.val.val ⟨i, e⟩) eq
    · intro u; refine ⟨⟨extend v u.val.val, extend_mem A v u.val.prop u.prop⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; funext i; exact dite_eq_right i.prop
  have dim := (LinearEquiv.ofBijective res bij).finrank_eq
  have ker := Module.Dual.finrank_ker_add_one_of_ne_zero notzero
  change finrank ℝ (space B μ) = finrank ℝ (space A μ) + 1
  omega

omit [Fintype V] [DecidableEq V] in
private lemma nearest [Finite V] {G : SimpleGraph V} (tree : G.IsTree) (r : V) (x : V → ℝ)
    (xr : x r = 0) (xn : x ≠ 0) :
    ∃ (v : V) (a : Rest v), G.Adj v a.val ∧ x a.val ≠ 0 ∧ x v = 0 ∧
      ∀ hr : r ≠ v, ∃ d : Rest v, G.Adj v d.val ∧ x d.val = 0 ∧
        (forest G v).connectedComponentMk d = (forest G v).connectedComponentMk ⟨r, hr⟩ := by
  classical
  let _ := Fintype.ofFinite V
  let U := univ.filter (fun a ↦ x a ≠ 0)
  have ne : U.Nonempty := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp xn; exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨a, ha, minimal⟩ := exists_min_image U (fun a ↦ G.dist a r) ne
  have nz := (mem_filter.mp ha).2
  have vanish {i : V} (shorter : G.dist i r < G.dist a r) : x i = 0 := by
    by_contra hi; exact (not_le_of_gt shorter) (minimal _ (mem_filter.mpr ⟨mem_univ _, hi⟩))
  obtain ⟨p, hp, len⟩ := tree.connected.exists_path_of_dist a r
  cases p with
  | nil => exact (nz xr).elim
  | @cons _ v _ edge p =>
    have near : G.dist v r < G.dist a r := by
      have := G.dist_le p; simp only [Walk.length_cons] at len; omega
    refine ⟨v, ⟨a, edge.ne⟩, edge.symm, nz, vanish near, ?_⟩
    intro hr
    have hp' := ((Walk.cons_isPath_iff edge p).mp hp).1
    cases p with
    | nil => exact (hr rfl).elim
    | @cons _ d _ vd q =>
      have avoid := ((Walk.cons_isPath_iff vd q).mp hp').2
      have all (i : V) (hi : i ∈ q.support) : i ≠ v := by rintro rfl; exact avoid hi
      have short : G.dist d r < G.dist a r := by
        have := G.dist_le q; simp only [Walk.length_cons] at len; omega
      refine ⟨⟨d, vd.ne'⟩, vd, vanish short, ConnectedComponent.sound ?_⟩
      exact (q.induce {i | i ≠ v} all).reachable

omit [DecidableEq V] in
private lemma another (G : SimpleGraph V) (A : Matrix V V ℝ)
    (graph : ∀ i j, G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0) {μ : ℝ} {x : V → ℝ}
    (hx : x ∈ space A μ) (v : V) (xv : x v = 0) (a : Rest v) (edge : G.Adj v a.val)
    (nz : x a.val ≠ 0) : ∃ b : Rest v, b ≠ a ∧ G.Adj v b.val ∧ x b.val ≠ 0 := by
  classical
  have balance := link_zero A hx v xv
  change (∑ i : Rest v, A v i.val * x i.val) = 0 at balance
  by_contra! no
  have one : (∑ i : Rest v, A v i.val * x i.val) = A v a.val * x a.val := by
    apply sum_eq_single a
    · intro i _ ne; by_cases h : A v i.val = 0
      · simp [h]
      · simp [no i ne ((graph ..).2 ⟨Ne.symm i.prop, h⟩)]
    · simp
  exact (mul_ne_zero ((graph ..).1 edge).2 nz) (one.symm.trans balance)

-- A principal block indexed by a component is disconnected from its complement. Thus restriction
-- preserves the eigen-equation and gives an eigenvector if the restriction is nonzero, and
-- extending by zero also works.
private lemma component_row {W : Type*} [Fintype W] {G : SimpleGraph W} (B : Matrix W W ℝ)
    (edges : ∀ i j, i ≠ j → B i j ≠ 0 → G.Adj i j) (C : G.ConnectedComponent)
    (x : W → ℝ) (i : C.supp) [Fintype C.supp] :
    ((B.submatrix (Subtype.val : C.supp → W) Subtype.val) *ᵥ (fun j : C.supp ↦ x j.val)) i =
      (B *ᵥ x) i.val := by
  classical
  change (∑ j : C.supp, B i.val j.val * x j.val) = ∑ j, B i.val j * x j
  rw [← sum_subtype (univ.filter fun j ↦ j ∈ C.supp) (by simp) (fun j ↦ B i.val j * x j)]
  apply sum_subset (filter_subset ..); intro j _ hj
  have out : j ∉ C.supp := by simpa using hj
  by_cases bz : B i.val j = 0
  · simp [bz]
  · have adj := edges i.val j (fun e ↦ out (e ▸ i.prop)) bz
    exact (out ((C.mem_supp_congr_adj adj).mp i.prop)).elim

private lemma component_eigen {W : Type*} [Fintype W] {G : SimpleGraph W} (B : Matrix W W ℝ)
    (edges : ∀ i j, i ≠ j → B i j ≠ 0 → G.Adj i j) (C : G.ConnectedComponent) [Fintype C.supp]
    {μ : ℝ} {x : W → ℝ} (hx : x ∈ space B μ) (j : C.supp) (nz : x j.val ≠ 0) :
    Module.End.HasEigenvalue (B.submatrix (Subtype.val : C.supp → W) Subtype.val).mulVecLin μ := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun i : C.supp ↦ x i.val) ⟨?_, ?_⟩
  · apply Module.End.mem_eigenspace_iff.mpr; funext i
    exact (component_row B edges C x i).trans (congrFun (Module.End.mem_eigenspace_iff.mp hx) i.val)
  · intro eq; exact nz (congrFun eq j)

private lemma localized {W : Type*} [Fintype W] {G : SimpleGraph W} (B : Matrix W W ℝ)
    (edges : ∀ i j, i ≠ j → B i j ≠ 0 → G.Adj i j) (C : G.ConnectedComponent)
    [DecidablePred (· ∈ C.supp)] {μ : ℝ} {x : W → ℝ} (hx : x ∈ space B μ) :
    (fun i ↦ if i ∈ C.supp then x i else 0) ∈ space B μ := by
  classical
  apply Module.End.mem_eigenspace_iff.mpr; funext i
  let u (i : W) := if i ∈ C.supp then x i else 0
  change (∑ j, B i j * u j) = μ * u i
  have terms (j) : B i j * u j = (if i ∈ C.supp then B i j * x j else 0) := by
    by_cases e : i = j
    · subst j; by_cases hi : i ∈ C.supp <;> simp only [u, hi, ite_true, ite_false, mul_zero]
    by_cases z : B i j = 0
    · simp [z]
    have same := C.mem_supp_congr_adj (edges _ _ e z)
    by_cases hi : i ∈ C.supp
    · simp only [u, hi, same.mp hi, ite_true]
    · simp only [u, hi, mt same.mpr hi, ite_false, mul_zero]
  simp_rw [terms]; by_cases hi : i ∈ C.supp
  · simp only [hi, ite_true, u]; exact congrFun (Module.End.mem_eigenspace_iff.mp hx) i
  · simp only [u, hi, ite_false, sum_const_zero, mul_zero]

-- For a real symmetric matrix the dimension used in the deletion argument is also the
-- algebraic multiplicity in the characteristic polynomial.
private lemma multiplicity (A : Matrix V V ℝ) (sym : A.IsSymm) (μ : ℝ) :
    A.charpoly.rootMultiplicity μ = finrank ℝ (space A μ) := by
  classical
  have herm : A.IsHermitian := by ext i j; exact sym.apply i j
  let e : space A μ ≃ₗ[ℝ] Module.End.eigenspace A.toEuclideanLin μ :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 x.val, Module.End.mem_eigenspace_iff.mpr
        (congrArg (WithLp.toLp 2) (Module.End.mem_eigenspace_iff.mp x.prop))⟩
      invFun := fun x ↦ ⟨WithLp.ofLp x.val, Module.End.mem_eigenspace_iff.mpr
        (congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp x.prop))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Polynomial.count_roots, herm.roots_charpoly_eq_eigenvalues₀, Multiset.count_map,
    e.finrank_eq]
  have count := (isSymmetric_toEuclideanLin_iff.mpr herm).card_filter_eigenvalues_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) μ
  change (univ.filter (fun i ↦ μ = herm.eigenvalues₀ i)).card = _
  change (univ.filter (fun i ↦ herm.eigenvalues₀ i = μ)).card = _ at count
  simpa only [eq_comm (a := μ)] using count

omit [DecidableEq V] in
private lemma root_vectors (A : Matrix V V ℝ) (μ : ℝ) (h : 2 ≤ finrank ℝ (space A μ)) :
    ∃ (r : V) (f x : space A μ), f.val r ≠ 0 ∧ x.val ≠ 0 ∧ x.val r = 0 := by
  classical
  obtain ⟨f, fn⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := space A μ)).mp
    (by omega : 0 < finrank ℝ (space A μ))
  have fv : f.val ≠ 0 := fun e ↦ fn (Subtype.ext e)
  obtain ⟨r, fr⟩ := Function.ne_iff.mp fv
  let L := (LinearMap.proj r : (V → ℝ) →ₗ[ℝ] ℝ).comp (space A μ).subtype
  have nz : L ≠ 0 := fun eq ↦ fr (congrArg (fun g : space A μ →ₗ[ℝ] ℝ ↦ g f) eq)
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  obtain ⟨x, xn⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := LinearMap.ker L)).mp
    (by omega)
  exact ⟨r, f, x.val, fr, (fun e ↦ xn (Subtype.ext (Subtype.ext e))), x.prop⟩

private lemma branch_gain (G : SimpleGraph V) (tree : G.IsTree) (A : Matrix V V ℝ)
    (sym : A.IsSymm) (graph : ∀ i j, G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0) (μ : ℝ)
    (v : V) (a : Rest v) (edge : G.Adj v a.val) (x : space A μ) (zero : x.val v = 0)
    (nz : x.val a.val ≠ 0) : (∀ f ∈ space A μ, f v = 0) ∧
      finrank ℝ (space (del A v) μ) = finrank ℝ (space A μ) + 1 := by
  classical
  let D := forest G v
  let C := D.connectedComponentMk a
  let u (i : Rest v) := if i ∈ C.supp then x.val i.val else 0
  have edges (i j : Rest v) (ne : i ≠ j) (nij : del A v i j ≠ 0) : D.Adj i j :=
    (graph ..).2 ⟨fun e ↦ ne (Subtype.ext e), nij⟩
  have mem : u ∈ space (del A v) μ := localized _ edges C (delete_mem A x.prop v zero)
  apply gain A sym v μ ⟨u, mem⟩
  change (∑ i : Rest v, A v i * u i) ≠ 0
  rw [sum_eq_single a]
  · have ha : a ∈ C.supp := rfl
    rw [show u a = x.val a.val from ite_eq_left ha]; exact mul_ne_zero ((graph ..).1 edge).2 nz
  · intro i _ ne; by_cases z : A v i.val = 0
    · simp [z]
    · have out : i ∉ C.supp := fun same ↦ ne (unique_neighbor tree v ((graph ..).2
        ⟨Ne.symm i.prop, z⟩) edge same)
      rw [show u i = 0 from ite_eq_right out, mul_zero]
  · simp

end ParterWiener

open ParterWiener in
open scoped Classical in
/-- **Parter–Wiener vertex deletion for a real symmetric tree matrix.**
Suppose the graph of the nonzero off-diagonal entries of a real symmetric matrix $A$ is a
tree, and $\mu$ has algebraic multiplicity $m\ge2$. Some vertex $v$ has both properties:
deleting its row and column raises the multiplicity to exactly $m+1$, and $\mu$ is an
eigenvalue on at least three distinct connected components of the tree with $v$ deleted.
There is no restriction on the diagonal entries or the signs of the nonzero edge weights.

Source: C. R. Johnson, A. Leal Duarte and C. M. Saiago, *The Parter–Wiener Theorem:
Refinement and Generalization*, SIAM Journal on Matrix Analysis and Applications 25(2)
(2003), 352–361, doi:10.1137/S0895479801393320, branch notation p. 352 and Theorem 1,
p. 353 (https://run.unl.pt/bitstream/10362/58383/1/SML000352.pdf). They state the Hermitian
result, attributing the combined conclusion to Parter and Wiener. We take its real case. -/
theorem exists_delete_multiplicity_eq_add_one_three_branches {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (tree : G.IsTree)
    (A : Matrix V V ℝ) (sym : A.IsSymm) (graph : ∀ i j, G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0)
    (μ : ℝ) (hm : 2 ≤ A.charpoly.rootMultiplicity μ) :
    ∃ v : V,
      let B : Matrix {i : V // i ≠ v} {i : V // i ≠ v} ℝ := A.submatrix Subtype.val Subtype.val
      let D := G.induce {i | i ≠ v}
      let onBranch := fun C : D.ConnectedComponent ↦ Module.End.HasEigenvalue
        ((B.submatrix (Subtype.val : C.supp → {i : V // i ≠ v})
          (Subtype.val : C.supp → {i : V // i ≠ v})).mulVecLin) μ
      B.charpoly.rootMultiplicity μ = A.charpoly.rootMultiplicity μ + 1 ∧
        ∃ C₁ C₂ C₃ : D.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃ ∧
          onBranch C₁ ∧ onBranch C₂ ∧ onBranch C₃ := by
  classical
  rw [multiplicity A sym] at hm
  obtain ⟨r, f, x, fr, xn, xr⟩ := root_vectors A μ hm
  obtain ⟨v, a, va, xa, xv, toward⟩ := nearest tree r x.val xr xn
  obtain ⟨allZero, dim⟩ := branch_gain G tree A sym graph μ v a va x xv xa
  have fv := allZero f.val f.prop
  have rv : r ≠ v := fun eq ↦ fr (eq ▸ fv)
  obtain ⟨d, vd, xd, same⟩ := toward rv
  obtain ⟨b, ba, vb, xb⟩ := another G A graph x.prop v xv a va xa
  refine ⟨v, ?_⟩; dsimp only
  refine ⟨?_, ?_⟩
  · rw [ParterWiener.multiplicity _ (sym.submatrix _) μ, ParterWiener.multiplicity A sym μ]
    exact dim
  let D := forest G v
  let root : Rest v := ⟨r, rv⟩
  let C := D.connectedComponentMk
  have edges (i j : Rest v) (ne : i ≠ j) (nij : del A v i j ≠ 0) : D.Adj i j :=
    (graph ..).2 ⟨fun e ↦ ne (Subtype.ext e), nij⟩
  have different (i : Rest v) (vi : G.Adj v i.val) (xi : x.val i.val ≠ 0) : C i ≠ C root := by
    intro eq; have id := unique_neighbor tree v vi vd (eq.trans same.symm)
    exact xi (id ▸ xd)
  refine ⟨C a, C b, C root, (fun eq ↦ ba ((unique_neighbor tree v va vb eq).symm)),
    different a va xa, different b vb xb, ?_, ?_, ?_⟩
  · exact component_eigen _ edges (C a) (delete_mem A x.prop v xv) ⟨a, rfl⟩ xa
  · exact component_eigen _ edges (C b) (delete_mem A x.prop v xv) ⟨b, rfl⟩ xb
  · exact component_eigen _ edges (C root) (delete_mem A f.prop v fv) ⟨root, rfl⟩ fr

end Matrix
