/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Leal Duarte's inverse eigenvalue theorem on a prescribed rooted tree

We choose a cyclic unit vector with the required compression spectrum. Recursively
partitioning the compression eigenbasis among the branches then puts the operator into
the prescribed tree pattern without changing that vector.
-/

public section

open Matrix SimpleGraph Finset Module Submodule Polynomial
open scoped InnerProductSpace

namespace Matrix.Duarte

private abbrev Rest {V : Type*} (r : V) := {i : V // i ≠ r}
private abbrev forest {V : Type*} (G : SimpleGraph V) (r : V) := G.induce {i | i ≠ r}

private lemma gateway {V : Type*} {G : SimpleGraph V} (ht : G.IsTree) (r : V)
    (C : (forest G r).ConnectedComponent) : ∃! a : C.supp, G.Adj r a.val.val := by
  obtain ⟨w, hw⟩ := C.exists_rep
  obtain ⟨p, hp, -⟩ := ht.connected.exists_path_of_dist r w.val
  have first {u : V} (p : G.Walk u w.val) (eq : u = r) (hp : p.IsPath) :
      ∃ a : C.supp, G.Adj r a.val.val := by
    cases p with
    | nil => exact (w.prop eq).elim
    | @cons u j _ uj tail =>
      subst u; have avoid := ((Walk.cons_isPath_iff uj tail).mp hp).2
      have mem (v : V) (hv : v ∈ tail.support) : v ≠ r := by rintro rfl; exact avoid hv
      let a : Rest r := ⟨j, uj.ne'⟩
      have conn : (forest G r).Reachable a w := (tail.induce _ mem).reachable
      exact ⟨⟨a, (ConnectedComponent.sound conn).trans hw⟩, uj⟩
  obtain ⟨a, adj⟩ := first p rfl hp
  refine ⟨a, adj, fun b hb ↦ ?_⟩
  have same := ConnectedComponent.exact (b.prop.trans a.prop.symm)
  apply same.elim_path; intro path
  let incl : forest G r ↪g G := SimpleGraph.Embedding.induce _
  let q := path.val.map incl.toHom
  have avoid : r ∉ q.support := by
    rw [show q.support = _ from Walk.support_map ..]; intro h
    obtain ⟨i, _, e⟩ := List.mem_map.mp h; exact i.prop e
  have hpath : (Walk.cons hb q).IsPath := (path.prop.map incl.injective).cons avoid
  have eq := ht.isAcyclic.eq_snd_of_adj_start hpath adj (Walk.cons hb q).end_mem_support
  exact Subtype.ext (Subtype.ext ((Walk.snd_cons q hb).symm.trans eq.symm))

private abbrev CyclicAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (x : E) := ∀ (s : ℝ) (y : E), T y = s • y → ⟪x, y⟫_ℝ = 0 → y = 0

universe u w

private abbrev Good (V : Type u) [Fintype V] (G : SimpleGraph V) (r : V) (E : Type w)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E) (x : E) :=
  ∃ b : OrthonormalBasis V ℝ E, b r = x ∧ ∀ i j, G.Adj i j ↔ i ≠ j ∧ ⟪b i, T (b j)⟫_ℝ ≠ 0

private lemma tree_basis_aux (N : ℕ) : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.IsTree →
    ∀ (r : V) (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (x : E), T.IsSymmetric → CyclicAt T x → ‖x‖ = 1 →
    finrank ℝ E = Fintype.card V → Fintype.card V = N → Good V G r E T x := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V vf G ht r E _ _ fd T x sym cyc unit dim size
    let _ : Nonempty V := ⟨r⟩
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let K := (ℝ ∙ x)ᗮ
    let S : K →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap.comp (T.comp K.subtype)
    have proj (y z : K) : ⟪y, S z⟫_ℝ = ⟪(y : E), T z⟫_ℝ :=
      K.inner_orthogonalProjectionOnto_eq_of_mem_left ..
    have sy : S.IsSymmetric := by
      intro y z; rw [real_inner_comm, proj, ← sym, real_inner_comm, ← proj]
    have xne : x ≠ 0 := fun e ↦ by simp [e] at unit
    have kr : finrank ℝ K = Fintype.card (Rest r) := by
      have sum := (ℝ ∙ x).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton xne, dim] at sum
      change 1 + finrank ℝ K = Fintype.card V at sum
      rw [Fintype.card_subtype_compl]; simp; omega
    let re := (Fintype.equivFin (Rest r)).symm
    let basis := (sy.eigenvectorBasis kr).reindex re
    let d (j : Rest r) := sy.eigenvalues kr (re.symm j)
    have eig (i : Rest r) : S (basis i) = d i • basis i := by
      simp only [basis, d, OrthonormalBasis.reindex_apply]; exact sy.apply_eigenvectorBasis ..
    -- An eigenvector of the compression invisible from the root would already be an
    -- eigenvector of the original operator orthogonal to the cyclic direction.
    let jump := K.orthogonalProjectionOnto (T x)
    have noBlind (a : ℝ) (y : K) (ev : S y = a • y) (blind : ⟪jump, y⟫_ℝ = 0) : y = 0 := by
      have orth : ⟪x, T y⟫_ℝ = 0 := (sym ..).symm.trans
        ((K.inner_orthogonalProjectionOnto_eq_of_mem_right y (T x)).symm.trans blind)
      let ty : K := ⟨T y, mem_orthogonal_singleton_iff_inner_right.mpr orth⟩
      have same : S y = ty := K.orthogonalProjectionOnto_mem_subspace_eq_self ty
      apply Subtype.ext; exact cyc a y (congrArg Subtype.val (same.symm.trans ev))
        (mem_orthogonal_singleton_iff_inner_right.mp y.prop)
    let D := forest G r
    let C := D.connectedComponentMk
    -- Index compression eigenvectors by the non-root vertices, then group them by branch.
    let W (c : D.ConnectedComponent) := span ℝ (Set.range fun i : c.supp ↦ basis i.val)
    have member (c : D.ConnectedComponent) (i : c.supp) : basis i.val ∈ W c :=
      subset_span ⟨i, rfl⟩
    have inv (c : D.ConnectedComponent) : ∀ y ∈ W c, S y ∈ W c := by
      intro y hy; induction hy using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; rw [eig]; exact (W c).smul_mem _ (member c i)
      | zero => simp
      | add a b _ _ ha hb => simpa using (W c).add_mem ha hb
      | smul a y _ hy => simpa using (W c).smul_mem a hy
    let L (c : D.ConnectedComponent) := S.restrict (inv c)
    let z (c : D.ConnectedComponent) := (W c).orthogonalProjectionOnto jump
    have nonzero (c : D.ConnectedComponent) : z c ≠ 0 := by
      intro h; obtain ⟨i, hi⟩ := c.exists_rep
      let a : c.supp := ⟨i, hi⟩
      let y : W c := ⟨basis i, member c a⟩
      have blind : ⟪jump, basis i⟫_ℝ = 0 := calc
        _ = ⟪z c, y⟫_ℝ := ((W c).inner_orthogonalProjectionOnto_eq_of_mem_right ..).symm
        _ = 0 := by rw [h, inner_zero_left]
      exact basis.orthonormal.ne_zero i (noBlind _ _ (eig i) blind)
    let dir (c : D.ConnectedComponent) := ‖z c‖⁻¹ • z c
    have normdir (c) : ‖dir c‖ = 1 := by simp [dir, norm_smul, nonzero c]
    have cycL (c : D.ConnectedComponent) : CyclicAt (L c) (dir c) := by
      intro a y ey hy; apply Subtype.ext; apply noBlind a y.val (congrArg Subtype.val ey)
      rw [← (W c).inner_orthogonalProjectionOnto_eq_of_mem_right y jump]
      change ⟪_ • z c, y⟫_ℝ = 0 at hy
      have hmul := (real_inner_smul_left (z c) y ‖z c‖⁻¹).symm.trans hy
      exact (mul_eq_zero.mp hmul).resolve_left (by simp [nonzero c])
    choose gate gate_adj gate_unique using gateway ht r
    have family (c : D.ConnectedComponent) :
        Good c.supp c.toSimpleGraph (gate c) (W c) (L c) (dir c) := by
      have count : Fintype.card c.supp ≤ Fintype.card (Rest r) :=
        Fintype.card_le_of_injective _ Subtype.val_injective
      have small : Fintype.card c.supp < N := by
        rw [← size]; exact count.trans_lt (Fintype.card_subtype_lt (x := r) (by simp))
      apply ih _ small c.supp _ ((ht.isAcyclic.induce _).isTree_connectedComponent c) (gate c) (W c)
      · exact sy.restrict_invariant (inv c)
      · exact cycL c
      · exact normdir c
      · exact finrank_span_eq_card
          (basis.orthonormal.linearIndependent.comp _ Subtype.val_injective)
      · rfl
    choose b root graph using family
    have ort {c e : D.ConnectedComponent} (hne : c ≠ e) : W c ⟂ W e := by
      apply isOrtho_span.mpr
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      apply basis.orthonormal.inner_eq_zero
      intro h; exact hne (i.prop.symm.trans ((congrArg C h).trans j.prop))
    let vec (c : D.ConnectedComponent) (i : c.supp) : K := (b c i).val
    let loc (i : Rest r) : (C i).supp := ⟨i, rfl⟩
    -- Glue the branch bases to the old root vector. Only the gateway in each branch
    -- sees the projected root coupling.
    let v (i : V) : E := if h : i = r then x else (vec (C ⟨i, h⟩) (loc ⟨i, h⟩)).val
    have vr : v r = x := dite_eq_left rfl
    have vi (c : D.ConnectedComponent) (i : c.supp) : v i.val.val = (vec c i).val := by
      obtain ⟨i, hi⟩ := i; change C i = c at hi; subst c; exact dite_eq_right i.prop
    have restCases (i : V) (h : i ≠ r) : ∃ (c : D.ConnectedComponent) (a : c.supp), a.val.val = i :=
      ⟨C ⟨i,h⟩, loc ⟨i,h⟩, rfl⟩
    have rootOrt (c) (i : c.supp) : ⟪x, (vec c i : E)⟫_ℝ = 0 :=
      mem_orthogonal_singleton_iff_inner_right.mp (vec c i).prop
    have hon : Orthonormal ℝ v := by
      apply orthonormal_iff_ite.mpr; intro i j
      by_cases hi : i = r
      · subst i; rw [vr]; by_cases hj : j = r
        · subst j; simp [vr, unit]
        · obtain ⟨c,a,rfl⟩ := restCases j hj; rw [vi, rootOrt, ite_eq_right (Ne.symm hj)]
      obtain ⟨c,a,rfl⟩ := restCases i hi
      by_cases hj : j = r
      · subst j; rw [vr, vi, real_inner_comm, rootOrt, ite_eq_right hi]
      obtain ⟨e,t,rfl⟩ := restCases j hj; rw [vi, vi]
      by_cases ce : c = e
      · subst e; change ⟪b c a, b c t⟫_ℝ = _
        simpa [Subtype.ext_iff] using orthonormal_iff_ite.mp (b c).orthonormal a t
      · have ne : a.val.val ≠ t.val.val := fun h ↦ ce (a.prop.symm.trans
          ((congrArg C (Subtype.ext h)).trans t.prop))
        rw [ite_eq_right ne]; exact isOrtho_iff_inner_eq.mp (ort ce) _ (b c a).prop _ (b e t).prop
    let base := basisOfOrthonormalOfCardEqFinrank hon dim.symm
    have bon : Orthonormal ℝ base := by simpa [base] using hon
    let B := base.toOrthonormalBasis bon
    have eq (i) : B i = v i := congrFun ((base.coe_toOrthonormalBasis bon).trans
      (coe_basisOfOrthonormalOfCardEqFinrank hon dim.symm)) i
    refine ⟨B, (eq r).trans vr, ?_⟩; simp only [eq]
    have edge (c : D.ConnectedComponent) (a : c.supp) :
        G.Adj r a.val.val ↔ ⟪x, T (vec c a : E)⟫_ℝ ≠ 0 := by
      have product : ⟪x, T (vec c a : E)⟫_ℝ = ⟪z c, b c a⟫_ℝ := by
        rw [← sym]; exact ((K.inner_orthogonalProjectionOnto_eq_of_mem_right ..).symm.trans
          ((W c).inner_orthogonalProjectionOnto_eq_of_mem_right ..).symm)
      have zn : z c = ‖z c‖ • b c (gate c) := by rw [root]; simp [dir, smul_smul, nonzero]
      rw [product, zn, real_inner_smul_left (b c (gate c)) (b c a),
        orthonormal_iff_ite.mp (b c).orthonormal]
      by_cases ag : a = gate c
      · subst a; simp [gate_adj, nonzero]
      · have noadj : ¬ G.Adj r a.val.val := fun adj ↦ ag (gate_unique c a adj)
        simp [Ne.symm ag, noadj]
    intro i j; by_cases hi : i = r
    · subst i; by_cases hj : j = r
      · subst j; simp
      · obtain ⟨c,a,rfl⟩ := restCases j hj; simpa [vr, vi, (Ne.symm hj)] using edge c a
    obtain ⟨c,a,rfl⟩ := restCases i hi
    by_cases hj : j = r
    · subst j; rw [adj_comm, vr, vi, and_iff_right hi, ← sym, real_inner_comm]; exact edge c a
    obtain ⟨e,t,rfl⟩ := restCases j hj; rw [vi, vi, ← proj]
    by_cases ce : c = e
    · subst e; change c.toSimpleGraph.Adj a t ↔ _ ∧ ⟪b c a, L c (b c t)⟫_ℝ ≠ 0
      simpa [Subtype.ext_iff] using graph c a t
    · have noEdge : ¬ G.Adj a.val.val t.val.val := fun adj ↦ ce (a.prop.symm.trans
          ((ConnectedComponent.sound ((show D.Adj a.val t.val from adj).reachable)).trans t.prop))
      have hz := isOrtho_iff_inner_eq.mp (ort ce) _ (b c a).prop _ (inv e _ (b e t).prop)
      simp [noEdge, vec, hz]

-- Lagrange residues give the squared coordinates of the distinguished direction.
private lemma positive_measure {n : ℕ} (l : Fin (n + 1) → ℝ) (m : Fin n → ℝ)
    (between : ∀ j, l j.castSucc < m j ∧ m j < l j.succ) :
    StrictMono l ∧ StrictMono m ∧ (∀ i j, m j ≠ l i) ∧
    ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 < w i) ∧ ∀ j, ∑ i, w i / (m j - l i) = 0 := by
  classical
  have hl : StrictMono l := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (between i).1.trans (between i).2
  have hm : StrictMono m := by
    intro i j hij
    exact (between i).2.trans_le
      ((hl.monotone (show i.succ ≤ j.castSucc from hij)).trans (between j).1.le)
  have disj (i j) : m j ≠ l i := by
    rcases lt_or_ge j.castSucc i with h | h
    · exact ((between j).2.trans_le (hl.monotone (Fin.castSucc_lt_iff_succ_le.mp h))).ne
    · exact ((hl.monotone h).trans_lt (between j).1).ne'
  let q := Lagrange.nodal univ m
  let val (i) := q.eval (l i)
  let w (i) := Lagrange.nodalWeight univ l i * val i
  refine ⟨hl, hm, disj, w, ?_, ?_⟩
  · intro i
    have erase : univ.erase i = univ.map i.succAboveEmb := by
      conv_lhs => rw [Fin.univ_succAbove n i]; simp
    change 0 < Lagrange.nodalWeight univ l i * q.eval (l i)
    rw [Lagrange.nodalWeight, erase, Finset.prod_map, Lagrange.eval_nodal, ← prod_mul_distrib]
    apply prod_pos; intro j _; change 0 < (l i - l (i.succAbove j))⁻¹ * (l i - m j)
    rcases lt_or_ge j.castSucc i with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      exact mul_pos (inv_pos.mpr (sub_pos.mpr (hl h))) (sub_pos.mpr ((between j).2.trans_le
        (hl.monotone (Fin.castSucc_lt_iff_succ_le.mp h))))
    · rw [Fin.succAbove_of_le_castSucc _ _ h]
      exact mul_pos_of_neg_of_neg
        (inv_lt_zero.mpr (sub_neg.mpr (hl (h.trans_lt j.castSucc_lt_succ))))
        (sub_neg.mpr ((hl.monotone h).trans_lt (between j).1))
  · intro j
    have expr : q = Lagrange.interpolate univ l val := by
      apply Lagrange.eq_interpolate hl.injective.injOn
      simpa only [q, Lagrange.degree_nodal, card_univ, Fintype.card_fin, Nat.cast_withBot] using
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    have zero := Lagrange.eval_nodal_at_node (v := m) (mem_univ j)
    change q.eval (m j) = 0 at zero
    rw [expr, Lagrange.eval_interpolate_not_at_node val (fun i _ ↦ disj i j)] at zero
    have sum := (mul_eq_zero.mp zero).resolve_left
      (Lagrange.eval_nodal_not_at_node (fun i _ ↦ disj i j))
    convert sum using 1; apply sum_congr rfl; intro i _; dsimp [w]; ring

private lemma deletion_root {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E)
    (b : OrthonormalBasis V ℝ E) (r : V) (s : ℝ) (y : E) (hy : y ≠ 0)
    (orth : ⟪b r, y⟫_ℝ = 0) (a : ℝ) (eq : T y = s • y + a • b r) :
    ((T.toMatrix b.toBasis b.toBasis).submatrix (fun i : Rest r ↦ i.val) Subtype.val).charpoly.eval
      s = 0 := by
  classical
  let I := Rest r
  let c (i : V) := ⟪b i, y⟫_ℝ
  let d (i : I) := c i.val
  have restSum (f : V → ℝ) (hf : f r = 0) :
      ∑ i : I, f i.val = ∑ i : V, f i := by
    rw [← Finset.sum_subtype (univ.erase r) (fun i ↦ by simp)]
    simp [hf]
  have notzero : d ≠ 0 := by
    intro h; apply hy; rw [← b.sum_repr' y]
    apply sum_eq_zero; intro i _; by_cases e : i = r
    · simp [e, orth]
    · have z := congrFun h (⟨i,e⟩ : I); change c i = 0 at z; change c i • _ = _; rw [z, zero_smul]
  rw [eval_charpoly]; by_contra hdet
  have unit := isUnit_iff_ne_zero.mpr hdet
  let D : Matrix I I ℝ :=
    (T.toMatrix b.toBasis b.toBasis).submatrix (fun i : Rest r ↦ i.val) Subtype.val
  have ker : (scalar I s - D) *ᵥ d = 0 := by
    ext i; rw [sub_mulVec, Pi.sub_apply, scalar_apply, mulVec_diagonal]
    change s * c i.val - ∑ j : I, _ = 0
    have v := congrArg (fun z ↦ ⟪b i.val, z⟫_ℝ) eq
    conv_lhs at v => rw [← b.sum_repr' y, map_sum, inner_sum]
    simp only [map_smul, real_inner_smul_right, inner_add_right,
      b.orthonormal.inner_eq_zero i.prop, mul_zero, add_zero] at v
    rw [sub_eq_zero, ← v]; dsimp [D, d, c]; simp only [LinearMap.toMatrix_apply,
      b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    rw [← restSum (fun j ↦ ⟪b j, y⟫_ℝ * ⟪b i.val, T (b j)⟫_ℝ) (by simp [orth])]
    apply sum_congr rfl; intro j _; ring
  have inj := mulVec_injective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det (scalar I s - D)).mpr unit)
  exact notzero (inj (ker.trans (mulVec_zero _).symm))

end Matrix.Duarte

open Matrix.Duarte in
/-- **Leal Duarte's inverse eigenvalue theorem for trees.** On any prescribed tree, a real
symmetric matrix and the principal submatrix deleting a chosen vertex realize any pair of
strictly interlacing spectra. The characteristic polynomial identities include multiplicities.

Source: K. Hassani Monfared and B. L. Shader, *Construction of matrices with a given graph and
prescribed interlaced spectral data*, Linear Algebra Appl. 438 (2013), 4348–4358,
§1 p. 4349 and §2 Lemma 2.1 p. 4351, [DOI](https://doi.org/10.1016/j.laa.2013.01.036),
[author's copy](https://k1monfared.github.io/research/2013_Construction_of_matrices_with_a_given_graph_and_prescribed_interlaced_spectral_data.pdf).
They attribute the construction to A. Leal Duarte and distinguish the original Hermitian
formulation from the real symmetric version. The singleton case is derived here. -/
theorem Matrix.exists_isSymm_tree_interlacing_spectra {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ht : G.IsTree) (r : V) {n : ℕ} (order : Fintype.card V = n + 1)
    (l : Fin (n + 1) → ℝ) (m : Fin n → ℝ) (between : ∀ j, l j.castSucc < m j ∧ m j < l j.succ) :
    ∃ A : Matrix V V ℝ, A.IsSymm ∧ (∀ i j, G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0) ∧
      A.charpoly = ∏ i, (X - C (l i)) ∧
      (A.submatrix (fun i : {v // v ≠ r} ↦ i.val) Subtype.val).charpoly = ∏ j, (X - C (m j)) := by
  classical
  obtain ⟨hl, hm, disj, w, pos, vanish⟩ := positive_measure l m between
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let T := (diagonal l).toEuclideanLin
  let x : E := WithLp.toLp 2 fun i ↦ Real.sqrt (w i)
  have ev (y : E) (i) : T y i = l i * y i := by
    change ((diagonal l) *ᵥ _) _ = _; simp [mulVec_diagonal]
  have xc (i) : x i ≠ 0 := (Real.sqrt_pos.mpr (pos i)).ne'
  have xn : x ≠ 0 := fun e ↦ xc 0 (congrArg (fun t : E ↦ t 0) e)
  let u := ‖x‖⁻¹ • x
  have unit : ‖u‖ = 1 := by simp [u, norm_smul, xn]
  have dot (a b : E) : ⟪a,b⟫_ℝ = ∑ i, a i * b i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  have sym : T.IsSymmetric := by
    intro a b; simp only [dot, ev]; apply sum_congr rfl; intro i _; ring
  have cyc : CyclicAt T u := by
    intro s y eig orth; by_contra hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by contrapose! hy; ext j; exact hy j
    have coord (j) := congrArg (fun z : E ↦ z j) eig
    have ls (j) (hj : y j ≠ 0) : l j = s := by
      have e := coord j; change T y j = s * y j at e; rw [ev] at e; exact mul_right_cancel₀ hj e
    have off (j) (hj : j ≠ i) : y j = 0 := by
      by_contra ne; exact hj (hl.injective ((ls j ne).trans (ls i hi).symm))
    rw [real_inner_smul_left x y, dot, sum_eq_single i] at orth
    · exact (mul_ne_zero (by simp [xn]) (mul_ne_zero (xc i) hi)) orth
    · intro j _ ne; simp [off j ne]
    · simp
  obtain ⟨b, br, graph⟩ := tree_basis_aux (Fintype.card V) V G ht r E T u sym cyc unit
    (by rw [order]; exact finrank_euclideanSpace_fin) rfl
  let A := T.toMatrix b.toBasis b.toBasis
  have entry (i j) : A i j = ⟪b i, T (b j)⟫_ℝ := by
    simp [A, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  refine ⟨A, ?_, by simpa only [entry] using graph, ?_, ?_⟩
  · ext i j; rw [transpose_apply, entry, entry, ← sym, real_inner_comm]
  · change (T.toMatrix _ _).charpoly = _; rw [LinearMap.charpoly_toMatrix]
    rw [← charpoly_diagonal, ← LinearMap.charpoly_toMatrix T (EuclideanSpace.basisFun _ ℝ).toBasis]
    simp [T, toEuclideanLin_eq_toLin_orthonormal]
  · let D : Matrix (Rest r) (Rest r) ℝ := A.submatrix (fun i : Rest r ↦ i.val) Subtype.val
    have card : Fintype.card (Rest r) = n := by rw [Fintype.card_subtype_compl]; simp [order]
    change D.charpoly = Lagrange.nodal univ m
    apply eq_of_degree_le_of_eval_index_eq univ hm.injective.injOn
    · simp [charpoly_degree_eq_dim, card]
    · simp [charpoly_degree_eq_dim, card]
    · rw [D.charpoly_monic.leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
    · -- This vector is orthogonal to the root direction by the barycentric identity.
      -- Applying the operator minus its proposed eigenvalue produces only a root term.
      intro j _; rw [Lagrange.eval_nodal_at_node (mem_univ j)]
      let y : E := WithLp.toLp 2 fun i ↦ x i / (m j - l i)
      have yn : y ≠ 0 := fun eq ↦
        div_ne_zero (xc 0) (sub_ne_zero.mpr (disj 0 j)) (congrArg (fun t : E ↦ t 0) eq)
      have orth : ⟪x,y⟫_ℝ = 0 := by
        rw [dot, ← vanish j]; apply sum_congr rfl; intro i _
        change Real.sqrt _ * (Real.sqrt _ / _) = _
        rw [← mul_div_assoc, Real.mul_self_sqrt (pos i).le]
      apply deletion_root T b r _ y yn (by rw [br, real_inner_smul_left x y, orth, mul_zero]) (-‖x‖)
      rw [br]; ext i; change T y i = m j * y i + -‖x‖ * (‖x‖⁻¹ * x i)
      rw [ev]; change l i * (x i / _) = m j * (x i / _) + _
      field_simp [sub_ne_zero.mpr (disj i j), norm_ne_zero_iff.mpr xn]; ring
