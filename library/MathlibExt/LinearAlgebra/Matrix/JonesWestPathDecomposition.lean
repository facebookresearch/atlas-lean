/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Jones–West path decomposition of a covariance matrix

Inverting a positive definite matrix supported on a graph gives an entrywise sum over simple
paths. The cofactor and the path numerator obey the same deletion recursion: choosing the first
edge out of $x$ removes $x$ and multiplies the remaining contribution by minus the edge entry.
At equal endpoints, the diagonal cofactor is the determinant after deleting that vertex.
-/

open SimpleGraph Matrix Finset

namespace PathCofactor

private abbrev R {V : Type*} (K : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  K.submatrix Subtype.val Subtype.val

private noncomputable abbrev minor {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (S : Finset V) :=
  (R K S).det

private noncomputable abbrev term {V : Type*} [DecidableEq V] {G : SimpleGraph V} (K : Matrix V V ℝ)
    (S : Finset V) {x y : V} (p : G.Path x y) : ℝ :=
  (-1 : ℝ) ^ p.val.length * (p.val.darts.map fun e ↦ K e.fst e.snd).prod *
    minor K (S \ p.val.support.toFinset)

private noncomputable abbrev pathSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Matrix V V ℝ) (S : Finset V) (x y : V) : ℝ :=
  ∑ p : G.Path x y, if p.val.support.toFinset ⊆ S then term K S p else 0

section

private abbrev SupportedPath {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (x y : V) := {p : G.Path x y // p.val.support.toFinset ⊆ S}

private abbrev FirstStep {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (x y : V) :=
  Σ z : {z : S.erase x // G.Adj x z.val}, SupportedPath G (S.erase x) z.val.val y

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x y : V}

private def prependStep (hx : x ∈ S) (s : FirstStep G S x y) : SupportedPath G S x y := by
  rcases s with ⟨⟨z, hz⟩, ⟨p, hp⟩⟩
  refine ⟨⟨.cons hz p.val, p.property.cons ?_⟩, ?_⟩
  · intro hm
    exact Finset.notMem_erase x S (hp (List.mem_toFinset.mpr hm))
  · rw [Walk.support_cons, List.toFinset_cons, Finset.insert_subset_iff]
    exact ⟨hx, hp.trans (Finset.erase_subset _ _)⟩

private def takeStep (hne : x ≠ y) (p : SupportedPath G S x y) : FirstStep G S x y := by
  rcases p with ⟨⟨w, hw⟩, hs⟩
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ z _ h t =>
    have ht := (Walk.cons_isPath_iff h t).mp hw
    change (Walk.cons h t).support.toFinset ⊆ S at hs
    rw [Walk.support_cons, List.toFinset_cons, Finset.insert_subset_iff] at hs
    have hrest : t.support.toFinset ⊆ S.erase x := by
      intro a ha
      refine Finset.mem_erase.mpr ⟨?_, hs.2 ha⟩
      rintro rfl
      exact ht.2 (List.mem_toFinset.mp ha)
    exact ⟨⟨⟨z, hrest (List.mem_toFinset.mpr t.start_mem_support)⟩, h⟩, ⟨⟨t, ht.1⟩, hrest⟩⟩

private def stepEquiv (hx : x ∈ S) (hne : x ≠ y) : FirstStep G S x y ≃ SupportedPath G S x y where
  toFun := prependStep hx
  invFun := takeStep hne
  left_inv := by rintro ⟨⟨⟨z, hz⟩, h⟩, ⟨⟨t, ht⟩, hsub⟩⟩; rfl
  right_inv := by
    rintro ⟨⟨w, hw⟩, hs⟩
    cases w with
    | nil => exact (hne rfl).elim
    | cons h t => rfl

private lemma term_prependStep (K : Matrix V V ℝ) (hx : x ∈ S) (s : FirstStep G S x y) :
    term K S (prependStep hx s).val = -K x s.1.val.val * term K (S.erase x) s.2.val := by
  rcases s with ⟨⟨z, hz⟩, ⟨p, hp⟩⟩
  simp only [prependStep, term, Walk.length_cons, Walk.darts_cons, Walk.support_cons,
    List.toFinset_cons, Finset.sdiff_insert, Finset.erase_sdiff_comm, List.map_cons,
    List.prod_cons, pow_succ]
  ring

private lemma sum_guard {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑ a, if P a then f a else 0) = ∑ a : Subtype P, f a.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

private lemma pathSum_eq_supported [Fintype V] [DecidableRel G.Adj] (K : Matrix V V ℝ)
    (S : Finset V) (x y : V) : pathSum G K S x y = ∑ p : SupportedPath G S x y, term K S p.val :=
  sum_guard (fun p : G.Path x y => p.val.support.toFinset ⊆ S) (fun p => term K S p)

/- Split the supported path sum by its first step, deleting the starting vertex for the tail. -/
private theorem path_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Matrix V V ℝ) (S : Finset V) {x y : V} (hx : x ∈ S) (hne : x ≠ y) :
    pathSum G K S x y = ∑ z : S.erase x, if G.Adj x z.val then
      (-K x z.val) * pathSum G K (S.erase x) z.val y else 0 := by
  let f (s : FirstStep G S x y) := -K x s.1.val.val * term K (S.erase x) s.2.val
  calc
    pathSum G K S x y = ∑ p : SupportedPath G S x y, term K S p.val := pathSum_eq_supported K S x y
    _ = ∑ s : FirstStep G S x y, f s :=
      (Fintype.sum_equiv (stepEquiv (G := G) hx hne) f (fun p => term K S p.val)
        fun s => (term_prependStep K hx s).symm).symm
    _ = ∑ z : {z : S.erase x // G.Adj x z.val},
          (-K x z.val.val) * pathSum G K (S.erase x) z.val.val y := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro z _
      rw [pathSum_eq_supported K (S.erase x) z.val.val y, Finset.mul_sum]
    _ = _ := (sum_guard (fun z : S.erase x => G.Adj x z.val)
      (fun z => -K x z.val * pathSum G K (S.erase x) z.val y)).symm

end

/- Multiplying a diagonal inverse entry by the nonzero principal determinant gives the
principal minor obtained by deleting that index. -/
private theorem diagonal_minor_of_det_ne_zero {V : Type*} [DecidableEq V] (K : Matrix V V ℝ)
    (S : Finset V) (x : S) (h : minor K S ≠ 0) :
    minor K S * (R K S)⁻¹ x x = minor K (S.erase x.val) := by
  let t := (univ : Finset S).erase x
  let e : t ≃ ↥(S.erase x.val) :=
    { toFun := fun i ↦ ⟨i.val.val, mem_erase.mpr
        ⟨fun h ↦ (mem_erase.mp i.prop).1 (Subtype.ext h), i.val.prop⟩⟩
      invFun := fun i ↦ ⟨⟨i.val, mem_of_mem_erase i.prop⟩, mem_erase.mpr
        ⟨fun h ↦ (mem_erase.mp i.prop).1 (congrArg Subtype.val h), mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrow : (R K S).updateRow x (Pi.single x 1) =
      Matrix.of (t.piecewise (R K S).row (1 : Matrix S S ℝ).row) := by
    ext i j
    by_cases hi : i = x
    · subst i
      simp [t, piecewise, Matrix.row, Matrix.one_eq_pi_single]
    · simp [t, piecewise, Matrix.row, updateRow_apply, hi]
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ h, one_mul, adjugate_apply, hrow, det_piecewise_one_eq_submatrix_det]
  exact det_submatrix_equiv_self e (R K (S.erase x.val))

/- Given the diagonal cofactor identity at `x`, expand an off-diagonal cofactor
along row `x` in terms of the inverse on the remaining indices. -/
private theorem minor_mul_inv_offDiag {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (S : Finset V)
    (x : S) (y : S.erase x.val) (hyS : y.val ∈ S)
    (hM : (R K S).PosDef) (hD : (R K (S.erase x.val)).PosDef)
    (hd : minor K S * (R K S)⁻¹ x x = minor K (S.erase x.val)) :
    minor K S * (R K S)⁻¹ x ⟨y.val, hyS⟩ =
      ∑ z : S.erase x.val, (-K x.val z.val) * (minor K (S.erase x.val) *
        (R K (S.erase x.val))⁻¹ z y) := by
  let M := R K S
  let D := R K (S.erase x.val)
  let inc (z : S.erase x.val) : S := ⟨z.val, mem_of_mem_erase z.property⟩
  let r (z : S.erase x.val) := M⁻¹ x (inc z)
  have hne (z : S.erase x.val) : inc z ≠ x := fun h ↦
    (mem_erase.mp z.property).1 (congrArg Subtype.val h)
  have hsplit (f : S → ℝ) : f x + ∑ z : S.erase x.val, f (inc z) = ∑ i, f i := by
    rw [← add_sum_erase univ f (mem_univ x)]
    apply congrArg (f x + ·)
    refine sum_bij (fun z _ ↦ inc z) (fun z _ ↦ mem_erase.mpr ⟨hne z, mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → V) h)) ?_ (fun _ _ ↦ rfl)
    intro i hi
    have hix : i.val ≠ x.val := fun h ↦ (mem_erase.mp hi).1 (Subtype.ext h)
    exact ⟨⟨i.val, mem_erase.mpr ⟨hix, i.property⟩⟩, mem_univ _, rfl⟩
  have hrow : r ᵥ* D = fun z ↦ -(M⁻¹ x x * K x.val z.val) := by
    funext z
    have h := congrArg (fun A : Matrix S S ℝ ↦ A x (inc z))
      (M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hM.det_pos.ne'))
    change (M⁻¹ * M) x (inc z) = (1 : Matrix S S ℝ) x (inc z) at h
    rw [Matrix.mul_apply, Matrix.one_apply_ne' (hne z),
      ← hsplit (fun i ↦ M⁻¹ x i * M i (inc z))] at h
    change M⁻¹ x x * K x.val z.val + (r ᵥ* D) z = 0 at h
    linarith only [h]
  have hcancel : (r ᵥ* D) ᵥ* D⁻¹ = r := by
    rw [vecMul_vecMul, D.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hD.det_pos.ne'), vecMul_one]
  rw [hrow] at hcancel
  have hy := congrFun hcancel y
  change (∑ z : S.erase x.val, -(M⁻¹ x x * K x.val z.val) * D⁻¹ z y) = r y at hy
  change minor K S * r y = _
  rw [← hy, mul_sum]
  apply sum_congr rfl
  intro z _
  change minor K S * (-(M⁻¹ x x * K x.val z.val) * D⁻¹ z y) =
    (-K x.val z.val) * (minor K (S.erase x.val) * D⁻¹ z y)
  change minor K S * M⁻¹ x x = minor K (S.erase x.val) at hd
  rw [← hd]
  ring

private lemma path_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Matrix V V ℝ) (S : Finset V) (x : S) :
    pathSum G K S x.val x.val = minor K (S.erase x.val) := by
  classical
  unfold pathSum
  rw [Finset.sum_eq_single (SimpleGraph.Path.nil : G.Path x.val x.val)]
  · simp [term, x.property, Finset.sdiff_singleton_eq_erase]
  · intro p _ hp
    exact (hp (SimpleGraph.Path.loop_eq p)).elim
  · simp

private lemma path_sum_induction {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Matrix V V ℝ) (hK : K.PosDef)
    (hG : ∀ u v, u ≠ v → ¬ G.Adj u v → K u v = 0)
    (S : Finset V) (x y : S) : minor K S * (R K S)⁻¹ x y = pathSum G K S x.val y.val := by
  classical
  have hp (T : Finset V) : (R K T).PosDef := hK.submatrix Subtype.val_injective
  have diag (T : Finset V) (z : T) := diagonal_minor_of_det_ne_zero K T z (hp T).det_pos.ne'
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hxy : x = y
    · subst y
      rw [path_self, diag]
    · have hn : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      let y' : S.erase x.val := ⟨y.val, Finset.mem_erase.mpr ⟨hn.symm, y.property⟩⟩
      rw [minor_mul_inv_offDiag K S x y' y.property (hp S) (hp _) (diag S x),
        path_split G K S x.property hn]
      apply Finset.sum_congr rfl
      intro z _
      rw [ih (S.erase x.val) (Finset.erase_ssubset x.property) z y']
      by_cases ha : G.Adj x.val z.val
      · simp [ha, y']
      · have hz : K x.val z.val = 0 := hG _ _ (Finset.mem_erase.mp z.property).1.symm ha
        simp [ha, hz]

private lemma on_univ {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ) (x y : V) :
    minor K univ * (R K univ)⁻¹ ⟨x, mem_univ _⟩ ⟨y, mem_univ _⟩ = K.det * K⁻¹ x y := by
  let e : ↥(univ : Finset V) ≃ V :=
    ⟨Subtype.val, fun v ↦ ⟨v, mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  change (K.submatrix e e).det * ((K.submatrix e e)⁻¹) _ _ = _
  rw [Matrix.det_submatrix_equiv_self, Matrix.inv_submatrix_equiv]
  rfl

end PathCofactor

open PathCofactor in
/-- **Jones–West path decomposition.** Let $K$ be a real positive definite matrix indexed by the
vertices of a finite simple graph $G$, with zero off-diagonal entries at all nonedges. For any
vertices $x,y$, the entry $(K^{-1})_{xy}$ is a sum over simple paths $p$ from $x$ to $y$, divided
by $\det K$. A path contributes the product of its edge entries times $(-1)^{|E(p)|}$ and the
determinant of the principal submatrix on vertices outside $p$. The empty determinant is one.

Source: A. Roverato and R. Castelo, *Path weights in concentration graphs*, Biometrika 107
(2020), no. 3, 705–722 ([DOI](https://doi.org/10.1093/biomet/asaa010)), read in
[arXiv:1907.05781v2, Theorem 2.1, Eqs. (1)–(2), p. 3](https://arxiv.org/pdf/1907.05781v2#page=3),
where they attribute the covariance decomposition to Jones and West. At $x=y$ the sum has only
the trivial path's term, and the identity is the cofactor formula for a diagonal entry of the
inverse: B. Jones and M. West, *Covariance decomposition in undirected Gaussian graphical
models*, Biometrika 92 (2005), 779–786, Lemma 1(i) (not read; unverified). -/
public theorem Matrix.PosDef.inv_apply_eq_sum_simple_paths {V : Type*} [Fintype V] [DecidableEq V]
    {K : Matrix V V ℝ} (hK : K.PosDef) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ u v, u ≠ v → ¬ G.Adj u v → K u v = 0) (x y : V) :
    K⁻¹ x y = (∑ p : G.Path x y,
      (-1 : ℝ) ^ p.val.length * (p.val.darts.map fun e ↦ K e.fst e.snd).prod *
        (K.submatrix (fun v : ↥((univ : Finset V) \ p.val.support.toFinset) ↦ v.val)
          Subtype.val).det) / K.det := by
  apply (eq_div_iff hK.det_pos.ne').mpr
  rw [mul_comm, ← on_univ K x y,
    path_sum_induction G K hK hG univ ⟨x, mem_univ _⟩ ⟨y, mem_univ _⟩]
  simp only [pathSum, Finset.subset_univ, ↓reduceIte, term, minor, R]
