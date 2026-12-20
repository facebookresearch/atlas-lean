/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Coherent algebras and configurations

An equivalence relation on ordered pairs describes a partition without choosing names for its
parts. The algebra recovers the partition: two positions have the same color precisely when
every matrix in the algebra takes the same value there.
-/

namespace Matrix.Coherent

open Matrix Submodule Set

variable {ι : Type*}

private abbrev M (ι : Type*) := Matrix ι ι ℂ
private abbrev atPair (A : M ι) (p : ι × ι) := A p.1 p.2

/-- **Coherent matrix algebra.** A complex matrix subspace contains the identity and all-ones
matrices and is closed under ordinary multiplication, entrywise multiplication and adjoint.

Source: M. Klin, Lecture 2 (2014), *Coherent configurations and coherent algebras*,
[Proposition 2.1, slide 24](https://www.savbb.sk/conf/sschool/material/cc02.pdf#page=24). -/
public structure IsCoherentAlgebra [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (Matrix ι ι ℂ)) : Prop where
  identity_mem : (1 : Matrix ι ι ℂ) ∈ W
  ones_mem : (of fun (_ _ : ι) ↦ (1 : ℂ)) ∈ W
  mul_mem : ∀ ⦃A B⦄, A ∈ W → B ∈ W → A * B ∈ W
  hadamard_mem : ∀ ⦃A B⦄, A ∈ W → B ∈ W → A ⊙ B ∈ W
  adjoint_mem : ∀ ⦃A⦄, A ∈ W → Aᴴ ∈ W

/-- **Intersection count for two relation classes.** For any partition of the ordered pairs of a
finite set, count the middle vertices of two-step walks between fixed endpoints whose first and
second steps have the specified colors.

Source: M. Klin, Lecture 2 (2014),
[CC5, slide 9](https://www.savbb.sk/conf/sschool/material/cc02.pdf#page=9),
requires this count to be constant on each class of a coherent configuration. The count for an
arbitrary partition is defined here without that assumption. -/
@[expose] public noncomputable def intersectionCount [Fintype ι] (R : Setoid (ι × ι))
    (a b : Quotient R) (p : ι × ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun k ↦ Quotient.mk R (p.1, k) = a ∧ Quotient.mk R (k, p.2) = b).card

/-- **Coherent configuration.** A partition of ordered pairs has the diagonal as a union of parts,
its parts are permuted by transposition, and the intersection counts are constant on each part.
The partition is encoded by its equivalence relation.

Source: M. Klin, Lecture 2 (2014),
[axioms CC1–CC5, slide 9](https://www.savbb.sk/conf/sschool/material/cc02.pdf#page=9). -/
public structure IsCoherentConfiguration [Fintype ι] (R : Setoid (ι × ι)) : Prop where
  diagonal : ∀ ⦃p q⦄, R.r p q → (p.1 = p.2 ↔ q.1 = q.2)
  transpose : ∀ ⦃p q⦄, R.r p q → R.r p.swap q.swap
  intersections : ∀ a b, ∀ ⦃p q⦄, R.r p q → intersectionCount R a b p = intersectionCount R a b q

/-- **Relation matrix of a color class.** An entry is one if its position belongs to the class
and zero otherwise.

Source: M. Klin, Lecture 2 (2014),
[slides 9–10](https://www.savbb.sk/conf/sschool/material/cc02.pdf#page=9), for finite point sets.
The definition for an arbitrary point set is given here. -/
@[expose] public noncomputable def relationMatrix (R : Setoid (ι × ι)) (a : Quotient R) :
    Matrix ι ι ℂ := by
  classical
  exact of fun i j ↦ if Quotient.mk R (i, j) = a then 1 else 0

private def entryClasses (W : Submodule ℂ (M ι)) : Setoid (ι × ι) where
  r p q := ∀ A ∈ W, atPair A p = atPair A q
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h A ha ↦ (h A ha).symm, fun h k A ha ↦ (h A ha).trans (k A ha)⟩

private def constantSpace (R : Setoid (ι × ι)) : Submodule ℂ (M ι) where
  carrier := {A | ∀ ⦃p q⦄, R.r p q → atPair A p = atPair A q}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun hx hy _ _ hp ↦ congrArg₂ (· + ·) (hx hp) (hy hp)
  smul_mem' := fun r _ hx _ _ hp ↦ congrArg (r • ·) (hx hp)

private lemma indicator_mem (R : Setoid (ι × ι)) (a : Quotient R) :
    relationMatrix R a ∈ constantSpace R := by
  classical
  intro p q h; simp only [atPair, relationMatrix, of_apply, Prod.mk.eta, Quotient.sound h]

private lemma separate (R : Setoid (ι × ι)) : entryClasses (constantSpace R) = R := by
  classical
  ext p q; constructor
  · intro h; have e := h _ (indicator_mem R (Quotient.mk R p))
    simp only [atPair, relationMatrix, of_apply, Prod.mk.eta, ite_true] at e
    by_contra hn
    rw [ite_eq_right (fun h ↦ hn (Quotient.exact h.symm))] at e; exact one_ne_zero e
  · intro h A ha; exact ha h

private lemma basis_span [Finite ι] (R : Setoid (ι × ι)) :
    span ℂ (range (relationMatrix R)) = constantSpace R := by
  classical
  let := Fintype.ofFinite (Quotient R)
  refine le_antisymm (span_le.mpr (by rintro _ ⟨a, rfl⟩; exact indicator_mem R a)) ?_
  intro A hA
  have decomp : A = ∑ a : Quotient R, atPair A a.out • relationMatrix R a := by
    ext i j; rw [Matrix.sum_apply]; simp only [Matrix.smul_apply, relationMatrix, of_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact hA (p := (i, j)) (q := (Quotient.mk R (i, j)).out)
      (Quotient.exact (Quotient.out_eq _).symm)
  rw [decomp]; exact sum_mem fun a _ ↦ smul_mem _ _ (subset_span (mem_range_self a))

private lemma independent [Finite ι] (R : Setoid (ι × ι)) :
    LinearIndependent ℂ (relationMatrix R) := by
  classical
  let := Fintype.ofFinite (Quotient R)
  apply Fintype.linearIndependent_iff.mpr; intro c h a
  have e := congrArg (fun A : M ι ↦ atPair A a.out) h
  simpa [atPair, Matrix.sum_apply, relationMatrix, Matrix.smul_apply, smul_eq_mul, mul_ite,
    Quotient.out_eq] using e

-- Multiply finitely many separating matrices entrywise. At a chosen position the product is one;
-- at every position not equivalent to it a corresponding factor is zero.
private lemma recover [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (M ι))
    (hw : IsCoherentAlgebra W) : constantSpace (entryClasses W) = W := by
  classical
  let R := entryClasses W
  refine le_antisymm ?_ (fun A ha _ _ h ↦ h A ha)
  rw [← basis_span]; apply span_le.mpr; rintro _ ⟨a, rfl⟩
  let p := a.out
  have sep (q) (hq : ¬ R.r p q) : ∃ A ∈ W, atPair A p = 1 ∧ atPair A q = 0 := by
    change ¬ ∀ A ∈ W, atPair A p = atPair A q at hq
    push Not at hq; obtain ⟨B, hb, ne⟩ := hq
    let J : M ι := of fun _ _ ↦ 1
    let A := (atPair B p - atPair B q)⁻¹ • (B - atPair B q • J)
    refine ⟨A, W.smul_mem _ (W.sub_mem hb (W.smul_mem _ hw.ones_mem)), ?_, ?_⟩
    · change (_ - _)⁻¹ * (atPair B p - atPair B q * 1) = 1
      rw [mul_one, inv_mul_cancel₀ (sub_ne_zero.mpr ne)]
    · change (_ - _)⁻¹ * (atPair B q - atPair B q * 1) = 0; simp
  have cut (s : Finset (ι × ι)) :
      ∃ A ∈ W, atPair A p = 1 ∧ ∀ q ∈ s, ¬ R.r p q → atPair A q = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, hw.ones_mem, rfl, by simp⟩
    | @insert q s hq ih =>
      obtain ⟨A, ha, ap, az⟩ := ih
      by_cases rel : R.r p q
      · exact ⟨A, ha, ap, by intro z hz hn; exact az z ((Finset.mem_insert.mp hz).resolve_left
          (fun e ↦ hn (e ▸ rel))) hn⟩
      · obtain ⟨B, hb, bp, bq⟩ := sep q rel
        refine ⟨A ⊙ B, hw.hadamard_mem ha hb, ?_, ?_⟩
        · change atPair A p * atPair B p = 1; rw [ap, bp, one_mul]
        intro z hz hn; change atPair A z * atPair B z = 0
        rcases Finset.mem_insert.mp hz with rfl | hs
        · simp [bq]
        · simp [az _ hs hn]
  obtain ⟨A, ha, ap, az⟩ := cut Finset.univ
  have eq : relationMatrix R a = A := by
    ext i j; change (if Quotient.mk R (i, j) = a then 1 else 0) = atPair A (i, j)
    split_ifs with h
    · exact ap.symm.trans ((Quotient.exact (a.out_eq.trans h.symm) : R.r p (i, j)) A ha)
    · exact (az _ (Finset.mem_univ _) (fun hr ↦ h ((Quotient.sound hr).symm.trans a.out_eq))).symm
  exact eq ▸ ha

private lemma product_count [Fintype ι] (R : Setoid (ι × ι)) (a b : Quotient R) (p : ι × ι) :
    atPair (relationMatrix R a * relationMatrix R b) p = (intersectionCount R a b p : ℂ) := by
  classical
  unfold atPair intersectionCount; rw [Finset.card_filter, Nat.cast_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro k _
  by_cases h : Quotient.mk R (p.1, k) = a <;> by_cases g : Quotient.mk R (k, p.2) = b <;>
    simp [relationMatrix, h, g]

private lemma config_of [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (M ι))
    (hw : IsCoherentAlgebra W) : IsCoherentConfiguration (entryClasses W) := by
  let R := entryClasses W
  have belongs (a : Quotient R) : relationMatrix R a ∈ W := recover W hw ▸ indicator_mem R a
  constructor
  · intro p q h; have eq := h 1 hw.identity_mem
    change (1 : M ι) p.1 p.2 = (1 : M ι) q.1 q.2 at eq
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp_all [Matrix.one_apply]
  · intro p q h A ha; have eq := h Aᴴ (hw.adjoint_mem ha)
    exact star_injective eq
  · intro a b p q h; have eq := h _ (hw.mul_mem (belongs a) (belongs b))
    simp only [product_count] at eq; exact_mod_cast eq

private lemma alg_of [Fintype ι] [DecidableEq ι] (R : Setoid (ι × ι))
    (hr : IsCoherentConfiguration R) : IsCoherentAlgebra (constantSpace R) := by
  classical
  constructor
  · intro p q h; change (1 : M ι) p.1 p.2 = (1 : M ι) q.1 q.2
    simp only [Matrix.one_apply, hr.diagonal h]
  · intro _ _ _; rfl
  · intro A B ha hb
    have gen (a b : Quotient R) : relationMatrix R a * relationMatrix R b ∈ constantSpace R := by
      intro p q h; rw [product_count, product_count, hr.intersections a b h]
    rw [← basis_span] at ha hb
    induction ha using span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction hb using span_induction with
      | mem y hy => obtain ⟨b, rfl⟩ := hy; exact gen a b
      | zero => simp [(constantSpace R).zero_mem]
      | add x y _ _ hx hy => simpa [Matrix.mul_add] using (constantSpace R).add_mem hx hy
      | smul c x _ hx => simpa [Matrix.mul_smul] using (constantSpace R).smul_mem c hx
    | zero => simp [(constantSpace R).zero_mem]
    | add x y _ _ hx hy => simpa [Matrix.add_mul] using (constantSpace R).add_mem hx hy
    | smul c x _ hx => simpa [Matrix.smul_mul] using (constantSpace R).smul_mem c hx
  · intro A B ha hb p q h; exact congrArg₂ (· * ·) (ha h) (hb h)
  · intro A ha p q h; exact congrArg star (ha (hr.transpose h))

/-- **Adjacency algebra of a coherent configuration.** For a partition of the ordered pairs,
its adjacency matrices span a coherent algebra if and only if the partition satisfies the
coherent-configuration axioms.

Source: M. Klin, Lecture 2 (2014), *Coherent configurations and coherent algebras*,
[slides 9–12](https://www.savbb.sk/conf/sschool/material/cc02.pdf#page=9) and Proposition 2.1,
slide 24. The empty case is proved here. -/
public theorem isCoherentConfiguration_iff_span [Fintype ι] [DecidableEq ι] (R : Setoid (ι × ι)) :
    IsCoherentConfiguration R ↔ IsCoherentAlgebra (span ℂ (range (relationMatrix R))) := by
  rw [basis_span]
  refine ⟨alg_of R, fun h ↦ ?_⟩
  simpa only [separate] using config_of (constantSpace R) h

/-- **Coherent-algebra correspondence.** A finite complex matrix subspace is a coherent algebra
exactly when it is spanned by the relation matrices of a unique coherent configuration on the
same points. The relation matrices are linearly independent, so they are a basis of the subspace.

Source: M. Klin, *Coherent configurations and coherent algebras*, Lecture 2, Summer School in
Coherent Configurations, Permutation Groups and Applications in Algebraic Graph Theory
(Nový Smokovec, 2014), [slides 4–12](https://www.savbb.sk/conf/sschool/material/cc02.pdf#page=4) and
[Proposition 2.1, slide 24](https://www.savbb.sk/conf/sschool/material/cc02.pdf#page=24).
Klin credits Weisfeiler and Leman for cellular algebras and Higman for coherent configurations
(slide 2; originals not read in full). Uniqueness up to relabeling and the empty case are proved
here. -/
public theorem isCoherentAlgebra_iff_existsUnique_configuration [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (Matrix ι ι ℂ)) : IsCoherentAlgebra W ↔
      ∃! R : Setoid (ι × ι), IsCoherentConfiguration R ∧
        LinearIndependent ℂ (relationMatrix R) ∧ span ℂ (range (relationMatrix R)) = W := by
  constructor
  · intro hw; refine ⟨entryClasses W, ⟨config_of W hw, independent _,
      (basis_span _).trans (recover W hw)⟩, ?_⟩
    rintro R ⟨_, _, h⟩; rw [basis_span] at h; rw [← h, separate]
  · rintro ⟨R, ⟨hr, _, h⟩, _⟩; rw [← h, basis_span]; exact alg_of R hr

private lemma basis_range {α : Type*} (W : Submodule ℂ (M ι)) (v : Module.Basis α ℂ W)
    (bits : ∀ k i j, (v k).val i j = 0 ∨ (v k).val i j = 1)
    (cover : ∀ i j, ∃! k, (v k).val i j = 1) :
    range (fun k ↦ (v k).val) = range (relationMatrix (entryClasses W)) := by
  classical
  let R := entryClasses W
  choose color hit unique using cover
  have color_eq (p q : ι × ι) : color p.1 p.2 = color q.1 q.2 ↔ R.r p q := by
    constructor
    · intro eq
      have vb (k) : atPair (v k).val p = atPair (v k).val q := by
        by_cases h : k = color p.1 p.2
        · exact (h ▸ hit p.1 p.2).trans ((h.trans eq) ▸ (hit q.1 q.2).symm)
        · have g : k ≠ color q.1 q.2 := eq ▸ h
          change (v k).val p.1 p.2 = (v k).val q.1 q.2
          rw [(bits k p.1 p.2).resolve_right (fun u ↦ h (unique _ _ k u)),
            (bits k q.1 q.2).resolve_right (fun u ↦ g (unique _ _ k u))]
      intro A hA
      let entry (p : ι × ι) : W →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ p.1 p.2).comp W.subtype
      exact LinearMap.congr_fun (v.ext fun k ↦ vb k : entry p = entry q) ⟨A, hA⟩
    · intro e
      apply unique _ _ _
      exact (e _ (v (color p.1 p.2)).property).symm.trans (hit p.1 p.2)
  have indicator (p : ι × ι) : (v (color p.1 p.2)).val = relationMatrix R (Quotient.mk R p) := by
    ext i j; change _ = if Quotient.mk R (i, j) = Quotient.mk R p then 1 else 0
    split_ifs with h
    · exact (color_eq (i, j) p).mpr (Quotient.exact h) ▸ hit i j
    · apply (bits _ i j).resolve_right
      intro h1; apply h; exact Quotient.sound ((color_eq (i, j) p).mp (unique i j _ h1).symm)
  apply Subset.antisymm
  · rintro _ ⟨k, rfl⟩
    have ex : ∃ i j, (v k).val i j = 1 := by
      by_contra! none; apply v.ne_zero k; apply Subtype.ext; ext i j
      exact (bits _ _ _).resolve_right (none i j)
    obtain ⟨i, j, h⟩ := ex; exact ⟨_, (indicator (i, j)).symm.trans (by rw [← unique i j k h])⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨color a.out.1 a.out.2, ?_⟩
    exact (indicator a.out).trans (congrArg (relationMatrix R) a.out_eq)

/-- **Uniqueness of the standard zero-one basis.** If two bases of the same complex matrix
subspace consist of zero-one matrices and each position belongs to exactly one support in each
basis, their sets of matrices agree. This is uniqueness up to relabeling, not uniqueness among
all vector-space bases.

Source: M. Klin, Lecture 2 (2014),
[slides 4–5](https://www.savbb.sk/conf/sschool/material/cc02.pdf#page=4), for the standard basis
on a finite point set. Uniqueness on an arbitrary point set, without assuming ordinary product
closure, is proved here. -/
public theorem standardBasis_range_unique {κ ν : Type*} (W : Submodule ℂ (Matrix ι ι ℂ))
    (b : Module.Basis κ ℂ W) (d : Module.Basis ν ℂ W)
    (hb : ∀ k i j, (b k).val i j = 0 ∨ (b k).val i j = 1)
    (hd : ∀ k i j, (d k).val i j = 0 ∨ (d k).val i j = 1)
    (cb : ∀ i j, ∃! k, (b k).val i j = 1) (cd : ∀ i j, ∃! k, (d k).val i j = 1) :
    range (fun k ↦ (b k).val) = range (fun k ↦ (d k).val) := by
  exact (basis_range W b hb cb).trans (basis_range W d hd cd).symm

end Matrix.Coherent
