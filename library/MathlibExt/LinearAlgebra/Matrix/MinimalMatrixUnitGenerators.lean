/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Perm.Fin

/-!
# Minimal matrix-unit generators

For a field and a finite vertex set of size $n\ge2$, the possible sizes of inclusion-minimal
sets of off-diagonal matrix units generating the full matrix algebra are the integers from $n$
through $2n-2$. Directed paths describe products of units, both with and without adjoining the
identity.
-/

namespace Matrix

/-- **Matrix units indexed by a set of arcs.** An arc $(i,j)$ specifies the matrix $E_{ij}$
with a single one in row $i$, column $j$ and zeros elsewhere.

Source: A. Kosyak, *Irreducibility criterion for the set of two matrices*,
[arXiv:0807.4696v2](https://arxiv.org/pdf/0807.4696v2#page=10) (2008), Lemma 12 and (11), p. 10,
encode sets of complex matrix units as directed graphs. The field-general set is defined here. -/
@[expose] public def unitsOnArcs (K : Type*) [Field K] {V : Type*} [DecidableEq V]
    (A : Finset (V × V)) : Set (Matrix V V K) :=
  (fun e : V × V => single e.1 e.2 (1 : K)) '' (A : Set (V × V))

namespace UnitGenerators

open Finset Relation

variable {V : Type*}

private abbrev Rel (A : Finset (V × V)) := fun i j => (i, j) ∈ A
private abbrev Reach (A : Finset (V × V)) := ReflTransGen (Rel A)
private abbrev Strong (A : Finset (V × V)) := ∀ i j, Reach A i j
private abbrev Minimal (A : Finset (V × V)) := Strong A ∧ ∀ B ⊆ A, Strong B → A ⊆ B
private abbrev NoLoop (A : Finset (V × V)) := ∀ i, (i, i) ∉ A

section AlgebraGeneration

variable (K : Type*) [Field K] [DecidableEq V] [Fintype V]

private theorem single_path {A : Finset (V × V)} {i j : V} (hp : TransGen (Rel A) i j) :
    single i j (1 : K) ∈ NonUnitalAlgebra.adjoin K (unitsOnArcs K A) := by
  have edge {a b : V} (h : Rel A a b) :
      single a b (1 : K) ∈ NonUnitalAlgebra.adjoin K (unitsOnArcs K A) :=
    NonUnitalAlgebra.subset_adjoin K ⟨(a, b), h, rfl⟩
  induction hp with
  | single h => exact edge h
  | tail _ h ih => simpa only [single_mul_single_same, one_mul] using mul_mem ih (edge h)

private abbrev Supported (R : V → V → Prop) (M : Matrix V V K) := ∀ i j, ¬R i j → M i j = 0

omit [DecidableEq V] in
private theorem supported_mul {R : V → V → Prop} (ht : ∀ {i j k}, R i j → R j k → R i k)
    {M N : Matrix V V K} (hm : Supported K R M) (hn : Supported K R N) : Supported K R (M * N) := by
  intro i j h; rw [Matrix.mul_apply]; apply sum_eq_zero; intro k _; change M i k * N k j = 0
  by_cases h₁ : R i k
  · rw [hn k j (fun h₂ => h (ht h₁ h₂)), mul_zero]
  · rw [hm i k h₁, zero_mul]

omit [Fintype V] in
private theorem supported_unit {R : V → V → Prop} {a b : V} (h : R a b) :
    Supported K R (single a b 1) := by
  intro i j hij; by_cases ha : a = i <;> by_cases hb : b = j <;> simp_all [single]

private def pathSpace (R : V → V → Prop) : Submodule K (Matrix V V K) where
  carrier := {M | Supported K R M}
  zero_mem' := by intro i j _; rfl
  add_mem' h g := fun i j e => by simp [Matrix.add_apply, h i j e, g i j e]
  smul_mem' c _ h := fun i j e => by simp [Matrix.smul_apply, h i j e]

private theorem nonunital_mem (A : Finset (V × V)) (M : Matrix V V K) :
    M ∈ NonUnitalAlgebra.adjoin K (unitsOnArcs K A) ↔ Supported K (TransGen (Rel A)) M := by
  let R := TransGen (Rel A)
  let T := (pathSpace K R).toNonUnitalSubalgebra (fun _ _ => supported_mul K TransGen.trans)
  constructor
  · apply NonUnitalAlgebra.adjoin_le (S := T) _
    rintro _ ⟨⟨a, b⟩, h, rfl⟩; exact supported_unit K (TransGen.single h)
  · intro h; rw [matrix_eq_sum_single M]; apply sum_mem; intro i _; apply sum_mem; intro j _
    by_cases e : R i j
    · have z : M i j • single i j (1 : K) ∈ NonUnitalAlgebra.adjoin K (unitsOnArcs K A) :=
        SMulMemClass.smul_mem (M i j) (single_path K e)
      simpa only [smul_single, smul_eq_mul, mul_one] using z
    · simp [h i j e]

private theorem unital_iff (A : Finset (V × V)) [Nontrivial V] :
    (Algebra.adjoin K (unitsOnArcs K A) = ⊤ ↔ Strong A) ∧
    (NonUnitalAlgebra.adjoin K (unitsOnArcs K A) = ⊤ ↔ Strong A) := by
  classical
  have hu : Algebra.adjoin K (unitsOnArcs K A) = ⊤ → Strong A := by
    let R := Reach A
    let T : Subalgebra K (Matrix V V K) := {
      __ := pathSpace K R
      mul_mem' := supported_mul K ReflTransGen.trans
      algebraMap_mem' c := by
        intro i j hij; have ne : i ≠ j := fun e => hij (e ▸ ReflTransGen.refl)
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, ne] }
    have ht : Algebra.adjoin K (unitsOnArcs K A) ≤ T := by
      apply Algebra.adjoin_le; rintro _ ⟨⟨a, b⟩, h, rfl⟩; exact supported_unit K (.single h)
    intro hall i j; rw [hall] at ht
    by_contra h
    have hh : Supported K R (single i j 1) := ht (show single i j (1 : K) ∈ ⊤ by trivial)
    have := hh i j h; simp at this
  have hn : Strong A → NonUnitalAlgebra.adjoin K (unitsOnArcs K A) = ⊤ := by
    intro hs; apply top_unique; intro M _; apply (nonunital_mem K A M).mpr; intro i j h
    have path {a b : V} (ne : a ≠ b) : TransGen (Rel A) a b :=
      (reflTransGen_iff_eq_or_transGen.mp (hs a b)).resolve_left ne.symm
    exfalso; apply h; by_cases e : i = j
    · subst j; obtain ⟨k, hk⟩ := exists_ne i; exact (path hk.symm).trans (path hk)
    · exact path e
  have hnu : NonUnitalAlgebra.adjoin K (unitsOnArcs K A) = ⊤ →
      Algebra.adjoin K (unitsOnArcs K A) = ⊤ := by
    intro h; apply top_unique; intro M htop; clear htop
    have hm : M ∈ NonUnitalAlgebra.adjoin K (unitsOnArcs K A) := h ▸ trivial
    induction hm using NonUnitalAlgebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | mul _ _ _ _ hx hy => exact mul_mem hx hy
    | smul r _ _ hx => exact SMulMemClass.smul_mem r hx
  exact ⟨⟨hu, hnu ∘ hn⟩, ⟨hu ∘ hnu, hn⟩⟩

end AlgebraGeneration

section Digraph

private theorem outgoing {A : Finset (V × V)} (hs : Strong A) [Nontrivial V] (i : V) :
    ∃ j, (i, j) ∈ A := by
  obtain ⟨k, hk⟩ := exists_ne i
  obtain ⟨j, h, _⟩ := ((hs i k).cases_head).resolve_left hk.symm
  exact ⟨j, h⟩

private theorem incoming {A : Finset (V × V)} (hs : Strong A) [Nontrivial V] (i : V) :
    ∃ j, (j, i) ∈ A := by
  obtain ⟨k, hk⟩ := exists_ne i
  cases hs k i with
  | refl => exact (hk rfl).elim
  | tail _ h => exact ⟨_, h⟩

private theorem reach_mono {A B : Finset (V × V)} (h : A ⊆ B) {i j : V} (p : Reach A i j) :
    Reach B i j := ReflTransGen.mono (fun _ _ he => h he) _ _ p

-- Grow the rooted out-tree one vertex at a time, adding just the arc that reaches it.
private theorem grow [Fintype V] (A : Finset (V × V)) (r : V)
    (rooted : ∀ x, Reach A r x) (C : Finset V) (B : Finset (V × V))
    (hr : r ∈ C) (hb : B ⊆ A) (hc : B.card < C.card) (hp : ∀ x ∈ C, Reach B r x) :
    ∃ T ⊆ A, T.card < Fintype.card V ∧ ∀ x, Reach T r x := by
  classical
  by_cases hall : C = univ
  · exact ⟨B, hb, by simpa [hall] using hc, fun x => hp x (hall ▸ mem_univ x)⟩
  have cross : ∃ i ∈ C, ∃ j ∉ C, (i, j) ∈ A := by
    by_contra! no
    apply hall; apply eq_univ_of_forall; intro x
    induction rooted x with
    | refl => exact hr
    | tail _ he ih => exact by_contra (fun hj => no _ ih _ hj he)
  obtain ⟨i, hi, j, hj, e⟩ := cross
  let C' := insert j C
  let B' := insert (i, j) B
  have hbc : B'.card < C'.card := by
    have h₁ := card_insert_le (i, j) B; have h₂ := card_insert_of_notMem hj
    change (insert (i, j) B).card < (insert j C).card; omega
  refine grow A r rooted C' B' (mem_insert_of_mem hr) (insert_subset e hb) hbc ?_
  intro x hx; rcases mem_insert.mp hx with rfl | hx
  · exact (reach_mono (subset_insert _ _) (hp i hi)).tail (mem_insert_self ..)
  · exact reach_mono (subset_insert _ _) (hp x hx)
termination_by Fintype.card V - C.card
decreasing_by
  classical
  have h₁ := card_insert_of_notMem hj; have h₂ := card_le_univ (insert j C); omega

private theorem rooted_sparse [Fintype V] (A : Finset (V × V)) (r : V)
    (hs : ∀ x, Reach A r x) : ∃ T ⊆ A, T.card < Fintype.card V ∧ ∀ x, Reach T r x :=
  by classical exact grow A r hs {r} ∅ (by simp) (empty_subset _) (by simp) (by
    intro x hx; obtain rfl := mem_singleton.mp hx; exact ReflTransGen.refl)

private def flip [DecidableEq V] (A : Finset (V × V)) := A.image Prod.swap

private theorem flip_mem [DecidableEq V] {A : Finset (V × V)} {i j : V} :
    (i, j) ∈ flip A ↔ (j, i) ∈ A := by
  simp only [flip, mem_image]; constructor
  · rintro ⟨⟨a, b⟩, h, e⟩; cases e; exact h
  · intro h; exact ⟨(j, i), h, rfl⟩

private theorem flip_path [DecidableEq V] {A : Finset (V × V)} {i j : V} :
    Reach (flip A) i j ↔ Reach A j i := by
  have he : Rel (flip A) = Function.swap (Rel A) := funext₂ fun _ _ => propext flip_mem
  change ReflTransGen (Rel (flip A)) i j ↔ _; rw [he, reflTransGen_swap]

private theorem bounds [Fintype V] [Nontrivial V] {A : Finset (V × V)}
    (h : Minimal A) : Fintype.card V ≤ A.card ∧ A.card ≤ 2 * Fintype.card V - 2 := by
  classical
  have cover : A.image Prod.fst = univ := by
    apply eq_univ_of_forall; intro i; obtain ⟨j, he⟩ := outgoing h.1 i
    exact mem_image.mpr ⟨(i, j), he, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [← card_univ, ← cover] using (card_image_le : (A.image Prod.fst).card ≤ _)
  let r : V := Classical.arbitrary V
  obtain ⟨T, hT, cT, pT⟩ := rooted_sparse A r (h.1 r)
  obtain ⟨U, hU, cU, pU⟩ := rooted_sparse (flip A) r (fun x => flip_path.mpr (h.1 x r))
  have hU' : flip U ⊆ A := by rintro ⟨i, j⟩ h; exact flip_mem.mp (hU (flip_mem.mp h))
  have hsub : A ⊆ T ∪ flip U := h.2 _ (union_subset hT hU') (fun i j =>
    (reach_mono subset_union_right (flip_path.mpr (pU i))).trans
      (reach_mono subset_union_left (pT j)))
  have h₁ := card_le_card hsub; have h₂ := card_union_le T (flip U)
  have h₃ : (flip U).card ≤ U.card := card_image_le; omega

private abbrev Petals (a b : ℕ) := Fin (a + 2) ⊕ Fin b

private abbrev cycleArc (a b : ℕ) (i : Fin (a + 2)) : Petals a b × Petals a b :=
  (.inl i, .inl (finRotate _ i))
private abbrev outward (a b : ℕ) (j : Fin b) : Petals a b × Petals a b := (.inl 0, .inr j)
private abbrev inward (a b : ℕ) (j : Fin b) : Petals a b × Petals a b := (.inr j, .inl 0)
private def flower (a b : ℕ) :=
  (univ.image (cycleArc a b) ∪ univ.image (outward a b)) ∪ univ.image (inward a b)

private theorem flowersize (a b : ℕ) : (flower a b).card = a + 2 + 2 * b := by
  classical
  have h₁ : Disjoint (univ.image (cycleArc a b)) (univ.image (outward a b)) := by
    simp [disjoint_left, cycleArc, outward]
  have h₂ : Disjoint (univ.image (cycleArc a b) ∪ univ.image (outward a b))
      (univ.image (inward a b)) := by simp [disjoint_left, cycleArc, outward, inward]
  rw [flower, card_union_of_disjoint h₂, card_union_of_disjoint h₁,
    card_image_of_injective _ (show Function.Injective (cycleArc a b) by
      intro i j h; simpa using h),
    card_image_of_injective _ (show Function.Injective (outward a b) by intro i j h; simpa using h),
    card_image_of_injective _ (show Function.Injective (inward a b) by intro i j h; simpa using h)]
  simp; omega

private theorem in_flower {a b : ℕ} {x y : Petals a b} : (x, y) ∈ flower a b ↔
    (∃ i, x = .inl i ∧ y = .inl (finRotate _ i)) ∨
    (x = .inl 0 ∧ ∃ j, y = .inr j) ∨ ((∃ j, x = .inr j) ∧ y = .inl 0) := by
  simp [flower, cycleArc, inward, outward, Prod.mk.injEq, eq_comm]

private theorem rot_ne {a : ℕ} (i : Fin (a + 2)) : finRotate (a + 2) i ≠ i := by
  apply Equiv.Perm.mem_support.mp; rw [support_finRotate]; exact mem_univ _

private theorem flower_ok (a b : ℕ) : NoLoop (flower a b) ∧ Minimal (flower a b) := by
  have cycle (i j : Fin (a + 2)) : Reach (flower a b) (.inl i) (.inl j) := by
    obtain ⟨k, hk⟩ := (isCycle_finRotate.sameCycle (rot_ne i) (rot_ne j)).exists_nat_pow_eq
    rw [← hk]; clear hk; induction k with
    | zero => exact .refl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.tail (in_flower.mpr
        (Or.inl ⟨_, rfl, rfl⟩))
  have strong : Strong (flower a b) := by
    have away (i : Petals a b) : Reach (flower a b) (.inl 0) i := by
      cases i with
      | inl i => exact cycle 0 i
      | inr j => exact .single (in_flower.mpr (Or.inr (Or.inl ⟨rfl, j, rfl⟩)))
    have toward (i : Petals a b) : Reach (flower a b) i (.inl 0) := by
      cases i with
      | inl i => exact cycle i 0
      | inr j => exact .single (in_flower.mpr (Or.inr (Or.inr ⟨⟨j, rfl⟩, rfl⟩)))
    exact fun i j => (toward i).trans (away j)
  refine ⟨?_, strong, ?_⟩
  · rintro (i | j) h <;> simp [in_flower, eq_comm] at h
  · intro B hB hs
    have out (i : Petals a b) := outgoing hs i
    have inc (i : Petals a b) := incoming hs i
    rintro ⟨x, y⟩ he
    rcases in_flower.mp he with ⟨i, rfl, rfl⟩ | ⟨rfl, j, rfl⟩ | ⟨⟨j, rfl⟩, rfl⟩
    · by_cases hi : i = 0
      · subst i; obtain ⟨v, hv⟩ := inc (.inl (finRotate _ 0))
        have : v = .inl 0 := by
          rcases in_flower.mp (hB hv) with ⟨k, rfl, hh⟩ | ⟨_, j, hh⟩ | ⟨_, hh⟩
          · exact congrArg Sum.inl ((finRotate _).injective (Sum.inl.inj hh)).symm
          · cases hh
          · exact (rot_ne 0 (Sum.inl.inj hh)).elim
        simpa only [this] using hv
      · obtain ⟨v, hv⟩ := out (.inl i)
        have : v = .inl (finRotate _ i) := by simpa [in_flower, hi] using hB hv
        simpa only [this] using hv
    · obtain ⟨v, hv⟩ := inc (.inr j)
      have : v = .inl 0 := by simpa [in_flower] using hB hv
      simpa only [this] using hv
    · obtain ⟨v, hv⟩ := out (.inr j)
      have : v = .inl 0 := by simpa [in_flower] using hB hv
      simpa only [this] using hv

private def rename {W : Type*} (e : V ≃ W) (A : Finset (V × V)) :=
  A.map (e.prodCongr e).toEmbedding

private theorem rename_mem {W : Type*} (e : V ≃ W) (A : Finset (V × V)) (i j : V) :
    (e i, e j) ∈ rename e A ↔ (i, j) ∈ A := by
  exact Finset.mem_map' (a := (i, j)) (s := A) (e.prodCongr e).toEmbedding

private theorem rename_strong {W : Type*} (e : V ≃ W) (A : Finset (V × V)) :
    Strong (rename e A) ↔ Strong A := by
  constructor
  · intro hs i j; have h := ReflTransGen.lift e.symm (r := Rel (rename e A)) (p := Rel A)
      (fun a b he => (rename_mem e A (e.symm a) (e.symm b)).mp (by simpa using he))
      _ _ (hs (e i) (e j))
    simpa [Function.onFun] using h
  · intro hs i j; have h := ReflTransGen.lift e (r := Rel A) (p := Rel (rename e A))
      (fun a b => (rename_mem e A a b).mpr) _ _ (hs (e.symm i) (e.symm j))
    simpa [Function.onFun] using h

private theorem realize {n m : ℕ} (hn : 2 ≤ n) (lo : n ≤ m) (hi : m ≤ 2 * n - 2) :
    ∃ A : Finset (Fin n × Fin n), NoLoop A ∧ Minimal A ∧ A.card = m := by
  let b := m - n
  let a := n - 2 - b
  have hc : a + 2 + b = n := by dsimp [a, b]; omega
  let e : Petals a b ≃ Fin n := Fintype.equivFinOfCardEq (by simpa [Petals] using hc)
  let A := flower a b
  obtain ⟨hnl, hs, hm⟩ := flower_ok a b
  refine ⟨rename e A, ?_, ⟨(rename_strong e A).2 hs, ?_⟩, ?_⟩
  · intro i h; exact hnl (e.symm i) ((rename_mem e A _ _).mp (by simpa using h))
  · intro B hB hsB
    let T := rename e.symm B
    have hT : T ⊆ A := by
      rintro ⟨i, j⟩ h; apply (rename_mem e A i j).mp; apply hB
      apply (rename_mem e.symm B (e i) (e j)).mp; simpa using h
    have back := hm T hT ((rename_strong e.symm B).2 hsB)
    rintro ⟨i, j⟩ hij
    have h := back ((rename_mem e A (e.symm i) (e.symm j)).mp (by simpa using hij))
    exact (rename_mem e.symm B i j).mp h
  · rw [rename, card_map, show A = flower a b from rfl, flowersize]; dsimp [a, b]; omega

end Digraph

end UnitGenerators

open Finset Relation UnitGenerators

/-- **Algebra of matrix units along directed walks.** Without adjoining an identity, the
generated algebra is the linear span of the matrix units indexed by endpoints of directed walks
of positive length. A walk may return to its starting vertex: $E_{ij}E_{ji}=E_{ii}$. A walk of
length zero contributes no unit. With at least two vertices, unital and nonunital generation
of the full matrix algebra are both equivalent to strong connectivity.

Source: A. Kosyak, *Irreducibility criterion for the set of two matrices*,
[arXiv:0807.4696v2](https://arxiv.org/pdf/0807.4696v2#page=11) (2008), Lemma 16 and
(13)–(14), p. 11, give the path-product criterion for complex matrix units. The span
formulation and the equivalence of generation conventions over any field are proved here. -/
public theorem matrixUnit_adjoin_path_span (K : Type*) [Field K] {V : Type*} [DecidableEq V]
    [Fintype V] [Nontrivial V] (A : Finset (V × V)) :
    let R := fun i j => (i, j) ∈ A
    let G := unitsOnArcs K A
    let paths := {e : V × V | TransGen R e.1 e.2}
    (NonUnitalAlgebra.adjoin K G).toSubmodule =
      Submodule.span K ((fun e : V × V => single e.1 e.2 (1 : K)) '' paths) ∧
    (Algebra.adjoin K G = ⊤ ↔ ∀ i j, ReflTransGen R i j) ∧
      (NonUnitalAlgebra.adjoin K G = ⊤ ↔ ∀ i j, ReflTransGen R i j) := by
  refine ⟨le_antisymm ?_ ?_, unital_iff K A⟩
  · intro M hM; have h := (nonunital_mem K A M).mp hM
    rw [matrix_eq_sum_single M]; apply Submodule.sum_mem; intro i _; apply Submodule.sum_mem
    intro j _; by_cases hp : TransGen (Rel A) i j
    · have hs : single i j (1 : K) ∈ Submodule.span K
          ((fun e : V × V => single e.1 e.2 (1 : K)) '' {e | TransGen (Rel A) e.1 e.2}) :=
        Submodule.subset_span ⟨(i, j), hp, rfl⟩
      simpa only [smul_single, smul_eq_mul, mul_one] using Submodule.smul_mem _ (M i j) hs
    · simp [h i j hp]
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨i, j⟩, hp, rfl⟩; exact single_path K hp

/-- **Inclusion-minimal off-diagonal matrix-unit generators.** The arcs contain no loops;
their matrix units generate the full unital algebra over $K$, and no proper subset does.
Minimality here means irredundancy, not minimum cardinality.

Source: A. Kosyak, *Irreducibility criterion for the set of two matrices*,
[arXiv:0807.4696v2](https://arxiv.org/pdf/0807.4696v2#page=10) (2008), Lemma 12 and (11), p. 10,
use minimal sets of complex matrix-unit generators. The field-general predicate is defined
here. -/
@[expose] public def IsMinimalUnitGenerating (K : Type*) [Field K] {V : Type*} [DecidableEq V]
    [Fintype V] (A : Finset (V × V)) : Prop :=
  (∀ i, (i, i) ∉ A) ∧ Algebra.adjoin K (unitsOnArcs K A) = ⊤ ∧
    ∀ B ⊆ A, Algebra.adjoin K (unitsOnArcs K B) = ⊤ → A ⊆ B

/-- **Minimal matrix-unit generators and minimal strong connectivity.** On at least two
vertices a loopless set of arcs indexes inclusion-minimal algebra generators precisely when
its digraph is strongly connected and no proper subset of its arcs remains strongly connected.

Source: A. Kosyak, *Irreducibility criterion for the set of two matrices*,
[arXiv:0807.4696v2](https://arxiv.org/pdf/0807.4696v2#page=10) (2008), Lemma 12 and (11), p. 10,
state this for complex matrix units. The arbitrary-field version is proved here. -/
public theorem isMinimalUnitGenerating_iff_minimallyStrong (K : Type*) [Field K] {V : Type*}
    [DecidableEq V] [Fintype V] [Nontrivial V] (A : Finset (V × V)) :
    let connected (B : Finset (V × V)) := ∀ i j, ReflTransGen (fun x y => (x, y) ∈ B) i j
    IsMinimalUnitGenerating K A ↔ (∀ i, (i, i) ∉ A) ∧ connected A ∧
      ∀ B ⊆ A, connected B → A ⊆ B := by
  have he (B : Finset (V × V)) : Algebra.adjoin K (unitsOnArcs K B) = ⊤ ↔ Strong B :=
    (unital_iff K B).1
  simp only [IsMinimalUnitGenerating, he]

/-- **Possible sizes of minimal matrix-unit generators.** For $n\ge2$ over any field, an
inclusion-minimal set of off-diagonal matrix units generating $M_n$ has size at least $n$ and
at most $2n-2$. Conversely, every integer in that interval occurs.

Source: A. Kosyak, *Irreducibility criterion for the set of two matrices*,
[arXiv:0807.4696v2](https://arxiv.org/pdf/0807.4696v2#page=10) (2008), Lemma 12 and (11), p. 10,
identify minimal generating sets with minimal strongly connected digraphs over the complex
numbers and illustrate the case $n=3$. The exact size range over arbitrary fields is derived
here. -/
public theorem exists_minimalUnitGenerating_card_iff (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (m : ℕ) : (∃ A : Finset (Fin n × Fin n), IsMinimalUnitGenerating K A ∧ A.card = m) ↔
    n ≤ m ∧ m ≤ 2 * n - 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have equiv (A : Finset (Fin n × Fin n)) : IsMinimalUnitGenerating K A ↔ NoLoop A ∧ Minimal A :=
    isMinimalUnitGenerating_iff_minimallyStrong K A
  constructor
  · rintro ⟨A, h, rfl⟩; simpa only [Fintype.card_fin] using bounds ((equiv A).mp h).2
  · rintro ⟨h₁, h₂⟩; obtain ⟨A, hnl, hm, hc⟩ := realize hn h₁ h₂
    exact ⟨A, (equiv A).mpr ⟨hnl, hm⟩, hc⟩

end Matrix
