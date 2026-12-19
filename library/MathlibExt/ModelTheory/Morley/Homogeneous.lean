/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic
public import MathlibExt.ModelTheory.Morley.ElementaryChain
import Mathlib.Data.Set.Finite.Range

/-!
# Homogeneous structures and the back-and-forth method

A structure `M` is $\aleph_0$-homogeneous if every partial elementary map between finite tuples
of `M` extends by one point: whenever the tuples `a` and `b` of `M` have the same type, for every
`c` there is `d` such that $(a, c)$ and $(b, d)$ have the same type (N. Ramsey, *Morley's
Categoricity Theorem*, UChicago VIGRE REU 2010, Definition 3.6 with $\kappa = \aleph_0$; D. Marker,
*Model Theory: An Introduction*, 2002, §4.2). Two countable nonempty $\aleph_0$-homogeneous
structures realizing the same types of finite tuples are isomorphic, by a back-and-forth argument
(Ramsey, Theorem 3.7; Marker, §4.2). The isomorphism can moreover be chosen to extend any given
finite partial elementary map; Ramsey's Theorem 3.7 does not state this extension.

We work in an arbitrary language: the results are applied both to models of a theory and to
pairs of models in the language of pairs. Finite partial elementary maps are handled as finite
elementary relations (`FirstOrder.Language.IsElementaryRel`).

## Main definitions

* `FirstOrder.Language.SameType L a b`: the tuples `a` of `M` and `b` of `N` satisfy the same
  formulas.
* `FirstOrder.Language.formulaType L a`: the set of formulas satisfied by `a`, and
  `FirstOrder.Language.realizedFormulaTypes L M n`: the set of types of `n`-tuples realized in
  `M`.
* `FirstOrder.Language.IsAleph0Homogeneous L M`: `M` is $\aleph_0$-homogeneous.

## Main results

* `FirstOrder.Language.sameType_iff_typeOf_eq`: in models of a theory `T`, tuples have the same
  type iff they have the same complete type in Mathlib's sense.
* `FirstOrder.Language.isElementaryRel_iff_sameType`: a relation is elementary iff related tuples
  have the same type.
* `FirstOrder.Language.IsAleph0Homogeneous.exists_equiv_comp_eq`: two countable nonempty
  $\aleph_0$-homogeneous structures realizing the same types are isomorphic by an isomorphism
  extending a given finite partial elementary map (Ramsey, Theorem 3.7, states the isomorphism
  only; Marker, §4.2).
* `FirstOrder.Language.IsAleph0Homogeneous.nonempty_equiv`: the same without a prescribed map
  (Ramsey, Theorem 3.7).
* `FirstOrder.Language.ElementaryChain.IsUnion.isAleph0Homogeneous`,
  `FirstOrder.Language.ElementaryChain.IsUnion.realizedFormulaTypes_eq`: for an elementary chain
  indexed by a nonempty directed preorder, the union of $\aleph_0$-homogeneous stages is
  $\aleph_0$-homogeneous, and if every stage realizes exactly the types realized in a structure
  `Q`, so does the union.

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU 2010, §§3–4.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  §4.2.
-/

@[expose] public section

universe u v w w' w''

open Set

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
  {P : Type w''} [L.Structure P]

/-! ### Types of tuples -/

section SameType

variable (L) in
/-- The tuples `a` of `M` and `b` of `N` have the same type: they satisfy the same formulas. -/
def SameType {α : Type*} (a : α → M) (b : α → N) : Prop :=
  ∀ φ : L.Formula α, φ.Realize a ↔ φ.Realize b

variable {α : Type*}

namespace SameType

@[refl]
theorem refl (a : α → M) : L.SameType a a := fun _ => Iff.rfl

@[symm]
theorem symm {a : α → M} {b : α → N} (h : L.SameType a b) : L.SameType b a :=
  fun φ => (h φ).symm

theorem trans {a : α → M} {b : α → N} {c : α → P} (h₁ : L.SameType a b)
    (h₂ : L.SameType b c) : L.SameType a c :=
  fun φ => (h₁ φ).trans (h₂ φ)

/-- Re-indexing tuples of the same type gives tuples of the same type. -/
theorem comp {β : Type*} {a : α → M} {b : α → N} (h : L.SameType a b) (σ : β → α) :
    L.SameType (a ∘ σ) (b ∘ σ) := fun φ => by
  rw [← Formula.realize_relabel, ← Formula.realize_relabel]
  exact h _

end SameType

/-- A tuple and its image under an elementary embedding have the same type. -/
theorem ElementaryEmbedding.sameType (f : M ↪ₑ[L] N) (a : α → M) : L.SameType a (f ∘ a) :=
  fun φ => (f.map_formula φ a).symm

/-- Elementary embeddings preserve and reflect equality of types. -/
theorem ElementaryEmbedding.sameType_comp_iff (f : M ↪ₑ[L] N) {a b : α → M} :
    L.SameType (f ∘ a) (f ∘ b) ↔ L.SameType a b :=
  ⟨fun h => ((f.sameType a).trans h).trans (f.sameType b).symm,
    fun h => ((f.sameType a).symm.trans h).trans (f.sameType b)⟩

/-- Tuples $(a, c)$ and $(b, d)$ of the same type, written with `Sum.elim`, have the same type
written with `Fin.snoc`. -/
theorem SameType.snoc_of_elim {n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : M} {d : N}
    (h : L.SameType (Sum.elim a fun _ : Unit => c) (Sum.elim b fun _ : Unit => d)) :
    L.SameType (Fin.snoc a c : Fin (n + 1) → M) (Fin.snoc b d : Fin (n + 1) → N) := by
  have := h.comp (Fin.snoc Sum.inl (Sum.inr ()) : Fin (n + 1) → Fin n ⊕ Unit)
  rwa [Fin.comp_snoc, Fin.comp_snoc, Sum.elim_comp_inl, Sum.elim_comp_inl] at this

/-- A tuple and its image under an isomorphism have the same type. -/
theorem Equiv.sameType (f : M ≃[L] N) (a : α → M) : L.SameType a (f ∘ a) :=
  f.toElementaryEmbedding.sameType a

/-- If `a` in `M` and `b` in `N` have the same type, then for a finite tuple `c`, every finite set
of formulas satisfied by $(a, c)$ in `M` is satisfied by $(b, d)$ in `N` for some `d`. -/
theorem SameType.exists_forall_realize {L : Language.{u, v}} {M N : Type*} [L.Structure M]
    [L.Structure N] {α β : Type*} [Finite β] {a : α → M} {b : α → N} (h : L.SameType a b)
    (c : β → M) (F : Finset (L.Formula (α ⊕ β))) (hF : ∀ ψ ∈ F, ψ.Realize (Sum.elim a c)) :
    ∃ d : β → N, ∀ ψ ∈ F, ψ.Realize (Sum.elim b d) := by
  let χ : L.Formula α := Formula.iExs β (Formula.iInf fun ψ : F => ψ.1)
  have hχ : χ.Realize a := Formula.realize_iExs.2 ⟨c, Formula.realize_iInf.2 fun ψ => hF ψ.1 ψ.2⟩
  obtain ⟨d, hd⟩ := Formula.realize_iExs.1 ((h χ).1 hχ)
  exact ⟨d, fun ψ hψ => Formula.realize_iInf.1 hd ⟨ψ, hψ⟩⟩

/-- In models of a theory `T`, two tuples have the same type iff they have the same complete type
`T.typeOf` in Mathlib's sense. -/
theorem sameType_iff_typeOf_eq {T : L.Theory} [Nonempty M] [M ⊨ T] [Nonempty N] [N ⊨ T]
    {a : α → M} {b : α → N} : L.SameType a b ↔ T.typeOf a = T.typeOf b := by
  refine ⟨fun h => SetLike.ext fun ψ => ?_, fun h φ => ?_⟩
  · rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
    exact h _
  · have := SetLike.ext_iff.1 h (Formula.equivSentence φ)
    rwa [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf,
      _root_.Equiv.symm_apply_apply] at this

variable (L) in
/-- The type of the tuple `a`: the set of formulas it satisfies. Unlike Mathlib's
`FirstOrder.Language.Theory.typeOf`, a complete type of a fixed theory, it compares tuples in
arbitrary structures: `formulaType a = formulaType b` is `SameType a b`, and
`sameType_iff_typeOf_eq` relates the two notions in models of a theory. -/
def formulaType (a : α → M) : Set (L.Formula α) :=
  {φ | φ.Realize a}

@[simp]
theorem mem_formulaType {a : α → M} {φ : L.Formula α} : φ ∈ L.formulaType a ↔ φ.Realize a :=
  Iff.rfl

theorem formulaType_eq_formulaType_iff {a : α → M} {b : α → N} :
    L.formulaType a = L.formulaType b ↔ L.SameType a b :=
  Set.ext_iff

variable (L M) in
/-- The types of `n`-tuples realized in `M`. This is the image of Mathlib's
`FirstOrder.Language.Theory.realizedTypes` under the identification of complete types with
`formulaType` (`sameType_iff_typeOf_eq`); it needs no ambient theory. -/
def realizedFormulaTypes (n : ℕ) : Set (Set (L.Formula (Fin n))) :=
  Set.range (L.formulaType (M := M))

theorem realizedFormulaTypes_subset_iff {n : ℕ} :
    L.realizedFormulaTypes M n ⊆ L.realizedFormulaTypes N n ↔
      ∀ a : Fin n → M, ∃ b : Fin n → N, L.SameType a b := by
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h ⟨a, rfl⟩
    exact ⟨b, formulaType_eq_formulaType_iff.1 hb.symm⟩
  · rintro h _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := h a
    exact ⟨b, formulaType_eq_formulaType_iff.2 hb.symm⟩

theorem exists_sameType_of_realizedFormulaTypes_subset {n : ℕ}
    (h : L.realizedFormulaTypes M n ⊆ L.realizedFormulaTypes N n) (a : Fin n → M) :
    ∃ b : Fin n → N, L.SameType a b :=
  realizedFormulaTypes_subset_iff.1 h a

/-- An elementary embedding `M ↪ₑ[L] N` shows that every type realized in `M` is realized in
`N`. -/
theorem ElementaryEmbedding.realizedFormulaTypes_subset (f : M ↪ₑ[L] N) (n : ℕ) :
    L.realizedFormulaTypes M n ⊆ L.realizedFormulaTypes N n :=
  realizedFormulaTypes_subset_iff.2 fun a => ⟨f ∘ a, f.sameType a⟩

/-- Isomorphic structures realize the same types. -/
theorem Equiv.realizedFormulaTypes_eq (f : M ≃[L] N) (n : ℕ) :
    L.realizedFormulaTypes M n = L.realizedFormulaTypes N n :=
  (f.toElementaryEmbedding.realizedFormulaTypes_subset n).antisymm
    (f.symm.toElementaryEmbedding.realizedFormulaTypes_subset n)

end SameType

/-! ### Homogeneous structures -/

section Homogeneous

variable (L M) in
/-- `M` is $\aleph_0$-homogeneous: whenever the finite tuples `a` and `b` of `M` have the same
type, every `c` has a partner `d` such that $(a, c)$ and $(b, d)$ have the same type. This is
Ramsey's Definition 3.6 (REU 2010) with $\kappa = \aleph_0$, the notion of Marker, §4.2; Ramsey's
unqualified "homogeneous" means $|M|$-homogeneous. -/
def IsAleph0Homogeneous : Prop :=
  ∀ (n : ℕ) (a b : Fin n → M), L.SameType a b → ∀ c : M, ∃ d : M,
    L.SameType (Fin.snoc a c : Fin (n + 1) → M) (Fin.snoc b d : Fin (n + 1) → M)

/-- $\aleph_0$-homogeneity is invariant under isomorphism. -/
theorem IsAleph0Homogeneous.of_equiv (h : L.IsAleph0Homogeneous M) (f : M ≃[L] N) :
    L.IsAleph0Homogeneous N := by
  intro n a b hab c
  have hab' : L.SameType (f.symm ∘ a) (f.symm ∘ b) := by
    rw [← f.toElementaryEmbedding.sameType_comp_iff]
    convert hab using 1 <;> funext i <;> simp
  obtain ⟨d, hd⟩ := h n _ _ hab' (f.symm c)
  refine ⟨f d, ?_⟩
  have hd' := f.toElementaryEmbedding.sameType_comp_iff.2 hd
  rw [Fin.comp_snoc, Fin.comp_snoc] at hd'
  convert hd' using 2 <;> simp [Function.comp_def]

theorem Equiv.isAleph0Homogeneous_iff (f : M ≃[L] N) :
    L.IsAleph0Homogeneous M ↔ L.IsAleph0Homogeneous N :=
  ⟨fun h => h.of_equiv f, fun h => h.of_equiv f.symm⟩

end Homogeneous

/-! ### Elementary relations and types -/

section ElementaryRel

variable {G : Set (M × N)}

/-- Tuples of pairs from an elementary relation have coordinates of the same type. -/
theorem IsElementaryRel.sameType (hG : L.IsElementaryRel G) {α : Type*} [Finite α]
    (t : α → M × N) (ht : ∀ i, t i ∈ G) : L.SameType (Prod.fst ∘ t) (Prod.snd ∘ t) :=
  fun φ => hG.realize_iff φ t ht

/-- A relation is elementary iff related finite tuples have the same type. -/
theorem isElementaryRel_iff_sameType :
    L.IsElementaryRel G ↔ ∀ (n : ℕ) (t : Fin n → M × N), (∀ i, t i ∈ G) →
      L.SameType (Prod.fst ∘ t) (Prod.snd ∘ t) :=
  ⟨fun hG _ t ht => hG.sameType t ht, fun h n φ t ht => h n t ht φ⟩

/-- The relation $\{(a_i, b_i)\}$ given by two tuples of the same type is elementary. -/
theorem SameType.isElementaryRel_range {α : Type*} {a : α → M} {b : α → N}
    (hab : L.SameType a b) : L.IsElementaryRel (Set.range fun i => (a i, b i)) := by
  intro n φ t ht
  choose σ hσ using ht
  have h := hab.comp σ φ
  convert h using 2 <;> funext i <;> simp [← hσ i]

/-- Two finite tuples have the same type iff the relation $\{(a_i, b_i)\}$ is elementary. -/
theorem sameType_iff_isElementaryRel_range {α : Type*} [Finite α] {a : α → M} {b : α → N} :
    L.SameType a b ↔ L.IsElementaryRel (Set.range fun i => (a i, b i)) :=
  ⟨SameType.isElementaryRel_range, fun h => h.sameType (fun i => (a i, b i)) fun i => ⟨i, rfl⟩⟩

end ElementaryRel

/-! ### Back and forth -/

section BackAndForth

namespace IsElementaryRel

variable {G : Set (M × N)}

/-- **The forth step** of the back-and-forth method (Ramsey, REU 2010, proof of Theorem 3.7):
if `N` is $\aleph_0$-homogeneous and realizes every type realized in `M`, a finite elementary
relation extends to any given point of `M`. -/
theorem exists_forth (hN : L.IsAleph0Homogeneous N)
    (hMN : ∀ (n : ℕ) (a : Fin n → M), ∃ b : Fin n → N, L.SameType a b)
    (hG : L.IsElementaryRel G) (hfin : G.Finite) (m : M) :
    ∃ d : N, L.IsElementaryRel (insert (m, d) G) := by
  have := hfin.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  let a : Fin k → M := fun i => (e.symm i).1.1
  let b : Fin k → N := fun i => (e.symm i).1.2
  have hab : L.SameType a b := hG.sameType (fun i => (e.symm i).1) fun i => (e.symm i).2
  obtain ⟨b', hb'⟩ := hMN (k + 1) (Fin.snoc a m)
  have h₁ : L.SameType (Fin.init b') b := by
    have h₀ := hb'.comp Fin.castSucc
    rw [Fin.snoc_comp_castSucc] at h₀
    exact h₀.symm.trans hab
  obtain ⟨d, hd⟩ := hN k _ _ h₁ (b' (Fin.last k))
  rw [Fin.snoc_init_self] at hd
  have hsnoc : L.SameType (Fin.snoc a m : Fin (k + 1) → M) (Fin.snoc b d : Fin (k + 1) → N) :=
    hb'.trans hd
  refine ⟨d, fun n φ t ht => ?_⟩
  classical
  let σ : Fin n → Fin (k + 1) := fun i =>
    if h : t i ∈ G then Fin.castSucc (e ⟨_, h⟩) else Fin.last k
  have key : ∀ i, t i = ((Fin.snoc a m : Fin (k + 1) → M) (σ i),
      (Fin.snoc b d : Fin (k + 1) → N) (σ i)) := by
    intro i
    by_cases h : t i ∈ G
    · simp [σ, h, a, b]
    · simp only [σ, h, dite_false, Fin.snoc_last]
      exact (ht i).resolve_right h
  have := hsnoc.comp σ φ
  convert this using 2 <;> funext i <;> simp [key i]

/-- **The back step** of the back-and-forth method: if `M` is $\aleph_0$-homogeneous and realizes
every type realized in `N`, a finite elementary relation extends to any given point of `N`. -/
theorem exists_back (hM : L.IsAleph0Homogeneous M)
    (hNM : ∀ (n : ℕ) (b : Fin n → N), ∃ a : Fin n → M, L.SameType b a)
    (hG : L.IsElementaryRel G) (hfin : G.Finite) (n : N) :
    ∃ c : M, L.IsElementaryRel (insert (c, n) G) := by
  obtain ⟨c, hc⟩ := hG.swap.exists_forth hM hNM
    (hfin.preimage Prod.swap_injective.injOn) n
  refine ⟨c, ?_⟩
  convert hc.swap using 1
  ext ⟨x, y⟩
  simp [and_comm]

end IsElementaryRel

/-- **Back and forth** (Ramsey, REU 2010, Theorem 3.7, states the isomorphism; the extension of a
given finite partial elementary map is not stated there; Marker, §4.2): two countable nonempty
$\aleph_0$-homogeneous structures realizing the same types of finite tuples are isomorphic, by an
isomorphism extending any given finite partial elementary map $a \mapsto b$. -/
theorem IsAleph0Homogeneous.exists_equiv_comp_eq [Countable M] [Countable N] [Nonempty M]
    [Nonempty N] (hM : L.IsAleph0Homogeneous M) (hN : L.IsAleph0Homogeneous N)
    (hMN : ∀ n, L.realizedFormulaTypes M n = L.realizedFormulaTypes N n)
    {α : Type*} [Finite α] {a : α → M} {b : α → N} (hab : L.SameType a b) :
    ∃ e : M ≃[L] N, e ∘ a = b := by
  have h₁ : ∀ (n : ℕ) (a : Fin n → M), ∃ b : Fin n → N, L.SameType a b :=
    fun n => realizedFormulaTypes_subset_iff.1 (hMN n).le
  have h₂ : ∀ (n : ℕ) (b : Fin n → N), ∃ a : Fin n → M, L.SameType b a :=
    fun n => realizedFormulaTypes_subset_iff.1 (hMN n).ge
  obtain ⟨fm, hfm⟩ := exists_surjective_nat M
  obtain ⟨fn, hfn⟩ := exists_surjective_nat N
  let S := {G : Set (M × N) // G.Finite ∧ L.IsElementaryRel G}
  have forth : ∀ (G : S) (m : M), ∃ d, L.IsElementaryRel (insert (m, d) G.1) :=
    fun G m => G.2.2.exists_forth hN h₁ G.2.1 m
  have back : ∀ (G : S) (n : N), ∃ c, L.IsElementaryRel (insert (c, n) G.1) :=
    fun G n => G.2.2.exists_back hM h₂ G.2.1 n
  choose F hF using forth
  choose B hB using back
  -- at step `k`, first add `fm k` to the domain, then `fn k` to the range
  let step : ℕ → S → S := fun k G =>
    let G₁ : S := ⟨insert (fm k, F G (fm k)) G.1, G.2.1.insert _, hF G (fm k)⟩
    ⟨insert (B G₁ (fn k), fn k) G₁.1, G₁.2.1.insert _, hB G₁ (fn k)⟩
  let G₀ : S := ⟨Set.range fun i => (a i, b i), Set.finite_range _, hab.isElementaryRel_range⟩
  let seq : ℕ → S := fun k => Nat.rec G₀ (fun k G => step k G) k
  have hseq : ∀ k, seq (k + 1) = step k (seq k) := fun k => rfl
  have hmono : Monotone fun k => (seq k).1 := monotone_nat_of_le_succ fun k => by
    rw [hseq]
    exact (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have hU := IsElementaryRel.iUnion hmono.directed_le fun k => (seq k).2.2
  have htot : ∀ m, ∃ n, (m, n) ∈ ⋃ k, (seq k).1 := fun m => by
    obtain ⟨k, rfl⟩ := hfm m
    exact ⟨_, Set.mem_iUnion.2 ⟨k + 1, by
      rw [hseq]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩⟩
  have hsurj : ∀ n, ∃ m, (m, n) ∈ ⋃ k, (seq k).1 := fun n => by
    obtain ⟨k, rfl⟩ := hfn n
    exact ⟨_, Set.mem_iUnion.2 ⟨k + 1, by rw [hseq]; exact Set.mem_insert _ _⟩⟩
  obtain ⟨e, he⟩ := hU.exists_equiv htot hsurj
  exact ⟨e, funext fun i => hU.eq_of_mem (he (a i)) (Set.mem_iUnion.2 ⟨0, ⟨i, rfl⟩⟩)⟩

/-- **Back and forth** (Ramsey, REU 2010, Theorem 3.7): two countable nonempty
$\aleph_0$-homogeneous structures realizing the same types of finite tuples are isomorphic. -/
theorem IsAleph0Homogeneous.nonempty_equiv [Countable M] [Countable N] [Nonempty M] [Nonempty N]
    (hM : L.IsAleph0Homogeneous M) (hN : L.IsAleph0Homogeneous N)
    (hMN : ∀ n, L.realizedFormulaTypes M n = L.realizedFormulaTypes N n) :
    Nonempty (M ≃[L] N) := by
  obtain ⟨b, hb⟩ := exists_sameType_of_realizedFormulaTypes_subset (hMN 0).le Fin.elim0
  obtain ⟨e, -⟩ := hM.exists_equiv_comp_eq hN hMN hb
  exact ⟨e⟩

end BackAndForth

/-! ### Unions of chains -/

namespace ElementaryChain

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {C : ElementaryChain.{u, v, w} L ι} {g : ∀ i, C.obj i ↪[L] P}

/-- The union of an elementary chain, indexed by a directed preorder, of $\aleph_0$-homogeneous
structures is $\aleph_0$-homogeneous (Ramsey, REU 2010, proof of Theorem 4.9). -/
theorem IsUnion.isAleph0Homogeneous (hg : C.IsUnion g)
    (h : ∀ i, L.IsAleph0Homogeneous (C.obj i)) : L.IsAleph0Homogeneous P := by
  intro n a b hab c
  obtain ⟨i, y, hy⟩ := hg.exists_comp_eq (Sum.elim a (Sum.elim b fun _ : Unit => c))
  let E := hg.toElementaryEmbedding i
  let a' : Fin n → C.obj i := y ∘ Sum.inl
  let b' : Fin n → C.obj i := y ∘ Sum.inr ∘ Sum.inl
  have ha : E ∘ a' = a := funext fun k => congrFun hy (Sum.inl k)
  have hb : E ∘ b' = b := funext fun k => congrFun hy (Sum.inr (Sum.inl k))
  have hc : E (y (Sum.inr (Sum.inr ()))) = c := congrFun hy (Sum.inr (Sum.inr ()))
  have hab' : L.SameType a' b' := E.sameType_comp_iff.1 (by rw [ha, hb]; exact hab)
  obtain ⟨d', hd'⟩ := h i n a' b' hab' (y (Sum.inr (Sum.inr ())))
  refine ⟨E d', ?_⟩
  have := E.sameType_comp_iff.2 hd'
  rwa [Fin.comp_snoc, Fin.comp_snoc, ha, hb, hc] at this

/-- If every stage of a nonempty elementary chain, indexed by a directed preorder, realizes only
types realized in `Q`, so does the union. -/
theorem IsUnion.realizedFormulaTypes_subset (hg : C.IsUnion g) {Q : Type*} [L.Structure Q]
    {n : ℕ} (h : ∀ i, L.realizedFormulaTypes (C.obj i) n ⊆ L.realizedFormulaTypes Q n) :
    L.realizedFormulaTypes P n ⊆ L.realizedFormulaTypes Q n := by
  refine realizedFormulaTypes_subset_iff.2 fun a => ?_
  obtain ⟨i, y, rfl⟩ := hg.exists_comp_eq a
  obtain ⟨b, hb⟩ := exists_sameType_of_realizedFormulaTypes_subset (h i) y
  exact ⟨b, ((hg.toElementaryEmbedding i).sameType y).symm.trans hb⟩

/-- If every stage of a nonempty elementary chain, indexed by a directed preorder, realizes
exactly the types realized in `Q`, so does the union (Ramsey, REU 2010, proof of
Theorem 4.9). -/
theorem IsUnion.realizedFormulaTypes_eq (hg : C.IsUnion g) {Q : Type*} [L.Structure Q]
    {n : ℕ} (h : ∀ i, L.realizedFormulaTypes (C.obj i) n = L.realizedFormulaTypes Q n) :
    L.realizedFormulaTypes P n = L.realizedFormulaTypes Q n := by
  refine (hg.realizedFormulaTypes_subset fun i => (h i).le).antisymm ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h i).ge.trans ((hg.toElementaryEmbedding i).realizedFormulaTypes_subset n)

end ElementaryChain

end Language

end FirstOrder
