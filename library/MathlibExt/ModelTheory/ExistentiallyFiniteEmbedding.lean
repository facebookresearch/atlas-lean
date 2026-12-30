/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Complexity
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.ModelTheory.Encoding
import Mathlib.Order.KonigLemma

/-!
# Embedding existentially finitely covered substructures

A finite piece of the atomic diagram transfers in a single existential sentence, together
with the formulas bounding the possible images of its entries. Kőnig's lemma then chooses
compatible realizations of these pieces.
-/

namespace FirstOrder.Language.Substructure

open BoundedFormula Structure

variable {L : Language} {A B : Type*} [L.Structure A] [L.Structure B]

-- Expose the witnesses for one realized existential formula. The map `r` remembers the
-- positions of the old bound variables in the longer witness tuple.
private theorem witnesses {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) (v : α → A) (x : Fin n → A) (hx : φ.Realize v x) :
    ∃ (k : ℕ) (r : Fin n → Fin k) (w : Fin k → A) (q : L.BoundedFormula α k),
      q.IsQF ∧ q.Realize v w ∧ ∀ (v' : α → B) (y : Fin k → B),
        q.Realize v' y → φ.Realize v' (y ∘ r) := by
  induction hφ with
  | of_isQF h => exact ⟨_, id, x, _, h, hx, fun _ _ hy ↦ hy⟩
  | @ex n ψ _ ih =>
    obtain ⟨a, ha⟩ := realize_ex.mp hx
    obtain ⟨k, r, w, q, hq, hw, h⟩ := ih (Fin.snoc x a) ha
    refine ⟨k, r ∘ Fin.castSucc, w, q, hq, hw, fun v' y hy ↦ realize_ex.mpr ?_⟩
    refine ⟨(y ∘ r) (Fin.last n), ?_⟩
    change ψ.Realize v' (Fin.snoc (Fin.init (y ∘ r)) ((y ∘ r) (Fin.last n)))
    rw [Fin.snoc_init_self]
    exact h v' y hy

private theorem qfToFormula {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsQF) : φ.toFormula.IsQF := by
  induction h with
  | falsum => exact isQF_bot
  | of_isAtomic h =>
    cases h with
    | equal => exact (IsAtomic.equal _ _).isQF
    | rel => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem existentialClosure {n : ℕ} {φ : L.BoundedFormula Empty n}
    (h : φ.IsExistential) : φ.exs.IsExistential := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.ex

private theorem transferQF {V : Type*} [Finite V] {φ : L.Formula V} (hφ : φ.IsQF)
    (transfer : ∀ σ : L.Sentence, σ.IsExistential → σ ∈ L.completeTheory A → B ⊨ σ)
    (a : V → A) (ha : φ.Realize a) : ∃ b : V → B, φ.Realize b := by
  classical
  let instFinV := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let q : L.BoundedFormula Empty (Fintype.card V) :=
    BoundedFormula.relabel Sum.inr (φ.relabel e)
  have hq : q.IsQF := (hφ.relabel (Sum.inl ∘ e)).relabel Sum.inr
  have hA : A ⊨ q.exs := realize_exs.mpr ⟨a ∘ e.symm, Formula.realize_relabel_sumInr _ |>.mpr
    (Formula.realize_relabel.mpr (by simpa [Function.comp_assoc] using ha))⟩
  obtain ⟨y, hy⟩ := realize_exs.mp (transfer q.exs (existentialClosure hq.isExistential) hA)
  exact ⟨y ∘ e, Formula.realize_relabel.mp ((Formula.realize_relabel_sumInr _).mp hy)⟩

private theorem qfConjunction {V ι : Type*} [Finite ι] (f : ι → L.Formula V)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  suffices h : ∀ l : List ι, ((l.map f).foldr (· ⊓ ·) ⊤).IsQF by
    exact h _
  intro l
  induction l with
  | nil => exact IsQF.top
  | cons i l ih => exact (hf i).inf ih

-- Use disjoint witness variables for the different conjuncts but a single copy of each
-- free variable. Thus the transferred conjuncts all hold at the *same* tuple.
private theorem transferFamily {V ι : Type*} [Finite V] [Finite ι] (f : ι → L.Formula V)
    (transfer : ∀ σ : L.Sentence, σ.IsExistential → σ ∈ L.completeTheory A → B ⊨ σ)
    (a : V → A) (he : ∀ i, (f i).IsExistential) (ha : ∀ i, (f i).Realize a) :
    ∃ b : V → B, ∀ i, (f i).Realize b := by
  choose k r w q hq hw h using fun i ↦ witnesses (B := B) (he i) a default (ha i)
  let V' := V ⊕ (Σ i, Fin (k i))
  have instFiniteVars : Finite V' := inferInstanceAs (Finite (V ⊕ (Σ i, Fin (k i))))
  let vars (i : ι) : V ⊕ Fin (k i) → V' := Sum.map id (fun j ↦ ⟨i, j⟩)
  let g (i : ι) := (q i).toFormula.relabel (vars i)
  have hg (i : ι) : (g i).IsQF := (qfToFormula (hq i)).relabel (Sum.inl ∘ vars i)
  let x : V' → A := Sum.elim a (fun t ↦ w t.1 t.2)
  have hx : (Formula.iInf g).Realize x := Formula.realize_iInf.mpr fun i ↦
    Formula.realize_relabel.mpr ((realize_toFormula _ _).mpr (hw i))
  obtain ⟨y, hy⟩ := transferQF (qfConjunction g hg) transfer x hx
  refine ⟨y ∘ Sum.inl, fun i ↦ ?_⟩
  have hmat := (realize_toFormula (q i) (y ∘ vars i)).mp
    (Formula.realize_relabel.mp (Formula.realize_iInf.mp hy i))
  change BoundedFormula.Realize (f i) (y ∘ Sum.inl) default
  rw [← Subsingleton.elim ((y ∘ vars i ∘ Sum.inr) ∘ r i) default]
  exact h i (y ∘ Sum.inl) (y ∘ vars i ∘ Sum.inr) hmat

private theorem existentialRelabel {α β : Type*} {n m : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsExistential) (g : α → β ⊕ Fin m) : (φ.relabel g).IsExistential := by
  induction h with
  | of_isQF hq => exact (hq.relabel g).isExistential
  | ex _ ih => simpa using ih.ex

private abbrev Diagram (L : Language) := Σ k, L.Formula (Fin k)

-- A formula enters the diagram only when both its number and its arity fit the level.
private abbrev Active (a : ℕ → A) (d : ℕ → Diagram L) (n : ℕ) :=
  {j : Fin n // (d j).1 ≤ n ∧ (d j).2.IsQF ∧ (d j).2.Realize (a ∘ Fin.val)}

private abbrev Level (a : ℕ → A) (d : ℕ → Diagram L) (θ : ℕ → L.Formula Unit) (B : Type*)
    [L.Structure B] (n : ℕ) :=
  {x : (i : Fin n) → {b : B // (θ i).Realize (fun _ ↦ b)} //
    ∀ j : Active a d n, (d j.val).2.Realize (fun i ↦ (x (i.castLE j.property.1)).val)}

private theorem levelNonempty (a : ℕ → A) (d : ℕ → Diagram L) (θ : ℕ → L.Formula Unit)
    (transfer : ∀ σ : L.Sentence, σ.IsExistential → σ ∈ L.completeTheory A → B ⊨ σ)
    (he : ∀ i, (θ i).IsExistential) (ha : ∀ i, (θ i).Realize (fun _ ↦ a i)) (n : ℕ) :
    Nonempty (Level a d θ B n) := by
  let f : Fin n ⊕ Active a d n → L.Formula (Fin n) := Sum.elim
    (fun i ↦ (θ i).relabel (fun _ ↦ i))
    (fun j ↦ (d j.val).2.relabel (Fin.castLE j.property.1))
  have hf : ∀ i, (f i).IsExistential := Sum.forall.mpr
    ⟨fun i ↦ existentialRelabel (he i) _, fun j ↦ (j.property.2.1.relabel _).isExistential⟩
  have hA : ∀ i, (f i).Realize (a ∘ Fin.val) := Sum.forall.mpr
    ⟨fun i ↦ Formula.realize_relabel.mpr (ha i), fun j ↦ Formula.realize_relabel.mpr j.property.2.2⟩
  obtain ⟨y, hy⟩ := transferFamily f transfer _ hf hA
  exact ⟨⟨fun i ↦ ⟨y i, Formula.realize_relabel.mp (hy (.inl i))⟩,
    fun j ↦ Formula.realize_relabel.mp (hy (.inr j))⟩⟩

private def project {a : ℕ → A} {d : ℕ → Diagram L} {θ : ℕ → L.Formula Unit}
    {m n : ℕ} (hmn : m ≤ n) (x : Level a d θ B n) : Level a d θ B m :=
  ⟨fun i ↦ x.val (i.castLE hmn), fun j ↦
    x.property ⟨j.val.castLE hmn, j.property.1.trans hmn, j.property.2⟩⟩

private theorem realizeDiagram [Countable L.Symbols] (a : ℕ → A) (θ : ℕ → L.Formula Unit)
    (transfer : ∀ σ : L.Sentence, σ.IsExistential → σ ∈ L.completeTheory A → B ⊨ σ)
    (he : ∀ i, (θ i).IsExistential) (ha : ∀ i, (θ i).Realize (fun _ ↦ a i))
    (hfin : ∀ i, {b : B | (θ i).Realize (fun _ ↦ b)}.Finite) :
    ∃ b : ℕ → B, ∀ (k : ℕ) (φ : L.Formula (Fin k)), φ.IsQF →
      φ.Realize (a ∘ Fin.val) → φ.Realize (b ∘ Fin.val) := by
  classical
  obtain ⟨d, hd⟩ := exists_surjective_nat (Diagram L)
  have finiteBox (i : ℕ) : Finite {b : B // (θ i).Realize (fun _ ↦ b)} := (hfin i).to_subtype
  have finiteLevel (n : ℕ) : Finite (Level a d θ B n) := inferInstance
  have inhabitedLevel (n : ℕ) : Nonempty (Level a d θ B n) := levelNonempty a d θ transfer he ha n
  obtain ⟨z, hz⟩ := exists_seq_forall_proj_of_forall_finite (α := Level a d θ B)
    (fun h x ↦ project h x) (fun _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ ↦ Set.toFinite _)
  let b (i : ℕ) : B := ((z (i + 1)).val (Fin.last i)).val
  have hb {n : ℕ} (i : Fin n) : ((z n).val i).val = b i :=
    congrArg (fun x : Level a d θ B (i.val + 1) ↦ (x.val (Fin.last i)).val) (hz i.isLt)
  suffices h : ∀ p : Diagram L, p.2.IsQF → p.2.Realize (a ∘ Fin.val) →
      p.2.Realize (b ∘ Fin.val) from ⟨b, fun k φ ↦ h ⟨k, φ⟩⟩
  intro p
  obtain ⟨j, rfl⟩ := hd p
  intro hq hA
  let n := max (j + 1) (d j).1
  have hjn : j < n := Nat.lt_of_lt_of_le j.lt_succ_self (le_max_left ..)
  let active : Active a d n := ⟨⟨j, hjn⟩, le_max_right .., hq, hA⟩
  simpa only [hb, Fin.val_castLE, active, Function.comp_def] using (z n).property active

private theorem transferTuple {a : ℕ → A} {b : ℕ → B}
    (h : ∀ (k : ℕ) (φ : L.Formula (Fin k)), φ.IsQF →
      φ.Realize (a ∘ Fin.val) → φ.Realize (b ∘ Fin.val))
    {k : ℕ} (φ : L.Formula (Fin k)) (hq : φ.IsQF) (p : Fin k → ℕ)
    (ha : φ.Realize (a ∘ p)) : φ.Realize (b ∘ p) := by
  let m := Finset.univ.sup p + 1
  let t (i : Fin k) : Fin m := ⟨p i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  exact (Formula.realize_relabel (g := t) (v := b ∘ Fin.val)).mp
    (h m (φ.relabel t) (hq.relabel _) (Formula.realize_relabel.mpr ha))

private theorem embeddingOfDiagram (S : L.Substructure A) (f : S → B)
    (h : ∀ {k : ℕ} (φ : L.Formula (Fin k)), φ.IsQF → ∀ v : Fin k → S,
      φ.Realize (Subtype.val ∘ v) → φ.Realize (f ∘ v)) : Nonempty (S ↪[L] B) := by
  have reflects {k : ℕ} (φ : L.Formula (Fin k)) (hq : φ.IsQF) (v : Fin k → S)
      (hb : φ.Realize (f ∘ v)) : φ.Realize (Subtype.val ∘ v) := by
    by_contra ha
    exact Formula.realize_not.mp (h φ.not hq.not v (Formula.realize_not.mpr ha)) hb
  refine ⟨{ toFun := f, inj' := ?_, map_fun' := ?_, map_rel' := ?_ }⟩
  · intro x y hxy
    exact Subtype.ext (reflects ((Term.var (0 : Fin 2)).equal (.var 1))
      (IsAtomic.equal _ _).isQF ![x, y] hxy)
  · intro k g v
    have hA : (Formula.graph g).Realize (Subtype.val ∘ Fin.cons (funMap g v) v) := by
      rw [Fin.comp_cons, Formula.realize_graph]
      rfl
    have hB := h _ (Formula.isAtomic_graph g).isQF _ hA
    rw [Fin.comp_cons, Formula.realize_graph] at hB
    exact hB.symm
  · intro k R v
    exact ⟨reflects (R.formula Term.var) (IsAtomic.rel _ _).isQF v,
      h (R.formula Term.var) (IsAtomic.rel _ _).isQF v⟩

/-- **Embedding a countably infinite substructure with finite existential covers.**
Let $S$ be a countably infinite substructure of $A$ in a countable language. Suppose every
existential sentence true in $A$ holds in $B$. If each $s \in S$ satisfies a parameter-free
existential formula in one variable with finitely many solutions in each of $A$ and $B$,
then $S$ embeds into $B$. The finite levels of the proof use only the bound in $B$.

Source: [L. S. Krapp, *Embedding the prime model of real exponentiation into o-minimal
exponential fields* (§2, Theorem 2.1, p. 909)][krapp2024embedding] (not read; unverified). -/
public theorem nonempty_embedding_of_existentially_finite [Countable L.Symbols]
    (S : L.Substructure A) [Countable S] [Infinite S]
    (transfer : ∀ σ : L.Sentence, σ.IsExistential → σ ∈ L.completeTheory A → B ⊨ σ)
    (cover : ∀ s : S, ∃ θ : L.Formula Unit, θ.IsExistential ∧ θ.Realize (fun _ ↦ (s : A)) ∧
      {a : A | θ.Realize (fun _ ↦ a)}.Finite ∧ {b : B | θ.Realize (fun _ ↦ b)}.Finite) :
    Nonempty (S ↪[L] B) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := S) (β := ℕ)
  let a : ℕ → A := Subtype.val ∘ e.symm
  choose θ he ha _ hfin using fun i ↦ cover (e.symm i)
  obtain ⟨b, hb⟩ := realizeDiagram a θ transfer he ha hfin
  apply embeddingOfDiagram S (b ∘ e)
  intro k φ hq v hv
  apply transferTuple hb φ hq (e ∘ v)
  simpa [a, Function.comp_def] using hv

end FirstOrder.Language.Substructure
