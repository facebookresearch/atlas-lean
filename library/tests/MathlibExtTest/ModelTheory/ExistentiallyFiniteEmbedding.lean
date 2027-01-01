/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Embedding.Basic
import MathlibExt.ModelTheory.ExistentiallyFiniteEmbedding

/-!
# A successor chain and an extra fixed point

In the language of zero and successor, each numeral picks out a singleton even after a
new fixed point is adjoined. The test uses a quantified cover with a witness for the numeral.
-/

namespace ExistentiallyFiniteEmbeddingTest

open FirstOrder Language BoundedFormula

private inductive Op : ℕ → Type where
  | zero : Op 0
  | succ : Op 1

private abbrev L : Language := ⟨Op, fun _ ↦ Empty⟩
private abbrev Extra := ℕ ⊕ Fin 1

private instance instSubsingletonOp (n : ℕ) : Subsingleton (Op n) where
  allEq x y := by cases x <;> cases y <;> rfl

private instance instCountableSymbols : Countable L.Symbols :=
  inferInstanceAs (Countable ((Σ n, Op n) ⊕ (Σ _ : ℕ, Empty)))

private instance instNatStructure : L.Structure ℕ where
  funMap := fun {n} f ↦ match n, f with
    | _, .zero => fun _ ↦ 0
    | _, .succ => fun v ↦ (v 0).succ

private instance instExtraStructure : L.Structure Extra where
  funMap := fun {n} f ↦ match n, f with
    | _, .zero => fun _ ↦ .inl 0
    | _, .succ => fun v ↦ (v 0).map Nat.succ id

private def inclusion : ℕ ↪[L] Extra where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_fun' f v := by cases f <;> rfl
  map_rel' R := nomatch R

private def numeral {α : Type*} : ℕ → L.Term α
  | 0 => .func Op.zero Fin.elim0
  | k + 1 => .func Op.succ (fun _ ↦ numeral k)

private theorem realizeNat {α : Type*} (v : α → ℕ) (k : ℕ) :
    (numeral k).realize v = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem realizeExtra {α : Type*} (v : α → Extra) (k : ℕ) :
    (numeral k).realize v = .inl k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (Sum.map Nat.succ id) ih

private def pin (k : ℕ) : L.Formula Unit :=
  let x : L.Term (Unit ⊕ Fin 1) := .var (.inl ())
  let y : L.Term (Unit ⊕ Fin 1) := .var (.inr 0)
  ((x.bdEqual y) ⊓ (y.bdEqual (numeral k))).ex

private theorem pinExistential (k : ℕ) : (pin k).IsExistential :=
  (((IsAtomic.equal _ _).isQF.inf (IsAtomic.equal _ _).isQF).isExistential).ex

private theorem pinIff {M : Type*} [L.Structure M] (k : ℕ) {a : M} (c : M)
    (hc : ∀ v : Unit ⊕ Fin 1 → M, (numeral k).realize v = c) :
    (pin k).Realize (fun _ ↦ a) ↔ a = c := by
  simp [pin, Formula.Realize, hc, Fin.snoc]

private theorem chainEmbeds : Nonempty ((⊤ : L.Substructure ℕ) ↪[L] Extra) := by
  let S : L.Substructure ℕ := ⊤
  have instInfiniteS : Infinite S :=
    (Substructure.topEquiv (L := L) (M := ℕ)).toEquiv.infinite_iff.mpr inferInstance
  apply Substructure.nonempty_embedding_of_existentially_finite S
  · intro σ hσ hA
    change BoundedFormula.Realize σ _ _
    convert! hσ.realize_embedding inclusion hA using 1
  · intro s
    let k := (s : ℕ)
    have hn (a : ℕ) := pinIff k (a := a) k (fun v ↦ realizeNat v k)
    have hb (b : Extra) := pinIff k (a := b) (.inl k) (fun v ↦ realizeExtra v k)
    exact ⟨pin k, pinExistential k, (hn k).mpr rfl,
      (Set.finite_singleton k).subset (fun _ h ↦ (hn _).mp h),
      (Set.finite_singleton (.inl k : Extra)).subset (fun _ h ↦ (hb _).mp h)⟩

/-- **The embedded chain avoids the extra fixed point.** The map obtained from the embedding
criterion sends each natural number to the corresponding element of the left summand. -/
public theorem exists_embedding_sending_numerals_left :
    ∃ f : ℕ ↪ (ℕ ⊕ Fin 1), ∀ k, f k = .inl k := by
  obtain ⟨g⟩ := chainEmbeds
  let e := g.comp (Substructure.topEquiv (L := L) (M := ℕ)).symm.toEmbedding
  refine ⟨⟨fun i ↦ e i, e.injective⟩, fun k ↦ ?_⟩
  have h := HomClass.realize_term e (v := fun _ : Unit ↦ 0) (t := numeral k)
  change e k = Sum.inl k
  rw [realizeNat, realizeExtra] at h
  exact h.symm

end ExistentiallyFiniteEmbeddingTest
