/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Data.Nat.Pairing
import MathlibExt.CategoryTheory.DiscreteCombinatoryObjectCategory

/-!
# Tests for the category of discrete combinatory objects

The category of DCOs has a terminal object and binary products; the DCO of all partial functions
on a type is shallow exactly when the type is nonempty, so not on `Empty`; the terminal DCO is
shallow; and the DCO of all partial functions on `ℕ` has a cartesian structure given by Mathlib's
pairing function `Nat.pair`.
-/

open CategoryTheory CategoryTheory.DiscreteCombinatoryObject

/-- The DCO of all partial functions on a type. -/
def full (A : Type) : DiscreteCombinatoryObject A where
  funs := Set.univ
  id_mem := trivial
  exists_comp_le α _ β _ := ⟨β.comp α, trivial, fun _ => le_rfl⟩

/-- A realizer given by a function: if `ψ = h ∘ φ`, then `φ ≤ ψ` in the DCO of all partial
functions. -/
theorem full_famLE {A I : Type} {φ ψ : I → A} (h : A → A) (hψ : ∀ i, ψ i = h (φ i)) :
    (full A).FamLE φ ψ :=
  (famLE_iff _ _ _).2 ⟨(h : A →. A), trivial, by
    rw [← PFun.coe_comp]
    congr 1
    funext i
    exact (hψ i).symm⟩

private lemma mem_coe_comp {I A B : Type} {f : A → B} {α : I →. A} {a : I} {b : B} :
    b ∈ ((f : A →. B).comp α) a ↔ ∃ c ∈ α a, f c = b := by
  rw [PFun.comp_apply]
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := Part.mem_bind_iff.mp h
    exact ⟨c, hc, by simpa [PFun.coe_val, eq_comm] using h⟩
  · rintro ⟨c, hc, rfl⟩
    exact Part.mem_bind_iff.mpr ⟨c, hc, by simp [PFun.coe_val]⟩

private lemma mem_comp_coe {I A B : Type} {β : A →. B} {f : I → A} {a : I} {b : B} :
    b ∈ (β.comp (f : I →. A)) a ↔ b ∈ β (f a) := by
  rw [PFun.comp_apply]
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := Part.mem_bind_iff.mp h
    rw [PFun.coe_val, Part.mem_some_iff] at hc
    exact hc ▸ h
  · intro h
    exact Part.mem_bind_iff.mpr ⟨f a, by simp [PFun.coe_val], h⟩

/-- The category of DCOs has a terminal object. -/
example : Limits.HasTerminal DCOCat.{0} :=
  isTerminal.hasTerminal

/-- The category of DCOs has binary products. -/
example : Limits.HasBinaryProducts DCOCat.{0} :=
  have : ∀ {X Y : DCOCat.{0}}, Limits.HasLimit (Limits.pair X Y) := fun {X Y} =>
    Limits.HasLimit.mk ⟨_, isLimitProdFan X Y⟩
  Limits.hasBinaryProducts_of_hasLimit_pair _

/-- The DCO of all partial functions on a type is shallow exactly when the type is nonempty. -/
example (A : Type) : (full A).IsShallow ↔ Nonempty A :=
  ⟨fun h => ((isShallow_iff _).1 h).1,
    fun h => (isShallow_iff _).2 ⟨h, fun _ b => ⟨fun _ => Part.some b, trivial, rfl⟩⟩⟩

/-- The DCO of all partial functions on the empty type is not shallow. -/
example : ¬ (full Empty).IsShallow := fun h =>
  ((isShallow_iff _).1 h).1.elim fun e => e.elim

/-- The terminal DCO is shallow. -/
example : (terminal.{0}).IsShallow :=
  (isShallow_iff _).2 ⟨inferInstance, fun _ _ => ⟨PFun.id _, (mem_terminal_funs _).2 rfl, rfl⟩⟩

/-- The DCO of all partial functions on `ℕ` is cartesian, with top element `0` and meet given by
Mathlib's pairing function `Nat.pair`. -/
example : (full ℕ).IsCartesian := by
  refine (isCartesian_iff _).2 ⟨{
    top := 0
    meet := fun p => Nat.pair p.1 p.2
    isMorphism_top := (isMorphism_iff _ _ _).2 fun α _ => ⟨PFun.id ℕ, trivial, fun a b hb => ?_⟩
    isMorphism_meet := ?_
    le_top := full_famLE (fun _ => 0) (fun _ => rfl)
    top_le := (famLE_iff _ _ _).2 ⟨PFun.id _, (mem_terminal_funs _).2 rfl, by rw [PFun.id_comp]⟩
    le_meet := full_famLE (fun a => Nat.pair a a) (fun _ => rfl)
    meet_le := (famLE_iff _ _ _).2 ⟨PFun.prodMap ((fun n => (Nat.unpair n).1 : ℕ → ℕ) : ℕ →. ℕ)
        ((fun n => (Nat.unpair n).2 : ℕ → ℕ) : ℕ →. ℕ),
        (mem_prod_funs _ _ _).2 ⟨_, trivial, _, trivial, rfl⟩,
      funext fun p => Part.ext fun y => ?_⟩ }⟩
  · obtain ⟨c, -, rfl⟩ := mem_coe_comp.1 hb
    rw [PFun.id_comp, PFun.coe_val, Part.mem_some_iff]
  · refine (isMorphism_iff _ _ _).2 fun γ hγ => ?_
    obtain ⟨α₁, -, α₂, -, rfl⟩ := (mem_prod_funs _ _ _).1 hγ
    refine ⟨(fun n => ((α₁.prodMap α₂) (Nat.unpair n)).map fun q => Nat.pair q.1 q.2 : ℕ →. ℕ),
      trivial,
      fun x c hc => ?_⟩
    obtain ⟨q, hq, rfl⟩ := mem_coe_comp.1 hc
    refine mem_comp_coe.2 ?_
    show Nat.pair q.1 q.2 ∈ Part.map (fun q => Nat.pair q.1 q.2)
      (α₁.prodMap α₂ (Nat.unpair (Nat.pair x.1 x.2)))
    rw [Nat.unpair_pair]
    exact Part.mem_map _ hq
  · rw [mem_comp_coe, PFun.mem_prodMap, PFun.coe_val, PFun.coe_val, PFun.coe_val,
      Part.mem_some_iff, Part.mem_some_iff, Part.mem_some_iff]
    simp [Nat.unpair_pair, Prod.ext_iff]
