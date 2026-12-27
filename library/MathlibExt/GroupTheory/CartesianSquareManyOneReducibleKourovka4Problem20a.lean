/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Reduce
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Constructions

/-!
# The Cartesian square of a normal subgroup of a free group need not be m-reducible to it

This module proves `cartesianSquareManyOneReducible_refuted`: Kourovka Notebook Problem 4.20(a)
(M. K. Valiev) has a negative answer.

The proof uses the free group on `ℕ` and, for each `p : ℕ → Bool`, the kernel `N p` of the map
to `ZMod 2` sending the generator `n` to `1` exactly when `p n` holds. A word lies in `N p`
exactly when it has an even number of letters `n` with `p n`. For a fixed computable map `f`, the
set of `p` for which `f` reduces the Cartesian square of `N p` to `N p` is closed in the Cantor
space `ℕ → Bool`. It also has empty interior: flipping two coordinates `a ≠ b` outside a finite
window gives four points, and the parity of the image word cannot match all four values of
`p a = false ∧ p b = false`. Since there are only countably many computable maps, the Baire
category theorem gives a `p` for which no computable map is a reduction.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CartesianSquareManyOneReducibleKourovka4Problem20aWanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.20(a) (M. K.
Valiev) (not read; unverified). UnsolvedMath record UM-00700230 (`KOU-4.20`, both parts; part a) only here), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Words over a generating set `α` are lists of letters `(a, ε)` (`ε` selects `a` or `a⁻¹`); algorithms
are Mathlib's computable functions, so `α` carries a `Primcodable` structure (every free group on a
countable set of generators is covered). `m`-reducibility is Mathlib's `ManyOneReducible`.
-/

/-- Kourovka 4.20(a) (M. K. Valiev): for every free group `F` (on a countable, computably coded
set `α` of generators) and every normal subgroup `N`, the Cartesian square of `N` is
`m`-reducible to `N`: some computable map sends a pair of words `(w₁, w₂)` to a word `w` with
`w₁ ∈ N ∧ w₂ ∈ N ↔ w ∈ N`. Words are lists of letters `(a, ε)`, `ε` selecting `a` or `a⁻¹`. -/
def cartesianSquareManyOneReducible : Prop :=
  ∀ (α : Type) [Primcodable α] (N : Subgroup (FreeGroup α)), N.Normal →
    ManyOneReducible
      (fun w : List (α × Bool) × List (α × Bool) => FreeGroup.mk w.1 ∈ N ∧ FreeGroup.mk w.2 ∈ N)
      (fun w : List (α × Bool) => FreeGroup.mk w ∈ N)

section Helpers

/-- There are only countably many computable maps between two coded types. -/
private theorem countable_computable {α β : Type} [Primcodable α] [Primcodable β] :
    Countable {f : α → β // Computable f} := by
  refine Function.Injective.countable (f := fun f : {f : α → β // Computable f} =>
    Classical.choose (Nat.Partrec.Code.exists_code.1 f.2)) ?_
  intro f g hfg
  have hf := Classical.choose_spec (Nat.Partrec.Code.exists_code.1 f.2)
  have hg := Classical.choose_spec (Nat.Partrec.Code.exists_code.1 g.2)
  simp only at hfg
  rw [hfg] at hf
  apply Subtype.ext
  funext a
  have h := congrFun (hf.symm.trans hg) (Encodable.encode a)
  simpa [Encodable.encodek] using h

/-- The number of letters of `w` whose generator `n` satisfies `p n`. -/
private def count (p : ℕ → Bool) (w : List (ℕ × Bool)) : ℕ :=
  (w.map fun x => if p x.1 then 1 else 0).sum

/-- The image of the generator `n` in `ZMod 2`: it is `1` exactly when `p n`. -/
private def gen (p : ℕ → Bool) (n : ℕ) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if p n then 1 else 0)

/-- The normal subgroup of words with an even number of letters `n` such that `p n`. -/
private def parityKernel (p : ℕ → Bool) : Subgroup (FreeGroup ℕ) :=
  (FreeGroup.lift (gen p)).ker

private theorem lift_mk_eq (p : ℕ → Bool) (w : List (ℕ × Bool)) :
    FreeGroup.lift (gen p) (FreeGroup.mk w) = Multiplicative.ofAdd ((count p w : ℕ) : ZMod 2) := by
  have hinv : ∀ x : Multiplicative (ZMod 2), x⁻¹ = x := fun x =>
    congrArg Multiplicative.ofAdd (ZMod.neg_eq_self_mod_two (Multiplicative.toAdd x))
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => simp [count]
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have hc : cond x.2 (gen p x.1) (gen p x.1)⁻¹ = gen p x.1 := by
      cases x.2 <;> simp [hinv]
    rw [hc, gen, ← ofAdd_add]
    congr 1
    simp only [count, List.map_cons, List.sum_cons, Nat.cast_add]
    split_ifs <;> simp

private theorem mem_parityKernel (p : ℕ → Bool) (w : List (ℕ × Bool)) :
    FreeGroup.mk w ∈ parityKernel p ↔ Even (count p w) := by
  rw [parityKernel, MonoidHom.mem_ker, lift_mk_eq, ofAdd_eq_one, ZMod.natCast_eq_zero_iff_even]

private theorem continuous_count (w : List (ℕ × Bool)) :
    Continuous fun p : ℕ → Bool => count p w := by
  induction w with
  | nil => simpa [count] using continuous_const
  | cons x w ih =>
    have h1 : Continuous fun p : ℕ → Bool => if p x.1 then 1 else 0 :=
      (continuous_of_discreteTopology (f := fun b : Bool => if b then 1 else 0)).comp
        (continuous_apply x.1)
    have h2 := (continuous_of_discreteTopology (f := fun t : ℕ × ℕ => t.1 + t.2)).comp
      (h1.prodMk ih)
    simpa [count, Function.comp_def] using h2

/-- The parameters `p` for which `f` reduces the Cartesian square of `parityKernel p` to it. -/
private def goodSet (f : List (ℕ × Bool) × List (ℕ × Bool) → List (ℕ × Bool)) :
    Set (ℕ → Bool) :=
  {p | ∀ w, (Even (count p w.1) ∧ Even (count p w.2)) ↔ Even (count p (f w))}

private theorem isClosed_goodSet (f : List (ℕ × Bool) × List (ℕ × Bool) → List (ℕ × Bool)) :
    IsClosed (goodSet f) := by
  simp only [goodSet, Set.ofPred_forall]
  refine isClosed_iInter fun w => ?_
  have hc : Continuous fun p : ℕ → Bool => (count p w.1, count p w.2, count p (f w)) :=
    (continuous_count _).prodMk ((continuous_count _).prodMk (continuous_count _))
  exact (isClosed_discrete {t : ℕ × ℕ × ℕ | (Even t.1 ∧ Even t.2.1) ↔ Even t.2.2}).preimage hc

/-- Flipping two distinct coordinates changes the letter counts additively. -/
private theorem count_update (p : ℕ → Bool) {a b : ℕ} (hab : a ≠ b) (w : List (ℕ × Bool)) :
    count (Function.update (Function.update p a true) b true) w +
        count (Function.update (Function.update p a false) b false) w =
      count (Function.update (Function.update p a true) b false) w +
        count (Function.update (Function.update p a false) b true) w := by
  simp only [count, ← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  by_cases hb : x.1 = b
  · simp [hb]
  · by_cases ha : x.1 = a
    · simp [ha, hab]
    · simp [ha, hb]

private theorem count_single (p : ℕ → Bool) (n : ℕ) :
    count p [(n, true)] = if p n then 1 else 0 := by
  simp [count]

end Helpers

/--
Resolved false: Belegradek shows that the Cartesian square of a normal subgroup of a free group need
not be `m`-reducible to it; the Kourovka Archive answers 4.20(a) "No, it is not true". Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.20(a) (M. K. Valiev) (not read; unverified);
resolution: O. V. Belegradek, m-Degrees of the word problem, Siberian Math. J. 19 (1978), 867-870,
Kourovka Archive of Solved Problems, Problem 4.20: a) No, it is not true,
https://doi.org/10.1007/BF00972790.
-/
public theorem cartesianSquareManyOneReducible_refuted : ¬ cartesianSquareManyOneReducible
    := by
  intro h
  have := countable_computable (α := List (ℕ × Bool) × List (ℕ × Bool))
    (β := List (ℕ × Bool))
  have hU : ⋃ f : {f : List (ℕ × Bool) × List (ℕ × Bool) → List (ℕ × Bool) // Computable f},
      goodSet f.1 = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨f, hf, hred⟩ := h ℕ (parityKernel p) (MonoidHom.normal_ker (FreeGroup.lift (gen p)))
    refine Set.mem_iUnion.2 ⟨⟨f, hf⟩, fun w => ?_⟩
    simpa only [mem_parityKernel] using hred w
  obtain ⟨⟨f, _⟩, hne⟩ :=
    nonempty_interior_of_iUnion_of_closed
      (fun f : {f : List (ℕ × Bool) × List (ℕ × Bool) → List (ℕ × Bool) // Computable f} =>
        isClosed_goodSet f.1) hU
  obtain ⟨p, hp⟩ := hne
  have hnhds : goodSet f ∈ nhds p := mem_interior_iff_mem_nhds.1 hp
  rw [nhds_pi, Filter.mem_pi] at hnhds
  obtain ⟨I, hI, t, ht, hsub⟩ := hnhds
  obtain ⟨a, ha⟩ := hI.exists_notMem
  obtain ⟨b, hb⟩ := (hI.insert a).exists_notMem
  have hab : a ≠ b := fun e => hb (e ▸ Set.mem_insert a I)
  have hbI : b ∉ I := fun e => hb (Set.mem_insert_of_mem a e)
  have hq : ∀ i j : Bool, Function.update (Function.update p a i) b j ∈ goodSet f := by
    intro i j
    refine hsub fun k hk => ?_
    have hka : k ≠ a := fun e => ha (e ▸ hk)
    have hkb : k ≠ b := fun e => hbI (e ▸ hk)
    simpa [Function.update_apply, hka, hkb] using mem_of_mem_nhds (ht k)
  have key : ∀ i j : Bool,
      ((i = false ∧ j = false) ↔
        Even (count (Function.update (Function.update p a i) b j)
          (f ([(a, true)], [(b, true)])))) := by
    intro i j
    have := hq i j ([(a, true)], [(b, true)])
    simp only [count_single, Function.update_apply, hab, ite_false, ite_true] at this
    cases i <;> cases j <;> simpa using this
  have h00 := (key false false).1 ⟨rfl, rfl⟩
  have h10 : ¬ Even _ := fun e => absurd ((key true false).2 e).1 (by decide)
  have h01 : ¬ Even _ := fun e => absurd ((key false true).2 e).2 (by decide)
  have h11 : ¬ Even _ := fun e => absurd ((key true true).2 e).1 (by decide)
  have hr := Nat.even_add.2 (iff_of_false h10 h01)
  rw [← count_update p hab] at hr
  exact h11 ((Nat.even_add.1 hr).2 h00)

end MathlibExt.GroupTheory.CartesianSquareManyOneReducibleKourovka4Problem20aWanted
