/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 3-PARTITION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), 3-PARTITION (strongly NP-
complete).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreePartitionDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.ProdSigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# 3-PARTITION is NP-complete

A list of `3m` natural numbers and a target `B`. The question is whether the numbers can be
split into `m` triples each summing to `B`. The usual `B / 4 < a < B / 2` promise is not needed
when the triple size is explicit.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `threePartition_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.ThreePartitionMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreePartition

open Finset
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

/-! ### Packings -/

-- A packing of the items `ι`, with values `v`, into the bins `β`: every bin gets exactly `k`
-- items, whose values sum to `S`.
private def Packs (k : ℕ) (ι β : Type) [Fintype ι] [DecidableEq β] (v : ι → ℕ) (S : ℕ) :
    Prop :=
  ∃ bin : ι → β, ∀ t, (univ.filter fun i => bin i = t).card = k ∧
    ∑ i ∈ univ.filter (fun i => bin i = t), v i = S

private theorem packs_congr_left {k : ℕ} {ι ι' β : Type} [Fintype ι] [Fintype ι']
    [DecidableEq β] (e : ι' ≃ ι) (v : ι → ℕ) (S : ℕ) :
    Packs k ι' β (fun i => v (e i)) S ↔ Packs k ι β v S := by
  constructor
  · rintro ⟨bin, h⟩
    refine ⟨fun i => bin (e.symm i), fun t => ?_⟩
    have hst : ∀ i, i ∈ univ.filter (fun i => bin (e.symm i) = t) ↔
        e.symm i ∈ univ.filter (fun i => bin i = t) := fun i => by simp
    refine ⟨(card_equiv e.symm hst).trans (h t).1, ?_⟩
    rw [sum_equiv e.symm hst (g := fun i => v (e i)) (fun i _ => by simp)]
    exact (h t).2
  · rintro ⟨bin, h⟩
    refine ⟨fun i => bin (e i), fun t => ?_⟩
    have hst : ∀ i, i ∈ univ.filter (fun i => bin (e i) = t) ↔
        e i ∈ univ.filter (fun i => bin i = t) := fun i => by simp
    exact ⟨(card_equiv e hst).trans (h t).1,
      (sum_equiv e hst (g := v) (fun i _ => rfl)).trans (h t).2⟩

private theorem packs_congr_right {k : ℕ} {ι β β' : Type} [Fintype ι] [DecidableEq β]
    [DecidableEq β'] (e : β ≃ β') (v : ι → ℕ) (S : ℕ) :
    Packs k ι β v S ↔ Packs k ι β' v S := by
  constructor
  · rintro ⟨bin, h⟩
    refine ⟨fun i => e (bin i), fun t => ?_⟩
    have hf : (univ.filter fun i => e (bin i) = t) = univ.filter fun i => bin i = e.symm t := by
      ext i; simp [Equiv.eq_symm_apply]
    rw [hf]; exact h _
  · rintro ⟨bin, h⟩
    refine ⟨fun i => e.symm (bin i), fun t => ?_⟩
    have hf : (univ.filter fun i => e.symm (bin i) = t) = univ.filter fun i => bin i = e t := by
      ext i; simp [Equiv.symm_apply_eq]
    rw [hf]; exact h _

private theorem packs_of_equiv {k : ℕ} {ι β : Type} [Fintype ι] [DecidableEq β]
    (e : β × Fin k ≃ ι) (v : ι → ℕ) (S : ℕ) (h : ∀ t, ∑ s, v (e (t, s)) = S) :
    Packs k ι β v S := by
  refine ⟨fun i => (e.symm i).1, fun t => ?_⟩
  have hinj : Function.Injective (fun s : Fin k => e (t, s)) :=
    fun s s' hs => (Prod.mk.inj (e.injective hs)).2
  have hf : (univ.filter fun i => (e.symm i).1 = t) = (univ : Finset (Fin k)).map ⟨_, hinj⟩ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      exact ⟨(e.symm i).2, by rw [← hi]; simp⟩
    · rintro ⟨s, rfl⟩
      simp
  rw [hf, card_map, sum_map]
  exact ⟨by simp, h t⟩

private theorem packs_map_iff {k : ℕ} {ι β : Type} [Fintype ι] [DecidableEq β]
    (l : List ι) (hnd : l.Nodup) (hall : ∀ x, x ∈ l) (v : ι → ℕ) (S : ℕ) :
    Packs k (Fin (l.map v).length) β (l.map v).get S ↔ Packs k ι β v S := by
  classical
  let e : Fin (l.map v).length ≃ ι :=
    (finCongr (List.length_map v)).trans (List.Nodup.getEquivOfForallMemList l hnd hall)
  have he : ∀ i, (l.map v).get i = v (e i) := fun i => by
    simp [e, List.Nodup.getEquivOfForallMemList]
  rw [← packs_congr_left e v S]
  exact iff_of_eq (congrArg (fun f => Packs k _ β f S) (funext he))

private theorem length_filter_range_eq (n t : ℕ) (g : ℕ → ℕ) :
    ((List.range n).filter (fun j => g j == t)).length =
      (univ.filter fun j : Fin n => g j = t).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]
  symm
  refine card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp [hj]
  · intro j _ j' _ h
    exact Fin.ext h
  · intro j hj
    simp only [mem_filter, mem_range, beq_iff_eq] at hj
    exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩

private theorem sum_ite_range_eq (n t : ℕ) (g h : ℕ → ℕ) :
    (Finset.range n).sum (fun j => if g j = t then h j else 0) =
      ∑ j ∈ univ.filter (fun j : Fin n => g j = t), h j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if g j = t then h j else 0) n, sum_filter]

private theorem feasible_iff_packs (l : List ℕ) (S : ℕ) :
    ThreePartitionFeasible (l, S) ↔ Packs 3 (Fin l.length) (Fin (l.length / 3)) l.get S := by
  constructor
  · rintro ⟨assign, hlen, hlt, ht⟩
    dsimp only at hlen hlt ht
    refine ⟨fun j => ⟨assign.getD j 0, hlt j j.2⟩, fun t => ?_⟩
    obtain ⟨h1, h2⟩ := ht t t.2
    have hf : (univ.filter fun j : Fin l.length => (⟨assign.getD j 0, hlt j j.2⟩ : Fin _) = t) =
        univ.filter fun j : Fin l.length => assign.getD j 0 = t := by
      ext j; simp [Fin.ext_iff]
    rw [hf, ← length_filter_range_eq l.length t (fun j => assign.getD j 0), h1]
    refine ⟨rfl, ?_⟩
    rw [← h2, sum_ite_range_eq l.length t (fun j => assign.getD j 0)]
    refine sum_congr rfl fun j _ => ?_
    simp
  · rintro ⟨bin, h⟩
    refine ⟨List.ofFn fun j : Fin l.length => (bin j : ℕ), by simp, fun j hj => ?_, fun t ht => ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
      exact (bin _).2
    · have hget : ∀ j : Fin l.length,
          (List.ofFn fun j : Fin l.length => (bin j : ℕ)).getD j 0 = bin j := fun j => by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      obtain ⟨h1, h2⟩ := h ⟨t, ht⟩
      have hf : (univ.filter fun j : Fin l.length =>
          (List.ofFn fun j : Fin l.length => (bin j : ℕ)).getD j 0 = t) =
            univ.filter fun j => bin j = ⟨t, ht⟩ := by
        ext j; simp [Fin.ext_iff]
      refine ⟨by rw [length_filter_range_eq l.length t
        (fun j => (List.ofFn fun j : Fin l.length => (bin j : ℕ)).getD j 0), hf, h1], ?_⟩
      rw [sum_ite_range_eq l.length t
        (fun j => (List.ofFn fun j : Fin l.length => (bin j : ℕ)).getD j 0), hf, ← h2]
      refine sum_congr rfl fun j _ => ?_
      simp

private theorem exactFourBin_iff_packs (p B : ℕ) (as : List ℕ) :
    ExactFourBin p B as ↔ Packs 4 (Fin as.length) (Fin p) as.get B :=
  ⟨fun ⟨bin, h₁, h₂⟩ => ⟨bin, fun t => ⟨h₁ t, h₂ t⟩⟩,
    fun ⟨bin, h⟩ => ⟨bin, fun t => (h t).1, fun t => (h t).2⟩⟩

/-! ### Enumerations of sums and products -/

private def enumSum {α β : Type} (l₁ : List α) (l₂ : List β) : List (α ⊕ β) :=
  l₁.map Sum.inl ++ l₂.map Sum.inr

private theorem nodup_enumSum {α β : Type} {l₁ : List α} {l₂ : List β} (h₁ : l₁.Nodup)
    (h₂ : l₂.Nodup) : (enumSum l₁ l₂).Nodup := by
  refine List.Nodup.append (h₁.map Sum.inl_injective) (h₂.map Sum.inr_injective) ?_
  intro x hx hy
  simp only [List.mem_map] at hx hy
  obtain ⟨a, _, rfl⟩ := hx
  obtain ⟨b, _, hb⟩ := hy
  exact Sum.inr_ne_inl hb

private theorem mem_enumSum {α β : Type} {l₁ : List α} {l₂ : List β} (h₁ : ∀ a, a ∈ l₁)
    (h₂ : ∀ b, b ∈ l₂) (x : α ⊕ β) : x ∈ enumSum l₁ l₂ := by
  cases x with
  | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (h₁ a))
  | inr b => exact List.mem_append_right _ (List.mem_map_of_mem (h₂ b))

private theorem map_enumSum {α β γ : Type} (l₁ : List α) (l₂ : List β) (f : α ⊕ β → γ) :
    (enumSum l₁ l₂).map f = l₁.map (fun a => f (.inl a)) ++ l₂.map (fun b => f (.inr b)) := by
  simp [enumSum, Function.comp_def]

private theorem map_finRange_getD {β : Type} {N : ℕ} (A : List ℕ) (hA : A.length = N)
    (f : ℕ → β) : (List.finRange N).map (fun i : Fin N => f (A.getD i 0)) = A.map f := by
  subst hA
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp

private theorem map_finRange_getD_self {N : ℕ} (A : List ℕ) (hA : A.length = N) :
    (List.finRange N).map (fun i : Fin N => A.getD i 0) = A := by
  have := map_finRange_getD A hA id
  rwa [List.map_id] at this

private theorem nodup_finRange_prod (N M : ℕ) : (List.finRange N ×ˢ List.finRange M).Nodup :=
  (List.nodup_finRange N).product (List.nodup_finRange M)

private theorem mem_finRange_prod {N M : ℕ} (x : Fin N × Fin M) :
    x ∈ List.finRange N ×ˢ List.finRange M :=
  List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩

/-! ### Quadruples -/

-- Permutations of the last three lists make every position's four entries sum to `S`.
private def Typed4 (N S : ℕ) (A B C D : List ℕ) : Prop :=
  ∃ σ γ δ : Equiv.Perm (Fin N), ∀ i : Fin N,
    A.getD i 0 + B.getD (σ i) 0 + C.getD (γ i) 0 + D.getD (δ i) 0 = S

-- Matching the positions of two injections by values, from a value-preserving bijection
-- between the complements of their ranges.
private theorem exists_perm_of_compl {N : ℕ} {P : Type} [Finite P]
    (val : P → ℕ) (fA fB : Fin N → P) (hA : Function.Injective fA)
    (hB : Function.Injective fB) (κ : P → P)
    (hmaps : ∀ π, π ∉ Set.range fA → κ π ∉ Set.range fB)
    (hinj : ∀ π π', π ∉ Set.range fA → π' ∉ Set.range fA → κ π = κ π' → π = π')
    (hsurj : ∀ π', π' ∉ Set.range fB → ∃ π, π ∉ Set.range fA ∧ κ π = π')
    (hval : ∀ π, π ∉ Set.range fA → val (κ π) = val π) :
    ∃ ρ : Equiv.Perm (Fin N), ∀ i, val (fB (ρ i)) = val (fA i) := by
  classical
  have := Fintype.ofFinite P
  -- The fibres of `val` on the range of an injection, counted from the complement.
  have hrange : ∀ (f : Fin N → P), Function.Injective f → ∀ c,
      (univ.filter fun i => val (f i) = c).card =
        (univ.filter fun π => val π = c).card -
          (univ.filter fun π => π ∉ Set.range f ∧ val π = c).card := by
    intro f hf c
    have h₁ : (univ.filter fun i => val (f i) = c).card =
        (univ.filter fun π => π ∈ Set.range f ∧ val π = c).card := by
      rw [← card_image_of_injective _ hf]
      congr 1
      ext π
      simp only [mem_image, mem_filter, mem_univ, true_and, Set.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, hi⟩
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩
    have h₂ := card_filter_add_card_filter_not
      (s := univ.filter fun π => val π = c) (fun π => π ∈ Set.range f)
    rw [filter_filter, filter_filter] at h₂
    have e₁ : (univ.filter fun π => val π = c ∧ π ∈ Set.range f) =
        univ.filter fun π => π ∈ Set.range f ∧ val π = c := by
      ext π; simp [and_comm]
    have e₂ : (univ.filter fun π => val π = c ∧ π ∉ Set.range f) =
        univ.filter fun π => π ∉ Set.range f ∧ val π = c := by
      ext π; simp [and_comm]
    rw [e₁, e₂] at h₂
    omega
  have hcompl : ∀ c, (univ.filter fun π => π ∉ Set.range fA ∧ val π = c).card =
      (univ.filter fun π => π ∉ Set.range fB ∧ val π = c).card := by
    intro c
    refine card_bij (fun π _ => κ π) ?_ ?_ ?_
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      exact ⟨hmaps π hπ.1, (hval π hπ.1).trans hπ.2⟩
    · intro π hπ π' hπ' h
      simp only [mem_filter, mem_univ, true_and] at hπ hπ'
      exact hinj π π' hπ.1 hπ'.1 h
    · intro π' hπ'
      simp only [mem_filter, mem_univ, true_and] at hπ'
      obtain ⟨π, hπ, rfl⟩ := hsurj π' hπ'.1
      refine ⟨π, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hπ, (hval π hπ).symm.trans hπ'.2⟩
  have hcount : ∀ c, Fintype.card {i // val (fA i) = c} = Fintype.card {i // val (fB i) = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype, hrange fA hA c, hrange fB hB c, hcompl c]
  refine ⟨Equiv.ofFiberEquiv (f := fun i => val (fA i)) (g := fun i => val (fB i))
    (fun c => Fintype.equivOfCardEq (hcount c)), fun i => ?_⟩
  exact Equiv.ofFiberEquiv_map (f := fun i => val (fA i)) (g := fun i => val (fB i)) _ i

/-! ### From quadruples to triples -/

-- The items of the 3-PARTITION instance built from four lists `A`, `B`, `C`, `D` and a target
-- `S`, with the tag base `3 S + 1`.
private def gadgetItems (S : ℕ) (A B C D : List ℕ) : List ℕ :=
  A.map (fun a => (3 * S + 1) + a) ++ B.map (fun b => 4 * (3 * S + 1) + b) ++
    A.flatMap (fun a => B.map fun b => 80 * (3 * S + 1) + (S - (a + b))) ++
    A.flatMap (fun a => B.map fun b => 5 * (3 * S + 1) + (a + b)) ++
    C.map (fun c => 16 * (3 * S + 1) + c) ++ D.map (fun d => 64 * (3 * S + 1) + d) ++
    List.replicate (A.length * (A.length - 1)) 0

private def gadgetTarget (S : ℕ) : ℕ := 85 * (3 * S + 1) + S

-- The items, by kind: `A`, `B`, pairs, copairs, `C`, `D`, fillers.
private abbrev GItem (N : ℕ) :=
  Fin N ⊕ Fin N ⊕ (Fin N × Fin N) ⊕ (Fin N × Fin N) ⊕ Fin N ⊕ Fin N ⊕ (Fin N × Fin (N - 1))

private def gVal (S : ℕ) (A B C D : List ℕ) {N : ℕ} : GItem N → ℕ
  | .inl i => (3 * S + 1) + A.getD i 0
  | .inr (.inl j) => 4 * (3 * S + 1) + B.getD j 0
  | .inr (.inr (.inl ij)) => 80 * (3 * S + 1) + (S - (A.getD ij.1 0 + B.getD ij.2 0))
  | .inr (.inr (.inr (.inl ij))) => 5 * (3 * S + 1) + (A.getD ij.1 0 + B.getD ij.2 0)
  | .inr (.inr (.inr (.inr (.inl k)))) => 16 * (3 * S + 1) + C.getD k 0
  | .inr (.inr (.inr (.inr (.inr (.inl l))))) => 64 * (3 * S + 1) + D.getD l 0
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => 0

private def gEnum (N : ℕ) : List (GItem N) :=
  enumSum (List.finRange N) <| enumSum (List.finRange N) <|
    enumSum (List.finRange N ×ˢ List.finRange N) <|
      enumSum (List.finRange N ×ˢ List.finRange N) <| enumSum (List.finRange N) <|
        enumSum (List.finRange N) (List.finRange N ×ˢ List.finRange (N - 1))

private theorem nodup_gEnum (N : ℕ) : (gEnum N).Nodup := by
  have hf := List.nodup_finRange N
  unfold gEnum
  exact nodup_enumSum hf <| nodup_enumSum hf <| nodup_enumSum (nodup_finRange_prod N N) <|
    nodup_enumSum (nodup_finRange_prod N N) <| nodup_enumSum hf <|
      nodup_enumSum hf (nodup_finRange_prod N (N - 1))

private theorem mem_gEnum (N : ℕ) (x : GItem N) : x ∈ gEnum N := by
  have hf := List.mem_finRange (n := N)
  unfold gEnum
  exact mem_enumSum hf (mem_enumSum hf (mem_enumSum mem_finRange_prod
    (mem_enumSum mem_finRange_prod (mem_enumSum hf (mem_enumSum hf mem_finRange_prod))))) x

private theorem map_product_finRange {β : Type} {N : ℕ} (A B : List ℕ) (hA : A.length = N)
    (hB : B.length = N) (g : ℕ → ℕ → β) :
    (List.finRange N ×ˢ List.finRange N).map (fun ij => g (A.getD ij.1 0) (B.getD ij.2 0)) =
      A.flatMap (fun a => B.map (g a)) := by
  simp only [SProd.sprod, List.product, List.map_flatMap, List.map_map, Function.comp_def]
  have hA' : A = (List.finRange N).map (fun i : Fin N => A.getD i 0) := by
    have := map_finRange_getD A hA id
    rw [List.map_id] at this
    exact this.symm
  conv_rhs => rw [hA', List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  exact map_finRange_getD B hB (g (A.getD i 0))

private theorem gadgetItems_eq {N S : ℕ} {A B C D : List ℕ} (hA : A.length = N)
    (hB : B.length = N) (hC : C.length = N) (hD : D.length = N) :
    gadgetItems S A B C D = (gEnum N).map (gVal S A B C D) := by
  simp only [gEnum, map_enumSum, gVal]
  rw [map_finRange_getD A hA (fun a => (3 * S + 1) + a), map_finRange_getD B hB,
    map_finRange_getD C hC (fun c => 16 * (3 * S + 1) + c),
    map_finRange_getD D hD (fun d => 64 * (3 * S + 1) + d),
    map_product_finRange A B hA hB (fun a b => 80 * (3 * S + 1) + (S - (a + b))),
    map_product_finRange A B hA hB (fun a b => 5 * (3 * S + 1) + (a + b))]
  simp only [gadgetItems, List.append_assoc, hA, List.map_const', List.length_product,
    List.length_finRange]

private theorem length_gadgetItems {N S : ℕ} {A B C D : List ℕ} (hA : A.length = N)
    (hB : B.length = N) (hC : C.length = N) (hD : D.length = N) :
    (gadgetItems S A B C D).length = 3 * (N * N + N) := by
  simp only [gadgetItems, List.length_append, List.length_map, List.length_flatMap,
    List.length_replicate, hA, hB, hC, hD, List.map_const', List.sum_replicate, smul_eq_mul]
  rcases N with _ | N
  · simp
  · simp only [Nat.add_sub_cancel]; ring

-- Bins of three kinds: a quadruple's first half, its second half, and an unused pair.
private abbrev GBin (N : ℕ) := Fin N ⊕ Fin N ⊕ (Fin N × Fin (N - 1))

-- The tag and the value of an item: `gVal = (3 S + 1) * gTag + gW`.
private def gTag {N : ℕ} : GItem N → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 4
  | .inr (.inr (.inl _)) => 80
  | .inr (.inr (.inr (.inl _))) => 5
  | .inr (.inr (.inr (.inr (.inl _)))) => 16
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 64
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => 0

private def gW (S : ℕ) (A B C D : List ℕ) {N : ℕ} : GItem N → ℕ
  | .inl i => A.getD i 0
  | .inr (.inl j) => B.getD j 0
  | .inr (.inr (.inl ij)) => S - (A.getD ij.1 0 + B.getD ij.2 0)
  | .inr (.inr (.inr (.inl ij))) => A.getD ij.1 0 + B.getD ij.2 0
  | .inr (.inr (.inr (.inr (.inl k)))) => C.getD k 0
  | .inr (.inr (.inr (.inr (.inr (.inl l))))) => D.getD l 0
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => 0

private theorem gVal_eq (S : ℕ) (A B C D : List ℕ) {N : ℕ} (x : GItem N) :
    gVal S A B C D x = (3 * S + 1) * gTag x + gW S A B C D x := by
  rcases x with i | j | ij | ij | k | l | f <;> simp [gVal, gTag, gW] <;> ring

-- The kinds of items.
private abbrev ia {N : ℕ} (i : Fin N) : GItem N := .inl i
private abbrev ib {N : ℕ} (j : Fin N) : GItem N := .inr (.inl j)
private abbrev ip {N : ℕ} (π : Fin N × Fin N) : GItem N := .inr (.inr (.inl π))
private abbrev iq {N : ℕ} (π : Fin N × Fin N) : GItem N := .inr (.inr (.inr (.inl π)))
private abbrev ic {N : ℕ} (k : Fin N) : GItem N := .inr (.inr (.inr (.inr (.inl k))))
private abbrev idd {N : ℕ} (l : Fin N) : GItem N := .inr (.inr (.inr (.inr (.inr (.inl l)))))
private abbrev ifl {N : ℕ} (f : Fin N × Fin (N - 1)) : GItem N :=
  .inr (.inr (.inr (.inr (.inr (.inr f)))))

-- A sum over the items of one bin, split by kind.
private theorem gsum_split {N : ℕ} {β : Type} [DecidableEq β] (bin : GItem N → β) (t : β)
    (g : GItem N → ℕ) :
    ∑ x ∈ univ.filter (fun x => bin x = t), g x =
      ∑ i ∈ univ.filter (fun i => bin (ia i) = t), g (ia i) +
      ∑ j ∈ univ.filter (fun j => bin (ib j) = t), g (ib j) +
      ∑ π ∈ univ.filter (fun π => bin (ip π) = t), g (ip π) +
      ∑ π ∈ univ.filter (fun π => bin (iq π) = t), g (iq π) +
      ∑ k ∈ univ.filter (fun k => bin (ic k) = t), g (ic k) +
      ∑ l ∈ univ.filter (fun l => bin (idd l) = t), g (idd l) +
      ∑ f ∈ univ.filter (fun f => bin (ifl f) = t), g (ifl f) := by
  simp only [sum_filter, Fintype.sum_sum_type, add_assoc]


-- The kinds in one bin of a packing of the gadget: a first half of a quadruple (`A`, `B`, pair),
-- its second half (copair, `C`, `D`), or an unused pair (pair, copair, filler).
private theorem gbin_shape {N S : ℕ} {A B C D : List ℕ}
    (hAB : ∀ i j : Fin N, A.getD i 0 + B.getD j 0 ≤ S) (hC : ∀ k : Fin N, C.getD k 0 ≤ S)
    (hD : ∀ l : Fin N, D.getD l 0 ≤ S) {β : Type} [DecidableEq β] (bin : GItem N → β) (t : β)
    (hcard : (univ.filter fun x => bin x = t).card = 3)
    (hsum : ∑ x ∈ univ.filter (fun x => bin x = t), gVal S A B C D x = gadgetTarget S) :
    (((univ.filter fun i => bin (ia i) = t).card = 1 ∧
        (univ.filter fun j => bin (ib j) = t).card = 1 ∧
        (univ.filter fun π => bin (ip π) = t).card = 1 ∧
        (univ.filter fun π => bin (iq π) = t).card = 0 ∧
        (univ.filter fun k => bin (ic k) = t).card = 0 ∧
        (univ.filter fun l => bin (idd l) = t).card = 0 ∧
        (univ.filter fun f => bin (ifl f) = t).card = 0) ∨
      ((univ.filter fun i => bin (ia i) = t).card = 0 ∧
        (univ.filter fun j => bin (ib j) = t).card = 0 ∧
        (univ.filter fun π => bin (ip π) = t).card = 0 ∧
        (univ.filter fun π => bin (iq π) = t).card = 1 ∧
        (univ.filter fun k => bin (ic k) = t).card = 1 ∧
        (univ.filter fun l => bin (idd l) = t).card = 1 ∧
        (univ.filter fun f => bin (ifl f) = t).card = 0) ∨
      ((univ.filter fun i => bin (ia i) = t).card = 0 ∧
        (univ.filter fun j => bin (ib j) = t).card = 0 ∧
        (univ.filter fun π => bin (ip π) = t).card = 1 ∧
        (univ.filter fun π => bin (iq π) = t).card = 1 ∧
        (univ.filter fun k => bin (ic k) = t).card = 0 ∧
        (univ.filter fun l => bin (idd l) = t).card = 0 ∧
        (univ.filter fun f => bin (ifl f) = t).card = 1)) ∧
    ∑ x ∈ univ.filter (fun x => bin x = t), gW S A B C D x = S := by
  have hwle : ∀ x : GItem N, gW S A B C D x ≤ S := by
    intro x
    rcases x with i | j | ij | ij | k | l | f
    · have := hAB i i; simp only [gW]; omega
    · have := hAB j j; simp only [gW]; omega
    · simp only [gW]; omega
    · exact hAB ij.1 ij.2
    · exact hC k
    · exact hD l
    · simp [gW]
  have hR : ∑ x ∈ univ.filter (fun x => bin x = t), gW S A B C D x ≤ 3 * S := by
    have := sum_le_card_nsmul (univ.filter fun x => bin x = t) (gW S A B C D) S
      (fun x _ => hwle x)
    rwa [hcard, smul_eq_mul] at this
  have hsplit : ∑ x ∈ univ.filter (fun x => bin x = t), gVal S A B C D x =
      (3 * S + 1) * ∑ x ∈ univ.filter (fun x => bin x = t), gTag x +
        ∑ x ∈ univ.filter (fun x => bin x = t), gW S A B C D x := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => gVal_eq S A B C D x
  rw [hsplit, gadgetTarget] at hsum
  set T := ∑ x ∈ univ.filter (fun x => bin x = t), gTag x with hT
  set R := ∑ x ∈ univ.filter (fun x => bin x = t), gW S A B C D x
  have hT85 : T = 85 := by
    rcases lt_trichotomy T 85 with h | h | h
    · have := Nat.mul_le_mul_left (3 * S + 1) (show T ≤ 84 by omega)
      omega
    · exact h
    · have := Nat.mul_le_mul_left (3 * S + 1) (show 86 ≤ T by omega)
      omega
  refine ⟨?_, by rw [hT85] at hsum; omega⟩
  have htag := gsum_split bin t gTag
  rw [← hT, hT85] at htag
  have hcnt := gsum_split bin t (fun _ => 1)
  rw [← card_eq_sum_ones, hcard] at hcnt
  simp only [gTag, sum_const, smul_eq_mul, mul_one, mul_zero, add_zero] at htag hcnt
  generalize (univ.filter fun i => bin (ia i) = t).card = a at htag hcnt ⊢
  generalize (univ.filter fun j => bin (ib j) = t).card = b at htag hcnt ⊢
  generalize (univ.filter fun π => bin (ip π) = t).card = c at htag hcnt ⊢
  generalize (univ.filter fun π => bin (iq π) = t).card = d at htag hcnt ⊢
  generalize (univ.filter fun k => bin (ic k) = t).card = e at htag hcnt ⊢
  generalize (univ.filter fun l => bin (idd l) = t).card = f at htag hcnt ⊢
  generalize (univ.filter fun f => bin (ifl f) = t).card = g at htag hcnt ⊢
  have hc : c ≤ 1 := by omega
  have hf : f ≤ 1 := by omega
  have he : e ≤ 3 := by omega
  interval_cases c <;> interval_cases f <;> interval_cases e <;> omega

private theorem filter_eq_singleton {α β : Type} [Fintype α] [DecidableEq β] {p : α → β} {t : β}
    {x : α} (h : (univ.filter fun y => p y = t).card = 1) (hx : p x = t) :
    univ.filter (fun y => p y = t) = {x} := by
  obtain ⟨y, hy⟩ := card_eq_one.mp h
  have hmem : x ∈ univ.filter (fun y => p y = t) := by simp [hx]
  rw [hy, mem_singleton] at hmem
  rw [hy, hmem]

private theorem eq_of_filter_eq_singleton {α β : Type} [Fintype α] [DecidableEq β] {p : α → β}
    {t : β} {x : α} (h : univ.filter (fun y => p y = t) = {x}) : p x = t := by
  have hmem : x ∈ univ.filter (fun y => p y = t) := by rw [h]; exact mem_singleton_self x
  simpa using hmem

private theorem typed4_of_packs_gadget {N S : ℕ} {A B C D : List ℕ}
    (hAB : ∀ i j : Fin N, A.getD i 0 + B.getD j 0 ≤ S) (hC : ∀ k : Fin N, C.getD k 0 ≤ S)
    (hD : ∀ l : Fin N, D.getD l 0 ≤ S) {β : Type} [DecidableEq β]
    (h : Packs 3 (GItem N) β (gVal S A B C D) (gadgetTarget S)) : Typed4 N S A B C D := by
  classical
  obtain ⟨bin, hbin⟩ := h
  have shape := fun t => gbin_shape hAB hC hD bin t (hbin t).1 (hbin t).2
  have hvalS : ∀ π : Fin N × Fin N, A.getD π.1 0 + B.getD π.2 0 ≤ S := fun π => hAB π.1 π.2
  -- A pair bin, a copair bin.
  have typeA : ∀ i : Fin N,
      (univ.filter fun i' => bin (ia i') = bin (ia i)).card = 1 ∧
      (univ.filter fun j => bin (ib j) = bin (ia i)).card = 1 ∧
      (univ.filter fun π => bin (ip π) = bin (ia i)).card = 1 ∧
      (univ.filter fun π => bin (iq π) = bin (ia i)).card = 0 ∧
      (univ.filter fun k => bin (ic k) = bin (ia i)).card = 0 ∧
      (univ.filter fun l => bin (idd l) = bin (ia i)).card = 0 ∧
      (univ.filter fun f => bin (ifl f) = bin (ia i)).card = 0 := by
    intro i
    have hpos : 0 < (univ.filter fun i' => bin (ia i') = bin (ia i)).card :=
      card_pos.mpr ⟨i, by simp⟩
    rcases (shape (bin (ia i))).1 with h | h | h
    · exact h
    · exact absurd h.1 hpos.ne'
    · exact absurd h.1 hpos.ne'
  have typeB : ∀ k : Fin N,
      (univ.filter fun i => bin (ia i) = bin (ic k)).card = 0 ∧
      (univ.filter fun j => bin (ib j) = bin (ic k)).card = 0 ∧
      (univ.filter fun π => bin (ip π) = bin (ic k)).card = 0 ∧
      (univ.filter fun π => bin (iq π) = bin (ic k)).card = 1 ∧
      (univ.filter fun k' => bin (ic k') = bin (ic k)).card = 1 ∧
      (univ.filter fun l => bin (idd l) = bin (ic k)).card = 1 ∧
      (univ.filter fun f => bin (ifl f) = bin (ic k)).card = 0 := by
    intro k
    have hpos : 0 < (univ.filter fun k' => bin (ic k') = bin (ic k)).card :=
      card_pos.mpr ⟨k, by simp⟩
    rcases (shape (bin (ic k))).1 with h | h | h
    · exact absurd h.2.2.2.2.1 hpos.ne'
    · exact h
    · exact absurd h.2.2.2.2.1 hpos.ne'
  have hσ' : ∀ i, ∃ j, (univ.filter fun j => bin (ib j) = bin (ia i)) = {j} :=
    fun i => card_eq_one.mp (typeA i).2.1
  choose σ hσ using hσ'
  have hπA' : ∀ i, ∃ π, (univ.filter fun π => bin (ip π) = bin (ia i)) = {π} :=
    fun i => card_eq_one.mp (typeA i).2.2.1
  choose πA hπA using hπA'
  have hπB' : ∀ k, ∃ π, (univ.filter fun π => bin (iq π) = bin (ic k)) = {π} :=
    fun k => card_eq_one.mp (typeB k).2.2.2.1
  choose πB hπB using hπB'
  have hτ' : ∀ k, ∃ l, (univ.filter fun l => bin (idd l) = bin (ic k)) = {l} :=
    fun k => card_eq_one.mp (typeB k).2.2.2.2.2.1
  choose τ hτ using hτ'
  have hAi : ∀ i, (univ.filter fun i' => bin (ia i') = bin (ia i)) = {i} :=
    fun i => filter_eq_singleton (typeA i).1 rfl
  have hCk : ∀ k, (univ.filter fun k' => bin (ic k') = bin (ic k)) = {k} :=
    fun k => filter_eq_singleton (typeB k).2.2.2.2.1 rfl
  -- The four maps are injective.
  have hσinj : Function.Injective σ := by
    intro i i' hii
    have h₁ := eq_of_filter_eq_singleton (hσ i)
    have h₂ := eq_of_filter_eq_singleton (hσ i')
    rw [hii] at h₁
    have : bin (ia i') = bin (ia i) := h₂.symm.trans h₁
    have hmem : i' ∈ univ.filter (fun i'' => bin (ia i'') = bin (ia i)) := by simp [this]
    rw [hAi i, mem_singleton] at hmem
    exact hmem.symm
  have hπAinj : Function.Injective πA := by
    intro i i' hii
    have h₁ := eq_of_filter_eq_singleton (hπA i)
    have h₂ := eq_of_filter_eq_singleton (hπA i')
    rw [hii] at h₁
    have : bin (ia i') = bin (ia i) := h₂.symm.trans h₁
    have hmem : i' ∈ univ.filter (fun i'' => bin (ia i'') = bin (ia i)) := by simp [this]
    rw [hAi i, mem_singleton] at hmem
    exact hmem.symm
  have hτinj : Function.Injective τ := by
    intro k k' hkk
    have h₁ := eq_of_filter_eq_singleton (hτ k)
    have h₂ := eq_of_filter_eq_singleton (hτ k')
    rw [hkk] at h₁
    have : bin (ic k') = bin (ic k) := h₂.symm.trans h₁
    have hmem : k' ∈ univ.filter (fun k'' => bin (ic k'') = bin (ic k)) := by simp [this]
    rw [hCk k, mem_singleton] at hmem
    exact hmem.symm
  have hπBinj : Function.Injective πB := by
    intro k k' hkk
    have h₁ := eq_of_filter_eq_singleton (hπB k)
    have h₂ := eq_of_filter_eq_singleton (hπB k')
    rw [hkk] at h₁
    have : bin (ic k') = bin (ic k) := h₂.symm.trans h₁
    have hmem : k' ∈ univ.filter (fun k'' => bin (ic k'') = bin (ic k)) := by simp [this]
    rw [hCk k, mem_singleton] at hmem
    exact hmem.symm
  -- The values in the bins of the first and second halves.
  have hvalA : ∀ i : Fin N,
      A.getD i 0 + B.getD (σ i) 0 = A.getD (πA i).1 0 + B.getD (πA i).2 0 := by
    intro i
    have hs := (shape (bin (ia i))).2
    rw [gsum_split bin (bin (ia i)) (gW S A B C D), hAi i, hσ i, hπA i,
      card_eq_zero.mp (typeA i).2.2.2.1, card_eq_zero.mp (typeA i).2.2.2.2.1,
      card_eq_zero.mp (typeA i).2.2.2.2.2.1, card_eq_zero.mp (typeA i).2.2.2.2.2.2] at hs
    simp only [sum_singleton, sum_empty, add_zero, gW] at hs
    have := hvalS (πA i)
    omega
  have hvalB : ∀ k : Fin N,
      A.getD (πB k).1 0 + B.getD (πB k).2 0 + C.getD k 0 + D.getD (τ k) 0 = S := by
    intro k
    have hs := (shape (bin (ic k))).2
    rw [gsum_split bin (bin (ic k)) (gW S A B C D), card_eq_zero.mp (typeB k).1,
      card_eq_zero.mp (typeB k).2.1, card_eq_zero.mp (typeB k).2.2.1, hπB k, hCk k, hτ k,
      card_eq_zero.mp (typeB k).2.2.2.2.2.2] at hs
    simp only [sum_singleton, sum_empty, zero_add, add_zero, gW] at hs
    omega
  -- An unused pair shares its bin with one copair.
  have hκ' : ∀ π, ∃ π', (univ.filter fun π'' => bin (iq π'') = bin (ip π)).card = 1 →
      (univ.filter fun π'' => bin (iq π'') = bin (ip π)) = {π'} := by
    intro π
    by_cases h : (univ.filter fun π'' => bin (iq π'') = bin (ip π)).card = 1
    · obtain ⟨π', hπ'⟩ := card_eq_one.mp h
      exact ⟨π', fun _ => hπ'⟩
    · exact ⟨π, fun h' => absurd h' h⟩
  choose κ hκ using hκ'
  have typeC : ∀ π, π ∉ Set.range πA →
      (univ.filter fun i => bin (ia i) = bin (ip π)).card = 0 ∧
      (univ.filter fun j => bin (ib j) = bin (ip π)).card = 0 ∧
      (univ.filter fun π' => bin (ip π') = bin (ip π)).card = 1 ∧
      (univ.filter fun π' => bin (iq π') = bin (ip π)).card = 1 ∧
      (univ.filter fun k => bin (ic k) = bin (ip π)).card = 0 ∧
      (univ.filter fun l => bin (idd l) = bin (ip π)).card = 0 ∧
      (univ.filter fun f => bin (ifl f) = bin (ip π)).card = 1 := by
    intro π hπ
    have hpos : 0 < (univ.filter fun π' => bin (ip π') = bin (ip π)).card :=
      card_pos.mpr ⟨π, by simp⟩
    rcases (shape (bin (ip π))).1 with h | h | h
    · exfalso
      obtain ⟨i, hi⟩ := card_eq_one.mp h.1
      have hbi := eq_of_filter_eq_singleton hi
      apply hπ
      refine ⟨i, ?_⟩
      have hmem : π ∈ univ.filter (fun π' => bin (ip π') = bin (ia i)) := by simp [hbi]
      rw [hπA i, mem_singleton] at hmem
      exact hmem.symm
    · exact absurd h.2.2.1 hpos.ne'
    · exact h
  have hκval : ∀ π, π ∉ Set.range πA →
      A.getD (κ π).1 0 + B.getD (κ π).2 0 = A.getD π.1 0 + B.getD π.2 0 := by
    intro π hπ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := typeC π hπ
    have hs := (shape (bin (ip π))).2
    obtain ⟨f, hf⟩ := card_eq_one.mp h7
    rw [gsum_split bin (bin (ip π)) (gW S A B C D), card_eq_zero.mp h1, card_eq_zero.mp h2,
      filter_eq_singleton h3 rfl, hκ π h4, card_eq_zero.mp h5, card_eq_zero.mp h6, hf] at hs
    simp only [sum_singleton, sum_empty, zero_add, add_zero, gW] at hs
    have := hvalS π
    omega
  have hmaps : ∀ π, π ∉ Set.range πA → κ π ∉ Set.range πB := by
    rintro π hπ ⟨k, hk⟩
    have hb1 : bin (iq (κ π)) = bin (ip π) :=
      eq_of_filter_eq_singleton (p := fun π => bin (iq π)) (hκ π (typeC π hπ).2.2.2.1)
    have hb2 : bin (iq (πB k)) = bin (ic k) :=
      eq_of_filter_eq_singleton (p := fun π => bin (iq π)) (hπB k)
    rw [hk] at hb2
    have heq : bin (ip π) = bin (ic k) := hb1.symm.trans hb2
    have h0 := (typeB k).2.2.1
    rw [← heq] at h0
    have hpos : 0 < (univ.filter fun π' => bin (ip π') = bin (ip π)).card :=
      card_pos.mpr ⟨π, by simp⟩
    omega
  have hinj : ∀ π π', π ∉ Set.range πA → π' ∉ Set.range πA → κ π = κ π' → π = π' := by
    intro π π' hπ hπ' hκeq
    have hb1 : bin (iq (κ π)) = bin (ip π) :=
      eq_of_filter_eq_singleton (p := fun π => bin (iq π)) (hκ π (typeC π hπ).2.2.2.1)
    have hb2 : bin (iq (κ π')) = bin (ip π') :=
      eq_of_filter_eq_singleton (p := fun π => bin (iq π)) (hκ π' (typeC π' hπ').2.2.2.1)
    rw [hκeq] at hb1
    have heq : bin (ip π') = bin (ip π) := hb2.symm.trans hb1
    have hmem : π' ∈ univ.filter (fun π'' => bin (ip π'') = bin (ip π)) := by simp [heq]
    rw [filter_eq_singleton (typeC π hπ).2.2.1 rfl, mem_singleton] at hmem
    exact hmem.symm
  have hsurj : ∀ π', π' ∉ Set.range πB → ∃ π, π ∉ Set.range πA ∧ κ π = π' := by
    intro π' hπ'
    have hpos : 0 < (univ.filter fun π'' => bin (iq π'') = bin (iq π')).card :=
      card_pos.mpr ⟨π', by simp⟩
    rcases (shape (bin (iq π'))).1 with h | h | h
    · exact absurd h.2.2.2.1 hpos.ne'
    · exfalso
      obtain ⟨k, hk⟩ := card_eq_one.mp h.2.2.2.2.1
      have hbk := eq_of_filter_eq_singleton hk
      apply hπ'
      refine ⟨k, ?_⟩
      have hmem : π' ∈ univ.filter (fun π'' => bin (iq π'') = bin (ic k)) := by simp [hbk]
      rw [hπB k, mem_singleton] at hmem
      exact hmem.symm
    · obtain ⟨π, hπ⟩ := card_eq_one.mp h.2.2.1
      have hbπ := eq_of_filter_eq_singleton hπ
      have hnot : π ∉ Set.range πA := by
        rintro ⟨i, rfl⟩
        have hbi := eq_of_filter_eq_singleton (hπA i)
        have hcard := h.1
        rw [← hbπ, hbi] at hcard
        have hpos' : 0 < (univ.filter fun i' => bin (ia i') = bin (ia i)).card :=
          card_pos.mpr ⟨i, by simp⟩
        omega
      refine ⟨π, hnot, ?_⟩
      have hq := hκ π (by rw [hbπ]; exact h.2.2.2.1)
      rw [hbπ] at hq
      have hmem : π' ∈ univ.filter (fun π'' => bin (iq π'') = bin (iq π')) := by simp
      rw [hq, mem_singleton] at hmem
      exact hmem.symm
  obtain ⟨ρ, hρ⟩ := exists_perm_of_compl (fun π => A.getD π.1 0 + B.getD π.2 0) πA πB
    hπAinj hπBinj κ hmaps hinj hsurj hκval
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj), ρ,
    ρ.trans (Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)), fun i => ?_⟩
  simp only [Equiv.ofBijective_apply, Equiv.trans_apply]
  have h1 := hvalA i
  have h2 := hρ i
  have h3 := hvalB (ρ i)
  omega

-- The `k`-th element of `Fin N` other than `s`, and its inverse.
private def skip {N : ℕ} (s : Fin N) (k : Fin (N - 1)) : Fin N :=
  if k.val < s.val then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩

private def unskip {N : ℕ} (s j : Fin N) (h : j ≠ s) : Fin (N - 1) :=
  if h' : j.val < s.val then ⟨j, by have := s.isLt; omega⟩
  else ⟨j - 1, by have := j.isLt; have := Fin.val_ne_of_ne h; omega⟩

private theorem skip_ne {N : ℕ} (s : Fin N) (k : Fin (N - 1)) : skip s k ≠ s := by
  intro h
  have := congrArg Fin.val h
  unfold skip at this
  split_ifs at this <;> simp at this <;> omega

private theorem unskip_skip {N : ℕ} (s : Fin N) (k : Fin (N - 1)) :
    unskip s (skip s k) (skip_ne s k) = k := by
  apply Fin.ext
  by_cases hk : k.val < s.val
  · have e : skip s k = ⟨k, by omega⟩ := by simp [skip, hk]
    simp only [unskip, e, hk, ↓reduceDIte]
  · have e : skip s k = ⟨k + 1, by omega⟩ := by simp [skip, hk]
    have hk' : ¬ (k.val + 1 < s.val) := by omega
    simp only [unskip, e, hk', ↓reduceDIte]
    simp

private theorem skip_unskip {N : ℕ} (s j : Fin N) (h : j ≠ s) : skip s (unskip s j h) = j := by
  have hj := Fin.val_ne_of_ne h
  apply Fin.ext
  unfold unskip skip
  split_ifs <;> simp at * <;> omega

private theorem packs_gadget_of_typed4 {N S : ℕ} {A B C D : List ℕ}
    (hAB : ∀ i j : Fin N, A.getD i 0 + B.getD j 0 ≤ S) (h : Typed4 N S A B C D) :
    Packs 3 (GItem N) (GBin N) (gVal S A B C D) (gadgetTarget S) := by
  obtain ⟨σ, γ, δ, hq⟩ := h
  let toFun : GBin N × Fin 3 → GItem N := fun p =>
    match p.1 with
    | .inl i => ![ia i, ib (σ i), ip (i, σ i)] p.2
    | .inr (.inl i) => ![iq (i, σ i), ic (γ i), idd (δ i)] p.2
    | .inr (.inr (i, k)) => ![ip (i, skip (σ i) k), iq (i, skip (σ i) k), ifl (i, k)] p.2
  let invFun : GItem N → GBin N × Fin 3
    | .inl i => (.inl i, 0)
    | .inr (.inl j) => (.inl (σ.symm j), 1)
    | .inr (.inr (.inl (i, j))) =>
      if h : j = σ i then (.inl i, 2) else (.inr (.inr (i, unskip (σ i) j h)), 0)
    | .inr (.inr (.inr (.inl (i, j)))) =>
      if h : j = σ i then (.inr (.inl i), 0) else (.inr (.inr (i, unskip (σ i) j h)), 1)
    | .inr (.inr (.inr (.inr (.inl k)))) => (.inr (.inl (γ.symm k)), 1)
    | .inr (.inr (.inr (.inr (.inr (.inl l))))) => (.inr (.inl (δ.symm l)), 2)
    | .inr (.inr (.inr (.inr (.inr (.inr (i, k)))))) => (.inr (.inr (i, k)), 2)
  have hleft : ∀ p, invFun (toFun p) = p := by
    rintro ⟨t, s⟩
    rcases t with i | i | ⟨i, k⟩ <;> fin_cases s <;>
      simp [toFun, invFun, skip_ne, unskip_skip]
  have hright : ∀ x, toFun (invFun x) = x := by
    intro x
    rcases x with i | j | ⟨i, j⟩ | ⟨i, j⟩ | k | l | ⟨i, k⟩
    · simp [toFun, invFun]
    · simp [toFun, invFun]
    · by_cases hj : j = σ i
      · subst hj; simp [toFun, invFun]
      · simp [toFun, invFun, hj, skip_unskip]
    · by_cases hj : j = σ i
      · subst hj; simp [toFun, invFun]
      · simp [toFun, invFun, hj, skip_unskip]
    · simp [toFun, invFun]
    · simp [toFun, invFun]
    · simp [toFun, invFun]
  refine packs_of_equiv ⟨toFun, invFun, hleft, hright⟩ _ _ fun t => ?_
  rw [Fin.sum_univ_three]
  rcases t with i | i | ⟨i, k⟩
  · have := hAB i (σ i)
    simp only [Equiv.coe_fn_mk, toFun, gVal, gadgetTarget]
    simp at this ⊢
    omega
  · have := hq i
    simp only [Equiv.coe_fn_mk, toFun, gVal, gadgetTarget]
    simp at this ⊢
    omega
  · have := hAB i (skip (σ i) k)
    simp only [Equiv.coe_fn_mk, toFun, gVal, gadgetTarget]
    simp at this ⊢
    omega

private theorem gadget_feasible_iff {N S : ℕ} {A B C D : List ℕ} (hA : A.length = N)
    (hB : B.length = N) (hCl : C.length = N) (hDl : D.length = N)
    (hAB : ∀ i j : Fin N, A.getD i 0 + B.getD j 0 ≤ S) (hC : ∀ k : Fin N, C.getD k 0 ≤ S)
    (hD : ∀ l : Fin N, D.getD l 0 ≤ S) :
    ThreePartitionFeasible (gadgetItems S A B C D, gadgetTarget S) ↔ Typed4 N S A B C D := by
  classical
  have hlen := length_gadgetItems (S := S) hA hB hCl hDl
  rw [gadgetItems_eq hA hB hCl hDl] at hlen ⊢
  have hcard : Fintype.card (GBin N) = ((gEnum N).map (gVal S A B C D)).length / 3 := by
    rw [hlen, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rcases N with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  rw [feasible_iff_packs, ← packs_congr_right (Fintype.equivFinOfCardEq hcard),
    packs_map_iff (gEnum N) (nodup_gEnum N) (mem_gEnum N)]
  exact ⟨typed4_of_packs_gadget hAB hC hD, packs_gadget_of_typed4 hAB⟩

/-! ### Exact 4-bin packings with typed items -/

private abbrev Pos4 (N : ℕ) := Fin N ⊕ Fin N ⊕ Fin N ⊕ Fin N

private def val4 (X Y Z T : List ℕ) {N : ℕ} : Pos4 N → ℕ
  | .inl i => X.getD i 0
  | .inr (.inl j) => Y.getD j 0
  | .inr (.inr (.inl k)) => Z.getD k 0
  | .inr (.inr (.inr l)) => T.getD l 0

private def tag4 {N : ℕ} : Pos4 N → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 4
  | .inr (.inr (.inl _)) => 16
  | .inr (.inr (.inr _)) => 64

private theorem sum4_split {N : ℕ} {β : Type} [DecidableEq β] (bin : Pos4 N → β) (t : β)
    (g : Pos4 N → ℕ) :
    ∑ x ∈ univ.filter (fun x => bin x = t), g x =
      ∑ i ∈ univ.filter (fun i => bin (.inl i) = t), g (.inl i) +
      ∑ j ∈ univ.filter (fun j => bin (.inr (.inl j)) = t), g (.inr (.inl j)) +
      ∑ k ∈ univ.filter (fun k => bin (.inr (.inr (.inl k))) = t), g (.inr (.inr (.inl k))) +
      ∑ l ∈ univ.filter (fun l => bin (.inr (.inr (.inr l))) = t), g (.inr (.inr (.inr l))) := by
  simp only [sum_filter, Fintype.sum_sum_type, add_assoc]

private theorem typed4_iff_packs4 {N S W : ℕ} {X Y Z T : List ℕ}
    (hX : ∀ i : Fin N, W ≤ X.getD i 0 ∧ 4 * (X.getD i 0 - W) < W)
    (hY : ∀ i : Fin N, 4 * W ≤ Y.getD i 0 ∧ 4 * (Y.getD i 0 - 4 * W) < W)
    (hZ : ∀ i : Fin N, 16 * W ≤ Z.getD i 0 ∧ 4 * (Z.getD i 0 - 16 * W) < W)
    (hT : ∀ i : Fin N, 64 * W ≤ T.getD i 0 ∧ 4 * (T.getD i 0 - 64 * W) < W)
    (hS : 85 * W ≤ S ∧ S - 85 * W < W) :
    Packs 4 (Pos4 N) (Fin N) (val4 X Y Z T) S ↔ Typed4 N S T X Y Z := by
  classical
  constructor
  · rintro ⟨bin, hbin⟩
    -- Every bin holds one item of each list.
    have hres : ∀ x : Pos4 N, tag4 x * W ≤ val4 X Y Z T x ∧
        4 * (val4 X Y Z T x - tag4 x * W) < W := by
      intro x
      rcases x with i | j | k | l
      · simpa [tag4, val4] using hX i
      · simpa [tag4, val4] using hY j
      · simpa [tag4, val4] using hZ k
      · simpa [tag4, val4] using hT l
    have shape : ∀ t : Fin N,
        (univ.filter fun i => bin (.inl i) = t).card = 1 ∧
        (univ.filter fun j => bin (.inr (.inl j)) = t).card = 1 ∧
        (univ.filter fun k => bin (.inr (.inr (.inl k))) = t).card = 1 ∧
        (univ.filter fun l => bin (.inr (.inr (.inr l))) = t).card = 1 := by
      intro t
      obtain ⟨hcard, hsum⟩ := hbin t
      set F := univ.filter fun x => bin x = t
      have hval : ∑ x ∈ F, val4 X Y Z T x =
          W * ∑ x ∈ F, tag4 x + ∑ x ∈ F, (val4 X Y Z T x - tag4 x * W) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        have := (hres x).1
        rw [mul_comm]; omega
      have hR : 4 * ∑ x ∈ F, (val4 X Y Z T x - tag4 x * W) ≤ 4 * (W - 1) := by
        rw [mul_sum]
        have := sum_le_card_nsmul F (fun x => 4 * (val4 X Y Z T x - tag4 x * W)) (W - 1)
          (fun x _ => by have := (hres x).2; omega)
        rwa [hcard, smul_eq_mul] at this
      set Tg := ∑ x ∈ F, tag4 x with hTg
      set R := ∑ x ∈ F, (val4 X Y Z T x - tag4 x * W)
      have hW : 1 ≤ W := by omega
      have hT85 : Tg = 85 := by
        rcases lt_trichotomy Tg 85 with h | h | h
        · have := Nat.mul_le_mul_left W (show Tg ≤ 84 by omega)
          omega
        · exact h
        · have := Nat.mul_le_mul_left W (show 86 ≤ Tg by omega)
          omega
      have htag := sum4_split bin t tag4
      rw [← hTg, hT85] at htag
      have hcnt := sum4_split bin t (fun _ => 1)
      rw [← card_eq_sum_ones, hcard] at hcnt
      simp only [tag4, sum_const, smul_eq_mul, mul_one] at htag hcnt
      generalize (univ.filter fun i => bin (.inl i) = t).card = a at htag hcnt ⊢
      generalize (univ.filter fun j => bin (.inr (.inl j)) = t).card = b at htag hcnt ⊢
      generalize (univ.filter fun k => bin (.inr (.inr (.inl k))) = t).card = c at htag hcnt ⊢
      generalize (univ.filter fun l => bin (.inr (.inr (.inr l))) = t).card = d at htag hcnt ⊢
      have hd : d ≤ 1 := by omega
      have hc : c ≤ 4 := by omega
      interval_cases d <;> interval_cases c <;> omega
    have hσ' : ∀ l, ∃ i, (univ.filter fun i => bin (.inl i) = bin (.inr (.inr (.inr l)))) = {i} :=
      fun l => card_eq_one.mp (shape _).1
    choose σ hσ using hσ'
    have hγ' : ∀ l, ∃ j,
        (univ.filter fun j => bin (.inr (.inl j)) = bin (.inr (.inr (.inr l)))) = {j} :=
      fun l => card_eq_one.mp (shape _).2.1
    choose γ hγ using hγ'
    have hδ' : ∀ l, ∃ k,
        (univ.filter fun k => bin (.inr (.inr (.inl k))) = bin (.inr (.inr (.inr l)))) = {k} :=
      fun l => card_eq_one.mp (shape _).2.2.1
    choose δ hδ using hδ'
    have hTl : ∀ l, (univ.filter fun l' => bin (.inr (.inr (.inr l'))) =
        bin (.inr (.inr (.inr l)))) = {l} := fun l => filter_eq_singleton (shape _).2.2.2 rfl
    have hσinj : Function.Injective σ := by
      intro l l' hll
      have h₁ := eq_of_filter_eq_singleton (hσ l)
      have h₂ := eq_of_filter_eq_singleton (hσ l')
      rw [hll] at h₁
      have : bin (.inr (.inr (.inr l'))) = bin (.inr (.inr (.inr l))) := h₂.symm.trans h₁
      have hmem : l' ∈ univ.filter (fun l'' => bin (.inr (.inr (.inr l''))) =
          bin (.inr (.inr (.inr l)))) := by simp [this]
      rw [hTl l, mem_singleton] at hmem
      exact hmem.symm
    have hγinj : Function.Injective γ := by
      intro l l' hll
      have h₁ := eq_of_filter_eq_singleton (hγ l)
      have h₂ := eq_of_filter_eq_singleton (hγ l')
      rw [hll] at h₁
      have : bin (.inr (.inr (.inr l'))) = bin (.inr (.inr (.inr l))) := h₂.symm.trans h₁
      have hmem : l' ∈ univ.filter (fun l'' => bin (.inr (.inr (.inr l''))) =
          bin (.inr (.inr (.inr l)))) := by simp [this]
      rw [hTl l, mem_singleton] at hmem
      exact hmem.symm
    have hδinj : Function.Injective δ := by
      intro l l' hll
      have h₁ := eq_of_filter_eq_singleton (hδ l)
      have h₂ := eq_of_filter_eq_singleton (hδ l')
      rw [hll] at h₁
      have : bin (.inr (.inr (.inr l'))) = bin (.inr (.inr (.inr l))) := h₂.symm.trans h₁
      have hmem : l' ∈ univ.filter (fun l'' => bin (.inr (.inr (.inr l''))) =
          bin (.inr (.inr (.inr l)))) := by simp [this]
      rw [hTl l, mem_singleton] at hmem
      exact hmem.symm
    refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj),
      Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγinj),
      Equiv.ofBijective δ (Finite.injective_iff_bijective.mp hδinj), fun l => ?_⟩
    have hs := (hbin (bin (.inr (.inr (.inr l))))).2
    rw [sum4_split bin _ (val4 X Y Z T), hσ l, hγ l, hδ l, hTl l] at hs
    simp only [sum_singleton, val4] at hs
    simp only [Equiv.ofBijective_apply]
    omega
  · rintro ⟨σ, γ, δ, hq⟩
    let toFun : Fin N × Fin 4 → Pos4 N := fun p =>
      ![.inl (σ p.1), .inr (.inl (γ p.1)), .inr (.inr (.inl (δ p.1))), .inr (.inr (.inr p.1))] p.2
    let invFun : Pos4 N → Fin N × Fin 4
      | .inl i => (σ.symm i, 0)
      | .inr (.inl j) => (γ.symm j, 1)
      | .inr (.inr (.inl k)) => (δ.symm k, 2)
      | .inr (.inr (.inr l)) => (l, 3)
    have hleft : ∀ p, invFun (toFun p) = p := by
      rintro ⟨l, s⟩
      fin_cases s <;> simp [toFun, invFun]
    have hright : ∀ x, toFun (invFun x) = x := by
      intro x
      rcases x with i | j | k | l <;> simp [toFun, invFun]
    refine packs_of_equiv ⟨toFun, invFun, hleft, hright⟩ _ _ fun l => ?_
    rw [Fin.sum_univ_four]
    have := hq l
    simp only [Equiv.coe_fn_mk, toFun, val4]
    simp at this ⊢
    omega

private theorem exactFourBin_iff_typed4 {N S W : ℕ} {X Y Z T : List ℕ} (hXl : X.length = N)
    (hYl : Y.length = N) (hZl : Z.length = N) (hTl : T.length = N)
    (hX : ∀ i : Fin N, W ≤ X.getD i 0 ∧ 4 * (X.getD i 0 - W) < W)
    (hY : ∀ i : Fin N, 4 * W ≤ Y.getD i 0 ∧ 4 * (Y.getD i 0 - 4 * W) < W)
    (hZ : ∀ i : Fin N, 16 * W ≤ Z.getD i 0 ∧ 4 * (Z.getD i 0 - 16 * W) < W)
    (hT : ∀ i : Fin N, 64 * W ≤ T.getD i 0 ∧ 4 * (T.getD i 0 - 64 * W) < W)
    (hS : 85 * W ≤ S ∧ S - 85 * W < W) :
    ExactFourBin N S (X ++ Y ++ Z ++ T) ↔ Typed4 N S T X Y Z := by
  classical
  have hf := List.mem_finRange (n := N)
  have hnd := List.nodup_finRange N
  have heq : X ++ Y ++ Z ++ T = (enumSum (List.finRange N) (enumSum (List.finRange N)
      (enumSum (List.finRange N) (List.finRange N)))).map (val4 X Y Z T (N := N)) := by
    simp only [map_enumSum, val4]
    rw [map_finRange_getD_self X hXl, map_finRange_getD_self Y hYl,
      map_finRange_getD_self Z hZl, map_finRange_getD_self T hTl, List.append_assoc,
      List.append_assoc]
  rw [exactFourBin_iff_packs, heq, packs_map_iff _ (nodup_enumSum hnd (nodup_enumSum hnd
    (nodup_enumSum hnd hnd))) (mem_enumSum hf (mem_enumSum hf (mem_enumSum hf hf)))]
  exact typed4_iff_packs4 hX hY hZ hT hS

/-! ### The items of the 3-COLOR construction -/

-- Counting in the families of the construction.
private theorem cnt_map_range {β : Type} (m : ℕ) (h : ℕ → β) (p : β → Bool) :
    (((List.range m).map h).filter p).length = ∑ e ∈ range m, if p (h e) then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih,
      sum_range_succ]
    by_cases hp : p (h m) <;> simp [hp]

private theorem cnt_flatMap_range {β : Type} (n m : ℕ) (g : ℕ → ℕ → β) (p : β → Bool) :
    ((((List.range n).flatMap fun v => (List.range m).map (g v))).filter p).length =
      ∑ v ∈ range n, ∑ e ∈ range m, if p (g v e) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append, ih,
      sum_range_succ, List.flatMap_singleton, cnt_map_range]

-- An injective family hits a value at most once.
private theorem sum_ite_inj (m i : ℕ) (h : ℕ → ℕ)
    (hinj : ∀ e e', e < m → e' < m → h e = h e' → e = e') :
    (∑ e ∈ range m, if h e = i then 1 else 0) = if ∃ e < m, h e = i then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨e₀, he₀, hh⟩ := hex
    rw [sum_eq_single e₀]
    · simp [hh]
    · intro e he hne
      rw [ite_eq_right]
      intro hhe
      exact hne (hinj e e₀ (mem_range.mp he) he₀ (hhe.trans hh.symm))
    · intro h; exact absurd (mem_range.mpr he₀) h
  · refine sum_eq_zero fun e he => ?_
    rw [ite_eq_right]
    intro hhe
    exact hex ⟨e, mem_range.mp he, hhe⟩

private theorem sum_sum_ite_inj (n m i : ℕ) (g : ℕ → ℕ → ℕ)
    (hinj : ∀ v e v' e', v < n → e < m → v' < n → e' < m → g v e = g v' e' → v = v' ∧ e = e') :
    (∑ v ∈ range n, ∑ e ∈ range m, if g v e = i then 1 else 0) =
      if ∃ v < n, ∃ e < m, g v e = i then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨v₀, hv₀, e₀, he₀, hg⟩ := hex
    rw [sum_eq_single v₀]
    · rw [sum_ite_inj m i (g v₀) fun e e' he he' h => (hinj v₀ e v₀ e' hv₀ he hv₀ he' h).2]
      rw [ite_eq_left ⟨e₀, he₀, hg⟩]
    · intro v hv hne
      refine sum_eq_zero fun e he => ?_
      rw [ite_eq_right]
      intro hge
      exact hne (hinj v e v₀ e₀ (mem_range.mp hv) (mem_range.mp he) hv₀ he₀ (hge.trans hg.symm)).1
    · intro h; exact absurd (mem_range.mpr hv₀) h
  · refine sum_eq_zero fun v hv => sum_eq_zero fun e he => ?_
    rw [ite_eq_right]
    intro hge
    exact hex ⟨v, mem_range.mp hv, e, mem_range.mp he, hge⟩

private theorem cnt_map_inj {α : Type} (m i : ℕ) (h : ℕ → α) (f : α → ℕ) (H : ℕ → ℕ)
    (hH : ∀ e, f (h e) = H e) (hinj : ∀ e e', e < m → e' < m → H e = H e' → e = e') :
    (((List.range m).map h).filter fun t => decide (f t = i)).length =
      if ∃ e < m, H e = i then 1 else 0 := by
  rw [cnt_map_range, ← sum_ite_inj m i H hinj]
  simp [hH]

private theorem cnt_flatMap_inj {α : Type} (n m i : ℕ) (g : ℕ → ℕ → α) (f : α → ℕ)
    (G : ℕ → ℕ → ℕ) (hG : ∀ v e, f (g v e) = G v e)
    (hinj : ∀ v e v' e', v < n → e < m → v' < n → e' < m → G v e = G v' e' → v = v' ∧ e = e') :
    ((((List.range n).flatMap fun v => (List.range m).map (g v))).filter
      fun t => decide (f t = i)).length = if ∃ v < n, ∃ e < m, G v e = i then 1 else 0 := by
  rw [cnt_flatMap_range, ← sum_sum_ite_inj n m i G hinj]
  simp [hG]

-- Grid values `3 (e n + v) + c` and block values `3 n m + e (n + 1) + r`.
private theorem grid_inj' {n v v' e e' c c' : ℕ} (hv : v < n) (hv' : v' < n) (hc : c < 3)
    (hc' : c' < 3) (h : 3 * (e * n + v) + c = 3 * (e' * n + v') + c') :
    v = v' ∧ e = e' ∧ c = c' := by
  have key : e * n + v = e' * n + v' ∧ c = c' := by omega
  have hn : 0 < n := by omega
  obtain ⟨d₁, m₁⟩ := (Nat.div_mod_unique hn).2 ⟨(by ring : v + n * e = e * n + v), hv⟩
  obtain ⟨d₂, m₂⟩ := (Nat.div_mod_unique hn).2 ⟨(by ring : v' + n * e' = e' * n + v'), hv'⟩
  rw [key.1] at d₁ m₁
  exact ⟨m₁.symm.trans m₂, d₁.symm.trans d₂, key.2⟩

private theorem block_inj' {n K e e' r r' : ℕ} (hr : r ≤ n) (hr' : r' ≤ n)
    (h : K + e * (n + 1) + r = K + e' * (n + 1) + r') : e = e' ∧ r = r' := by
  have key : e * (n + 1) + r = e' * (n + 1) + r' := by omega
  obtain ⟨d₁, m₁⟩ := (Nat.div_mod_unique (Nat.succ_pos n)).2
    ⟨(by ring : r + (n + 1) * e = e * (n + 1) + r), Nat.lt_succ_of_le hr⟩
  obtain ⟨d₂, m₂⟩ := (Nat.div_mod_unique (Nat.succ_pos n)).2
    ⟨(by ring : r' + (n + 1) * e' = e' * (n + 1) + r'), Nat.lt_succ_of_le hr'⟩
  rw [key] at d₁ m₁
  exact ⟨d₁.symm.trans d₂, m₁.symm.trans m₂⟩

private theorem grid_lt_cut' {n m v e c : ℕ} (hv : v < n) (he : e < m) (hc : c < 3) :
    3 * (e * n + v) + c < 3 * n * m :=
  calc 3 * (e * n + v) + c < 3 * ((e + 1) * n) := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ 3 * (m * n) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right n he)
    _ = 3 * n * m := by ring

-- Every value below `(4 n + 1) m` is a grid value or a block value.
private theorem decomp {n m i : ℕ} (hn : 1 ≤ n) (hi : i < (4 * n + 1) * m) :
    (∃ v < n, ∃ e < m, ∃ c < 3, i = 3 * (e * n + v) + c) ∨
      (∃ e < m, ∃ r ≤ n, i = 3 * n * m + e * (n + 1) + r) := by
  by_cases hc : i < 3 * n * m
  · left
    refine ⟨(i / 3) % n, Nat.mod_lt _ (by omega), (i / 3) / n, ?_, i % 3, Nat.mod_lt _ (by omega),
      ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega), Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    · have h₁ := Nat.div_add_mod (i / 3) n
      have h₂ := Nat.div_add_mod i 3
      rw [Nat.mul_comm n] at h₁
      omega
  · right
    have hy : i - 3 * n * m < m * (n + 1) := by
      have : (4 * n + 1) * m = 3 * n * m + m * (n + 1) := by ring
      omega
    refine ⟨(i - 3 * n * m) / (n + 1), ?_, (i - 3 * n * m) % (n + 1), ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hy
    · have := Nat.mod_lt (i - 3 * n * m) (show 0 < n + 1 by omega); omega
    · have h₁ := Nat.div_add_mod (i - 3 * n * m) (n + 1)
      rw [Nat.mul_comm (n + 1)] at h₁
      omega

-- The rank of `w` among the vertices other than `u` and `v`.
private theorem dummyRank_inj' {u v w₁ w₂ : ℕ} (huv : u ≠ v) (hw₁u : w₁ ≠ u) (hw₁v : w₁ ≠ v)
    (hw₂u : w₂ ≠ u) (hw₂v : w₂ ≠ v) (h : dummyRank u v w₁ = dummyRank u v w₂) : w₁ = w₂ := by
  revert huv hw₁u hw₁v hw₂u hw₂v h
  unfold dummyRank
  split_ifs <;> omega

private theorem dummyRank_surj' {n u v d : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (hd : d + 3 ≤ n) : ∃ w < n, w ≠ u ∧ w ≠ v ∧ dummyRank u v w = d := by
  refine ⟨if d < min u v then d else if d + 1 < max u v then d + 1 else d + 2, ?_⟩
  revert hu hv huv hd
  unfold dummyRank
  split_ifs <;> omega

private theorem dummyRank_le {n u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n) (hwu : w ≠ u)
    (hwv : w ≠ v) (huv : u ≠ v) : dummyRank u v w + 3 ≤ n := by
  simp only [dummyRank]
  by_cases h₁ : u < w <;> by_cases h₂ : v < w <;> simp only [h₁, h₂, ↓reduceIte] <;> omega

private theorem length_range_flatMap_map {β : Type} (n m : ℕ) (g : ℕ → ℕ → β) :
    ((List.range n).flatMap fun v => (List.range m).map (g v)).length = n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.succ_mul]

private theorem length_colorTriples' (n : ℕ) (es : List (ℕ × ℕ)) :
    (colorTriples n es).length = (9 * n + 3) * es.length := by
  simp only [colorTriples, freeTriples, passTriples, absorbTriples, portTriples, List.length_append,
    List.length_map, List.length_range, length_range_flatMap_map]
  ring

-- Block values `3 n m + e (n + 1) + r` lie below `(4 n + 1) m`.
private theorem block_lt {n m e r : ℕ} (he : e < m) (hr : r < n + 1) :
    3 * n * m + e * (n + 1) + r < (4 * n + 1) * m := by
  have : e * (n + 1) + r < m * (n + 1) := by nlinarith
  nlinarith

private theorem colorTriples_bounds' (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hm : 1 ≤ es.length) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ t ∈ colorTriples n es,
      t.1 < (4 * n + 1) * es.length ∧
      t.2.1 < (4 * n + 1) * es.length ∧
      t.2.2 < (4 * n + 1) * es.length := by
  have hcq : 3 * n * es.length ≤ (4 * n + 1) * es.length := Nat.mul_le_mul_right _ (by omega)
  have hg : ∀ {v e c}, v < n → e < es.length → c < 3 →
      3 * (e * n + v) + c < (4 * n + 1) * es.length := fun hv he hc =>
    (grid_lt_cut' hv he hc).trans_le hcq
  intro t ht
  simp only [colorTriples, freeTriples, passTriples, absorbTriples, portTriples, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_range] at ht
  rcases ht with ((((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) |
      ((⟨v, hv, e, he, rfl⟩ | ⟨v, hv, e, he, rfl⟩) | ⟨v, hv, e, he, rfl⟩)) |
      ((⟨v, hv, e, he, rfl⟩ | ⟨v, hv, e, he, rfl⟩) | ⟨v, hv, e, he, rfl⟩)) |
      ((⟨v, hv, e, he, rfl⟩ | ⟨v, hv, e, he, rfl⟩) | ⟨v, hv, e, he, rfl⟩)
  · exact ⟨block_lt he (by omega), block_lt he (by omega), block_lt he (by omega)⟩
  · exact ⟨block_lt he (by omega), block_lt he (by omega), block_lt he (by omega)⟩
  · exact ⟨block_lt he (by omega), block_lt he (by omega), block_lt he (by omega)⟩
  all_goals try exact ⟨hg hv he (by omega), hg hv he (by omega), block_lt he (by omega)⟩
  all_goals try exact ⟨hg hv he (by omega), hg hv (Nat.mod_lt _ (by omega)) (by omega),
    hg hv he (by omega)⟩
  all_goals
    have hmem : es.getD e (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem _
    have huv := hes _ hmem
    split_ifs with h₁ h₂
    · exact ⟨by simpa using block_lt (r := 0) he (by omega), block_lt he (by omega),
        hg hv he (by omega)⟩
    · exact ⟨block_lt he (by omega), block_lt he (by omega), hg hv he (by omega)⟩
    · have := dummyRank_le huv.1 huv.2.1 hv h₁ h₂ huv.2.2
      have hb := block_lt he
        (by omega : 3 + dummyRank (es.getD e (0, 0)).1 (es.getD e (0, 0)).2 v < n + 1)
      exact ⟨by simpa only [Nat.add_assoc] using hb, by simpa only [Nat.add_assoc] using hb,
        hg hv he (by omega)⟩

-- The offset of a port triple's first coordinate in its block.
private def portR (es : List (ℕ × ℕ)) (v e : ℕ) : ℕ :=
  if v = (es.getD e (0, 0)).1 then 0 else if v = (es.getD e (0, 0)).2 then 1
  else 3 + dummyRank (es.getD e (0, 0)).1 (es.getD e (0, 0)).2 v

private theorem getD_edge {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {e : ℕ} (he : e < es.length) :
    (es.getD e (0, 0)).1 < n ∧ (es.getD e (0, 0)).2 < n ∧
      (es.getD e (0, 0)).1 ≠ (es.getD e (0, 0)).2 := by
  apply hes
  rw [List.getD_eq_getElem _ _ he]
  exact List.getElem_mem _

private theorem portR_le {n : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hn : 3 ≤ n) {v e : ℕ} (hv : v < n) (he : e < es.length) : portR es v e ≤ n := by
  have h := getD_edge hes he
  unfold portR
  split_ifs with h₁ h₂
  · omega
  · omega
  · have := dummyRank_le h.1 h.2.1 hv h₁ h₂ h.2.2
    omega

private theorem portR_ne_two (es : List (ℕ × ℕ)) (v e : ℕ) : portR es v e ≠ 2 := by
  unfold portR
  split_ifs <;> omega

private theorem portR_inj {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {v v' e : ℕ} (he : e < es.length)
    (h : portR es v e = portR es v' e) : v = v' := by
  have hg := getD_edge hes he
  unfold portR at h
  set u := (es.getD e (0, 0)).1
  set w := (es.getD e (0, 0)).2
  have huw : u ≠ w := hg.2.2
  by_cases h₁ : v = u
  · simp only [h₁, ↓reduceIte] at h
    split_ifs at h <;> omega
  · by_cases h₂ : v = w
    · simp only [h₂, ↓reduceIte] at h
      split_ifs at h <;> omega
    · simp only [h₁, h₂, ↓reduceIte] at h
      split_ifs at h with h₃ h₄ <;>
        first | omega | exact dummyRank_inj' huw h₁ h₂ h₃ h₄ (by omega)

private theorem portR_surj {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {e r : ℕ} (he : e < es.length)
    (hr : r ≤ n) (hr2 : r ≠ 2) : ∃ v < n, portR es v e = r := by
  have hg := getD_edge hes he
  unfold portR
  set u := (es.getD e (0, 0)).1
  set w := (es.getD e (0, 0)).2
  rcases (show r = 0 ∨ r = 1 ∨ 3 ≤ r by omega) with rfl | rfl | h3
  · exact ⟨u, hg.1, by simp⟩
  · exact ⟨w, hg.2.1, by simp [Ne.symm hg.2.2]⟩
  · obtain ⟨x, hx, hxu, hxw, hd⟩ := dummyRank_surj' hg.1 hg.2.1 hg.2.2 (d := r - 3) (by omega)
    exact ⟨x, hx, by simp only [hxu, hxw, ↓reduceIte, hd]; omega⟩

-- Counting the triples with a given first coordinate.
private theorem mult1 (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (i : ℕ)
    (hi : i < (4 * n + 1) * es.length) :
    ((colorTriples n es).filter (fun t => decide (t.1 = i))).length =
      if i < 3 * n * es.length then 2 else 3 := by
  set m := es.length with hm_def
  have hfree : ∀ c, ((freeTriples n m c).filter fun t => decide (t.1 = i)).length =
      if ∃ e < m, 3 * n * m + e * (n + 1) + 2 = i then 1 else 0 := fun c => by
    unfold freeTriples
    exact cnt_map_inj m i _ (fun t : ℕ × ℕ × ℕ => t.1) (fun e => 3 * n * m + e * (n + 1) + 2)
      (fun e => rfl)
      fun e e' _ _ h => (block_inj' (by omega) (by omega) h).1
  have hpass : ∀ c, c < 3 → ((passTriples n m c).filter fun t => decide (t.1 = i)).length =
      if ∃ v < n, ∃ e < m, 3 * (e * n + v) + c = i then 1 else 0 := fun c hc => by
    unfold passTriples
    exact cnt_flatMap_inj n m i _ (fun t : ℕ × ℕ × ℕ => t.1) (fun v e => 3 * (e * n + v) + c)
      (fun v e => rfl) fun v e v' e' hv _ hv' _ h =>
        ⟨(grid_inj' hv hv' hc hc h).1, (grid_inj' hv hv' hc hc h).2.1⟩
  have habs : ∀ c, c < 3 → ((absorbTriples n m c).filter fun t => decide (t.1 = i)).length =
      if ∃ v < n, ∃ e < m, 3 * (e * n + v) + c = i then 1 else 0 := fun c hc => by
    unfold absorbTriples
    exact cnt_flatMap_inj n m i _ (fun t : ℕ × ℕ × ℕ => t.1) (fun v e => 3 * (e * n + v) + c)
      (fun v e => rfl) fun v e v' e' hv _ hv' _ h =>
        ⟨(grid_inj' hv hv' hc hc h).1, (grid_inj' hv hv' hc hc h).2.1⟩
  have hport : ∀ c, ((portTriples n es c).filter fun t => decide (t.1 = i)).length =
      if ∃ v < n, ∃ e < m, 3 * n * m + e * (n + 1) + portR es v e = i then 1 else 0 :=
    fun c => by
    unfold portTriples
    refine cnt_flatMap_inj n m i _ (fun t : ℕ × ℕ × ℕ => t.1)
      (fun v e => 3 * n * m + e * (n + 1) + portR es v e) (fun v e => ?_)
      fun v e v' e' hv he hv' he' h => ?_
    · simp only [portR]
      split_ifs <;> simp [Nat.add_assoc, hm_def]
    · obtain ⟨hee, hr⟩ := block_inj' (portR_le hes hn hv he) (portR_le hes hn hv' he') h
      subst hee
      exact ⟨portR_inj hes he hr, rfl⟩
  simp only [colorTriples, List.filter_append, List.length_append]
  rw [hfree, hfree, hfree, hpass 0 (by omega), hpass 1 (by omega), hpass 2 (by omega),
    habs 0 (by omega), habs 1 (by omega), habs 2 (by omega), hport, hport, hport]
  rcases decomp (by omega : 1 ≤ n) hi with ⟨v₀, hv₀, e₀, he₀, c₀, hc₀, rfl⟩ |
    ⟨e₀, he₀, r₀, hr₀, rfl⟩
  · -- A grid value: two triples, a pass triple and an absorb triple of colour `c₀`.
    have hlt := grid_lt_cut' hv₀ he₀ hc₀
    have hno : ∀ k, ¬ ∃ e < m, 3 * n * m + e * (n + 1) + k = 3 * (e₀ * n + v₀) + c₀ := by
      rintro k ⟨e, -, h⟩; omega
    have hnoP : ¬ ∃ v < n, ∃ e < m, 3 * n * m + e * (n + 1) + portR es v e =
        3 * (e₀ * n + v₀) + c₀ := by
      rintro ⟨v, -, e, -, h⟩; omega
    have hg : ∀ c, c < 3 → ((∃ v < n, ∃ e < m, 3 * (e * n + v) + c = 3 * (e₀ * n + v₀) + c₀) ↔
        c = c₀) := fun c hc => ⟨fun ⟨v, hv, e, _, h⟩ => (grid_inj' hv hv₀ hc hc₀ h).2.2,
          fun h => ⟨v₀, hv₀, e₀, he₀, by rw [h]⟩⟩
    simp only [hno 2, hnoP, hlt, hg 0 (by omega), hg 1 (by omega), hg 2 (by omega),
      ↓reduceIte]
    interval_cases c₀ <;> simp
  · -- A block value: three free triples (offset 2) or three port triples (other offsets).
    have hge : ¬ 3 * n * m + e₀ * (n + 1) + r₀ < 3 * n * m := by omega
    have hnoG : ∀ c, c < 3 → ¬ ∃ v < n, ∃ e < m, 3 * (e * n + v) + c =
        3 * n * m + e₀ * (n + 1) + r₀ := by
      rintro c hc ⟨v, hv, e, he, h⟩
      have := grid_lt_cut' hv he hc
      omega
    have hF : (∃ e < m, 3 * n * m + e * (n + 1) + 2 = 3 * n * m + e₀ * (n + 1) + r₀) ↔
        r₀ = 2 := ⟨fun ⟨e, _, h⟩ => (block_inj' (by omega) hr₀ h).2.symm,
          fun h => ⟨e₀, he₀, by rw [h]⟩⟩
    have hP : (∃ v < n, ∃ e < m, 3 * n * m + e * (n + 1) + portR es v e =
        3 * n * m + e₀ * (n + 1) + r₀) ↔ r₀ ≠ 2 := by
      constructor
      · rintro ⟨v, hv, e, he, h⟩
        have := (block_inj' (portR_le hes hn hv he) hr₀ h).2
        rw [← this]
        exact portR_ne_two es v e
      · intro h2
        obtain ⟨v, hv, hr⟩ := portR_surj hes he₀ hr₀ h2
        exact ⟨v, hv, e₀, he₀, by rw [hr]⟩
    simp only [hge, hnoG 0 (by omega), hnoG 1 (by omega), hnoG 2 (by omega), hF, hP,
      ↓reduceIte]
    by_cases h2 : r₀ = 2 <;> simp [h2]

-- Counting the triples with a given third coordinate.
private theorem mult3 (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (i : ℕ)
    (hi : i < (4 * n + 1) * es.length) :
    ((colorTriples n es).filter (fun t => decide (t.2.2 = i))).length =
      if i < 3 * n * es.length then 2 else 3 := by
  set m := es.length with hm_def
  have hfree : ∀ c, ((freeTriples n m c).filter fun t => decide (t.2.2 = i)).length =
      if ∃ e < m, 3 * n * m + e * (n + 1) + n = i then 1 else 0 := fun c => by
    unfold freeTriples
    exact cnt_map_inj m i _ (fun t : ℕ × ℕ × ℕ => t.2.2) (fun e => 3 * n * m + e * (n + 1) + n)
      (fun e => rfl) fun e e' _ _ h => (block_inj' le_rfl le_rfl h).1
  have hpass : ∀ c, ((passTriples n m c).filter fun t => decide (t.2.2 = i)).length =
      if ∃ v < n, ∃ e < m, 3 * n * m + e * (n + 1) + v = i then 1 else 0 := fun c => by
    unfold passTriples
    exact cnt_flatMap_inj n m i _ (fun t : ℕ × ℕ × ℕ => t.2.2)
      (fun v e => 3 * n * m + e * (n + 1) + v) (fun v e => rfl)
      fun v e v' e' hv _ hv' _ h =>
        ⟨(block_inj' hv.le hv'.le h).2, (block_inj' hv.le hv'.le h).1⟩
  have habs : ∀ c, c < 3 → ((absorbTriples n m c).filter fun t => decide (t.2.2 = i)).length =
      if ∃ v < n, ∃ e < m, 3 * (e * n + v) + c = i then 1 else 0 := fun c hc => by
    unfold absorbTriples
    exact cnt_flatMap_inj n m i _ (fun t : ℕ × ℕ × ℕ => t.2.2) (fun v e => 3 * (e * n + v) + c)
      (fun v e => rfl) fun v e v' e' hv _ hv' _ h =>
        ⟨(grid_inj' hv hv' hc hc h).1, (grid_inj' hv hv' hc hc h).2.1⟩
  have hport : ∀ c, c < 3 → ((portTriples n es c).filter fun t => decide (t.2.2 = i)).length =
      if ∃ v < n, ∃ e < m, 3 * (e * n + v) + c = i then 1 else 0 := fun c hc => by
    unfold portTriples
    refine cnt_flatMap_inj n m i _ (fun t : ℕ × ℕ × ℕ => t.2.2) (fun v e => 3 * (e * n + v) + c)
      (fun v e => ?_) fun v e v' e' hv _ hv' _ h =>
        ⟨(grid_inj' hv hv' hc hc h).1, (grid_inj' hv hv' hc hc h).2.1⟩
    simp only
    split_ifs <;> rfl
  simp only [colorTriples, List.filter_append, List.length_append]
  rw [hfree, hfree, hfree, hpass, hpass, hpass, habs 0 (by omega), habs 1 (by omega),
    habs 2 (by omega), hport 0 (by omega), hport 1 (by omega), hport 2 (by omega)]
  rcases decomp (by omega : 1 ≤ n) hi with ⟨v₀, hv₀, e₀, he₀, c₀, hc₀, rfl⟩ |
    ⟨e₀, he₀, r₀, hr₀, rfl⟩
  · have hlt := grid_lt_cut' hv₀ he₀ hc₀
    have hno : ¬ ∃ e < m, 3 * n * m + e * (n + 1) + n = 3 * (e₀ * n + v₀) + c₀ := by
      rintro ⟨e, -, h⟩; omega
    have hnoP : ¬ ∃ v < n, ∃ e < m, 3 * n * m + e * (n + 1) + v = 3 * (e₀ * n + v₀) + c₀ := by
      rintro ⟨v, -, e, -, h⟩; omega
    have hg : ∀ c, c < 3 → ((∃ v < n, ∃ e < m, 3 * (e * n + v) + c = 3 * (e₀ * n + v₀) + c₀) ↔
        c = c₀) := fun c hc => ⟨fun ⟨v, hv, e, _, h⟩ => (grid_inj' hv hv₀ hc hc₀ h).2.2,
          fun h => ⟨v₀, hv₀, e₀, he₀, by rw [h]⟩⟩
    simp only [hno, hnoP, hlt, hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), ↓reduceIte]
    interval_cases c₀ <;> simp
  · have hge : ¬ 3 * n * m + e₀ * (n + 1) + r₀ < 3 * n * m := by omega
    have hnoG : ∀ c, c < 3 → ¬ ∃ v < n, ∃ e < m, 3 * (e * n + v) + c =
        3 * n * m + e₀ * (n + 1) + r₀ := by
      rintro c hc ⟨v, hv, e, he, h⟩
      have := grid_lt_cut' hv he hc
      omega
    have hF : (∃ e < m, 3 * n * m + e * (n + 1) + n = 3 * n * m + e₀ * (n + 1) + r₀) ↔
        r₀ = n := ⟨fun ⟨e, _, h⟩ => (block_inj' le_rfl hr₀ h).2.symm,
          fun h => ⟨e₀, he₀, by rw [h]⟩⟩
    have hP : (∃ v < n, ∃ e < m, 3 * n * m + e * (n + 1) + v =
        3 * n * m + e₀ * (n + 1) + r₀) ↔ r₀ < n := by
      constructor
      · rintro ⟨v, hv, e, he, h⟩
        have := (block_inj' hv.le hr₀ h).2
        omega
      · intro h
        exact ⟨r₀, h, e₀, he₀, rfl⟩
    simp only [hge, hnoG 0 (by omega), hnoG 1 (by omega), hnoG 2 (by omega), hF, hP,
      ↓reduceIte]
    by_cases h : r₀ = n
    · subst h; simp
    · have : r₀ < n := by omega
      simp [h, this]

private theorem succ_mod_inj {m e e' : ℕ} (he : e < m) (he' : e' < m)
    (h : (e + 1) % m = (e' + 1) % m) : e = e' := by
  rcases (show e + 1 < m ∨ e + 1 = m by omega) with h₁ | h₁ <;>
    rcases (show e' + 1 < m ∨ e' + 1 = m by omega) with h₂ | h₂
  · rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h; omega
  · rw [Nat.mod_eq_of_lt h₁, h₂, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h₂, h₁, Nat.mod_self] at h; omega
  · omega

private theorem succ_mod_surj {m e₀ : ℕ} (he₀ : e₀ < m) : ∃ e < m, (e + 1) % m = e₀ := by
  rcases Nat.eq_zero_or_pos e₀ with rfl | h
  · exact ⟨m - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]⟩
  · exact ⟨e₀ - 1, by omega, by rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt he₀]⟩

-- The offset of a port triple's second coordinate in its block.
private def portR2 (es : List (ℕ × ℕ)) (c v e : ℕ) : ℕ :=
  if v = (es.getD e (0, 0)).1 then c else if v = (es.getD e (0, 0)).2 then c
  else 3 + dummyRank (es.getD e (0, 0)).1 (es.getD e (0, 0)).2 v

private theorem portR2_le {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hn : 3 ≤ n) {c v e : ℕ} (hc : c < 3)
    (hv : v < n) (he : e < es.length) : portR2 es c v e ≤ n := by
  have h := getD_edge hes he
  unfold portR2
  split_ifs with h₁ h₂
  · omega
  · omega
  · have := dummyRank_le h.1 h.2.1 hv h₁ h₂ h.2.2
    omega

-- In one block, the vertices whose port triple of colour `c` has second offset `r`.
private theorem card_portR2 {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {c e r : ℕ} (hc : c < 3)
    (he : e < es.length) (hr : r ≤ n) :
    (∑ v ∈ range n, if portR2 es c v e = r then 1 else 0) =
      (if c = r then 2 else 0) + (if 3 ≤ r then 1 else 0) := by
  have hg := getD_edge hes he
  rw [sum_boole, Nat.cast_id]
  unfold portR2
  set u := (es.getD e (0, 0)).1
  set w := (es.getD e (0, 0)).2
  by_cases hcr : c = r
  · subst hcr
    have : (range n).filter (fun v => (if v = u then c else if v = w then c
        else 3 + dummyRank u w v) = c) = {u, w} := by
      ext v
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        by_contra hv
        rw [not_or] at hv
        rw [ite_eq_right hv.1, ite_eq_right hv.2] at h
        omega
      · rintro (rfl | rfl)
        · exact ⟨hg.1, by simp⟩
        · exact ⟨hg.2.1, by simp [Ne.symm hg.2.2]⟩
    rw [this, card_insert_of_notMem (by simp [hg.2.2]), card_singleton]
    simp; omega
  · by_cases h3 : 3 ≤ r
    · obtain ⟨x, hx, hxu, hxw, hd⟩ := dummyRank_surj' hg.1 hg.2.1 hg.2.2 (d := r - 3) (by omega)
      have : (range n).filter (fun v => (if v = u then c else if v = w then c
          else 3 + dummyRank u w v) = r) = {x} := by
        ext v
        simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hv, h⟩
          by_cases hvu : v = u
          · rw [ite_eq_left hvu] at h; omega
          · by_cases hvw : v = w
            · rw [ite_eq_right hvu, ite_eq_left hvw] at h; omega
            · rw [ite_eq_right hvu, ite_eq_right hvw] at h
              exact dummyRank_inj' hg.2.2 hvu hvw hxu hxw (by omega)
        · rintro rfl
          exact ⟨hx, by rw [ite_eq_right hxu, ite_eq_right hxw, hd]; omega⟩
      rw [this, card_singleton]
      simp [hcr, h3]
    · have : (range n).filter (fun v => (if v = u then c else if v = w then c
          else 3 + dummyRank u w v) = r) = ∅ := by
        ext v
        simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
        intro _ h
        split_ifs at h <;> omega
      rw [this, card_empty]
      simp [hcr, h3]

-- Counting the triples with a given second coordinate.
private theorem mult2 (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (i : ℕ)
    (hi : i < (4 * n + 1) * es.length) :
    ((colorTriples n es).filter (fun t => decide (t.2.1 = i))).length =
      if i < 3 * n * es.length then 2 else 3 := by
  set m := es.length with hm_def
  have hfree : ∀ c, c < 3 → ((freeTriples n m c).filter fun t => decide (t.2.1 = i)).length =
      if ∃ e < m, 3 * n * m + e * (n + 1) + c = i then 1 else 0 := fun c hc => by
    unfold freeTriples
    exact cnt_map_inj m i _ (fun t : ℕ × ℕ × ℕ => t.2.1) (fun e => 3 * n * m + e * (n + 1) + c)
      (fun e => rfl) fun e e' _ _ h => (block_inj' (by omega) (by omega) h).1
  have hpass : ∀ c, c < 3 → ((passTriples n m c).filter fun t => decide (t.2.1 = i)).length =
      if ∃ v < n, ∃ e < m, 3 * (e * n + v) + c = i then 1 else 0 := fun c hc => by
    unfold passTriples
    exact cnt_flatMap_inj n m i _ (fun t : ℕ × ℕ × ℕ => t.2.1) (fun v e => 3 * (e * n + v) + c)
      (fun v e => rfl) fun v e v' e' hv _ hv' _ h =>
        ⟨(grid_inj' hv hv' hc hc h).1, (grid_inj' hv hv' hc hc h).2.1⟩
  have habs : ∀ c, c < 3 → ((absorbTriples n m c).filter fun t => decide (t.2.1 = i)).length =
      if ∃ v < n, ∃ e < m, 3 * (((e + 1) % m) * n + v) + c = i then 1 else 0 := fun c hc => by
    unfold absorbTriples
    exact cnt_flatMap_inj n m i _ (fun t : ℕ × ℕ × ℕ => t.2.1)
      (fun v e => 3 * (((e + 1) % m) * n + v) + c) (fun v e => rfl)
      fun v e v' e' hv he hv' he' h =>
        ⟨(grid_inj' hv hv' hc hc h).1, succ_mod_inj he he' (grid_inj' hv hv' hc hc h).2.1⟩
  have hport : ∀ c, ((portTriples n es c).filter fun t => decide (t.2.1 = i)).length =
      ∑ v ∈ range n, ∑ e ∈ range m,
        if 3 * n * m + e * (n + 1) + portR2 es c v e = i then 1 else 0 := fun c => by
    unfold portTriples
    rw [cnt_flatMap_range]
    refine sum_congr rfl fun v _ => sum_congr rfl fun e _ => ?_
    simp only [portR2]
    split_ifs <;> simp_all [Nat.add_assoc]
  simp only [colorTriples, List.filter_append, List.length_append]
  rw [hfree 0 (by omega), hfree 1 (by omega), hfree 2 (by omega), hpass 0 (by omega),
    hpass 1 (by omega), hpass 2 (by omega), habs 0 (by omega), habs 1 (by omega),
    habs 2 (by omega), hport, hport, hport]
  rcases decomp (by omega : 1 ≤ n) hi with ⟨v₀, hv₀, e₀, he₀, c₀, hc₀, rfl⟩ |
    ⟨e₀, he₀, r₀, hr₀, rfl⟩
  · have hlt := grid_lt_cut' hv₀ he₀ hc₀
    have hno : ∀ c, ¬ ∃ e < m, 3 * n * m + e * (n + 1) + c = 3 * (e₀ * n + v₀) + c₀ := by
      rintro c ⟨e, -, h⟩; omega
    have hnoP : ∀ c, (∑ v ∈ range n, ∑ e ∈ range m,
        if 3 * n * m + e * (n + 1) + portR2 es c v e = 3 * (e₀ * n + v₀) + c₀ then 1 else 0) =
          0 := fun c => sum_eq_zero fun v _ => sum_eq_zero fun e _ => by
      rw [ite_eq_right]; omega
    have hg : ∀ c, c < 3 → ((∃ v < n, ∃ e < m, 3 * (e * n + v) + c = 3 * (e₀ * n + v₀) + c₀) ↔
        c = c₀) := fun c hc => ⟨fun ⟨v, hv, e, _, h⟩ => (grid_inj' hv hv₀ hc hc₀ h).2.2,
          fun h => ⟨v₀, hv₀, e₀, he₀, by rw [h]⟩⟩
    have hg' : ∀ c, c < 3 → ((∃ v < n, ∃ e < m, 3 * (((e + 1) % m) * n + v) + c =
        3 * (e₀ * n + v₀) + c₀) ↔ c = c₀) := fun c hc => by
      constructor
      · rintro ⟨v, hv, e, _, h⟩
        exact (grid_inj' hv hv₀ hc hc₀ h).2.2
      · rintro rfl
        obtain ⟨e, he, hee⟩ := succ_mod_surj he₀
        exact ⟨v₀, hv₀, e, he, by rw [hee]⟩
    simp only [hno, hnoP, hlt, hg 0 (by omega), hg 1 (by omega), hg 2 (by omega),
      hg' 0 (by omega), hg' 1 (by omega), hg' 2 (by omega), ↓reduceIte]
    interval_cases c₀ <;> simp
  · have hge : ¬ 3 * n * m + e₀ * (n + 1) + r₀ < 3 * n * m := by omega
    have hnoG : ∀ c, c < 3 → ¬ ∃ v < n, ∃ e < m, 3 * (e * n + v) + c =
        3 * n * m + e₀ * (n + 1) + r₀ := by
      rintro c hc ⟨v, hv, e, he, h⟩
      have := grid_lt_cut' hv he hc
      omega
    have hnoG' : ∀ c, c < 3 → ¬ ∃ v < n, ∃ e < m, 3 * (((e + 1) % m) * n + v) + c =
        3 * n * m + e₀ * (n + 1) + r₀ := by
      rintro c hc ⟨v, hv, e, he, h⟩
      have := grid_lt_cut' hv (Nat.mod_lt (e + 1) (by omega : 0 < m)) hc
      omega
    have hF : ∀ c, c < 3 → ((∃ e < m, 3 * n * m + e * (n + 1) + c =
        3 * n * m + e₀ * (n + 1) + r₀) ↔ c = r₀) := fun c hc =>
      ⟨fun ⟨e, _, h⟩ => (block_inj' (by omega) hr₀ h).2, fun h => ⟨e₀, he₀, by rw [h]⟩⟩
    have hP : ∀ c, c < 3 → (∑ v ∈ range n, ∑ e ∈ range m,
        if 3 * n * m + e * (n + 1) + portR2 es c v e = 3 * n * m + e₀ * (n + 1) + r₀
          then 1 else 0) = (if c = r₀ then 2 else 0) + (if 3 ≤ r₀ then 1 else 0) := by
      intro c hc
      rw [← card_portR2 hes hc he₀ hr₀]
      refine sum_congr rfl fun v hv => ?_
      rw [sum_eq_single e₀]
      · simp only [Nat.add_left_cancel_iff]
      · intro e he hne
        rw [ite_eq_right]
        intro h
        exact hne (block_inj' (portR2_le hes hn hc (mem_range.mp hv) (mem_range.mp he)) hr₀ h).1
      · intro h; exact absurd (mem_range.mpr he₀) h
    simp only [hge, hnoG 0 (by omega), hnoG 1 (by omega), hnoG 2 (by omega),
      hnoG' 0 (by omega), hnoG' 1 (by omega), hnoG' 2 (by omega), hF 0 (by omega),
      hF 1 (by omega), hF 2 (by omega), hP 0 (by omega), hP 1 (by omega), hP 2 (by omega),
      ↓reduceIte]
    rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ 3 ≤ r₀ by omega) with rfl | rfl | rfl | h3
    · simp
    · simp
    · simp
    · have h0 : (0 : ℕ) ≠ r₀ := by omega
      have h1 : (1 : ℕ) ≠ r₀ := by omega
      have h2 : (2 : ℕ) ≠ r₀ := by omega
      simp [h0, h1, h2, h3]

private theorem colorTriples_mults' (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hm : 1 ≤ es.length) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let q := (4 * n + 1) * es.length
    let cut := 3 * n * es.length
    (∀ i < q, ((colorTriples n es).filter (fun t => decide (t.1 = i))).length =
      if i < cut then 2 else 3) ∧
    (∀ j < q, ((colorTriples n es).filter (fun t => decide (t.2.1 = j))).length =
      if j < cut then 2 else 3) ∧
    (∀ k < q, ((colorTriples n es).filter (fun t => decide (t.2.2 = k))).length =
      if k < cut then 2 else 3) :=
  ⟨mult1 n es hn hes, mult2 n es hn hm hes, mult3 n es hn hes⟩

private theorem length_flatMap_two_three {β : Type} (q cut : ℕ) (f g h : ℕ → β) :
    ((List.range q).flatMap fun i => if i < cut then [f i, g i] else [f i, g i, h i]).length =
      3 * q - min q cut := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
    split_ifs with hq <;> simp <;> omega

private theorem length_xItems (q cut : ℕ) (hcut : cut ≤ q) :
    (xItems q cut).length = 3 * q - cut := by
  rw [xItems, length_flatMap_two_three]; omega

private theorem length_yItems (q cut : ℕ) (hcut : cut ≤ q) :
    (yItems q cut).length = 3 * q - cut := by
  rw [yItems, length_flatMap_two_three]; omega

private theorem length_zItems (q cut : ℕ) (hcut : cut ≤ q) :
    (zItems q cut).length = 3 * q - cut := by
  rw [zItems, length_flatMap_two_three]; omega

private def wBase (q : ℕ) : ℕ := 9 * (4 * q) ^ 3

private theorem wBase_eq (q : ℕ) : wBase q = 576 * q ^ 3 := by unfold wBase; ring

private theorem binVal_eq (q d4 d3 d2 d1 d0 : ℕ) :
    binVal q d4 d3 d2 d1 d0 = d4 * wBase q + d3 * (144 * q ^ 2) + d2 * (36 * q) + d1 * 9 + d0 := by
  unfold binVal wBase; ring

private theorem pow_facts (q : ℕ) (hq : 1 ≤ q) : q ≤ q ^ 2 ∧ q ^ 2 ≤ q ^ 3 := by
  constructor
  · nlinarith
  · nlinarith [pow_pos (show 0 < q by omega) 2]

private theorem xItems_bound (q cut : ℕ) (hq : 1 ≤ q) :
    ∀ x ∈ xItems q cut, wBase q ≤ x ∧ 4 * (x - wBase q) < wBase q := by
  intro x hx
  simp only [xItems, List.mem_flatMap, List.mem_range] at hx
  obtain ⟨i, hi, hx⟩ := hx
  have hp := pow_facts q hq
  rw [wBase_eq]
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl <;> rw [binVal_eq, wBase_eq] <;> omega

-- `(q - 1) * c + c = q * c` for `q ≥ 1`.
private theorem pred_mul_add (q c : ℕ) (hq : 1 ≤ q) : (q - 1) * c + c = q * c := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

private theorem yItems_bound (q cut : ℕ) (hq : 1 ≤ q) :
    ∀ y ∈ yItems q cut, 4 * wBase q ≤ y ∧ 4 * (y - 4 * wBase q) < wBase q := by
  intro y hy
  simp only [yItems, List.mem_flatMap, List.mem_range] at hy
  obtain ⟨j, hj, hy⟩ := hy
  have hp := pow_facts q hq
  have e1 := pred_mul_add q (36 * q) hq
  have e2 := Nat.mul_le_mul_right (36 * q) (show q - 1 - j ≤ q - 1 by omega)
  have e3 : q * (36 * q) = 36 * q ^ 2 := by ring
  rw [wBase_eq]
  split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
    rcases hy with rfl | rfl | rfl <;> rw [binVal_eq, wBase_eq] <;> omega

private theorem zItems_bound (q cut : ℕ) (hq : 1 ≤ q) :
    ∀ z ∈ zItems q cut, 16 * wBase q ≤ z ∧ 4 * (z - 16 * wBase q) < wBase q := by
  intro z hz
  simp only [zItems, List.mem_flatMap, List.mem_range] at hz
  obtain ⟨k, hk, hz⟩ := hz
  have hp := pow_facts q hq
  have e1 := pred_mul_add q (144 * q ^ 2) hq
  have e2 := Nat.mul_le_mul_right (144 * q ^ 2) (show q - 1 - k ≤ q - 1 by omega)
  have e3 : q * (144 * q ^ 2) = 144 * q ^ 3 := by ring
  rw [wBase_eq]
  split_ifs at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
    rcases hz with rfl | rfl | rfl <;> rw [binVal_eq, wBase_eq] <;> omega

private theorem tItems_bound (q : ℕ) (ts : List (ℕ × ℕ × ℕ)) (hq : 1 ≤ q)
    (hts : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) :
    ∀ t ∈ tItems q ts, 64 * wBase q ≤ t ∧ 4 * (t - 64 * wBase q) < wBase q := by
  intro t ht
  simp only [tItems, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  obtain ⟨h1, h2, h3⟩ := hts u hu
  have hp := pow_facts q hq
  have e1 := pred_mul_add q (144 * q ^ 2) hq
  have e2 := Nat.mul_le_mul_right (144 * q ^ 2) (show u.2.2 ≤ q - 1 by omega)
  have e3 : q * (144 * q ^ 2) = 144 * q ^ 3 := by ring
  have f1 := pred_mul_add q (36 * q) hq
  have f2 := Nat.mul_le_mul_right (36 * q) (show u.2.1 ≤ q - 1 by omega)
  have f3 : q * (36 * q) = 36 * q ^ 2 := by ring
  rw [binVal_eq, wBase_eq]
  omega

private theorem binTarget_bound (q : ℕ) (hq : 1 ≤ q) :
    85 * wBase q ≤ binTarget q ∧ binTarget q - 85 * wBase q < wBase q := by
  have hp := pow_facts q hq
  have e1 := pred_mul_add q (144 * q ^ 2) hq
  have e3 : q * (144 * q ^ 2) = 144 * q ^ 3 := by ring
  have f1 := pred_mul_add q (36 * q) hq
  have f3 : q * (36 * q) = 36 * q ^ 2 := by ring
  rw [binTarget, binVal_eq, wBase_eq]
  omega

/-! ### The instance of a graph -/

-- The 3-PARTITION instance of the graph with `n` vertices and edge list `es`.
private def instOf (n : ℕ) (es : List (ℕ × ℕ)) : ThreePartitionInstance :=
  (gadgetItems (binTarget ((4 * n + 1) * es.length))
      (tItems ((4 * n + 1) * es.length) (colorTriples n es))
      (xItems ((4 * n + 1) * es.length) (3 * n * es.length))
      (yItems ((4 * n + 1) * es.length) (3 * n * es.length))
      (zItems ((4 * n + 1) * es.length) (3 * n * es.length)),
    gadgetTarget (binTarget ((4 * n + 1) * es.length)))

private theorem getD_mem_of_length {l : List ℕ} {N : ℕ} (hl : l.length = N) (i : Fin N) :
    l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

private theorem colorable_iff_instOf {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (hm : 1 ≤ es.length) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n es).Colorable 3 ↔
      WellFormed (instOf n es) ∧ ThreePartitionFeasible (instOf n es) := by
  set q := (4 * n + 1) * es.length with hq_def
  set cut := 3 * n * es.length with hcut_def
  set ts := colorTriples n es with hts_def
  set N := ts.length with hN
  have hq : 1 ≤ q := by rw [hq_def]; nlinarith
  have hcut : cut ≤ q := by rw [hcut_def, hq_def]; nlinarith
  have hNq : N = 3 * q - cut := by
    rw [hN, hts_def, length_colorTriples', hq_def, hcut_def]
    have : 3 * ((4 * n + 1) * es.length) = (9 * n + 3) * es.length + 3 * n * es.length := by
      ring
    omega
  have hbounds := colorTriples_bounds' n es hn hm hes
  obtain ⟨hmx, hmy, hmz⟩ := colorTriples_mults' n es hn hm hes
  have hX := length_xItems q cut hcut
  have hY := length_yItems q cut hcut
  have hZ := length_zItems q cut hcut
  have hT : (tItems q ts).length = N := by simp [tItems, hN]
  rw [← hNq] at hX hY hZ
  have hxb := xItems_bound q cut hq
  have hyb := yItems_bound q cut hq
  have hzb := zItems_bound q cut hq
  have htb := tItems_bound q ts hq hbounds
  have hSb := binTarget_bound q hq
  have hwf : ThreeDimensionalMatching.WellFormed (q, ts) := hbounds
  have hiff₁ := colorable_iff_threeDM n es hn hm hes
  have hiff₂ := threeDM_iff_exactFourBin q cut ts hq hwf hmx hmy hmz
  have hiff₃ := exactFourBin_iff_typed4 (S := binTarget q) (W := wBase q) hX hY hZ hT
    (fun i => hxb _ (getD_mem_of_length hX i)) (fun i => hyb _ (getD_mem_of_length hY i))
    (fun i => hzb _ (getD_mem_of_length hZ i)) (fun i => htb _ (getD_mem_of_length hT i)) hSb
  have hiff₄ := gadget_feasible_iff (S := binTarget q) hT hX hY hZ
    (fun i j => by
      have h₁ := htb _ (getD_mem_of_length hT i)
      have h₂ := hxb _ (getD_mem_of_length hX j)
      omega)
    (fun k => by have := hyb _ (getD_mem_of_length hY k); omega)
    (fun l => by have := hzb _ (getD_mem_of_length hZ l); omega)
  have hwfI : WellFormed (instOf n es) := by
    change (gadgetItems _ _ _ _ _).length % 3 = 0
    rw [length_gadgetItems hT hX hY hZ]
    omega
  rw [hiff₁, hiff₂, fourBinItems, hiff₃, ← hiff₄]
  exact ⟨fun h => ⟨hwfI, h⟩, fun h => h.2⟩

/-! ### Reading the unary graph -/

-- The scan re-encodes `encodeE n es` as the canonical encoding of `n` and of each edge, every
-- number written as a list of `true`s.
private def readStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [true, true, true, true, true, false])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, true, true, true, true, true, true, true, true, false])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, true, true, true, true, false])
  | 2, false => (1, [false])

private def readGraph : List Bool → List Bool :=
  StreamScan.scan readStep (fun _ => []) 0

private theorem scan_trues (q : Fin 3) (k : ℕ) (rest : List Bool) :
    StreamScan.scan readStep (fun _ => []) q (List.replicate k true ++ rest) =
      (List.replicate k (readStep q true).2).flatten ++
        StreamScan.scan readStep (fun _ => []) q rest := by
  have hq : (readStep q true).1 = q := by fin_cases q <;> rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, StreamScan.scan, hq, ih, List.replicate_succ,
      List.flatten_cons, List.append_assoc]

private theorem delimit_eq_flatMap (l : List Bool) :
    delimit l = l.flatMap (fun b => [true, b]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]

private theorem bitEncode_trues (k : ℕ) :
    bitEncode (List.replicate k true) = (List.replicate k [true, true, false]).flatten := by
  rw [PolyRaw.encode_list]
  simp [List.map_replicate, PolyRaw.encode_bool, delimit]

private theorem flatMap_replicate_flatten (k : ℕ) (l : List Bool) (f : Bool → List Bool) :
    ((List.replicate k l).flatten).flatMap f = (List.replicate k (l.flatMap f)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.flatMap_append, ih]; rfl

private theorem readGraph_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph (encodeE n es) = bitEncode ((List.replicate n true,
      es.map fun e => (List.replicate e.1 true, List.replicate e.2 true)) :
        List Bool × List (List Bool × List Bool)) := by
  have hedges : ∀ es : List (ℕ × ℕ),
      StreamScan.scan readStep (fun _ => []) 1 (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
      bitEncode (es.map fun e => (List.replicate e.1 true, List.replicate e.2 true)) := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.append_assoc, scan_trues, List.cons_append, StreamScan.scan,
        List.append_assoc, scan_trues, List.cons_append, StreamScan.scan]
      simp only [readStep, List.nil_append]
      rw [ih, List.map_cons, PolyRaw.encode_cons, PolyRaw.encode_pair, bitEncode_trues,
        bitEncode_trues, delimit_eq_flatMap, delimit_eq_flatMap]
      simp [List.flatMap_append, flatMap_replicate_flatten]
  rw [readGraph, encodeE, scan_trues, StreamScan.scan]
  simp only [readStep]
  rw [hedges, PolyRaw.encode_pair, bitEncode_trues, delimit_eq_flatMap]
  simp [flatMap_replicate_flatten]

private theorem polyReadGraph : IsPolyTime readGraph :=
  StreamScan.polyScan _ _ _

-- The instance, from the unary graph.
private def instU (g : List Bool × List (List Bool × List Bool)) : ThreePartitionInstance :=
  instOf g.1.length (g.2.map fun e => (e.1.length, e.2.length))

section Poly

variable {α : Type} [BitstringEncoding α]

private theorem pMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a % g a) :=
  PolyRaw.comp (PolyRaw.pair hf hg) BinaryNatArith.natMod_raw

private theorem pIteLt {f g : α → ℕ} {β : Type} [BitstringEncoding β] {x y : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => if f a < g a then x a else y a) :=
  (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt) hx hy).congr fun a => by
    simp only [decide_eq_true_eq]

private theorem pIteEq {f g : α → ℕ} {β : Type} [BitstringEncoding β] {x y : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => if f a = g a then x a else y a) :=
  (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natEq) hx hy).congr fun a => by
    simp only [decide_eq_true_eq]

private theorem pBinVal {Q D4 D3 D2 D1 D0 : α → ℕ} (hQ : PolyRaw Q) (h4 : PolyRaw D4)
    (h3 : PolyRaw D3) (h2 : PolyRaw D2) (h1 : PolyRaw D1) (h0 : PolyRaw D0) :
    PolyRaw (fun a => binVal (Q a) (D4 a) (D3 a) (D2 a) (D1 a) (D0 a)) := by
  have hR : PolyRaw (fun a => 4 * Q a) := PolyRaw.natMul (PolyRaw.const 4) hQ
  have hR2 : PolyRaw (fun a => 4 * Q a * (4 * Q a)) := PolyRaw.natMul hR hR
  have hR3 : PolyRaw (fun a => 4 * Q a * (4 * Q a) * (4 * Q a)) := PolyRaw.natMul hR2 hR
  have h := PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd
    (PolyRaw.natMul h4 (PolyRaw.natMul (PolyRaw.const 9) hR3))
    (PolyRaw.natMul h3 (PolyRaw.natMul (PolyRaw.const 9) hR2)))
    (PolyRaw.natMul h2 (PolyRaw.natMul (PolyRaw.const 9) hR)))
    (PolyRaw.natMul h1 (PolyRaw.const 9))) h0
  exact h.congr fun a => by simp only [binVal]; ring

end Poly

-- The graph, with `n` in unary.
private abbrev Ctx := List Bool × List (ℕ × ℕ)

private theorem len_le_ctx_fst (a : Ctx) : a.1.length ≤ (bitEncode a).length := by
  have h₁ := PolyRaw.length_le_encode_list a.1
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private theorem len_le_ctx_snd (a : Ctx) : a.2.length ≤ (bitEncode a).length := by
  have h₁ := PolyRaw.length_le_encode_list a.2
  rw [PolyRaw.encode_prod, List.length_append]
  omega

private theorem pN : PolyRaw (fun a : Ctx => a.1.length) :=
  PolyRaw.comp (f := fun a : Ctx => a.1) PolyRaw.fst PolyRaw.length
private theorem pM : PolyRaw (fun a : Ctx => a.2.length) :=
  PolyRaw.comp (f := fun a : Ctx => a.2) PolyRaw.snd PolyRaw.length

private theorem pRangeN : PolyRaw (fun a : Ctx => List.range a.1.length) :=
  PolyRaw.comp (f := fun a : Ctx => a.1) PolyRaw.fst PolyRaw.rangeLength
private theorem pRangeM : PolyRaw (fun a : Ctx => List.range a.2.length) :=
  PolyRaw.comp (f := fun a : Ctx => a.2) PolyRaw.snd PolyRaw.rangeLength

private theorem pFree (c : ℕ) :
    PolyRaw (fun a : Ctx => freeTriples a.1.length a.2.length c) := by
  have hn : PolyRaw (fun p : Ctx × ℕ => p.1.1.length) :=
    PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pN
  have hm : PolyRaw (fun p : Ctx × ℕ => p.1.2.length) :=
    PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pM
  have he : PolyRaw (fun p : Ctx × ℕ => p.2) := PolyRaw.snd
  have hb : PolyRaw (fun p : Ctx × ℕ =>
      3 * p.1.1.length * p.1.2.length + p.2 * (p.1.1.length + 1)) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 3) hn) hm)
      (PolyRaw.natMul he (PolyRaw.natAdd hn (PolyRaw.const 1)))
  have h := PolyRaw.listMap (h := fun a : Ctx => List.range a.2.length)
    (f := fun a e => (3 * a.1.length * a.2.length + e * (a.1.length + 1) + 2,
      3 * a.1.length * a.2.length + e * (a.1.length + 1) + c,
      3 * a.1.length * a.2.length + e * (a.1.length + 1) + a.1.length)) pRangeM
    (PolyRaw.pair (PolyRaw.natAdd hb (PolyRaw.const 2))
      (PolyRaw.pair (PolyRaw.natAdd hb (PolyRaw.const c)) (PolyRaw.natAdd hb hn)))
  exact h.congr fun a => rfl


-- Accessors.
private theorem pn1 : PolyRaw (fun p : Ctx × ℕ => p.1.1.length) :=
  PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pN
private theorem pm1 : PolyRaw (fun p : Ctx × ℕ => p.1.2.length) :=
  PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pM
private theorem pn2 : PolyRaw (fun r : (Ctx × ℕ) × ℕ => r.1.1.1.length) :=
  PolyRaw.comp (f := fun r : (Ctx × ℕ) × ℕ => r.1) PolyRaw.fst pn1
private theorem pm2 : PolyRaw (fun r : (Ctx × ℕ) × ℕ => r.1.1.2.length) :=
  PolyRaw.comp (f := fun r : (Ctx × ℕ) × ℕ => r.1) PolyRaw.fst pm1
private theorem pv2 : PolyRaw (fun r : (Ctx × ℕ) × ℕ => r.1.2) :=
  PolyRaw.comp (f := fun r : (Ctx × ℕ) × ℕ => r.1) PolyRaw.fst PolyRaw.snd
private theorem pe2 : PolyRaw (fun r : (Ctx × ℕ) × ℕ => r.2) := PolyRaw.snd

private theorem pPass (c : ℕ) :
    PolyRaw (fun a : Ctx => passTriples a.1.length a.2.length c) := by
  have hg : PolyRaw (fun r : (Ctx × ℕ) × ℕ => 3 * (r.2 * r.1.1.1.length + r.1.2) + c) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3)
      (PolyRaw.natAdd (PolyRaw.natMul pe2 pn2) pv2)) (PolyRaw.const c)
  have hb : PolyRaw (fun r : (Ctx × ℕ) × ℕ =>
      3 * r.1.1.1.length * r.1.1.2.length + r.2 * (r.1.1.1.length + 1) + r.1.2) :=
    PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 3) pn2) pm2)
      (PolyRaw.natMul pe2 (PolyRaw.natAdd pn2 (PolyRaw.const 1)))) pv2
  have hin := PolyRaw.listMap (h := fun p : Ctx × ℕ => List.range p.1.2.length)
    (f := fun p e => (3 * (e * p.1.1.length + p.2) + c, 3 * (e * p.1.1.length + p.2) + c,
      3 * p.1.1.length * p.1.2.length + e * (p.1.1.length + 1) + p.2))
    (PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pRangeM)
    (PolyRaw.pair hg (PolyRaw.pair hg hb))
  exact (PolyRaw.listFlatMap (h := fun a : Ctx => List.range a.1.length) pRangeN hin).congr
    fun a => rfl

private theorem pAbsorb (c : ℕ) :
    PolyRaw (fun a : Ctx => absorbTriples a.1.length a.2.length c) := by
  have hg : PolyRaw (fun r : (Ctx × ℕ) × ℕ => 3 * (r.2 * r.1.1.1.length + r.1.2) + c) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3)
      (PolyRaw.natAdd (PolyRaw.natMul pe2 pn2) pv2)) (PolyRaw.const c)
  have hg' : PolyRaw (fun r : (Ctx × ℕ) × ℕ =>
      3 * (((r.2 + 1) % r.1.1.2.length) * r.1.1.1.length + r.1.2) + c) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3)
      (PolyRaw.natAdd (PolyRaw.natMul (pMod (PolyRaw.natAdd pe2 (PolyRaw.const 1)) pm2) pn2)
        pv2)) (PolyRaw.const c)
  have hin := PolyRaw.listMap (h := fun p : Ctx × ℕ => List.range p.1.2.length)
    (f := fun p e => (3 * (e * p.1.1.length + p.2) + c,
      3 * (((e + 1) % p.1.2.length) * p.1.1.length + p.2) + c,
      3 * (e * p.1.1.length + p.2) + c))
    (PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pRangeM)
    (PolyRaw.pair hg (PolyRaw.pair hg' hg))
  exact (PolyRaw.listFlatMap (h := fun a : Ctx => List.range a.1.length) pRangeN hin).congr
    fun a => rfl

private theorem map_range_getD {β γ : Type} (l : List β) (d : β) (F : ℕ → β → γ) :
    (List.range l.length).map (fun e => F e (l.getD e d)) = l.zipIdx.map (fun p => F p.2 p.1) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add]
  rw [List.getD_eq_getElem _ _ (by simpa using h₁)]

-- Accessors for a port record `((a, v), (uv, e))`.
private abbrev PCtx := (Ctx × ℕ) × ((ℕ × ℕ) × ℕ)

private theorem pn3 : PolyRaw (fun r : PCtx => r.1.1.1.length) :=
  PolyRaw.comp (f := fun r : PCtx => r.1) PolyRaw.fst pn1
private theorem pm3 : PolyRaw (fun r : PCtx => r.1.1.2.length) :=
  PolyRaw.comp (f := fun r : PCtx => r.1) PolyRaw.fst pm1
private theorem pv3 : PolyRaw (fun r : PCtx => r.1.2) :=
  PolyRaw.comp (f := fun r : PCtx => r.1) PolyRaw.fst PolyRaw.snd
private theorem pe3 : PolyRaw (fun r : PCtx => r.2.2) :=
  PolyRaw.comp (f := fun r : PCtx => r.2) PolyRaw.snd PolyRaw.snd
private theorem pu3 : PolyRaw (fun r : PCtx => r.2.1.1) :=
  PolyRaw.comp (f := fun r : PCtx => r.2.1) (PolyRaw.comp (f := fun r : PCtx => r.2) PolyRaw.snd
    PolyRaw.fst) PolyRaw.fst
private theorem pw3 : PolyRaw (fun r : PCtx => r.2.1.2) :=
  PolyRaw.comp (f := fun r : PCtx => r.2.1) (PolyRaw.comp (f := fun r : PCtx => r.2) PolyRaw.snd
    PolyRaw.fst) PolyRaw.snd

-- One port triple, from `((a, v), (uv, e))`.
private def portRec (c : ℕ) (p : Ctx × ℕ) (x : (ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
  if p.2 = x.1.1 then
    (3 * p.1.1.length * p.1.2.length + x.2 * (p.1.1.length + 1),
      3 * p.1.1.length * p.1.2.length + x.2 * (p.1.1.length + 1) + c,
      3 * (x.2 * p.1.1.length + p.2) + c)
  else if p.2 = x.1.2 then
    (3 * p.1.1.length * p.1.2.length + x.2 * (p.1.1.length + 1) + 1,
      3 * p.1.1.length * p.1.2.length + x.2 * (p.1.1.length + 1) + c,
      3 * (x.2 * p.1.1.length + p.2) + c)
  else
    (3 * p.1.1.length * p.1.2.length + x.2 * (p.1.1.length + 1) + 3 +
        dummyRank x.1.1 x.1.2 p.2,
      3 * p.1.1.length * p.1.2.length + x.2 * (p.1.1.length + 1) + 3 +
        dummyRank x.1.1 x.1.2 p.2,
      3 * (x.2 * p.1.1.length + p.2) + c)

private theorem pPort (c : ℕ) :
    PolyRaw (fun a : Ctx => portTriples a.1.length a.2 c) := by
  have hb : PolyRaw (fun r : PCtx => 3 * r.1.1.1.length * r.1.1.2.length + r.2.2 *
      (r.1.1.1.length + 1)) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 3) pn3) pm3)
      (PolyRaw.natMul pe3 (PolyRaw.natAdd pn3 (PolyRaw.const 1)))
  have hg : PolyRaw (fun r : PCtx => 3 * (r.2.2 * r.1.1.1.length + r.1.2) + c) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3)
      (PolyRaw.natAdd (PolyRaw.natMul pe3 pn3) pv3)) (PolyRaw.const c)
  have hd : PolyRaw (fun r : PCtx => dummyRank r.2.1.1 r.2.1.2 r.1.2) := by
    have h := PolyRaw.natSub (PolyRaw.natSub pv3 (pIteLt pu3 pv3 (PolyRaw.const 1)
      (PolyRaw.const 0))) (pIteLt pw3 pv3 (PolyRaw.const 1) (PolyRaw.const 0))
    exact h.congr fun r => rfl
  have hF : PolyRaw (fun r : PCtx => portRec c r.1 r.2) :=
    (pIteEq pv3 pu3 (PolyRaw.pair hb (PolyRaw.pair (PolyRaw.natAdd hb (PolyRaw.const c)) hg))
      (pIteEq pv3 pw3 (PolyRaw.pair (PolyRaw.natAdd hb (PolyRaw.const 1))
        (PolyRaw.pair (PolyRaw.natAdd hb (PolyRaw.const c)) hg))
        (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natAdd hb (PolyRaw.const 3)) hd)
          (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natAdd hb (PolyRaw.const 3)) hd) hg)))).congr
      fun r => rfl
  have hz : PolyRaw (fun p : Ctx × ℕ => p.1.2.zipIdx) :=
    PolyRaw.comp (f := fun p : Ctx × ℕ => p.1.2)
      (PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst PolyRaw.snd) PolyRaw.zipIdx
  have hin := PolyRaw.listMap (h := fun p : Ctx × ℕ => p.1.2.zipIdx) (f := portRec c) hz hF
  refine (PolyRaw.listFlatMap (h := fun a : Ctx => List.range a.1.length)
    (f := fun a v => a.2.zipIdx.map (portRec c (a, v))) pRangeN hin).congr fun a => ?_
  simp only [portTriples]
  refine List.flatMap_congr fun v _ => ?_
  have h := map_range_getD a.2 (0, 0) (fun e uv => portRec c (a, v) (uv, e))
  rw [show (fun p : (ℕ × ℕ) × ℕ => portRec c (a, v) (p.1, p.2)) = portRec c (a, v) from rfl] at h
  rw [← h]
  rfl

private theorem pColorTriples : PolyRaw (fun a : Ctx => colorTriples a.1.length a.2) := by
  have h := PolyRaw.append (PolyRaw.append (PolyRaw.append
    (PolyRaw.append (PolyRaw.append (pFree 0) (pFree 1)) (pFree 2))
    (PolyRaw.append (PolyRaw.append (pPass 0) (pPass 1)) (pPass 2)))
    (PolyRaw.append (PolyRaw.append (pAbsorb 0) (pAbsorb 1)) (pAbsorb 2)))
    (PolyRaw.append (PolyRaw.append (pPort 0) (pPort 1)) (pPort 2))
  exact h.congr fun a => rfl

-- The sizes of the 3-COLOR construction.
private theorem pQ : PolyRaw (fun a : Ctx => (4 * a.1.length + 1) * a.2.length) :=
  PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) pN) (PolyRaw.const 1)) pM

private theorem pCut : PolyRaw (fun a : Ctx => 3 * a.1.length * a.2.length) :=
  PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 3) pN) pM

private theorem pRangeQ : PolyRaw (fun a : Ctx => List.range ((4 * a.1.length + 1) * a.2.length)) :=
  PolyRaw.range pQ ((Polynomial.C 4 * Polynomial.X + Polynomial.C 1) * Polynomial.X) fun a => by
    have h₁ := len_le_ctx_fst a
    have h₂ := len_le_ctx_snd a
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul (by omega) h₂

private theorem pTItems : PolyRaw (fun a : Ctx =>
    tItems ((4 * a.1.length + 1) * a.2.length) (colorTriples a.1.length a.2)) := by
  have hq : PolyRaw (fun p : Ctx × (ℕ × ℕ × ℕ) => (4 * p.1.1.length + 1) * p.1.2.length) :=
    PolyRaw.comp (f := fun p : Ctx × (ℕ × ℕ × ℕ) => p.1) PolyRaw.fst pQ
  have ht : PolyRaw (fun p : Ctx × (ℕ × ℕ × ℕ) => p.2) := PolyRaw.snd
  have h := PolyRaw.listMap (h := fun a : Ctx => colorTriples a.1.length a.2)
    (f := fun a t => binVal ((4 * a.1.length + 1) * a.2.length) 64 t.2.2 t.2.1 t.1 1)
    pColorTriples (pBinVal hq (PolyRaw.const 64)
      (PolyRaw.comp (f := fun p : Ctx × (ℕ × ℕ × ℕ) => p.2) ht PolyRaw.snd_snd)
      (PolyRaw.comp (f := fun p : Ctx × (ℕ × ℕ × ℕ) => p.2) ht PolyRaw.snd_fst)
      (PolyRaw.comp (f := fun p : Ctx × (ℕ × ℕ × ℕ) => p.2) ht PolyRaw.fst) (PolyRaw.const 1))
  exact h.congr fun a => rfl

-- One row of `xItems`, `yItems` or `zItems`: the type digit `d4`, the low digits `d0` (real) and
-- `d0'` (dummies), and the coordinate digits `pick q i`.
private def itemRow (d4 d0 d0' q cut : ℕ) (pick : ℕ → ℕ → ℕ × ℕ × ℕ) (i : ℕ) : List ℕ :=
  if i < cut then
    [binVal q d4 (pick q i).1 (pick q i).2.1 (pick q i).2.2 d0,
      binVal q d4 (pick q i).1 (pick q i).2.1 (pick q i).2.2 d0']
  else
    [binVal q d4 (pick q i).1 (pick q i).2.1 (pick q i).2.2 d0,
      binVal q d4 (pick q i).1 (pick q i).2.1 (pick q i).2.2 d0',
      binVal q d4 (pick q i).1 (pick q i).2.1 (pick q i).2.2 d0']

private theorem pItems (pick : ℕ → ℕ → ℕ × ℕ × ℕ) (d4 d0 d0' : ℕ)
    (hpick : PolyRaw (fun p : Ctx × ℕ => pick ((4 * p.1.1.length + 1) * p.1.2.length) p.2)) :
    PolyRaw (fun a : Ctx => (List.range ((4 * a.1.length + 1) * a.2.length)).flatMap
      (itemRow d4 d0 d0' ((4 * a.1.length + 1) * a.2.length) (3 * a.1.length * a.2.length)
        pick)) := by
  have hq : PolyRaw (fun p : Ctx × ℕ => (4 * p.1.1.length + 1) * p.1.2.length) :=
    PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pQ
  have hcut : PolyRaw (fun p : Ctx × ℕ => 3 * p.1.1.length * p.1.2.length) :=
    PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pCut
  have h3 := PolyRaw.comp (f := fun p : Ctx × ℕ =>
    pick ((4 * p.1.1.length + 1) * p.1.2.length) p.2) hpick PolyRaw.fst
  have h2 := PolyRaw.comp (f := fun p : Ctx × ℕ =>
    pick ((4 * p.1.1.length + 1) * p.1.2.length) p.2) hpick PolyRaw.snd_fst
  have h1 := PolyRaw.comp (f := fun p : Ctx × ℕ =>
    pick ((4 * p.1.1.length + 1) * p.1.2.length) p.2) hpick PolyRaw.snd_snd
  have hv := pBinVal hq (PolyRaw.const d4) h3 h2 h1 (PolyRaw.const d0)
  have hv' := pBinVal hq (PolyRaw.const d4) h3 h2 h1 (PolyRaw.const d0')
  have hf := pIteLt PolyRaw.snd hcut (PolyRaw.cons hv (PolyRaw.singleton hv'))
    (PolyRaw.cons hv (PolyRaw.cons hv' (PolyRaw.singleton hv')))
  exact PolyRaw.listFlatMap (h := fun a : Ctx => List.range ((4 * a.1.length + 1) * a.2.length))
    (f := fun a => itemRow d4 d0 d0' ((4 * a.1.length + 1) * a.2.length)
      (3 * a.1.length * a.2.length) pick) pRangeQ hf

private theorem pXItems : PolyRaw (fun a : Ctx =>
    xItems ((4 * a.1.length + 1) * a.2.length) (3 * a.1.length * a.2.length)) := by
  have hq : PolyRaw (fun p : Ctx × ℕ => (4 * p.1.1.length + 1) * p.1.2.length) :=
    PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pQ
  exact (pItems (fun q i => (0, 0, q - 1 - i)) 1 2 1 (PolyRaw.pair (PolyRaw.const 0)
    (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.natSub (PolyRaw.natSub hq (PolyRaw.const 1))
      PolyRaw.snd)))).congr fun a => rfl

private theorem pYItems : PolyRaw (fun a : Ctx =>
    yItems ((4 * a.1.length + 1) * a.2.length) (3 * a.1.length * a.2.length)) := by
  have hq : PolyRaw (fun p : Ctx × ℕ => (4 * p.1.1.length + 1) * p.1.2.length) :=
    PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pQ
  exact (pItems (fun q i => (0, q - 1 - i, 0)) 4 2 1 (PolyRaw.pair (PolyRaw.const 0)
    (PolyRaw.pair (PolyRaw.natSub (PolyRaw.natSub hq (PolyRaw.const 1)) PolyRaw.snd)
      (PolyRaw.const 0)))).congr fun a => rfl

private theorem pZItems : PolyRaw (fun a : Ctx =>
    zItems ((4 * a.1.length + 1) * a.2.length) (3 * a.1.length * a.2.length)) := by
  have hq : PolyRaw (fun p : Ctx × ℕ => (4 * p.1.1.length + 1) * p.1.2.length) :=
    PolyRaw.comp (f := fun p : Ctx × ℕ => p.1) PolyRaw.fst pQ
  exact (pItems (fun q i => (q - 1 - i, 0, 0)) 16 0 2 (PolyRaw.pair
    (PolyRaw.natSub (PolyRaw.natSub hq (PolyRaw.const 1)) PolyRaw.snd)
    (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.const 0)))).congr fun a => rfl

private theorem pBinTarget :
    PolyRaw (fun a : Ctx => binTarget ((4 * a.1.length + 1) * a.2.length)) := by
  have hq1 := PolyRaw.natSub pQ (PolyRaw.const 1)
  exact (pBinVal pQ (PolyRaw.const 85) hq1 hq1 hq1 (PolyRaw.const 5)).congr fun a => rfl

-- The gadget, from `(S, A, B, C, D)`.
private abbrev GCtx := ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private theorem pGadget : PolyRaw (fun g : GCtx =>
    gadgetItems g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2) := by
  have hS : PolyRaw (fun g : GCtx => g.1) := PolyRaw.fst
  have hA : PolyRaw (fun g : GCtx => g.2.1) :=
    PolyRaw.comp (f := fun g : GCtx => g.2) PolyRaw.snd PolyRaw.fst
  have hB : PolyRaw (fun g : GCtx => g.2.2.1) :=
    PolyRaw.comp (f := fun g : GCtx => g.2.2)
      (PolyRaw.comp (f := fun g : GCtx => g.2) PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hCD : PolyRaw (fun g : GCtx => g.2.2.2) :=
    PolyRaw.comp (f := fun g : GCtx => g.2.2)
      (PolyRaw.comp (f := fun g : GCtx => g.2) PolyRaw.snd PolyRaw.snd) PolyRaw.snd
  have hC : PolyRaw (fun g : GCtx => g.2.2.2.1) :=
    PolyRaw.comp (f := fun g : GCtx => g.2.2.2) hCD PolyRaw.fst
  have hD : PolyRaw (fun g : GCtx => g.2.2.2.2) :=
    PolyRaw.comp (f := fun g : GCtx => g.2.2.2) hCD PolyRaw.snd
  -- `(3 S + 1) * k + x` over `(g, x)`.
  have hL : ∀ k : ℕ, PolyRaw (fun p : GCtx × ℕ => k * (3 * p.1.1 + 1) + p.2) := fun k =>
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const k) (PolyRaw.natAdd (PolyRaw.natMul
      (PolyRaw.const 3) (PolyRaw.comp (f := fun p : GCtx × ℕ => p.1) PolyRaw.fst hS))
      (PolyRaw.const 1))) PolyRaw.snd
  have hS2 : PolyRaw (fun r : (GCtx × ℕ) × ℕ => r.1.1.1) :=
    PolyRaw.comp (f := fun r : (GCtx × ℕ) × ℕ => r.1.1)
      (PolyRaw.comp (f := fun r : (GCtx × ℕ) × ℕ => r.1) PolyRaw.fst PolyRaw.fst) hS
  have hab : PolyRaw (fun r : (GCtx × ℕ) × ℕ => r.1.2 + r.2) :=
    PolyRaw.natAdd (PolyRaw.comp (f := fun r : (GCtx × ℕ) × ℕ => r.1) PolyRaw.fst PolyRaw.snd)
      PolyRaw.snd
  have hL2 : ∀ k : ℕ, PolyRaw (fun r : (GCtx × ℕ) × ℕ => k * (3 * r.1.1.1 + 1)) := fun k =>
    PolyRaw.natMul (PolyRaw.const k) (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) hS2)
      (PolyRaw.const 1))
  have hBin : PolyRaw (fun p : GCtx × ℕ => p.1.2.2.1) :=
    PolyRaw.comp (f := fun p : GCtx × ℕ => p.1) PolyRaw.fst hB
  have p1 := PolyRaw.listMap (h := fun g : GCtx => g.2.1)
    (f := fun g a => 1 * (3 * g.1 + 1) + a) hA (hL 1)
  have p2 := PolyRaw.listMap (h := fun g : GCtx => g.2.2.1)
    (f := fun g b => 4 * (3 * g.1 + 1) + b) hB (hL 4)
  have p3 := PolyRaw.listFlatMap (h := fun g : GCtx => g.2.1)
    (f := fun g a => g.2.2.1.map fun b => 80 * (3 * g.1 + 1) + (g.1 - (a + b))) hA
    (PolyRaw.listMap (h := fun p : GCtx × ℕ => p.1.2.2.1)
      (f := fun p b => 80 * (3 * p.1.1 + 1) + (p.1.1 - (p.2 + b))) hBin
      (PolyRaw.natAdd (hL2 80) (PolyRaw.natSub hS2 hab)))
  have p4 := PolyRaw.listFlatMap (h := fun g : GCtx => g.2.1)
    (f := fun g a => g.2.2.1.map fun b => 5 * (3 * g.1 + 1) + (a + b)) hA
    (PolyRaw.listMap (h := fun p : GCtx × ℕ => p.1.2.2.1)
      (f := fun p b => 5 * (3 * p.1.1 + 1) + (p.2 + b)) hBin (PolyRaw.natAdd (hL2 5) hab))
  have p5 := PolyRaw.listMap (h := fun g : GCtx => g.2.2.2.1)
    (f := fun g c => 16 * (3 * g.1 + 1) + c) hC (hL 16)
  have p6 := PolyRaw.listMap (h := fun g : GCtx => g.2.2.2.2)
    (f := fun g d => 64 * (3 * g.1 + 1) + d) hD (hL 64)
  have hlen : PolyRaw (fun g : GCtx => g.2.1.length * (g.2.1.length - 1)) :=
    PolyRaw.natMul (PolyRaw.comp (f := fun g : GCtx => g.2.1) hA PolyRaw.length)
      (PolyRaw.natSub (PolyRaw.comp (f := fun g : GCtx => g.2.1) hA PolyRaw.length)
        (PolyRaw.const 1))
  have hAle : ∀ g : GCtx, g.2.1.length ≤ (bitEncode g).length := fun g => by
    have h₁ := PolyRaw.length_le_encode_list g.2.1
    rw [PolyRaw.encode_prod, PolyRaw.encode_prod]
    simp only [List.length_append, length_delimit]
    omega
  have p7 := PolyRaw.listMap (h := fun g : GCtx => List.range (g.2.1.length * (g.2.1.length - 1)))
    (f := fun _ _ => (0 : ℕ)) (PolyRaw.range hlen (Polynomial.X * Polynomial.X) fun g => by
      have := hAle g
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
      exact Nat.mul_le_mul this (by omega)) (PolyRaw.const 0)
  refine (PolyRaw.append (PolyRaw.append (PolyRaw.append (PolyRaw.append (PolyRaw.append
    (PolyRaw.append p1 p2) p3) p4) p5) p6) p7).congr fun g => ?_
  simp [gadgetItems, List.map_const']

private theorem pInstOf : PolyRaw (fun a : Ctx => instOf a.1.length a.2) := by
  have hT := PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 85) (PolyRaw.natAdd
    (PolyRaw.natMul (PolyRaw.const 3) pBinTarget) (PolyRaw.const 1))) pBinTarget
  exact (PolyRaw.pair (PolyRaw.comp (PolyRaw.pair pBinTarget (PolyRaw.pair pTItems
    (PolyRaw.pair pXItems (PolyRaw.pair pYItems pZItems)))) pGadget) hT).congr fun a => rfl

private theorem polyRaw_instU : PolyRaw instU := by
  have he : PolyRaw (fun p : (List Bool × List (List Bool × List Bool)) × (List Bool × List Bool) =>
      (p.2.1.length, p.2.2.length)) :=
    PolyRaw.pair (PolyRaw.comp (f := fun p : (List Bool × List (List Bool × List Bool)) ×
      (List Bool × List Bool) => p.2.1) (PolyRaw.comp (f := fun p : (List Bool ×
        List (List Bool × List Bool)) × (List Bool × List Bool) => p.2) PolyRaw.snd PolyRaw.fst)
      PolyRaw.length)
      (PolyRaw.comp (f := fun p : (List Bool × List (List Bool × List Bool)) ×
      (List Bool × List Bool) => p.2.2) (PolyRaw.comp (f := fun p : (List Bool ×
        List (List Bool × List Bool)) × (List Bool × List Bool) => p.2) PolyRaw.snd PolyRaw.snd)
      PolyRaw.length)
  have hg := PolyRaw.pair (PolyRaw.fst (α := List Bool) (β := List (List Bool × List Bool)))
    (PolyRaw.listMap (h := fun g : List Bool × List (List Bool × List Bool) => g.2)
      (f := fun _ e => (e.1.length, e.2.length)) PolyRaw.snd he)
  exact (PolyRaw.comp hg pInstOf).congr fun g => rfl

/-! ### The reduction -/

private theorem reduceCol_good (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ 1 ≤ es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact ⟨4, _, rfl, by norm_num, by decide, by decide⟩
  | some φ =>
    have hg := colGood_colSt φ
    exact ⟨_, _, rfl, hg.three_le, List.length_pos_of_mem (List.mem_reverse.2 hg.palette.1),
      fun e he => hg.em_lt e (List.mem_reverse.1 he)⟩

-- Every item of the gadget is at most its target, when every entry of the four lists is at most
-- `S`.
private theorem gadgetItems_le {S : ℕ} {A B C D : List ℕ} (hA : ∀ a ∈ A, a ≤ S)
    (hB : ∀ b ∈ B, b ≤ S) (hC : ∀ c ∈ C, c ≤ S) (hD : ∀ d ∈ D, d ≤ S) :
    ∀ x ∈ gadgetItems S A B C D, x ≤ gadgetTarget S := by
  intro x hx
  simp only [gadgetItems, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_replicate] at hx
  unfold gadgetTarget
  rcases hx with (((((⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨a, -, b, -, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) |
    ⟨c, hc, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨-, rfl⟩
  · have := hA a ha; omega
  · have := hB b hb; omega
  · omega
  · have := hA a ha; have := hB b hb; omega
  · have := hC c hc; omega
  · have := hD d hd; omega
  · omega

-- The numbers of the instance of a graph: every item is at most the target, and the target is
-- at most `12681216 q³ + 85` for `q = (4 n + 1) m`.
private theorem instOf_le {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∀ a ∈ (instOf n es).1, a ≤ (instOf n es).2) ∧
      (instOf n es).2 ≤ 12681216 * ((4 * n + 1) * es.length) ^ 3 + 85 := by
  have hq : 1 ≤ (4 * n + 1) * es.length := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hS := binTarget_bound _ hq
  have hW := wBase_eq ((4 * n + 1) * es.length)
  refine ⟨gadgetItems_le (fun a ha => ?_) (fun b hb => ?_) (fun c hc => ?_) (fun d hd => ?_), ?_⟩
  · have := tItems_bound _ _ hq (colorTriples_bounds' n es hn hm hes) a ha; omega
  · have := xItems_bound _ (3 * n * es.length) hq b hb; omega
  · have := yItems_bound _ (3 * n * es.length) hq c hc; omega
  · have := zItems_bound _ (3 * n * es.length) hq d hd; omega
  · change gadgetTarget (binTarget ((4 * n + 1) * es.length)) ≤ _
    unfold gadgetTarget
    omega

-- The vertex count and the number of edges are at most the length of the graph's encoding.
private theorem le_length_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    n ≤ (encodeE n es).length ∧ es.length ≤ (encodeE n es).length := by
  have h : ∀ es : List (ℕ × ℕ), es.length ≤ (es.flatMap fun e =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      simp only [List.length_append, List.length_cons]
      omega
  have := h es
  simp only [encodeE, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- **SAT reduces to 3-PARTITION with polynomially bounded numbers.** There are a polynomial-time
map $f$ on bit strings, with $\mathrm{SAT}(x) = \text{3-PARTITION}(f(x))$ for every bit string $x$
(`Cslib.CookLevin.satDec` and `threePartitionDec`), and a polynomial $p$ with natural-number
coefficients such that, whenever $f(x)$ decodes to an instance $(a, B)$, every number $a_j$ of
the list and the target $B$ are at most $p(|x|)$, where $|x|$ is the length of $x$. So the
numbers of the reduction stay polynomial in the input length, and writing them in unary keeps
the instance of polynomial size.

Source: derived here. 3-PARTITION is NP-complete in the strong sense by
[M. R. Garey and D. S. Johnson, *Computers and Intractability* (3-PARTITION)][garey1979computers]
(not read; unverified). -/
public theorem satDec_polyManyOneRed_threePartition_bounded :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      (∀ x, Cslib.CookLevin.satDec x = threePartitionDec (f x)) ∧
      ∃ p : Polynomial ℕ, ∀ x (i : ThreePartitionInstance),
        MetaMathlibExt.BitstringEncoding.bitDecode (f x) = some i →
          (∀ a ∈ i.1, a ≤ p.eval x.length) ∧ i.2 ≤ p.eval x.length := by
  obtain ⟨F, hF, hFe⟩ := polyRaw_instU
  obtain ⟨r, hr⟩ := IsPolyTime.length_bound isPolyTime_reduceCol
  -- The reduction sends `x` to the encoding of the instance of the graph `reduceCol x`.
  have hout : ∀ x, ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ 1 ≤ es.length ∧
      (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
      F (readGraph (reduceCol x)) = bitEncode (instOf n es) := by
    intro x
    obtain ⟨n, es, hx, hn, hm, hes⟩ := reduceCol_good x
    have hmap : (es.map fun e => (List.replicate e.1 true, List.replicate e.2 true)).map
        (fun e => (e.1.length, e.2.length)) = es := by
      simp [Function.comp_def]
    refine ⟨n, es, hx, hn, hm, hes, ?_⟩
    rw [hx, readGraph_encodeE, hFe]
    simp only [instU, List.length_replicate, hmap]
  refine ⟨fun x => F (readGraph (reduceCol x)),
    (isPolyTime_reduceCol.comp polyReadGraph).comp hF, fun x => ?_,
    Polynomial.C 12681216 * ((Polynomial.C 4 * r + 1) * r) ^ 3 + Polynomial.C 85,
    fun x i hi => ?_⟩
  · obtain ⟨n, es, hx, hn, hm, hes, hf⟩ := hout x
    change Cslib.CookLevin.satDec x = threePartitionDec (F (readGraph (reduceCol x)))
    rw [hf, satDec_eq_col3Dec_reduceCol, hx, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
    simp only [threePartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
    rw [← colorable_iff_instOf hn hm hes]
    exact ⟨fun h => h.2, fun h => ⟨fun e he => ⟨(hes e he).1, (hes e he).2.1⟩, h⟩⟩
  · obtain ⟨n, es, hx, hn, hm, hes, hf⟩ := hout x
    change bitDecode (F (readGraph (reduceCol x))) = some i at hi
    rw [hf, bitDecode_bitEncode, Option.some.injEq] at hi
    subst hi
    obtain ⟨hitems, htarget⟩ := instOf_le hn hm hes
    -- The size of the graph is at most the length of its encoding, which is polynomial.
    have hlen := le_length_encodeE n es
    rw [← hx] at hlen
    have hR := hr x
    set R := r.eval x.length
    have hq : (4 * n + 1) * es.length ≤ (4 * R + 1) * R :=
      Nat.mul_le_mul (by omega) (by omega)
    have hq3 := Nat.pow_le_pow_left hq 3
    have hp : (Polynomial.C 12681216 * ((Polynomial.C 4 * r + 1) * r) ^ 3 +
        Polynomial.C 85 : Polynomial ℕ).eval x.length = 12681216 * ((4 * R + 1) * R) ^ 3 + 85 := by
      simp [R]
    rw [hp]
    have hT : (instOf n es).2 ≤ 12681216 * ((4 * R + 1) * R) ^ 3 + 85 := by
      have := Nat.mul_le_mul_left 12681216 hq3
      omega
    exact ⟨fun a ha => (hitems a ha).trans hT, hT⟩

/-- **SAT reduces to 3-PARTITION.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), 3-PARTITION (strongly NP-complete). -/
public theorem satDec_polyManyOneRed_threePartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threePartitionDec := by
  obtain ⟨f, hf, he, -⟩ := satDec_polyManyOneRed_threePartition_bounded
  exact ⟨f, hf, he⟩

end MetaMathlibExt.Complexity.NPComplete.ThreePartition
