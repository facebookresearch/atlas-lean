/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

module `LeanEval.RepresentationTheory.M23TensorSquare` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `m23_irrep_tensor_square_decomp` (manifest
`manifests/problems/m23_irrep_tensor_square_decomp.toml`, rev 1, submitted by Kim Morrison).
Licensed under the Apache License, Version 2.0 (the "License"). You may obtain a copy at
https://www.apache.org/licenses/LICENSE-2.0. The adapted portions are distributed on an "AS IS"
basis, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License
for the specific language governing permissions and limitations. lean-eval ships no NOTICE file.

The adapted portions are the statement and docstring of `m23_irrep_tensor_square_decomp`.
Changes made: ATLAS converted the `@[eval_problem]` theorem into a Batteries `theorem_wanted`,
placed it in the `MathlibExt.GroupTheory.M23TensorSquareWanted` namespace, and subsequently
moved it to this module and converted it into a proved theorem. The mathematical statement is
unchanged.
-/

module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.GroupAction.Embedding
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.Rank
import MathlibExt.GroupTheory.SpecificGroups.Mathieu

/-!
# The tensor square of the deleted permutation representation of the Mathieu group

* `MathlibExt.GroupTheory.M23TensorSquareWanted.RepresentationTheory.m23_irrep_tensor_square_decomp`
-/

@[expose] public section

namespace MathlibExt.GroupTheory.M23TensorSquareWanted
namespace RepresentationTheory

open scoped BigOperators TensorProduct

section Helpers

open MathieuGroup

private abbrev Perm23 := Equiv.Perm (Fin 23)

private def generated (gs : List Perm23) : Subgroup Perm23 :=
  Subgroup.closure {g | g ∈ gs}

private def word (gs : List Perm23) (indices : List ℕ) : Perm23 :=
  (indices.map fun i ↦ gs[i]?.getD 1).prod

private theorem word_mem (gs : List Perm23) (indices : List ℕ) :
    word gs indices ∈ generated gs := by
  unfold word
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  cases h : gs[i]? with
  | none => exact (generated gs).one_mem
  | some t =>
    change t ∈ Subgroup.closure ({g | g ∈ gs} : Set Perm23)
    exact Subgroup.subset_closure (List.mem_of_getElem? h)

private def representatives (gs : List Perm23) (ws : List (List ℕ)) : List Perm23 :=
  ws.map (word gs)

private theorem representatives_mem {gs : List Perm23} {ws : List (List ℕ)} {t : Perm23}
    (ht : t ∈ representatives gs ws) : t ∈ generated gs := by
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ht
  exact word_mem gs w

private def schreier (gs ts : List Perm23) (indices : ℕ × ℕ × ℕ) : Perm23 :=
  (ts[indices.2.2]?.getD 1)⁻¹ * gs[indices.1]?.getD 1 * ts[indices.2.1]?.getD 1

private theorem schreier_mem {gs : List Perm23} {ws : List (List ℕ)} (i : ℕ × ℕ × ℕ) :
    schreier gs (representatives gs ws) i ∈ generated gs := by
  have ht (j : ℕ) : (representatives gs ws)[j]?.getD 1 ∈ generated gs := by
    cases hj : (representatives gs ws)[j]? with
    | none => exact (generated gs).one_mem
    | some t => exact representatives_mem (List.mem_of_getElem? hj)
  have hg : gs[i.1]?.getD 1 ∈ generated gs := by
    simpa [word] using word_mem gs [i.1]
  exact (generated gs).mul_mem ((generated gs).mul_mem ((generated gs).inv_mem (ht _)) hg)
    (ht _)

private abbrev Chain := List (Fin 23 × List Perm23)

/-- Decode a product of later representatives from its base-24 indices. -/
private def decodeFactors : Chain → ℕ → Perm23
  | [], _ => 1
  | (_, ts) :: rest, code => ts[code % 24]?.getD 1 * decodeFactors rest (code / 24)

private theorem decodeFactors_mem {K : Subgroup Perm23} {rows : Chain}
    (hK : ∀ r ∈ rows, ∀ t ∈ r.2, t ∈ K) (code : ℕ) : decodeFactors rows code ∈ K := by
  induction rows generalizing code with
  | nil => exact K.one_mem
  | cons r rows ih =>
    obtain ⟨p, ts⟩ := r
    have h := ih (fun r hr ↦ hK r (List.mem_cons_of_mem _ hr)) (code / 24)
    simp only [decodeFactors]
    apply K.mul_mem _ h
    cases he : ts[code % 24]? with
    | none => exact K.one_mem
    | some t => exact hK (p, ts) (by simp) t (List.mem_of_getElem? he)

private def checksStep (row : Fin 23 × List Perm23) (rest : Chain)
    (gs : List Perm23) (codes : Array ℕ) : Bool :=
  (List.finRange gs.length).all fun i ↦ [false, true].all fun flip ↦
    (List.finRange row.2.length).all fun j ↦
      let s := if flip then gs[i.val]⁻¹ else gs[i.val]
      let code := codes[(2 * i.val + flip.toNat) * row.2.length + j.val]?.getD 0
      match row.2[code % 24]? with
      | none => false
      | some t =>
        let k := decodeFactors rest (code / 24)
        (List.finRange 23).all fun x ↦ (s * row.2[j.val]) x == (t * k) x

private theorem step_cover {gs : List Perm23} {row : Fin 23 × List Perm23} {rows : Chain}
    {K : Subgroup Perm23} {codes : Array ℕ}
    (hK : ∀ r ∈ rows, ∀ t ∈ r.2, t ∈ K)
    (hc : checksStep row rows gs codes = true) (h1 : 1 ∈ row.2) {g : Perm23}
    (hg : g ∈ generated gs) : ∃ t ∈ row.2, ∃ k ∈ K, g = t * k := by
  let P (s : Perm23) := ∀ t ∈ row.2, ∃ u ∈ row.2, ∃ k ∈ K, s * t = u * k
  have hgen (s : Perm23) (hs : ∃ v ∈ gs, s ∈ [v, v⁻¹]) : P s := by
    intro t ht
    obtain ⟨v, hv, hvs⟩ := hs
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ht
    have hs : ∃ b : Bool, (if b then gs[i.val]⁻¹ else gs[i.val]) = s := by
      change gs[i.val] = v at hi
      rw [hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvs
      rcases hvs with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨b, hb⟩ := hs
    have h := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hc i (by simp)) b (by cases b <;> simp)) j (by simp)
    simp only at h
    split at h
    · contradiction
    · rename_i u hu
      let code := codes[(2 * i.val + b.toNat) * row.2.length + j.val]?.getD 0
      let k := decodeFactors rows (code / 24)
      have hEq : s * t = u * k := by
        apply Equiv.ext
        intro x
        have hpt := beq_iff_eq.mp (List.all_eq_true.mp h x (by simp))
        change row.2[j.val] = t at hj
        rwa [hb, hj] at hpt
      exact ⟨u, List.mem_of_getElem? hu, k, decodeFactors_mem hK _, hEq⟩
  have hmul {a b : Perm23} (ha : P a) (hb : P b) : P (a * b) := by
    intro t ht
    obtain ⟨u, hu, k, hk, he⟩ := hb t ht
    obtain ⟨v, hv, l, hl, he'⟩ := ha u hu
    refine ⟨v, hv, l * k, K.mul_mem hl hk, ?_⟩
    calc
      (a * b) * t = a * (b * t) := mul_assoc _ _ _
      _ = (a * u) * k := by rw [he, mul_assoc]
      _ = v * (l * k) := by rw [he', mul_assoc]
  have hp : P g ∧ P g⁻¹ := by
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨hgen x ⟨x, hx, by simp⟩, hgen x⁻¹ ⟨x, hx, by simp⟩⟩
    | one =>
      have : P 1 := fun t ht ↦ ⟨t, ht, 1, K.one_mem, by simp⟩
      simpa using And.intro this this
    | mul a b _ _ ha hb =>
      exact ⟨hmul ha.1 hb.1, by simpa only [mul_inv_rev] using hmul hb.2 ha.2⟩
    | inv a _ ha => simpa using And.intro ha.2 ha.1
  simpa using hp.1 1 h1

private theorem card_step {gs : List Perm23} {row : Fin 23 × List Perm23} {rows : Chain}
    {K : Subgroup Perm23} {codes : Array ℕ}
    (hk : K ≤ generated gs) (hfix : ∀ k ∈ K, k row.1 = row.1)
    (ht : ∀ t ∈ row.2, t ∈ generated gs)
    (hK : ∀ r ∈ rows, ∀ t ∈ r.2, t ∈ K)
    (hc : checksStep row rows gs codes = true) (h1 : 1 ∈ row.2)
    (hd : (row.2.map fun t ↦ t row.1).Nodup) :
    Nat.card (generated gs) = row.2.length * Nat.card K := by
  let f (a : Fin row.2.length × K) : generated gs :=
    ⟨row.2[a.1] * a.2, (generated gs).mul_mem
      (ht _ (List.getElem_mem _)) (hk a.2.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, k⟩ ⟨j, l⟩ hij
      have he : row.2[i] * (k : Perm23) = row.2[j] * l := congrArg Subtype.val hij
      have hi : i = j := by
        let e : Fin row.2.length ≃ Fin (row.2.map fun t ↦ t row.1).length :=
          finCongr (List.length_map _).symm
        apply e.injective
        apply List.nodup_iff_injective_get.mp hd
        simpa [e, Equiv.Perm.mul_apply, hfix k k.2, hfix l l.2] using
          congrArg (fun u : Perm23 ↦ u row.1) he
      subst j
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
    · intro g
      obtain ⟨t, ht', k, hk', he⟩ := step_cover hK hc h1 g.2
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht'
      exact ⟨(i, ⟨k, hk'⟩), Subtype.ext (by
        change row.2[i] * k = g.val
        change row.2[i] = t at hi
        rw [hi, he])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fin]


/-- A permutation given by its image and inverse-image tables. -/
private def tabulated (f g : Array (Fin 23))
    (h₁ : ∀ x : Fin 23, g[f[x.val]?.getD 0 |>.val]?.getD 0 = x)
    (h₂ : ∀ x : Fin 23, f[g[x.val]?.getD 0 |>.val]?.getD 0 = x) : Perm23 :=
  ⟨fun x ↦ f[x.val]?.getD 0, fun x ↦ g[x.val]?.getD 0, h₁, h₂⟩

private theorem generated_le_of_mem {gs : List Perm23} {H : Subgroup Perm23}
    (h : ∀ g ∈ gs, g ∈ H) : generated gs ≤ H := by
  change Subgroup.closure {g | g ∈ gs} ≤ H
  exact (Subgroup.closure_le (K := H)).mpr h

private theorem generated_fixes {gs : List Perm23} (p : Fin 23)
    (h : gs.all (fun g ↦ g p == p) = true) :
    ∀ g ∈ generated gs, g p = p :=
  generated_le_of_mem (H := MulAction.stabilizer Perm23 p) fun g hg ↦
    beq_iff_eq.mp (List.all_eq_true.mp h g hg)

-- Each row starts with the identity. The remaining words are read in multiplication order.
-- The generators for the next row are Schreier residues, indexed by generator, source and target.
private def gen0_0 : Perm23 :=
  tabulated #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0]
    #[22, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
    (by decide) (by decide)

private def gen0_1 : Perm23 :=
  tabulated #[0, 1, 16, 12, 3, 5, 8, 17, 2, 6, 11, 22, 13, 18, 19, 14, 9, 10, 4, 21, 15, 20, 7]
    #[0, 1, 8, 4, 18, 5, 9, 22, 6, 16, 17, 10, 3, 12, 15, 20, 2, 7, 13, 14, 21, 19, 11]
    (by decide) (by decide)

private def generators0 : List Perm23 := [gen0_0, gen0_1]

private def words0 : List (List ℕ) :=
  [[], [0], [0, 0], [0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 1, 1, 0, 0],
   [0, 1, 1, 1, 0, 0], [1, 1, 1, 1, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0],
   [1, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [1, 0, 0],
   [0, 1, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0],
   [1, 0, 0, 0, 1, 0, 0], [1, 0, 1, 0, 1, 0, 0]]

private def row0 : Fin 23 × List Perm23 := (0, representatives generators0 words0)

private def gen1_0 : Perm23 :=
  tabulated #[0, 8, 14, 6, 20, 5, 16, 2, 19, 17, 4, 9, 1, 18, 12, 13, 15, 21, 22, 7, 11, 10, 3]
    #[0, 12, 7, 22, 10, 5, 3, 19, 1, 11, 21, 20, 14, 15, 2, 16, 6, 9, 13, 8, 4, 17, 18]
    (by decide) (by decide)

private def gen1_1 : Perm23 :=
  tabulated #[0, 13, 12, 15, 2, 16, 20, 1, 4, 19, 6, 3, 5, 21, 9, 22, 17, 8, 18, 7, 11, 14, 10]
    #[0, 7, 4, 11, 8, 12, 10, 19, 17, 14, 22, 20, 2, 1, 21, 3, 5, 16, 18, 9, 6, 13, 15]
    (by decide) (by decide)

private def generators1 : List Perm23 := [gen1_0, gen1_1]

private def words1 : List (List ℕ) :=
  [[], [1, 1, 0], [0, 0, 0, 1], [1, 0], [1, 1, 1, 1, 0], [1, 0, 1, 1], [0, 0, 0], [0],
   [1, 1, 1, 1], [0, 1, 1], [0, 0, 1, 0], [1, 1, 1, 0], [1], [1, 1, 1], [1, 0, 0, 0, 1],
   [0, 1, 0, 1, 1], [0, 1, 1, 1, 1], [0, 1], [0, 0], [0, 1, 0], [1, 1], [0, 0, 1]]

private def row1 : Fin 23 × List Perm23 := (1, representatives generators1 words1)

private def gen2_0 : Perm23 :=
  tabulated #[0, 1, 14, 13, 15, 7, 21, 4, 5, 22, 9, 17, 3, 11, 20, 8, 16, 12, 2, 18, 19, 10, 6]
    #[0, 1, 18, 12, 7, 8, 22, 5, 15, 10, 21, 13, 17, 3, 2, 4, 16, 11, 19, 20, 14, 6, 9]
    (by decide) (by decide)

private def gen2_1 : Perm23 :=
  tabulated #[0, 1, 16, 10, 21, 12, 11, 15, 22, 9, 7, 4, 13, 17, 19, 3, 20, 5, 2, 14, 18, 6, 8]
    #[0, 1, 18, 15, 11, 17, 21, 10, 22, 9, 3, 6, 5, 12, 19, 7, 2, 13, 20, 14, 16, 4, 8]
    (by decide) (by decide)

private def gen2_2 : Perm23 :=
  tabulated #[0, 1, 14, 11, 21, 16, 19, 8, 20, 2, 3, 13, 7, 4, 15, 17, 18, 6, 12, 9, 5, 22, 10]
    #[0, 1, 9, 10, 13, 20, 17, 12, 7, 19, 22, 3, 18, 11, 2, 14, 5, 15, 16, 6, 8, 4, 21]
    (by decide) (by decide)

private def generators2 : List Perm23 := [gen2_0, gen2_1, gen2_2]

private def words2 : List (List ℕ) :=
  [[], [1, 2, 0], [0, 0, 2, 0, 0], [2, 0, 0], [2, 2, 2, 0], [0, 2, 0, 0], [0, 2, 0],
   [2, 1, 0], [1, 1, 2, 0], [2, 1, 2, 0], [2, 2, 1], [0, 1, 2, 0], [0], [2, 0], [1],
   [2, 2, 0], [2, 1], [1, 0], [0, 0], [0, 2, 2, 2, 0], [0, 2, 1, 0]]

private def row2 : Fin 23 × List Perm23 := (2, representatives generators2 words2)

private def gen3_0 : Perm23 :=
  tabulated #[0, 1, 2, 19, 10, 6, 4, 13, 3, 18, 11, 5, 14, 20, 7, 8, 15, 21, 17, 16, 12, 22, 9]
    #[0, 1, 2, 8, 6, 11, 5, 14, 15, 22, 4, 10, 20, 7, 12, 16, 19, 18, 9, 3, 13, 17, 21]
    (by decide) (by decide)

private def gen3_1 : Perm23 :=
  tabulated #[0, 1, 2, 13, 12, 16, 3, 5, 10, 21, 6, 20, 15, 8, 4, 19, 11, 22, 9, 14, 7, 17, 18]
    #[0, 1, 2, 6, 14, 7, 10, 20, 13, 18, 8, 16, 4, 3, 19, 12, 5, 21, 22, 15, 11, 9, 17]
    (by decide) (by decide)

private def gen3_2 : Perm23 :=
  tabulated #[0, 1, 2, 4, 14, 22, 11, 8, 19, 15, 20, 21, 6, 3, 13, 9, 5, 16, 7, 18, 10, 12, 17]
    #[0, 1, 2, 13, 3, 16, 12, 18, 7, 15, 20, 6, 21, 14, 4, 9, 17, 22, 19, 8, 10, 11, 5]
    (by decide) (by decide)

private def generators3 : List Perm23 := [gen3_0, gen3_1, gen3_2]

private def words3 : List (List ℕ) :=
  [[], [2], [2, 0, 0], [1, 0, 2], [0, 1, 0], [1, 1], [1, 2, 0], [0, 2], [1, 0, 0], [1, 2],
   [1], [1, 0], [0, 0, 0], [0, 0], [0, 2, 0], [2, 0], [0], [0, 1], [2, 1, 0, 0],
   [2, 2, 0, 0]]

private def row3 : Fin 23 × List Perm23 := (3, representatives generators3 words3)

private def gen4_0 : Perm23 :=
  tabulated #[0, 1, 2, 3, 19, 14, 12, 8, 22, 10, 15, 4, 16, 21, 17, 9, 6, 5, 13, 11, 20, 18, 7]
    #[0, 1, 2, 3, 11, 17, 16, 22, 7, 15, 9, 19, 6, 18, 5, 10, 12, 14, 21, 4, 20, 13, 8]
    (by decide) (by decide)

private def gen4_1 : Perm23 :=
  tabulated #[0, 1, 2, 3, 12, 5, 9, 10, 16, 6, 7, 22, 4, 18, 14, 19, 8, 17, 13, 15, 21, 20, 11]
    #[0, 1, 2, 3, 12, 5, 9, 10, 16, 6, 7, 22, 4, 18, 14, 19, 8, 17, 13, 15, 21, 20, 11]
    (by decide) (by decide)

private def gen4_2 : Perm23 :=
  tabulated #[0, 1, 2, 3, 8, 5, 20, 15, 4, 21, 19, 13, 16, 11, 14, 7, 12, 17, 22, 10, 6, 9, 18]
    #[0, 1, 2, 3, 8, 5, 20, 15, 4, 21, 19, 13, 16, 11, 14, 7, 12, 17, 22, 10, 6, 9, 18]
    (by decide) (by decide)

private def generators4 : List Perm23 := [gen4_0, gen4_1, gen4_2]

private def words4 : List (List ℕ) :=
  [[], [0, 0, 1], [2, 1, 0], [2], [0, 1, 0], [2, 0], [0, 0], [1], [2, 0, 0], [1, 0], [0, 1],
   [2, 0, 2], [0], [2, 0, 0, 1], [0, 2, 0, 0], [0, 2]]

private def row4 : Fin 23 × List Perm23 := (4, representatives generators4 words4)

private def gen5_0 : Perm23 :=
  tabulated #[0, 1, 2, 3, 4, 17, 18, 12, 9, 21, 7, 20, 10, 16, 5, 6, 22, 14, 15, 11, 19, 8, 13]
    #[0, 1, 2, 3, 4, 14, 15, 10, 21, 8, 12, 19, 7, 22, 17, 18, 13, 5, 6, 20, 11, 9, 16]
    (by decide) (by decide)

private def generators5 : List Perm23 := [gen5_0]

private def words5 : List (List ℕ) :=
  [[], [0, 0], [0]]

private def row5 : Fin 23 × List Perm23 := (5, representatives generators5 words5)

private def generators6 : List Perm23 := []

private theorem generators1_le : generated generators1 ≤ generated generators0 := by
  apply generated_le_of_mem
  simp only [generators1, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl)
  · have he : gen1_0 = schreier generators0 row0.2 (0, 5, 6) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words0) (0, 5, 6)
  · have he : gen1_1 = schreier generators0 row0.2 (0, 7, 8) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words0) (0, 7, 8)

private theorem generators2_le : generated generators2 ≤ generated generators1 := by
  apply generated_le_of_mem
  simp only [generators2, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl)
  · have he : gen2_0 = schreier generators1 row1.2 (0, 1, 13) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words1) (0, 1, 13)
  · have he : gen2_1 = schreier generators1 row1.2 (0, 2, 5) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words1) (0, 2, 5)
  · have he : gen2_2 = schreier generators1 row1.2 (0, 4, 4) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words1) (0, 4, 4)

private theorem generators3_le : generated generators3 ≤ generated generators2 := by
  apply generated_le_of_mem
  simp only [generators3, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl)
  · have he : gen3_0 = schreier generators2 row2.2 (0, 2, 13) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words2) (0, 2, 13)
  · have he : gen3_1 = schreier generators2 row2.2 (0, 8, 7) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words2) (0, 8, 7)
  · have he : gen3_2 = schreier generators2 row2.2 (0, 9, 15) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words2) (0, 9, 15)

private theorem generators4_le : generated generators4 ≤ generated generators3 := by
  apply generated_le_of_mem
  simp only [generators4, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl)
  · have he : gen4_0 = schreier generators3 row3.2 (0, 2, 3) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words3) (0, 2, 3)
  · have he : gen4_1 = schreier generators3 row3.2 (0, 3, 1) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words3) (0, 3, 1)
  · have he : gen4_2 = schreier generators3 row3.2 (0, 4, 10) := by
      exact Equiv.ext (by decide)
    rw [he]
    exact schreier_mem (ws := words3) (0, 4, 10)

private theorem generators5_le : generated generators5 ≤ generated generators4 := by
  apply generated_le_of_mem
  simp only [generators5, List.mem_cons, List.not_mem_nil, or_false]
  rintro g rfl
  have he : gen5_0 = schreier generators4 row4.2 (0, 2, 3) := Equiv.ext (by decide)
  rw [he]
  exact schreier_mem (ws := words4) (0, 2, 3)

private theorem generators6_le : generated generators6 ≤ generated generators5 := by
  apply generated_le_of_mem
  simp [generators6]

private theorem generated0_eq : generated generators0 = M23 := by
  have ha : gen0_0 = m23Cycle := Equiv.ext (by decide)
  have hb : gen0_1 = m23FiveCycles := Equiv.ext (by decide)
  unfold generated M23
  apply congrArg Subgroup.closure
  ext g
  simp [generators0, ha, hb]

private def factors0 : Array ℕ :=
  #[1, 2, 3, 4, 5, 174, 7, 296, 1898553, 17454826, 11, 8774628, 13, 14, 15, 13193176, 17, 18, 19,
   20, 20412669, 1250734, 1112760, 9197350, 0, 1, 2, 3, 4, 17487629, 6, 1377367, 1060088,
   2124753, 10, 2119019, 12, 13, 14, 12853503, 16, 17, 18, 19, 10625804, 12710853, 20605824,
   16028689, 16, 12, 17047899, 1530485, 8, 10756673, 2, 6, 10513763, 22, 774877, 20164554,
   1217803, 12023558, 9, 10, 17697940, 21, 20131911, 8177324, 10858015, 17781120, 2923345, 8,
   19440892, 11775210, 20586317, 9, 3205174, 6, 16, 17, 16384618, 3, 11714340, 18740847,
   16293956, 2, 18060007, 19645333, 12643430, 4252101, 19, 11]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
-- Check the pointwise equalities for all the factorizations in this row.
private theorem checks0 :
    checksStep row0 [row1, row2, row3, row4, row5] generators0 factors0 = true := by
  decide +kernel

private theorem card0 : Nat.card (generated generators0) =
    23 * Nat.card (generated generators1) := by
  apply card_step (row := row0) (rows := [row1, row2, row3, row4, row5])
  · exact generators1_le
  · exact generated_fixes 0 (by decide)
  · exact fun _ ↦ representatives_mem
  · intro r hr t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact representatives_mem (ws := words1) ht
    · exact (generators2_le (representatives_mem (ws := words2) ht))
    · exact (generators2_le (generators3_le (representatives_mem (ws := words3) ht)))
    · exact generators2_le (generators3_le (generators4_le
        (representatives_mem (ws := words4) ht)))
    · exact generators2_le (generators3_le (generators4_le (generators5_le
        (representatives_mem (ws := words5) ht))))
  · exact checks0
  · exact List.mem_map.mpr ⟨[], by decide, rfl⟩
  · decide

private def factors1 : Array ℕ :=
  #[7, 301, 341, 19, 738724, 15, 470689, 18, 16, 57315, 175904, 361152, 17, 47867, 668796,
   851966, 88460, 21, 6, 10, 9, 2, 728651, 527334, 21, 211017, 490924, 147842, 18, 0, 341026,
   20, 19, 190549, 502718, 148417, 378327, 5, 8, 12, 7, 3, 100384, 17, 12, 11, 14, 1, 155559,
   74899, 438600, 3, 774978, 5, 819818, 4, 20, 8, 213021, 128272, 418183, 59369, 443022, 527170,
   13, 713409, 57390, 3, 511522, 7, 11, 9, 467298, 341008, 13, 102021, 351859, 1, 0, 20, 2,
   6796, 769575, 847481, 52760, 148037, 12, 366086]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
-- Check the pointwise equalities for all the factorizations in this row.
private theorem checks1 : checksStep row1 [row2, row3, row4, row5] generators1 factors1 = true := by
  decide +kernel

private theorem card1 : Nat.card (generated generators1) =
    22 * Nat.card (generated generators2) := by
  apply card_step (row := row1) (rows := [row2, row3, row4, row5])
  · exact generators2_le
  · exact generated_fixes 1 (by decide)
  · exact fun _ ↦ representatives_mem
  · intro r hr t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact representatives_mem (ws := words2) ht
    · exact (generators3_le (representatives_mem (ws := words3) ht))
    · exact (generators3_le (generators4_le (representatives_mem (ws := words4) ht)))
    · exact generators3_le (generators4_le (generators5_le
        (representatives_mem (ws := words5) ht)))
  · exact checks1
  · exact List.mem_map.mpr ⟨[], by decide, rfl⟩
  · decide

private def factors2 : Array ℕ :=
  #[12, 11, 397, 5, 19, 2, 1851, 20, 247, 39, 31345, 19377, 18, 6, 7646, 21922, 3120, 1576,
   17297, 35936, 35236, 6184, 20842, 5, 390, 5492, 3, 13, 32336, 36499, 28091, 4263, 1, 0, 1850,
   31142, 14649, 18569, 17298, 12, 4, 7, 14, 8, 18259, 6730, 20889, 20173, 28508, 22495, 28229,
   5402, 14555, 2703, 17, 1, 8778, 8307, 2472, 6468, 27880, 22036, 78, 6160, 13, 777, 35463,
   17467, 20168, 34316, 823, 1, 8452, 16947, 7042, 6473, 28229, 0, 13979, 13938, 12, 29246,
   17738, 8406, 30780, 9, 6355, 6542, 29033, 32694, 18690, 29184, 6121, 6347, 7565, 30626, 13,
   15, 16, 4, 10, 7, 3, 16292, 33488, 20455, 33608, 1379, 18, 15, 17410, 32693, 17, 31724, 1,
   16, 19017, 1920, 12, 28107, 13, 14, 13996, 32070, 19010, 18763]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
-- Check the pointwise equalities for all the factorizations in this row.
private theorem checks2 : checksStep row2 [row3, row4, row5] generators2 factors2 = true := by
  decide +kernel

private theorem card2 : Nat.card (generated generators2) =
    21 * Nat.card (generated generators3) := by
  apply card_step (row := row2) (rows := [row3, row4, row5])
  · exact generators3_le
  · exact generated_fixes 2 (by decide)
  · exact fun _ ↦ representatives_mem
  · intro r hr t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact representatives_mem (ws := words3) ht
    · exact (generators4_le (representatives_mem (ws := words4) ht))
    · exact (generators4_le (generators5_le (representatives_mem (ws := words5) ht)))
  · exact checks2
  · exact List.mem_map.mpr ⟨[], by decide, rfl⟩
  · decide

private def factors3 : Array ℕ :=
  #[16, 7, 291, 169, 82, 72, 1335, 800, 1418, 803, 17, 4, 77, 12, 906, 14, 13, 129, 1363, 1374,
   77, 171, 1424, 146, 11, 84, 1387, 1, 271, 641, 76, 273, 13, 16, 15, 54, 0, 10, 902, 834, 10,
   9, 685, 816, 1418, 1351, 714, 3, 1457, 636, 5, 1345, 1456, 8, 883, 6, 11, 4, 302, 375, 1347,
   827, 1420, 7, 17, 10, 15, 821, 13, 1, 0, 16, 129, 674, 162, 211, 1452, 1448, 750, 1478, 1,
   1235, 19, 680, 797, 952, 1452, 185, 18, 1347, 600, 250, 342, 2, 157, 1324, 15, 1423, 33, 302,
   610, 0, 13, 825, 63, 268, 348, 1433, 675, 234, 947, 913, 1446, 302, 163, 16, 245, 175, 8, 2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
-- Check the pointwise equalities for all the factorizations in this row.
private theorem checks3 : checksStep row3 [row4, row5] generators3 factors3 = true := by
  decide +kernel

private theorem card3 : Nat.card (generated generators3) =
    20 * Nat.card (generated generators4) := by
  apply card_step (row := row3) (rows := [row4, row5])
  · exact generators4_le
  · exact generated_fixes 3 (by decide)
  · exact fun _ ↦ representatives_mem
  · intro r hr t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact representatives_mem (ws := words4) ht
    · exact (generators5_le (representatives_mem (ws := words5) ht))
  · exact checks3
  · exact List.mem_map.mpr ⟨[], by decide, rfl⟩
  · decide

private def factors4 : Array ℕ :=
  #[12, 7, 51, 15, 53, 33, 0, 10, 14, 4, 1, 8, 6, 37, 11, 26, 6, 10, 63, 26, 9, 28, 12, 1, 11,
   53, 7, 14, 0, 61, 8, 3, 7, 4, 5, 58, 1, 2, 39, 0, 35, 12, 27, 56, 9, 62, 37, 54, 7, 4, 5, 58,
   1, 2, 39, 0, 35, 12, 27, 56, 9, 62, 37, 54, 3, 13, 9, 0, 62, 12, 8, 58, 6, 2, 31, 15, 5, 1,
   28, 11, 3, 13, 9, 0, 62, 12, 8, 58, 6, 2, 31, 15, 5, 1, 28, 11]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
-- Check the pointwise equalities for all the factorizations in this row.
private theorem checks4 : checksStep row4 [row5] generators4 factors4 = true := by
  decide +kernel

private theorem card4 : Nat.card (generated generators4) =
    16 * Nat.card (generated generators5) := by
  apply card_step (row := row4) (rows := [row5])
  · exact generators5_le
  · exact generated_fixes 4 (by decide)
  · exact fun _ ↦ representatives_mem
  · intro r hr t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst r
    exact representatives_mem (ws := words5) ht
  · exact checks4
  · exact List.mem_map.mpr ⟨[], by decide, rfl⟩
  · decide

private def factors5 : Array ℕ :=
  #[2, 0, 1, 1, 2, 0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
-- Check the pointwise equalities for all the factorizations in this row.
private theorem checks5 : checksStep row5 [] generators5 factors5 = true := by
  decide +kernel

private theorem card5 : Nat.card (generated generators5) =
    3 * Nat.card (generated generators6) := by
  apply card_step (row := row5) (rows := [])
  · exact generators6_le
  · exact generated_fixes 5 (by decide)
  · exact fun _ ↦ representatives_mem
  · simp
  · exact checks5
  · exact List.mem_map.mpr ⟨[], by decide, rfl⟩
  · decide

private theorem card_M23 : Nat.card M23 = 10200960 := by
  have h : generated generators6 = ⊥ := by simp [generated, generators6]
  rw [← generated0_eq, card0, card1, card2, card3, card4, card5, h]
  norm_num


private noncomputable instance : Fintype M23 := Fintype.ofFinite _

private noncomputable instance : Invertible (Nat.card M23 : ℂ) :=
  invertibleOfNonzero (by rw [card_M23]; norm_num)

private def reaches (p : Fin 23) (ts : List Perm23) : Bool :=
  (List.finRange 23).all fun q ↦ if p ≤ q then ts.any fun t ↦
    (t p == q) && (List.finRange 23).all fun x ↦ if x < p then t x == x else true
    else true

private theorem of_reaches {p q : Fin 23} {ts : List Perm23}
    (ht : ∀ t ∈ ts, t ∈ M23) (hc : reaches p ts = true) (hpq : p ≤ q) :
    ∃ g : M23, g.val p = q ∧ ∀ x < p, g.val x = x := by
  have h := List.all_eq_true.mp hc q (by simp)
  simp only [hpq, ite_true] at h
  obtain ⟨t, ht', hcheck⟩ := List.any_eq_true.mp h
  obtain ⟨hp, hx⟩ := Bool.and_eq_true_iff.mp hcheck
  refine ⟨⟨t, ht t ht'⟩, beq_iff_eq.mp hp, fun x hxp ↦ ?_⟩
  exact beq_iff_eq.mp (by simpa [hxp] using List.all_eq_true.mp hx x (by simp))

private theorem m23_moves (p q : Fin 23) (hp : p.val < 4) (hpq : p ≤ q) :
    ∃ g : M23, g.val p = q ∧ ∀ x < p, g.val x = x := by
  have h : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
    simp only [Fin.ext_iff]
    omega
  rcases h with rfl | rfl | rfl | rfl
  · exact of_reaches (fun _ ht ↦ generated0_eq ▸ representatives_mem (ws := words0) ht)
      (by decide : reaches 0 row0.2 = true) hpq
  · exact of_reaches
      (fun _ ht ↦ generated0_eq ▸ generators1_le (representatives_mem (ws := words1) ht))
      (by decide : reaches 1 row1.2 = true) hpq
  · exact of_reaches (fun _ ht ↦ generated0_eq ▸
      generators1_le (generators2_le (representatives_mem (ws := words2) ht)))
      (by decide : reaches 2 row2.2 = true) hpq
  · exact of_reaches (fun _ ht ↦ generated0_eq ▸
      generators1_le (generators2_le (generators3_le (representatives_mem (ws := words3) ht))))
      (by decide : reaches 3 row3.2 = true) hpq

private theorem m23_moves_embedding (k : ℕ) (hk : k ≤ 4) (e : Fin k ↪ Fin 23) :
    ∃ g : M23, ∀ i : Fin k, g.val (Fin.castLE (by omega) i) = e i := by
  induction k with
  | zero => exact ⟨1, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih (by omega) ((Fin.castLEEmb (Nat.le_succ k)).trans e)
    let p : Fin 23 := ⟨k, by omega⟩
    let q : Fin 23 := g.val.symm (e (Fin.last k))
    have hpq : p ≤ q := by
      by_contra! h
      let i : Fin k := ⟨q.val, h⟩
      have hEq : e (Fin.castLE (Nat.le_succ k) i) = e (Fin.last k) := by
        have hgi := hg i
        change g.val (Fin.castLE (by omega) i) = e (Fin.castLE (Nat.le_succ k) i) at hgi
        rw [← hgi]
        exact g.val.apply_symm_apply _
      have hval := congrArg Fin.val (e.injective hEq)
      exact (Nat.ne_of_lt i.isLt) hval
    obtain ⟨t, ht, hfix⟩ := m23_moves p q (by dsimp [p]; omega) hpq
    refine ⟨g * t, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · change g.val (t.val p) = e (Fin.last k)
      rw [ht, Equiv.apply_symm_apply]
    · change g.val (t.val (Fin.castLE (by omega) j)) = e j.castSucc
      rw [hfix _ j.isLt]
      exact hg j

private theorem m23_pretransitive_embedding {k : ℕ} (hk : k ≤ 4) :
    MulAction.IsPretransitive M23 (Fin k ↪ Fin 23) := by
  constructor
  intro e f
  obtain ⟨a, ha⟩ := m23_moves_embedding k hk e
  obtain ⟨b, hb⟩ := m23_moves_embedding k hk f
  refine ⟨b * a⁻¹, Function.Embedding.ext fun i ↦ ?_⟩
  change b.val (a.val.symm (e i)) = f i
  rw [← ha i, Equiv.symm_apply_apply, hb]

private def cycle : M23 :=
  ⟨m23Cycle, ((m23_le_iff M23).mp le_rfl).1⟩

private def fiveCycles : M23 :=
  ⟨m23FiveCycles, ((m23_le_iff M23).mp le_rfl).2⟩

set_option maxRecDepth 2048 in
private theorem simple_M23 : IsSimpleGroup M23 := by
  classical
  have hcycle : cycle ≠ 1 := by
    intro h
    have he := congrArg (fun g : M23 ↦ g.val 0) h
    have : (1 : Fin 23) = 0 := he
    exact (by decide : (1 : Fin 23) ≠ 0) this
  have : Nontrivial M23 := ⟨⟨cycle, 1, hcycle⟩⟩
  refine { eq_bot_or_eq_top_of_normal := ?_ }
  intro N hnormal
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  have : MulAction.IsPretransitive M23 (Fin 23) := by
    constructor
    intro x y
    obtain ⟨a, ha, _⟩ := m23_moves 0 x (by decide) (Fin.zero_le _)
    obtain ⟨b, hb, _⟩ := m23_moves 0 y (by decide) (Fin.zero_le _)
    refine ⟨b * a⁻¹, ?_⟩
    change b.val (a.val.symm x) = y
    rw [← ha, Equiv.symm_apply_apply, hb]
  have := MulAction.IsPreprimitive.of_prime_card (G := M23) (X := Fin 23)
    (show Nat.Prime (Nat.card (Fin 23)) by rw [Nat.card_fin]; decide)
  have hfixed : MulAction.fixedPoints N (Fin 23) ≠ Set.univ := by
    intro h
    apply hbot
    rw [eq_bot_iff]
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx : x ∈ MulAction.fixedPoints N (Fin 23) := h ▸ Set.mem_univ x
    exact MulAction.mem_fixedPoints.mp hx ⟨g, hg⟩
  have := MulAction.IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  let : Fintype N := Fintype.ofFinite _
  let : Fintype (MulAction.orbit N (0 : Fin 23)) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer N (0 : Fin 23)) := Fintype.ofFinite _
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := N) (0 : Fin 23)
  have horbcard : Fintype.card (MulAction.orbit N (0 : Fin 23)) = 23 := by
    classical
    rw [← Nat.card_eq_fintype_card,
      (MulAction.isPretransitive_iff_orbit_eq_univ (G := N) (0 : Fin 23)).mp inferInstance,
      Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hN : 23 ∣ Nat.card N := by
    rw [Nat.card_eq_fintype_card, ← horb, horbcard]
    exact dvd_mul_right _ _
  let π := QuotientGroup.mk' N
  have hnq : ¬ 23 ∣ Nat.card (M23 ⧸ N) := by
    intro hd
    have h := Nat.mul_dvd_mul hd hN
    rw [← N.card_eq_card_quotient_mul_card_subgroup, card_M23] at h
    exact (by decide : ¬ 23 * 23 ∣ 10200960) h
  have ha' : gen0_0 = m23Cycle := Equiv.ext (by decide)
  have hb' : gen0_1 = m23FiveCycles := Equiv.ext (by decide)
  have ha : cycle ^ 23 = 1 := by
    apply Subtype.ext
    change m23Cycle ^ 23 = 1
    rw [← ha']
    exact Equiv.ext (by decide)
  have hb : fiveCycles ^ 5 = 1 := by
    apply Subtype.ext
    change m23FiveCycles ^ 5 = 1
    rw [← hb']
    exact Equiv.ext (by decide)
  have hab : (cycle ^ 2 * fiveCycles) ^ 23 = 1 := by
    apply Subtype.ext
    change (m23Cycle ^ 2 * m23FiveCycles) ^ 23 = 1
    rw [← ha', ← hb']
    exact Equiv.ext (by decide)
  have haQ : π cycle = 1 := by
    have hd := orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, ha, map_one] :
      (π cycle) ^ 23 = 1)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp hd with h | h
    · exact orderOf_eq_one_iff.mp h
    · have hdvd := orderOf_dvd_natCard (π cycle)
      rw [h] at hdvd
      exact (hnq hdvd).elim
  have hbQ : π fiveCycles = 1 := by
    have h5 : (π fiveCycles) ^ 5 = 1 := by rw [← map_pow, hb, map_one]
    have h23 : (π fiveCycles) ^ 23 = 1 := by
      simpa [map_mul, map_pow, haQ] using congrArg π hab
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 5 23)
      (orderOf_dvd_iff_pow_eq_one.mpr h5) (orderOf_dvd_iff_pow_eq_one.mpr h23))
  have hle : M23 ≤ N.map M23.subtype := (m23_le_iff _).mpr
    ⟨⟨cycle, (QuotientGroup.eq_one_iff cycle).mp haQ, rfl⟩,
      ⟨fiveCycles, (QuotientGroup.eq_one_iff fiveCycles).mp hbQ, rfl⟩⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨x, hx, he⟩ := hle g.2
  exact (Subtype.ext he : x = g) ▸ hx

private noncomputable def fixed (g : M23) : ℕ :=
  Nat.card (MulAction.fixedBy (Fin 23) g)

private theorem fixed_inv (g : M23) : fixed g⁻¹ = fixed g := by
  have h : MulAction.fixedBy (Fin 23) g⁻¹ = MulAction.fixedBy (Fin 23) g := by
    ext x
    rw [MulAction.mem_fixedBy, MulAction.mem_fixedBy, inv_smul_eq_iff, eq_comm]
  simp only [fixed, h]

private theorem fixed_le (g : M23) : fixed g ≤ 23 := by
  rw [← Nat.card_fin (n := 23)]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private theorem sum_fixed_descFactorial (k : ℕ) (hk : k ≤ 4) :
    ∑ g : M23, (fixed g).descFactorial k = Fintype.card M23 := by
  classical
  let X := Fin k ↪ Fin 23
  have : Nonempty X := ⟨Fin.castLEEmb (by omega)⟩
  let : ∀ g : M23, Fintype (MulAction.fixedBy X g) := fun _ ↦ Fintype.ofFinite _
  let : Fintype (MulAction.orbitRel.Quotient M23 X) := Fintype.ofFinite _
  have hcard : Fintype.card (MulAction.orbitRel.Quotient M23 X) = 1 := by
    exact Fintype.card_eq_one_iff_nonempty_unique.mpr
      ((MulAction.pretransitive_iff_unique_quotient_of_nonempty M23 X).mp
        (m23_pretransitive_embedding hk))
  rw [← one_mul (Fintype.card M23), ← hcard,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group M23 X]
  apply Finset.sum_congr rfl
  intro g _
  let Y := MulAction.fixedBy (Fin 23) g
  let : Fintype Y := Fintype.ofFinite _
  let : Fintype (Fin k ↪ Y) := Fintype.ofFinite _
  let e : MulAction.fixedBy X g ≃ (Fin k ↪ Y) :=
    { toFun := fun a ↦
        ⟨fun i ↦ ⟨a.val i, congrArg (fun e : X ↦ e i) a.2⟩,
          fun i j h ↦ a.val.injective (congrArg Subtype.val h)⟩
      invFun := fun a ↦
        ⟨a.trans (Function.Embedding.subtype _), Function.Embedding.ext fun i ↦ (a i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_eq_nat_card]
  rfl


private abbrev Deleted := Fin 22 → ℂ

private noncomputable def coordinates : (Fin 23 → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i : Fin 23, LinearMap.proj i

private noncomputable def extend : Deleted →ₗ[ℂ] (Fin 23 → ℂ) :=
  LinearMap.pi (Fin.cases (-∑ i : Fin 22, LinearMap.proj i) (fun i ↦ LinearMap.proj i))

private noncomputable def drop : (Fin 23 → ℂ) →ₗ[ℂ] Deleted :=
  LinearMap.funLeft ℂ ℂ Fin.succ

private noncomputable def permute (g : M23) : (Fin 23 → ℂ) →ₗ[ℂ] (Fin 23 → ℂ) :=
  LinearMap.funLeft ℂ ℂ g.val.symm

private theorem sum_extend (v : Deleted) : coordinates (extend v) = 0 := by
  rw [coordinates, LinearMap.sum_apply]
  change (∑ i : Fin 23, extend v i) = 0
  rw [Fin.sum_univ_succ]
  simp [extend]

private theorem sum_permute (g : M23) (v : Fin 23 → ℂ) :
    coordinates (permute g v) = coordinates v := by
  simp only [coordinates, LinearMap.sum_apply, LinearMap.proj_apply, permute,
    LinearMap.funLeft_apply]
  exact Equiv.sum_comp g.val.symm v

private theorem extend_drop (v : Fin 23 → ℂ) :
    extend (drop v) = v - coordinates v • Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [extend, drop, coordinates, Fin.sum_univ_succ]
  · simp [extend, drop]

private noncomputable def deletedRep : Representation ℂ M23 Deleted where
  toFun g := drop ∘ₗ permute g ∘ₗ extend
  map_one' := by
    ext v i
    rfl
  map_mul' g h := by
    have hsum v : coordinates (permute h (extend v)) = 0 := by
      rw [sum_permute, sum_extend]
    have hrestore v := extend_drop (permute h (extend v))
    simp only [hsum, zero_smul, sub_zero] at hrestore
    apply LinearMap.ext
    intro v
    change drop (permute (g * h) (extend v)) =
      drop (permute g (extend (drop (permute h (extend v)))))
    rw [hrestore]
    rfl

private theorem char_permute (g : M23) :
    LinearMap.trace ℂ (Fin 23 → ℂ) (permute g) = (fixed g : ℂ) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 23)), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    permute, LinearMap.funLeft_apply, Pi.single_apply]
  have hp (i : Fin 23) : g.val.symm i = i ↔ i ∈ MulAction.fixedBy (Fin 23) g := by
    change g.val.symm i = i ↔ g.val i = i
    rw [Equiv.symm_apply_eq, eq_comm]
  simp_rw [hp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let : Fintype (MulAction.fixedBy (Fin 23) g) := Fintype.ofFinite _
  rw [fixed, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem char_deleted (g : M23) :
    deletedRep.character g = (fixed g : ℂ) - 1 := by
  have he : extend ∘ₗ (drop ∘ₗ permute g) =
      permute g - coordinates.smulRight (Pi.single 0 1) := by
    ext v i
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smulRight_apply]
    rw [extend_drop, sum_permute]
  unfold Representation.character
  change LinearMap.trace ℂ Deleted ((drop ∘ₗ permute g) ∘ₗ extend) = _
  rw [LinearMap.trace_comp_comm', he, map_sub, char_permute, LinearMap.trace_smulRight]
  simp [coordinates]

private theorem fixed_poly₂ (g : M23) :
    ((fixed g : ℂ) - 1) ^ 2 =
      ((fixed g).descFactorial 2 : ℂ) - ((fixed g).descFactorial 1 : ℂ) + 1 := by
  have h : ∀ x : Fin 24, ((x.val : ℤ) - 1) ^ 2 =
      (x.val.descFactorial 2 : ℤ) - (x.val.descFactorial 1 : ℤ) + 1 := by decide
  exact_mod_cast h ⟨fixed g, Nat.lt_succ_of_le (fixed_le g)⟩

private theorem fixed_poly₄ (g : M23) :
    ((fixed g : ℂ) - 1) ^ 4 =
      ((fixed g).descFactorial 4 : ℂ) + 2 * ((fixed g).descFactorial 3 : ℂ) +
        ((fixed g).descFactorial 2 : ℂ) - ((fixed g).descFactorial 1 : ℂ) + 1 := by
  have h : ∀ x : Fin 24, ((x.val : ℤ) - 1) ^ 4 =
      (x.val.descFactorial 4 : ℤ) + 2 * (x.val.descFactorial 3 : ℤ) +
        (x.val.descFactorial 2 : ℤ) - (x.val.descFactorial 1 : ℤ) + 1 := by decide
  exact_mod_cast h ⟨fixed g, Nat.lt_succ_of_le (fixed_le g)⟩

private theorem sum_fixed_complex (k : ℕ) (hk : k ≤ 4) :
    ∑ g : M23, ((fixed g).descFactorial k : ℂ) = Fintype.card M23 := by
  exact_mod_cast sum_fixed_descFactorial k hk

private theorem moment₂ :
    ∑ g : M23, ((fixed g : ℂ) - 1) ^ 2 = (Nat.card M23 : ℂ) := by
  simp only [fixed_poly₂, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_fixed_complex 2 (by decide), sum_fixed_complex 1 (by decide), sub_self, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]

private theorem moment₄ :
    ∑ g : M23, ((fixed g : ℂ) - 1) ^ 4 = 4 * (Nat.card M23 : ℂ) := by
  simp only [fixed_poly₄, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_fixed_complex 4 (by decide), sum_fixed_complex 3 (by decide),
    sum_fixed_complex 2 (by decide), sum_fixed_complex 1 (by decide),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  ring

private theorem deleted_irreducible : deletedRep.IsIrreducible := by
  classical
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let R := MonoidAlgebra ℂ M23
  let T := deletedRep.asModule
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank deletedRep deletedRep
  simp only [char_deleted, fixed_inv, ← pow_two, moment₂, card_M23] at h
  norm_num at h
  have hfr : Module.finrank ℂ (Module.End R T) = 1 := by
    rw [← (Representation.IntertwiningMap.equivAlgEnd deletedRep).toLinearEquiv.finrank_eq]
    exact_mod_cast h.symm
  have hnt : Nontrivial T := deletedRep.asModuleEquiv.toEquiv.nontrivial
  have hR : NeZero (Nat.card M23 : ℂ) := ⟨by rw [card_M23]; norm_num⟩
  apply (isSimpleModule_iff R T).mpr
  refine ⟨fun S ↦ or_iff_not_imp_left.mpr fun hS ↦ ?_⟩
  obtain ⟨x, hx, hx₀⟩ := S.ne_bot_iff.mp hS
  obtain ⟨Q, hQ⟩ := MonoidAlgebra.Submodule.exists_isCompl S
  let p := S.subtype.comp (S.projectionOnto Q hQ)
  have hid : (LinearMap.id : Module.End R T) ≠ 0 := by
    intro he
    exact hx₀ (congrArg (fun f : Module.End R T ↦ f x) he)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' _ hid).mp hfr p
  have ha₁ : a = 1 := by
    apply smul_left_injective ℂ hx₀
    have he := congrArg (fun f : Module.End R T ↦ f x) ha
    change a • x = (S.projectionOnto Q hQ x).val at he
    simpa only [one_smul, Submodule.projectionOnto_apply_of_mem_left hQ hx] using he
  rw [ha₁, one_smul] at ha
  apply top_unique
  intro y _
  have he := congrArg (fun f : Module.End R T ↦ f y) ha
  change y = (S.projectionOnto Q hQ y).val at he
  exact he ▸ (S.projectionOnto Q hQ y).2

private theorem tensor_statistics :
    let σ := deletedRep.tprod deletedRep
    Module.finrank ℂ (σ.IntertwiningMap σ) = 4 ∧ Module.finrank ℂ σ.invariants = 1 := by
  dsimp only
  have hchar (g : M23) : (deletedRep.tprod deletedRep).character g =
      ((fixed g : ℂ) - 1) ^ 2 := by
    rw [Representation.char_tensor, Pi.mul_apply, char_deleted, pow_two]
  constructor
  · have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      (deletedRep.tprod deletedRep) (deletedRep.tprod deletedRep)
    have h4 (g : M23) :
        (deletedRep.tprod deletedRep).character g *
          (deletedRep.tprod deletedRep).character g⁻¹ = ((fixed g : ℂ) - 1) ^ 4 := by
      rw [hchar, hchar, fixed_inv]
      ring
    simp_rw [h4] at h
    rw [moment₄, card_M23] at h
    norm_num at h
    exact_mod_cast h.symm
  · have h := Representation.card_inv_mul_sum_char_eq_finrank (deletedRep.tprod deletedRep)
    simp_rw [hchar] at h
    rw [moment₂, card_M23] at h
    norm_num at h
    exact_mod_cast h.symm

section Components

variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [NeZero (Nat.card G : ℂ)]

private theorem simple_end_finrank {R T : Type} [Ring R] [Algebra ℂ R]
    [AddCommGroup T] [Module ℂ T] [Module R T] [IsScalarTower ℂ R T]
    [FiniteDimensional ℂ T] [IsSimpleModule R T] :
    Module.finrank ℂ (Module.End R T) = 1 := by
  let e := LinearEquiv.ofBijective (Algebra.linearMap ℂ (Module.End R T))
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ)
  rw [← e.finrank_eq, Module.finrank_self]

private theorem square_end_finrank {R T : Type} [Ring R] [Algebra ℂ R]
    [AddCommGroup T] [Module ℂ T] [Module R T] [IsScalarTower ℂ R T] [FiniteDimensional ℂ T]
    [IsSemisimpleModule R T] [Nontrivial T] (h : IsIsotypic R T) :
    ∃ n : ℕ, 0 < n ∧ Module.finrank ℂ (Module.End R T) = n ^ 2 := by
  classical
  have : Module.Finite R T := Module.Finite.of_restrictScalars_finite ℂ R T
  obtain ⟨n, hn, S, hs, ⟨e⟩⟩ := h.linearEquiv_fun
  have : IsSimpleModule R S := hs
  have : Module.Finite ℂ S := Module.Finite.of_injective (S.subtype.restrictScalars ℂ)
    S.subtype_injective
  have : Module.Finite ℂ (Module.End R S) :=
    Module.Finite.of_injective (LinearMap.restrictScalarsₗ ℂ R S S ℂ)
      (LinearMap.restrictScalars_injective ℂ)
  let cv : Module.End R (Fin n → S) ≃ₗ[ℂ] (Fin n → Fin n → Module.End R S) :=
    (LinearEquiv.linearMapPi ℂ).symm.trans
      (LinearEquiv.piCongrRight fun _ ↦
        (LinearMap.lsum R (fun _ : Fin n ↦ S) ℂ).symm)
  refine ⟨n, Nat.pos_of_ne_zero hn.out, ?_⟩
  rw [(e.conjAlgEquiv ℂ).toLinearEquiv.finrank_eq, cv.finrank_eq]
  simp [Module.finrank_pi_fintype, simple_end_finrank, pow_two]

private theorem four_components (σ : Representation ℂ G W)
    (hend : Module.finrank ℂ (σ.IntertwiningMap σ) = 4)
    (hI : Module.finrank ℂ σ.invariants = 1) :
    (isotypicComponents (MonoidAlgebra ℂ G) σ.asModule).ncard = 4 := by
  classical
  let R := MonoidAlgebra ℂ G
  let T := σ.asModule
  have : IsNoetherian R T := isNoetherian_of_tower ℂ inferInstance
  let I : Submodule R T := Subrepresentation.asSubmodule
    ⟨σ.invariants, fun g _ hv ↦ (hv g).symm ▸ hv⟩
  have hIdim : Module.finrank ℂ I = 1 := hI
  have : IsSimpleModule ℂ I := isSimpleModule_iff_finrank_eq_one.mpr hIdim
  have : IsSimpleModule R I := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr
      ⟨IsSimpleModule.nontrivial ℂ I, fun x hx y ↦ ?_⟩
    obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective ℂ hx y
    refine ⟨algebraMap ℂ R a, ?_⟩
    simpa only [LinearMap.toSpanSingleton_apply, algebraMap_smul] using ha
  have hIso : isotypicComponent R T I = I := by
    apply le_antisymm _ I.le_isotypicComponent
    apply sSup_le
    rintro S ⟨e⟩ x hx
    change ∀ g : G, σ g x = x
    intro g
    let u : R := MonoidAlgebra.of ℂ G g
    let v : S := ⟨x, hx⟩
    have hE : u • e v = e v := by
      apply Subtype.ext
      change (σ.asAlgebraHom u) (e v).val = (e v).val
      rw [Representation.asAlgebraHom_of]
      exact (e v).2 g
    have hS : u • v = v := e.injective ((e.map_smul u v).trans hE)
    have hv := congrArg Subtype.val hS
    change (σ.asAlgebraHom u) x = x at hv
    rwa [Representation.asAlgebraHom_of] at hv
  let C := isotypicComponents R T
  let : Fintype C := Fintype.ofFinite _
  let c₀ : C := ⟨I, I, inferInstance, hIso.symm⟩
  let d (c : C) := Module.finrank ℂ (Module.End R c.val)
  have h₀ : d c₀ = 1 := simple_end_finrank
  have hsum : ∑ c : C, d c = 4 := by
    have (c : C) : Module.Finite ℂ (Module.End R c.val) := by
      have : Module.Finite ℂ c.val :=
        Module.Finite.of_injective (c.val.subtype.restrictScalars ℂ) c.val.subtype_injective
      exact Module.Finite.of_injective (LinearMap.restrictScalarsₗ ℂ R c.val c.val ℂ)
        (LinearMap.restrictScalars_injective ℂ)
    have he := (IsSemisimpleModule.endAlgEquiv ℂ R T).toLinearEquiv.finrank_eq
    rw [Module.finrank_pi_fintype] at he
    change Module.finrank ℂ (Module.End R T) = ∑ c : C, d c at he
    rw [← he, ← (Representation.IntertwiningMap.equivAlgEnd σ).toLinearEquiv.finrank_eq]
    exact hend
  have hd (c : C) : d c = 1 := by
    by_cases hc : c = c₀
    · rw [hc, h₀]
    have : Module.Finite ℂ c.val :=
      Module.Finite.of_injective (c.val.subtype.restrictScalars ℂ) c.val.subtype_injective
    obtain ⟨n, hn, he⟩ := square_end_finrank
      (IsIsotypic.isotypicComponents c.2)
    change d c = n ^ 2 at he
    have hle : d c + d c₀ ≤ ∑ b : C, d b := by
      rw [← Finset.sum_pair hc]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
    rw [hsum, h₀, he] at hle
    have : n = 1 := by
      by_contra hne
      have hp := Nat.pow_le_pow_left (show 2 ≤ n by omega) 2
      omega
    rw [he, this, one_pow]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [hd] using hsum

end Components

end Helpers

/-- **Four isotypic components in a tensor square for a simple group of order 10200960.** There
exist a finite simple group $G$ of order $10200960$ and an irreducible complex representation
$\rho$ of $G$ on a vector space $V$ of dimension $22$ such that the tensor square $V \otimes V$,
regarded as a module over the group algebra $\mathbb{C}[G]$ through the diagonal action
$g \mapsto \rho(g) \otimes \rho(g)$, has exactly $4$ isotypic components.

Source: É. Mathieu, Sur les fonctions cinq fois transitives de 24 quantités, J. Math. Pures Appl.
(1873); ATLAS of Finite Groups, M₂₃ character table. Via leanprover/lean-eval@38361be, problem
`m23_irrep_tensor_square_decomp`. -/
public theorem m23_irrep_tensor_square_decomp :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G = 10200960 ∧
      IsSimpleGroup G ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ G V),
        Module.finrank ℂ V = 22 ∧
        ρ.IsIrreducible ∧
        (@isotypicComponents (MonoidAlgebra ℂ G) (V ⊗[ℂ] V) _ _
          (Module.compHom (V ⊗[ℂ] V)
            (Representation.asAlgebraHom (ρ.tprod ρ)).toRingHom)).ncard = 4
    := by
  classical
  refine ⟨MathieuGroup.M23, inferInstance, Fintype.ofFinite _, ?_, simple_M23, ?_⟩
  · rw [Fintype.card_eq_nat_card]
    exact card_M23
  · refine ⟨Deleted, inferInstance, inferInstance, deletedRep,
      Module.finrank_fin_fun ℂ, deleted_irreducible, ?_⟩
    have : NeZero (Nat.card MathieuGroup.M23 : ℂ) :=
      ⟨by rw [card_M23]; norm_num⟩
    exact four_components _ tensor_statistics.1 tensor_statistics.2

end RepresentationTheory

end MathlibExt.GroupTheory.M23TensorSquareWanted
