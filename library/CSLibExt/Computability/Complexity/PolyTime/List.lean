/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Polynomial-time maps on encoded lists: replacing an entry and listing tuples
-/
module

public import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices
import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.Sections

/-!
# Polynomial-time maps on encoded lists: replacing an entry and listing tuples

Two operations on lists over polynomial-time decodable types
(`Cslib.Complexity.PolyTimeKit.Decodable`): replacing the entry at a computed position (`listSet`),
and listing all tuples of a fixed length with entries from a list (`listTuples`), which are the
sections of the list repeated (`mem_sections_replicate`).
-/

public section

namespace MetaMathlibExt.ComplexityTheory.PolyTime

open Cslib.Complexity (isPolyTime_id isPolyTime_const)
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- **Replacing an entry is polynomial-time.** Let $\alpha$ and $\beta$ be polynomial-time decodable
types. If $l : \alpha \to \mathrm{List}\ \beta$, $i : \alpha \to \mathbb{N}$ and
$x : \alpha \to \beta$ are polynomial-time computable, then so is the map sending $a$ to the list
$l(a)$ with its entry at position $i(a)$ (counted from $0$) replaced by $x(a)$, and to $l(a)$ itself
when $i(a) \ge |l(a)|$. -/
theorem listSet [Decodable α] [Decodable β] {l : α → List β} {i : α → ℕ} {x : α → β}
    (hl : IsPolyTime l) (hi : IsPolyTime i) (hx : IsPolyTime x) :
    IsPolyTime fun a => (l a).set (i a) (x a) := by
  have h := polyIf (polyLtNat hi (polyListLength hl)) (polyListAppend (polyListTake hi hl)
    (polyCons hx (polyListDrop (polyAddNat hi (isPolyTime_const 1)) hl))) hl
  convert h using 2 with a
  simpa only [decide_eq_true_eq] using List.set_eq_take_append_cons_drop

/-- **Tuples as sections.** For a list $l$ and a natural number $k$, the sections of the list
$(l, \dots, l)$ of $k$ copies of $l$ are the lists of length $k$ all of whose entries are elements
of $l$. -/
theorem mem_sections_replicate {α : Type*} {l t : List α} {k : ℕ} :
    t ∈ (List.replicate k l).sections ↔ t.length = k ∧ ∀ a ∈ t, a ∈ l := by
  rw [List.mem_sections]
  induction k generalizing t with
  | zero => cases t <;> simp
  | succ k ih => cases t <;> simp [List.replicate_succ, ih, and_left_comm]

/-- **Listing tuples of a fixed length is polynomial-time.** Let $\alpha$ and $\beta$ be
polynomial-time decodable types and $k$ a fixed natural number. If
$l : \alpha \to \mathrm{List}\ \beta$ is polynomial-time computable, then so is the map sending $a$
to the list of the sections of $k$ copies of $l(a)$, that is, of the lists of length $k$ with
entries from $l(a)$. -/
theorem listTuples [Decodable α] [Decodable β] {l : α → List β} (hl : IsPolyTime l) (k : ℕ) :
    IsPolyTime fun a => (List.replicate k (l a)).sections := by
  induction k with
  | zero => exact isPolyTime_const [[]]
  | succ k ih =>
    have hcons : IsPolyTime fun p : List β × List β => p.1.map fun b => b :: p.2 :=
      polyListMap (c := Prod.snd) (l := Prod.fst) (g := fun q : List β × β => q.2 :: q.1)
        (polySnd isPolyTime_id) (polyFst isPolyTime_id)
        (polyCons (polySnd isPolyTime_id) (polyFst isPolyTime_id))
    exact (polyListMap (c := l) (g := fun p : List β × List β => p.1.map fun b => b :: p.2)
      hl ih hcons).comp PolyRaw.flatten.isPolyTime

end MetaMathlibExt.ComplexityTheory.PolyTime
