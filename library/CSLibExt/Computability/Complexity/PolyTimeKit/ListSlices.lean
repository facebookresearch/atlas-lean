/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.List
public import CSLibExt.Computability.Complexity.PolyTimeKit.Loop
import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# The polynomial-time kit: prepending, prefixes, suffixes, reversal and existential tests

Closure lemmas for `MetaMathlibExt.ComplexityTheory.IsPolyTime` of `::`, `List.take`,
`List.drop`, `List.reverse` and `List.any` (with a context, as in
`fun a => (l a).any fun b => g (c a, b)`), and of Boolean disjunction, together with the
encoding-length facts they need.

Prepending is a re-encoding of a pair. A prefix is `(List.range n).map` of `List.getD`; a suffix
drops one frame per step of a bounded loop (`Cslib.Complexity.PolyTimeKit.polyIterate`); the
reverse and the existential test are bounded left folds
(`Cslib.Complexity.PolyTimeKit.polyFoldl`) with `::` and with disjunction.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

/-- **Disjunction is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f, g : \alpha \to \mathrm{Bool}$ are polynomial-time computable, then so is
$a \mapsto f(a) \lor g(a)$. -/
theorem polyOr [Decodable α] {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a || g a := by
  convert polyIf hf (isPolyTime_const true) hg using 2 with a
  cases f a <;> rfl

/-- **Prepending is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If $f :
\alpha \to \beta$ and $g : \alpha \to \mathrm{List}\ \beta$ are polynomial-time computable, then so
is the map sending $a$ to the list with head $f(a)$ and tail $g(a)$. -/
theorem polyCons [Decodable α] {f : α → β} {g : α → List β} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun a => f a :: g a :=
  IsPolyTime.comp (g := fun p : β × List β => p.1 :: p.2) (polyProd hf hg)
    (polyEncoded isPolyTime_id fun _ => rfl)

-- The encoding of a list $(a_1, \dots, a_k)$ has length $\sum_i (2|e(a_i)| + 1)$.
private theorem length_bitEncode_list (l : List α) :
    (bitEncode l).length = (l.map fun a => 2 * (bitEncode a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [length_bitEncode_cons, ih, List.map_cons, List.sum_cons]

-- $|e(\mathrm{take}_j(l))| \le |e(l)|$.
private theorem length_bitEncode_take_le (l : List α) (j : ℕ) :
    (bitEncode (l.take j)).length ≤ (bitEncode l).length :=
  length_bitEncode_sublist (List.take_sublist j l)

private theorem length_bitEncode_reverse (l : List β) :
    (bitEncode l.reverse).length = (bitEncode l).length := by
  rw [length_bitEncode_list, length_bitEncode_list, List.map_reverse, List.sum_reverse]

private theorem take_eq_range_map {X : Type} (l : List X) (n : ℕ) (d : X) :
    l.take n = (List.range (min n l.length)).map fun i => l.getD i d := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.length_take] at h1
    simp [List.getElem?_eq_getElem (show i < l.length by omega)]

private theorem foldl_or_any {X : Type} (f : X → Bool) (l : List X) (acc : Bool) :
    l.foldl (fun acc b => acc || f b) acc = (acc || l.any f) := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih => simp [ih, Bool.or_assoc]

private theorem foldl_cons_reverse {X : Type} (l acc : List X) :
    l.foldl (fun acc b => b :: acc) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih => simp [ih]

private theorem iterate_tail {X : Type} (j : ℕ) (l : List X) :
    (fun s : List X => s.tail)^[j] l = l.drop j := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    cases l <;> simp

private theorem drop_min_length {X : Type} (l : List X) (n : ℕ) :
    l.drop (min n l.length) = l.drop n := by
  rcases le_total n l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]

/-! ### Folds: tests, counts and sums -/

/-- **Testing some element of a list is polynomial-time.** Let $\alpha$, $\beta$ and $\gamma$ be
polynomial-time decodable types. If $c : \alpha \to \gamma$, $l : \alpha \to \mathrm{List}\ \beta$
and $g : \gamma \times \beta \to \mathrm{Bool}$ are polynomial-time computable, then so is the
test whether $g(c(a), b)$ holds for some element $b$ of $l(a)$. -/
theorem polyListAny [Decodable α] [Decodable β] [Decodable γ] {c : α → γ} {l : α → List β}
    {g : γ × β → Bool} (hc : IsPolyTime c) (hl : IsPolyTime l) (hg : IsPolyTime g) :
    IsPolyTime fun a => (l a).any fun b => g (c a, b) := by
  have hf : IsPolyTime fun t : γ × Bool × β => t.2.1 || g (t.1, t.2.2) :=
    polyOr (polyFst (polySnd isPolyTime_id))
      (IsPolyTime.comp (polyProd (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id))) hg)
  have h := polyFoldl (c := c) (l := l) (init := fun _ => false)
    (f := fun t : γ × Bool × β => t.2.1 || g (t.1, t.2.2)) hc hl (isPolyTime_const false) hf 1
    (fun a j _ => by simp)
  convert h using 2 with a
  exact ((foldl_or_any (fun b => g (c a, b)) (l a) false).trans (Bool.false_or _)).symm

/-! ### Reversal, prefixes, suffixes and updates -/

/-- **Reversal is polynomial-time.** Let $\alpha$ and $\beta$ be polynomial-time decodable types.
If $l : \alpha \to \mathrm{List}\ \beta$ is polynomial-time computable, then so is the map sending
$a$ to the reverse of $l(a)$. -/
theorem polyListReverse [Decodable α] [Decodable β] {l : α → List β} (hl : IsPolyTime l) :
    IsPolyTime fun a => (l a).reverse := by
  obtain ⟨q, hq⟩ := polyLengthBound hl
  have hf : IsPolyTime fun t : Bool × List β × β => t.2.2 :: t.2.1 :=
    polyCons (polySnd (polySnd isPolyTime_id)) (polyFst (polySnd isPolyTime_id))
  have h := polyFoldl (c := fun _ => false) (l := l) (init := fun _ => ([] : List β))
    (f := fun t : Bool × List β × β => t.2.2 :: t.2.1) (isPolyTime_const false) hl
    (isPolyTime_const []) hf q (fun a j _ => by
      change (bitEncode (((l a).take j).foldl (fun acc b => b :: acc) [])).length ≤ _
      rw [foldl_cons_reverse, List.append_nil, length_bitEncode_reverse]
      exact (length_bitEncode_take_le _ _).trans (hq a))
  convert h using 2 with a
  exact ((foldl_cons_reverse (l a) []).trans (List.append_nil _)).symm

/-- **Prefixes are polynomial-time.** Let $\alpha$ and $\beta$ be polynomial-time decodable types.
If $n : \alpha \to \mathbb{N}$ and $l : \alpha \to \mathrm{List}\ \beta$ are polynomial-time
computable, then so is the map sending $a$ to the list of the first $n(a)$ elements of $l(a)$ (all
of $l(a)$ when $n(a) \ge |l(a)|$). -/
theorem polyListTake [Decodable α] [Decodable β] {n : α → ℕ} {l : α → List β}
    (hn : IsPolyTime n) (hl : IsPolyTime l) : IsPolyTime fun a => (l a).take (n a) := by
  obtain ⟨d⟩ := Decodable.nonempty (α := β)
  obtain ⟨q, hq⟩ := polyLengthBound hl
  have h := polyListRangeMap (n := fun a => min (n a) (l a).length) (c := l)
    (g := fun t : List β × ℕ => t.1.getD t.2 d) (polyMinNat hn (polyListLength hl)) hl
    (polyListGetD (polyFst isPolyTime_id) (polySnd isPolyTime_id) (isPolyTime_const d)) q
    (fun a => (min_le_right _ _).trans ((length_le_length_bitEncode _).trans (hq a)))
  convert h using 2 with a
  exact take_eq_range_map (l a) (n a) d

/-- **Suffixes are polynomial-time.** Let $\alpha$ and $\beta$ be polynomial-time decodable types.
If $n : \alpha \to \mathbb{N}$ and $l : \alpha \to \mathrm{List}\ \beta$ are polynomial-time
computable, then so is the map sending $a$ to the list obtained from $l(a)$ by dropping its first
$n(a)$ elements (the empty list when $n(a) \ge |l(a)|$). -/
theorem polyListDrop [Decodable α] [Decodable β] {n : α → ℕ} {l : α → List β}
    (hn : IsPolyTime n) (hl : IsPolyTime l) : IsPolyTime fun a => (l a).drop (n a) := by
  obtain ⟨q, hq⟩ := polyLengthBound hl
  have h := polyIterate (ctx := fun _ : α => false) (init := l)
    (k := fun a => min (n a) (l a).length) (step := fun t : Bool × List β => t.2.tail)
    (isPolyTime_const false) hl (polyMinNat hn (polyListLength hl))
    (polyListTail (polySnd isPolyTime_id))
    q (fun a => (min_le_right _ _).trans ((length_le_length_bitEncode _).trans (hq a))) q
    (fun a j _ => by
      change (bitEncode ((fun s : List β => s.tail)^[j] (l a))).length ≤ _
      rw [iterate_tail]
      exact (length_bitEncode_drop_le _ _).trans (hq a))
  convert h using 2 with a
  change (l a).drop (n a) = (fun s : List β => s.tail)^[min (n a) (l a).length] (l a)
  rw [iterate_tail, drop_min_length]

end Cslib.Complexity.PolyTimeKit
