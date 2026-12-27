/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Characters
public import Mathlib.Computability.Partrec

/-!
# A bounded rank test with simultaneous binary coordinates

To test rank `r`, label each generator by a vector of `2 ^ r` bits. Each coordinate gives
a character by summing that bit over the letters of a word. The test asks whether every
two coordinates differ on some supported variable. Shortening preserves all coordinates
simultaneously.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

/-- Length cutoff at rank `r` for a list of length `n`. The alphabet consists of all bit
vectors with `2 ^ r` coordinates. -/
def cutoff (n r : ℕ) := equationLimit n (2 ^ (2 ^ r))

/-- Parity in column `j`, counting either sign of a letter and padding missing bits by false. -/
def parity (j : ℕ) (u : Word (List Bool)) :=
  u.foldr (fun a b => a.1.getD j false ^^ b) false

/-- The `2 ^ r` columns are distinguished by their parities at indices occurring in `w`. -/
def DistinctColumns (w : Word ℕ) (y : ℕ → Word (List Bool)) (r : ℕ) :=
  ∀ a b : Fin (2 ^ r), (∀ i d, (i, d) ∈ w → parity a.val (y i) = parity b.val (y i)) → a = b

private def bit (a : Bool) : Binary := Multiplicative.ofAdd (if a then 1 else 0)

private lemma bit_inj : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> decide

private lemma bit_mul (a b : Bool) : bit (a ^^ b) = bit a * bit b := by
  cases a <;> cases b <;> decide

private lemma eval_parity (j : ℕ) (u : Word (List Bool)) :
    FreeGroup.lift (fun l : List Bool => bit (l.getD j false)) (FreeGroup.mk u) =
      bit (parity j u) := by
  rw [FreeGroup.lift_mk]
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, ih]
    change _ = bit (a.1.getD j false ^^ parity j u)
    have inv_binary : ∀ b : Binary, b⁻¹ = b := by decide
    rw [bit_mul, inv_binary]
    cases a.2 <;> rfl

private lemma eval_map {A B : Type} (f : A → B) (g : B → Binary) (u : FreeGroup A) :
    FreeGroup.lift g (FreeGroup.map f u) = FreeGroup.lift (g ∘ f) u := by
  exact FreeGroup.lift_unique ((FreeGroup.lift g).comp (FreeGroup.map f)) (by
    intro a
    simp [FreeGroup.map_eq_lift])

/-- Any solution by bit-vector words with distinct columns gives an attained rank at
least `r`. This implication needs no length or bit-width hypothesis. -/
theorem columns_sound {w : Word ℕ} {y : ℕ → Word (List Bool)} {r : ℕ}
    (h : FreeGroup.lift (fun i => FreeGroup.mk (y i)) (FreeGroup.mk w) = 1)
    (hc : DistinctColumns w y r) : ∃ s ∈ ranks w, r ≤ s := by
  let f := Encodable.encode (α := List Bool)
  have inj : Function.Injective f := Encodable.encode_injective
  let g (a : Fin (2 ^ r)) (u : List Bool) := bit (u.getD a.val false)
  let c (a) := FreeGroup.lift (Function.extend f (g a) (fun _ => 1))
  let x := FreeGroup.map f ∘ fun i => FreeGroup.mk (y i)
  have he (a i) : c a (x i) = bit (parity a.val (y i)) := by
    unfold c x
    rw [Function.comp_apply, eval_map]
    simpa only [Function.comp_def, inj.extend_apply, g] using eval_parity a.val (y i)
  apply separates_rank (x := x) _ c
  · intro a b hab
    apply hc
    intro i d hm
    apply bit_inj
    rw [← he, ← he, hab i d hm]
  · unfold x
    rw [map_value, h, map_one]

private abbrev VectorBits (r : ℕ) := Fin (2 ^ r) → ZMod 2

private def bits {r : ℕ} (a : VectorBits r) := List.ofFn fun j => decide (a j = 1)

private lemma coordinate {r : ℕ} (a : VectorBits r) (j : Fin (2 ^ r)) :
    bit ((bits a).getD j.val false) = Multiplicative.ofAdd (a j) := by
  have aux : ∀ b : ZMod 2, bit (decide (b = 1)) = Multiplicative.ofAdd b := by decide
  simp [List.getD_eq_getElem?_getD, bits, j.isLt, aux]

private lemma eval_column {r : ℕ} (j : Fin (2 ^ r)) (u : Word (VectorBits r)) :
    bit (parity j.val (rename bits u)) = Multiplicative.ofAdd (weight id u j) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change bit ((bits a.1).getD j.val false ^^ parity j.val (rename bits u)) = _
    rw [bit_mul, coordinate, ih]
    simp only [weight, List.map_cons, List.sum_cons, Pi.add_apply]
    rfl

private lemma eval_weight {r : ℕ} (j : Fin (2 ^ r)) (u : FreeGroup (VectorBits r)) :
    Multiplicative.ofAdd (weight id u.toWord j) =
      FreeGroup.lift (fun a : VectorBits r => Multiplicative.ofAdd (a j)) u := by
  rw [← eval_column, ← eval_parity]
  change FreeGroup.lift _ (FreeGroup.map bits (FreeGroup.mk u.toWord)) = _
  rw [FreeGroup.mk_toWord, eval_map]
  congr 2
  exact funext (fun a => coordinate a j)

/-- At every attained rank `r`, there is a solution by bounded words on bit vectors of
width `2 ^ r` whose columns are distinguished on the input indices. -/
theorem columns_complete {w : Word ℕ} {r : ℕ} (hr : r ∈ ranks w) :
    ∃ y : ℕ → Word (List Bool), FreeGroup.lift (fun i => FreeGroup.mk (y i)) (FreeGroup.mk w) = 1 ∧
      DistinctColumns w y r ∧ (∀ i, (y i).length ≤ cutoff w.length r) ∧
      ∀ i, ∀ a ∈ y i, a.1.length = 2 ^ r := by
  obtain ⟨_, x, hx, hsep⟩ := rank_separates hr
  have hc : Fintype.card (Fin r → Binary) = 2 ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Binary = 2 by decide]
  let enum := (Fintype.equivFinOfCardEq hc).symm
  let f (i : Fin r) : VectorBits r := fun j => (enum j i).toAdd
  let z := FreeGroup.map f ∘ x
  have sol : FreeGroup.lift z (FreeGroup.mk w) = 1 := by
    unfold z
    rw [map_value, hx, map_one]
  have two (a : VectorBits r) : 2 • a = 0 := by
    funext j
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  obtain ⟨u, hu, len, wt⟩ := shorten_equation two w z sol
  refine ⟨rename bits ∘ u, ?_, ?_, ?_, ?_⟩
  · change FreeGroup.lift (FreeGroup.map bits ∘ fun i => FreeGroup.mk (u i)) _ = _
    rw [map_value, hu, map_one]
  · have he (j : Fin (2 ^ r)) (i d) (h : (i, d) ∈ w) :
        bit (parity j.val (rename bits (u i))) = FreeGroup.lift (enum j) (x i) := by
      rw [eval_column, wt i d h, eval_weight]
      unfold z
      rw [Function.comp_apply, eval_map]
      rfl
    intro a b hab
    apply enum.injective
    apply hsep
    intro i d h
    rw [← he a i d h, ← he b i d h]
    exact congrArg bit (hab i d h)
  · simpa [cutoff, rename, VectorBits, Fintype.card_fun, ZMod.card] using len
  · intro i a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact List.length_ofFn

end MathlibExt.GroupTheory.WordCompression
