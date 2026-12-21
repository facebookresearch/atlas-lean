/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.CardEmbedding

namespace InformationTheory

/-- **Zero-error codes on an even polygon.** A channel has $2m$ cyclically ordered symbols,
$m\ge1$. Each input may produce itself or its successor, and no other output. For $n$ uses
without feedback, a code for $M$ messages can decode every possible output correctly exactly
when $M\le m^n$. Thus grouping consecutive vertices into pairs does not lose any zero-error
rate: a block carries up to $m^n$ distinguishable messages, or $\log_2 m$ bits per use for
positive block lengths. The statement depends on the possible outputs, not their probabilities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §23.3.1, Remark 23.2(3), pp. 451–452, for the even-polygon capacity.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem even_polygon_zero_error {m : ℕ} (hm : 0 < m) (n M : ℕ) :
    let next := fun a : Fin m × Bool => if a.2 then (finRotate m a.1,false) else (a.1,true)
    let possible := fun (x y : Fin n → Fin m × Bool) => ∀ i, y i = x i ∨ y i = next (x i)
    (∃ (enc : Fin M → Fin n → Fin m × Bool) (dec : (Fin n → Fin m × Bool) → Option (Fin M)),
      ∀ j y, possible (enc j) y → dec y = some j) ↔ M ≤ m^n := by
  classical
  intro next possible
  have inhab : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  constructor
  · rintro ⟨enc,dec,h⟩
    let f := fun j i => (enc j i).1
    have readback (j) : dec (fun i => (f j i,true)) = some j := by
      apply h; intro i; cases e : enc j i with
      | mk a b => cases b <;> simp [f,e,next]
    have inj : Function.Injective f := by
      intro a b e; apply Option.some.inj; rw [← readback a,← readback b,e]
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj
  · intro bound
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin M) (β := Fin n → Fin m)
      (by simpa [Fintype.card_fun] using bound)
    let enc := fun j i => (e j i,false)
    let dec := fun y : Fin n → Fin m × Bool =>
      if h : ∃ j, e j = fun i => (y i).1 then some h.choose else none
    refine ⟨enc,dec,?_⟩; intro j y hy
    have eq : e j = fun i => (y i).1 := by
      funext i; rcases hy i with h | h <;> simp [h,enc,next]
    have ok : ∃ k, e k = fun i => (y i).1 := ⟨j,eq⟩
    exact (dite_eq_left ok).trans (congrArg some (e.injective (ok.choose_spec.trans eq.symm)))

end InformationTheory
