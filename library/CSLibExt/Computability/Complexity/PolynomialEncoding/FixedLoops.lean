/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# Raw polynomial-time maps: fixed loops and finite tables

Closure properties of raw polynomial-time maps (`Cslib.Complexity.PolynomialEncoding.PolyRaw`) for
programs with a fixed part: a loop over a fixed list (`PolyRaw.flatMap_fixed`) and a table with
finitely many nonzero entries (`PolyRaw.of_forall_ge_eq_zero`).

Source: derived here.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.PolyRaw

open MetaMathlibExt BitstringEncoding

set_option autoImplicit false

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- **A loop over a fixed list is raw polynomial-time.** Let $L$ be a fixed list and, for every
$i \in L$, let $a \mapsto f(a, i)$ be a raw polynomial-time map to lists. Then the map sending $a$
to the concatenation of the lists $f(a, i)$ over $i \in L$ is raw polynomial-time. Nothing is
required of the dependence on $i$.

Source: derived here. -/
theorem flatMap_fixed {ι : Type} (L : List ι) {f : α → ι → List β}
    (hf : ∀ i ∈ L, PolyRaw fun a => f a i) : PolyRaw fun a => L.flatMap (f a) := by
  induction L with
  | nil => exact nil
  | cons i L ih =>
    exact append (hf i List.mem_cons_self) (ih fun j hj => hf j (List.mem_cons_of_mem i hj))

-- The same for a map over a fixed list.
theorem map_fixed {ι : Type} (L : List ι) {f : α → ι → β}
    (hf : ∀ i ∈ L, PolyRaw fun a => f a i) : PolyRaw fun a => L.map (f a) := by
  induction L with
  | nil => exact nil
  | cons i L ih =>
    exact cons (hf i List.mem_cons_self) (ih fun j hj => hf j (List.mem_cons_of_mem i hj))

-- Case distinction by a decidable property with a raw polynomial-time test.
theorem ifProp {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : PolyRaw fun a => decide (P a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if P a then f a else g a :=
  (ite hP hf hg).congr fun a => by simp only [decide_eq_true_eq]

/-- **A finite table is raw polynomial-time.** If $h : \mathbb{N} \to \mathbb{N}$ vanishes from
some $n$ on, then $h$ is raw polynomial-time.

Source: derived here. -/
theorem of_forall_ge_eq_zero (n : ℕ) : ∀ h : ℕ → ℕ, (∀ j, n ≤ j → h j = 0) → PolyRaw h := by
  induction n with
  | zero => exact fun h hh => (const 0).congr fun j => (hh j (Nat.zero_le j)).symm
  | succ n ih =>
    intro h hh
    refine (ifProp (P := fun j => j = n) (comp (pair PolyRaw.id (const n)) natEq) (const (h n))
      (ih (fun j => if j = n then 0 else h j) fun j hj => ?_)).congr fun j => ?_
    · split_ifs with hjn
      · rfl
      · exact hh j (by omega)
    · by_cases hjn : j = n <;> simp [hjn]

-- A function of the first component, as a function of a pair.
theorem comp_fst {f : α → β} {γ : Type} [BitstringEncoding γ] (hf : PolyRaw f) :
    PolyRaw fun p : α × γ => f p.1 :=
  comp (f := Prod.fst) fst hf

end Cslib.Complexity.PolynomialEncoding.PolyRaw
