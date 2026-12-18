/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Data.List.OfFn

/-!
# Erasing entries from lists defined by finite tuples

Let `α` be a type and `n : ℕ`. For `v : Fin (n + 1) → α` and
`i : Fin (n + 1)`, deleting position `i.val` from `List.ofFn v` gives
`List.ofFn (i.removeNth v)`. For `w : Fin (n + 2) → α` and
`i,j : Fin (n + 1)` with `i ≤ j`, deleting positions `j.val + 1` and
then `i.val` from `List.ofFn w` agrees with first removing `i.castSucc`
from `w` and then `j` from the shortened tuple.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace List

variable {α : Type u}

/-- Let $\alpha$ be any type, $n\in\mathbb N$, $v:\{0,\ldots,n\}\to\alpha$ a finite tuple, and
$i\in\{0,\ldots,n\}$. Writing $L(v)=[v(0),\ldots,v(n)]$ and $\operatorname{remove}_i(v)$ for the
tuple with entry $i$ omitted, deleting list position $i$ gives
$\operatorname{erase}_i(L(v))=L(\operatorname{remove}_i(v))$, in the original order. -/
theorem eraseIdx_ofFn {n : ℕ} (v : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (List.ofFn v).eraseIdx i.val = List.ofFn (i.removeNth v) := by
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt (by simpa only [List.length_ofFn] using i.isLt)]
    simp only [List.length_ofFn, Nat.add_sub_cancel]
  · intro j _ hj₂
    rw [List.getElem_eraseIdx]
    simp only [List.getElem_ofFn, Fin.removeNth_apply]
    split_ifs with hj
    · rw [Fin.succAbove_of_castSucc_lt i ⟨j, by simpa using hj₂⟩
        (by change j < i.val; exact hj)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc i ⟨j, by simpa using hj₂⟩
        (by change i.val ≤ j; exact Nat.le_of_not_lt hj)]
      rfl

/-- Let `n : ℕ` and `α` be any type. For `v : Fin (n + 2) → α` and
`i,j : Fin (n + 1)` with `i ≤ j`, delete original position `j.val + 1` and
then position `i.val`. The resulting list is
`List.ofFn (j.removeNth (i.castSucc.removeNth v))`; the latter removes `i`
first and then the shifted higher position `j` from the shortened tuple. -/
theorem eraseIdx_eraseIdx_ofFn {n : ℕ} (v : Fin (n + 2) → α)
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    ((List.ofFn v).eraseIdx j.succ.val).eraseIdx i.val =
      List.ofFn (j.removeNth (i.castSucc.removeNth v)) := by
  rw [eraseIdx_ofFn v j.succ, eraseIdx_ofFn (j.succ.removeNth v) i]
  congr 1
  rw [Fin.removeNth_removeNth_eq_swap,
    Fin.predAbove_succ_of_le _ _ hij,
    Fin.succAbove_succ_of_le _ _ hij]

end List
