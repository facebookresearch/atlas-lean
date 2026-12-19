/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Data.Finset.Sort

/-! # Puncturing at erasures before Reed–Solomon decoding -/

public section

namespace Cslib.CodingTheory.ReedSolomon

open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}

/-- **Reed–Solomon decoding with erased positions.** For evaluation points $a_i$, dimension
parameter $k$ and a received word, retain the positions in $S$ and ignore all other values.
Apply the Berlekamp–Welch key-equation decoder to the retained evaluations, with error budget
$\lfloor (|S|-k)/2\rfloor$ (zero if $|S|<k$). Its output is an optional message polynomial.
The key equations are solved by choosing a solution when one exists.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §14.2, proof of Theorem 14.2.2, p. 292. -/
@[expose] noncomputable def decodeWithErasures (a : Fin n → F) (k : ℕ) (S : Finset (Fin n))
    (w : Fin n → F) : Option F[X] :=
  let keep := S.orderEmbOfFin rfl
  decode (KeySolver.ofChoice (a ∘ keep) k ((S.card - k) / 2)) (w ∘ keep)

/-- **Correction of mixed errors and erasures.** At distinct field points, a length-$n$
Reed–Solomon word encodes a polynomial $p$ of degree less than $k$, with $k\le n$. Let $s$
coordinates be erased and let $e$ of the retained evaluations disagree with $p$. If
$2e+s<n-k+1$, puncturing the erasures and solving the key equations recovers $p$. This
includes the errors-only and erasures-only cases and does not depend on the values stored at
erased coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §14.2, Theorems 14.2.1–14.2.2, p. 292, over finite fields; the statement over arbitrary fields is proved here. -/
theorem decodeWithErasures_eq_some {a : Fin n → F} (ha : Function.Injective a) {k : ℕ}
    (hk : k ≤ n) (S : Finset (Fin n)) (w : Fin n → F) (p : F[X]) (hp : p.degree < k)
    (h : 2 * (S.filter fun i ↦ w i ≠ encode a p i).card + (n - S.card) < n - k + 1) :
    decodeWithErasures a k S w = some p := by
  classical
  let e := S.orderEmbOfFin rfl
  have hS : S.card ≤ n := by simpa using S.card_le_univ
  have hdist : hammingDist (w ∘ e) (encode (a ∘ e) p) =
      (S.filter fun i ↦ w i ≠ encode a p i).card := by
    change (univ.filter fun j ↦ w (e j) ≠ encode a p (e j)).card = _
    rw [← Finset.card_map e.toEmbedding]
    congr 1
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨S.orderEmbOfFin_mem rfl j, hj⟩
    · rintro ⟨hi, hw⟩
      obtain ⟨j, hj⟩ := (show i ∈ Set.range e by simpa [e] using hi)
      exact ⟨j, hj ▸ hw, hj⟩
  apply (decode_eq_some_iff (ha.comp e.injective) (by omega) _).mpr
  exact ⟨hp, hdist ▸ (by omega)⟩

end Cslib.CodingTheory.ReedSolomon
