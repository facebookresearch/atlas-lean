/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.ComputerScience.HardAttentionClampedPositionWanted

/-- **Hard attention retrieves the input symbol at a clamped position.**
Let $\Sigma$ be a finite nonempty alphabet, with a fixed numbering by
$1,\ldots,|\Sigma|$, and let $e(s)$ be its rational one-hot vector. For positive
integers $n,b,j$, symbols $s_1,\ldots,s_n$, and rational numbers $u,v$, use
rational vectors with consecutive blocks of lengths $b,|\Sigma|,1,|\Sigma|,1,4$.
For $1\le i\le n$, let $k_i$ vanish outside its final block $(i,-1,0,0)$,
and let $v_i=(0,e(s_i),i,0,0,0)$, with zeros of the indicated block sizes.
For any query $q$ with final block $(1,j,u,v)$, put
$a_i=-|\langle q,k_i\rangle|$ and
$M=\{i\in\{1,\ldots,n\}\mid \forall r\in\{1,\ldots,n\},\ a_r\le a_i\}$.
Then hard attention, the arithmetic mean $|M|^{-1}\sum_{i\in M}v_i$, equals
$v_{\min(j,n)}$. Coordinates within each block and sequence indices are
represented from zero, with position $i+1$ corresponding to index $i$.

Source: Jorge Pérez, Pablo Barceló, and Javier Marinkovic,
“Attention is Turing Complete,” Journal of Machine Learning Research 22 (2021),
Section 4.2, Lemma 7, p. 15, and Appendix B, pp. 24–25;
https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf. -/
theorem_wanted hard_attention_retrieves_clamped_symbol
    (α : Type*) [Fintype α] [Nonempty α]
    (numbering : α ≃ Fin (Fintype.card α))
    (n b j : ℕ+) (s : Fin (n : ℕ) → α) (u v : ℚ) :
    let Coord := Fin (b : ℕ) ⊕ (Fin (Fintype.card α) ⊕
      (Fin 1 ⊕ (Fin (Fintype.card α) ⊕ (Fin 1 ⊕ Fin 4))))
    let e : α → Fin (Fintype.card α) → ℚ :=
      fun a t => if t = numbering a then 1 else 0
    let key : Fin (n : ℕ) → Coord → ℚ := fun i =>
      Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (Sum.elim 0
        (Sum.elim 0 ![((i.val + 1 : ℕ) : ℚ), -1, 0, 0]))))
    let value : Fin (n : ℕ) → Coord → ℚ := fun i =>
      Sum.elim 0 (Sum.elim (e (s i))
        (Sum.elim (fun _ => ((i.val + 1 : ℕ) : ℚ))
          (Sum.elim 0 (Sum.elim 0 0))))
    ∀ (q : Coord → ℚ)
      (_hquery : ∀ t : Fin 4,
        q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))) =
          ![1, ((j : ℕ) : ℚ), u, v] t),
    let score : Fin (n : ℕ) → ℚ := fun i => -|dotProduct q (key i)|
    let maximizers := Finset.univ.filter fun i => ∀ r, score r ≤ score i
    maximizers.expect value =
      value (Fin.ofNat (n : ℕ) (min ((j : ℕ) - 1) ((n : ℕ) - 1)))

end WantedExt.ComputerScience.HardAttentionClampedPositionWanted
