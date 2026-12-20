/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# From agreement on additive-folded blocks to a polynomial identity

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, second part labeled (e), p. 369; The exercise asks why sufficient block
agreement forces the interpolating residual to vanish for additive folding over a prime field.
Here a check on received symbols, a degree bound and a count of distinct ordinary roots give the
implication, conditional on the checks passing. -/

namespace Cslib.CodingTheory.AdditiveFoldedAgreement

open Polynomial Finset

variable {F : Type*} [Field F] {s m N : ℕ}

/-- **Weighted difference iterates.** Over a field $F$, the order-zero iterate is the polynomial
$f$ itself. Each next iterate applies $L:g↦X(g(X+1)-g(X))$ to its predecessor.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5(a) and second part labeled (e), pp. 368–369; the exercise defines L over
the prime field by shifting the input by one, subtracting the original polynomial and
multiplying by X. Here its iterates are defined recursively over any field, starting at order
zero. -/
@[expose] public noncomputable def iterate (f : F[X]) : ℕ → F[X]
  | 0 => f
  | i + 1 => X * (taylor 1 (iterate f i) - iterate f i)

private lemma step_eval (f : F[X]) (i : ℕ) (x : F) :
    (iterate f (i + 1)).eval x = x * ((iterate f i).eval (x + 1) - (iterate f i).eval x) := by
  rw [iterate, eval_mul, eval_X, eval_sub, taylor_eval]

private lemma degree_iterate (f : F[X]) (i : ℕ) : (iterate f i).natDegree ≤ f.natDegree := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    let g := iterate f i
    change (X * (taylor 1 g - g)).natDegree ≤ _
    by_cases hz : taylor 1 g - g = 0
    · simp [hz]
    have hg : g ≠ 0 := fun h ↦ hz (by simp [h])
    have h := degree_sub_lt_left (degree_taylor g 1) ((taylor_eq_zero 1 g).not.mpr hg)
      (leadingCoeff_taylor 1 g)
    rw [degree_taylor] at h
    rw [natDegree_X_mul hz]
    exact (natDegree_lt_natDegree hz h).trans_le ih

/-- **Linear root-equation residual.** For polynomial coefficients $A_j$ indexed by $j<s$
over a field and a candidate polynomial $f$, put $R=\sum_j A_jL^j(f)$, with the scaled
forward difference $L(g)=X(g(X+1)-g(X))$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, second part labeled (e), p. 369; The exercise substitutes successive
weighted differences of a prime-field message into its linear interpolant. Here the resulting
polynomial is defined over any field as the sum of the coefficient polynomials times the
corresponding iterates. -/
@[expose] public noncomputable def residual (A : Fin s → F[X]) (f : F[X]) : F[X] :=
  ∑ j, A j * iterate f j.val

/-- **Weighted differences of received values.** For a field point $a$ and a sequence $w$
indexed from zero, row zero is $w$ and each next row at offset $h$ is $a+h$ times the next
entry minus the current entry of the preceding row, with the difference taken before scaling.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5(a) and second part labeled (e), pp. 368–369; the exercise relates a block
of consecutive prime-field values to the iterates at its start. Here those differences are
defined directly on a sequence by multiplying each adjacent difference at offset h by a+h. -/
@[expose] public def table (a : F) (w : ℕ → F) : ℕ → ℕ → F
  | 0, h => w h
  | j + 1, h => (a + h) * (table a w j (h + 1) - table a w j h)

private lemma window {a : F} {v w : ℕ → F} (i h : ℕ)
    (he : ∀ u, h ≤ u → u ≤ h + i → v u = w u) : table a v i h = table a w i h := by
  induction i generalizing h with
  | zero => exact he h le_rfl (by omega)
  | succ i ih =>
    simp only [table]
    rw [ih (h+1) (fun u hu hu' ↦ he u (by omega) (by omega)),
      ih h (fun u hu hu' ↦ he u hu (by omega))]

private lemma table_eval (a : F) (f : F[X]) (i h : ℕ) :
    table a (fun u : ℕ ↦ f.eval (a + u)) i h = (iterate f i).eval (a + h) := by
  induction i generalizing h with
  | zero => rfl
  | succ i ih => simp only [table, ih, step_eval, Nat.cast_add, Nat.cast_one, add_assoc]

/-- **Local residual check on one received block.** Fix polynomial coefficients $A_j$, $j<s$,
over a field and $m$ symbols $w_h$ at $a+h$, $0≤h<m$. At offset $h$, sum $A_j(a+h)$ times
the order-$j$ difference of the received data at $h$. Take the order-$i$ difference of this
sum at offset zero. The sequence is padded with zeros; for $s≥1$ and $i+s≤m$ no padding
is read. The check uses only the received symbols, not a candidate message polynomial.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, second part labeled (e), p. 369; The exercise asks for agreement to imply
the root equation, using an interpolant for the received blocks. Here a local check is computed
from raw block symbols by nested weighted differences, with explicit zero padding that is not
used when i+s≤m and s≥1. -/
@[expose] public noncomputable def check (A : Fin s → F[X]) (a : F) (w : Fin m → F) (i : ℕ) : F :=
  let v (u : ℕ) := if hu : u < m then w ⟨u, hu⟩ else 0
  table a (fun h ↦ ∑ j, (A j).eval (a + h) * table a v j.val h) i 0

/-- **Agreement transfers a received check to the residual.** For any field, let a width-$m$
block at $a$ agree with $f$ on all consecutive positions $a+h$, $h<m$. With $s$ polynomial
coefficients $A_j$, its local check at any order $i$ with $i+s≤m$ equals $L^i(R)(a)$,
where $R=\sum_j A_jL^j(f)$ and $L(g)=X(g(X+1)-g(X))$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, second part labeled (e), p. 369; The exercise asks for the residual
identity from agreement in the prime-field code. Here equality on a full width-m block implies
that its received check of order i equals the corresponding residual iterate at the start, for
i+s≤m. -/
public theorem check_eq (A : Fin s → F[X]) (a : F) (w : Fin m → F) (f : F[X])
    (ha : ∀ h : Fin m, w h = f.eval (a + h.val)) {i : ℕ} (hi : i + s ≤ m) :
    check A a w i = (iterate (residual A f) i).eval a := by
  have h := table_eval a (residual A f) i 0
  rw [Nat.cast_zero, add_zero] at h
  refine Eq.trans (window i 0 ?_) h
  intro u _ hu
  simp only [residual, eval_finsetSum, eval_mul]
  apply sum_congr rfl
  intro j _
  apply congrArg ((A j).eval (a + u) * ·)
  refine Eq.trans (window j.val u ?_) (table_eval a f j.val u)
  intro v _ hv
  have hv' : v < m := by have := j.isLt; omega
  simpa only [dite_eq_left hv'] using ha ⟨v, hv'⟩

/-- **Vanishing jets force consecutive ordinary roots.** Let $R$ be a polynomial over a
field, $a$ a block start, and $κ$ a natural number. Suppose $L^i(R)(a)=0$ for $0≤i<κ$ and
$a+h$ is nonzero whenever $h+1<κ$, where $L(g)=X(g(X+1)-g(X))$. Then $R(a+h)=0$ for
every $h<κ$. The last point need not be nonzero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, second part labeled (e), p. 369; The exercise hints at controlling the
weight of an iterated residual word. Here vanishing of κ iterates at a forces κ consecutive
ordinary roots over any field if all but the last point are nonzero; no root multiplicities are
asserted. -/
public theorem roots_of_jet (R : F[X]) (a : F) (κ : ℕ)
    (hn : ∀ h : ℕ, h + 1 < κ → a + h ≠ 0)
    (hz : ∀ i < κ, (iterate R i).eval a = 0) : ∀ h < κ, R.eval (a + (h : ℕ)) = 0 := by
  induction κ generalizing a with
  | zero => omega
  | succ κ ih =>
    intro h hh
    cases h with
    | zero => simpa only [iterate, Nat.cast_zero, add_zero] using hz 0 (Nat.zero_lt_succ _)
    | succ h =>
      have h' := ih (a+1) (fun j hj ↦ by
        have h₁ := hn (j+1) (by omega)
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : F)] using h₁)
        (fun i hi ↦ by
          have h₁ := hz (i+1) (by omega)
          rw [step_eval, hz i (by omega), sub_zero] at h₁
          exact (mul_eq_zero.mp h₁).resolve_left (by simpa using hn 0 (by omega))) h (by omega)
      simpa only [Nat.cast_succ, add_assoc, add_comm (1 : F)] using h'

/-- **Agreement forces the additive-folded residual to be zero.** Over a field fix $N$ blocks
of width $m$ starting at $a_b$, $s≤m$, and set $κ=m-s+1$ (so $m-s≥0$). Take $s$
coefficient polynomials of degree at most $D$, a message $f$ of degree below $k$ with $k>0$,
and arbitrary received symbols. Suppose all orders $i<κ$ of the received local check vanish in
each block. On a set $I$ of blocks, suppose every received symbol agrees with $f$. Among those
blocks the points $a_b+h$ for $h<κ$ must be distinct across all pairs $(b,h)$, and nonzero for
$h+1<κ$. If $D+k-1<|I|κ$, then $R=\sum_{j<s} A_j L^j(f)$ is the zero polynomial. This
implication assumes the local checks, not that an interpolant has been constructed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, second part labeled (e), p. 369; The exercise asks for a zero residual at
its stated block-agreement threshold over the prime field. Here passing local checks and
|I|κ>D+k−1 suffice over any field when the agreeing prefixes have distinct points and nonzero
intermediate multipliers, with κ=m−s+1. -/
public theorem residual_zero_of_agreement {k D : ℕ} (hsm : s ≤ m) (hk : 0 < k)
    (A : Fin s → F[X]) (hD : ∀ j, (A j).natDegree ≤ D) (f : F[X]) (hf : f.degree < k)
    (a : Fin N → F) (w : Fin N → Fin m → F) (I : Finset (Fin N)) :
    let κ := m - s + 1
    (∀ b, ∀ i < κ, check A (a b) (w b) i = 0) →
    (∀ b ∈ I, ∀ j : Fin m, w b j = f.eval (a b + j.val)) →
    (∀ b ∈ I, ∀ h : ℕ, h + 1 < κ → a b + h ≠ 0) →
    Set.InjOn (fun z : Fin N × Fin κ ↦ a z.1 + z.2.val) (I ×ˢ (univ : Finset (Fin κ)) : Finset _) →
    D + k - 1 < I.card * κ → residual A f = 0 := by
  classical
  intro κ hc ha hn hinj hcount
  let R := residual A f
  have hjet (b) (hb : b ∈ I) (i : ℕ) (hi : i < κ) : (iterate R i).eval (a b) = 0 := by
    rw [← check_eq A _ _ f (ha b hb) (by dsimp [κ] at hi; omega)]
    exact hc b i hi
  have hroot (b) (hb : b ∈ I) (h : Fin κ) : R.IsRoot (a b + h.val) :=
    roots_of_jet R (a b) κ (hn b hb) (hjet b hb) h.val h.isLt
  have hfk : f.natDegree < k := by
    by_cases h : f = 0
    · simpa only [h, natDegree_zero] using hk
    · exact (natDegree_lt_iff_degree_lt h).mpr hf
  have hdeg : R.natDegree ≤ D + k - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    have h := degree_iterate f j.val
    have := hD j
    omega
  by_contra hne
  have hle : (I ×ˢ (univ : Finset (Fin κ))).card ≤ R.roots.toFinset.card :=
    card_le_card_of_injOn _ (fun z hz ↦ Multiset.mem_toFinset.mpr
      ((mem_roots hne).mpr (hroot z.1 (mem_product.mp hz).1 z.2))) hinj
  rw [card_product, card_univ, Fintype.card_fin] at hle
  exact (not_le_of_gt hcount)
    (hle.trans ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hdeg)))

/-- **Consecutive blocks in a prime field.** Let $p$ be prime, $Nm<p$, $1≤s≤m$, $k>0$ and
$κ=m-s+1$. Give block $b<N$ the start $a_b=1+mb$ in $\mathbb F_p$. Suppose coefficients
$A_j$ of degree at most $D$ pass all local checks of orders below $κ$ on the received
width-$m$ blocks. If a message $f$ of degree below $k$ agrees on every symbol of all blocks
in $I$ and $|I|κ>D+k-1$, then $\sum_{j<s} A_j L^j(f)=0$. Here $L(g)=X(g(X+1)-g(X))$.
The nonvanishing and distinctness conditions on block positions follow from $Nm<p$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, second part labeled (e), p. 369; The exercise uses blocks of the nonzero
prime-field elements and asks for the agreement implication. Here starts 1+mb with Nm<p
guarantee distinct nonzero positions even without using all p−1 labels; the result assumes
passing checks, not an interpolant-construction algorithm. -/
public theorem prime_blocks {p k D : ℕ} [Fact p.Prime] (hNm : N * m < p) (hs : 0 < s)
    (hsm : s ≤ m) (hk : 0 < k) (A : Fin s → (ZMod p)[X]) (hD : ∀ j, (A j).natDegree ≤ D)
    (f : (ZMod p)[X]) (hf : f.degree < k) (w : Fin N → Fin m → ZMod p) (I : Finset (Fin N)) :
    let a (b : Fin N) := ((1 + m * b.val : ℕ) : ZMod p)
    let κ := m - s + 1
    (∀ b, ∀ i < κ, check A (a b) (w b) i = 0) →
    (∀ b ∈ I, ∀ j : Fin m, w b j = f.eval (a b + j.val)) →
    D + k - 1 < I.card * κ → residual A f = 0 := by
  intro a κ hc ha hcount
  have hκ : κ ≤ m := by dsimp [κ]; omega
  let index (b : Fin N) (j : Fin m) := finProdFinEquiv (b,j)
  have hcast (b : Fin N) (j : Fin m) : a b + j.val = ((1 + (index b j).val : ℕ) : ZMod p) := by
    simp only [a, index, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_one, Nat.cast_mul]; ring
  have hbound (b : Fin N) (j : Fin m) : 1 + (index b j).val < p := by
    have := (index b j).isLt; omega
  apply residual_zero_of_agreement hsm hk A hD f hf a w I hc ha _ _ hcount
  · intro b _ h hh
    let j : Fin m := ⟨h, by omega⟩
    change a b + j.val ≠ 0
    rw [hcast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (hbound b j)
  · rintro ⟨b,j⟩ _ ⟨b',j'⟩ _ he
    let u := j.castLE hκ
    let v := j'.castLE hκ
    change a b + u.val = a b' + v.val at he
    rw [hcast, hcast] at he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (hbound b u), ZMod.val_natCast_of_lt (hbound b' v)] at hh
    have hp : (b,u) = (b',v) := finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel hh))
    have hfst : b = b' := congrArg (Prod.fst (β := Fin m)) hp
    have hsnd : u = v := congrArg (Prod.snd (α := Fin N)) hp
    exact Prod.ext hfst (Fin.castLE_injective hκ hsnd)

end Cslib.CodingTheory.AdditiveFoldedAgreement
