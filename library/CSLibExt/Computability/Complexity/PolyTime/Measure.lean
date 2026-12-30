/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Machines.Turing.SingleTape.PolyTime
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Time polynomial in a size measure

`IsPolyTimeIn m x y` says that one multi-stack machine with finite stack alphabets turns the word
`x a` into the word `y a`, for every index `a`, within a number of steps polynomial in `m a`. The
measure `m` need not be the length of the input word: with `m a = 2 ^ s a` the running time is
`2 ^ O(s a)` (`IsPolyTimeIn.exists_two_pow`).

* `IsPolyTimeIn.of_polyTime`: a polynomial-time function, on inputs of length polynomial in the
  measure.
* `IsPolyTimeIn.comp`: composition.
* `IsPolyTimeIn.iterate`, `IsPolyTimeIn.foldl`: iterates and left folds of a polynomial-time
  function, when all intermediate values have length polynomial in the measure.
-/

public section

namespace MetaMathlibExt.ComplexityTheory

open Turing Function TM2Composition TM2Iteration BitstringEncoding

variable {α β γ A B C : Type}

/-- **Computability in time polynomial in a size measure.** Let $m : \alpha \to \mathbb{N}$ be a
size measure, and let $x(a)$ and $y(a)$ be words over alphabets $A$ and $B$ for every
$a \in \alpha$. The words $y(a)$ are computable from the words $x(a)$ in time polynomial in $m$
when there are a multi-stack Turing machine with finitely many stacks, labels and internal states
and a finite alphabet on every stack, identifications of its input and output alphabets with $A$
and $B$, and a polynomial $p$ with natural-number coefficients, such that for every
$a \in \alpha$ the machine, started at its main label in its initial state with $x(a)$ on its
input stack and every other stack empty, halts within $p(m(a))$ steps with $y(a)$ on its output
stack, every other stack empty and its internal state equal to its initial state. -/
@[expose] def IsPolyTimeIn (m : α → ℕ) (x : α → List A) (y : α → List B) : Prop :=
  ∃ M : TM2ComputableAux A B, (∀ k, Finite (M.tm.Γ k)) ∧ ∃ p : Polynomial ℕ, ∀ a,
    Nonempty (TM2OutputsInTime M.tm ((x a).map M.inputAlphabet.symm)
      (some ((y a).map M.outputAlphabet.symm)) (p.eval (m a)))

namespace IsPolyTimeIn

variable {m : α → ℕ}

/-- **Polynomial time gives time polynomial in a measure.** Let $e_\beta$ and $e_\gamma$ write the
elements of $\beta$ and $\gamma$ as words, $e_\gamma$ over a finite alphabet. Let
$f : \beta \to \gamma$ be computable in polynomial time by a multi-stack machine with respect to
$e_\beta$ and $e_\gamma$, and let $b : \alpha \to \beta$. If the length of $e_\beta(b(a))$ is at
most a fixed polynomial in $m(a)$, then $e_\gamma(f(b(a)))$ is computable from $e_\beta(b(a))$ in
time polynomial in $m$.

Source: derived here. -/
theorem of_polyTime [Finite B] {eβ : β → List A} {eγ : γ → List B} {f : β → γ}
    (hf : Nonempty (TM2ComputableInPolyTime eβ eγ f)) (b : α → β) (q : Polynomial ℕ)
    (hq : ∀ a, (eβ (b a)).length ≤ q.eval (m a)) :
    IsPolyTimeIn m (fun a => eβ (b a)) (fun a => eγ (f (b a))) := by
  obtain ⟨T, hfin⟩ := Cslib.Turing.FinTM2Restrict.exists_finite_alphabets hf
  refine ⟨T.toTM2ComputableAux, hfin, T.time.comp q, fun a => ?_⟩
  have r := T.outputsFun (b a)
  refine ⟨⟨r.toEvalsTo, r.steps_le_m.trans ?_⟩⟩
  rw [Polynomial.eval_comp]
  exact eval_mono _ (hq a)

/-- **Composition in time polynomial in a measure.** If $y(a)$ is computable from $x(a)$, and
$z(a)$ from $y(a)$, in time polynomial in $m$, and if the length of $x(a)$ is at most a fixed
polynomial in $m(a)$, then $z(a)$ is computable from $x(a)$ in time polynomial in $m$.

Source: derived here. -/
theorem comp {x : α → List A} {y : α → List B} {z : α → List C} (h₁ : IsPolyTimeIn m x y)
    (h₂ : IsPolyTimeIn m y z) (q : Polynomial ℕ) (hq : ∀ a, (x a).length ≤ q.eval (m a)) :
    IsPolyTimeIn m x z := by
  obtain ⟨M₁, hfin₁, p₁, h₁⟩ := h₁
  obtain ⟨M₂, hfin₂, p₂, h₂⟩ := h₂
  let φ : M₁.tm.Γ M₁.tm.k₁ → X M₂.tm := fun s => M₂.inputAlphabet.symm (M₁.outputAlphabet s)
  refine ⟨⟨compTM M₁.tm M₂.tm φ, M₁.inputAlphabet, M₂.outputAlphabet⟩, ?_,
    p₁ + Polynomial.C 4 * (q + Polynomial.C (pushBound M₁.tm) * p₁) + Polynomial.C 2 + p₂,
    fun a => ?_⟩
  · rintro (k | k | _)
    exacts [hfin₁ k, hfin₂ k, hfin₂ _]
  · -- On the single input `x a` both machines run in constant time.
    obtain ⟨r₁⟩ := h₁ a
    obtain ⟨r₂⟩ := h₂ a
    let c₁ : TM2ComputableInPolyTime (fun _ : Unit => x a) (fun _ : Unit => y a) id :=
      { M₁ with
        time := Polynomial.C (p₁.eval (m a))
        outputsFun := fun _ => by rw [Polynomial.eval_C]; exact r₁ }
    let c₂ : TM2ComputableInPolyTime (fun _ : Unit => y a) (fun _ : Unit => z a) id :=
      { M₂ with
        time := Polynomial.C (p₂.eval (m a))
        outputsFun := fun _ => by rw [Polynomial.eval_C]; exact r₂ }
    have r := (compComputable c₁ c₂).outputsFun ()
    refine ⟨⟨r.toEvalsTo, r.steps_le_m.trans ?_⟩⟩
    have := hq a
    simp only [compComputable, compTime, midPoly, c₁, c₂, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
    omega

/-- **Iteration in time polynomial in a measure.** Let $e$ write the elements of $\beta$ as words
over a finite alphabet. Let $f : \beta \to \beta$ be computable in polynomial time by a
multi-stack machine with respect to $e$ for both input and output, and let
$b : \alpha \to \beta$. If the length of $e(f^k(b(a)))$ is at most a fixed polynomial in $m(a)$
for all $a$ and $k$, then $e(f^{n + 1}(b(a)))$, where $n$ is the length of $e(b(a))$, is computable
from $e(b(a))$ in time polynomial in $m$.

Source: derived here. -/
theorem iterate [Finite B] {e : β → List B} {f : β → β}
    (hf : Nonempty (TM2ComputableInPolyTime e e f)) (b : α → β) (q : Polynomial ℕ)
    (hq : ∀ a k, (e (f^[k] (b a))).length ≤ q.eval (m a)) :
    IsPolyTimeIn m (fun a => e (b a)) (fun a => e (f^[(e (b a)).length + 1] (b a))) := by
  obtain ⟨T, hfin⟩ := Cslib.Turing.FinTM2Restrict.exists_finite_alphabets hf
  let L : Polynomial ℕ := q + (q + 1) * q
  refine ⟨⟨iterTM T.tm (glue T T), T.inputAlphabet, T.outputAlphabet⟩, ?_,
    Polynomial.C 4 * q + Polynomial.C 2 + (q + 1) *
      (T.time.comp L + Polynomial.C 4 * L + Polynomial.C 3), fun a => ?_⟩
  · rintro (k | _)
    exacts [hfin k, hfin _]
  · -- The machine of `f` computes the successor map on the indices of the iterates of `b a`.
    let T' : TM2ComputableInPolyTime (fun k => e (f^[k] (b a))) (fun k => e (f^[k] (b a)))
        Nat.succ :=
      { T with
        outputsFun := fun k => by
          rw [iterate_succ_apply']
          exact T.outputsFun (f^[k] (b a)) }
    have h := (iterComputable T' (q.eval (m a))
      (fun k => (hq a (k + 1)).trans (Nat.le_add_left _ _))).outputsFun 0
    rw [Nat.succ_iterate, Nat.zero_add] at h
    refine ⟨⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩⟩
    refine (eval_mono _ (hq a 0)).trans (le_of_eq ?_)
    simp [iterComputable, iterTime, lenPoly, L, T', Polynomial.eval_comp]

/-- **Left folds in time polynomial in a measure.** Let $g : \tau \times \sigma \to \sigma$ be
polynomial-time computable, and for every $a \in \alpha$ let $l(a)$ be a list over $\tau$ and
$s(a) \in \sigma$. Suppose that the length of the encoding of $l(a)$, and that of every state
reached by folding $g$ over an initial segment of $l(a)$ from $s(a)$, are at most a fixed
polynomial in $m(a)$. Then the state reached by folding $g$ over $l(a)$ from $s(a)$ is computable
from the pair $(l(a), s(a))$ in time polynomial in $m$, for the canonical bitstring encodings.

Source: derived here. -/
theorem foldl {τ σ : Type} [BitstringEncoding τ] [BitstringEncoding σ] {g : τ × σ → σ}
    (hg : IsPolyTime g) (l : α → List τ) (s : α → σ) (q : Polynomial ℕ)
    (hl : ∀ a, (bitEncode (l a)).length ≤ q.eval (m a))
    (hs : ∀ a k, (bitEncode (((l a).take k).foldl (fun s t => g (t, s)) (s a))).length ≤
      q.eval (m a)) :
    IsPolyTimeIn m (fun a => bitEncode (l a, s a))
      (fun a => bitEncode ((l a).foldl (fun s t => g (t, s)) (s a))) := by
  let r : Polynomial ℕ := Polynomial.C 3 * q + Polynomial.C 1
  have hlen (a : α) (k : ℕ) : (bitEncode ((l a).drop k,
      ((l a).take k).foldl (fun s t => g (t, s)) (s a))).length ≤ r.eval (m a) := by
    have h := congrArg (fun l => (bitEncode l).length) (List.take_append_drop k (l a))
    simp only [PolyTime.len_append] at h
    have := hl a
    have := hs a k
    rw [PolyTime.len_pair, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C]
    omega
  have hsnd (l' : α → List τ) (s' : α → σ) := of_polyTime (m := m) (eβ := bitEncode)
    (eγ := bitEncode) (f := Prod.snd) PolyTime.snd (fun a => (l' a, s' a)) r
  rcases isEmpty_or_nonempty τ with _ | ⟨⟨d⟩⟩
  · -- Every list is empty.
    have h (a : α) : l a = [] := Subsingleton.elim _ _
    simpa [h] using hsnd l s (hlen · 0)
  -- One step removes the head of the list and feeds it to `g`.
  let pop (p : List τ × σ) : List τ × σ :=
    if p.1.isEmpty then p else (p.1.tail, g (p.1.headD d, p.2))
  have hpop : IsPolyTime pop := PolyTime.ite (PolyTime.fst.comp PolyTime.isEmpty) PolyTime.polyId
    (PolyTime.pair (PolyTime.fst.comp PolyTime.tail)
      (PolyTime.comp2 (PolyTime.fst.comp (PolyTime.headD d)) PolyTime.snd hg))
  have hiter (k : ℕ) (l : List τ) (s : σ) :
      pop^[k] (l, s) = (l.drop k, (l.take k).foldl (fun s t => g (t, s)) s) := by
    induction k generalizing l s with
    | zero => rfl
    | succ k ih =>
      cases l with
      | nil => rw [iterate_succ_apply, show pop ([], s) = ([], s) from rfl, ih]; simp
      | cons t l => rw [iterate_succ_apply, show pop (t :: l, s) = (l, g (t, s)) from rfl, ih]; rfl
  have hfin (a : α) : pop^[(bitEncode (l a, s a)).length + 1] (l a, s a) =
      ([], (l a).foldl (fun s t => g (t, s)) (s a)) := by
    have h : (l a).length ≤ (bitEncode (l a, s a)).length + 1 := by
      have := PolyTime.length_le_len (l a)
      rw [PolyTime.len_pair]
      omega
    rw [hiter, List.drop_of_length_le h, List.take_of_length_le h]
  have h := iterate (e := bitEncode) hpop (fun a => (l a, s a)) r
    fun a k => by rw [hiter]; exact hlen a k
  simp only [hfin] at h
  refine h.comp (hsnd (fun _ => []) _ fun a => ?_) r (hlen · 0)
  simpa using hlen a (l a).length

/-- **Time polynomial in a power of two.** If $y(a)$ is computable from $x(a)$ in time polynomial
in $2^{s(a)}$, then there are a multi-stack machine with finite alphabets on all its stacks and
positive constants $C$ and $c$ such that, for every $a$, the machine turns $x(a)$ into $y(a)$
within $C \cdot 2^{c \cdot s(a)}$ steps.

Source: derived here. -/
theorem exists_two_pow {s : α → ℕ} {x : α → List A} {y : α → List B}
    (h : IsPolyTimeIn (fun a => 2 ^ s a) x y) :
    ∃ M : TM2ComputableAux A B, (∀ k, Finite (M.tm.Γ k)) ∧ ∃ C c : ℕ, 0 < C ∧ 0 < c ∧ ∀ a,
      Nonempty (TM2OutputsInTime M.tm ((x a).map M.inputAlphabet.symm)
        (some ((y a).map M.outputAlphabet.symm)) (C * 2 ^ (c * s a))) := by
  obtain ⟨M, hfin, p, h⟩ := h
  obtain ⟨C, c, hC, hc, hp⟩ : ∃ C c : ℕ, 0 < C ∧ 0 < c ∧ ∀ N, 1 ≤ N → p.eval N ≤ C * N ^ c := by
    clear h
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨C₁, c₁, h₁, -, hp⟩ := hp
      obtain ⟨C₂, c₂, -, h₂, hq⟩ := hq
      refine ⟨C₁ + C₂, c₁ + c₂, by omega, by omega, fun N hN => ?_⟩
      rw [Polynomial.eval_add, Nat.add_mul]
      exact Nat.add_le_add ((hp N hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN
        (Nat.le_add_right _ _)))) ((hq N hN).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hN (Nat.le_add_left _ _))))
    | monomial n c =>
      refine ⟨c + 1, n + 1, Nat.succ_pos _, Nat.succ_pos _, fun N hN => ?_⟩
      rw [Polynomial.eval_monomial]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hN (Nat.le_succ _))
  refine ⟨M, hfin, C, c, hC, hc, fun a => ?_⟩
  obtain ⟨r⟩ := h a
  refine ⟨⟨r.toEvalsTo, r.steps_le_m.trans ((hp _ Nat.one_le_two_pow).trans_eq ?_)⟩⟩
  rw [← pow_mul, mul_comm (s a)]

end IsPolyTimeIn

end MetaMathlibExt.ComplexityTheory
