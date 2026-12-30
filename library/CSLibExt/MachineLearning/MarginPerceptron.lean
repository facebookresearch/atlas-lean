/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Perceptron

/-!
# The margin perceptron

The perceptron of `CSLibExt.MachineLearning.Perceptron` adds `sign y • x` to its weights `w` on an
example `(x, y)` when `sign y * (w ⬝ᵥ x) ≤ 0`. The margin perceptron with threshold `β` makes the
same update whenever `sign y * (w ⬝ᵥ x) ≤ β`: it also corrects examples that the weights classify
correctly but with a functional margin of at most `β`. For `β = 0` it is the perceptron:
`marginRun 0` is `run`.

Main results:

* `marginRun`: the run of the margin perceptron over a list of examples.
* `marginRun_snd_mul_sq_le`: for data separated with margin `γ > 0` by `u`, with `x ⬝ᵥ x ≤ R ^ 2`
  and `0 ≤ β`, the margin perceptron makes `k` updates with
  `k * γ ^ 2 ≤ (u ⬝ᵥ u) * (R ^ 2 + 2 * β)`; and within any number `n` of passes with
  `(u ⬝ᵥ u) * (R ^ 2 + 2 * β) < n * γ ^ 2`, the weights after some `j < n` passes have functional
  margin above `β` on every example, and the next pass leaves them unchanged. For `β = 0` the
  bound is `mistakes_mul_sq_le`.

## Implementation notes

The update bound follows the proof of `mistakes_mul_sq_le`: after `k` updates `u ⬝ᵥ w ≥ k γ`, and
`w ⬝ᵥ w ≤ k (R ^ 2 + 2 β)` because an update adds `2 sign y (w ⬝ᵥ x) + x ⬝ᵥ x ≤ 2 β + R ^ 2`;
Cauchy-Schwarz (`dotProduct_sq_le`) concludes. For the passes, the update count never decreases,
so if every one of the first `n` passes made an update there would be at least `n` updates; a
pass without update leaves weights with margin above `β` on every example.

## References

* A. B. J. Novikoff, *On convergence proofs on perceptrons*, Proceedings of the Symposium on the
  Mathematical Theory of Automata, Polytechnic Institute of Brooklyn, 1962 (not read; unverified),
  background for the update bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Perceptron

open Matrix

variable {ι K : Type*} [Fintype ι] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Margin perceptron run.** Let $K$ be a linearly ordered commutative ring, $\iota$ a finite
type, $v \cdot w = \sum_{i \in \iota} v_i w_i$ the dot product on $K^\iota$, and $\beta \in K$.
The sign of a Boolean label $y$ is the element $\operatorname{sign}(y) \in K$ equal to $1$ if
$y$ is true and to $-1$ if $y$ is false. The run of the margin perceptron with threshold $\beta$
over a finite list $L$ of labelled examples $(x, y)$, with $x \in K^\iota$ and $y$ a Boolean,
from weights $w \in K^\iota$ with $m \in \mathbb{N}$ updates so far, applies the following step
to each example of $L$ in order, starting from the state $(w, m)$: if
$\operatorname{sign}(y)\,(w \cdot x) \le \beta$, the state $(w, m)$ becomes
$(w + \operatorname{sign}(y)\,x,\ m + 1)$; otherwise it is unchanged. It returns the final
weights and the final update count. For $\beta = 0$ this is the perceptron run.

Source: introduced here. -/
def marginRun (β : K) (w : ι → K) (m : ℕ) (xs : List ((ι → K) × Bool)) : (ι → K) × ℕ :=
  xs.foldl (fun s e => if (sign e.2 : K) * (s.1 ⬝ᵥ e.1) ≤ β then
    (s.1 + (sign e.2 : K) • e.1, s.2 + 1) else s) (w, m)

omit [IsStrictOrderedRing K] in
-- One example of the run.
private theorem marginRun_cons (β : K) (w : ι → K) (m : ℕ) (e : (ι → K) × Bool)
    (xs : List ((ι → K) × Bool)) :
    marginRun β w m (e :: xs) = if (sign e.2 : K) * (w ⬝ᵥ e.1) ≤ β then
      marginRun β (w + (sign e.2 : K) • e.1) (m + 1) xs else marginRun β w m xs := by
  simp only [marginRun, List.foldl_cons]
  split_ifs <;> rfl

omit [IsStrictOrderedRing K] in
-- The run over a concatenation continues from the state reached on the first list.
private theorem marginRun_append (β : K) (w : ι → K) (m : ℕ) (xs ys : List ((ι → K) × Bool)) :
    marginRun β w m (xs ++ ys) = marginRun β (marginRun β w m xs).1 (marginRun β w m xs).2 ys := by
  simp [marginRun, List.foldl_append]

omit [IsStrictOrderedRing K] in
-- The update count never decreases.
private theorem le_marginRun_snd (β : K) (xs : List ((ι → K) × Bool)) :
    ∀ (w : ι → K) (m : ℕ), m ≤ (marginRun β w m xs).2 := by
  induction xs with
  | nil => intro w m; simp [marginRun]
  | cons e xs ih =>
      intro w m
      rw [marginRun_cons]
      split_ifs
      · exact (Nat.le_succ m).trans (ih _ _)
      · exact ih w m

omit [IsStrictOrderedRing K] in
-- A run that makes no update starts from weights with margin above `β` on every example.
private theorem lt_of_marginRun_snd_eq (β : K) (xs : List ((ι → K) × Bool)) :
    ∀ (w : ι → K) (m : ℕ), (marginRun β w m xs).2 = m →
      ∀ e ∈ xs, β < sign e.2 * (w ⬝ᵥ e.1) := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
      intro w m h e' he'
      rw [marginRun_cons] at h
      split_ifs at h with hm
      · have := le_marginRun_snd β xs (w + (sign e.2 : K) • e.1) (m + 1)
        omega
      · rcases List.mem_cons.1 he' with rfl | he'
        · exact not_le.1 hm
        · exact ih w m h e' he'

omit [IsStrictOrderedRing K] in
-- From weights with margin above `β` on every example, the run makes no update.
private theorem marginRun_of_forall_lt (β : K) (xs : List ((ι → K) × Bool)) (w : ι → K)
    (hw : ∀ e ∈ xs, β < sign e.2 * (w ⬝ᵥ e.1)) : ∀ m : ℕ, marginRun β w m xs = (w, m) := by
  induction xs with
  | nil => intro m; rfl
  | cons e xs ih =>
      intro m
      have hn := not_le.2 (hw e List.mem_cons_self)
      simp only [marginRun_cons, hn, ↓reduceIte]
      exact ih (fun e' he' => hw e' (List.mem_cons_of_mem _ he')) m

variable {u : ι → K} {β γ R : K}

-- Novikoff's invariant for the margin perceptron: each update adds at least `γ` to `u ⬝ᵥ w` and
-- at most `R ^ 2 + 2 * β` to `w ⬝ᵥ w`.
private theorem marginRun_invariant (xs : List ((ι → K) × Bool))
    (hsep : ∀ e ∈ xs, γ ≤ sign e.2 * (u ⬝ᵥ e.1)) (hR : ∀ e ∈ xs, e.1 ⬝ᵥ e.1 ≤ R ^ 2) :
    ∀ (w : ι → K) (m : ℕ), (m : K) * γ ≤ u ⬝ᵥ w → w ⬝ᵥ w ≤ m * (R ^ 2 + 2 * β) →
      ((marginRun β w m xs).2 : K) * γ ≤ u ⬝ᵥ (marginRun β w m xs).1 ∧
        (marginRun β w m xs).1 ⬝ᵥ (marginRun β w m xs).1 ≤
          (marginRun β w m xs).2 * (R ^ 2 + 2 * β) := by
  induction xs with
  | nil => intro w m h1 h2; exact ⟨h1, h2⟩
  | cons e xs ih =>
      intro w m h1 h2
      have ih' := ih (fun e' he' => hsep e' (List.mem_cons_of_mem _ he'))
        (fun e' he' => hR e' (List.mem_cons_of_mem _ he'))
      rw [marginRun_cons]
      split_ifs with hm
      · refine ih' _ _ ?_ ?_
        · have := hsep e List.mem_cons_self
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          push_cast
          linarith
        · have hx := hR e List.mem_cons_self
          have hs := sign_mul_sign (K := K) e.2
          have hc : e.1 ⬝ᵥ w = w ⬝ᵥ e.1 := dotProduct_comm _ _
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hc]
          push_cast
          nlinarith
      · exact ih' w m h1 h2

-- The update bound over any list of separated examples.
private theorem marginRun_snd_mul_sq_le_aux (xs : List ((ι → K) × Bool))
    (hsep : ∀ e ∈ xs, γ ≤ sign e.2 * (u ⬝ᵥ e.1)) (hR : ∀ e ∈ xs, e.1 ⬝ᵥ e.1 ≤ R ^ 2)
    (hγ : 0 < γ) (hβ : 0 ≤ β) :
    ((marginRun β 0 0 xs).2 : K) * γ ^ 2 ≤ (u ⬝ᵥ u) * (R ^ 2 + 2 * β) := by
  obtain ⟨h1, h2⟩ := marginRun_invariant (β := β) xs hsep hR 0 0 (by simp) (by simp)
  set k : K := ((marginRun β 0 0 xs).2 : K)
  set w := (marginRun β 0 0 xs).1
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hcs := dotProduct_sq_le u w
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hsq : (k * γ) ^ 2 ≤ (u ⬝ᵥ w) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rcases hk.lt_or_eq with hk | hk
  · have : k * (k * γ ^ 2) ≤ k * ((u ⬝ᵥ u) * (R ^ 2 + 2 * β)) := by nlinarith
    exact le_of_mul_le_mul_left this hk
  · rw [← hk, zero_mul]
    positivity

/-- **The margin perceptron makes few updates and converges to a margin above its threshold.**
Let $K$ be a linearly ordered commutative ring, $\iota$ a finite type,
$v \cdot w = \sum_{i \in \iota} v_i w_i$ the dot product on $K^\iota$, $u \in K^\iota$, and
$\beta, \gamma, R \in K$ with $\beta \ge 0$ and $\gamma > 0$. The sign of a Boolean label $y$ is
the element $\operatorname{sign}(y) \in K$ equal to $1$ if $y$ is true and to $-1$ if $y$ is
false. Let $L$ be a finite list of labelled examples $(x, y)$ with $x \in K^\iota$ and $y$ a
Boolean, such that every example in $L$ satisfies $\gamma \le \operatorname{sign}(y)\,(u \cdot x)$
and $x \cdot x \le R^2$. Consider the margin perceptron with threshold $\beta$.

1. If its run over $L$ from the zero weights with $0$ updates so far ends with update count $k$,
   then $k \gamma^2 \le (u \cdot u)(R^2 + 2\beta)$.
2. For every natural number $j$, let $w_j$ be the weights at the end of its run from the zero
   weights with $0$ updates so far over $j$ consecutive copies of $L$. Then for every natural
   number $n$ with $(u \cdot u)(R^2 + 2\beta) < n \gamma^2$ there is $j < n$ such that
   $\beta < \operatorname{sign}(y)\,(w_j \cdot x)$ for every example $(x, y)$ in $L$, and its
   run over $L$ from $w_j$ with $0$ updates so far ends with the weights $w_j$ and update
   count $0$.

For $\beta = 0$, item 1 is Novikoff's perceptron mistake bound.

Source: derived here. Background: A. B. J. Novikoff, *On convergence proofs on perceptrons*,
Proceedings of the Symposium on the Mathematical Theory of Automata, Polytechnic Institute of
Brooklyn, 1962 (not read; unverified). -/
theorem marginRun_snd_mul_sq_le (xs : List ((ι → K) × Bool))
    (hsep : ∀ e ∈ xs, γ ≤ sign e.2 * (u ⬝ᵥ e.1)) (hR : ∀ e ∈ xs, e.1 ⬝ᵥ e.1 ≤ R ^ 2)
    (hγ : 0 < γ) (hβ : 0 ≤ β) :
    ((marginRun β 0 0 xs).2 : K) * γ ^ 2 ≤ (u ⬝ᵥ u) * (R ^ 2 + 2 * β) ∧
      ∀ n : ℕ, (u ⬝ᵥ u) * (R ^ 2 + 2 * β) < n * γ ^ 2 → ∃ j < n,
        (∀ e ∈ xs,
          β < sign e.2 * ((marginRun β 0 0 (List.replicate j xs).flatten).1 ⬝ᵥ e.1)) ∧
        marginRun β (marginRun β 0 0 (List.replicate j xs).flatten).1 0 xs =
          ((marginRun β 0 0 (List.replicate j xs).flatten).1, 0) := by
  refine ⟨marginRun_snd_mul_sq_le_aux xs hsep hR hγ hβ, fun n hn => ?_⟩
  set S : ℕ → (ι → K) × ℕ := fun j => marginRun β 0 0 (List.replicate j xs).flatten with hS
  have hsucc : ∀ j, S (j + 1) = marginRun β (S j).1 (S j).2 xs := by
    intro j
    simp only [hS, List.replicate_succ', List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, marginRun_append]
  suffices h : ∃ j < n, (marginRun β (S j).1 (S j).2 xs).2 = (S j).2 by
    obtain ⟨j, hj, h⟩ := h
    have hlt := lt_of_marginRun_snd_eq β xs (S j).1 (S j).2 h
    exact ⟨j, hj, hlt, marginRun_of_forall_lt β xs (S j).1 hlt 0⟩
  by_contra hne
  push Not at hne
  have hgrow : ∀ j ≤ n, j ≤ (S j).2 := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
        intro hj
        have h1 := ih (Nat.le_of_succ_le hj)
        have h2 := le_marginRun_snd β xs (S j).1 (S j).2
        have h3 := hne j (Nat.lt_of_succ_le hj)
        rw [hsucc]
        omega
  have hmem : ∀ e ∈ (List.replicate n xs).flatten, e ∈ xs := by
    intro e he
    obtain ⟨l, hl, he⟩ := List.mem_flatten.1 he
    rw [List.eq_of_mem_replicate hl] at he
    exact he
  have hb := marginRun_snd_mul_sq_le_aux (β := β) _ (fun e he => hsep e (hmem e he))
    (fun e he => hR e (hmem e he)) hγ hβ
  have hn' : (n : K) * γ ^ 2 ≤ ((S n).2 : K) * γ ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hgrow n le_rfl) (by positivity)
  have : ((S n).2 : K) = ((marginRun β 0 0 (List.replicate n xs).flatten).2 : K) := rfl
  linarith

end Cslib.MachineLearning.Perceptron
