/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.AMSSketch

/-!
# Insertion-only turnstile streams

A turnstile stream over `[n]` is a sequence of updates `(iₜ, Δₜ) ∈ [n] × ℤ` acting on a
vector `x ∈ ℤⁿ`, initially zero, by `x_{iₜ} ← x_{iₜ} + Δₜ`. The stream is insertion-only if
every `Δₜ = +1`; then `x` is the frequency vector of the stream of elements `i₁, i₂, …`.
With `‖x‖₀ = |{i : xᵢ ≠ 0}|` and `‖x‖ₚᵖ = ∑ᵢ |xᵢ|ᵖ` for real `p > 0`, the insertion-only
case gives `‖x‖₀ = F₀`, the number of distinct elements, and `‖x‖ₚᵖ = Fₚ`, the `p`-th
frequency moment.

Sources: H. Jowhari, M. Sağlam and G. Tardos, "Tight Bounds for Lp Samplers, Finding
Duplicates in Streams, and Related Problems", PODS 2011, arXiv:1012.4889, Section 1
(notation); D. M. Kane, J. Nelson and D. P. Woodruff, "An Optimal Algorithm for the
Distinct Elements Problem", PODS 2010.

## Main definitions

- `MathlibExt.Probability.Streaming.frequencyVector`: the vector `x` obtained by applying
  a list of turnstile updates.
- `MathlibExt.Probability.Streaming.IsInsertionOnly`: the promise that every update is
  `Δₜ = +1`.
- `MathlibExt.Probability.Streaming.supportSize`: `‖x‖₀` of a frequency vector.
- `MathlibExt.Probability.Streaming.momentPow`: `‖x‖ₚᵖ` of a frequency vector for
  real `p`.

## Main results

- `MathlibExt.Probability.Streaming.insertionOnly_correspondence`: in the insertion-only
  case the frequency vector agrees with `MathlibExt.Probability.Streaming.AMS.freq`, its
  support size is the number of distinct elements, and its real-`p` moment is the
  corresponding frequency moment.
-/

@[expose] public section

namespace MathlibExt.Probability.Streaming

/-- **Frequency vector of a turnstile stream.** The vector `x ∈ ℤⁿ`, initially zero, obtained
from the updates `u = ((iₜ, Δₜ))ₜ` by `x_{iₜ} ← x_{iₜ} + Δₜ` (H. Jowhari, M. Sağlam and
G. Tardos, PODS 2011, arXiv:1012.4889, Section 1). -/
def frequencyVector {n : ℕ} (u : List (Fin n × ℤ)) : Fin n → ℤ :=
  u.foldl (fun (x : Fin n → ℤ) (p : Fin n × ℤ) =>
    Function.update x p.1 (x p.1 + p.2)) 0

/-- **Insertion-only stream.** Every update is `Δₜ = +1` (H. Jowhari, M. Sağlam and
G. Tardos, PODS 2011, arXiv:1012.4889, Section 1). -/
def IsInsertionOnly {n : ℕ} (u : List (Fin n × ℤ)) : Prop :=
  ∀ p ∈ u, p.2 = 1

/-- **Support size.** `‖x‖₀ = |{i : xᵢ ≠ 0}|` (H. Jowhari, M. Sağlam and
G. Tardos, PODS 2011, arXiv:1012.4889, Section 1). -/
def supportSize {n : ℕ} (x : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- **Moment.** For an integer vector `x` of length `n` and a real exponent `p`, sum `|xᵢ|ᵖ` over
all coordinates, taking `a⁰ = 1` even for `a = 0`, and `0ᵖ = 0` for `p ≠ 0`. At `p = 0` this counts
every coordinate, not just the nonzero ones. Jowhari, Sağlam and Tardos (PODS 2011, arXiv:1012.4889,
§1, Definition 1) use the norm-power `‖x‖ₚᵖ` for `p > 0`; their sampler at zero samples uniformly
from the nonzero coordinates. -/
noncomputable def momentPow {n : ℕ} (x : Fin n → ℤ) (p : ℝ) : ℝ :=
  ∑ i, |(x i : ℝ)| ^ p

/-- Folding the turnstile updates of an insertion-only stream adds one per occurrence:
starting from any vector `x₀`, the `i`-th coordinate grows by the multiplicity of `i` in
the stream of elements. By induction on the updates, using that each one is `+1`. -/
private theorem foldl_eq_add_count {n : ℕ} (x₀ : Fin n → ℤ) (u : List (Fin n × ℤ))
    (hins : IsInsertionOnly u) (i : Fin n) :
    u.foldl (fun (x : Fin n → ℤ) (p : Fin n × ℤ) =>
      Function.update x p.1 (x p.1 + p.2)) x₀ i
      = x₀ i + ((u.map Prod.fst).count i : ℤ) := by
  induction u generalizing x₀ with
  | nil => simp
  | cons p u ih =>
    have hp2 : p.2 = 1 := hins p List.mem_cons_self
    have hrest : IsInsertionOnly u := fun q hq => hins q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons, List.map_cons]
    rw [ih _ hrest]
    by_cases h : i = p.1
    · subst h
      simp only [Function.update_self, List.count_cons_self, hp2, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Function.update_of_ne h, List.count_cons_of_ne (Ne.symm h)]

/-- The frequency vector of an insertion-only stream counts occurrences: each coordinate of
`MathlibExt.Probability.Streaming.frequencyVector` is the multiplicity of that element in
the stream of elements. This is the fold lemma above starting from the zero vector. -/
private theorem frequencyVector_eq_count {n : ℕ} (u : List (Fin n × ℤ))
    (hins : IsInsertionOnly u) (i : Fin n) :
    frequencyVector u i = ((u.map Prod.fst).count i : ℤ) := by
  have h := foldl_eq_add_count 0 u hins i
  simpa [frequencyVector] using h

/-- **Insertion-only correspondence.** Let `u` be an insertion-only turnstile stream over `[n]`
and `p : ℝ`. Then the frequency vector `x` of `u` is the frequency vector of the stream of
elements: each coordinate agrees with `AMS.freq`; its support size `‖x‖₀` is `F₀`, the number of
distinct elements; and `momentPow x p = ∑ i, (AMS.freq i) ^ p` (using `a ^ 0 = 1` and `0 ^ p = 0`
for `p ≠ 0`, which for `p > 0` is the norm-power `‖x‖ₚᵖ = Fₚ`, while at `p = 0` it equals `n`,
distinct from `F₀`).
Sources: H. Jowhari, M. Sağlam and G. Tardos, PODS 2011, arXiv:1012.4889, Section 1, Definition 1
(which restricts the norm formula to `p > 0` and treats zero separately); D. M. Kane, J. Nelson
and D. P. Woodruff, PODS 2010, Section 1 (distinct count `F₀`). The sum identity for arbitrary
real `p` is derived here. -/
public theorem insertionOnly_correspondence {n : ℕ} {p : ℝ}
    (u : List (Fin n × ℤ)) (hins : IsInsertionOnly u) :
    (∀ i : Fin n, (frequencyVector u i : ℝ) = AMS.freq (u.map Prod.fst) i) ∧
      supportSize (frequencyVector u) = (u.map Prod.fst).toFinset.card ∧
      momentPow (frequencyVector u) p = ∑ i, (AMS.freq (u.map Prod.fst) i) ^ p := by
  have hcount : ∀ i : Fin n, frequencyVector u i = ((u.map Prod.fst).count i : ℤ) :=
    fun i => frequencyVector_eq_count u hins i
  have hcoord : ∀ i : Fin n, (frequencyVector u i : ℝ) = AMS.freq (u.map Prod.fst) i := by
    intro i
    simp only [hcount i, AMS.freq, Int.cast_natCast]
  have hnonneg : ∀ i : Fin n, (0 : ℝ) ≤ (frequencyVector u i : ℝ) := by
    intro i
    rw [hcount i]
    exact_mod_cast Nat.zero_le _
  refine ⟨hcoord, ?_, ?_⟩
  · have hset : Finset.univ.filter (fun i => frequencyVector u i ≠ 0)
        = (u.map Prod.fst).toFinset := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hcount i,
        ne_eq, Int.natCast_eq_zero, ← Nat.pos_iff_ne_zero, List.count_pos_iff]
    simpa [supportSize] using congrArg Finset.card hset
  · simp only [momentPow]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hcoord i, abs_of_nonneg (hnonneg i)]

end MathlibExt.Probability.Streaming
