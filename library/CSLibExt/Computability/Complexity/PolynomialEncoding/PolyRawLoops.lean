/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Raw polynomial-time loops with bounds on their actual runs
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Fold
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Raw polynomial-time loops with bounds on their actual runs

`PolyRaw.foldl` asks for a polynomial bound on the accumulator of a left fold from every initial
accumulator. `PolyRaw.foldl_of_le` asks only for a bound on the folds a raw polynomial-time map
actually runs: those from its own initial accumulator over prefixes of its own list;
`PolyRaw.foldl_ctx` is the same with a context that every step may read, and `PolyRaw.iterate_ctx`
iterates a map with a context as many times as a list is long. `PolyRaw.foldl_delimit` needs no
bound when every step adds no more than the entry it reads. The module also records raw
polynomial-time comparison of natural numbers, the length of an encoding, and lookup in a list at a
binary index.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.PolyRaw

open MetaMathlibExt ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- **Comparison is raw polynomial-time**, for raw polynomial-time arguments. -/
theorem le {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a ≤ g a)) :=
  (pair hf hg).comp BinaryNatArith.natLe_raw

/-- **Strict comparison is raw polynomial-time**, for raw polynomial-time arguments. -/
theorem lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) :=
  (pair hf hg).comp natLt

/-- **Equality of numbers is raw polynomial-time**, for raw polynomial-time arguments. -/
theorem eqNat {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) :=
  (pair hf hg).comp natEq

/-- **The length of an encoding is raw polynomial-time.** The map sending `y` to the length of
its canonical encoding is raw polynomial-time. -/
theorem encLen : PolyRaw (fun y : γ => (bitEncode y).length) :=
  ⟨fun x => bitEncode x.length,
    MetaMathlibExt.ComplexityTheory.PolyTime.length.comp
      MetaMathlibExt.ComplexityTheory.PolyTime.natBits, fun _ => rfl⟩

omit [BitstringEncoding β] in
private theorem foldl_last_eq (l : List β) : ∀ d : β, l.foldl (fun _ x => x) d = l.getLastD d := by
  induction l with
  | nil => intro d; rfl
  | cons x l ih => intro d; rw [List.foldl_cons, ih, List.getLastD_cons]

private theorem length_foldl_last (l : List β) : ∀ c : β,
    (bitEncode (l.foldl (fun _ x => x) c)).length ≤
      (bitEncode c).length + (bitEncode l).length := by
  induction l with
  | nil => intro c; simp
  | cons x l ih =>
    intro c
    rw [List.foldl_cons]
    have := ih x
    rw [encode_cons, List.length_append, length_delimit]
    omega

omit [BitstringEncoding β] in
private theorem getD_eq_foldl (d : β) (l : List β) (i : ℕ) :
    l.getD i d = ((l.drop i).take 1).foldl (fun _ x => x) d := by
  rw [foldl_last_eq]
  rcases h : l.drop i with _ | ⟨x, m⟩
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    rfl
  · have := congrArg List.head? h
    rw [List.head?_drop] at this
    simp only [List.head?_cons] at this
    rw [List.getD_eq_getElem?_getD, this]
    rfl

/-- **Lookup at a binary index is raw polynomial-time.** For a default `d`, the map sending a
list `l` and an index `i` to the entry of `l` at position `i`, or to `d` when `l` has no such
entry, is raw polynomial-time. -/
theorem getD (d : β) : PolyRaw (fun p : List β × ℕ => p.1.getD p.2 d) := by
  have hlast : PolyRaw (fun p : β × List β => p.2.foldl (fun _ x => x) p.1) :=
    foldl (f := fun p : β × β => p.2) snd Polynomial.X fun c l => by
      change (bitEncode (l.foldl (fun _ x => x) c)).length ≤ _
      have := length_foldl_last l c
      rw [Polynomial.eval_X, encode_pair, List.length_append, length_delimit]
      omega
  refine (comp (pair (const d) dropTakeOne) hlast).congr fun p => ?_
  exact (getD_eq_foldl d p.1 p.2).symm

/-- **Left fold with a bound on its actual runs.** Let `c : α → γ` and `l : α → List β` and the
step `f : γ × β → γ` be raw polynomial-time, and let `q` be a polynomial with natural-number
coefficients such that for every `a` and every `j` the fold of `f` from `c a` over the first `j`
entries of `l a` has an encoding of length at most `q (|e(a)|)`. Then the map sending `a` to the
fold of `f` from `c a` over `l a` is raw polynomial-time.

Source: derived here. -/
theorem foldl_of_le {c : α → γ} {l : α → List β} {f : γ × β → γ} (hc : PolyRaw c)
    (hl : PolyRaw l) (hf : PolyRaw f) (q : Polynomial ℕ)
    (hq : ∀ a j, (bitEncode (((l a).take j).foldl (fun s x => f (s, x)) (c a))).length ≤
      q.eval (bitEncode a).length) :
    PolyRaw (fun a => (l a).foldl (fun s x => f (s, x)) (c a)) := by
  -- The step clamped to a unary budget.
  let f' : (List Bool × γ) × β → List Bool × γ := fun p =>
    (p.1.1, if decide ((bitEncode (f (p.1.2, p.2))).length ≤ p.1.1.length) then f (p.1.2, p.2)
      else p.1.2)
  have hg : PolyRaw (fun p : (List Bool × γ) × β => f (p.1.2, p.2)) :=
    comp (pair (comp fst snd) snd) hf
  have hf' : PolyRaw f' :=
    pair (comp fst fst) (ite (le (comp (g := fun y : γ => (bitEncode y).length) hg encLen)
      (comp (comp fst fst) length)) hg (comp fst snd))
  -- The clamped fold keeps its budget and never grows beyond it.
  have hinv : ∀ (l' : List β) (s : List Bool × γ), (l'.foldl (fun s x => f' (s, x)) s).1 = s.1 ∧
      (bitEncode (l'.foldl (fun s x => f' (s, x)) s).2).length ≤
        max (bitEncode s.2).length s.1.length := by
    intro l'
    induction l' with
    | nil => intro s; simp
    | cons x l' ih =>
      intro s
      obtain ⟨h₁, h₂⟩ := ih (f' (s, x))
      have e1 : (f' (s, x)).1 = s.1 := rfl
      have e2 : (bitEncode (f' (s, x)).2).length ≤ max (bitEncode s.2).length s.1.length := by
        simp only [f']
        split_ifs with h
        · simp only [decide_eq_true_eq] at h; omega
        · omega
      rw [e1] at h₁ h₂
      rw [List.foldl_cons]
      exact ⟨h₁, by omega⟩
  have hbound : ∀ (s : List Bool × γ) (l' : List β),
      (bitEncode (l'.foldl (fun s x => f' (s, x)) s)).length ≤
        (Polynomial.C 3 * Polynomial.X).eval (bitEncode (s, l')).length := by
    intro s l'
    obtain ⟨h₁, h₂⟩ := hinv l' s
    obtain ⟨B, s₀⟩ := s
    have hB : B.length ≤ (bitEncode B).length := length_le_encode_list B
    rw [encode_prod, List.length_append, length_delimit, h₁]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, encode_pair,
      List.length_append, length_delimit] at h₂ ⊢
    omega
  have hfold := foldl hf' _ hbound
  -- Run it from the budget `q (|e(a)|)`.
  have hstart : PolyRaw (fun a => ((List.replicate (q.eval (bitEncode a).length) true, c a),
      l a)) := pair (pair (replicateLength q) hc) hl
  refine (comp (comp hstart hfold) snd).congr fun a => ?_
  suffices key : ∀ (xs : List β) (s : γ) (B : List Bool),
      (∀ j, (bitEncode ((xs.take j).foldl (fun s x => f (s, x)) s)).length ≤ B.length) →
      xs.foldl (fun s x => f' (s, x)) (B, s) = (B, xs.foldl (fun s x => f (s, x)) s) by
    rw [key (l a) (c a) _ fun j => by rw [List.length_replicate]; exact hq a j]
  intro xs
  induction xs with
  | nil => intro s B _; rfl
  | cons x xs ih =>
    intro s B hB
    have h₁ : (bitEncode (f (s, x))).length ≤ B.length := by simpa using hB 1
    have e : f' ((B, s), x) = (B, f (s, x)) := by simp [f', h₁]
    rw [List.foldl_cons, e, ih (f (s, x)) B fun j => by simpa using hB (j + 1)]
    rfl

/-- **Left fold with a fixed context, bounded on its actual runs.** Let `c : α → γ`,
`l : α → List β` and the step `f : α × γ × β → γ` be raw polynomial-time, and let `q` be a
polynomial with natural-number coefficients such that for every `a` and every `j` the fold of
`(s, x) ↦ f (a, s, x)` from `c a` over the first `j` entries of `l a` has an encoding of length at
most `q (|e(a)|)`. Then the map sending `a` to the fold over all of `l a` is raw polynomial-time.

Source: derived here. -/
theorem foldl_ctx {c : α → γ} {l : α → List β} {f : α × γ × β → γ} (hc : PolyRaw c)
    (hl : PolyRaw l) (hf : PolyRaw f) (q : Polynomial ℕ)
    (hq : ∀ a j, (bitEncode (((l a).take j).foldl (fun s x => f (a, s, x)) (c a))).length ≤
      q.eval (bitEncode a).length) :
    PolyRaw (fun a => (l a).foldl (fun s x => f (a, s, x)) (c a)) := by
  -- Carry the context in the accumulator.
  let g : (α × γ) × β → α × γ := fun p => (p.1.1, f (p.1.1, p.1.2, p.2))
  have hg : PolyRaw g :=
    pair (comp fst fst) (comp (pair (comp fst fst) (pair (comp fst snd) snd)) hf)
  have key : ∀ (a : α) (xs : List β) (s : γ), xs.foldl (fun t x => g (t, x)) (a, s) =
      (a, xs.foldl (fun s x => f (a, s, x)) s) := by
    intro a xs
    induction xs with
    | nil => intro s; rfl
    | cons x xs ih => intro s; exact ih (f (a, s, x))
  have h := foldl_of_le (c := fun a => (a, c a)) (l := l) (f := g) (pair PolyRaw.id hc) hl hg
    (Polynomial.C 2 * Polynomial.X + 1 + q) fun a j => by
      rw [key, encode_pair, List.length_append, length_delimit]
      have := hq a j
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      omega
  exact (comp h snd).congr fun a => by rw [key]

/-- **Iterations with a fixed context, as many as a list is long.** Let `c : α → γ`,
`l : α → List β` and `(a, s) ↦ g a s` be raw polynomial-time, and let `q` be a polynomial with
natural-number coefficients such that the iterates `(g a)^[t] (c a)` for `t ≤ |l a|` have encodings
of length at most `q (|e(a)|)`. Then the map sending `a` to `(g a)^[|l a|] (c a)` is raw
polynomial-time.

Source: derived here. -/
theorem iterate_ctx {c : α → γ} {l : α → List β} {g : α → γ → γ} (hc : PolyRaw c)
    (hl : PolyRaw l) (hg : PolyRaw (fun x : α × γ => g x.1 x.2)) (q : Polynomial ℕ)
    (hq : ∀ a, ∀ t ≤ (l a).length,
      (bitEncode ((g a)^[t] (c a))).length ≤ q.eval (bitEncode a).length) :
    PolyRaw (fun a => (g a)^[(l a).length] (c a)) := by
  have hf : PolyRaw (fun x : α × γ × β => g x.1 x.2.1) :=
    comp (f := fun x : α × γ × β => (x.1, x.2.1)) (g := fun x : α × γ => g x.1 x.2)
      (pair fst (comp snd fst)) hg
  refine (foldl_ctx (f := fun x : α × γ × β => g x.1 x.2.1) hc hl hf q fun a j => ?_).congr
    fun a => List.foldl_const (g a) (c a) (l a)
  have e := List.foldl_const (g a) (c a) ((l a).take j)
  exact e ▸ hq a _ (List.length_take_le' _ _)

/-- **The values of a raw polynomial-time map have polynomially long encodings.** -/
theorem length_bound {f : α → β} (hf : PolyRaw f) :
    ∃ q : Polynomial ℕ, ∀ a, (bitEncode (f a)).length ≤ q.eval (bitEncode a).length := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hF
  exact ⟨q, fun a => hFe a ▸ hq (bitEncode a)⟩

/-- **Left fold whose steps grow by at most the entry they read.** Let `c : α → γ`,
`l : α → List β` and the step `f : α × γ × β → γ` be raw polynomial-time, and let every step from
`s` reading `x` lengthen the encoding by at most `2 |e(x)| + 1`, the length that `x` takes in the
encoding of a list. Then the map sending `a` to the fold of `(s, x) ↦ f (a, s, x)` from `c a` over
`l a` is raw polynomial-time.

Source: derived here. -/
theorem foldl_delimit {c : α → γ} {l : α → List β} {f : α × γ × β → γ} (hc : PolyRaw c)
    (hl : PolyRaw l) (hf : PolyRaw f) (hg : ∀ a s x, (bitEncode (f (a, s, x))).length ≤
      (bitEncode s).length + (2 * (bitEncode x).length + 1)) :
    PolyRaw (fun a => (l a).foldl (fun s x => f (a, s, x)) (c a)) := by
  obtain ⟨p, hp⟩ := length_bound hc
  obtain ⟨q, hq⟩ := length_bound hl
  refine foldl_ctx hc hl hf (p + q) fun a j => ?_
  have key : ∀ (m : List β) (s : γ), (bitEncode (m.foldl (fun s x => f (a, s, x)) s)).length ≤
      (bitEncode s).length + (bitEncode m).length := by
    intro m
    induction m with
    | nil => intro s; simp
    | cons x m ih =>
      intro s
      have h₁ := ih (f (a, s, x))
      have h₂ := hg a s x
      rw [List.foldl_cons, encode_cons, List.length_append, length_delimit]
      omega
  have h₁ := key ((l a).take j) (c a)
  have h₂ : (bitEncode (l a)).length =
      (bitEncode ((l a).take j)).length + (bitEncode ((l a).drop j)).length := by
    rw [← List.length_append, ← encode_append, List.take_append_drop]
  have h₃ := hp a
  have h₄ := hq a
  rw [Polynomial.eval_add]
  omega

end Cslib.Complexity.PolynomialEncoding.PolyRaw
