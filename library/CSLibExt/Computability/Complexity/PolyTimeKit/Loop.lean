/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.ListBasic
public import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# The polynomial-time kit: bounded loops

A loop `(fun s => step (c, s))^[k] s₀` that reads a context `c` is polynomial-time when the step
is polynomial-time, the iteration count `k` is polynomial in the input encoding length, and every
intermediate state has encoding length bounded by a fixed polynomial in the input encoding length
(`polyIterate`). A left fold whose accumulator stays polynomially bounded is such a loop
(`polyFoldl`).

The proof runs `MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate_of_length_bound` on states
`(i, u, c, s)`: the input `i`, a unary counter `u` of length `k`, the context and the loop state.
A guarded step drops one counter bit and advances `s`, but only when the new state respects the
size bound; the guard never fires on the states the loop reaches, and it bounds the encoding of
every iterate of every state, as the bounded iteration theorem requires.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding

variable {ι α β γ σ : Type} [BitstringEncoding ι] [BitstringEncoding α] [BitstringEncoding β]
  [BitstringEncoding γ] [BitstringEncoding σ]

-- The guarded loop step on states `(i, u, c, s)` with a unary counter `u`.
private def guardStep (step : γ × σ → σ) (p : Polynomial ℕ) (t : ι × List Bool × γ × σ) :
    ι × List Bool × γ × σ :=
  if t.2.1.isEmpty then t
  else if decide ((bitEncode (step (t.2.2.1, t.2.2.2))).length ≤ p.eval (bitEncode t.1).length)
  then (t.1, t.2.1.tail, t.2.2.1, step (t.2.2.1, t.2.2.2))
  else t

private theorem poly_guardStep [Decodable ι] [Decodable γ] [Decodable σ] {step : γ × σ → σ}
    (hstep : IsPolyTime step) (p : Polynomial ℕ) : IsPolyTime (guardStep (ι := ι) step p) := by
  have h1 : IsPolyTime fun t : ι × List Bool × γ × σ => t.1 := polyFst isPolyTime_id
  have hu : IsPolyTime fun t : ι × List Bool × γ × σ => t.2.1 := polyFst (polySnd isPolyTime_id)
  have hc : IsPolyTime fun t : ι × List Bool × γ × σ => t.2.2.1 :=
    polyFst (polySnd (polySnd isPolyTime_id))
  have hs : IsPolyTime fun t : ι × List Bool × γ × σ => t.2.2.2 :=
    polySnd (polySnd (polySnd isPolyTime_id))
  have hn : IsPolyTime fun t : ι × List Bool × γ × σ => step (t.2.2.1, t.2.2.2) :=
    IsPolyTime.comp (polyProd hc hs) hstep
  exact polyIf (polyListIsEmpty hu) isPolyTime_id
    (polyIf (polyEncodingLengthLe hn h1 p)
      (polyProd h1 (polyProd (polyListTail hu) (polyProd hc hn))) isPolyTime_id)

omit [BitstringEncoding γ] in
private theorem guardStep_run (step : γ × σ → σ) (p : Polynomial ℕ) (i : ι) (c : γ) (s₀ : σ)
    (k : ℕ) (hsb : ∀ j ≤ k,
      (bitEncode ((fun s => step (c, s))^[j] s₀)).length ≤ p.eval (bitEncode i).length) :
    ∀ m j, m + j = k → ∀ N, m ≤ N →
      (guardStep step p)^[N] (i, List.replicate m false, c, (fun s => step (c, s))^[j] s₀) =
        (i, [], c, (fun s => step (c, s))^[k] s₀) := by
  intro m
  induction m with
  | zero =>
    intro j hj N _
    obtain rfl : j = k := by omega
    exact Function.iterate_fixed (by simp [guardStep]) N
  | succ m ih =>
    intro j hj N hN
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have hb := hsb (j + 1) (by omega)
    rw [Function.iterate_succ_apply'] at hb
    have hg : guardStep step p (i, List.replicate (m + 1) false, c,
        (fun s => step (c, s))^[j] s₀) =
        (i, List.replicate m false, c, (fun s => step (c, s))^[j + 1] s₀) := by
      simp only [guardStep, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true,
        ite_false, hb, decide_true, ite_true, List.tail_cons, Function.iterate_succ_apply']
    rw [hg]
    exact ih (j + 1) (by omega) N (by omega)

omit [BitstringEncoding γ] in
private theorem guardStep_run₀ (step : γ × σ → σ) (p : Polynomial ℕ) (i : ι) (c : γ) (s₀ : σ)
    (k : ℕ) (hsb : ∀ j ≤ k,
      (bitEncode ((fun s => step (c, s))^[j] s₀)).length ≤ p.eval (bitEncode i).length)
    (N : ℕ) (hN : k ≤ N) :
    (guardStep step p)^[N] (i, List.replicate k false, c, s₀) =
      (i, [], c, (fun s => step (c, s))^[k] s₀) := by
  simpa using guardStep_run step p i c s₀ k hsb k 0 rfl N hN

-- Every iterate of the guarded step keeps the input and the context, shortens the counter and
-- keeps the loop state within the bound or unchanged.
omit [BitstringEncoding γ] in
private theorem guardStep_inv (step : γ × σ → σ) (p : Polynomial ℕ) (t : ι × List Bool × γ × σ) :
    ∀ j, ((guardStep step p)^[j] t).1 = t.1 ∧ ((guardStep step p)^[j] t).2.2.1 = t.2.2.1 ∧
      (bitEncode ((guardStep step p)^[j] t).2.1).length ≤ (bitEncode t.2.1).length ∧
      (bitEncode ((guardStep step p)^[j] t).2.2.2).length ≤
        (bitEncode t.2.2.2).length + p.eval (bitEncode t.1).length := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize (guardStep step p)^[j] t = t' at ih ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ih
    unfold guardStep
    split_ifs with he hle
    · exact ⟨h1, h2, h3, h4⟩
    · dsimp only
      refine ⟨h1, h2, (length_bitEncode_tail_le _).trans h3, ?_⟩
      simp only [decide_eq_true_eq] at hle
      rw [h1] at hle
      omega
    · exact ⟨h1, h2, h3, h4⟩

private theorem guardStep_length (step : γ × σ → σ) (p : Polynomial ℕ)
    (t : ι × List Bool × γ × σ) (j : ℕ) :
    (bitEncode ((guardStep step p)^[j] t)).length ≤
      (bitEncode t).length + p.eval (bitEncode t.1).length := by
  obtain ⟨h1, h2, h3, h4⟩ := guardStep_inv step p t j
  generalize (guardStep step p)^[j] t = T at h1 h2 h3 h4 ⊢
  rw [length_bitEncode_prod T, length_bitEncode_prod T.2, length_bitEncode_prod T.2.2,
    length_bitEncode_prod t, length_bitEncode_prod t.2, length_bitEncode_prod t.2.2, h1, h2]
  omega

-- The guarded loop with a polynomially bounded count is polynomial-time, whatever the states.
private theorem poly_guardedLoop [Decodable ι] [Decodable γ] [Decodable σ] {ctx : ι → γ}
    {init : ι → σ} {k : ι → ℕ} {step : γ × σ → σ} (hctx : IsPolyTime ctx)
    (hinit : IsPolyTime init) (hk : IsPolyTime k) (hstep : IsPolyTime step) (pk : Polynomial ℕ)
    (hkb : ∀ i, k i ≤ pk.eval (bitEncode i).length) (ps : Polynomial ℕ) :
    IsPolyTime fun i => ((guardStep step ps)^[(bitEncode
      (i, List.replicate (k i) false, ctx i, init i)).length + 1]
        (i, List.replicate (k i) false, ctx i, init i)).2.2.2 := by
  have hF : IsPolyTime (guardStep (ι := ι) step ps) := poly_guardStep hstep ps
  have hit := hF.iterate_of_length_bound (Polynomial.X + ps) (by
    intro t j _
    have h := guardStep_length step ps t j
    have hm : (bitEncode t.1).length ≤ (bitEncode t).length := by
      rw [length_bitEncode_prod]; omega
    have := TM2Composition.eval_mono ps hm
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega)
  have ht0 : IsPolyTime fun i => (i, List.replicate (k i) false, ctx i, init i) :=
    polyProd isPolyTime_id
      (polyProd (polyListReplicate hk (isPolyTime_const false) pk hkb) (polyProd hctx hinit))
  exact polySnd (polySnd (polySnd (IsPolyTime.comp ht0 hit)))

-- On an input whose states respect the bound, the guarded loop computes the loop.
private theorem guardedLoop_eq (step : γ × σ → σ) (ps : Polynomial ℕ) (i : ι) (c : γ) (s₀ : σ)
    (k : ℕ) (hsb : ∀ j ≤ k,
      (bitEncode ((fun s => step (c, s))^[j] s₀)).length ≤ ps.eval (bitEncode i).length) :
    ((guardStep step ps)^[(bitEncode (i, List.replicate k false, c, s₀)).length + 1]
      (i, List.replicate k false, c, s₀)).2.2.2 = (fun s => step (c, s))^[k] s₀ := by
  rw [guardStep_run₀ step ps i c s₀ k hsb]
  rw [length_bitEncode_prod, length_bitEncode_prod,
    PolynomialEncoding.FrameLoop.length_bitEncode_bits,
    List.length_replicate]
  omega

/-- **Bounded loops with a context are polynomial-time.** Let $\iota$, $\gamma$ and $\sigma$ be
polynomial-time decodable types with canonical encodings $e$. Let $c : \iota \to \gamma$,
$s_0 : \iota \to \sigma$, $k : \iota \to \mathbb{N}$ and $\mathrm{step} : \gamma \times \sigma \to
\sigma$ be polynomial-time computable, and write $T_i(s) = \mathrm{step}(c(i), s)$. Suppose there
are polynomials $p_k$ and $p_s$ with natural coefficients such that, for every $i \in \iota$,
$k(i) \le p_k(|e(i)|)$ and $|e(T_i^{j}(s_0(i)))| \le p_s(|e(i)|)$ for every $j \le k(i)$. Then the
map $i \mapsto T_i^{k(i)}(s_0(i))$ is polynomial-time computable. -/
theorem polyIterate [Decodable ι] [Decodable γ] [Decodable σ] {ctx : ι → γ} {init : ι → σ}
    {k : ι → ℕ} {step : γ × σ → σ} (hctx : IsPolyTime ctx) (hinit : IsPolyTime init)
    (hk : IsPolyTime k) (hstep : IsPolyTime step) (pk : Polynomial ℕ)
    (hkb : ∀ i, k i ≤ pk.eval (bitEncode i).length) (ps : Polynomial ℕ)
    (hsb : ∀ i, ∀ j ≤ k i,
      (bitEncode ((fun s => step (ctx i, s))^[j] (init i))).length ≤
        ps.eval (bitEncode i).length) :
    IsPolyTime fun i => (fun s => step (ctx i, s))^[k i] (init i) := by
  convert poly_guardedLoop hctx hinit hk hstep pk hkb ps using 2 with i
  exact (guardedLoop_eq step ps i (ctx i) (init i) (k i) (hsb i)).symm

omit [BitstringEncoding β] [BitstringEncoding γ] [BitstringEncoding σ] in
private theorem foldStep_run {f : γ × σ × β → σ} (c : γ) (d : β) :
    ∀ (j : ℕ) (l : List β) (acc : σ), j ≤ l.length →
      (fun s : List β × σ => (s.1.tail, f (c, s.2, s.1.headD d)))^[j] (l, acc) =
        (l.drop j, (l.take j).foldl (fun acc b => f (c, acc, b)) acc) := by
  intro j
  induction j with
  | zero => intro l acc _; rfl
  | succ j ih =>
    intro l acc hj
    cases l with
    | nil => simp at hj
    | cons b l =>
      rw [Function.iterate_succ_apply]
      simpa using ih l (f (c, acc, b)) (by simpa using hj)

/-- **Bounded left folds with a context are polynomial-time.** Let $\alpha$, $\beta$, $\gamma$
and $\sigma$ be polynomial-time decodable types with canonical encodings $e$, and let
$c : \alpha \to \gamma$, $l : \alpha \to \mathrm{List}\ \beta$, $s_0 : \alpha \to \sigma$ and
$f : \gamma \times \sigma \times \beta \to \sigma$ be polynomial-time computable. Suppose there is
a polynomial $p$ with natural coefficients such that, for every $a$ and every $j \le |l(a)|$, the
fold of $(s, b) \mapsto f(c(a), s, b)$ from $s_0(a)$ over the first $j$ elements of $l(a)$ has
encoding length at most $p(|e(a)|)$. Then the map sending $a$ to the fold over all of $l(a)$ is
polynomial-time computable. -/
theorem polyFoldl [Decodable α] [Decodable β] [Decodable γ] [Decodable σ] {c : α → γ}
    {l : α → List β} {init : α → σ} {f : γ × σ × β → σ} (hc : IsPolyTime c)
    (hl : IsPolyTime l) (hinit : IsPolyTime init) (hf : IsPolyTime f) (p : Polynomial ℕ)
    (hsb : ∀ a, ∀ j ≤ (l a).length,
      (bitEncode (((l a).take j).foldl (fun acc b => f (c a, acc, b)) (init a))).length ≤
        p.eval (bitEncode a).length) :
    IsPolyTime fun a => (l a).foldl (fun acc b => f (c a, acc, b)) (init a) := by
  obtain ⟨d⟩ := Decodable.nonempty (α := β)
  obtain ⟨q, hq⟩ := polyLengthBound hl
  have hstep : IsPolyTime fun t : γ × List β × σ => (t.2.1.tail, f (t.1, t.2.2, t.2.1.headD d)) :=
    polyProd (polyListTail (polyFst (polySnd isPolyTime_id)))
      (IsPolyTime.comp (polyProd (polyFst isPolyTime_id) (polyProd (polySnd (polySnd isPolyTime_id))
        (polyListHeadD (polyFst (polySnd isPolyTime_id)) d))) hf)
  have h := polySnd (polyIterate (ι := α) (ctx := c) (init := fun a => (l a, init a))
    (k := fun a => (l a).length) hc (polyProd hl hinit) (polyListLength hl) hstep q
    (fun a => (length_le_length_bitEncode (l a)).trans (hq a)) (Polynomial.C 2 * q + 1 + p)
    (fun a j hj => by
      rw [foldStep_run (c a) d j (l a) (init a) hj, length_bitEncode_prod]
      have h1 := (length_bitEncode_drop_le (l a) j).trans (hq a)
      have h2 := hsb a j hj
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
      omega))
  convert h using 2 with a
  rw [foldStep_run (c a) d _ (l a) (init a) le_rfl, List.take_length]

end Cslib.Complexity.PolyTimeKit
