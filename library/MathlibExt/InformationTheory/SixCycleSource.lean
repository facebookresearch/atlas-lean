/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import MathlibExt.InformationTheory.PrefixFree
import MathlibExt.InformationTheory.ShannonSourceCoding
import Mathlib.InformationTheory.Coding.PrefixFree
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Compression of the two-color six-cycle walk

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the optimal compression rate, suggesting a reduced state diagram. Here the rate is obtained from an explicit prefix code for arrival colors, with exact finite-block masses and entropy at a known start.
-/

public section

namespace InformationTheory.SixCycle

open Finset Real Filter Topology
open scoped ENNReal

/-- **Color of a cycle vertex.**
The six vertices are numbered in cyclic order. Positions zero through two have color false;
the other three have color true.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131. -/
@[expose] def color (v : Fin 6) : Bool := decide (3 ≤ v.val)

/-- **Boundary versus interior.**
At a boundary vertex exactly one of the two neighbors has the opposite color. Vertices one
and four are interiors; both of their neighbors have the same color as the current vertex.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131 (state reduction). -/
@[expose] def boundary (v : Fin 6) : Bool := decide (v ≠ 1 ∧ v ≠ 4)

private noncomputable def mix {A : Type*} (p q : PMF A) : PMF A :=
  (PMF.uniformFintype Bool).bind (fun b ↦ if b then p else q)

private lemma mix_real {A : Type*} (p q : PMF A) (x : A) :
    (mix p q x).toReal = ((p x).toReal + (q x).toReal) / 2 := by
  rw [mix, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.uniformFintype_apply, Fintype.card_bool]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (p.apply_ne_top _))
    (ENNReal.mul_ne_top (by norm_num) (q.apply_ne_top _))]
  simp [ENNReal.toReal_mul]; ring

/-- **Finite output law of the six-state walk.**
For $t$ steps starting at the known vertex $v$, choose either neighbor $v+1$ or $v-1$ modulo
six with equal probability at each move. Emit the arrival color and continue from that actual
neighbor. The PMF is on the $t$ emitted bits, not the hidden directions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, specifies emitting the current color before moving from the known start. Here the PMF records the next $t$ arrival colors instead, omitting the known initial color; the finite-block indexing differs. -/
noncomputable def law : (t : ℕ) → Fin 6 → PMF (Fin t → Bool)
  | 0, _ => PMF.pure (fun _ ↦ false)
  | t + 1, v => mix ((law t (v + 1)).map (Fin.cons (color (v + 1))))
      ((law t (v - 1)).map (Fin.cons (color (v - 1))))

/-- **Update from an observed bit.**
Given old color $c$, boundary flag $b$, and next observed color $d$, a change in color leaves
the walk at a boundary, as does a departure from an interior.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, suggests reducing the state diagram. The deterministic update of the boundary flag from the old status and observed color is defined here. -/
@[expose] def afterBit (c b d : Bool) : Bool := !b || (d != c)

/-- **Observer update agrees with the true next state.**
From a known six-cycle vertex $v$, let $u$ be either neighbor. Its boundary status is
recoverable from the old color, the old status, and the next color: interiors return to the
boundary and a boundary stays there exactly on a color change. Interior moves preserve color.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, hints at state reduction; here the
two-state status update is proved correct along each possible move. -/
theorem step_status (v u : Fin 6) (hu : u = v + 1 ∨ u = v - 1) :
    boundary u = (!boundary v || (color u != color v)) ∧
      (boundary v = false → color u = color v) := by
  revert v u; decide

/-- **Boundary-bit encoding.**
For $t$ forthcoming colors $w$, with current color $c$ and current boundary flag $b$, write
the next color only if $b$ is true. Update the flag from the observed colors. Applied from a
known start to a possible word, its length counts precisely the boundary departures.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the optimal rate without specifying a code. Here the encoder emits only on departures from boundary states and counts their number. -/
@[expose] def encode : (t : ℕ) → Bool → Bool → (Fin t → Bool) → List Bool
  | 0, _, _, _ => []
  | t + 1, c, b, w =>
    let s := encode t (w 0) (afterBit c b (w 0)) (Fin.tail w)
    if b then w 0 :: s else s

private def feasible : (t : ℕ) → Bool → Bool → (Fin t → Bool) → Bool
  | 0, _, _, _ => true
  | t + 1, c, b, w => (b || (w 0 == c)) && feasible t (w 0) (afterBit c b (w 0)) (Fin.tail w)

private lemma cons_mass {t : ℕ} (p : PMF (Fin t → Bool)) (c d : Bool) (w : Fin t → Bool) :
    (p.map (Fin.cons (α := fun _ : Fin (t + 1) ↦ Bool) c)) (Fin.cons d w) =
      if d = c then p w else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  by_cases h : d = c <;> simp [Fin.cons_inj, h]

private lemma masses (t : ℕ) (v : Fin 6) (w : Fin t → Bool) :
    (law t v w).toReal = if feasible t (color v) (boundary v) w then
      (1 / 2 : ℝ) ^ (encode t (color v) (boundary v) w).length else 0 := by
  induction t generalizing v with
  | zero => simp [law, feasible, encode, PMF.pure_apply, Subsingleton.elim w (fun _ ↦ false)]
  | succ t ih =>
    obtain ⟨⟨d, u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Bool)).surjective w
    simp only [Fin.consEquiv_apply, law, mix_real, cons_mass, feasible, encode, Fin.cons_zero,
      Fin.tail_cons, apply_ite ENNReal.toReal, ENNReal.toReal_zero, ih]
    fin_cases v <;> cases d <;> norm_num [color, boundary, afterBit, pow_succ] <;>
      simp +decide <;> split <;> ring


/-- **Exact dyadic mass on the support.**
For any fixed six-cycle start $v$, a supported $t$-step color word encoded with length $L$
has probability $2^{-L}$. The assertion uses the actual six-state walk PMF.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for an asymptotic compression rate. The mass $2^{-L}$ for each supported arrival-color word at fixed horizon and start is proved here. -/
theorem mass_eq {t : ℕ} (v : Fin 6) (w : Fin t → Bool) (hw : w ∈ (law t v).support) :
    (law t v w).toReal = (1 / 2 : ℝ) ^ (encode t (color v) (boundary v) w).length := by
  have hp := ENNReal.toReal_pos ((law t v).mem_support_iff w |>.mp hw) ((law t v).apply_ne_top _)
  rw [masses] at hp ⊢
  split <;> simp_all

/-- **Parsing a fixed number of source symbols.**
Given the remaining horizon $t$, the current color $c$, and status $b$, consume one coded bit
at a boundary and none at an interior. Return the reconstructed color word and unconsumed
suffix, or `none` if a required coded bit is missing.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks to compute the optimal rate. The fixed-horizon parser consuming a bit only at a boundary, with failure on a short input, is defined here. -/
@[expose] def parse : (t : ℕ) → Bool → Bool → List Bool → Option ((Fin t → Bool) × List Bool)
  | 0, _, _, s => some (fun _ ↦ false, s)
  | t + 1, c, b, s => do
    let (d, rest) ← if b then s.head?.map (fun d ↦ (d, s.tail)) else some (c, s)
    let (u, tail) ← parse t d (afterBit c b d) rest
    return (Fin.cons d u, tail)

private theorem parse_append (t : ℕ) (c b : Bool) (w : Fin t → Bool) (s : List Bool)
    (hw : feasible t c b w = true) : parse t c b (encode t c b w ++ s) = some (w, s) := by
  induction t generalizing c b s with
  | zero => simp [parse, encode, Subsingleton.elim w (fun _ ↦ false)]
  | succ t ih =>
    obtain ⟨⟨d, u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Bool)).surjective w
    cases b
    · have h : d = c ∧ feasible t d true u = true := by
        simpa [Fin.consEquiv_apply, feasible, afterBit] using hw
      obtain ⟨rfl, hv⟩ := h
      simp [parse, encode, Fin.consEquiv_apply, afterBit, ih d true u s hv]
    · have h : feasible t d (d != c) u = true := by
        simpa [Fin.consEquiv_apply, feasible, afterBit] using hw
      simp [parse, encode, Fin.consEquiv_apply, afterBit, ih d (d != c) u s h]

/-- **Prefix parsing on every reachable word.**
Fix $v$, a horizon of $t$ moves, and any output word $w$ of positive mass. Parsing its binary
encoding followed by an arbitrary suffix $s$ recovers $w$ and leaves $s$ intact.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, suggests compression via a reduced state diagram. Recovery of every supported word while preserving an arbitrary trailing bit string is a finite parser guarantee proved here. -/
theorem parse_encode {t : ℕ} (v : Fin 6) (w : Fin t → Bool) (hw : w ∈ (law t v).support)
    (s : List Bool) :
    parse t (color v) (boundary v) (encode t (color v) (boundary v) w ++ s) = some (w, s) := by
  apply parse_append
  have hp := ENNReal.toReal_pos ((law t v).mem_support_iff w |>.mp hw) ((law t v).apply_ne_top _)
  rw [masses] at hp; split at hp <;> simp_all

/-- **Prefix-free code on the source support.**
At fixed horizon $t$ and fixed six-cycle start $v$, no codeword for one possible color sequence
is a prefix of the codeword for another possible sequence.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the optimal rate.
Prefix-freeness on the fixed-start, fixed-horizon support is a property of the particular code
proved here. -/
theorem prefix_free (t : ℕ) (v : Fin 6) : MathlibExt.InformationTheory.IsPrefixFree
    (fun w : (law t v).support ↦ encode t (color v) (boundary v) w.val) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hne ⟨s, hs⟩
  have h := parse_encode v x hx s
  rw [hs] at h
  have h' := parse_encode v y hy []
  simp only [List.append_nil] at h'
  exact hne (Subtype.ext (congrArg Prod.fst (Option.some.inj (h.symm.trans h'))))

/-- **Mean code length equals block entropy in bits.**
For every fixed starting vertex and finite horizon, the expected number of coded bits for
the emitted color word equals its Shannon entropy in base two, including the zero-step case.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for a rate; here the expected prefix length is shown to equal Shannon entropy in bits at every finite horizon, including zero, for the arrival-color convention. -/
theorem expected_length (t : ℕ) (v : Fin 6) :
    (law t v).expect (fun w ↦ ((encode t (color v) (boundary v) w).length : ℝ)) =
      shannonEntropy (law t v) := by
  rw [PMF.expect_eq_sum, shannonEntropy, sum_div]
  apply sum_congr rfl; intro w _
  by_cases hw : w ∈ (law t v).support
  · let L := (encode t (color v) (boundary v) w).length
    have he : log (law t v w).toReal = -(L : ℝ) * log 2 := by
      rw [mass_eq v w hw, one_div, log_pow, log_inv]; ring
    rw [negMulLog, he]; dsimp [L]; field_simp
  · rw [((law t v).mem_support_iff w).not.mp hw |> not_not.mp]; simp

private lemma expect_step {t : ℕ} (v : Fin 6) (g : (Fin (t + 1) → Bool) → ℝ) :
    (law (t + 1) v).expect g =
      ((law t (v + 1)).expect (fun w ↦ g (Fin.cons (color (v + 1)) w)) +
       (law t (v - 1)).expect (fun w ↦ g (Fin.cons (color (v - 1)) w))) / 2 := by
  have avg {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      (p q : PMF A) (f : A → ℝ) : (mix p q).expect f = (p.expect f + q.expect f) / 2 := by
    simp only [PMF.expect_eq_sum, mix_real, ← sum_add_distrib, sum_div]
    apply sum_congr rfl; intro x _; ring
  rw [law, avg, PMF.expect_map, PMF.expect_map]; rfl

private noncomputable def flag (v : Fin 6) : ℝ := if boundary v then 1 else 0

private lemma avg_affine (v : Fin 6) (a d : ℝ) :
    ((a + (flag (v + 1) - 2 / 3) * d) + (a + (flag (v - 1) - 2 / 3) * d)) / 2 =
      a + (flag v - 2 / 3) * (-1 / 2) * d := by
  have h : (flag (v + 1) + flag (v - 1)) / 2 = 1 - flag v / 2 := by
    fin_cases v <;> norm_num [flag, boundary]; simp +decide
  linear_combination d * h

/-- **Boundary flag after a color history.**
From a known color $c$ and boundary flag $b$, update the flag after each of $t$ observed
colors. Each update is the true vertex update on a walk, by `step_status`.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, suggests a smaller state diagram. The
iterated boundary flag inferred from a finite arrival-color history is defined here. -/
def endFlag : (t : ℕ) → Bool → Bool → (Fin t → Bool) → Bool
  | 0, _, b, _ => b
  | t + 1, c, b, w => endFlag t (w 0) (afterBit c b (w 0)) (Fin.tail w)

/-- **Boundary probability from a specified start.**
For the fair six-cycle walk started at $v$, take the probability that the status after $t$
moves is boundary. It is the expectation of the zero-one flag computed from the emitted word.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, specifies the fair walk. Boundary occupancy after a known start and $t$ moves is an auxiliary probability defined here to compute finite entropy. -/
noncomputable def boundaryProb (t : ℕ) (v : Fin 6) : ℝ :=
  (law t v).expect (fun w ↦ if endFlag t (color v) (boundary v) w then 1 else 0)

/-- **Transient boundary law.**
Write $b=1$ for a boundary start and $b=0$ for an interior start. After $t$ fair steps the
boundary probability is $2/3+(b-2/3)(-1/2)^t$, valid also at time zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the compression rate. Here the exact transient boundary probability $2/3+(b-2/3)(-1/2)^t$ is derived, without a stationary-start assumption. -/
theorem boundaryProb_eq (t : ℕ) (v : Fin 6) :
    boundaryProb t v = 2 / 3 + ((if boundary v then 1 else 0) - 2 / 3) * (-1 / 2) ^ t := by
  change _ = 2 / 3 + (flag v - 2 / 3) * (-1 / 2) ^ t
  induction t generalizing v with
  | zero =>
    calc boundaryProb 0 v = flag v := PMF.expect_const (law 0 v) (flag v)
         _ = _ := by ring
  | succ t ih =>
    have hL := (step_status v _ (Or.inl rfl)).1
    have hR := (step_status v _ (Or.inr rfl)).1
    rw [boundaryProb, expect_step]
    simp only [endFlag, Fin.cons_zero, Fin.tail_cons, afterBit, ← hL, ← hR]
    change (boundaryProb t (v + 1) + boundaryProb t (v - 1)) / 2 = _
    rw [ih, ih, avg_affine, pow_succ]; ring

/-- **One-step boundary recurrence.**
From any fixed initial vertex, if the boundary probability after $t$ moves is $p$, then after
the next move it is $1-p/2$. The initial probability is either zero or one, not necessarily
its equilibrium value.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, specifies the fair six-cycle. The
recurrence $p_{t+1}=1-p_t/2$ for boundary occupancy is derived here from the two kinds of
vertices. -/
theorem boundaryProb_succ (t : ℕ) (v : Fin 6) :
    boundaryProb (t + 1) v = 1 - boundaryProb t v / 2 := by
  rw [boundaryProb_eq, boundaryProb_eq, pow_succ]; ring

/-- **Exact finite-block entropy.**
For $t$ arrival colors of the six-cycle walk from fixed vertex $v$, let $b$ indicate that $v$
is a boundary. The entropy in bits is $2t/3+(b-2/3)(2/3)(1-(-1/2)^t)$. The correction term
retains the effect of the known initial state.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the optimal rate, not a finite-block entropy formula. Here the exact bit entropy includes a start-dependent transient for $t$ arrival colors. -/
theorem block_entropy (t : ℕ) (v : Fin 6) : shannonEntropy (law t v) =
    t * (2 / 3) + ((if boundary v then (1 : ℝ) else 0) - 2 / 3) *
      ((2 / 3) * (1 - (-1 / 2) ^ t)) := by
  change _ = t * (2 / 3) + (flag v - 2 / 3) * _
  induction t generalizing v with
  | zero => simp [law, shannonEntropy_pure]
  | succ t ih =>
    have step (u : Fin 6) (hu : u = v + 1 ∨ u = v - 1) :
        (law t u).expect (fun w ↦ ((encode (t + 1) (color v) (boundary v)
          (Fin.cons (color u) w)).length : ℝ)) = flag v + shannonEntropy (law t u) := by
      have he : (fun w ↦ ((encode (t + 1) (color v) (boundary v)
          (Fin.cons (color u) w)).length : ℝ)) =
          (fun _ ↦ flag v) + fun w ↦ ((encode t (color u) (boundary u) w).length : ℝ) := by
        funext w
        simp only [encode, Fin.cons_zero, Fin.tail_cons, afterBit, ← (step_status v u hu).1]
        cases h : boundary v <;> simp [flag, h, add_comm]
      rw [he, PMF.expect_add, PMF.expect_const, expected_length]
    rw [← expected_length, expect_step, step _ (Or.inl rfl), step _ (Or.inr rfl), ih, ih]
    simp only [Nat.cast_succ, pow_succ]
    linear_combination ((2 / 3) * (1 - (-1 / 2 : ℝ) ^ t)) * (avg_affine v 0 1)

/-- **Entropy counts expected boundary departures.**
Given the starting vertex $v$, the Shannon entropy of the first $t$ arrival colors equals the
sum, over departure times from zero to $t-1$, of the probabilities of being at a boundary.
The empty sum applies at horizon zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the optimal rate. Here the finite arrival-block entropy in bits is identified with the sum of boundary-departure probabilities. -/
theorem entropy_eq_boundary_sum (t : ℕ) (v : Fin 6) :
    shannonEntropy (law t v) = ∑ j ∈ range t, boundaryProb j v := by
  induction t with
  | zero => simp [law, shannonEntropy_pure]
  | succ t ih => rw [sum_range_succ, ← ih, block_entropy, block_entropy, boundaryProb_eq,
                    pow_succ, Nat.cast_succ]; ring

/-- **Two-thirds of a bit per source symbol.**
For each fixed initial vertex, the block entropy in bits divided by the number of moves
tends to $2/3$. The boundary-bit prefix encoder attains this limit in expected length per
arrival color; no independence or stationary initialization of the colors is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the compression rate. Here the answer $2/3$ is proved for each fixed initial vertex and attained by the constructed prefix encoder in limiting expected length per arrival color. -/
theorem entropy_rate (v : Fin 6) :
    Tendsto (fun t : ℕ ↦ shannonEntropy (law t v) / t) atTop (𝓝 (2 / 3)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(-1 / 2 : ℝ)| < 1)
  have corr := (tendsto_const_nhds (x := (flag v - 2 / 3)) |>.mul
    (tendsto_const_nhds (x := (2 / 3 : ℝ)) |>.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hpow)))
  have h := (tendsto_const_nhds (x := (2 / 3 : ℝ))).add
    (corr.div_atTop tendsto_natCast_atTop_atTop)
  apply (show Tendsto _ _ (𝓝 (2 / 3 : ℝ)) by simpa using h).congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [block_entropy, add_div]; dsimp [flag]; field_simp

/-- **Optimal expected length among binary prefix codes.**
Fix a start $v$ and a horizon $t$. Any binary code that is prefix-free on the supported
color words has expected bit length at least their entropy. Together with `expected_length`
and `prefix_free`, this is a finite-block optimum, not a general source-coding theorem.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the optimal compression rate. Here the dyadic path masses also give optimality among binary prefix codes at each fixed horizon and start, not just in the limit. -/
theorem optimal (t : ℕ) (v : Fin 6) (f : (Fin t → Bool) → List Bool)
    (hf : MathlibExt.InformationTheory.IsPrefixFree (fun x : (law t v).support ↦ f x.val)) :
    shannonEntropy (law t v) ≤ (law t v).expect (fun w ↦ ((f w).length : ℝ)) := by
  classical
  let P := law t v
  let C (x : P.support) := f x.val
  have sums (g : (Fin t → Bool) → ℝ) (hg : ∀ x ∉ P.support, g x = 0) :
      ∑ x : P.support, g x = ∑ x, g x := by
    rw [← sum_subtype (univ.filter fun x ↦ x ∈ P.support) (by simp) g]
    exact sum_filter_of_ne fun x _ h ↦ by_contra fun hx ↦ h (hg x hx)
  have off (x) (hx : x ∉ P.support) : (P x).toReal = 0 := by
    simp [not_not.mp ((P.mem_support_iff x).not.mp hx)]
  have pos (x : P.support) :=
    ENNReal.toReal_pos ((P.mem_support_iff _).mp x.property) (P.apply_ne_top _)
  have total : ∑ x : P.support, (P x.val).toReal = 1 := by
    have h := P.tsum_coe
    rw [tsum_fintype] at h
    rw [sums _ off, ← ENNReal.toReal_sum (fun x _ ↦ P.apply_ne_top x), h, ENNReal.toReal_one]
  change shannonEntropy P ≤ P.expect _
  rw [shannonEntropy, PMF.expect_eq_sum, ← sums _ (fun x h ↦ by simp [off x h]),
    ← sums (fun w ↦ (P w).toReal * _) (fun x h ↦ by simp [off x h])]
  by_cases he : [] ∈ Set.range C
  · obtain ⟨u, hu⟩ := he
    have hall (x : P.support) : x = u := hf.eq_of_mem_nil hu x
    let : Unique P.support := ⟨⟨u⟩, hall⟩
    rw [Fintype.sum_unique] at total
    simp only [Fintype.sum_unique, total, negMulLog_one, zero_div, one_mul, Nat.cast_nonneg]
  · have hr : IsPrefixFree (Set.range C) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact congrArg C (hf.eq_of_isPrefix h)
    have h :=
      MathlibExt.InformationTheory.ShannonSourceCodingWanted.shannon_source_coding_lower_bound
      (fun x : P.support ↦ (P x.val).toReal) pos total (by decide : 2 ≤ Fintype.card Bool)
      C hf.injective (hr.isUniquelyDecodable he)
    simpa [C, negMulLog, neg_mul, sum_neg_distrib] using h

end InformationTheory.SixCycle
