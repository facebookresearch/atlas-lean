/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Conditional
public import CSLibExt.Computability.Kolmogorov.TimeBounded
public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomWord
public import CSLibExt.TheoryOfComputation.ProbabilisticTimeBoundedKolmogorovComplexity
import CSLibExt.Computability.Decidability.ContextFree
import CSLibExt.Computability.Kolmogorov.Incompressible
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Sandwich bounds for probabilistic time-bounded Kolmogorov complexity

Fix a machine `U` that takes a program `p`, an auxiliary string `y` and a read-only random string
`w`: a finite random-tape machine (`Cslib.Turing.RandomTapeTM`) on the input `1^|y| 0 y p` with the
word `w` on its random tape. Relative to `U`, for a time bound `t`:

* `pK^t(x | y)` (`pKGiven`) is the least `k` for which at least two thirds of the random strings
  `w` of length `t` have a program of length at most `k` that makes `U` print `x` within `t` steps;
* `rK^t(x | y)` (`rKGiven`) is the least length of one program that makes `U` print `x` within `t`
  steps for at least two thirds of the random strings `w` of length `t`;
* `K^t(x | y)` is `timeBoundedKGiven` for `U` with a blank random tape.

The time-unbounded conditional complexity `K(x | y)` is `KGiven V` for an optimal conditional
decompressor `V` (`IsOptimalConditional`).

`exists_pKGiven_sandwich`: if `U` is time-efficient universal (`IsTimeEfficientUniversal`), then
`pK^t` lies between the time-unbounded conditional complexity and both `rK^t` and `K^t`, up to
`O(log t)` below, and up to an additive constant and a polynomial change of the time bound above.
`exists_K_le_pKGiven_nil` is the lower bound for the unconditional complexity `K`.

That time-efficient universal machines and optimal conditional decompressors exist is not proved
here. `pKGiven_le_rKGiven` and `exists_partrec_KGiven_le_pKGiven`, the lower bound for a partial
recursive decompressor made for `U`, hold for every random-tape machine.

The lower bound describes `x`, given `y`, by `t` and by the index of `x` among the at most
`3 * 2^k` strings that programs of length at most `k` print for two thirds of the random strings.
The upper bound for `rK^t` holds without a change of program, and the one for `K^t` runs the
program on the machine that ignores its random tape.
-/

@[expose] public section

namespace Cslib.Kolmogorov

open Cslib.Turing (RandomTapeTM)
open Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted (publicRandomSuccessCount
  probabilisticTimeBoundedKolmogorovComplexity)

variable {k s : ℕ}

/-! ### Complexities relative to a random-tape machine -/

/-- **The timed interface of a random-tape machine.** For a random-tape machine $U$, a program
$p$, an auxiliary string $y$, a random string $w$ and a natural number $t$: the output of $U$
on the input $1^{|y|} 0 y p$ with $w$ on its random tape, if $U$ halts within $t$ steps, and no
value otherwise.

Source: derived here. -/
noncomputable def timedInterface (U : RandomTapeTM k s) (p y w : List Bool) (t : ℕ) :
    Option (List Bool) :=
  U.outputWithin (pairDescribe y p) w t

/-- **Conditional probabilistic time-bounded complexity relative to a machine.** For a random-tape
machine $U$, a natural number $t$ and binary strings $x$ and $y$, the complexity
$\mathrm{pK}^t(x \mid y)$ is the least $k$ such that, for at least two thirds of the binary strings
$w$ of length $t$, some program of length at most $k$, which may depend on $w$, makes $U$ print $x$
within $t$ steps on the auxiliary string $y$ and the random string $w$; it is infinite when there is
no such $k$. The machine $U$ is not required to be universal.

Source: derived here, as the conditional measure of
`probabilisticTimeBoundedKolmogorovComplexity` for the timed interface of $U$. -/
noncomputable def pKGiven (U : RandomTapeTM k s) (t : ℕ) (x y : List Bool) : ℕ∞ :=
  (probabilisticTimeBoundedKolmogorovComplexity (timedInterface U)).1.1 t x y

/-- **Conditional randomized time-bounded complexity relative to a machine.** For a random-tape
machine $U$, a natural number $t$ and binary strings $x$ and $y$, the complexity
$\mathrm{rK}^t(x \mid y)$ is the least length of a program $p$ such that, for at least two thirds of
the binary strings $w$ of length $t$, the program $p$ makes $U$ print $x$ within $t$ steps on the
auxiliary string $y$ and the random string $w$; it is infinite when there is no such $p$. One
program has to serve all these $w$. The machine $U$ is not required to be universal.

Source: S. Hirahara, R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, *A Duality Between One-Way
Functions and Average-Case Symmetry of Information*, STOC 2023, ECCC TR23-035, Section 2.1 (not
read; unverified). -/
noncomputable def rKGiven (U : RandomTapeTM k s) (t : ℕ) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : 2 * 2 ^ t ≤
    3 * Nat.card {w : Fin t → Bool // timedInterface U p y (List.ofFn w) t = some x}),
    (p.length : ℕ∞)

/-- **Time-efficient simulation.** A random-tape machine $U$ time-efficiently simulates a
random-tape machine $M$, whose numbers of work tapes and states may differ from those of $U$, when
there are a map $p \mapsto p'$ on programs, a natural number $c$ and a polynomial $q$ with natural
coefficients such that $|p'| \le |p| + c$ for every program $p$, and whenever $M$ prints $x$ within
$t$ steps on the program $p$, the auxiliary string $y$ and the random string $w$, then $U$ prints
$x$ within $q(|p| + |y| + t)$ steps on $p'$, the same $y$ and the same $w$. Nothing is asked of $U$
where $M$ does not halt.

Source: derived here. -/
def TimeEfficientlySimulates (U : RandomTapeTM k s) {k' s' : ℕ} (M : RandomTapeTM k' s') : Prop :=
  ∃ (compile : List Bool → List Bool) (c : ℕ) (q : Polynomial ℕ),
    (∀ p, (compile p).length ≤ p.length + c) ∧
    ∀ (p y w x : List Bool) (t : ℕ), timedInterface M p y w t = some x →
      timedInterface U (compile p) y w (q.eval (p.length + y.length + t)) = some x

/-- **Time-efficient universal machines.** A random-tape machine $U$ is time-efficient universal
when it time-efficiently simulates every random-tape machine $M$, with any numbers of work tapes
and states: programs grow by at most a constant, running times change by at most a polynomial in the
running time and the lengths of the program and the auxiliary string, and the output on the same
auxiliary string and the same random string is the same. The constant and the polynomial may
depend on $M$.

This is a property of $U$; that some machine has it is not proved here.

Source: derived here. -/
def IsTimeEfficientUniversal (U : RandomTapeTM k s) : Prop :=
  ∀ (k' s' : ℕ) (M : RandomTapeTM k' s'), TimeEfficientlySimulates U M

/-- **Unfolding the probabilistic complexity.** For a random-tape machine $U$, a natural number $t$
and binary strings $x$ and $y$, the complexity $\mathrm{pK}^t(x \mid y)$ is the infimum, in
$\mathbb{N} \cup \{\infty\}$, of the natural numbers $k$ for which at least two thirds of the binary
strings $w$ of length $t$ have a program of length at most $k$ that makes $U$ print $x$ within $t$
steps on $y$ and $w$.

Source: derived here. -/
theorem pKGiven_eq (U : RandomTapeTM k s) (t : ℕ) (x y : List Bool) :
    pKGiven U t x y = sInf {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧
      3 * publicRandomSuccessCount (timedInterface U) t k x y ≥ 2 * 2 ^ t} :=
  (probabilisticTimeBoundedKolmogorovComplexity (timedInterface U)).2.1 t x y

private theorem pKGiven_le {U : RandomTapeTM k s} {t : ℕ} {x y : List Bool} {n : ℕ}
    (h : 2 * 2 ^ t ≤ 3 * publicRandomSuccessCount (timedInterface U) t n x y) :
    pKGiven U t x y ≤ n := by
  rw [pKGiven_eq]
  exact sInf_le ⟨n, rfl, h⟩

private theorem le_pKGiven {U : RandomTapeTM k s} {t : ℕ} {x y : List Bool} {a : ℕ∞}
    (h : ∀ n : ℕ, 2 * 2 ^ t ≤ 3 * publicRandomSuccessCount (timedInterface U) t n x y → a ≤ n) :
    a ≤ pKGiven U t x y := by
  rw [pKGiven_eq]
  refine le_sInf ?_
  rintro _ ⟨n, rfl, hn⟩
  exact h n hn

private theorem primrec₂_pairDescribe : Primrec₂ pairDescribe := by
  have hones : Primrec fun n : ℕ ↦ List.replicate n true :=
    (Primrec.list_map Primrec.list_range (Primrec.const true).to₂).of_eq fun n ↦ by simp
  exact Primrec.list_append.comp (hones.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.list_cons.comp (Primrec.const false)
      (Primrec.list_append.comp Primrec.fst Primrec.snd))

private theorem card_bits (t : ℕ) : Nat.card (Fin t → Bool) = 2 ^ t := by
  simp

/-! ### Upper bounds -/

/-- **The probabilistic complexity is at most the randomized one.** For every random-tape machine
$U$, universal or not, every natural number $t$ and all binary strings $x$ and $y$,
$\mathrm{pK}^t(x \mid y) \le \mathrm{rK}^t(x \mid y)$.

Source: derived here. -/
theorem pKGiven_le_rKGiven (U : RandomTapeTM k s) (t : ℕ) (x y : List Bool) :
    pKGiven U t x y ≤ rKGiven U t x y := by
  refine le_iInf₂ fun p hp ↦ pKGiven_le (hp.trans (Nat.mul_le_mul_left 3 ?_))
  exact Nat.card_le_card_of_injective (fun w ↦ ⟨w.1, p, le_rfl, w.2⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- More time and more random bits keep the program of a random string successful. -/
private theorem timedInterface_append {U : RandomTapeTM k s} {p y x : List Bool} {t d : ℕ}
    (w : Fin t → Bool) (v : Fin d → Bool)
    (h : timedInterface U p y (List.ofFn w) t = some x) :
    timedInterface U p y (List.ofFn (Fin.append w v)) (t + d) = some x := by
  refine U.outputWithin_mono (Nat.le_add_right t d) (Eq.trans ?_ h)
  refine U.outputWithin_congr (fun _ _ ↦ rfl) fun i hi ↦ ?_
  rw [List.ofFn_fin_append, List.getElem?_append_left (by simpa using hi)]

/-- **More time does not increase the probabilistic complexity.** For every random-tape machine
$U$, all natural numbers $t \le t'$ and all binary strings $x$ and $y$,
$\mathrm{pK}^{t'}(x \mid y) \le \mathrm{pK}^t(x \mid y)$. The random strings grow with the time
bound, from length $t$ to length $t'$.

Source: derived here. -/
theorem pKGiven_antitone (U : RandomTapeTM k s) (x y : List Bool) :
    Antitone fun t : ℕ ↦ pKGiven U t x y := by
  intro t t' htt'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
  refine le_pKGiven fun n hn ↦ pKGiven_le ?_
  have hinj : Function.Injective fun q : {w : Fin t → Bool // ∃ p : List Bool, p.length ≤ n ∧
      timedInterface U p y (List.ofFn w) t = some x} × (Fin d → Bool) ↦
      (⟨Fin.append q.1.1 q.2, q.1.2.imp fun _ h ↦ ⟨h.1, timedInterface_append _ _ h.2⟩⟩ :
        {w : Fin (t + d) → Bool // ∃ p : List Bool, p.length ≤ n ∧
          timedInterface U p y (List.ofFn w) (t + d) = some x}) := by
    rintro ⟨⟨w, hw⟩, v⟩ ⟨⟨w', hw'⟩, v'⟩ h
    have h' := congrArg (fun q ↦ List.ofFn q.1) h
    simp only [List.ofFn_fin_append] at h'
    obtain ⟨h₁, h₂⟩ := List.append_inj h' (by simp)
    obtain rfl := List.ofFn_injective h₁
    obtain rfl := List.ofFn_injective h₂
    rfl
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, card_bits] at hcard
  calc 2 * 2 ^ (t + d) = 2 * 2 ^ t * 2 ^ d := by ring
    _ ≤ 3 * publicRandomSuccessCount (timedInterface U) t n x y * 2 ^ d :=
        Nat.mul_le_mul_right _ hn
    _ = 3 * (publicRandomSuccessCount (timedInterface U) t n x y * 2 ^ d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 3 hcard

/-- Within `t` steps only the first `t` letters of the program matter. -/
private theorem getElem?_pairDescribe_take (y p : List Bool) {t i : ℕ} (hi : i < t) :
    (pairDescribe y p)[i]? = (pairDescribe y (p.take t))[i]? := by
  have h : ∀ q, pairDescribe y q = (List.replicate y.length true ++ false :: y) ++ q := by
    simp [pairDescribe]
  rw [h, h]
  rcases lt_or_ge i (List.replicate y.length true ++ false :: y).length with hlt | hge
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [List.getElem?_append_right hge, List.getElem?_append_right hge,
      List.getElem?_take_of_lt (by omega)]

/-- **The probabilistic complexity is at most the deterministic one.** Let $U$ be a random-tape
machine that time-efficiently simulates the machine that acts as $U$ but ignores its random tape;
every time-efficient universal machine does. Then there are a natural number $c$ and a polynomial
$q$ with natural coefficients such that, for all binary strings $x$ and $y$ and every natural number
$t \ge |y|$, $\mathrm{pK}^{q(t)}(x \mid y) \le K^t(x \mid y) + c$, where $K^t(x \mid y)$ is the
conditional time-bounded Kolmogorov complexity relative to $U$ with a blank random tape and the
constant time bound $t$.

Source: derived here. -/
theorem exists_pKGiven_le_timeBoundedKGiven {U : RandomTapeTM k s}
    (hU : TimeEfficientlySimulates U U.ignoreRandom) :
    ∃ (c : ℕ) (q : Polynomial ℕ), ∀ (x y : List Bool) (t : ℕ), y.length ≤ t →
      pKGiven U (q.eval t) x y ≤ timeBoundedKGiven U.toBlankTM (fun _ ↦ t) x y + c := by
  obtain ⟨compile, c, q, hlen, hsim⟩ := hU
  refine ⟨c, q.comp (3 * Polynomial.X), fun x y t hy ↦ ?_⟩
  rw [timeBoundedKGiven_eq, ← tsub_le_iff_right]
  refine le_iInf₂ fun p hp ↦ tsub_le_iff_right.2 ?_
  have hrun : U.outputWithin (pairDescribe y (p.take t)) [] t = some x := by
    rw [← U.outputWithin_nil_eq_some_iff] at hp
    rw [← hp]
    exact U.outputWithin_congr (fun i hi ↦ (getElem?_pairDescribe_take y p hi).symm)
      fun _ _ ↦ rfl
  have hall : ∀ w, timedInterface U (compile (p.take t)) y w ((q.comp (3 * Polynomial.X)).eval t) =
      some x := fun w ↦ by
    refine U.outputWithin_mono ?_ (hsim (p.take t) y w x t
      ((U.outputWithin_ignoreRandom _ w t).trans hrun))
    rw [Polynomial.eval_comp]
    refine MetaMathlibExt.TM2Composition.eval_mono q ?_
    have := List.length_take_le t p
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  refine (pKGiven_le (n := (compile (p.take t)).length) ?_).trans ?_
  · have hcard : publicRandomSuccessCount (timedInterface U)
        ((q.comp (3 * Polynomial.X)).eval t) (compile (p.take t)).length x y =
        2 ^ (q.comp (3 * Polynomial.X)).eval t := by
      have : ∀ w : Fin ((q.comp (3 * Polynomial.X)).eval t) → Bool, ∃ p' : List Bool,
          p'.length ≤ (compile (p.take t)).length ∧ timedInterface U p' y (List.ofFn w)
            ((q.comp (3 * Polynomial.X)).eval t) = some x := fun w ↦ ⟨_, le_rfl, hall _⟩
      rw [publicRandomSuccessCount, Nat.card_congr (Equiv.subtypeUnivEquiv this), card_bits]
    rw [hcard]
    exact Nat.mul_le_mul_right _ (by decide)
  · have h := (hlen (p.take t)).trans (Nat.add_le_add_right (List.length_take_le' t p) c)
    exact_mod_cast h

/-! ### Enumerating strings -/

section Enumeration

open Cslib.Language.EncodedCFG (wordsOver mem_wordsOver primrec_wordsOver)

/-- The strings of length `n`, each once. -/
private def bitWords (n : ℕ) : List (List Bool) := wordsOver [false, true] n

private theorem mem_bitWords {n : ℕ} {x : List Bool} : x ∈ bitWords n ↔ x.length = n := by
  simp [bitWords, mem_wordsOver]

private theorem length_bitWords (n : ℕ) : (bitWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitWords, wordsOver, Function.iterate_succ_apply', ← wordsOver, ← bitWords,
      List.length_flatMap]
    simp [ih, pow_succ]

private theorem nodup_bitWords (n : ℕ) : (bitWords n).Nodup := by
  have h : (bitWords n).toFinset = stringsOfLength n := by
    ext x
    rw [List.mem_toFinset, mem_bitWords, mem_stringsOfLength]
  rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
  change (bitWords n).toFinset.card = (bitWords n).length
  rw [h, card_stringsOfLength, length_bitWords]

/-- The strings of length at most `n`. -/
private def shortWords (n : ℕ) : List (List Bool) :=
  (List.range (n + 1)).flatMap bitWords

private theorem mem_shortWords {n : ℕ} {x : List Bool} : x ∈ shortWords n ↔ x.length ≤ n := by
  simp [shortWords, mem_bitWords]

private theorem length_shortWords_lt (n : ℕ) : (shortWords n).length < 2 ^ (n + 1) := by
  induction n with
  | zero => simp [shortWords, length_bitWords]
  | succ n ih =>
    have h : shortWords (n + 1) = shortWords n ++ bitWords (n + 1) := by
      simp [shortWords, List.range_succ]
    rw [h, List.length_append, length_bitWords, pow_succ 2 (n + 1)]
    omega

private theorem nodup_shortWords (n : ℕ) : (shortWords n).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun m _ ↦ nodup_bitWords m, List.nodup_range.imp ?_⟩
  intro a b hab x ha hb
  exact hab ((mem_bitWords.1 ha).symm.trans (mem_bitWords.1 hb))

/-- The position of a string among the strings of its length. -/
private def wordIndex (r : List Bool) : ℕ := (bitWords r.length).idxOf r

private theorem exists_wordIndex_eq {n j : ℕ} (hj : j < 2 ^ n) :
    ∃ r : List Bool, r.length = n ∧ wordIndex r = j := by
  have hj' : j < (bitWords n).length := by rwa [length_bitWords]
  have hr : ((bitWords n)[j]).length = n :=
    mem_bitWords.1 (List.getElem_mem hj')
  refine ⟨_, hr, ?_⟩
  rw [wordIndex, hr]
  exact (nodup_bitWords n).idxOf_getElem j hj'

private theorem card_eq_length_filter (t : ℕ) (P : List Bool → Bool) :
    Nat.card {w : Fin t → Bool // P (List.ofFn w) = true} =
      ((bitWords t).filter P).length := by
  rw [← List.toFinset_card_of_nodup ((nodup_bitWords t).filter P), Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← Finset.card_map ⟨List.ofFn, List.ofFn_injective⟩]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, List.mem_toFinset, List.mem_filter, mem_bitWords]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by simp, hw⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x.get, by simpa using hx, by simp⟩

/-! ### The strings printed for two thirds of the random strings -/

/-- Some program of length at most `n` prints `x` on the random string `w`. -/
private noncomputable def printsWith (U : RandomTapeTM k s) (y : List Bool) (n t : ℕ)
    (x w : List Bool) : Bool :=
  (shortWords n).any fun p ↦ decide (timedInterface U p y w t = some x)

/-- The strings of length at most `t` that programs of length at most `n` print within `t` steps
for at least two thirds of the random strings of length `t`. -/
private noncomputable def likelyWords (U : RandomTapeTM k s) (y : List Bool) (n t : ℕ) :
    List (List Bool) :=
  (shortWords t).filter fun x ↦
    decide (2 * 2 ^ t ≤ 3 * ((bitWords t).filter (printsWith U y n t x)).length)

private theorem printsWith_iff {U : RandomTapeTM k s} {y : List Bool} {n t : ℕ} {x w : List Bool} :
    printsWith U y n t x w = true ↔
      ∃ p : List Bool, p.length ≤ n ∧ timedInterface U p y w t = some x := by
  simp [printsWith, mem_shortWords]

private theorem successCount_eq (U : RandomTapeTM k s) (y : List Bool) (n t : ℕ) (x : List Bool) :
    publicRandomSuccessCount (timedInterface U) t n x y =
      ((bitWords t).filter (printsWith U y n t x)).length := by
  rw [← card_eq_length_filter, publicRandomSuccessCount]
  simp only [printsWith_iff]

private theorem mem_likelyWords {U : RandomTapeTM k s} {y : List Bool} {n t : ℕ} {x : List Bool} :
    x ∈ likelyWords U y n t ↔ x.length ≤ t ∧
      2 * 2 ^ t ≤ 3 * publicRandomSuccessCount (timedInterface U) t n x y := by
  rw [likelyWords, List.mem_filter, mem_shortWords, decide_eq_true_iff, successCount_eq]

/-- At most `3 * 2 ^ n` strings are printed for two thirds of the random strings: each random string
serves fewer than `2 ^ (n + 1)` strings. -/
private theorem card_likelyWords_le (U : RandomTapeTM k s) (y : List Bool) (n t : ℕ) :
    (likelyWords U y n t).toFinset.card ≤ 3 * 2 ^ n := by
  classical
  have hrow : ∀ w ∈ (Finset.univ : Finset (Fin t → Bool)),
      ((likelyWords U y n t).toFinset.bipartiteBelow
        (fun x (w : Fin t → Bool) ↦ printsWith U y n t x (List.ofFn w) = true) w).card ≤
        2 ^ (n + 1) := by
    intro w _
    have hsub : (likelyWords U y n t).toFinset.bipartiteBelow
        (fun x (w : Fin t → Bool) ↦ printsWith U y n t x (List.ofFn w) = true) w ⊆
        ((shortWords n).filterMap fun p ↦ timedInterface U p y (List.ofFn w) t).toFinset := by
      intro x hx
      rw [Finset.mem_bipartiteBelow, printsWith_iff] at hx
      obtain ⟨-, p, hp, hpx⟩ := hx
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨p, mem_shortWords.2 hp, hpx⟩
    have h₁ := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    have h₂ := List.length_filterMap_le (fun p ↦ timedInterface U p y (List.ofFn w) t)
      (shortWords n)
    have h₃ := length_shortWords_lt n
    omega
  have hcol : ∀ x ∈ (likelyWords U y n t).toFinset, 2 * 2 ^ t ≤
      3 * ((Finset.univ : Finset (Fin t → Bool)).bipartiteAbove
        (fun x (w : Fin t → Bool) ↦ printsWith U y n t x (List.ofFn w) = true) x).card := by
    intro x hx
    have h := (mem_likelyWords.1 (List.mem_toFinset.1 hx)).2
    rwa [successCount_eq, ← card_eq_length_filter, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at h
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (likelyWords U y n t).toFinset) (t := (Finset.univ : Finset (Fin t → Bool)))
    (fun x (w : Fin t → Bool) ↦ printsWith U y n t x (List.ofFn w) = true)
  have h₁ := Finset.sum_le_sum hcol
  have h₂ := Finset.sum_le_sum hrow
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, h] at h₁
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_bits] at h₂
  refine Nat.le_of_mul_le_mul_right (h₁.trans ((Nat.mul_le_mul_left 3 h₂).trans (le_of_eq ?_)))
    (by positivity)
  ring

private theorem length_likelyWords_le (U : RandomTapeTM k s) (y : List Bool) (n t : ℕ) :
    (likelyWords U y n t).length ≤ 3 * 2 ^ n := by
  have h : (likelyWords U y n t).Nodup := (nodup_shortWords t).filter _
  rw [← List.toFinset_card_of_nodup h]
  exact card_likelyWords_le U y n t

/-- Read a time bound off the first part and an index off the second, whose length also gives the
program length, and print the string with that index. -/
private noncomputable def decoder (U : RandomTapeTM k s) (q : List Bool × List Bool)
    (y : List Bool) : Option (List Bool) :=
  (likelyWords U y (q.2.length - 2) (wordIndex q.1))[wordIndex q.2]?

private theorem primrec_bitWords : Primrec bitWords :=
  primrec_wordsOver.comp (Primrec.const _) Primrec.id

private theorem primrec_shortWords : Primrec shortWords :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (primrec_bitWords.comp Primrec.snd).to₂

private theorem primrec_wordIndex : Primrec wordIndex :=
  (Primrec.list_idxOf.comp Primrec.id (primrec_bitWords.comp Primrec.list_length)).of_eq
    fun r ↦ by rw [wordIndex, lawful_beq_subsingleton instBEqOfDecidableEq List.instBEq]; rfl

private theorem primrec_printsWith (U : RandomTapeTM k s) :
    Primrec₂ fun (b : (List Bool × ℕ × ℕ) × List Bool) (w : List Bool) ↦
      printsWith U b.1.1 b.1.2.1 b.1.2.2 b.2 w := by
  have hb : Primrec fun c : (((List Bool × ℕ × ℕ) × List Bool) × List Bool) × List Bool ↦
      c.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hrun : Primrec fun c : (((List Bool × ℕ × ℕ) × List Bool) × List Bool) × List Bool ↦
      timedInterface U c.2 c.1.1.1.1 c.1.2 c.1.1.1.2.2 :=
    U.primrec_outputWithin.comp (((primrec₂_pairDescribe.comp (Primrec.fst.comp hb)
      Primrec.snd).pair (Primrec.snd.comp Primrec.fst)).pair
        (Primrec.snd.comp (Primrec.snd.comp hb)))
  exact Primrec.list_any
    (primrec_shortWords.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    (Primrec.eq.decide.comp hrun
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to₂

private theorem primrec_likelyWords (U : RandomTapeTM k s) :
    Primrec fun a : List Bool × ℕ × ℕ ↦ likelyWords U a.1 a.2.1 a.2.2 := by
  have ht : Primrec fun a : List Bool × ℕ × ℕ ↦ a.2.2 := Primrec.snd.comp Primrec.snd
  have hpow : Primrec fun n : ℕ ↦ 2 ^ n :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have hcount : Primrec fun b : (List Bool × ℕ × ℕ) × List Bool ↦
      ((bitWords b.1.2.2).filter (printsWith U b.1.1 b.1.2.1 b.1.2.2 b.2)).length :=
    Primrec.list_length.comp (Cslib.Decidability.primrec_list_filter (primrec_printsWith U)
      (primrec_bitWords.comp (ht.comp Primrec.fst)))
  exact Cslib.Decidability.primrec_list_filter (Primrec.nat_le.decide.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (hpow.comp (ht.comp Primrec.fst)))
    (Primrec.nat_mul.comp (Primrec.const 3) hcount)).to₂ (primrec_shortWords.comp ht)

private theorem primrec₂_decoder (U : RandomTapeTM k s) : Primrec₂ (decoder U) := by
  have hq : Primrec fun p : (List Bool × List Bool) × List Bool ↦ p.1.2 :=
    Primrec.snd.comp Primrec.fst
  exact Primrec.list_getElem?.comp ((primrec_likelyWords U).comp (Primrec.snd.pair
    ((Primrec.nat_sub.comp (Primrec.list_length.comp hq) (Primrec.const 2)).pair
      (primrec_wordIndex.comp (Primrec.fst.comp Primrec.fst))))) (primrec_wordIndex.comp hq)

end Enumeration

/-! ### The lower bound -/

section PairDescriptions

private theorem primrec_leadingOnes : Primrec fun s : List Bool ↦ (s.takeWhile id).length :=
  Primrec.list_length.comp (Primrec.list_takeWhile Primrec.id)

private theorem primrec_afterZero : Primrec fun s : List Bool ↦ (s.dropWhile id).tail :=
  Primrec.list_tail.comp (Primrec.list_dropWhile Primrec.id)

/-- The strings `p` and `q` of a pair description `1^|p| 0 p q`. -/
private def splitPair (s : List Bool) : List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
    ((s.dropWhile id).tail).drop (s.takeWhile id).length)

private theorem splitPair_pairDescribe (p q : List Bool) :
    splitPair (pairDescribe p q) = (p, q) := by
  simp only [splitPair, pairDescribe, takeWhile_replicate_true, dropWhile_replicate_true]
  simp

private theorem primrec_splitPair : Primrec splitPair :=
  (Primrec.list_take.comp primrec_leadingOnes primrec_afterZero).pair
    (Primrec.list_drop.comp primrec_leadingOnes primrec_afterZero)

end PairDescriptions

/-- **A decompressor for the probabilistic complexity.** For every random-tape machine $U$,
universal or not, there is a partial recursive function $D$ of a description and a condition, both
binary strings, such that, for all binary strings $x$ and $y$ and every natural number $t \ge |x|$,
$K_D(x \mid y) \le \mathrm{pK}^t(x \mid y) + 2 \lfloor \log_2 t \rfloor + 5$. Here
$K_D(x \mid y)$ is the conditional complexity with respect to $D$, $\mathrm{pK}^t(x \mid y)$ is the
conditional probabilistic time-bounded complexity relative to $U$, and the logarithm is read as
$0$ for $t = 0$.

Source: derived here. -/
theorem exists_partrec_KGiven_le_pKGiven (U : RandomTapeTM k s) :
    ∃ D : List Bool → List Bool →. List Bool, Partrec₂ D ∧
      ∀ (x y : List Bool) (t : ℕ), x.length ≤ t →
        KGiven D x y ≤ pKGiven U t x y + (2 * Nat.log 2 t + 5 : ℕ) := by
  refine ⟨fun p y ↦ Part.ofOption (decoder U (splitPair p) y),
    Computable.ofOption ((primrec₂_decoder U).comp (primrec_splitPair.comp Primrec.fst)
      Primrec.snd).to_comp, fun x y t hx ↦ ?_⟩
  rw [← tsub_le_iff_right]
  refine le_pKGiven fun n hn ↦ tsub_le_iff_right.2 ?_
  have hmem : x ∈ likelyWords U y n t := mem_likelyWords.2 ⟨hx, hn⟩
  have hidx := List.idxOf_lt_length_of_mem hmem
  obtain ⟨r, hr, hri⟩ := exists_wordIndex_eq (n := n + 2)
    (j := (likelyWords U y n t).idxOf x) (by
      have := length_likelyWords_le U y n t
      rw [pow_add]
      omega)
  obtain ⟨b, hb, hbi⟩ := exists_wordIndex_eq (Nat.lt_pow_succ_log_self one_lt_two t)
  have hdec : decoder U (splitPair (pairDescribe b r)) y = some x := by
    simp only [splitPair_pairDescribe, decoder, hr, hri, hbi, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf]
  have hlen : (pairDescribe b r).length = n + (2 * Nat.log 2 t + 5) := by
    simp only [pairDescribe, List.length_append, List.length_replicate, List.length_cons, hb, hr]
    omega
  refine (KGiven_eq _ x y).trans_le ((iInf₂_le (pairDescribe b r) (by simp [hdec])).trans ?_)
  rw [hlen, Nat.cast_add]

/-! ### Short time bounds -/

/-- The machine that halts in its first step with the output `o`. -/
private def haltWith (o : Option Bool) : RandomTapeTM 0 1 where
  start := 0
  transition _ _ _ := ⟨0, fun _ ↦ (none, 0), o, none⟩
  readOnly _ _ _ := rfl

private theorem outputWithin_haltWith (o : Option Bool) (x w : List Bool) :
    (haltWith o).outputWithin x w 1 = some o.toList := by
  rw [RandomTapeTM.outputWithin_eq_some_iff, RandomTapeTM.runWord,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr]
  exact ⟨rfl, rfl⟩

/-- A universal machine prints nothing within one step: that step sees neither the program nor
anything else that tells two machines apart. -/
private theorem timedInterface_eq_none {U : RandomTapeTM k s} (hU : IsTimeEfficientUniversal U)
    (p y w : List Bool) {t : ℕ} (ht : t ≤ 1) : timedInterface U p y w t = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro x hx
  have key : ∀ o : Option Bool, x = o.toList := by
    intro o
    obtain ⟨compile, c, q, -, hsim⟩ := hU 0 1 (haltWith o)
    have h₁ := hsim [] y w o.toList 1 (outputWithin_haltWith o _ w)
    have h₂ : timedInterface U (compile []) y w t = some x := by
      rw [← hx]
      refine U.outputWithin_congr (fun i hi ↦ ?_) fun _ _ ↦ rfl
      obtain rfl : i = 0 := by omega
      cases y <;> rfl
    rcases le_total t (q.eval ([].length + y.length + 1)) with h | h
    · exact Option.some.inj ((U.outputWithin_mono h h₂).symm.trans h₁)
    · exact Option.some.inj (h₂.symm.trans (U.outputWithin_mono h h₁))
  exact absurd ((key none).symm.trans (key (some true))) (by decide)

/-- **No program of a universal machine prints within one step.** For a time-efficient universal
random-tape machine $U$, a natural number $t \le 1$ and all binary strings $x$ and $y$,
$\mathrm{pK}^t(x \mid y) = \infty$.

Source: derived here. -/
theorem pKGiven_eq_top_of_le_one {U : RandomTapeTM k s} (hU : IsTimeEfficientUniversal U) {t : ℕ}
    (ht : t ≤ 1) (x y : List Bool) : pKGiven U t x y = ⊤ := by
  refine top_le_iff.1 (le_pKGiven fun n hn ↦ ?_)
  have h : publicRandomSuccessCount (timedInterface U) t n x y = 0 := by
    simp [publicRandomSuccessCount, timedInterface_eq_none hU _ _ _ ht]
  rw [h] at hn
  have := Nat.two_pow_pos t
  omega

/-! ### The sandwich -/

/-- **Sandwich bounds for probabilistic time-bounded Kolmogorov complexity.** Let $U$ be a
time-efficient universal random-tape machine: for every random-tape machine $M$ it runs the
programs of $M$, after a change that adds at most a constant to their length, with the same output
on the same auxiliary string and the same random string, within a polynomial in the running time of
$M$ and the lengths of the program and the auxiliary string. Let $V$ be an optimal conditional
decompressor, which defines the time-unbounded conditional complexity
$K(x \mid y) = K_V(x \mid y)$. Then there are a natural number $c$ and a polynomial $q$ with natural
coefficients such that, for all binary strings $x$ and $y$ and every natural number
$t \ge |x| + |y|$,

* $\mathrm{pK}^{q(t)}(x \mid y) \le \mathrm{rK}^t(x \mid y) + c$;
* $\mathrm{pK}^{q(t)}(x \mid y) \le K^t(x \mid y) + c$;
* $K(x \mid y) \le \mathrm{pK}^t(x \mid y) + c \lfloor \log_2 t \rfloor$.

Here $\mathrm{pK}^t$ and $\mathrm{rK}^t$ are the conditional probabilistic and randomized
time-bounded complexities relative to $U$, with random strings of length $t$ and success on at
least two thirds of them, and $K^t$ is the conditional time-bounded complexity relative to $U$ with
a blank random tape and the constant time bound $t$. All values lie in
$\mathbb{N} \cup \{\infty\}$, and $\lfloor \log_2 t \rfloor$ is read as $0$ for $t = 0$. That such
$U$ and $V$ exist is not proved here.

Source: H. Goldberg, V. Kabanets, Z. Lu and I. C. Oliveira, *Probabilistic Kolmogorov Complexity
with Applications to Average-Case Complexity*, CCC 2022, ECCC TR22-072 (not read; unverified);
S. Hirahara, R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, *A Duality Between One-Way
Functions and Average-Case Symmetry of Information*, STOC 2023, ECCC TR23-035 (not read;
unverified). -/
theorem exists_pKGiven_sandwich (U : RandomTapeTM k s) (hU : IsTimeEfficientUniversal U)
    {V : List Bool → List Bool →. List Bool} (hV : IsOptimalConditional V) :
    ∃ (c : ℕ) (q : Polynomial ℕ), ∀ (x y : List Bool) (t : ℕ), x.length + y.length ≤ t →
      pKGiven U (q.eval t) x y ≤ rKGiven U t x y + c ∧
      pKGiven U (q.eval t) x y ≤ timeBoundedKGiven U.toBlankTM (fun _ ↦ t) x y + c ∧
      KGiven V x y ≤ pKGiven U t x y + (c * Nat.log 2 t : ℕ) := by
  obtain ⟨c₁, q, h₁⟩ := exists_pKGiven_le_timeBoundedKGiven (hU k s U.ignoreRandom)
  obtain ⟨D, hD, h₂⟩ := exists_partrec_KGiven_le_pKGiven U
  obtain ⟨c₂, h₃⟩ := ((isOptimalConditional_iff V).1 hV).2 D hD
  refine ⟨c₁ + (c₂ + 7), q + Polynomial.X, fun x y t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · refine ((pKGiven_antitone U x y ?_).trans (pKGiven_le_rKGiven U t x y)).trans le_self_add
    simp
  · refine ((pKGiven_antitone U x y ?_).trans (h₁ x y t (by omega))).trans ?_
    · simp
    · exact add_le_add le_rfl (by exact_mod_cast Nat.le_add_right _ _)
  · rcases Nat.lt_or_ge 1 t with ht1 | ht1
    · refine (h₃ x y).trans ((add_le_add (h₂ x y t (by omega)) le_rfl).trans ?_)
      rw [add_assoc]
      refine add_le_add le_rfl ?_
      have hlog : 1 ≤ Nat.log 2 t := Nat.log_pos one_lt_two ht1
      have : 2 * Nat.log 2 t + 5 + c₂ ≤ (c₁ + (c₂ + 7)) * Nat.log 2 t := by nlinarith
      exact_mod_cast this
    · rw [pKGiven_eq_top_of_le_one hU ht1, top_add]
      exact le_top

/-- **The unconditional lower bound.** Let $U$ be a time-efficient universal random-tape machine.
Then there is a natural number $c$ such that, for every binary string $x$ and every natural number
$t \ge |x|$,
$K(x) \le \mathrm{pK}^t(x \mid \varepsilon) + c \lfloor \log_2 t \rfloor$, where $K(x)$ is the
Kolmogorov complexity of $x$, $\mathrm{pK}^t(x \mid \varepsilon)$ is the probabilistic
time-bounded complexity relative to $U$ given the empty string, and $\lfloor \log_2 t \rfloor$ is
read as $0$ for $t = 0$.

Source: derived here. -/
theorem exists_K_le_pKGiven_nil (U : RandomTapeTM k s) (hU : IsTimeEfficientUniversal U) :
    ∃ c : ℕ, ∀ (x : List Bool) (t : ℕ), x.length ≤ t →
      (K x : ℕ∞) ≤ pKGiven U t x [] + (c * Nat.log 2 t : ℕ) := by
  obtain ⟨D, hD, h₁⟩ := exists_partrec_KGiven_le_pKGiven U
  obtain ⟨c, hc⟩ := exists_K_le_of_partrec (D := fun p ↦ D p [])
    (hD.comp Computable.id (Computable.const []))
  refine ⟨c + 7, fun x t ht ↦ ?_⟩
  rcases Nat.lt_or_ge 1 t with ht1 | ht1
  · have hlog : 1 ≤ Nat.log 2 t := Nat.log_pos one_lt_two ht1
    have h : (K x : ℕ∞) ≤ KGiven D x [] + c := by
      rw [KGiven_eq, ← tsub_le_iff_right]
      exact le_iInf₂ fun p hp ↦ tsub_le_iff_right.2 (by exact_mod_cast hc x p hp)
    refine h.trans ((add_le_add (h₁ x [] t ht) le_rfl).trans ?_)
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    have : 2 * Nat.log 2 t + 5 + c ≤ (c + 7) * Nat.log 2 t := by nlinarith
    exact_mod_cast this
  · rw [pKGiven_eq_top_of_le_one hU ht1, top_add]
    exact le_top

end Cslib.Kolmogorov
