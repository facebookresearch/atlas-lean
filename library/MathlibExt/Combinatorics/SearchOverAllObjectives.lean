/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Nat
import MathlibExt.Combinatorics.Words.UniversalSet
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases

/-!
# Search over all objectives

A strategy tries settings one after the other and looks at the value of each before it chooses the
next one; it never tries a setting twice. If nothing is known about the objective, is there a clever
strategy that finds good settings sooner than trying them in a fixed order? The answers are the
no-free-lunch theorems of Wolpert and Macready, for all objectives, and of Schumacher, Vose and
Whitley, for classes closed under permutations (see the references), here with exact counts. The
setting: a finite set $X$ of $N$ settings, a set $Y$ of values and objectives $f : X \to Y$. A
strategy $s$ gives the next setting as a function of the list of the values seen so far, and the
record $t_n(f)$ lists the values seen in the first $n$ trials. A finite class of objectives is
closed under permutations of the settings when it contains $f \circ \sigma$ for every objective $f$
in it and every permutation $\sigma$ of $X$. A fixed order is a strategy that never repeats a
setting in its first $N$ trials and chooses the same setting after any two lists of values of the
same length.

* `seen s f n`: the record $t_n(f)$ of the strategy $s$ after $n$ trials.
* `NoRepeat s`: the strategy $s$ never tries a setting twice in its first $N$ trials.
* `same_records`: for a finite class closed under permutations of the settings, $n \le N$ and a
  decidable property of lists of values, every strategy that never repeats a setting sees a record
  with the property for as many objectives of the class as the values along a fixed list of the
  settings, and as every other such strategy.
* `all_objectives`: over all objectives to a finite set $Y$ and for $n \le N$, every strategy that
  never repeats a setting sees each record of $n$ values for exactly $|Y|^{N-n}$ objectives, and a
  record with a decidable property for as many objectives as there are lists of $n$ values with the
  property, times $|Y|^{N-n}$.
* `best_value`: over all objectives to a finite ordered set $Y$ and for $n \le N$, all the values
  seen in $n$ trials are at most $c$ for exactly $k^n |Y|^{N-n}$ objectives, where $k$ is the number
  of values at most $c$.
* `closed_iff`: a finite class is closed under permutations of the settings exactly when every two
  strategies that never repeat a setting see each record of $n$ values for as many of its
  objectives, for every $n \le N$, and exactly when every two fixed orders see each full record for
  as many of its objectives.
* `structure_helps`: on three settings with the values $0, 1, 2$, over the four objectives with
  distinct values whose value at the setting $1$ is not the smallest, the order $1, 0, 2$ sees the
  value $2$ after $7$ trials in total, against $8$ for the order $0, 1, 2$; over all six objectives
  with distinct values both orders need $12$.

**Reading.** Take a nonempty finite class of objectives closed under permutations of the settings.
An adaptive strategy that never repeats a setting and a fixed order see each record for the same
number of objectives of the class, so every measure of success computed from the record takes each
value equally often for both: for example, when the values are ordered, the best value found after
$n$ trials, $1 \le n \le N$, or the first trial at which a given value is reached, counted as $N +
1$ if it is not reached in the first $N$ trials. This applies in particular to the class of all
objectives when $Y$ is finite and nonempty. So, on average over the objectives of a nonempty finite
class, a method for tuning settings can beat a fixed order only when the class has structure, in the
sense that it is not closed under permutations; and for every such class already two fixed orders
see some full record for different numbers of objectives. On three settings, over the four
objectives with the distinct values $0, 1, 2$ whose value at the setting $1$ is not the smallest,
trying the setting $1$ first sees the value $2$ after $7$ trials in total, against $8$ for the order
$0, 1, 2$, while over all six objectives with distinct values both orders need $12$ trials in total.

Not claimed: that all objectives are equally likely in practice, strategies that repeat a setting,
random strategies (mixtures of the deterministic ones), and measures of success that are not
functions of the record.

## References

* D. H. Wolpert and W. G. Macready, *No free lunch theorems for optimization*, IEEE Transactions on
  Evolutionary Computation 1 (1997), 67–82, Theorem 1, p. 69, with its proof in Appendix A, and
  Theorem 5, p. 73 (not read; unverified).
* C. Schumacher, M. D. Vose and L. D. Whitley, *The no free lunch and problem description length*,
  Proceedings of the Genetic and Evolutionary Computation Conference (GECCO 2001), 565–570, Section
  3, pp. 567–568 (not read; unverified).
* G. Marçais, D. DeBlasio, C. Kingsford, *Asymptotically optimal minimizers schemes*, Bioinformatics
  34(13) (2018) i13–i22, proof of Lemma 1 in Section 3.1 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SearchOverAllObjectives

open Finset

variable {X Y : Type*}

/-- **The record of a strategy.** Let $X$ be a set of settings and $Y$ a set of values. A strategy
$s$ gives the next setting to try as a function of the list of the values seen so far. For an
objective $f : X \to Y$, the record $t_n(f)$ after $n$ trials lists the values seen in the first $n$
trials: $t_0(f)$ is the empty list, and $t_{n+1}(f)$ is $t_n(f)$ followed by $f(x_{n+1})$, where
$x_{n+1} = s(t_n(f))$ is the setting tried at the trial $n + 1$.

Source: the sequence of observed values is the value part of the search history in D. H. Wolpert and
W. G. Macready, *No free lunch theorems for optimization*, IEEE Transactions on Evolutionary
Computation 1 (1997), 67–82 (not read; unverified). The recursion for a strategy given only the past
values is introduced here as notation. -/
def seen (s : List Y → X) (f : X → Y) : ℕ → List Y
  | 0 => []
  | n + 1 => seen s f n ++ [f (s (seen s f n))]

/-- **A strategy that never tries a setting twice.** For a finite set $X$ of $N$ settings and a set
$Y$ of values, a strategy $s$ never repeats a setting when, for every objective $f : X \to Y$, the
settings $x_1(f), \dots, x_N(f)$ tried in the first $N$ trials are distinct, where
$x_{k+1}(f) = s(t_k(f))$ and $t_k(f)$ is the record after $k$ trials.

Source: the restriction to searches that do not revisit a setting is from D. H. Wolpert and W. G.
Macready, *No free lunch theorems for optimization*, IEEE Transactions on Evolutionary Computation 1
(1997), 67–82 (not read; unverified). The predicate on the first $N$ trials is introduced here as
notation. -/
def NoRepeat [Fintype X] (s : List Y → X) : Prop :=
  ∀ f : X → Y, ∀ i j, i < Fintype.card X → j < Fintype.card X →
    s (seen s f i) = s (seen s f j) → i = j

/-! ### Records and trials -/

private theorem length_seen (s : List Y → X) (f : X → Y) (n : ℕ) : (seen s f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seen, ih]

-- The record after `n` trials lists the values at the first `n` settings tried.
private theorem seen_eq_ofFn (s : List Y → X) (f : X → Y) (n : ℕ) :
    seen s f n = List.ofFn fun i : Fin n => f (s (seen s f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, seen]
    congr 1

-- Two objectives give the same record exactly when they agree at the settings tried.
private theorem seen_eq_iff (s : List Y → X) (f g : X → Y) (n : ℕ) :
    seen s g n = seen s f n ↔ ∀ i < n, g (s (seen s f i)) = f (s (seen s f i)) := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    rw [seen, seen, List.append_singleton_inj]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ih.1 h1 i hi
      · rw [h1] at h2; exact h2
    · intro h
      have h1 : seen s g n = seen s f n := ih.2 fun i hi => h i (Nat.lt_succ_of_lt hi)
      exact ⟨h1, by rw [h1]; exact h (n) (Nat.lt_succ_self n)⟩

variable [Fintype X]

-- The settings tried by a strategy without repetition, in order, cover all settings.
private theorem bijective_trials {s : List Y → X} (hs : NoRepeat s) (f : X → Y) :
    Function.Bijective fun i : Fin (Fintype.card X) => s (seen s f i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => Fin.ext (hs f i j i.2 j.2 h), by simp⟩

-- The order of the settings tried, as an equivalence.
private noncomputable def trialOrder {s : List Y → X} (hs : NoRepeat s) (f : X → Y) :
    Fin (Fintype.card X) ≃ X :=
  Equiv.ofBijective _ (bijective_trials hs f)

-- The objective read in the order of the trials: its values along a fixed list `e` are the record.
private noncomputable def reorder {s : List Y → X} (hs : NoRepeat s)
    (e : Fin (Fintype.card X) ≃ X) (f : X → Y) : X → Y :=
  f ∘ (e.symm.trans (trialOrder hs f))

private theorem reorder_apply {s : List Y → X} (hs : NoRepeat s) (e : Fin (Fintype.card X) ≃ X)
    (f : X → Y) (i : Fin (Fintype.card X)) : reorder hs e f (e i) = f (s (seen s f i)) := by
  simp [reorder, trialOrder]

private theorem record_reorder {s : List Y → X} (hs : NoRepeat s) (e : Fin (Fintype.card X) ≃ X)
    (f : X → Y) {n : ℕ} (hn : n ≤ Fintype.card X) :
    (List.ofFn fun i : Fin n => reorder hs e f (e (Fin.castLE hn i))) = seen s f n := by
  rw [seen_eq_ofFn]
  congr 1
  funext i
  rw [reorder_apply]
  rfl

private theorem reorder_injective {s : List Y → X} (hs : NoRepeat s)
    (e : Fin (Fintype.card X) ≃ X) : Function.Injective (reorder hs e) := by
  intro f g h
  have hrec : seen s g (Fintype.card X) = seen s f (Fintype.card X) := by
    rw [← record_reorder hs e f le_rfl, ← record_reorder hs e g le_rfl, h]
  have hagree := (seen_eq_iff s f g _).1 hrec
  funext x
  obtain ⟨i, rfl⟩ := (bijective_trials hs f).2 x
  exact (hagree i i.2).symm

/-- **For a finite class of objectives on a finite set of $N$ settings that is closed under
permutations of the settings, every strategy that never repeats a setting sees, after $n \le N$
trials, a record with any given decidable property for as many objectives of the class as the values
along a fixed list of the settings, and as every other strategy that never repeats a setting.** Let
$X$ be a finite set of $N$ settings and $Y$ a set of values. A strategy $s$ gives the next setting
to try as a function of the list of the values seen so far; along an objective $f : X \to Y$ it
tries $x_{k+1}(f) = s(t_k(f))$ at the trial $k + 1$, where the record
$t_k(f) = (f(x_1(f)), \dots, f(x_k(f)))$ lists the values seen in the first $k$ trials. The strategy
never repeats a setting when $x_1(f), \dots, x_N(f)$ are distinct for every objective $f$. Let $F$
be a finite set of objectives such that $f \circ \sigma \in F$ for every $f \in F$ and every
permutation $\sigma$ of $X$, let $s$ be a strategy that never repeats a setting, let $n \le N$ and
let $P$ be a decidable property of lists of values. Then:

1. for every list $e_1, \dots, e_N$ of all the settings, each once, the number of $f \in F$ whose
   record $t_n(f)$ has the property $P$ equals the number of $f \in F$ such that
   $(f(e_1), \dots, f(e_n))$ has the property $P$;
2. for every strategy $s'$ that never repeats a setting, the number of $f \in F$ whose record after
   $n$ trials of $s$ has the property $P$ equals that number for $s'$.

Source: items 1 and 2, a fixed list of the settings being one of the strategies that never repeat a
setting, are in C. Schumacher, M. D. Vose and L. D. Whitley, *The no free lunch and problem
description length*, Proceedings of the Genetic and Evolutionary Computation Conference (GECCO
2001), 565–570, Section 3, Lemma 1, Lemma 2 and the sharpened no-free-lunch theorem, pp. 567–568
(not read; unverified); for the class of all objectives they are D. H. Wolpert and W. G. Macready,
*No free lunch theorems for optimization*, IEEE Transactions on Evolutionary Computation 1 (1997),
67–82, Theorem 1, p. 69, with its proof in Appendix A (not read; unverified). -/
theorem same_records {F : Finset (X → Y)}
    (hF : ∀ f ∈ F, ∀ σ : Equiv.Perm X, f ∘ σ ∈ F) {s : List Y → X} (hs : NoRepeat s)
    {n : ℕ} (hn : n ≤ Fintype.card X) (P : List Y → Prop) [DecidablePred P] :
    (∀ e : Fin (Fintype.card X) ≃ X, (F.filter fun f => P (seen s f n)).card =
      (F.filter fun f => P (List.ofFn fun i : Fin n => f (e (Fin.castLE hn i)))).card) ∧
    ∀ s' : List Y → X, NoRepeat s' →
      (F.filter fun f => P (seen s f n)).card = (F.filter fun f => P (seen s' f n)).card := by
  -- Reordering by the trials is a bijection of the class that turns records into fixed lists.
  have key : ∀ {s : List Y → X}, NoRepeat s → ∀ e : Fin (Fintype.card X) ≃ X,
      (F.filter fun f => P (seen s f n)).card =
        (F.filter fun f => P (List.ofFn fun i : Fin n => f (e (Fin.castLE hn i)))).card := by
    intro s hs e
    have hmaps : ∀ f ∈ F, reorder hs e f ∈ F := fun f hf => hF f hf _
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := F) (t := F)
      (fun f _ => reorder hs e f) hmaps (fun a b _ _ h => reorder_injective hs e h) le_rfl
    refine Finset.card_bij (fun f _ => reorder hs e f) (fun f hf => ?_)
      (fun a _ b _ h => reorder_injective hs e h) (fun g hg => ?_)
    · rw [mem_filter] at hf ⊢
      rw [record_reorder hs e f hn]
      exact ⟨hmaps f hf.1, hf.2⟩
    · rw [mem_filter] at hg
      obtain ⟨f, hf, rfl⟩ := hsurj g hg.1
      refine ⟨f, ?_, rfl⟩
      rw [mem_filter, ← record_reorder hs e f hn]
      exact ⟨hf, hg.2⟩
  refine ⟨key hs, fun s' hs' => ?_⟩
  rw [key hs (Fintype.equivFin X).symm, key hs' (Fintype.equivFin X).symm]

/-- **Over all objectives from a finite set of $N$ settings to a finite set $Y$ of values, every
strategy that never repeats a setting sees each record of $n \le N$ values for exactly $|Y|^{N-n}$
objectives, and a record with a given decidable property for as many objectives as there are lists
of $n$ values with that property, times $|Y|^{N-n}$.** Let $X$ be a finite set of $N$ settings and
$Y$ a set of values. A strategy $s$ gives the next setting to try as a function of the list of the
values seen so far; along an objective $f : X \to Y$ it tries $x_{k+1}(f) = s(t_k(f))$ at the trial
$k + 1$, where the record $t_k(f) = (f(x_1(f)), \dots, f(x_k(f)))$ lists the values seen in the
first $k$ trials. The strategy never repeats a setting when $x_1(f), \dots, x_N(f)$ are distinct for
every objective $f$. Let $Y$ be finite, let $s$ be a strategy that never repeats a setting and let
$n \le N$. Then:

1. for every list $y$ of $n$ values, exactly $|Y|^{N-n}$ objectives $f : X \to Y$ have the record
   $t_n(f) = y$;
2. for every decidable property $P$ of lists of values, the number of objectives $f : X \to Y$ whose
   record $t_n(f)$ has the property $P$ is the number of lists of $n$ values with the property $P$
   times $|Y|^{N-n}$.

Source: item 1, with the count $|Y|^{N-n}$ in its proof, is D. H. Wolpert and W. G. Macready, *No
free lunch theorems for optimization*, IEEE Transactions on Evolutionary Computation 1 (1997),
67–82, Theorem 1, p. 69, with its proof in Appendix A (not read; unverified); item 2 is the sum of
item 1 over the lists of $n$ values with the property. The count of the words with a given beginning
is a case of the count of words with a prescribed factor: G. Marçais, D. DeBlasio, C. Kingsford,
*Asymptotically optimal minimizers schemes*, Bioinformatics 34(13) (2018) i13–i22, proof of Lemma 1
in Section 3.1 (not read; unverified). -/
theorem all_objectives [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {s : List Y → X} (hs : NoRepeat s) {n : ℕ} (hn : n ≤ Fintype.card X) :
    (∀ y : List Y, y.length = n →
      (univ.filter fun f : X → Y => seen s f n = y).card =
        Fintype.card Y ^ (Fintype.card X - n)) ∧
    ∀ (P : List Y → Prop) [DecidablePred P],
      (univ.filter fun f : X → Y => P (seen s f n)).card =
        (univ.filter fun a : Fin n → Y => P (List.ofFn a)).card *
          Fintype.card Y ^ (Fintype.card X - n) := by
  have hclosed : ∀ f ∈ (univ : Finset (X → Y)), ∀ σ : Equiv.Perm X, f ∘ σ ∈ univ :=
    fun _ _ _ => mem_univ _
  set e := (Fintype.equivFin X).symm
  -- After reading the objectives along `e`, the count is that of words with a given beginning.
  have hcount : ∀ (P : List Y → Prop) [DecidablePred P],
      (univ.filter fun f : X → Y => P (seen s f n)).card =
        (univ.filter fun a : Fin n → Y => P (List.ofFn a)).card *
          Fintype.card Y ^ (Fintype.card X - n) := by
    intro P _
    rw [(same_records hclosed hs hn P).1 e]
    have h0 : 0 + n ≤ Fintype.card X := by omega
    rw [← MetaMathlibExt.Words.card_filter_factorAt_mem h0
      (univ.filter fun a : Fin n → Y => P (List.ofFn a))]
    refine Finset.card_equiv (e.arrowCongr (Equiv.refl Y)).symm fun f => ?_
    have hfac : MetaMathlibExt.Words.factorAt ((e.arrowCongr (Equiv.refl Y)).symm f) n 0 h0 =
        fun i => f (e (Fin.castLE hn i)) := by
      funext i
      simp only [MetaMathlibExt.Words.factorAt, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
        Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq]
      congr 2
      exact Fin.ext (by simp)
    simp only [mem_filter, mem_univ, true_and, hfac]
  refine ⟨fun y hy => (hcount fun l => l = y).trans ?_, hcount⟩
  subst hy
  have hone : (univ.filter fun a : Fin y.length → Y => List.ofFn a = y) = {y.get} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      apply List.ofFn_injective
      rw [h, List.ofFn_get]
    · rintro rfl
      exact List.ofFn_get y
  rw [hone, card_singleton, one_mul]

/-- **Over all objectives from a finite set of $N$ settings to a finite ordered set $Y$ of values,
for every strategy that never repeats a setting, every $n \le N$ and every value $c$, all the values
seen in the first $n$ trials are at most $c$ for exactly $k^n |Y|^{N-n}$ objectives, where $k$ is
the number of values at most $c$.** Let $X$ be a finite set of $N$ settings and $Y$ a set of values.
A strategy $s$ gives the next setting to try as a function of the list of the values seen so far;
along an objective $f : X \to Y$ it tries $x_{k+1}(f) = s(t_k(f))$ at the trial $k + 1$, where the
record $t_k(f) = (f(x_1(f)), \dots, f(x_k(f)))$ lists the values seen in the first $k$ trials. The
strategy never repeats a setting when $x_1(f), \dots, x_N(f)$ are distinct for every objective $f$.
Let $Y$ be finite and totally ordered, let $s$ be a strategy that never repeats a setting, let
$n \le N$, let $c \in Y$ and let $k$ be the number of values $v \in Y$ with $v \le c$. Then the
number of objectives $f : X \to Y$ whose record $t_n(f)$ has all its values at most $c$ is
$k^n |Y|^{N-n}$.

Source: the share $k^n/|Y|^n$ of these objectives among all the $|Y|^N$ objectives is, with the
order of the values reversed and $\varepsilon = |Y| - k$, the share $(1 - \varepsilon/|Y|)^n$ of D.
H. Wolpert and W. G. Macready, *No free lunch theorems for optimization*, IEEE Transactions on
Evolutionary Computation 1 (1997), 67–82, Theorem 5, p. 73 (not read; unverified), stated there for
the minimum. -/
theorem best_value [DecidableEq X] [Fintype Y] [LinearOrder Y]
    {s : List Y → X} (hs : NoRepeat s) {n : ℕ} (hn : n ≤ Fintype.card X) (c : Y) :
    (univ.filter fun f : X → Y => ∀ v ∈ seen s f n, v ≤ c).card =
      (univ.filter fun v : Y => v ≤ c).card ^ n * Fintype.card Y ^ (Fintype.card X - n) := by
  rw [(all_objectives hs hn).2 fun l => ∀ v ∈ l, v ≤ c]
  congr 1
  have hpi : (univ.filter fun a : Fin n → Y => ∀ v ∈ List.ofFn a, v ≤ c) =
      Fintype.piFinset fun _ => univ.filter fun v : Y => v ≤ c := by
    ext a
    simp [Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

-- The strategy that tries the settings in the order of a fixed list `t`, whatever it sees.
private def followList (t : Fin (Fintype.card X) ≃ X) (x₀ : X) (l : List Y) : X :=
  if h : l.length < Fintype.card X then t ⟨l.length, h⟩ else x₀

private theorem followList_seen (t : Fin (Fintype.card X) ≃ X) (x₀ : X) (g : X → Y)
    (i : Fin (Fintype.card X)) : followList t x₀ (seen (followList t x₀) g i) = t i := by
  simp [followList, length_seen]

private theorem noRepeat_followList (t : Fin (Fintype.card X) ≃ X) (x₀ : X) :
    NoRepeat (followList (Y := Y) t x₀) := by
  intro g i j hi hj h
  have := followList_seen t x₀ g ⟨i, hi⟩
  have := followList_seen t x₀ g ⟨j, hj⟩
  simp only at *
  have hij : t ⟨i, hi⟩ = t ⟨j, hj⟩ := by simp_all
  exact congrArg Fin.val (t.injective hij)

private theorem followList_length (t : Fin (Fintype.card X) ≃ X) (x₀ : X) (l l' : List Y)
    (h : l.length = l'.length) : followList t x₀ l = followList t x₀ l' := by
  simp [followList, h]

private theorem seen_followList (t : Fin (Fintype.card X) ≃ X) (x₀ : X) (g : X → Y) :
    seen (followList t x₀) g (Fintype.card X) = List.ofFn fun i => g (t i) := by
  rw [seen_eq_ofFn]
  congr 1
  funext i
  rw [followList_seen]

/-- **A finite class of objectives on a finite set of $N$ settings is closed under permutations of
the settings exactly when every two strategies that never repeat a setting see each record of $n$
values for as many objectives of the class, for every $n \le N$, and exactly when every two fixed
orders see each record of $N$ values for as many objectives of the class.** Let $X$ be a finite set
of $N$ settings and $Y$ a set of values. A strategy $s$ gives the next setting to try as a function
of the list of the values seen so far; along an objective $f : X \to Y$ it tries
$x_{k+1}(f) = s(t_k(f))$ at the trial $k + 1$, where the record
$t_k(f) = (f(x_1(f)), \dots, f(x_k(f)))$ lists the values seen in the first $k$ trials. The strategy
never repeats a setting when $x_1(f), \dots, x_N(f)$ are distinct for every objective $f$. A fixed
order is a strategy that never repeats a setting in its first $N$ trials and chooses the same
setting after any two lists of values of the same length. Let $F$ be a finite set of objectives.
Then:

1. $f \circ \sigma \in F$ for every $f \in F$ and every permutation $\sigma$ of $X$ if and only if,
   for every two strategies $s$ and $s'$ that never repeat a setting, every $n \le N$ and every list
   $y$ of values, as many $f \in F$ have the record $t_n(f) = y$ under $s$ as under $s'$;
2. $f \circ \sigma \in F$ for every $f \in F$ and every permutation $\sigma$ of $X$ if and only if,
   for every two fixed orders $s$ and $s'$ and every list $y$ of values, as many $f \in F$ have the
   record $t_N(f) = y$ under $s$ as under $s'$.

Source: item 1 is C. Schumacher, M. D. Vose and L. D. Whitley, *The no free lunch and problem
description length*, Proceedings of the Genetic and Evolutionary Computation Conference (GECCO
2001), 565–570, Section 3, Lemma 1, Lemma 2 and the sharpened no-free-lunch theorem, pp. 567–568
(not read; unverified): a class has the same records for all strategies exactly when it is closed
under permutations of the settings. Derived here: item 2, with fixed orders and full records, with
its proof. -/
theorem closed_iff [DecidableEq Y] (F : Finset (X → Y)) :
    ((∀ f ∈ F, ∀ σ : Equiv.Perm X, f ∘ σ ∈ F) ↔
      ∀ s s' : List Y → X, NoRepeat s → NoRepeat s' → ∀ n ≤ Fintype.card X, ∀ y : List Y,
        (F.filter fun f => seen s f n = y).card = (F.filter fun f => seen s' f n = y).card) ∧
    ((∀ f ∈ F, ∀ σ : Equiv.Perm X, f ∘ σ ∈ F) ↔
      ∀ s s' : List Y → X, NoRepeat s → NoRepeat s' →
        (∀ l l' : List Y, l.length = l'.length → s l = s l') →
        (∀ l l' : List Y, l.length = l'.length → s' l = s' l') → ∀ y : List Y,
          (F.filter fun f => seen s f (Fintype.card X) = y).card =
            (F.filter fun f => seen s' f (Fintype.card X) = y).card) := by
  have hdir : (∀ f ∈ F, ∀ σ : Equiv.Perm X, f ∘ σ ∈ F) → ∀ s s' : List Y → X, NoRepeat s →
      NoRepeat s' → ∀ n ≤ Fintype.card X, ∀ y : List Y,
        (F.filter fun f => seen s f n = y).card = (F.filter fun f => seen s' f n = y).card :=
    fun hF s s' hs hs' n hn y => (same_records hF hs hn (· = y)).2 s' hs'
  -- Two fixed lists that differ by `σ` see the full records of `f ∘ σ` and of `f` equally often.
  have hback : (∀ s s' : List Y → X, NoRepeat s → NoRepeat s' →
      (∀ l l' : List Y, l.length = l'.length → s l = s l') →
      (∀ l l' : List Y, l.length = l'.length → s' l = s' l') → ∀ y : List Y,
        (F.filter fun f => seen s f (Fintype.card X) = y).card =
          (F.filter fun f => seen s' f (Fintype.card X) = y).card) →
      ∀ f ∈ F, ∀ σ : Equiv.Perm X, f ∘ σ ∈ F := by
    intro H f hf σ
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · have : f ∘ σ = f := funext fun x => (hX.false x).elim
      rw [this]
      exact hf
    set e := (Fintype.equivFin X).symm
    have hcount := H _ _ (noRepeat_followList e x₀) (noRepeat_followList (e.trans σ) x₀)
      (followList_length e x₀) (followList_length (e.trans σ) x₀)
      (List.ofFn fun i => f (σ (e i)))
    have hpos : 0 < (F.filter fun g => seen (followList (e.trans σ) x₀) g (Fintype.card X) =
        List.ofFn fun i => f (σ (e i))).card :=
      card_pos.2 ⟨f, mem_filter.2 ⟨hf, by rw [seen_followList]; rfl⟩⟩
    rw [← hcount] at hpos
    obtain ⟨g, hg⟩ := card_pos.1 hpos
    rw [mem_filter, seen_followList] at hg
    have hgf : g = f ∘ σ := by
      have h := List.ofFn_injective hg.2
      funext x
      obtain ⟨i, rfl⟩ := e.surjective x
      exact congrFun h i
    rw [← hgf]
    exact hg.1
  exact ⟨⟨hdir, fun H => hback fun s s' hs hs' _ _ y => H s s' hs hs' _ le_rfl y⟩,
    ⟨fun hF s s' hs hs' _ _ y => hdir hF s s' hs hs' _ le_rfl y, hback⟩⟩

/-- **On the three settings $0, 1, 2$ with the values $0, 1, 2$, over the four objectives with the
distinct values $0, 1, 2$ whose value at the setting $1$ is not the smallest, the order $1, 0, 2$
sees the value $2$ after $7$ trials in total, against $8$ for the order $0, 1, 2$, while over all
six objectives with distinct values both orders need $12$ trials in total.** Let the settings and
the values be $0, 1, 2$. For a strategy $s$ and an objective $f$, let $T(s, f)$ be the number of
trials until the value $2$ is seen: one plus the position, counted from $0$, of the first $2$ in the
record of three values, or four if there is none. Let $A$ be the set of objectives with distinct
values and $U$ the set of $f$ in $A$ with $f(1) \ne 0$. Let $s_1$ try $0, 1, 2$ and $s_2$ try
$1, 0, 2$, whatever the values seen. Then:

1. $s_1$ and $s_2$ never repeat a setting;
2. $U$ has $4$ objectives and $A$ has $6$;
3. $\sum_{f \in U} T(s_1, f) = 8$ and $\sum_{f \in U} T(s_2, f) = 7$;
4. $\sum_{f \in A} T(s_1, f) = 12$ and $\sum_{f \in A} T(s_2, f) = 12$.

Source: derived here. -/
theorem structure_helps :
    let left : List (Fin 3) → Fin 3 := fun l =>
      if l.length = 0 then 0 else if l.length = 1 then 1 else 2
    let middle : List (Fin 3) → Fin 3 := fun l =>
      if l.length = 0 then 1 else if l.length = 1 then 0 else 2
    let trials : (List (Fin 3) → Fin 3) → (Fin 3 → Fin 3) → ℕ := fun s f =>
      (seen s f 3).idxOf 2 + 1
    let U := univ.filter fun f : Fin 3 → Fin 3 => f.Injective ∧ f 1 ≠ 0
    let A := univ.filter fun f : Fin 3 → Fin 3 => f.Injective
    NoRepeat left ∧ NoRepeat middle ∧ U.card = 4 ∧ A.card = 6 ∧
      ∑ f ∈ U, trials left f = 8 ∧ ∑ f ∈ U, trials middle f = 7 ∧
      ∑ f ∈ A, trials left f = 12 ∧ ∑ f ∈ A, trials middle f = 12 := by
  intro left middle trials U A
  have hno : ∀ s : List (Fin 3) → Fin 3, (∀ i j, i < 3 → j < 3 →
      s (seen s (fun _ => 0) i) = s (seen s (fun _ => 0) j) → i = j) →
      (∀ l l' : List (Fin 3), l.length = l'.length → s l = s l') → NoRepeat s := by
    intro s h hlen f i j hi hj hij
    rw [Fintype.card_fin] at hi hj
    refine h i j hi hj ?_
    rwa [hlen (seen s (fun _ => 0) i) (seen s f i) (by simp [length_seen]),
      hlen (seen s (fun _ => 0) j) (seen s f j) (by simp [length_seen])]
  refine ⟨hno left ?_ ?_, hno middle ?_ ?_, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  · intro i j hi hj h
    interval_cases i <;> interval_cases j <;> simp_all [left, seen]
  · intro l l' h
    simp only [left]
    rw [h]
  · intro i j hi hj h
    interval_cases i <;> interval_cases j <;> simp_all [middle, seen]
  · intro l l' h
    simp only [middle]
    rw [h]

end MathlibExt.Combinatorics.SearchOverAllObjectives
