/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesDefs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Infix

/-!
# STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES belongs to NP

The problem and its sources are given in
`CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesDefs`.

A certificate for an instance with the schemes `S₁` and `S₂` is a pair `(Z, V)`. The list `Z` holds
the function symbols that one of the schemes applies, in this order, to compute `f₀(x₀)`. The list
`V` holds, for each number `m` of symbols from `0` to the length of `Z`, the predicates that are
true after `m` symbols have been applied. The verifier checks that the instance is well formed,
runs each scheme as a stack machine on these truth values, and accepts when exactly one of the
two schemes applies the symbols `Z` and then stops.

* `feasible_iff`: an instance is feasible exactly when, for some truth values that depend only on
  the number of symbols applied, one scheme applies some word and stops and the other does not
  apply this word.
* `exists_short`: the length of this word can be bounded by a polynomial in the sizes of the two
  schemes.
* `check_iff`: on a well-formed instance the verifier accepts exactly such words, and `polyCheck`:
  it runs in polynomial time.
* `strongInequivalenceForMonadicRecursionSchemes_mem_NP`: the problem belongs to NP.

The bound on the certificates is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes

/-! ### Evaluation as a stack machine over the letters applied so far -/

/-- A stack of symbols, the next one to be applied at the head. -/
private abbrev Stack := List (Bool × ℕ)

/-- The word chosen by the truth values `u` in a defining statement, in order of application. -/
private def branch (u : ℕ → Bool) (s : ℕ × Stack × Stack) : Stack :=
  (if u s.1 then s.2.1 else s.2.2).reverse

/-- `Emits S us st d Z tr`: when the truth values of the predicates after `m` letters are `us m`,
the stack `st`, started after `d` letters, runs until it is empty, applies the letters `Z` in this
order, and replaces defined symbols at the pairs `tr` of a symbol and a number of letters. -/
private inductive Emits (S : RecursionScheme) (us : ℕ → ℕ → Bool) :
    Stack → ℕ → List ℕ → List (ℕ × ℕ) → Prop
  | nil (d : ℕ) : Emits S us [] d [] []
  | letter {a d : ℕ} {r : Stack} {Z : List ℕ} {tr : List (ℕ × ℕ)} :
      Emits S us r (d + 1) Z tr → Emits S us ((false, a) :: r) d (a :: Z) tr
  | expand {g d : ℕ} {r : Stack} {Z : List ℕ} {tr : List (ℕ × ℕ)} {s : ℕ × Stack × Stack} :
      S[g]? = some s → Emits S us (branch (us d) s ++ r) d Z tr →
        Emits S us ((true, g) :: r) d Z ((g, d) :: tr)

/-- `Gen S us st d Z`: the stack `st`, started after `d` letters, applies the letters `Z` and
stops. -/
private def Gen (S : RecursionScheme) (us : ℕ → ℕ → Bool) (st : Stack) (d : ℕ) (Z : List ℕ) :
    Prop := ∃ tr, Emits S us st d Z tr

private theorem Emits.unique {S : RecursionScheme} {us : ℕ → ℕ → Bool} {st : Stack} {d : ℕ}
    {Z Z' : List ℕ} {tr tr' : List (ℕ × ℕ)} (h : Emits S us st d Z tr)
    (h' : Emits S us st d Z' tr') : Z = Z' ∧ tr = tr' := by
  induction h generalizing Z' tr' with
  | nil d => cases h'; exact ⟨rfl, rfl⟩
  | letter _ ih =>
    cases h' with
    | letter h' => obtain ⟨rfl, rfl⟩ := ih h'; exact ⟨rfl, rfl⟩
  | expand hs _ ih =>
    cases h' with
    | expand hs' h' =>
      obtain rfl := Option.some.inj (hs.symm.trans hs')
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

private theorem Gen.unique {S : RecursionScheme} {us : ℕ → ℕ → Bool} {st : Stack} {d : ℕ}
    {Z Z' : List ℕ} (h : Gen S us st d Z) (h' : Gen S us st d Z') : Z = Z' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact (h.unique h').1

private theorem Emits.append {S : RecursionScheme} {us : ℕ → ℕ → Bool} {st st' : Stack} {d : ℕ}
    {Z Z' : List ℕ} {tr tr' : List (ℕ × ℕ)} (h : Emits S us st d Z tr)
    (h' : Emits S us st' (d + Z.length) Z' tr') :
    Emits S us (st ++ st') d (Z ++ Z') (tr ++ tr') := by
  induction h with
  | nil d => exact h'
  | letter _ ih =>
    refine .letter (ih ?_)
    rwa [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc] at h'
  | expand hs _ ih =>
    have h := ih h'
    rw [List.append_assoc] at h
    exact .expand hs h

private theorem Gen.append {S : RecursionScheme} {us : ℕ → ℕ → Bool} {st st' : Stack} {d : ℕ}
    {Z Z' : List ℕ} (h : Gen S us st d Z) (h' : Gen S us st' (d + Z.length) Z') :
    Gen S us (st ++ st') d (Z ++ Z') := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact ⟨_, h.append h'⟩

/-- The stack of the base symbols `W`. -/
private abbrev base (W : List ℕ) : Stack := W.map (Prod.mk false)

private theorem emits_base (S : RecursionScheme) (us : ℕ → ℕ → Bool) (W : List ℕ) (d : ℕ) :
    Emits S us (base W) d W [] := by
  induction W generalizing d with
  | nil => exact .nil d
  | cons a W ih => exact .letter (ih (d + 1))

/-- Base symbols at the bottom of the stack only add their letters at the end. -/
private theorem Emits.strip {S : RecursionScheme} {us : ℕ → ℕ → Bool} {st : Stack} {W : List ℕ}
    {d : ℕ} {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S us (st ++ base W) d Z tr) :
    ∃ K, Emits S us st d K tr ∧ Z = K ++ W := by
  generalize he : st ++ base W = st₀ at h
  induction h generalizing st with
  | nil d =>
    obtain ⟨rfl, hW⟩ := List.append_eq_nil_iff.mp he
    obtain rfl := List.map_eq_nil_iff.mp hW
    exact ⟨[], .nil d, rfl⟩
  | @letter a d r Z tr h ih =>
    cases st with
    | nil =>
      have hh : Emits S us (base W) d (a :: Z) tr := by
        rw [show base W = (false, a) :: r from he]
        exact .letter h
      obtain ⟨hZ, rfl⟩ := hh.unique (emits_base S us W d)
      exact ⟨[], .nil d, hZ⟩
    | cons s st =>
      obtain ⟨rfl, he'⟩ := List.cons.inj he
      obtain ⟨K, hK, rfl⟩ := ih he'
      exact ⟨a :: K, .letter hK, rfl⟩
  | @expand g d r Z tr s hs h ih =>
    cases st with
    | nil =>
      cases W <;> simp [base] at he
    | cons s' st =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨K, hK, rfl⟩ := ih (st := branch (us d) s ++ st) (List.append_assoc _ _ _)
      exact ⟨K, .expand hs hK, rfl⟩

private theorem gen_append_base {S : RecursionScheme} {us : ℕ → ℕ → Bool} {st : Stack}
    {W : List ℕ} {d : ℕ} {Z : List ℕ} :
    Gen S us (st ++ base W) d Z ↔ ∃ K, Gen S us st d K ∧ Z = K ++ W := by
  constructor
  · rintro ⟨tr, h⟩
    obtain ⟨K, hK, rfl⟩ := h.strip
    exact ⟨K, ⟨tr, hK⟩, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    exact hK.append ⟨[], emits_base S us W _⟩

/-- A run only reads the truth values at the numbers of letters it goes through, so it can be
moved to another start. -/
private theorem Gen.transfer {S : RecursionScheme} {us us' : ℕ → ℕ → Bool} {st : Stack}
    {d d' : ℕ} {Z : List ℕ} (h : Gen S us st d Z)
    (hu : ∀ m ≤ Z.length, ∀ s ∈ S, us' (d' + m) s.1 = us (d + m) s.1) : Gen S us' st d' Z := by
  obtain ⟨tr, h⟩ := h
  induction h generalizing d' with
  | nil d => exact ⟨[], .nil d'⟩
  | @letter a d r Z tr h ih =>
    obtain ⟨tr', h'⟩ := ih (d' := d' + 1) (fun m hm s hs => by
      have := hu (m + 1) (by simpa using hm) s hs
      rwa [Nat.add_right_comm, Nat.add_right_comm d, Nat.add_assoc, Nat.add_assoc d])
    exact ⟨tr', .letter h'⟩
  | @expand g d r Z tr s hs h ih =>
    obtain ⟨tr', h'⟩ := ih hu
    have hb : branch (us' d') s = branch (us d) s := by
      unfold branch
      rw [show us' d' s.1 = us d s.1 from hu 0 (Nat.zero_le _) s (List.mem_of_getElem? hs)]
    exact ⟨_, .expand hs (hb ▸ h')⟩

/-- A run only reads the truth values where it replaces a defined symbol. -/
private theorem Emits.congr {S : RecursionScheme} {us us' : ℕ → ℕ → Bool} {st : Stack} {d : ℕ}
    {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S us st d Z tr)
    (hu : ∀ p ∈ tr, us' p.2 = us p.2) : Emits S us' st d Z tr := by
  induction h with
  | nil d => exact .nil d
  | letter _ ih => exact .letter (ih hu)
  | expand hs _ ih =>
    refine .expand hs ?_
    rw [show us' _ = us _ from hu _ List.mem_cons_self]
    exact ih fun p hp => hu p (List.mem_cons_of_mem _ hp)

/-! ### Stacks with one defined symbol -/

/-- The stack with the defined symbol `g` below the base symbols `v` and above the base symbols
`W`. -/
private abbrev live (v : List ℕ) (g : ℕ) (W : List ℕ) : Stack := base v ++ (true, g) :: base W

/-- Every word of the scheme has at most one defined symbol. -/
private def Linear (S : RecursionScheme) : Prop :=
  ∀ s ∈ S, s.2.1.countP (fun s => s.1) ≤ 1 ∧ s.2.2.countP (fun s => s.1) ≤ 1

private theorem eq_base {st : Stack} (h : st.countP (fun s => s.1) = 0) :
    st = base (st.map Prod.snd) := by
  induction st with
  | nil => rfl
  | cons s st ih =>
    obtain ⟨b, a⟩ := s
    cases b with
    | true => simp at h
    | false => exact congrArg _ (ih (by simpa using h))

private theorem base_or_live (st : Stack) (h : st.countP (fun s => s.1) ≤ 1) :
    (∃ W, st = base W) ∨ ∃ v g W, st = live v g W := by
  induction st with
  | nil => exact .inl ⟨[], rfl⟩
  | cons s st ih =>
    obtain ⟨b, a⟩ := s
    cases b with
    | false =>
      rcases ih (by simpa using h) with ⟨W, rfl⟩ | ⟨v, g, W, rfl⟩
      · exact .inl ⟨a :: W, rfl⟩
      · exact .inr ⟨a :: v, g, W, rfl⟩
    | true =>
      have h₀ : st.countP (fun s => s.1) = 0 := by simpa using h
      exact .inr ⟨[], a, st.map Prod.snd, congrArg _ (eq_base h₀)⟩

private theorem Linear.countP_branch {S : RecursionScheme} (hS : Linear S)
    {s : ℕ × Stack × Stack} (hs : s ∈ S) (u : ℕ → Bool) :
    (branch u s).countP (fun s => s.1) ≤ 1 := by
  unfold branch
  rw [List.countP_reverse]
  split
  · exact (hS s hs).1
  · exact (hS s hs).2

private theorem live_inj {v v' W W' : List ℕ} {g g' : ℕ} (h : live v g W = live v' g' W') :
    v = v' ∧ g = g' ∧ W = W' := by
  induction v generalizing v' with
  | nil =>
    cases v' with
    | nil =>
      obtain ⟨h₁, h₂⟩ := List.cons.inj h
      exact ⟨rfl, (Prod.ext_iff.mp h₁).2, by
        simpa [base, Function.comp_def] using congrArg (List.map Prod.snd) h₂⟩
    | cons a v' => simp [live, base] at h
  | cons a v ih =>
    cases v' with
    | nil => simp [live, base] at h
    | cons a' v' =>
      obtain ⟨h₁, h₂⟩ := List.cons.inj h
      obtain ⟨rfl, hg, hW⟩ := ih h₂
      obtain rfl : a = a' := (Prod.ext_iff.mp h₁).2
      exact ⟨rfl, hg, hW⟩

/-- `Live S us i v g W d A v' g' W'`: started after `d` letters, the stack `live v g W` applies the
letters `A` and, when `i` letters are reached, has just become the stack `live v' g' W'`. -/
private inductive Live (S : RecursionScheme) (us : ℕ → ℕ → Bool) (i : ℕ) :
    List ℕ → ℕ → List ℕ → ℕ → List ℕ → List ℕ → ℕ → List ℕ → Prop
  | here (v : List ℕ) (g : ℕ) (W : List ℕ) : Live S us i v g W i [] v g W
  | letter {a g d g' : ℕ} {v W A v' W' : List ℕ} : d < i →
      Live S us i v g W (d + 1) A v' g' W' → Live S us i (a :: v) g W d (a :: A) v' g' W'
  | expand {g d g' g₁ : ℕ} {W A v' W' v₁ o : List ℕ} {s : ℕ × Stack × Stack} : d < i →
      S[g]? = some s → branch (us d) s = live v₁ g₁ o →
        Live S us i v₁ g₁ (o ++ W) d A v' g' W' → Live S us i [] g W d A v' g' W'

private theorem Live.length {S : RecursionScheme} {us : ℕ → ℕ → Bool} {i g d g' : ℕ}
    {v W A v' W' : List ℕ} (h : Live S us i v g W d A v' g' W') : d + A.length = i := by
  induction h with
  | here => rfl
  | letter _ _ ih => rw [List.length_cons]; omega
  | expand _ _ _ _ ih => exact ih

private theorem Live.out_le {S : RecursionScheme} {us : ℕ → ℕ → Bool} {i g d g' : ℕ}
    {v W A v' W' : List ℕ} (h : Live S us i v g W d A v' g' W') : W.length ≤ W'.length := by
  induction h with
  | here => rfl
  | letter _ _ ih => exact ih
  | expand _ _ _ _ ih => rw [List.length_append] at ih; omega

private theorem live_append (v : List ℕ) (g : ℕ) (o W : List ℕ) :
    live v g o ++ base W = live v g (o ++ W) := by
  simp [live, base]

/-- What lies below the defined symbol only grows. -/
private theorem Live.out_mono {S : RecursionScheme} {us : ℕ → ℕ → Bool} {i j g d g₁ g₂ : ℕ}
    {v W A₁ v₁ W₁ A₂ v₂ W₂ : List ℕ} (h : Live S us i v g W d A₁ v₁ g₁ W₁)
    (h' : Live S us j v g W d A₂ v₂ g₂ W₂) (hij : i ≤ j) : W₁.length ≤ W₂.length := by
  induction h generalizing A₂ with
  | here => exact h'.out_le
  | letter hd _ ih =>
    cases h' with
    | here => omega
    | letter _ h' => exact ih h'
  | expand hd hs hb _ ih =>
    cases h' with
    | here => omega
    | expand _ hs' hb' h' =>
      obtain rfl := Option.some.inj (hs.symm.trans hs')
      obtain ⟨rfl, rfl, rfl⟩ := live_inj (hb.symm.trans hb')
      exact ih h'

private theorem Live.congr {S : RecursionScheme} {us us' : ℕ → ℕ → Bool} {i g d g' : ℕ}
    {v W A v' W' : List ℕ} (h : Live S us i v g W d A v' g' W')
    (hu : ∀ m < i, us' m = us m) : Live S us' i v g W d A v' g' W' := by
  induction h with
  | here => exact .here _ _ _
  | letter hd _ ih => exact .letter hd ih
  | expand hd hs hb _ ih => exact .expand hd hs (by rw [hu _ hd]; exact hb) ih

private theorem Live.gen {S : RecursionScheme} {us : ℕ → ℕ → Bool} {i g d g' : ℕ}
    {v W A v' W' : List ℕ} (h : Live S us i v g W d A v' g' W') {Z : List ℕ} :
    Gen S us (live v g W) d Z ↔ ∃ K, Gen S us (live v' g' W') i K ∧ Z = A ++ K := by
  induction h generalizing Z with
  | here => simp
  | letter hd _ ih =>
    constructor
    · rintro ⟨tr, h⟩
      cases h with
      | letter h =>
        obtain ⟨K, hK, rfl⟩ := ih.mp ⟨_, h⟩
        exact ⟨K, hK, rfl⟩
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨tr, h⟩ := ih.mpr ⟨K, hK, rfl⟩
      exact ⟨tr, .letter h⟩
  | expand hd hs hb _ ih =>
    rw [← ih]
    constructor
    · rintro ⟨tr, h⟩
      cases h with
      | expand hs' h =>
        obtain rfl := Option.some.inj (hs.symm.trans hs')
        rw [hb, live_append] at h
        exact ⟨_, h⟩
    · rintro ⟨tr, h⟩
      refine ⟨_, .expand hs (tr := tr) ?_⟩
      rwa [hb, live_append]

/-- A run that still has a defined symbol to replace after `i` letters has one on its stack when
it gets there. -/
private theorem Emits.exists_live {S : RecursionScheme} (hS : Linear S) {us : ℕ → ℕ → Bool}
    {i g d : ℕ} {v W Z : List ℕ} {tr : List (ℕ × ℕ)}
    (h : Emits S us (live v g W) d Z tr) {e : ℕ × ℕ} (he : e ∈ tr) (hd : d ≤ i) (hi : i ≤ e.2) :
    ∃ A v' g' W', Live S us i v g W d A v' g' W' := by
  generalize hst : live v g W = st at h
  induction h generalizing v g W with
  | nil d => simp at he
  | @letter a d r Z tr h ih =>
    cases v with
    | nil => simp [live, base] at hst
    | cons b v =>
      obtain ⟨h₁, h₂⟩ := List.cons.inj hst
      rcases Nat.eq_or_lt_of_le hd with rfl | hd
      · exact ⟨[], _, _, _, .here _ _ _⟩
      · obtain ⟨A, v', g', W', hl⟩ := ih he hd h₂
        exact ⟨b :: A, v', g', W', .letter hd hl⟩
  | @expand k d r Z tr s hs h ih =>
    rcases Nat.eq_or_lt_of_le hd with rfl | hd
    · exact ⟨[], _, _, _, .here _ _ _⟩
    cases v with
    | cons b v => simp [live, base] at hst
    | nil =>
      obtain ⟨h₁, rfl⟩ := List.cons.inj hst
      obtain rfl : g = k := (Prod.ext_iff.mp h₁).2
      have he' : e ∈ tr := by
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd hi (Nat.not_le.mpr hd)
        · exact he
      rcases base_or_live _ (hS.countP_branch (List.mem_of_getElem? hs) (us d)) with
        ⟨o, ho⟩ | ⟨v₁, g₁, o, ho⟩
      · rw [ho, show base o ++ base W = base (o ++ W) by simp [base]] at h
        rw [(h.unique (emits_base S us _ d)).2] at he'
        simp at he'
      · obtain ⟨A, v', g', W', hl⟩ := ih he' hd.le (by rw [ho, live_append])
        exact ⟨A, v', g', W', .expand hd hs ho hl⟩

/-! ### Removing the letters between two visits to the same state -/

/-- The truth values `us` with those for `i, …, j - 1` letters removed. -/
private def cut (us : ℕ → ℕ → Bool) (i j : ℕ) : ℕ → ℕ → Bool :=
  fun m => if m < i then us m else us (j + (m - i))

private theorem cut_of_lt {us : ℕ → ℕ → Bool} {i j m : ℕ} (h : m < i) : cut us i j m = us m :=
  ite_eq_left h

private theorem cut_add (us : ℕ → ℕ → Bool) (i j m : ℕ) : cut us i j (i + m) = us (j + m) := by
  rw [cut, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The letters applied after the removal: the first `i` letters, those that the state reached there
applies from `j` letters on, and the base symbols below that state. -/
private theorem Live.gen_cut {S : RecursionScheme} {us : ℕ → ℕ → Bool} {i j k₀ g : ℕ}
    {A v W Z : List ℕ} (h : Live S us i [] k₀ [] 0 A v g W) :
    Gen S (cut us i j) [(true, k₀)] 0 Z ↔
      ∃ K, Gen S us (live v g []) j K ∧ Z = A ++ (K ++ W) := by
  have h' := h.congr (us' := cut us i j) fun m hm => cut_of_lt hm
  have hl (K : List ℕ) : Gen S (cut us i j) (live v g []) i K ↔ Gen S us (live v g []) j K :=
    ⟨fun h => h.transfer fun m _ s _ => by rw [cut_add],
      fun h => h.transfer fun m _ s _ => by rw [cut_add]⟩
  refine h'.gen.trans ⟨?_, ?_⟩
  · rintro ⟨K, hK, rfl⟩
    rw [show live v g W = live v g [] ++ base W by rw [live_append]; rfl, gen_append_base] at hK
    obtain ⟨K, hK, rfl⟩ := hK
    exact ⟨K, (hl K).mp hK, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    refine ⟨K ++ W, ?_, rfl⟩
    rw [show live v g W = live v g [] ++ base W by rw [live_append]; rfl, gen_append_base]
    exact ⟨K, (hl K).mpr hK, rfl⟩

private theorem Live.gen_self {S : RecursionScheme} {us : ℕ → ℕ → Bool} {i k₀ g : ℕ}
    {A v W Z : List ℕ} (h : Live S us i [] k₀ [] 0 A v g W) :
    Gen S us [(true, k₀)] 0 Z ↔ ∃ K, Gen S us (live v g []) i K ∧ Z = A ++ (K ++ W) := by
  have hc : cut us i i = us := by
    funext m
    unfold cut
    split
    · rfl
    · rw [show i + (m - i) = m by omega]
  rw [← h.gen_cut, hc]

/-- If a scheme never has a defined symbol on its stack after `i` letters, the letters it applies
after the removal are those it applies before. -/
private theorem gen_of_not_live {S : RecursionScheme} (hS : Linear S) {us : ℕ → ℕ → Bool}
    {i j k₀ : ℕ} {Z : List ℕ} (hn : ¬ ∃ A v g W, Live S us i [] k₀ [] 0 A v g W)
    (h : Gen S (cut us i j) [(true, k₀)] 0 Z) : Gen S us [(true, k₀)] 0 Z := by
  obtain ⟨tr, h⟩ := h
  refine ⟨tr, h.congr fun p hp => ?_⟩
  by_cases hi : i ≤ p.2
  · obtain ⟨A, v, g, W, hl⟩ := Emits.exists_live hS (v := []) (W := []) h hp (Nat.zero_le i) hi
    exact (hn ⟨A, v, g, W, hl.congr fun m hm => (cut_of_lt hm).symm⟩).elim
  · exact (cut_of_lt (Nat.lt_of_not_le hi)).symm

/-- Two equations between words with a common left part and a common right part give a third. -/
private theorem append_swap {K K' L L' x x' y y' : List ℕ} (h₁ : K ++ x = L ++ x')
    (h₂ : K ++ y = L ++ y') (h₃ : K' ++ x = L' ++ x') : K' ++ y = L' ++ y' := by
  rcases List.append_eq_append_iff.mp h₁ with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · rw [List.append_assoc, List.append_cancel_left_eq] at h₂
    rw [← List.append_assoc, List.append_cancel_right_eq] at h₃
    rw [h₂, ← h₃, List.append_assoc]
  · rw [List.append_assoc, List.append_cancel_left_eq] at h₂
    rw [← List.append_assoc, List.append_cancel_right_eq] at h₃
    rw [← h₂, h₃, List.append_assoc]

/-- `Separates S T k₀ us Z`: with the truth values `us`, the scheme `S` applies the letters `Z`
to compute `g_{k₀}`, and `T` does not. -/
private def Separates (S T : RecursionScheme) (k₀ : ℕ) (us : ℕ → ℕ → Bool) (Z : List ℕ) : Prop :=
  Gen S us [(true, k₀)] 0 Z ∧ ¬ Gen T us [(true, k₀)] 0 Z

/-- In a shortest separating run, the pair of states of the two schemes does not occur after three
different numbers of letters. -/
private theorem no_three {S T : RecursionScheme} (hT : Linear T) {k₀ : ℕ} {us : ℕ → ℕ → Bool}
    {Z : List ℕ} (hsep : Separates S T k₀ us Z)
    (hmin : ∀ us' Z', Separates S T k₀ us' Z' → Z.length ≤ Z'.length) {i j k g : ℕ}
    (hij : i < j) (hjk : j < k) {v Aᵢ Aⱼ Aₖ Wᵢ Wⱼ Wₖ : List ℕ}
    (hᵢ : Live S us i [] k₀ [] 0 Aᵢ v g Wᵢ) (hⱼ : Live S us j [] k₀ [] 0 Aⱼ v g Wⱼ)
    (hₖ : Live S us k [] k₀ [] 0 Aₖ v g Wₖ)
    (ht : (∃ v' g', ∀ m, m = i ∨ m = j ∨ m = k → ∃ A W, Live T us m [] k₀ [] 0 A v' g' W) ∨
      ∀ m, m = i ∨ m = j ∨ m = k → ¬ ∃ A v' g' W, Live T us m [] k₀ [] 0 A v' g' W) : False := by
  obtain ⟨hZ, hZ'⟩ := hsep
  obtain ⟨Kⱼ, hKⱼ, hZⱼ⟩ := hⱼ.gen_self.mp hZ
  obtain ⟨Kₖ, hKₖ, hZₖ⟩ := hₖ.gen_self.mp hZ
  have lᵢ := hᵢ.length
  have lⱼ := hⱼ.length
  have lₖ := hₖ.length
  have wij := hᵢ.out_mono hⱼ hij.le
  have wjk := hⱼ.out_mono hₖ hjk.le
  have cⱼ := congrArg List.length hZⱼ
  have cₖ := congrArg List.length hZₖ
  simp only [List.length_append] at cⱼ cₖ
  have short (us' : ℕ → ℕ → Bool) (Z' : List ℕ) (h : Gen S us' [(true, k₀)] 0 Z')
      (hl : Z'.length < Z.length) : Gen T us' [(true, k₀)] 0 Z' := by
    by_contra hn
    exact Nat.not_le.mpr hl (hmin us' Z' ⟨h, hn⟩)
  have h₁ := short _ _ (hᵢ.gen_cut.mpr ⟨Kⱼ, hKⱼ, rfl⟩) (by
    simp only [List.length_append]; omega)
  have h₂ := short _ _ (hᵢ.gen_cut.mpr ⟨Kₖ, hKₖ, rfl⟩) (by
    simp only [List.length_append]; omega)
  have h₃ := short _ _ (hⱼ.gen_cut.mpr ⟨Kₖ, hKₖ, rfl⟩) (by
    simp only [List.length_append]; omega)
  rcases ht with ⟨v', g', ht⟩ | ht
  · obtain ⟨Bᵢ, Xᵢ, tᵢ⟩ := ht i (.inl rfl)
    obtain ⟨Bⱼ, Xⱼ, tⱼ⟩ := ht j (.inr (.inl rfl))
    obtain ⟨Lⱼ, hLⱼ, e₁⟩ := tᵢ.gen_cut.mp h₁
    obtain ⟨Lₖ, hLₖ, e₂⟩ := tᵢ.gen_cut.mp h₂
    obtain ⟨Lₖ', hLₖ', e₃⟩ := tⱼ.gen_cut.mp h₃
    obtain rfl := hLₖ.unique hLₖ'
    have mᵢ := tᵢ.length
    have mⱼ := tⱼ.length
    have f₁ := List.append_inj_right e₁ (by omega)
    have f₂ := List.append_inj_right e₂ (by omega)
    obtain ⟨rfl, f₃⟩ := List.append_inj e₃ (by omega)
    refine hZ' (tⱼ.gen_self.mpr ⟨Lⱼ, hLⱼ, ?_⟩)
    rw [hZⱼ, append_swap f₂ f₃ f₁]
  · have hn := ht i (.inl rfl)
    have he := (gen_of_not_live hT hn h₁).unique (gen_of_not_live hT hn h₂)
    rw [List.append_cancel_left_eq, List.append_cancel_right_eq] at he
    have h₄ := gen_of_not_live hT (ht j (.inr (.inl rfl))) h₃
    rw [← he, ← hZⱼ] at h₄
    exact hZ' h₄

/-! ### The number of states -/

/-- The base symbols still to be applied and the defined symbol after them, at each position of
the stack `st` down to its first defined symbol. -/
private def statesOf : Stack → List (List ℕ × ℕ)
  | [] => []
  | (true, g) :: _ => [([], g)]
  | (false, a) :: st =>
    ((statesOf st).head?.map fun c => (a :: c.1, c.2)).toList ++ statesOf st

private theorem statesOf_live (v : List ℕ) (g : ℕ) (W : List ℕ) :
    statesOf (live v g W) = v.tails.map fun v' => (v', g) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have hd : (v.tails.map fun v' => (v', g)).head? = some (v, g) := by cases v <;> rfl
    change ((statesOf (live v g W)).head?.map fun c => (a :: c.1, c.2)).toList ++
      statesOf (live v g W) = _
    rw [ih, hd, List.tails]
    rfl

private theorem length_statesOf_le (st : Stack) : (statesOf st).length ≤ st.length := by
  induction st with
  | nil => rfl
  | cons s st ih =>
    obtain ⟨b, a⟩ := s
    cases b with
    | true => simp [statesOf]
    | false =>
      have : ((statesOf st).head?.map fun c => (a :: c.1, c.2)).toList.length ≤ 1 := by
        cases (statesOf st).head? <;> simp
      simp only [statesOf, List.length_append, List.length_cons]
      omega

/-- The number of symbols in all words of a scheme. -/
private def size (S : RecursionScheme) : ℕ := (S.map fun s => s.2.1.length + s.2.2.length).sum

/-- The states a scheme can go through when it computes `g_{k₀}`. -/
private def states (S : RecursionScheme) (k₀ : ℕ) : Finset (List ℕ × ℕ) :=
  (([], k₀) :: S.flatMap fun s =>
    statesOf s.2.1.reverse ++ statesOf s.2.2.reverse).toFinset

private theorem card_states_le (S : RecursionScheme) (k₀ : ℕ) :
    (states S k₀).card ≤ size S + 1 := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_cons, List.length_flatMap, size]
  refine Nat.succ_le_succ (List.sum_le_sum fun s _ => ?_)
  have h₁ := length_statesOf_le s.2.1.reverse
  have h₂ := length_statesOf_le s.2.2.reverse
  rw [List.length_reverse] at h₁ h₂
  rw [List.length_append]
  omega

private theorem Live.mem_states {S : RecursionScheme} {us : ℕ → ℕ → Bool} {i k₀ g : ℕ}
    {A v W : List ℕ} (h : Live S us i [] k₀ [] 0 A v g W) : (v, g) ∈ states S k₀ := by
  suffices H : ∀ {i v₀ g₀ W₀ d A v g W}, Live S us i v₀ g₀ W₀ d A v g W →
      (∀ v', v' <:+ v₀ → (v', g₀) ∈ states S k₀) → ∀ v', v' <:+ v → (v', g) ∈ states S k₀ by
    refine H h (fun v' hv => ?_) v List.suffix_rfl
    rw [List.suffix_nil.mp hv]
    exact List.mem_toFinset.mpr List.mem_cons_self
  intro i v₀ g₀ W₀ d A v g W h
  induction h with
  | here => exact id
  | letter _ _ ih => exact fun hs => ih fun v' hv => hs v' (hv.trans (List.suffix_cons _ _))
  | @expand g d g' g₁ W A v' W' v₁ o s hd hs hb _ ih =>
    refine fun _ => ih fun v' hv => List.mem_toFinset.mpr (List.mem_cons_of_mem _ ?_)
    have hm : (v', g₁) ∈ statesOf (branch (us d) s) := by
      rw [hb, statesOf_live]
      exact List.mem_map.mpr ⟨v', (List.mem_tails _ _).mpr hv, rfl⟩
    refine List.mem_flatMap.mpr ⟨s, List.mem_of_getElem? hs, List.mem_append.mpr ?_⟩
    unfold branch at hm
    split at hm
    · exact .inl hm
    · exact .inr hm

/-! ### The number of replaced symbols -/

/-- With only base symbols below it, a defined symbol makes the same replacements on its own. -/
private theorem Emits.single {S : RecursionScheme} {us : ℕ → ℕ → Bool} {g d : ℕ} {r : Stack}
    {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S us ((true, g) :: r) d Z tr)
    (hr : r.countP (fun s => s.1) = 0) : ∃ K, Emits S us [(true, g)] d K tr := by
  rw [eq_base hr] at h
  obtain ⟨K, hK, -⟩ := Emits.strip (st := [(true, g)]) h
  exact ⟨K, hK⟩

private theorem Linear.countP_replace {S : RecursionScheme} (hS : Linear S) {g : ℕ} {r : Stack}
    {s : ℕ × Stack × Stack} (hs : S[g]? = some s) (u : ℕ → Bool)
    (hr : r.countP (fun s => s.1) = 0) : (branch u s ++ r).countP (fun s => s.1) ≤ 1 := by
  rw [List.countP_append, hr]
  exact hS.countP_branch (List.mem_of_getElem? hs) u

/-- Each replacement in a run starts a run of the replaced symbol with no more replacements. -/
private theorem Emits.sub_run {S : RecursionScheme} (hS : Linear S) {us : ℕ → ℕ → Bool}
    {st : Stack} {d : ℕ} {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S us st d Z tr)
    (hst : st.countP (fun s => s.1) ≤ 1) {p : ℕ × ℕ} (hp : p ∈ tr) :
    ∃ K tr', Emits S us [(true, p.1)] p.2 K tr' ∧ tr'.length ≤ tr.length := by
  induction h with
  | nil d => simp at hp
  | letter _ ih => exact ih (by simpa using hst) hp
  | @expand g d r Z tr s hs h ih =>
    have hr : r.countP (fun s => s.1) = 0 := by simpa using hst
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨K, hK⟩ := (Emits.expand hs h).single hr
      exact ⟨K, _, hK, le_rfl⟩
    · obtain ⟨K, tr', hK, hl⟩ := ih (hS.countP_replace hs _ hr) hp
      exact ⟨K, tr', hK, hl.trans (Nat.le_succ _)⟩

/-- No defined symbol is replaced twice after the same number of letters. -/
private theorem Emits.nodup {S : RecursionScheme} (hS : Linear S) {us : ℕ → ℕ → Bool}
    {st : Stack} {d : ℕ} {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S us st d Z tr)
    (hst : st.countP (fun s => s.1) ≤ 1) : tr.Nodup := by
  induction h with
  | nil d => exact List.nodup_nil
  | letter _ ih => exact ih (by simpa using hst)
  | @expand g d r Z tr s hs h ih =>
    have hr : r.countP (fun s => s.1) = 0 := by simpa using hst
    have hb := hS.countP_replace hs (us d) hr
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hb⟩
    obtain ⟨K, tr', hK, hl⟩ := h.sub_run hS hb hm
    obtain ⟨K', hK'⟩ := (Emits.expand hs h).single hr
    rw [(hK.unique hK').2, List.length_cons] at hl
    omega

private theorem Emits.mem_trace {S : RecursionScheme} {us : ℕ → ℕ → Bool} {st : Stack} {d : ℕ}
    {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S us st d Z tr) {p : ℕ × ℕ} (hp : p ∈ tr) :
    p.1 < S.length ∧ d ≤ p.2 ∧ p.2 ≤ d + Z.length := by
  induction h with
  | nil d => simp at hp
  | letter _ ih =>
    have := ih hp
    rw [List.length_cons]
    omega
  | expand hs _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨(List.getElem?_eq_some_iff.mp hs).1, le_rfl, Nat.le_add_right _ _⟩
    · exact ih hp

private theorem length_branch_le {S : RecursionScheme} {s : ℕ × Stack × Stack} (hs : s ∈ S)
    (u : ℕ → Bool) : (branch u s).length ≤ size S := by
  have h : s.2.1.length + s.2.2.length ≤ size S :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  unfold branch
  rw [List.length_reverse]
  split <;> omega

private theorem Emits.length_le {S : RecursionScheme} {us : ℕ → ℕ → Bool} {st : Stack} {d : ℕ}
    {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S us st d Z tr) :
    Z.length ≤ st.length + size S * tr.length := by
  induction h with
  | nil d => simp
  | letter _ ih => simp only [List.length_cons]; omega
  | @expand g d r Z tr s hs _ ih =>
    have := length_branch_le (List.mem_of_getElem? hs) (us d)
    simp only [List.length_append, List.length_cons, Nat.mul_add_one] at ih ⊢
    omega

/-- The replacements are bounded by the defined symbols and the numbers of letters at which they
happen. -/
private theorem Emits.length_trace_le {S : RecursionScheme} (hS : Linear S) {us : ℕ → ℕ → Bool}
    {k₀ : ℕ} {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S us [(true, k₀)] 0 Z tr)
    (D : Finset ℕ) (hD : ∀ p ∈ tr, p.2 ∈ D) : tr.length ≤ S.length * D.card := by
  rw [← List.toFinset_card_of_nodup (h.nodup hS (by simp)), ← Finset.card_range S.length,
    ← Finset.card_product]
  refine Finset.card_le_card fun p hp => ?_
  have hp := List.mem_toFinset.mp hp
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (h.mem_trace hp).1, hD p hp⟩

private theorem Emits.steps_le {S : RecursionScheme} (hS : Linear S) {us : ℕ → ℕ → Bool}
    {k₀ : ℕ} {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S us [(true, k₀)] 0 Z tr) :
    Z.length + tr.length ≤ (Z.length + 1) * (S.length + 1) := by
  have := h.length_trace_le hS (Finset.range (Z.length + 1)) fun p hp =>
    Finset.mem_range.mpr (by have := (h.mem_trace hp).2.2; omega)
  rw [Finset.card_range, Nat.mul_comm] at this
  rw [Nat.mul_add_one]
  omega

/-! ### A short separating run -/

/-- In a shortest separating run, the scheme `S` replaces symbols after few different numbers of
letters. -/
private theorem card_depths_le {S T : RecursionScheme} (hS : Linear S) (hT : Linear T) {k₀ : ℕ}
    {us : ℕ → ℕ → Bool} {Z : List ℕ} {tr : List (ℕ × ℕ)}
    (h : Emits S us [(true, k₀)] 0 Z tr) (hn : ¬ Gen T us [(true, k₀)] 0 Z)
    (hmin : ∀ us' Z', Separates S T k₀ us' Z' → Z.length ≤ Z'.length) :
    (tr.map Prod.snd).toFinset.card ≤
      (states S k₀).card * ((states T k₀).card + 1) * 2 := by
  classical
  let D := (tr.map Prod.snd).toFinset
  have hl : ∀ i ∈ D, ∃ (c : List ℕ × ℕ) (A W : List ℕ),
      Live S us i [] k₀ [] 0 A c.1 c.2 W := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨A, v, g, W, hl⟩ :=
      Emits.exists_live hS (v := []) (W := []) h hp (Nat.zero_le p.2) le_rfl
    exact ⟨(v, g), A, W, hl⟩
  choose! c A W hc using hl
  let t (i : ℕ) : Option (List ℕ × ℕ) :=
    if h : ∃ (c : List ℕ × ℕ) (A W : List ℕ), Live T us i [] k₀ [] 0 A c.1 c.2 W then
      some h.choose else none
  by_contra hlt
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := D) (t := states S k₀ ×ˢ (states T k₀).insertNone) (f := fun i => (c i, t i)) (n := 2)
    (fun i hi => Finset.mem_product.mpr ⟨(hc i hi).mem_states, by
      by_cases ht : ∃ (c : List ℕ × ℕ) (A W : List ℕ), Live T us i [] k₀ [] 0 A c.1 c.2 W
      · obtain ⟨A, W, hl⟩ := ht.choose_spec
        simp only [t, dite_eq_left ht, Finset.some_mem_insertNone]
        exact hl.mem_states
      · simp only [t, dite_eq_right ht, Finset.none_mem_insertNone]⟩)
    (by rw [Finset.card_product, Finset.card_insertNone]; exact Nat.lt_of_not_le hlt)
  obtain ⟨E, hE, hE₃⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hy)
  let e := E.orderEmbOfFin hE₃
  have he (m : Fin 3) : e m ∈ D ∧ c (e m) = y.1 ∧ t (e m) = y.2 := by
    have := Finset.mem_filter.mp (hE (E.orderEmbOfFin_mem hE₃ m))
    exact ⟨this.1, (Prod.ext_iff.mp this.2).1, (Prod.ext_iff.mp this.2).2⟩
  have hS' (m : Fin 3) : Live S us (e m) [] k₀ [] 0 (A (e m)) y.1.1 y.1.2 (W (e m)) := by
    have := hc (e m) (he m).1
    rwa [(he m).2.1] at this
  refine no_three hT ⟨⟨tr, h⟩, hn⟩ hmin (e.strictMono (by decide : (0 : Fin 3) < 1))
    (e.strictMono (by decide : (1 : Fin 3) < 2)) (hS' 0) (hS' 1) (hS' 2) ?_
  cases hy₂ : y.2 with
  | none =>
    refine .inr fun m hm => ?_
    have hf (x : Fin 3) : ¬ ∃ A v' g' W, Live T us (e x) [] k₀ [] 0 A v' g' W := by
      rintro ⟨A, v', g', W, hl⟩
      have hx := (he x).2.2
      rw [hy₂] at hx
      simp only [t] at hx
      rw [dite_eq_left ⟨(v', g'), A, W, hl⟩] at hx
      cases hx
    rcases hm with rfl | rfl | rfl
    exacts [hf 0, hf 1, hf 2]
  | some c' =>
    refine .inl ⟨c'.1, c'.2, fun m hm => ?_⟩
    have hf (x : Fin 3) : ∃ A W, Live T us (e x) [] k₀ [] 0 A c'.1 c'.2 W := by
      have hx := (he x).2.2
      rw [hy₂] at hx
      simp only [t] at hx
      split at hx
      · next hh =>
        obtain rfl := Option.some.inj hx
        exact hh.choose_spec
      · cases hx
    rcases hm with rfl | rfl | rfl
    exacts [hf 0, hf 1, hf 2]

/-- A separating run can be chosen with a number of letters polynomial in the sizes of the
schemes. -/
private theorem exists_short {S T : RecursionScheme} (hS : Linear S) (hT : Linear T) {k₀ : ℕ}
    (h : ∃ us Z, Separates S T k₀ us Z) :
    ∃ us Z, Separates S T k₀ us Z ∧
      Z.length ≤ 1 + size S * (S.length * ((size S + 1) * (size T + 2) * 2)) := by
  classical
  have hex : ∃ n us Z, Separates S T k₀ us Z ∧ Z.length = n := by
    obtain ⟨us, Z, h⟩ := h
    exact ⟨_, us, Z, h, rfl⟩
  obtain ⟨us, Z, h, hl⟩ := Nat.find_spec hex
  have hmin (us' : ℕ → ℕ → Bool) (Z' : List ℕ) (h' : Separates S T k₀ us' Z') :
      Z.length ≤ Z'.length := hl ▸ Nat.find_min' hex ⟨us', Z', h', rfl⟩
  refine ⟨us, Z, h, ?_⟩
  obtain ⟨⟨tr, hZ⟩, hn⟩ := h
  have h₁ := card_depths_le hS hT hZ hn hmin
  have h₂ := hZ.length_trace_le hS (tr.map Prod.snd).toFinset fun p hp =>
    List.mem_toFinset.mpr (List.mem_map_of_mem hp)
  refine hZ.length_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h₂.trans ?_)) 1)
  refine Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_right _ ?_))
  exact Nat.mul_le_mul (card_states_le S k₀) (Nat.succ_le_succ (card_states_le T k₀))

/-! ### Interpretations and truth values along the letters applied -/

section Interpretation

variable {D : Type} {S T : RecursionScheme} {F : ℕ → D → D} {P : ℕ → D → Bool}

private theorem Computes.unique {w : Stack} {x y z : D} (h : Computes S F P w x y)
    (h' : Computes S F P w x z) : y = z := by
  induction h generalizing z with
  | nil x => cases h'; rfl
  | base k w x y _ ih => cases h' with | base _ _ _ y' h' => rw [ih h']
  | defined k j α β w x y z hs _ _ ih₁ ih₂ =>
    cases h' with
    | defined _ j' α' β' _ _ y' _ hs' h₁ h₂ =>
      obtain rfl := ih₁ h₁
      obtain ⟨rfl, rfl, rfl⟩ : j = j' ∧ α = α' ∧ β = β' := by simpa using hs.symm.trans hs'
      exact ih₂ h₂

private theorem computes_append {w w' : Stack} {x z : D} :
    Computes S F P (w ++ w') x z ↔ ∃ y, Computes S F P w' x y ∧ Computes S F P w y z := by
  induction w generalizing z with
  | nil =>
    refine ⟨fun h => ⟨z, h, .nil z⟩, ?_⟩
    rintro ⟨y, h, h'⟩
    cases h'
    exact h
  | cons s w ih =>
    constructor
    · intro h
      cases h with
      | base k _ _ y h =>
        obtain ⟨y', h₁, h₂⟩ := ih.mp h
        exact ⟨y', h₁, .base _ _ _ _ h₂⟩
      | defined k j α β _ _ y _ hs h h' =>
        obtain ⟨y', h₁, h₂⟩ := ih.mp h
        exact ⟨y', h₁, .defined _ _ _ _ _ _ _ _ hs h₂ h'⟩
    · rintro ⟨y', h₁, h⟩
      cases h with
      | base k _ _ y h => exact .base _ _ _ _ (ih.mpr ⟨y', h₁, h⟩)
      | defined k j α β _ _ y _ hs h h' =>
        exact .defined _ _ _ _ _ _ _ _ hs (ih.mpr ⟨y', h₁, h⟩) h'

/-- The value of the letters `Z`, applied in order to `x`. -/
private def applyAll (F : ℕ → D → D) (Z : List ℕ) (x : D) : D := Z.foldl (fun x a => F a x) x

/-- The truth values `us` from `d` on are those of `P` along the letters `Z` applied to `x`. -/
private def Along (S : RecursionScheme) (F : ℕ → D → D) (P : ℕ → D → Bool) (us : ℕ → ℕ → Bool)
    (d : ℕ) (Z : List ℕ) (x : D) : Prop :=
  ∀ m ≤ Z.length, ∀ s ∈ S, us (d + m) s.1 = P s.1 (applyAll F (Z.take m) x)

/-- A run computes a value in every interpretation with these truth values. -/
private theorem Gen.computes {us : ℕ → ℕ → Bool} {st : Stack} {d : ℕ} {Z : List ℕ} {x : D}
    (h : Gen S us st d Z) (hu : Along S F P us d Z x) :
    Computes S F P st.reverse x (applyAll F Z x) := by
  obtain ⟨tr, h⟩ := h
  induction h generalizing x with
  | nil d => exact .nil x
  | @letter a d r Z tr _ ih =>
    rw [List.reverse_cons, computes_append]
    refine ⟨F a x, .base _ _ _ _ (.nil x), ih fun m hm s hs => ?_⟩
    have := hu (m + 1) (by simpa using hm) s hs
    rwa [Nat.add_right_comm, Nat.add_assoc]
  | @expand g d r Z tr s hs _ ih =>
    have h := ih hu
    rw [List.reverse_append, computes_append] at h
    obtain ⟨y, h₁, h₂⟩ := h
    rw [List.reverse_cons, computes_append]
    have hb : (branch (us d) s).reverse = if P s.1 x then s.2.1 else s.2.2 := by
      rw [branch, List.reverse_reverse,
        show us d s.1 = P s.1 x from hu 0 (Nat.zero_le _) s (List.mem_of_getElem? hs)]
    exact ⟨y, .defined _ s.1 s.2.1 s.2.2 _ _ _ _ hs (.nil x) (hb ▸ h₁), h₂⟩

private theorem applyAll_append (Z Z' : List ℕ) (x : D) :
    applyAll F (Z ++ Z') x = applyAll F Z' (applyAll F Z x) := List.foldl_append

/-- A computed value comes from a run. -/
private theorem Computes.gen {w : Stack} {x y : D} (h : Computes S F P w x y) :
    ∃ Z, y = applyAll F Z x ∧
      ∀ us d, Along S F P us d Z x → Gen S us w.reverse d Z := by
  induction h with
  | nil x => exact ⟨[], rfl, fun us d _ => ⟨[], .nil d⟩⟩
  | base k w x y _ ih =>
    obtain ⟨Z, rfl, hZ⟩ := ih
    refine ⟨Z ++ [k], by rw [applyAll_append]; rfl, fun us d hu => ?_⟩
    rw [List.reverse_cons]
    refine (hZ us d fun m hm s hs => ?_).append ⟨[], .letter (.nil _)⟩
    rw [hu m (by rw [List.length_append]; omega) s hs, List.take_append_of_le_length hm]
  | defined k j α β w x y z hs _ _ ih₁ ih₂ =>
    obtain ⟨Z₁, rfl, h₁⟩ := ih₁
    obtain ⟨Z₂, rfl, h₂⟩ := ih₂
    refine ⟨Z₁ ++ Z₂, (applyAll_append _ _ _).symm, fun us d hu => ?_⟩
    rw [List.reverse_cons]
    refine (h₁ us d fun m hm s hs => ?_).append ?_
    · rw [hu m (by rw [List.length_append]; omega) s hs, List.take_append_of_le_length hm]
    · have hu₂ : Along S F P us (d + Z₁.length) Z₂ (applyAll F Z₁ x) := fun m hm s hs => by
        rw [Nat.add_assoc, hu (Z₁.length + m) (by rw [List.length_append]; omega) s hs,
          ← applyAll_append, List.take_length_add_append]
      obtain ⟨tr, h⟩ := h₂ us _ hu₂
      have hj : us (d + Z₁.length) j = P j (applyAll F Z₁ x) :=
        hu₂ 0 (Nat.zero_le _) _ (List.mem_of_getElem? hs)
      refine ⟨_, .expand hs (tr := tr) ?_⟩
      rwa [List.append_nil, branch, hj]

/-- A value of `S` that is not one of `T` gives a separating run. -/
private theorem exists_separates {k₀ : ℕ} {x₀ v : D} (h : DefinesValue S F P k₀ x₀ v)
    (h' : ¬ DefinesValue T F P k₀ x₀ v) : ∃ us Z, Separates S T k₀ us Z := by
  obtain ⟨Z, rfl, hZ⟩ := Computes.gen h
  have hu (S : RecursionScheme) :
      Along S F P (fun m j => P j (applyAll F (Z.take m) x₀)) 0 Z x₀ := fun m _ s _ => by
    rw [Nat.zero_add]
  exact ⟨_, Z, hZ _ 0 (hu S), fun hT => h' (hT.computes (hu T))⟩

end Interpretation

/-- A separating run gives a value of `S` that is not one of `T` in the interpretation on words,
where a function symbol is prepended to its argument. -/
private theorem Separates.interpretation {S T : RecursionScheme} {k₀ : ℕ} {us : ℕ → ℕ → Bool}
    {Z : List ℕ} (h : Separates S T k₀ us Z) :
    DefinesValue S List.cons (fun j (x : List ℕ) => us x.length j) k₀ [] Z.reverse ∧
      ¬ DefinesValue T List.cons (fun j (x : List ℕ) => us x.length j) k₀ [] Z.reverse := by
  have ha (Z x : List ℕ) : applyAll List.cons Z x = Z.reverse ++ x := by
    induction Z generalizing x with
    | nil => rfl
    | cons a Z ih =>
      rw [List.reverse_cons, List.append_assoc]
      exact ih (a :: x)
  have hu (S : RecursionScheme) :
      Along S List.cons (fun j (x : List ℕ) => us x.length j) us 0 Z [] := fun m hm s _ => by
    rw [ha, List.append_nil, Nat.zero_add]
    change us m s.1 = us (Z.take m).reverse.length s.1
    rw [List.length_reverse, List.length_take, Nat.min_eq_left hm]
  refine ⟨?_, fun hT => h.2 ?_⟩
  · have := h.1.computes (hu S)
    rwa [ha, List.append_nil] at this
  · obtain ⟨Z', hZ', hg⟩ := Computes.gen hT
    rw [ha, List.append_nil, List.reverse_inj] at hZ'
    exact hZ' ▸ hg us 0 (hZ' ▸ hu T)

/-- An instance is feasible exactly when one of its two schemes has a separating run. -/
private theorem feasible_iff (i : StrongInequivalenceForMonadicRecursionSchemesInstance) :
    StrongInequivalenceForMonadicRecursionSchemesFeasible i ↔
      (∃ us Z, Separates i.2.2.2.2.1 i.2.2.2.2.2 i.2.2.2.1 us Z) ∨
        ∃ us Z, Separates i.2.2.2.2.2 i.2.2.2.2.1 i.2.2.2.1 us Z := by
  constructor
  · rintro ⟨D, F, P, x₀, ⟨v, w, hv, hw, hne⟩ | ⟨⟨v, hv⟩, hn⟩ | ⟨hn, w, hw⟩⟩
    · exact .inl (exists_separates hv fun h => hne (Computes.unique h hw))
    · exact .inl (exists_separates hv fun h => hn ⟨v, h⟩)
    · exact .inr (exists_separates hw fun h => hn ⟨w, h⟩)
  · rintro (⟨us, Z, h⟩ | ⟨us, Z, h⟩)
    · obtain ⟨hv, hn⟩ := h.interpretation
      refine ⟨List ℕ, List.cons, fun j x => us x.length j, [], ?_⟩
      by_cases hw : ∃ w, DefinesValue i.2.2.2.2.2 List.cons
        (fun j (x : List ℕ) => us x.length j) i.2.2.2.1 [] w
      · obtain ⟨w, hw⟩ := hw
        exact .inl ⟨_, w, hv, hw, fun he => hn (he ▸ hw)⟩
      · exact .inr (.inl ⟨⟨_, hv⟩, hw⟩)
    · obtain ⟨hv, hn⟩ := h.interpretation
      refine ⟨List ℕ, List.cons, fun j x => us x.length j, [], ?_⟩
      by_cases hw : ∃ w, DefinesValue i.2.2.2.2.1 List.cons
        (fun j (x : List ℕ) => us x.length j) i.2.2.2.1 [] w
      · obtain ⟨w, hw⟩ := hw
        exact .inl ⟨w, _, hw, hv, fun he => hn (he ▸ hw)⟩
      · exact .inr (.inr ⟨hw, _, hv⟩)

/-! ### Polynomial-time operations on lists -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.PolyTime (len_pair)
open MaximumWeightConnectedSubgraph (length_encode_list_le size_decodeNat_le)

section Lists

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-! The lemmas of this section close the raw polynomial-time maps `PolyRaw` under the list
operations that the verifier uses. -/

private theorem polyFirst {f : α → List β} {d : α → β} (hf : PolyRaw f) (hd : PolyRaw d) :
    PolyRaw fun a => (f a).headD (d a) := by
  obtain ⟨G, hG, he⟩ := hf.append (.singleton hd)
  have hh (l : List β) (b : β) : firstFrame (bitEncode (l ++ [b])) = bitEncode (l.headD b) := by
    cases l <;> exact firstFrame_delimit _ _
  exact ⟨fun x => firstFrame (G x), hG.comp polyFirstFrame, fun a =>
    (congrArg firstFrame (he a)).trans (hh _ _)⟩

private theorem polyRest {f : α → List β} (hf : PolyRaw f) : PolyRaw fun a => (f a).tail :=
  hf.comp (g := List.tail) ⟨afterFrame, polyAfterFrame, fun l => by
    cases l with
    | nil => rfl
    | cons b l => exact afterFrame_delimit _ _⟩

private theorem polyNull {f : α → List β} (hf : PolyRaw f) : PolyRaw fun a => (f a).isEmpty :=
  (polyFirst (.listMap (f := fun _ _ => false) hf (.const false)) (.const true)).congr fun a => by
    cases f a <;> rfl

private theorem polyEntry {f : α → List β} {n : α → ℕ} {d : α → β} (hf : PolyRaw f)
    (hn : PolyRaw n) (hd : PolyRaw d) : PolyRaw fun a => (f a).getD (n a) (d a) :=
  (polyFirst ((hf.pair hn).comp .dropTakeOne) hd).congr fun a => by
    rw [List.headD_eq_head?_getD, List.head?_take, List.head?_drop, List.getD_eq_getElem?_getD]
    simp

private theorem polyNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  .boolOp (fun b _ => !b) hp hp

private theorem polyForall {f : α → List β} {p : α × β → Bool} (hf : PolyRaw f)
    (hp : PolyRaw p) : PolyRaw fun a => (f a).all fun b => p (a, b) :=
  (polyNull (.listFlatMap (f := fun a b => if p (a, b) then [] else [b]) hf
    (.ite hp .nil (.singleton .snd)))).congr fun a => by
      rw [Bool.eq_iff_iff]
      simp

private theorem polyMem {f : α → List ℕ} {n : α → ℕ} (hf : PolyRaw f) (hn : PolyRaw n) :
    PolyRaw fun a => decide (n a ∈ f a) :=
  (polyNot (polyForall hf (p := fun q => !decide (n q.1 = q.2))
    (polyNot (((PolyRaw.fst.comp hn).pair .snd).comp .natEq)))).congr fun a => by
      rw [Bool.eq_iff_iff]
      simp

private theorem length_encode_reverse (l : List α) :
    (bitEncode l.reverse).length = (bitEncode l).length :=
  (((l.reverse_perm.map bitEncode).map delimit).flatten).length_eq

private theorem length_encode_le_of_mem {l : List α} {a : α} (h : a ∈ l) :
    (bitEncode a).length ≤ (bitEncode l).length := by
  have h := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := delimit)
    (List.mem_map_of_mem (f := bitEncode) h))).length_le
  rw [length_delimit] at h
  change _ ≤ ((l.map bitEncode).map delimit).flatten.length
  omega

private theorem length_encode_tail_le (l : List α) :
    (bitEncode l.tail).length ≤ (bitEncode l).length :=
  (((l.tail_sublist.map bitEncode).map delimit).flatten).length_le

private theorem polyBackwards {f : α → List β} (hf : PolyRaw f) :
    PolyRaw fun a => (f a).reverse := by
  have he (c l : List β) : l.foldl (fun c b => b :: c) c = l.reverse ++ c := by
    simp
  have h := PolyRaw.foldl (f := fun p : List β × β => p.2 :: p.1) (.cons .snd .fst) .X
    fun c l => by
      change (bitEncode (l.foldl (fun c b => b :: c) c)).length ≤ _
      rw [he, PolyRaw.encode_append, List.length_append, length_encode_reverse,
        Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
      omega
  exact ((PolyRaw.nil.pair hf).comp h).congr fun a => by
    change (f a).foldl (fun c b => b :: c) [] = _
    rw [he, List.append_nil]

end Lists

/-! ### The verifier -/

/-- A certificate: the letters applied by one scheme, and the true predicates after each number
of letters. -/
private abbrev Certificate := List ℕ × List (List ℕ)

/-- The truth values listed by `V`. -/
private def truth (V : List (List ℕ)) (m j : ℕ) : Bool := decide (j ∈ V.getD m [])

/-- One step of the stack machine on a stack, the letters it still has to apply and the true
predicates from the present number of letters on. It does not move when the next letter is not
the expected one. -/
private def step (S : RecursionScheme) (c : Stack × Certificate) : Stack × Certificate :=
  if c.1.isEmpty then c
  else if (c.1.headD (false, 0)).1 then
    (branch (fun j => decide (j ∈ c.2.2.headD []))
      (S.getD (c.1.headD (false, 0)).2 (0, [(true, (c.1.headD (false, 0)).2)],
        [(true, (c.1.headD (false, 0)).2)])) ++ c.1.tail, c.2)
  else if decide (c.2.1.headD ((c.1.headD (false, 0)).2 + 1) = (c.1.headD (false, 0)).2) then
    (c.1.tail, c.2.1.tail, c.2.2.tail)
  else c

private theorem polyStep :
    PolyRaw fun c : RecursionScheme × (Stack × Certificate) => step c.1 c.2 := by
  have hst : PolyRaw fun c : RecursionScheme × (Stack × Certificate) => c.2.1 :=
    PolyRaw.snd.comp .fst
  have hZ : PolyRaw fun c : RecursionScheme × (Stack × Certificate) => c.2.2.1 :=
    (PolyRaw.snd.comp .snd).comp .fst
  have hV : PolyRaw fun c : RecursionScheme × (Stack × Certificate) => c.2.2.2 :=
    (PolyRaw.snd.comp .snd).comp .snd
  have hs := polyFirst hst (.const (false, 0))
  have hg := hs.comp .snd
  have hw := PolyRaw.singleton ((PolyRaw.const true).pair hg)
  have hd := polyEntry .fst hg ((PolyRaw.const 0).pair (hw.pair hw))
  have hb := polyBackwards (.ite (polyMem (polyFirst hV (.const [])) (hd.comp .fst))
    ((hd.comp .snd).comp .fst) ((hd.comp .snd).comp .snd))
  exact .ite (polyNull hst) .snd (.ite (hs.comp .fst)
    ((hb.append (polyRest hst)).pair (PolyRaw.snd.comp .snd))
    (.ite (((polyFirst hZ (hg.comp .succ)).pair hg).comp .natEq)
      ((polyRest hst).pair ((polyRest hZ).pair (polyRest hV))) .snd))

/-! ### The verifier follows the runs -/

private theorem step_letter (S : RecursionScheme) (a : ℕ) (r : Stack) (Z : List ℕ)
    (V : List (List ℕ)) : step S ((false, a) :: r, a :: Z, V) = (r, Z, V.tail) := by
  simp [step]

private theorem step_replace {S : RecursionScheme} {g : ℕ} {s : ℕ × Stack × Stack}
    (hs : S[g]? = some s) (r : Stack) (Z : List ℕ) (V : List (List ℕ)) (d : ℕ) :
    step S ((true, g) :: r, Z, V.drop d) = (branch (truth V d) s ++ r, Z, V.drop d) := by
  have hV : (V.drop d).headD [] = V.getD d [] := by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  have hg : S.getD g (0, [(true, g)], [(true, g)]) = s := by
    rw [List.getD_eq_getElem?_getD, hs]
    rfl
  simp only [step, List.isEmpty_cons, List.headD_cons, List.tail_cons, hV, hg]
  rfl

/-- The verifier stops with nothing left only after a run of the scheme. -/
private theorem gen_of_iterate {S : RecursionScheme} {V V' : List (List ℕ)} (n : ℕ) {st : Stack}
    {d : ℕ} {Z : List ℕ} (h : (step S)^[n] (st, Z, V.drop d) = ([], [], V')) :
    Gen S (truth V) st d Z := by
  induction n generalizing st d Z with
  | zero =>
    obtain ⟨rfl, h⟩ := Prod.ext_iff.mp h
    obtain ⟨rfl, -⟩ := Prod.ext_iff.mp h
    exact ⟨[], .nil d⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rcases st with _ | ⟨⟨_ | _, a⟩, r⟩
    · exact ih h
    · by_cases ha : Z.headD (a + 1) = a
      · cases Z with
        | nil => simp at ha
        | cons b Z =>
          obtain rfl : b = a := ha
          rw [step_letter, List.tail_drop] at h
          obtain ⟨tr, h⟩ := ih h
          exact ⟨tr, .letter h⟩
      · have hs : step S ((false, a) :: r, Z, V.drop d) = ((false, a) :: r, Z, V.drop d) := by
          simp only [step, List.isEmpty_cons, List.headD_cons, ha, decide_false,
            Bool.false_eq_true, ↓reduceIte]
        exact ih (hs ▸ h)
    · cases hg : S[a]? with
      | none =>
        have hs : step S ((true, a) :: r, Z, V.drop d) = ((true, a) :: r, Z, V.drop d) := by
          simp [step, branch, List.getD_eq_getElem?_getD, hg]
        exact ih (hs ▸ h)
      | some s =>
        rw [step_replace hg] at h
        obtain ⟨tr, h⟩ := ih h
        exact ⟨_, .expand hg h⟩

private theorem Emits.iterate {S : RecursionScheme} {V : List (List ℕ)} {st : Stack} {d : ℕ}
    {Z : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S (truth V) st d Z tr) {n : ℕ}
    (hn : Z.length + tr.length ≤ n) :
    ∃ V', (step S)^[n] (st, Z, V.drop d) = ([], [], V') := by
  induction h generalizing n with
  | nil d => exact ⟨_, Function.iterate_fixed rfl n⟩
  | letter _ ih =>
    rw [List.length_cons] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, step_letter, List.tail_drop]
    exact ih (by omega)
  | expand hs _ ih =>
    rw [List.length_cons] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, step_replace hs]
    exact ih (by omega)

/-- The steps of the verifier, one for each entry of the list `l`. -/
private def run (c : RecursionScheme × (Stack × Certificate)) (l : List Bool) :
    RecursionScheme × (Stack × Certificate) := l.foldl (fun c _ => (c.1, step c.1 c.2)) c

private theorem run_eq (S : RecursionScheme) (c : Stack × Certificate) (l : List Bool) :
    run (S, c) l = (S, (step S)^[l.length] c) :=
  (l.foldl_const (fun c => (c.1, step c.1 c.2)) (S, c)).trans
    (Function.Semiconj.iterate_right (f := Prod.mk S) (fun _ => rfl) l.length c).symm

/-- A list with one entry for each step that the verifier makes. -/
private def clock (S : RecursionScheme) (Z : List ℕ) : List Bool :=
  (true :: Z.map fun _ => true).flatMap fun _ => true :: S.map fun _ => true

private theorem length_clock (S : RecursionScheme) (Z : List ℕ) :
    (clock S Z).length = (Z.length + 1) * (S.length + 1) := by
  rw [clock, List.length_flatMap, List.map_const', List.sum_replicate_nat]
  simp only [List.length_cons, List.length_map]

/-- Whether the scheme `S` applies the letters of the certificate to compute `g_{k₀}`. -/
private def accepts (S : RecursionScheme) (k₀ : ℕ) (c : Certificate) : Bool :=
  (run (S, [(true, k₀)], c) (clock S c.1)).2.1.isEmpty &&
    (run (S, [(true, k₀)], c) (clock S c.1)).2.2.1.isEmpty

private theorem accepts_iff {S : RecursionScheme} (hS : Linear S) (k₀ : ℕ) (c : Certificate) :
    accepts S k₀ c = true ↔ Gen S (truth c.2) [(true, k₀)] 0 c.1 := by
  obtain ⟨Z, V⟩ := c
  rw [accepts, run_eq, length_clock, Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact gen_of_iterate (V := V) (d := 0) ((Z.length + 1) * (S.length + 1))
      (Prod.ext h₁ (Prod.ext h₂ rfl))
  · rintro ⟨tr, h⟩
    obtain ⟨V', h⟩ := h.iterate (h.steps_le hS)
    rw [List.drop_zero] at h
    simp only [h, and_self]

/-! ### The verifier runs in polynomial time -/

private theorem length_encode_step_le (S : RecursionScheme) (c : Stack × Certificate) :
    (bitEncode (step S c)).length ≤ (bitEncode c).length + 2 * (bitEncode S).length := by
  obtain ⟨st, Z, V⟩ := c
  have h₁ := length_encode_tail_le st
  have h₂ := length_encode_tail_le Z
  have h₃ := length_encode_tail_le V
  unfold step
  split
  · omega
  split
  · next hst hb =>
    simp only [len_pair]
    obtain ⟨s, r, rfl⟩ : ∃ s r, st = s :: r := by
      cases st with
      | nil => simp at hst
      | cons s r => exact ⟨s, r, rfl⟩
    obtain ⟨b, g⟩ := s
    obtain rfl : b = true := hb
    simp only [List.headD_cons, List.tail_cons] at h₁ ⊢
    rw [List.getD_eq_getElem?_getD]
    cases hg : S[g]? with
    | none =>
      have : ((bitEncode (branch (fun j => decide (j ∈ V.headD []))
          (0, [(true, g)], [(true, g)]) ++ r)).length) = (bitEncode ((true, g) :: r)).length := by
        simp [branch]
      rw [Option.getD_none, this]
      omega
    | some s =>
      have hs := length_encode_le_of_mem (List.mem_of_getElem? hg)
      have hw : (bitEncode (branch (fun j => decide (j ∈ V.headD [])) s)).length ≤
          (bitEncode s).length := by
        obtain ⟨j, α, β⟩ := s
        unfold branch
        rw [length_encode_reverse, len_pair, len_pair]
        split <;> dsimp only <;> omega
      rw [Option.getD_some, PolyRaw.encode_append, List.length_append]
      omega
  · split
    · simp only [len_pair]
      omega
    · omega

private theorem polyRun :
    PolyRaw fun p : (RecursionScheme × (Stack × Certificate)) × List Bool => run p.1 p.2 := by
  refine PolyRaw.foldl (f := fun p : (RecursionScheme × (Stack × Certificate)) × Bool =>
    (p.1.1, step p.1.1 p.1.2)) ((PolyRaw.fst.comp .fst).pair (PolyRaw.fst.comp polyStep))
    (.X + .X * .X) fun c l => ?_
  have h : (bitEncode (run c l)).length ≤
      (bitEncode c).length + l.length * (2 * (bitEncode c.1).length) := by
    obtain ⟨S, c⟩ := c
    induction l generalizing c with
    | nil => simp [run]
    | cons b l ih =>
      have h₁ := ih (step S c)
      have h₂ := length_encode_step_le S c
      have h₃ := len_pair S c
      rw [len_pair S (step S c)] at h₁
      change (bitEncode (run (S, step S c) l)).length ≤ _
      rw [List.length_cons, Nat.add_mul, one_mul]
      dsimp only at h₁ ⊢
      omega
  refine h.trans ?_
  have hl := PolyRaw.length_le_encode_list l
  have hp := len_pair c l
  have hc : (bitEncode c).length = 2 * (bitEncode c.1).length + 1 + (bitEncode c.2).length :=
    len_pair c.1 c.2
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

private theorem polyClock {α : Type} [BitstringEncoding α] {S : α → RecursionScheme}
    {Z : α → List ℕ} (hS : PolyRaw S) (hZ : PolyRaw Z) : PolyRaw fun a => clock (S a) (Z a) :=
  .listFlatMap (h := fun a => true :: (Z a).map fun _ => true)
    (f := fun a _ => true :: (S a).map fun _ => true)
    (.cons (.const true) (.listMap (f := fun _ _ => true) hZ (.const true)))
    (.cons (.const true) (.listMap (h := fun p : α × Bool => S p.1) (f := fun _ _ => true)
      (PolyRaw.fst.comp hS) (.const true)))

private theorem polyAccepts {α : Type} [BitstringEncoding α] {S : α → RecursionScheme}
    {k₀ : α → ℕ} {c : α → Certificate} (hS : PolyRaw S) (hk : PolyRaw k₀) (hc : PolyRaw c) :
    PolyRaw fun a => accepts (S a) (k₀ a) (c a) := by
  have h := ((hS.pair ((PolyRaw.singleton ((PolyRaw.const true).pair hk)).pair hc)).pair
    (polyClock hS (hc.comp .fst))).comp polyRun
  exact .boolOp Bool.and (polyNull ((h.comp .snd).comp .fst))
    (polyNull (((h.comp .snd).comp .snd).comp .fst))

/-! ### The well-formedness test -/

/-- The test for linear words. -/
private def wordOk (nF nG : ℕ) (w : Stack) : Bool :=
  (w.all fun s => if s.1 then decide (s.2 < nG) else decide (s.2 < nF)) &&
    decide ((w.flatMap fun s => if s.1 then [true] else []).length < 2)

private theorem wordOk_iff (nF nG : ℕ) (w : Stack) :
    wordOk nF nG w = true ↔ IsLinearWord nF nG w := by
  have h : (w.flatMap fun s => if s.1 then [true] else []).length = w.countP fun s => s.1 := by
    induction w with
    | nil => rfl
    | cons s w ih => cases hs : s.1 <;> simp [hs, ih]
  rw [wordOk, h, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, IsLinearWord,
    Nat.lt_succ_iff]
  refine and_congr_left fun _ => forall₂_congr fun s _ => ?_
  cases s.1 <;> simp

/-- The test for schemes. -/
private def schemeOk (nF nP nG : ℕ) (S : RecursionScheme) : Bool :=
  decide (S.length = nG) &&
    S.all fun s => decide (s.1 < nP) && (wordOk nF nG s.2.1 && wordOk nF nG s.2.2)

private theorem schemeOk_iff (nF nP nG : ℕ) (S : RecursionScheme) :
    schemeOk nF nP nG S = true ↔ IsScheme nF nP nG S := by
  simp [schemeOk, IsScheme, wordOk_iff]

private theorem polyWordOk {α : Type} [BitstringEncoding α] {nF nG : α → ℕ} {w : α → Stack}
    (hF : PolyRaw nF) (hG : PolyRaw nG) (hw : PolyRaw w) :
    PolyRaw fun a => wordOk (nF a) (nG a) (w a) := by
  have hk : PolyRaw fun q : α × (Bool × ℕ) => q.2.2 := PolyRaw.snd.comp .snd
  have hb : PolyRaw fun q : α × (Bool × ℕ) => q.2.1 := PolyRaw.snd.comp .fst
  exact .boolOp Bool.and
    (polyForall hw (p := fun q : α × (Bool × ℕ) =>
        if q.2.1 then decide (q.2.2 < nG q.1) else decide (q.2.2 < nF q.1))
      (.ite hb ((hk.pair (PolyRaw.fst.comp hG)).comp .natLt)
        ((hk.pair (PolyRaw.fst.comp hF)).comp .natLt)))
    ((((PolyRaw.listFlatMap (f := fun _ s => if s.1 then [true] else []) hw
      (.ite hb (.const [true]) .nil)).comp .length).pair (.const 2)).comp .natLt)

private theorem polySchemeOk {α : Type} [BitstringEncoding α] {nF nP nG : α → ℕ}
    {S : α → RecursionScheme} (hF : PolyRaw nF) (hP : PolyRaw nP) (hG : PolyRaw nG)
    (hS : PolyRaw S) : PolyRaw fun a => schemeOk (nF a) (nP a) (nG a) (S a) := by
  have hs : PolyRaw fun q : α × (ℕ × Stack × Stack) => q.2 := .snd
  have hF' : PolyRaw fun q : α × (ℕ × Stack × Stack) => nF q.1 := PolyRaw.fst.comp hF
  have hG' : PolyRaw fun q : α × (ℕ × Stack × Stack) => nG q.1 := PolyRaw.fst.comp hG
  exact .boolOp Bool.and (((hS.comp .length).pair hG).comp .natEq)
    (polyForall hS (p := fun q : α × (ℕ × Stack × Stack) => decide (q.2.1 < nP q.1) &&
        (wordOk (nF q.1) (nG q.1) q.2.2.1 && wordOk (nF q.1) (nG q.1) q.2.2.2))
      (.boolOp Bool.and (((hs.comp .fst).pair (PolyRaw.fst.comp hP)).comp .natLt)
        (.boolOp Bool.and (polyWordOk hF' hG' ((hs.comp .snd).comp .fst))
          (polyWordOk hF' hG' ((hs.comp .snd).comp .snd)))))

private abbrev Instance := StrongInequivalenceForMonadicRecursionSchemesInstance

/-- The test for well-formed instances. -/
private def wellFormedOk (i : Instance) : Bool :=
  decide (i.2.2.2.1 < i.2.2.1) && (schemeOk i.1 i.2.1 i.2.2.1 i.2.2.2.2.1 &&
    schemeOk i.1 i.2.1 i.2.2.1 i.2.2.2.2.2)

private theorem wellFormedOk_iff (i : Instance) : wellFormedOk i = true ↔ WellFormed i := by
  simp only [wellFormedOk, WellFormed, Bool.and_eq_true, decide_eq_true_eq, schemeOk_iff]

/-- The test of a certificate: the instance is well formed and, with the truth values of the
certificate, exactly one of the two schemes applies its letters. -/
private def check (i : Instance) (c : Certificate) : Bool :=
  wellFormedOk i && (accepts i.2.2.2.2.1 i.2.2.2.1 c ^^ accepts i.2.2.2.2.2 i.2.2.2.1 c)

private theorem polyCheck : PolyRaw fun p : Instance × Certificate => check p.1 p.2 := by
  have h₁ : PolyRaw fun p : Instance × Certificate => p.1.2 := PolyRaw.fst.comp .snd
  have h₂ := h₁.comp .snd
  have h₃ := h₂.comp .snd
  have h₄ := h₃.comp .snd
  have hF : PolyRaw fun p : Instance × Certificate => p.1.1 := PolyRaw.fst.comp .fst
  have hP := h₁.comp .fst
  have hG := h₂.comp .fst
  have hk := h₃.comp .fst
  have hS := h₄.comp .fst
  have hT := h₄.comp .snd
  exact .boolOp Bool.and
    (.boolOp Bool.and ((hk.pair hG).comp .natLt)
      (.boolOp Bool.and (polySchemeOk hF hP hG hS) (polySchemeOk hF hP hG hT)))
    (.boolOp Bool.xor (polyAccepts hS hk .snd) (polyAccepts hT hk .snd))

private theorem IsScheme.linear {nF nP nG : ℕ} {S : RecursionScheme} (hS : IsScheme nF nP nG S) :
    Linear S := fun s hs => ⟨(hS.2 s hs).2.1.2, (hS.2 s hs).2.2.2⟩

/-- On a well-formed instance the test accepts exactly the separating runs. -/
private theorem check_iff {i : Instance} (hi : WellFormed i) (c : Certificate) :
    check i c = true ↔ Separates i.2.2.2.2.1 i.2.2.2.2.2 i.2.2.2.1 (truth c.2) c.1 ∨
      Separates i.2.2.2.2.2 i.2.2.2.2.1 i.2.2.2.1 (truth c.2) c.1 := by
  rw [check, (wellFormedOk_iff i).mpr hi, Bool.true_and, Separates, Separates,
    ← accepts_iff hi.2.1.linear, ← accepts_iff hi.2.2.linear]
  cases accepts i.2.2.2.2.1 i.2.2.2.1 c <;> cases accepts i.2.2.2.2.2 i.2.2.2.1 c <;> simp

/-! ### Certificates of polynomial length -/

/-- The predicates `us` makes true, after each number of letters up to `N`, among those of the
schemes `S` and `T`. -/
private def listing (S T : RecursionScheme) (us : ℕ → ℕ → Bool) (N : ℕ) : List (List ℕ) :=
  (List.range (N + 1)).map fun m => ((S ++ T).map Prod.fst).filter (us m)

private theorem truth_listing {S T : RecursionScheme} {us : ℕ → ℕ → Bool} {N m : ℕ} (hm : m ≤ N)
    {s : ℕ × Stack × Stack} (hs : s ∈ S ++ T) : truth (listing S T us N) m s.1 = us m s.1 := by
  have hj : s.1 ∈ (S ++ T).map Prod.fst := List.mem_map_of_mem hs
  have h : (listing S T us N).getD m [] = ((S ++ T).map Prod.fst).filter (us m) := by
    rw [listing, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hm)]
    simp
  rw [truth, h, Bool.eq_iff_iff, decide_eq_true_eq, List.mem_filter]
  exact and_iff_right hj

private theorem Separates.listing {S T A B : RecursionScheme} {k₀ : ℕ} {us : ℕ → ℕ → Bool}
    {Z : List ℕ} (h : Separates A B k₀ us Z) (hA : ∀ s ∈ A, s ∈ S ++ T)
    (hB : ∀ s ∈ B, s ∈ S ++ T) :
    Separates A B k₀ (truth (listing S T us Z.length)) Z :=
  ⟨h.1.transfer fun m hm s hs => by rw [Nat.zero_add, truth_listing hm (hA s hs)],
    fun hT => h.2 (hT.transfer fun m hm s hs => by
      rw [Nat.zero_add, truth_listing hm (hB s hs)])⟩

/-- A well-formed scheme only applies letters of its alphabet. -/
private theorem Emits.letters_lt {nF nP nG : ℕ} {S : RecursionScheme} (hS : IsScheme nF nP nG S)
    {us : ℕ → ℕ → Bool} {st : Stack} {d : ℕ} {Z : List ℕ} {tr : List (ℕ × ℕ)}
    (h : Emits S us st d Z tr) (hst : ∀ s ∈ st, s.1 = false → s.2 < nF) : ∀ a ∈ Z, a < nF := by
  induction h with
  | nil d => simp
  | letter _ ih =>
    rw [List.forall_mem_cons] at hst ⊢
    exact ⟨hst.1 rfl, ih hst.2⟩
  | expand hs _ ih =>
    refine ih fun s' hs' hb => ?_
    rcases List.mem_append.mp hs' with hs' | hs'
    · have hw := (hS.2 _ (List.mem_of_getElem? hs)).2
      unfold branch at hs'
      rw [List.mem_reverse] at hs'
      split at hs'
      · exact (hw.1.1 s' hs').1 hb
      · exact (hw.2.1 s' hs').1 hb
    · exact hst s' (List.mem_cons_of_mem _ hs') hb

private theorem parts_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x : List Bool} {p : α × β} (h : bitDecode x = some p) :
    ∃ y z, bitDecode y = some p.1 ∧ bitDecode z = some p.2 ∧
      2 * y.length + 1 + z.length = x.length := by
  obtain ⟨y, z, rfl, hy, hz⟩ := decoded_pair_parts (a := p.1) (b := p.2) h
  exact ⟨y, z, hy, hz, by rw [List.length_append, length_delimit]⟩

private theorem size_le_of_decode {S : RecursionScheme} {x : List Bool}
    (h : bitDecode x = some S) : size S ≤ x.length := by
  refine sum_le_of_decode (fun s : ℕ × Stack × Stack => s.2.1.length + s.2.2.length)
    (fun b s hb => ?_) h
  obtain ⟨_, r, -, hr, h₁⟩ := parts_of_decode hb
  obtain ⟨p, q, hp, hq, h₂⟩ := parts_of_decode hr
  have h₃ := decoded_list_length_le hp
  have h₄ := decoded_list_length_le hq
  omega

/-- A decoded instance is no larger than the bitstring it is read from. -/
private theorem bounds_of_decode {i : Instance} {x : List Bool} (h : bitDecode x = some i) :
    (i.1.size ≤ x.length + 1 ∧ i.2.1.size ≤ x.length + 1) ∧
      (size i.2.2.2.2.1 ≤ x.length ∧ i.2.2.2.2.1.length ≤ x.length) ∧
        size i.2.2.2.2.2 ≤ x.length ∧ i.2.2.2.2.2.length ≤ x.length := by
  obtain ⟨y₁, z₁, h₁, h, l₁⟩ := parts_of_decode h
  obtain ⟨y₂, z₂, h₂, h, l₂⟩ := parts_of_decode h
  obtain ⟨_, z₃, -, h, l₃⟩ := parts_of_decode h
  obtain ⟨_, z₄, -, h, l₄⟩ := parts_of_decode h
  obtain ⟨y₅, z₅, h₅, h₆, l₅⟩ := parts_of_decode h
  have b₁ : i.1.size ≤ y₁.length + 1 := Option.some.inj h₁ ▸ size_decodeNat_le y₁
  have b₂ : i.2.1.size ≤ y₂.length + 1 := Option.some.inj h₂ ▸ size_decodeNat_le y₂
  have b₃ := size_le_of_decode h₅
  have b₄ := decoded_list_length_le h₅
  have b₅ := size_le_of_decode h₆
  have b₆ := decoded_list_length_le h₆
  omega

/-- The bound on the length of the certificates. -/
private noncomputable def certificateBound : Polynomial ℕ :=
  let N := 1 + .X * (.X * ((.X + 1) * (.X + 2) * 2))
  2 * (N * (2 * (.X + 1) + 1)) + 1 + (N + 1) * (2 * (2 * .X * (2 * (.X + 1) + 1)) + 1)

private theorem length_certificate_le {nF nP n : ℕ} {S T : RecursionScheme}
    (hF : nF.size ≤ n + 1) (hP : nP.size ≤ n + 1) (hS : S.length ≤ n) (hT : T.length ≤ n)
    (hp : ∀ s ∈ S ++ T, s.1 < nP) (us : ℕ → ℕ → Bool) {Z : List ℕ} (hZ : ∀ a ∈ Z, a < nF)
    (hN : Z.length ≤ 1 + n * (n * ((n + 1) * (n + 2) * 2))) :
    (bitEncode (Z, listing S T us Z.length)).length ≤ certificateBound.eval n := by
  have h₁ := list_nat_encode_length_le Z (n + 1) fun a ha =>
    (Nat.size_le_size (hZ a ha).le).trans hF
  have h₂ : ∀ l ∈ listing S T us Z.length,
      (bitEncode l).length ≤ 2 * n * (2 * (n + 1) + 1) := by
    intro l hl
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hl
    refine (list_nat_encode_length_le _ (n + 1) fun j hj => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
      exact (Nat.size_le_size (hp s hs).le).trans hP
    · refine (List.length_filter_le _ _).trans ?_
      rw [List.length_map, List.length_append]
      omega
  have h₃ := length_encode_list_le _ _ h₂
  rw [listing, List.length_map, List.length_range, ← listing] at h₃
  rw [len_pair]
  have h₄ := h₁.trans (Nat.mul_le_mul_right _ hN)
  have h₅ := h₃.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hN 1))
  simp only [certificateBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

/-- A yes-instance has a certificate of polynomial length. -/
private theorem exists_certificate {i : Instance} {x : List Bool} (hx : bitDecode x = some i)
    (hi : WellFormed i) (hf : StrongInequivalenceForMonadicRecursionSchemesFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ certificateBound.eval x.length := by
  obtain ⟨⟨hF, hP⟩, ⟨hS, hS'⟩, hT, hT'⟩ := bounds_of_decode hx
  obtain ⟨-, wS, wT⟩ := id hi
  have hp : ∀ s ∈ i.2.2.2.2.1 ++ i.2.2.2.2.2, s.1 < i.2.1 := fun s hs =>
    (List.mem_append.mp hs).elim (fun h => (wS.2 s h).1) fun h => (wT.2 s h).1
  have hk {A : RecursionScheme} (hA : IsScheme i.1 i.2.1 i.2.2.1 A) {us : ℕ → ℕ → Bool}
      {Z : List ℕ} (h : Gen A us [(true, i.2.2.2.1)] 0 Z) : ∀ a ∈ Z, a < i.1 :=
    h.choose_spec.letters_lt hA (by simp)
  have hN {a b c : ℕ} (ha : a ≤ x.length) (hb : b ≤ x.length) (hc : c ≤ x.length) :
      1 + a * (b * ((a + 1) * (c + 2) * 2)) ≤
        1 + x.length * (x.length * ((x.length + 1) * (x.length + 2) * 2)) := by
    gcongr
  rcases (feasible_iff i).mp hf with h | h
  · obtain ⟨us, Z, h, hl⟩ := exists_short wS.linear wT.linear h
    exact ⟨_, (check_iff hi _).mpr (.inl (h.listing (fun _ => List.mem_append_left _)
      fun _ => List.mem_append_right _)), length_certificate_le hF hP hS' hT' hp us (hk wS h.1)
        (hl.trans (hN hS hS' hT))⟩
  · obtain ⟨us, Z, h, hl⟩ := exists_short wT.linear wS.linear h
    exact ⟨_, (check_iff hi _).mpr (.inr (h.listing (fun _ => List.mem_append_right _)
      fun _ => List.mem_append_left _)), length_certificate_le hF hP hS' hT' hp us (hk wT h.1)
        (hl.trans (hN hT hT' hS))⟩

/-- **STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem strongInequivalenceForMonadicRecursionSchemes_mem_NP :
    strongInequivalenceForMonadicRecursionSchemesDec ∈ Cslib.Complexity.NP := by
  have cw := polyCanonical_list (polyCanonical_prod polyCanonical_bool polyCanonical_nat)
  have cS := polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cw cw))
  have dw := polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat)
  have dS := polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dw dw))
  obtain ⟨A, hA, eA⟩ : PolyCanonical Instance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod cS cS))))
  obtain ⟨B, hB, eB⟩ : PolyCanonical Certificate :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  obtain ⟨F, hF, eF⟩ := polyCheck
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ StrongInequivalenceForMonadicRecursionSchemesFeasible i)
    (fun x => ?_) (check := check) (R := fun x w => (F (delimit (A x) ++ B w)).headD false)
    (fun hx hw => ?_)
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod dS dS)))))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    (fun hX hW => polyHead ((polyPack (hX.comp hA) (hW.comp hB)).comp hF)) certificateBound
    (fun i c h => ?_) fun x i hx hi => exists_certificate hx hi.1 hi.2
  · rw [strongInequivalenceForMonadicRecursionSchemesDec]
    cases hx : bitDecode (α := StrongInequivalenceForMonadicRecursionSchemesInstance) x with
    | none => simp
    | some i => simp
  · rw [eA _ _ hx, eB _ _ hw, ← PolyRaw.encode_pair, eF]
    rfl
  · have hw := (wellFormedOk_iff i).mp (Bool.and_eq_true_iff.mp h).1
    refine ⟨hw, (feasible_iff i).mpr ?_⟩
    rcases (check_iff hw c).mp h with h | h
    exacts [.inl ⟨_, _, h⟩, .inr ⟨_, _, h⟩]

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes
