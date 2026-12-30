/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Infix

/-!
# STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES belongs to NP

The problem and its sources are given in
`CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesDefs`.

A certificate for an instance with the schemes `S₁` and `S₂` is a list `V`. Its entry `m` holds the
predicates that are true after `m` function symbols have been applied. The verifier checks that the
instance is well formed and runs each scheme as a stack machine on these truth values, for a number
of steps polynomial in the numbers of entries of `V` and of the scheme. The state consists of the
stack and of the function symbols applied so far, of which there are never more than `V` has
entries. The verifier accepts when the two final states differ and at least one of them has an empty
stack.

* `feasible_iff`: an instance is feasible exactly when, for some truth values that depend only on
  the number of symbols applied, one scheme applies some word and stops and the other does not
  apply this word.
* `exists_short`: if every word of two schemes has at most one defined symbol, and for some truth
  values one scheme applies some word and stops and the other does not apply this word, then this
  also happens for some truth values and a word of length polynomial in the sizes of the schemes.
* `check_iff`: on a well-formed instance the verifier accepts `V` exactly when, for the truth values
  `V`, one scheme applies some word, no longer than `V`, and stops and the other does not apply this
  word. `polyCheck`: the verifier runs in polynomial time.
* `exists_certificate`: under the hypotheses of `exists_short`, there are such a list `V` and such a
  word with `V` of polynomial encoded length.
* `strongInequivalenceForMonadicRecursionSchemes_mem_NP`: the problem belongs to NP.

The bound on the encoded length of the list `V` that `exists_certificate` gives is derived here.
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

/-! ### The verifier -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_bool polyDecodable_prod polyDecodable_list)

/-- The truth values listed by `V`: the predicates in its entry `m` are true after `m` letters. -/
private def truth (V : List (List ℕ)) (m j : ℕ) : Bool := decide (j ∈ V.getD m [])

/-- One step of the stack machine on a stack and the letters applied so far. It does not move when
the stack is empty, when a defined symbol without a defining statement is next, or when a letter is
next and at least as many letters as `V` has entries have been applied. -/
private def step (S : RecursionScheme) (V : List (List ℕ)) (c : Stack × List ℕ) :
    Stack × List ℕ :=
  if c.1.isEmpty then c
  else if (c.1.headD (false, 0)).1 then
    if (c.1.headD (false, 0)).2 < S.length then
      (branch (truth V c.2.length) (S.getD (c.1.headD (false, 0)).2 (0, [], [])) ++ c.1.tail, c.2)
    else c
  else if c.2.length < V.length then (c.1.tail, c.2 ++ [(c.1.headD (false, 0)).2])
  else c

/-- The state after `n` steps from the state `c`, as a fold over `n` copies of the scheme. -/
private def run (S : RecursionScheme) (V : List (List ℕ)) (n : ℕ) (c : Stack × List ℕ) :
    Stack × List ℕ := (List.replicate n S).foldl (fun c S => step S V c) c

private theorem run_succ (S : RecursionScheme) (V : List (List ℕ)) (n : ℕ) (c : Stack × List ℕ) :
    run S V (n + 1) c = run S V n (step S V c) := rfl

/-- If the letters `Y` applied so far are no more than `V` has entries and `n` steps from the stack
`st` end with an empty stack, then the letters added to `Y` are those of a run of the scheme from
`st` with the truth values `V`, and the letters applied in the end are no more than `V` has entries
either. -/
private theorem gen_of_run {S : RecursionScheme} {V : List (List ℕ)} (n : ℕ) {st : Stack}
    {Y Z : List ℕ} (hY : Y.length ≤ V.length) (h : run S V n (st, Y) = ([], Z)) :
    Z.length ≤ V.length ∧ ∃ K, Gen S (truth V) st Y.length K ∧ Z = Y ++ K := by
  induction n generalizing st Y with
  | zero =>
    obtain ⟨rfl, hZ⟩ := Prod.ext_iff.mp h
    obtain rfl : Y = Z := hZ
    exact ⟨hY, [], ⟨[], .nil _⟩, (List.append_nil _).symm⟩
  | succ n ih =>
    rw [run_succ] at h
    rcases st with _ | ⟨⟨_ | _, a⟩, r⟩
    · exact ih hY h
    · by_cases ha : Y.length < V.length
      · obtain ⟨hZ, K, ⟨tr, hK⟩, rfl⟩ := ih (st := r) (Y := Y ++ [a]) (by simpa using ha)
          (by simpa [step, ha] using h)
        rw [List.length_append] at hK
        exact ⟨hZ, a :: K, ⟨tr, .letter hK⟩, by simp⟩
      · exact ih hY (by simpa [step, ha] using h)
    · by_cases ha : a < S.length
      · obtain ⟨hZ, K, ⟨tr, hK⟩, rfl⟩ := ih (st := branch (truth V Y.length) S[a] ++ r) hY
          (by simpa [step, ha] using h)
        exact ⟨hZ, K, ⟨_, .expand (List.getElem?_eq_getElem ha) hK⟩, rfl⟩
      · exact ih hY (by simpa [step, ha] using h)

private theorem Emits.run_eq {S : RecursionScheme} {V : List (List ℕ)} {st : Stack} {d : ℕ}
    {K : List ℕ} {tr : List (ℕ × ℕ)} (h : Emits S (truth V) st d K tr) {n : ℕ}
    (hn : K.length + tr.length ≤ n) {Y : List ℕ} (hd : Y.length = d)
    (hV : d + K.length ≤ V.length) : run S V n (st, Y) = ([], Y ++ K) := by
  induction h generalizing n Y with
  | nil d =>
    rw [List.append_nil]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | @letter a d r K tr _ ih =>
    rw [List.length_cons] at hn hV
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hs : step S V ((false, a) :: r, Y) = (r, Y ++ [a]) := by
      simp [step, show Y.length < V.length by omega]
    rw [run_succ, hs, ih (by omega) (by simp [hd]) (by omega), List.append_assoc]
    rfl
  | @expand g d r K tr s hs _ ih =>
    rw [List.length_cons] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    have hs : step S V ((true, g) :: r, Y) = (branch (truth V d) S[g] ++ r, Y) := by
      simp [step, hg, hd]
    rw [run_succ, hs, ih (by omega) hd hV]

/-- The state of the verifier after `(|V| + 1) (|S| + 1)` steps from `g_{k₀}`. If every word of `S`
has at most one defined symbol, these are enough for every run from `g_{k₀}` that applies at most
`|V|` letters. -/
private def final (S : RecursionScheme) (k₀ : ℕ) (V : List (List ℕ)) : Stack × List ℕ :=
  run S V ((V.length + 1) * (S.length + 1)) ([(true, k₀)], [])

private theorem final_eq_iff {S : RecursionScheme} (hS : Linear S) {k₀ : ℕ} {V : List (List ℕ)}
    {Z : List ℕ} : final S k₀ V = ([], Z) ↔
      Z.length ≤ V.length ∧ Gen S (truth V) [(true, k₀)] 0 Z := by
  constructor
  · intro h
    obtain ⟨hZ, K, hK, rfl⟩ := gen_of_run _ (Nat.zero_le _) h
    exact ⟨hZ, hK⟩
  · rintro ⟨hZ, tr, h⟩
    exact h.run_eq ((h.steps_le hS).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hZ))) rfl
      (by rwa [Nat.zero_add])

private abbrev Instance := StrongInequivalenceForMonadicRecursionSchemesInstance

/-- The test for well-formed instances. -/
private def wellFormedOk (i : Instance) : Bool :=
  decide (i.2.2.2.1 < i.2.2.1) && [i.2.2.2.2.1, i.2.2.2.2.2].all fun S =>
    decide (S.length = i.2.2.1) && S.all fun s => decide (s.1 < i.2.1) &&
      [s.2.1, s.2.2].all fun w => (w.all fun a => decide (a.2 < if a.1 then i.2.2.1 else i.1)) &&
        decide ((w.filter fun a => a.1).length < 2)

private theorem wellFormedOk_iff (i : Instance) : wellFormedOk i = true ↔ WellFormed i := by
  have h (a : Bool × ℕ) : (a.2 < if a.1 then i.2.2.1 else i.1) ↔
      (a.1 = false → a.2 < i.1) ∧ (a.1 = true → a.2 < i.2.2.1) := by
    cases a.1 <;> simp
  simp [wellFormedOk, WellFormed, IsScheme, IsLinearWord, h, List.countP_eq_length_filter]

/-- The test of a certificate `V`: the instance is well formed, and with the truth values `V` the
verifier ends in different states for the two schemes, at least one of them with an empty stack. -/
private def check (p : Instance × List (List ℕ)) : Bool :=
  let c := final p.1.2.2.2.2.1 p.1.2.2.2.1 p.2
  let c' := final p.1.2.2.2.2.2 p.1.2.2.2.1 p.2
  wellFormedOk p.1 && (!decide (c = c') && (c.1.isEmpty || c'.1.isEmpty))

private theorem IsScheme.linear {nF nP nG : ℕ} {S : RecursionScheme} (hS : IsScheme nF nP nG S) :
    Linear S := fun s hs => ⟨(hS.2 s hs).2.1.2, (hS.2 s hs).2.2.2⟩

/-- On a well-formed instance the test accepts `V` exactly when, with the truth values `V`, one
scheme applies some letters, no more than `V` has entries, to compute `g_{k₀}`, and the other does
not. -/
private theorem check_iff {i : Instance} (hi : WellFormed i) (V : List (List ℕ)) :
    check (i, V) = true ↔ ∃ Z, Z.length ≤ V.length ∧
      (Separates i.2.2.2.2.1 i.2.2.2.2.2 i.2.2.2.1 (truth V) Z ∨
        Separates i.2.2.2.2.2 i.2.2.2.2.1 i.2.2.2.1 (truth V) Z) := by
  have h₁ (Z : List ℕ) := final_eq_iff hi.2.1.linear (k₀ := i.2.2.2.1) (V := V) (Z := Z)
  have h₂ (Z : List ℕ) := final_eq_iff hi.2.2.linear (k₀ := i.2.2.2.1) (V := V) (Z := Z)
  simp only [check, (wellFormedOk_iff i).mpr hi, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, List.isEmpty_iff, Separates]
  generalize final i.2.2.2.2.1 i.2.2.2.1 V = c at h₁ ⊢
  generalize final i.2.2.2.2.2 i.2.2.2.1 V = c' at h₂ ⊢
  obtain ⟨st, Y⟩ := c
  obtain ⟨st', Y'⟩ := c'
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · obtain ⟨hY, h⟩ := (h₁ Y).mp rfl
      exact ⟨Y, hY, .inl ⟨h, fun h' => hne ((h₂ Y).mpr ⟨hY, h'⟩).symm⟩⟩
    · obtain ⟨hY, h⟩ := (h₂ Y').mp rfl
      exact ⟨Y', hY, .inr ⟨h, fun h' => hne ((h₁ Y').mpr ⟨hY, h'⟩)⟩⟩
  · rintro ⟨Z, hZ, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · have e := (h₁ Z).mpr ⟨hZ, h⟩
      exact ⟨fun he => h' ((h₂ Z).mp (he ▸ e)).2, .inl (Prod.ext_iff.mp e).1⟩
    · have e := (h₂ Z).mpr ⟨hZ, h⟩
      exact ⟨fun he => h' ((h₁ Z).mp (he ▸ e)).2, .inr (Prod.ext_iff.mp e).1⟩

/-! ### The verifier runs in polynomial time -/

attribute [local fun_prop] PolyRaw.reverse PolyRaw.tail

private theorem length_encode_step_le (S : RecursionScheme) (V : List (List ℕ))
    (c : Stack × List ℕ) : (bitEncode (step S V c)).length ≤
      (bitEncode c).length + (2 * (bitEncode S).length + 1) := by
  have hr {α : Type} [BitstringEncoding α] (l : List α) :
      (bitEncode l.reverse).length = (bitEncode l).length :=
    (((l.reverse_perm.map bitEncode).map delimit).flatten).length_eq
  obtain ⟨_ | ⟨⟨_ | _, a⟩, r⟩, Y⟩ := c
  · exact Nat.le_add_right _ _
  · by_cases ha : Y.length < V.length
    · simp [step, ha, PolyRaw.length_encode_prod, PolyRaw.encode_cons, PolyRaw.encode_append,
        length_delimit, PolyRaw.encode_nil]
      omega
    · simp [step, ha]
  · by_cases ha : a < S.length
    · have hs := PolyRaw.length_encode_mem_le (List.getElem_mem ha)
      have hw : (bitEncode (branch (truth V Y.length) S[a])).length ≤ (bitEncode S[a]).length := by
        rw [branch, hr, PolyRaw.length_encode_prod S[a], PolyRaw.length_encode_prod S[a].2]
        split <;> omega
      simp [step, ha, PolyRaw.length_encode_prod, PolyRaw.encode_cons, PolyRaw.encode_append,
        length_delimit]
      omega
    · simp [step, ha]

private theorem polyFinal {S : Instance × List (List ℕ) → RecursionScheme} (hS : PolyRaw S) :
    PolyRaw fun p => final (S p) p.1.2.2.2.1 p.2 := by
  have hs : PolyRaw fun q : (Instance × List (List ℕ)) × (Stack × List ℕ) × RecursionScheme =>
      step q.2.2 q.1.2 q.2.1 := by
    unfold step branch truth
    fun_prop
  refine (PolyRaw.foldl_delimit (c := fun p => ([(true, p.1.2.2.2.1)], []))
    (l := fun p => ([] :: p.2).flatMap fun _ => S p :: (S p).map fun _ => S p) (by fun_prop)
    (by fun_prop) hs fun p c S => length_encode_step_le S p.2 c).congr fun p => ?_
  refine congrArg (List.foldl _ _) (List.eq_replicate_iff.mpr ⟨?_, ?_⟩)
  · simp [List.map_const']
    ring
  · simp
    tauto

private theorem polyCheck : PolyRaw check := by
  have h₁ := polyFinal (S := fun p => p.1.2.2.2.2.1) (by fun_prop)
  have h₂ := polyFinal (S := fun p => p.1.2.2.2.2.2) (by fun_prop)
  have h₃ : PolyRaw wellFormedOk := by
    unfold wellFormedOk
    fun_prop
  exact .and_comp (.comp .fst h₃) (.and_comp (.not_comp (.decide_eq h₁ h₂))
    (.or_comp h₁.fst_comp.isEmpty_comp h₂.fst_comp.isEmpty_comp))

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

private theorem size_le (S : RecursionScheme) : size S ≤ (bitEncode S).length := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons s S ih =>
    have h₁ := PolyRaw.length_le_encode_list s.2.1
    have h₂ := PolyRaw.length_le_encode_list s.2.2
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, PolyRaw.length_encode_prod s,
      PolyRaw.length_encode_prod s.2]
    simp only [size, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The bound on the encoded length of the list of truth values that `exists_certificate` gives. -/
private noncomputable def certificateBound : Polynomial ℕ :=
  (1 + .X * (.X * ((.X + 1) * (.X + 2) * 2)) + 1) * (2 * (.X * (2 * .X + 1)) + 1)

/-- Let every word of the schemes `S` and `T` have at most one defined symbol, and let their
encodings together have length at most `n`. If they have a separating run, then a list `V` of
encoded length at most `certificateBound` at `n` gives truth values with a separating run that
applies no more letters than `V` has entries. -/
private theorem exists_certificate {S T : RecursionScheme} (hS : Linear S) (hT : Linear T)
    {k₀ n : ℕ} (hn : (bitEncode S).length + (bitEncode T).length ≤ n)
    (h : ∃ us Z, Separates S T k₀ us Z) :
    ∃ V Z, Z.length ≤ V.length ∧ Separates S T k₀ (truth V) Z ∧
      (bitEncode V).length ≤ certificateBound.eval n := by
  obtain ⟨us, Z, h, hl⟩ := exists_short hS hT h
  have hu {A : RecursionScheme} (hA : ∀ s ∈ A, s ∈ S ++ T) : ∀ m ≤ Z.length, ∀ s ∈ A,
      truth (listing S T us Z.length) (0 + m) s.1 = us (0 + m) s.1 := fun m hm s hs => by
    rw [Nat.zero_add, truth_listing hm (hA s hs)]
  refine ⟨listing S T us Z.length, Z, by simp [listing],
    ⟨h.1.transfer (hu fun _ => List.mem_append_left _), fun hZ => h.2 (hZ.transfer
      fun m hm s hs => (hu (fun _ => List.mem_append_right _) m hm s hs).symm)⟩, ?_⟩
  have hST : (bitEncode (S ++ T)).length ≤ n := by
    rwa [PolyRaw.encode_append, List.length_append]
  have hc := PolyRaw.length_le_encode_list (S ++ T)
  have hV := PolyRaw.length_encode_list_le (listing S T us Z.length) (n * (2 * n + 1))
    fun l hl => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hl
      refine (PolyRaw.length_encode_list_le _ n fun j hj => ?_).trans (Nat.mul_le_mul_right _ ?_)
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
        exact ((PolyRaw.length_encode_fst_le s).trans (PolyRaw.length_encode_mem_le hs)).trans hST
      · exact (List.length_filter_le _ _).trans (by rw [List.length_map]; omega)
  have h₁ : size S ≤ n := (size_le S).trans (by omega)
  have h₂ : size T ≤ n := (size_le T).trans (by omega)
  have h₃ : S.length ≤ n := (PolyRaw.length_le_encode_list S).trans (by omega)
  rw [listing, List.length_map, List.length_range, ← listing] at hV
  simp only [certificateBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  refine hV.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hl.trans ?_)))
  gcongr

/-- **STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem strongInequivalenceForMonadicRecursionSchemes_mem_NP :
    strongInequivalenceForMonadicRecursionSchemesDec ∈ Cslib.Complexity.NP := by
  have cw := polyCanonical_list (polyCanonical_prod polyCanonical_bool polyCanonical_nat)
  have cS := polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cw cw))
  have dw := polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat)
  have dS := polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dw dw))
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ StrongInequivalenceForMonadicRecursionSchemesFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod cS cS)))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod dS dS)))))
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (fun x => ?_) polyCheck (fun i V h => ?_) certificateBound fun i hi => ?_
  · rw [strongInequivalenceForMonadicRecursionSchemesDec]
    cases bitDecode (α := StrongInequivalenceForMonadicRecursionSchemesInstance) x <;> simp
  · have hw := (wellFormedOk_iff i).mp (Bool.and_eq_true_iff.mp h).1
    obtain ⟨Z, -, h⟩ := (check_iff hw V).mp h
    exact ⟨hw, (feasible_iff i).mpr (h.imp (fun h => ⟨_, _, h⟩) fun h => ⟨_, _, h⟩)⟩
  · obtain ⟨hw, hf⟩ := hi
    have hn : (bitEncode i.2.2.2.2.1).length + (bitEncode i.2.2.2.2.2).length ≤
        (bitEncode i).length := by
      have h₁ := PolyRaw.length_encode_snd_le i
      have h₂ := PolyRaw.length_encode_snd_le i.2
      have h₃ := PolyRaw.length_encode_snd_le i.2.2
      have h₄ := PolyRaw.length_encode_snd_le i.2.2.2
      have h₅ := PolyRaw.length_encode_prod i.2.2.2.2
      omega
    rcases (feasible_iff i).mp hf with h | h
    · obtain ⟨V, Z, hZ, h, hV⟩ := exists_certificate hw.2.1.linear hw.2.2.linear hn h
      exact ⟨V, (check_iff hw V).mpr ⟨Z, hZ, .inl h⟩, hV⟩
    · obtain ⟨V, Z, hZ, h, hV⟩ :=
        exists_certificate hw.2.2.linear hw.2.1.linear ((Nat.add_comm _ _).trans_le hn) h
      exact ⟨V, (check_iff hw V).mpr ⟨Z, hZ, .inr h⟩, hV⟩

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes
