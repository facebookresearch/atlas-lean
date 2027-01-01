/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.InfinitaryRational
public import CSLibExt.Computability.Automata.Transducers.InfinitaryRational.Uniformization
public import CSLibExt.Computability.Decidability.Basic
import CSLibExt.Computability.Decidability.PCPUndecidable

/-!
# Uniformizing infinitary rational relations is undecidable

No multi-stack Turing machine decides from a Büchi transducer whether its infinitary rational
relation has a computable uniformizer, a continuous one, a sequential one or a letter-to-letter
sequential one, even if the transducers with a relation of total domain are the only ones on
which the answer matters (`Cslib.Automata.BuchiTransducer.not_tm2Decidable_uniformizable`). This
holds already for transducers with a fixed finite input alphabet and a fixed output alphabet, each
with at least two letters, and for every class of functions between the letter-to-letter sequential
and the continuous ones (`Cslib.Automata.BuchiTransducer.not_tm2Decidable_of_iff_uniformizableIn`).

## The reduction

The proof reduces the complement of the Post correspondence problem (PCP). Fix two input letters,
`one` and another letter, and read an input word as a bit sequence `β` whose bit is `1` exactly at
the letters `one`; the output alphabet has two letters for the two bits. From a list `P` of
dominoes we compute a transducer with the following relation.

* If `β` has infinitely many ones, the only output is `β`.
* If `β` has finitely many ones, then `β` starts with a self-delimiting code of a word `v`, followed
  by a self-delimiting code of a nonempty sequence `s` of domino indices. The outputs are the bit
  sequences that do *not* start with the code of the top word of `s`, or do not start with the
  code of its bottom word. If an index in `s` is out of range, every output is allowed.

The domain is total. If `P` has no solution, the letter-to-letter map that sends an input word to
`β` uniformizes the relation, since the output cannot start with the codes of two different words.
If `s` is a solution with top and bottom word `v`, let `w` be the code of `v` followed by the code
of `s`. A uniformizer sends `w111…` to itself, which starts with the code of `v`, but it sends
`w1ʲ000…` to a word that does not start with it, for every `j`. So it is not continuous.

## References

* E. Filiot and S. Winter, "Synthesizing Computable Functions from Rational Specifications Over
  Infinite Words", *International Journal of Foundations of Computer Science* 35(01n02), 2024,
  179–214, <https://arxiv.org/abs/2103.05674v4>, Section 2 and Proposition 31 (not read;
  unverified), for the problems and their undecidability. The reduction above is derived here.
-/

namespace Cslib.Automata.BuchiTransducer

open Filter Decidability
open scoped ωSequence

attribute [local simp] ωSequence.cons_append_ωSequence ωSequence.map_append_ωSequence
  ωSequence.map_cons

/-! ### Accepting runs from a state -/

section Runs

variable {S A B : Type*}

private theorem spells_cons_iff {b : List A} {bs : ωSequence (List A)} {w : ωSequence A} :
    (ωSequence.cons b bs).Spells w ↔ ∃ w', w = b ++ω w' ∧ bs.Spells w' := by
  have htake : ∀ n, ((ωSequence.cons b bs).take (n + 1)).flatten = b ++ (bs.take n).flatten :=
    fun n => by simp [ωSequence.take_succ_cons]
  constructor
  · rintro ⟨h, hk⟩
    have hb : b = w.take b.length := by simpa [ωSequence.take_succ_cons] using h 1
    have hw : w = b ++ω w.drop b.length := by
      conv_lhs => rw [← ωSequence.append_take_drop b.length w, ← hb]
    refine ⟨w.drop b.length, hw, fun n => ?_, fun k => ?_⟩
    · have hn := h (n + 1)
      rw [htake, List.length_append, ωSequence.take_add, ← hb] at hn
      exact List.append_cancel_left hn
    · obtain ⟨n, hn⟩ := hk (b.length + k)
      cases n with
      | zero => exact ⟨0, by simp at hn ⊢; omega⟩
      | succ n =>
        rw [htake, List.length_append] at hn
        exact ⟨n, by omega⟩
  · rintro ⟨w', rfl, h, hk⟩
    refine ⟨fun n => ?_, fun k => ?_⟩
    · cases n with
      | zero => rfl
      | succ n =>
        rw [htake, List.length_append, ← ωSequence.append_take]
        exact congrArg (b ++ ·) (h n)
    · obtain ⟨n, hn⟩ := hk k
      exact ⟨n + 1, by rw [htake, List.length_append]; omega⟩

private theorem spells_singletons (w : ωSequence A) :
    (w.map fun a => [a]).Spells w := by
  have h : ∀ n, ((w.map fun a => [a]).take n).flatten = w.take n := by
    intro n
    rw [← ωSequence.map_take]
    induction w.take n with
    | nil => rfl
    | cons a l ih => simpa using ih
  exact ⟨fun n => by simp [h], fun k => ⟨k, by simp [h]⟩⟩

/-- An infinite path of the edge relation `E` with states `ss` and labels `ls` that visits `F`
infinitely often and spells the pair `(x, y)`. -/
private structure Path (E : S → List A × List B → S → Prop) (F : S → Prop) (ss : ωSequence S)
    (ls : ωSequence (List A × List B)) (x : ωSequence A) (y : ωSequence B) : Prop where
  edge : ∀ n, E (ss n) (ls n) (ss (n + 1))
  final : ∃ᶠ n in atTop, F (ss n)
  input : (ls.map Prod.fst).Spells x
  output : (ls.map Prod.snd).Spells y

/-- Some accepting path from the state `q` spells the pair `(x, y)`. -/
private def Acc (E : S → List A × List B → S → Prop) (F : S → Prop) (q : S)
    (x : ωSequence A) (y : ωSequence B) : Prop :=
  ∃ ss ls, ss 0 = q ∧ Path E F ss ls x y

variable {E : S → List A × List B → S → Prop} {F : S → Prop}

private theorem Path.tail {ss : ωSequence S} {ls : ωSequence (List A × List B)}
    {x : ωSequence A} {y : ωSequence B} (h : Path E F ss ls x y) :
    ∃ x' y', x = (ls 0).1 ++ω x' ∧ y = (ls 0).2 ++ω y' ∧ Path E F ss.tail ls.tail x' y' := by
  obtain ⟨x', hx, hx'⟩ := spells_cons_iff.mp
    ((ωSequence.eta (ls.map Prod.fst)).symm ▸ h.input :
      (ωSequence.cons (ls 0).1 (ls.tail.map Prod.fst)).Spells x)
  obtain ⟨y', hy, hy'⟩ := spells_cons_iff.mp
    ((ωSequence.eta (ls.map Prod.snd)).symm ▸ h.output :
      (ωSequence.cons (ls 0).2 (ls.tail.map Prod.snd)).Spells y)
  refine ⟨x', y', hx, hy, fun n => h.edge (n + 1), ?_, hx', hy'⟩
  refine frequently_atTop.mpr fun a => ?_
  obtain ⟨b, hb, hF⟩ := frequently_atTop.mp h.final (a + 1)
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  exact ⟨c, by omega, hF⟩

private theorem Acc.cases {q : S} {x : ωSequence A} {y : ωSequence B} (h : Acc E F q x y) :
    ∃ u v q' x' y', E q (u, v) q' ∧ x = u ++ω x' ∧ y = v ++ω y' ∧ Acc E F q' x' y' := by
  obtain ⟨ss, ls, rfl, hp⟩ := h
  obtain ⟨x', y', hx, hy, ht⟩ := hp.tail
  exact ⟨_, _, _, x', y', hp.edge 0, hx, hy, ss.tail, ls.tail, rfl, ht⟩

private theorem Acc.cons {q q' : S} {u : List A} {v : List B} {x : ωSequence A} {y : ωSequence B}
    (he : E q (u, v) q') (h : Acc E F q' x y) : Acc E F q (u ++ω x) (v ++ω y) := by
  obtain ⟨ss, ls, rfl, hp⟩ := h
  refine ⟨ωSequence.cons q ss, ωSequence.cons (u, v) ls, rfl, ?_, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact he
    | succ n => exact hp.edge n
  · refine frequently_atTop.mpr fun a => ?_
    obtain ⟨b, hb, hF⟩ := frequently_atTop.mp hp.final a
    exact ⟨b + 1, by omega, hF⟩
  · rw [ωSequence.map_cons]
    exact spells_cons_iff.mpr ⟨x, rfl, hp.input⟩
  · rw [ωSequence.map_cons]
    exact spells_cons_iff.mpr ⟨y, rfl, hp.output⟩

/-- Every state on an accepting path starts an accepting path on suffixes of the two words. -/
private theorem Path.acc {ss : ωSequence S} {ls : ωSequence (List A × List B)} {x : ωSequence A}
    {y : ωSequence B} (h : Path E F ss ls x y) (n : ℕ) :
    ∃ u v x' y', x = u ++ω x' ∧ y = v ++ω y' ∧ Acc E F (ss n) x' y' := by
  induction n generalizing ss ls x y with
  | zero => exact ⟨[], [], x, y, rfl, rfl, ss, ls, rfl, h⟩
  | succ n ih =>
    obtain ⟨x', y', hx, hy, ht⟩ := h.tail
    obtain ⟨u, v, x'', y'', rfl, rfl, ha⟩ := ih ht
    exact ⟨(ls 0).1 ++ u, (ls 0).2 ++ v, x'', y'',
      by rw [hx, ωSequence.append_append_ωSequence],
      by rw [hy, ωSequence.append_append_ωSequence], ha⟩

/-- If `E` leads from `ss n` to `ss (n + 1)` reading letter `n` of `x` and writing letter `n` of
`y`, for every `n`, and `ss` visits `F` infinitely often, then `(x, y)` is spelled by an accepting
path from `ss 0`. -/
private theorem Acc.of_letters {ss : ωSequence S} {x : ωSequence A} {y : ωSequence B}
    (he : ∀ n, E (ss n) ([x n], [y n]) (ss (n + 1))) (hf : ∃ᶠ n in atTop, F (ss n)) :
    Acc E F (ss 0) x y :=
  ⟨ss, fun n => ([x n], [y n]), rfl, he, hf, spells_singletons x, spells_singletons y⟩

private theorem Path.eq_of_letters {ss : ωSequence S} {ls : ωSequence (List A × List B)}
    {x a : ωSequence A} {y b : ωSequence B} (h : Path E F ss ls x y)
    (hl : ∀ n, ls n = ([a n], [b n])) : x = a ∧ y = b := by
  have hls : ls = fun n => ([a n], [b n]) := ωSequence.ext hl
  subst hls
  exact ⟨h.input.eq_of_spells (spells_singletons a), h.output.eq_of_spells (spells_singletons b)⟩

/-- Let `num` be an injective numbering of the states of an edge relation `E` such that the table
`t` starts in `num q`, its accepting states are the numbers of the states in `F`, and its edges are
those of `E`, with the states numbered. Then `t` realizes the pairs spelled by the accepting paths
of `E` from `q`. -/
private theorem realizes_iff_acc {t : BuchiTransducer A B} {num : S → ℕ}
    (hnum : Function.Injective num) {q : S} (hq : t.initial = num q)
    (hF : ∀ p, num p ∈ t.finalStates ↔ F p)
    (hE : ∀ n l m, (n, l, m) ∈ t.edges ↔ ∃ p q, num p = n ∧ num q = m ∧ E p l q)
    {x : ωSequence A} {y : ωSequence B} : t.Realizes x y ↔ Acc E F q x y := by
  constructor
  · rintro ⟨ls, ⟨ss, ⟨hs, hr⟩, hf⟩, hx, hy⟩
    choose p q' hp hq' hpq using fun n => (hE _ _ _).mp (hr n)
    have hnext : ∀ n, q' n = p (n + 1) := fun n => hnum ((hq' n).trans (hp (n + 1)).symm)
    refine ⟨p, ls, hnum ((hp 0).trans (Eq.trans hs hq)), ⟨fun n => ?_, ?_, hx, hy⟩⟩
    · have he := hpq n
      rw [hnext n] at he
      exact he
    · exact hf.mono fun n hn => (hF _).mp ((hp n).symm ▸ hn)
  · rintro ⟨ss, ls, hs, he, hf, hx, hy⟩
    have hedge : ∀ n, (num (ss n), ls n, num (ss (n + 1))) ∈ t.edges :=
      fun n => (hE _ _ _).mpr ⟨_, _, rfl, rfl, he n⟩
    have hmem : ∀ n, num (ss n) ∈ t.states := by
      intro n
      simp only [BuchiTable.states, List.mem_toFinset, List.mem_cons, List.mem_append,
        List.mem_map]
      exact Or.inr (Or.inl (Or.inr ⟨_, hedge n, rfl⟩))
    refine ⟨ls, ⟨⟨fun n => ⟨num (ss n), hmem n⟩⟩, ⟨?_, fun n => hedge n⟩, ?_⟩, hx, hy⟩
    · exact (congrArg num hs).trans hq.symm
    · exact hf.mono fun n hn => (hF _).mpr hn

end Runs

/-! ### Self-delimiting codes -/

section Codes

/-- Put the bit `1` before every bit. Followed by a `0`, this is a self-delimiting code
(`mark_inj`). -/
private def mark (v : List Bool) : List Bool := v.flatMap fun b => [true, b]

private theorem mark_append (v w : List Bool) : mark (v ++ w) = mark v ++ mark w :=
  List.flatMap_append

private theorem mark_inj {v w : List Bool} {x y : ωSequence Bool}
    (h : mark v ++ω (false ::ω x) = mark w ++ω (false ::ω y)) : v = w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w => simpa [mark] using congrArg (fun z : ωSequence Bool => z 0) h
  | cons a v ih =>
    cases w with
    | nil => simpa [mark] using congrArg (fun z : ωSequence Bool => z 0) h
    | cons b w =>
      have h' : true ::ω a ::ω (mark v ++ω (false ::ω x)) =
          true ::ω b ::ω (mark w ++ω (false ::ω y)) := h
      obtain ⟨-, h'⟩ := ωSequence.cons_injective2 h'
      rw [ih (ωSequence.cons_injective2 h').2, (ωSequence.cons_injective2 h').1]

variable {α : Type*} [DecidableEq α]

/-- Replace each letter by its indicator vector along a fixed list of letters. -/
private def hot (letters : List α) (u : List α) : List Bool :=
  u.flatMap fun a => letters.map fun b => decide (b = a)

private theorem hot_append (letters u v : List α) :
    hot letters (u ++ v) = hot letters u ++ hot letters v :=
  List.flatMap_append

private theorem hot_injective {letters : List α} (h : ∀ a, a ∈ letters) :
    Function.Injective (hot letters) := by
  have hpos : letters ≠ [] ∨ IsEmpty α := by
    rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
    · exact Or.inr hα
    · exact Or.inl (List.ne_nil_of_mem (h a))
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v =>
      rcases hpos with hne | hα
      · simp [hot, hne] at hv
      · exact hα.elim b
  | cons a u ih =>
    intro v hv
    cases v with
    | nil =>
      rcases hpos with hne | hα
      · simp [hot, hne] at hv
      · exact hα.elim a
    | cons b v =>
      obtain ⟨hab, huv⟩ := List.append_inj
        (show (letters.map fun c => decide (c = a)) ++ hot letters u =
          (letters.map fun c => decide (c = b)) ++ hot letters v from hv) (by simp)
      have heq := List.map_inj_left.mp hab a (h a)
      rw [ih huv, show a = b by simpa using heq]

/-- A bit sequence that does not start with `w` starts with a word that first differs from `w`
in its last bit. -/
private theorem exists_mismatch {w : List Bool} {y : ωSequence Bool}
    (h : ¬ ∃ y', y = w ++ω y') :
    ∃ j < w.length, ∃ y', y = (w.take j ++ [!w.getD j false]) ++ω y' := by
  induction w generalizing y with
  | nil => exact (h ⟨y, rfl⟩).elim
  | cons b w ih =>
    by_cases hb : y 0 = b
    · have h' : ¬ ∃ y', y.tail = w ++ω y' := by
        rintro ⟨y', hy'⟩
        refine h ⟨y', ?_⟩
        rw [← ωSequence.eta y, hy']
        exact congrArg (· ::ω (w ++ω y')) hb
      obtain ⟨j, hj, y', hy'⟩ := ih h'
      refine ⟨j + 1, by simpa using hj, y', ?_⟩
      rw [← ωSequence.eta y, hy']
      exact congrArg (· ::ω ((w.take j ++ [!w.getD j false]) ++ω y')) hb
    · refine ⟨0, by simp, y.tail, ?_⟩
      conv_lhs => rw [← ωSequence.eta y]
      exact congrArg (· ::ω y.tail) (Bool.eq_not.mpr hb)

private theorem not_mismatch {B : Type*} {e : Bool → B} (he : Function.Injective e)
    {w r : List Bool} {j : ℕ} (hj : j < w.length) {x y : ωSequence B}
    (h : (w.take j ++ [!w.getD j false]).map e ++ω x = (w ++ r).map e ++ω y) : False := by
  have hget := congrArg (fun z : ωSequence B => z j) h
  rw [ωSequence.get_append_left _ _ _ (by simp; omega),
    ωSequence.get_append_left _ _ _ (by simp; omega), List.getElem_map, List.getElem_map] at hget
  have hbit := he hget
  rw [List.getElem_append_left hj] at hbit
  simp [List.getElem_append_right, Nat.min_eq_left hj.le, List.getElem?_eq_getElem hj] at hbit

private theorem replicate_append_inj {A : Type*} {a c c' : A} (hc : c ≠ a) (hc' : c' ≠ a)
    {i j : ℕ} {x y : ωSequence A}
    (h : List.replicate i a ++ω (c ::ω x) = List.replicate j a ++ω (c' ::ω y)) :
    i = j ∧ c = c' ∧ x = y := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      obtain ⟨h1, h2⟩ := ωSequence.cons_injective2 h
      exact ⟨rfl, h1, h2⟩
    | succ j => exact (hc (ωSequence.cons_injective2 h).1).elim
  | succ i ih =>
    cases j with
    | zero => exact (hc' (ωSequence.cons_injective2 h).1.symm).elim
    | succ j =>
      obtain ⟨rfl, h2⟩ := ih (ωSequence.cons_injective2 h).2
      exact ⟨rfl, h2⟩

private theorem replicate_append_ne {A : Type*} {a c : A} (hc : c ≠ a) {i n : ℕ} (hi : i < n)
    {x y : ωSequence A} (h : List.replicate n a ++ω x = List.replicate i a ++ω (c ::ω y)) :
    False := by
  have hleft : (List.replicate n a ++ω x) i = a := by
    rw [ωSequence.get_append_left _ _ _ (by simpa using hi), List.getElem_replicate]
  have hright : (List.replicate i a ++ω (c ::ω y)) i = c := by
    rw [ωSequence.get_append_right' (by simp)]
    simp
  exact hc (hright.symm.trans ((congrArg (fun z : ωSequence A => z i) h).symm.trans hleft))

end Codes

/-! ### The transducer of a list of dominoes -/

section Reduction

open Post (Domino)

/-- The states of the transducer. `copy s` copies the input bits, and `s` says whether the last
one was `1`; `skip` skips the code of a word; `side b` compares the output with the code of the
top word (`b = true`) or the bottom word (`b = false`) of the domino sequence on the input; `free`
and `done` read and write anything, `done` only zeros on the input. -/
private inductive St
  | init
  | copy (seen : Bool)
  | skip
  | side (b : Bool)
  | free
  | done

private def St.num : St → ℕ
  | init => 0
  | copy false => 1
  | copy true => 2
  | skip => 3
  | side false => 4
  | side true => 5
  | free => 6
  | done => 7

private theorem St.num_injective : Function.Injective St.num := by
  intro p q h
  rcases p with _ | (_ | _) | _ | (_ | _) | _ | _ <;>
    rcases q with _ | (_ | _) | _ | (_ | _) | _ | _ <;> first | rfl | simp [St.num] at h

private def St.Final (p : St) : Prop := p = copy true ∨ p = done

variable {α A B : Type*} [DecidableEq α]

/-- The code of the top (`b = true`) or bottom (`b = false`) word of a domino. -/
private def word (letters : List α) (b : Bool) (d : Domino α) : List Bool :=
  mark (hot letters (if b then d.1 else d.2))

/-- The code of the top (`b = true`) or bottom (`b = false`) word of a sequence of dominoes. -/
private def words (letters : List α) (b : Bool) (s : List (Domino α)) : List Bool :=
  s.flatMap (word letters b)

private theorem words_true (letters : List α) (s : List (Domino α)) :
    words letters true s = mark (hot letters (Post.top s)) := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    rw [Post.top_cons, hot_append, mark_append, ← ih]
    rfl

private theorem words_false (letters : List α) (s : List (Domino α)) :
    words letters false s = mark (hot letters (Post.bottom s)) := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    rw [Post.bottom_cons, hot_append, mark_append, ← ih]
    rfl

/-- The edges of the transducer. The input letter `one` stands for the bit `1` and every other
letter for `0`; `e` gives the output letters for the bits. A domino is named on the input by its
index `i` as `1ⁱ0`, followed by `1` if another domino follows and by `0` otherwise. -/
private inductive Edge (letters : List α) (one : A) (e : Bool → B) (P : List (Domino α)) :
    St → List A × List B → St → Prop
  | startCopy : Edge letters one e P .init ([], []) (.copy false)
  | startSkip : Edge letters one e P .init ([], []) .skip
  | copyOne (s : Bool) : Edge letters one e P (.copy s) ([one], [e true]) (.copy true)
  | copyZero (s : Bool) (c : A) (hc : c ≠ one) :
      Edge letters one e P (.copy s) ([c], [e false]) (.copy false)
  | skipBit (c : A) : Edge letters one e P .skip ([one, c], []) .skip
  | skipEnd (b : Bool) (c : A) (hc : c ≠ one) : Edge letters one e P .skip ([c], []) (.side b)
  | badIndex (b : Bool) :
      Edge letters one e P (.side b) (List.replicate P.length one, []) .free
  | domino (b : Bool) (i : ℕ) (d : Domino α) (c : A) (hd : P[i]? = some d) (hc : c ≠ one) :
      Edge letters one e P (.side b)
        (List.replicate i one ++ [c, one], (word letters b d).map e) (.side b)
  | tooLong (b : Bool) (i : ℕ) (d : Domino α) (c c' : A) (hd : P[i]? = some d) (hc : c ≠ one)
      (hc' : c' ≠ one) :
      Edge letters one e P (.side b)
        (List.replicate i one ++ [c, c'], (word letters b d ++ [true]).map e) .free
  | mismatch (b : Bool) (i : ℕ) (d : Domino α) (c : A) (j : ℕ) (hd : P[i]? = some d)
      (hc : c ≠ one) (hj : j < (word letters b d).length) :
      Edge letters one e P (.side b)
        (List.replicate i one ++ [c],
          ((word letters b d).take j ++ [!(word letters b d).getD j false]).map e) .free
  | freeLetter (a : A) (t : Bool) : Edge letters one e P .free ([a], [e t]) .free
  | lastOne (c : A) (t : Bool) (hc : c ≠ one) : Edge letters one e P .free ([c], [e t]) .done
  | zeros (c : A) (t : Bool) (hc : c ≠ one) : Edge letters one e P .done ([c], [e t]) .done

variable {letters : List α} {one : A} {e : Bool → B} {P : List (Domino α)}

/-- `x` has only finitely many letters `one`. -/
private def Finitely (one : A) (x : ωSequence A) : Prop := ∃ N, ∀ n ≥ N, x n ≠ one

private theorem Finitely.append {u : List A} {x : ωSequence A} (h : Finitely one x) :
    Finitely one (u ++ω x) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨u.length + N, fun n hn => ?_⟩
  rw [ωSequence.get_append_right' (by omega)]
  exact hN _ (by omega)

private theorem finitely_of_append {u : List A} {x : ωSequence A} (h : Finitely one (u ++ω x)) :
    Finitely one x := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  have := hN (u.length + n) (by omega)
  rwa [ωSequence.get_append_right] at this

/-- From `free`, an accepting path spells every pair of an input with finitely many ones and an
output that uses only the two letters for the bits. -/
private theorem acc_free {x : ωSequence A} (h : Finitely one x) (y : ωSequence Bool) :
    Acc (Edge letters one e P) St.Final .free x (y.map e) := by
  obtain ⟨N, hN⟩ := h
  refine Acc.of_letters (ss := ⟨fun n => if n ≤ N then St.free else St.done⟩) (fun n => ?_) ?_
  · change Edge letters one e P (if n ≤ N then St.free else St.done) ([x n], [e (y n)])
      (if n + 1 ≤ N then St.free else St.done)
    by_cases h1 : n + 1 ≤ N
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      exact .freeLetter _ _
    · rw [ite_eq_right h1]
      by_cases h2 : n ≤ N
      · rw [ite_eq_left h2]
        exact .lastOne _ _ (hN n (by omega))
      · rw [ite_eq_right h2]
        exact .zeros _ _ (hN n (by omega))
  · refine frequently_atTop.mpr fun a => ⟨max a (N + 1), le_max_left _ _, ?_⟩
    change St.Final (if max a (N + 1) ≤ N then St.free else St.done)
    rw [ite_eq_right (by omega)]
    exact Or.inr rfl

private theorem not_one_of_acc_done {x : ωSequence A} {y : ωSequence B}
    (h : Acc (Edge letters one e P) St.Final .done x y) : ∀ n, x n ≠ one := by
  obtain ⟨ss, ls, hs, hp⟩ := h
  have hdone : ∀ n, ss n = .done := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      have he := hp.edge n
      rw [ih] at he
      generalize ss (n + 1) = q at he ⊢
      generalize ls n = l at he
      cases he
      rfl
  have hl : ∀ n, ∃ c t, c ≠ one ∧ ls n = ([c], [t]) := by
    intro n
    have he := hp.edge n
    rw [hdone n, hdone (n + 1)] at he
    generalize ls n = l at he ⊢
    cases he with
    | zeros c t hc => exact ⟨c, e t, hc, rfl⟩
  choose c t hc hct using hl
  obtain ⟨rfl, -⟩ := hp.eq_of_letters (a := c) (b := t) hct
  exact hc

/-- An accepting path from `skip` reads only finitely many ones. -/
private theorem finitely_of_acc_skip {x : ωSequence A} {y : ωSequence B}
    (h : Acc (Edge letters one e P) St.Final .skip x y) : Finitely one x := by
  obtain ⟨ss, ls, hs, hp⟩ := h
  have hinv : ∀ n, ss n = .skip ∨ (∃ b, ss n = .side b) ∨ ss n = .free ∨ ss n = .done := by
    intro n
    induction n with
    | zero => exact Or.inl hs
    | succ n ih =>
      have he := hp.edge n
      generalize ss (n + 1) = q at he ⊢
      generalize ls n = l at he
      rcases ih with h | ⟨b, h⟩ | h | h <;> rw [h] at he <;> cases he <;> simp
  obtain ⟨n, hn⟩ := hp.final.exists
  have hdone : ss n = .done := by
    rcases hn with hn | hn
    · rcases hinv n with h | ⟨b, h⟩ | h | h <;> rw [h] at hn <;> cases hn
    · exact hn
  obtain ⟨u, v, x', y', rfl, -, ha⟩ := hp.acc n
  rw [hdone] at ha
  exact Finitely.append ⟨0, fun n _ => not_one_of_acc_done ha n⟩

variable [DecidableEq A]

/-- The bit sequence of an input word: `1` exactly at the letters `one`. -/
private def bits (one : A) (x : ωSequence A) : ωSequence Bool := x.map fun a => decide (a = one)

private theorem acc_copy {x : ωSequence A} (h : ¬ Finitely one x) :
    Acc (Edge letters one e P) St.Final (.copy false) x ((bits one x).map e) := by
  refine Acc.of_letters (ss := ωSequence.cons (St.copy false) ((bits one x).map St.copy))
    (fun n => ?_) ?_
  · have hstep : ∀ s, Edge letters one e P (.copy s) ([x n], [e (decide (x n = one))])
        (.copy (decide (x n = one))) := by
      intro s
      by_cases hx : x n = one
      · simpa [hx] using Edge.copyOne s
      · simpa [hx] using Edge.copyZero s (x n) hx
    cases n with
    | zero => exact hstep false
    | succ n => exact hstep _
  · refine frequently_atTop.mpr fun a => ?_
    simp only [Finitely, not_exists, not_forall, not_not] at h
    obtain ⟨n, hn, hx⟩ := h a
    refine ⟨n + 1, by omega, Or.inl ?_⟩
    change St.copy (decide (x n = one)) = _
    rw [hx, decide_eq_true rfl]

/-- An accepting path from `copy false` copies the bits and reads infinitely many ones. -/
private theorem of_acc_copy {x : ωSequence A} {y : ωSequence B}
    (h : Acc (Edge letters one e P) St.Final (.copy false) x y) :
    y = (bits one x).map e ∧ ¬ Finitely one x := by
  obtain ⟨ss, ls, hs, hp⟩ := h
  have hinv : ∀ n, ∃ s, ss n = .copy s := by
    intro n
    induction n with
    | zero => exact ⟨_, hs⟩
    | succ n ih =>
      obtain ⟨s, h⟩ := ih
      have he := hp.edge n
      rw [h] at he
      generalize ss (n + 1) = q at he ⊢
      generalize ls n = l at he
      cases he <;> exact ⟨_, rfl⟩
  have hl : ∀ n, ∃ c, ls n = ([c], [e (decide (c = one))]) ∧
      ss (n + 1) = .copy (decide (c = one)) := by
    intro n
    obtain ⟨s, h⟩ := hinv n
    have he := hp.edge n
    rw [h] at he
    generalize ss (n + 1) = q at he ⊢
    generalize ls n = l at he ⊢
    cases he with
    | copyOne => exact ⟨one, by simp⟩
    | copyZero _ c hc => exact ⟨c, by simp [hc]⟩
  choose c hc hsc using hl
  obtain ⟨rfl, rfl⟩ := hp.eq_of_letters (a := c) (b := fun n => e (decide (c n = one))) hc
  refine ⟨rfl, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨n, hn, hF⟩ := frequently_atTop.mp hp.final (N + 1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : c m ≠ one := hN m (by omega)
  rw [St.Final, hsc m, decide_eq_false hm] at hF
  rcases hF with hF | hF <;> cases hF

/-- `Skips one x v x'`: the input `x` consists of the code of the bit word `v`, each bit preceded
by a `1` and the whole followed by a `0`, and the rest `x'`. -/
private inductive Skips (one : A) : ωSequence A → List Bool → ωSequence A → Prop
  | done (c : A) (x : ωSequence A) (hc : c ≠ one) : Skips one (c ::ω x) [] x
  | step (c : A) (x : ωSequence A) (v : List Bool) (x' : ωSequence A) (h : Skips one x v x') :
      Skips one (one ::ω c ::ω x) (decide (c = one) :: v) x'

private theorem Skips.bits_eq {x x' : ωSequence A} {v : List Bool} (h : Skips one x v x') :
    ∃ r, bits one x = mark v ++ω (false ::ω r) := by
  induction h with
  | done c x hc =>
    refine ⟨bits one x, ?_⟩
    rw [bits, ωSequence.map_cons, decide_eq_false hc]
    rfl
  | step c x v x' _ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r, ?_⟩
    rw [bits, ωSequence.map_cons, ωSequence.map_cons, decide_eq_true rfl]
    change _ ::ω _ ::ω bits one x = _
    rw [hr]
    rfl

private theorem Skips.acc {x x' : ωSequence A} {v : List Bool} (h : Skips one x v x') {b : Bool}
    {y : ωSequence B} (ha : Acc (Edge letters one e P) St.Final (.side b) x' y) :
    Acc (Edge letters one e P) St.Final .skip x y := by
  induction h with
  | done c x hc => exact Acc.cons (u := [c]) (v := []) (.skipEnd b c hc) ha
  | step c x v x' _ ih => exact Acc.cons (u := [one, c]) (v := []) (.skipBit c) (ih ha)

private theorem Skips.of_acc {x x' : ωSequence A} {v : List Bool} (h : Skips one x v x')
    {y : ωSequence B} (ha : Acc (Edge letters one e P) St.Final .skip x y) :
    ∃ b, Acc (Edge letters one e P) St.Final (.side b) x' y := by
  induction h with
  | done c x hc =>
    obtain ⟨u, w, q, x', y', he, hx, rfl, ha⟩ := ha.cases
    cases he with
    | skipBit c' => exact (hc (ωSequence.cons_injective2 hx).1).elim
    | skipEnd b c' _ =>
      obtain ⟨-, rfl⟩ := ωSequence.cons_injective2 hx
      exact ⟨b, ha⟩
  | step c x v x' _ ih =>
    obtain ⟨u, w, q, x'', y', he, hx, rfl, ha⟩ := ha.cases
    cases he with
    | skipBit c' =>
      obtain ⟨-, hx⟩ := ωSequence.cons_injective2 hx
      obtain ⟨-, rfl⟩ := ωSequence.cons_injective2 hx
      exact ih ha
    | skipEnd b c' hc' => exact (hc' (ωSequence.cons_injective2 hx).1.symm).elim

private theorem exists_skips {zero : A} (hz : zero ≠ one) (v : List Bool) :
    ∃ V : List A, ∀ x, Skips one (V ++ω x) v x := by
  induction v with
  | nil => exact ⟨[zero], fun x => .done zero x hz⟩
  | cons b v ih =>
    obtain ⟨V, hV⟩ := ih
    refine ⟨one :: (if b then one else zero) :: V, fun x => ?_⟩
    have h := Skips.step (if b then one else zero) _ v x (hV x)
    cases b
    · rw [decide_eq_false (by simpa using hz)] at h
      exact h
    · rw [decide_eq_true (by simp)] at h
      exact h

private theorem Finitely.exists_skips {x : ωSequence A} (h : Finitely one x) :
    ∃ v x', Skips one x v x' ∧ Finitely one x' := by
  obtain ⟨N, hN⟩ := h
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_cases hx : x 0 = one
    · have hpos : 0 < N := by
        by_contra hneg
        exact hN 0 (by omega) hx
      obtain ⟨v, x', hs, hf⟩ := ih (N - 1) (by omega) (x := x.tail.tail)
        fun n hn => hN (n + 1 + 1) (by omega)
      refine ⟨decide (x.tail.head = one) :: v, x', ?_, hf⟩
      rw [← ωSequence.eta x, ← ωSequence.eta x.tail, show x.head = one from hx]
      exact .step _ _ v x' hs
    · refine ⟨[], x.tail, ?_, N, fun n hn => hN (n + 1) (by omega)⟩
      rw [← ωSequence.eta x]
      exact .done _ _ hx

omit [DecidableEq A] [DecidableEq α] in
/-- `Names one P x s`: the input `x` starts with the code of the nonempty sequence `s` of
dominoes from `P`. -/
private inductive Names (one : A) (P : List (Domino α)) :
    ωSequence A → List (Domino α) → Prop
  | last (i : ℕ) (d : Domino α) (c c' : A) (x : ωSequence A) (hd : P[i]? = some d)
      (hc : c ≠ one) (hc' : c' ≠ one) :
      Names one P (List.replicate i one ++ω (c ::ω c' ::ω x)) [d]
  | cons (i : ℕ) (d : Domino α) (c : A) (x : ωSequence A) (s : List (Domino α))
      (hd : P[i]? = some d) (hc : c ≠ one) (h : Names one P x s) :
      Names one P (List.replicate i one ++ω (c ::ω one ::ω x)) (d :: s)

omit [DecidableEq A] in
/-- Let `x` have finitely many ones and start with the code of `s`. From `side b`, an accepting
path spells `x` with every bit sequence that does not start with the code of the top (`b = true`)
or bottom (`b = false`) word of `s`, followed by a `0`. -/
private theorem Names.acc {x : ωSequence A} {s : List (Domino α)} (h : Names one P x s)
    (hx : Finitely one x) (b : Bool) (y : ωSequence Bool) :
    (∃ r, y = words letters b s ++ω (false ::ω r)) ∨
      Acc (Edge letters one e P) St.Final (.side b) x (y.map e) := by
  induction h generalizing y with
  | last i d c c' x hd hc hc' =>
    by_cases hy : ∃ y', y = word letters b d ++ω y'
    · obtain ⟨y', rfl⟩ := hy
      cases h0 : y' 0 with
      | false =>
        refine Or.inl ⟨y'.tail, ?_⟩
        conv_lhs => rw [← ωSequence.eta y', show y'.head = false from h0]
        simp [words]
      | true =>
        right
        have hf : Finitely one x := finitely_of_append (u := List.replicate i one ++ [c, c'])
          (by rw [ωSequence.append_append_ωSequence]; exact hx)
        have := Acc.cons (.tooLong b i d c c' hd hc hc') (acc_free (e := e) (P := P)
          (letters := letters) hf y'.tail)
        conv in y' => rw [← ωSequence.eta y', show y'.head = true from h0]
        simpa using this
    · obtain ⟨j, hj, y', rfl⟩ := exists_mismatch hy
      right
      have hf : Finitely one (c' ::ω x) := finitely_of_append (u := List.replicate i one ++ [c])
        (by rw [ωSequence.append_append_ωSequence]; exact hx)
      have := Acc.cons (.mismatch b i d c j hd hc hj) (acc_free (e := e) (P := P)
        (letters := letters) hf y')
      simpa using this
  | cons i d c x s hd hc _ ih =>
    have hf : Finitely one x := finitely_of_append (u := List.replicate i one ++ [c, one])
      (by rw [ωSequence.append_append_ωSequence]; exact hx)
    by_cases hy : ∃ y', y = word letters b d ++ω y'
    · obtain ⟨y', rfl⟩ := hy
      rcases ih hf y' with ⟨r, rfl⟩ | ha
      · exact Or.inl ⟨r, by simp [words]⟩
      · right
        have := Acc.cons (.domino b i d c hd hc) ha
        simpa using this
    · obtain ⟨j, hj, y', rfl⟩ := exists_mismatch hy
      right
      have hf : Finitely one (one ::ω x) := finitely_of_append (u := List.replicate i one ++ [c])
        (by rw [ωSequence.append_append_ωSequence]; exact hx)
      have := Acc.cons (.mismatch b i d c j hd hc hj) (acc_free (e := e) (P := P)
        (letters := letters) hf y')
      simpa using this

omit [DecidableEq A] in
/-- Let `x` start with the code of `s`, and let the two output letters for the bits be different.
From `side b`, no accepting path spells `x` with an output that starts with the code of the top
(`b = true`) or bottom (`b = false`) word of `s`, followed by a `0`. -/
private theorem Names.not_acc (hinj : Function.Injective e) {x : ωSequence A}
    {s : List (Domino α)} (h : Names one P x s) (b : Bool) (r : ωSequence B) :
    ¬ Acc (Edge letters one e P) St.Final (.side b) x
      ((words letters b s ++ [false]).map e ++ω r) := by
  induction h with
  | last i d c c' x hd hc hc' =>
    intro ha
    obtain ⟨u, w, q, x', y', he, hx, hy, -⟩ := ha.cases
    have hi : i < P.length := (List.getElem?_eq_some_iff.mp hd).1
    have hwords : words letters b [d] = word letters b d := List.append_nil _
    rw [hwords] at hy
    cases he with
    | badIndex => exact replicate_append_ne hc hi hx.symm
    | domino _ i' d' c'' hd' hc'' =>
      rw [ωSequence.append_append_ωSequence] at hx
      obtain ⟨-, -, hx⟩ := replicate_append_inj hc hc'' hx
      exact hc' (ωSequence.cons_injective2 hx).1
    | tooLong _ i' d' c'' c''' hd' hc'' =>
      rw [ωSequence.append_append_ωSequence] at hx
      obtain ⟨rfl, -, -⟩ := replicate_append_inj hc hc'' hx
      obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
      have hlist := (ωSequence.append_left_right_injective _ _ _ _ hy (by simp)).1
      simpa using List.map_injective_iff.mpr hinj hlist
    | mismatch _ i' d' c'' j hd' hc'' hj =>
      rw [ωSequence.append_append_ωSequence] at hx
      obtain ⟨rfl, -, -⟩ := replicate_append_inj hc hc'' hx
      obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
      exact not_mismatch hinj hj hy.symm
  | cons i d c x s hd hc _ ih =>
    intro ha
    obtain ⟨u, w, q, x', y', he, hx, hy, ha⟩ := ha.cases
    have hi : i < P.length := (List.getElem?_eq_some_iff.mp hd).1
    have hwords : words letters b (d :: s) = word letters b d ++ words letters b s := rfl
    rw [hwords, List.append_assoc] at hy
    cases he with
    | badIndex => exact replicate_append_ne hc hi hx.symm
    | domino _ i' d' c'' hd' hc'' =>
      rw [ωSequence.append_append_ωSequence] at hx
      obtain ⟨rfl, -, hx⟩ := replicate_append_inj hc hc'' hx
      obtain ⟨-, rfl⟩ := ωSequence.cons_injective2 hx
      obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
      rw [List.map_append, ωSequence.append_append_ωSequence] at hy
      rw [← ωSequence.append_right_injective _ _ _ hy] at ha
      exact ih ha
    | tooLong _ i' d' c'' c''' hd' hc'' hc''' =>
      rw [ωSequence.append_append_ωSequence] at hx
      obtain ⟨-, -, hx⟩ := replicate_append_inj hc hc'' hx
      exact hc''' (ωSequence.cons_injective2 hx).1.symm
    | mismatch _ i' d' c'' j hd' hc'' hj =>
      rw [ωSequence.append_append_ωSequence] at hx
      obtain ⟨rfl, -, -⟩ := replicate_append_inj hc hc'' hx
      obtain rfl : d = d' := Option.some_injective _ (hd.symm.trans hd')
      exact not_mismatch hinj hj hy.symm

omit [DecidableEq α] [DecidableEq A] in
private theorem exists_names {zero : A} (hz : zero ≠ one) {s : List (Domino α)} (hs : s ≠ [])
    (hP : ∀ d ∈ s, d ∈ P) : ∃ W : List A, ∀ x, Names one P (W ++ω x) s := by
  induction s with
  | nil => exact (hs rfl).elim
  | cons d s ih =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hP d List.mem_cons_self)
    by_cases hs' : s = []
    · subst hs'
      refine ⟨List.replicate i one ++ [zero, zero], fun x => ?_⟩
      simpa using Names.last i d zero zero x hi hz hz
    · obtain ⟨W, hW⟩ := ih hs' fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')
      refine ⟨List.replicate i one ++ [zero, one] ++ W, fun x => ?_⟩
      simpa using Names.cons i d zero _ s hi hz (hW x)

omit [DecidableEq A] in
/-- An input with finitely many ones either starts with the code of a nonempty sequence of
dominoes from `P`, or runs into an index out of range, and then the states `side b` allow every
output that uses only the two letters for the bits. -/
private theorem Finitely.names_or_acc {x : ωSequence A} (h : Finitely one x) :
    (∃ s, s ≠ [] ∧ (∀ d ∈ s, d ∈ P) ∧ Names one P x s) ∨
      ∀ (b : Bool) (y : ωSequence Bool),
        Acc (Edge letters one e P) St.Final (.side b) x (y.map e) := by
  obtain ⟨N, hN⟩ := h
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    -- the first zero of `x`
    have hex : ∃ n, x n ≠ one := ⟨N, hN N le_rfl⟩
    classical
    let i := Nat.find hex
    have hc : x i ≠ one := Nat.find_spec hex
    have hones : x.take i = List.replicate i one := by
      refine List.ext_getElem (by simp) fun n hn _ => ?_
      rw [ωSequence.take_get, List.getElem_replicate]
      exact not_not.mp (Nat.find_min hex (by rwa [ωSequence.length_take] at hn))
    have hx : x = List.replicate i one ++ω (x i ::ω x (i + 1) ::ω x.drop (i + 2)) := by
      conv_lhs => rw [← ωSequence.append_take_drop i x, hones]
      congr 1
      refine ωSequence.ext fun n => ?_
      rcases n with _ | _ | n
      · simp
      · simp
      · change x.drop i (n + 2) = x.drop (i + 2) n
        rw [ωSequence.get_drop, ωSequence.get_drop]
        congr 1
        omega
    have hf : ∀ n, Finitely one (x.drop n) := fun n =>
      ⟨N, fun m hm => by rw [ωSequence.get_drop]; exact hN _ (by omega)⟩
    by_cases hi : i < P.length
    · have hd : P[i]? = some P[i] := List.getElem?_eq_getElem hi
      by_cases h1 : x (i + 1) = one
      · have hpos : i + 1 < N := by
          by_contra hneg
          exact hN (i + 1) (by omega) h1
        rcases ih (N - 1) (by omega) (x := x.drop (i + 2)) fun n hn => by
            rw [ωSequence.get_drop]; exact hN _ (by omega) with ⟨s, -, hsP, hs⟩ | ha
        · refine Or.inl ⟨P[i] :: s, by simp, ?_, ?_⟩
          · exact List.forall_mem_cons.mpr ⟨List.getElem_mem hi, hsP⟩
          · rw [hx, h1]
            exact .cons i _ _ _ s hd hc hs
        · right
          intro b y
          by_cases hy : ∃ y', y = word letters b P[i] ++ω y'
          · obtain ⟨y', rfl⟩ := hy
            have := Acc.cons (.domino b i P[i] (x i) hd hc) (ha b y')
            rw [hx, h1]
            simpa using this
          · obtain ⟨j, hj, y', rfl⟩ := exists_mismatch hy
            have := Acc.cons (.mismatch b i P[i] (x i) j hd hc hj) (acc_free (e := e) (P := P)
              (letters := letters) (Finitely.append (u := [one]) (hf (i + 2))) y')
            rw [hx, h1]
            simpa using this
      · refine Or.inl ⟨[P[i]], by simp, by simp, ?_⟩
        rw [hx]
        exact .last i _ _ _ _ hd hc h1
    · right
      intro b y
      have hrep : List.replicate i one =
          List.replicate P.length one ++ List.replicate (i - P.length) one := by
        rw [← List.replicate_add, Nat.add_sub_cancel' (by omega)]
      have hsplit : x = List.replicate P.length one ++ω x.drop P.length := by
        conv_lhs => rw [← ωSequence.append_take_drop P.length x]
        congr 1
        have := congrArg (List.take P.length) (hones.trans hrep)
        rw [ωSequence.take_take, Nat.min_eq_right (by omega), List.take_left' (by simp)] at this
        exact this
      rw [hsplit]
      exact Acc.cons (v := []) (.badIndex b) (acc_free (hf _) y)

omit [DecidableEq A] in
/-- The transducer relates every input to some output. -/
private theorem exists_acc_init (x : ωSequence A) :
    ∃ y, Acc (Edge letters one e P) St.Final .init x y := by
  classical
  by_cases hx : Finitely one x
  · obtain ⟨v, x', hs, hf⟩ := hx.exists_skips
    refine ⟨(ωSequence.const true).map e, Acc.cons (u := []) (v := []) .startSkip
      (hs.acc (b := true) ?_)⟩
    rcases hf.names_or_acc (letters := letters) (e := e) (P := P) with ⟨s, -, -, hn⟩ | ha
    · rcases hn.acc hf (letters := letters) (e := e) true (ωSequence.const true) with ⟨r, hr⟩ | ha
      · have := congrArg (fun z : ωSequence Bool => z (words letters true s).length) hr
        simp at this
      · exact ha
    · exact ha _ _
  · exact ⟨_, Acc.cons (u := []) (v := []) .startCopy (acc_copy hx)⟩

/-- If `letters` lists all letters of the domino alphabet and `P` has no solution, the transducer
relates every input to its own bit sequence. -/
private theorem acc_init_bits (hl : ∀ a, a ∈ letters) (hP : ¬ Post.PCP P) (x : ωSequence A) :
    Acc (Edge letters one e P) St.Final .init x ((bits one x).map e) := by
  by_cases hx : Finitely one x
  · obtain ⟨v, x', hs, hf⟩ := hx.exists_skips
    suffices h : ∃ b, Acc (Edge letters one e P) St.Final (.side b) x' ((bits one x).map e) by
      obtain ⟨b, hb⟩ := h
      exact Acc.cons (u := []) (v := []) .startSkip (hs.acc hb)
    rcases hf.names_or_acc (letters := letters) (e := e) (P := P) with ⟨s, hne, hsP, hn⟩ | ha
    · rcases hn.acc hf (letters := letters) (e := e) true (bits one x) with ⟨r, hr⟩ | ha
      · rcases hn.acc hf (letters := letters) (e := e) false (bits one x) with ⟨r', hr'⟩ | ha
        · refine (hP ⟨s, hne, hsP, hot_injective hl (mark_inj (x := r) (y := r') ?_)⟩).elim
          rw [← words_true, ← words_false, ← hr, ← hr']
        · exact ⟨_, ha⟩
      · exact ⟨_, ha⟩
    · exact ⟨true, ha _ _⟩
  · exact Acc.cons (u := []) (v := []) .startCopy (acc_copy hx)

omit [DecidableEq A] in
/-- If the two output letters for the bits are different, the input alphabet has a letter other
than `one` and `P` has a solution, then no partial function that uniformizes the relation of the
transducer is continuous. -/
private theorem not_continuous_of_pcp (hinj : Function.Injective e) {zero : A} (hz : zero ≠ one)
    (hP : Post.PCP P) {d : Set (ωSequence A)} {f : d → ωSequence B}
    (hf : Uniformizes f (Acc (Edge letters one e P) St.Final .init)) : ¬ Continuous f := by
  classical
  intro hcont
  obtain ⟨s, hne, hsP, hsol⟩ := hP
  have hd : ∀ x, x ∈ d := fun x => by
    rw [hf.1]
    exact exists_acc_init x
  obtain ⟨V, hV⟩ := exists_skips hz (hot letters (Post.top s))
  obtain ⟨W, hW⟩ := exists_names hz hne hsP
  have hwords : ∀ b, words letters b s = mark (hot letters (Post.top s)) := by
    intro b
    cases b
    · rw [words_false, hsol]
    · exact words_true _ _
  -- the limit point has infinitely many ones
  let p : ωSequence A := V ++ω (W ++ω ωSequence.const one)
  have hp : ¬ Finitely one p := by
    intro h
    obtain ⟨N, hN⟩ := finitely_of_append (finitely_of_append h)
    exact hN N le_rfl rfl
  have hfp : f ⟨p, hd p⟩ = (bits one p).map e := by
    obtain ⟨u, v, q, x', y', he, hx, hy, ha⟩ := (hf.2 ⟨p, hd p⟩).cases
    cases he with
    | startCopy =>
      have hx' : p = x' := hx
      rw [hy, hx']
      exact (of_acc_copy ha).1
    | startSkip =>
      refine (hp ?_).elim
      have hx' : p = x' := hx
      rw [hx']
      exact finitely_of_acc_skip ha
  -- near it, a point with finitely many ones
  obtain ⟨k, hk⟩ := (ωSequence.continuousAt_subtype_iff_prefix f ⟨p, hd p⟩).mp hcont.continuousAt
    ((mark (hot letters (Post.top s))).length + 1)
  let x : ωSequence A := V ++ω (W ++ω (List.replicate k one ++ω ωSequence.const zero))
  have hxp : x ∈ p.cylinder k := by
    rw [ωSequence.cylinder_def]
    intro n hn
    have hsplit : ∀ z : ωSequence A, (V ++ω (W ++ω z)) n = ((V ++ W) ++ω z) n := fun z => by
      rw [ωSequence.append_append_ωSequence]
    change (V ++ω (W ++ω (List.replicate k one ++ω ωSequence.const zero))) n =
      (V ++ω (W ++ω ωSequence.const one)) n
    rw [hsplit, hsplit]
    by_cases hlt : n < (V ++ W).length
    · rw [ωSequence.get_append_left _ _ _ hlt, ωSequence.get_append_left _ _ _ hlt]
    · rw [ωSequence.get_append_right' (xl := V ++ W) (by omega),
        ωSequence.get_append_right' (xl := V ++ W) (by omega),
        ωSequence.get_append_left _ _ _ (by rw [List.length_replicate]; omega)]
      simp
  have hnear := hk ⟨x, hd x⟩ hxp
  have hxfin : Finitely one x := Finitely.append (Finitely.append (Finitely.append
    ⟨0, fun n _ => hz⟩))
  obtain ⟨u, v, q, x', y', he, hx, hy, ha⟩ := (hf.2 ⟨x, hd x⟩).cases
  cases he with
  | startCopy =>
    refine (of_acc_copy ha).2 ?_
    have hx' : x = x' := hx
    rwa [← hx']
  | startSkip =>
    obtain rfl : x = x' := hx
    obtain ⟨b, hb⟩ := (hV _).of_acc ha
    obtain ⟨r, hr⟩ := (hV (W ++ω ωSequence.const one)).bits_eq
    -- the output starts with the code of the word of `s`
    have hstart : y' = (words letters b s ++ [false]).map e ++ω
        y'.drop ((mark (hot letters (Post.top s))).length + 1) := by
      rw [hwords b]
      conv_lhs => rw [← ωSequence.append_take_drop
        ((mark (hot letters (Post.top s))).length + 1) y']
      congr 1
      have hval : f ⟨x, hd x⟩ = y' := hy
      rw [hval, hfp, ωSequence.cylinder_def] at hnear
      refine List.ext_getElem (by simp) fun n hn _ => ?_
      rw [ωSequence.take_get]
      have hn' : n < (mark (hot letters (Post.top s))).length + 1 := by simpa using hn
      rw [hnear n hn', ωSequence.get_map, show bits one p = _ from hr, List.getElem_map]
      congr 1
      rw [← ωSequence.singleton_append_ωSequence, ← ωSequence.append_append_ωSequence,
        ωSequence.get_append_left _ _ _ (by simpa using hn')]
    rw [hstart] at hb
    exact (hW _).not_acc hinj b _ hb

/-! ### The table of the transducer is computable -/

/-- The edges that do not depend on the dominoes, for a list `zeros` of the letters other than
`one`. -/
private def fixedEdges (zeros : List A) (one : A) (e : Bool → B) :
    List (ℕ × (List A × List B) × ℕ) :=
  [(St.init.num, ([], []), (St.copy false).num), (St.init.num, ([], []), St.skip.num)] ++
  ([true, false].flatMap fun s => ((St.copy s).num, ([one], [e true]), (St.copy true).num) ::
    zeros.map fun c => ((St.copy s).num, ([c], [e false]), (St.copy false).num)) ++
  ((one :: zeros).flatMap fun c => (St.skip.num, ([one, c], []), St.skip.num) ::
    [true, false].map fun t => (St.free.num, ([c], [e t]), St.free.num)) ++
  zeros.flatMap fun c => [true, false].flatMap fun b =>
    [(St.skip.num, ([c], []), (St.side b).num), (St.free.num, ([c], [e b]), St.done.num),
      (St.done.num, ([c], [e b]), St.done.num)]

/-- The edges for one domino with index `i` and code `w` of its top or bottom word, whose index
ends with the letter `c`. -/
private def dominoEdges (zeros : List A) (one : A) (e : Bool → B) (b : Bool) (i : ℕ) (w : List Bool)
    (c : A) : List (ℕ × (List A × List B) × ℕ) :=
  ((St.side b).num, (List.replicate i one ++ [c, one], w.map e), (St.side b).num) ::
    ((zeros.map fun c' =>
      ((St.side b).num, (List.replicate i one ++ [c, c'], (w ++ [true]).map e), St.free.num)) ++
    (List.range w.length).map fun j => ((St.side b).num,
      (List.replicate i one ++ [c], (w.take j ++ [!w.getD j false]).map e), St.free.num))

/-- The edges that leave the state `side b`. -/
private def sideEdges (letters : List α) (zeros : List A) (one : A) (e : Bool → B) (b : Bool)
    (P : List (Domino α)) : List (ℕ × (List A × List B) × ℕ) :=
  ((St.side b).num, (List.replicate P.length one, []), St.free.num) ::
    (List.range P.length).flatMap fun i =>
      zeros.flatMap (dominoEdges zeros one e b i (word letters b (P.getD i ([], []))))

/-- The transducer of the list `P` of dominoes. -/
private def table (letters : List α) (zeros : List A) (one : A) (e : Bool → B)
    (P : List (Domino α)) : BuchiTransducer A B :=
  ⟨St.init.num, [(St.copy true).num, St.done.num], fixedEdges zeros one e ++
    (sideEdges letters zeros one e true P ++ sideEdges letters zeros one e false P)⟩

omit [DecidableEq A] in
private theorem mem_table_edges {zeros : List A} (hz : ∀ c, c ∈ zeros ↔ c ≠ one) (n : ℕ)
    (l : List A × List B) (m : ℕ) : (n, l, m) ∈ (table letters zeros one e P).edges ↔
      ∃ p q, St.num p = n ∧ St.num q = m ∧ Edge letters one e P p l q := by
  have hside : ∀ b, (n, l, m) ∈ sideEdges letters zeros one e b P →
      ∃ p q, St.num p = n ∧ St.num q = m ∧ Edge letters one e P p l q := by
    intro b h
    simp only [sideEdges, dominoEdges, List.mem_cons, List.mem_flatMap, List.mem_append,
      List.mem_map, List.mem_range, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, hi, c, hc, ⟨rfl, rfl, rfl⟩ | ⟨c', hc', rfl, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, rfl, rfl, .badIndex b⟩
    all_goals
      have hd : P[i]? = some (P.getD i ([], [])) := by
        rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]
    · exact ⟨_, _, rfl, rfl, .domino b i _ c hd ((hz c).mp hc)⟩
    · exact ⟨_, _, rfl, rfl, .tooLong b i _ c c' hd ((hz c).mp hc) ((hz c').mp hc')⟩
    · exact ⟨_, _, rfl, rfl, .mismatch b i _ c j hd ((hz c).mp hc) hj⟩
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · simp only [fixedEdges, List.mem_cons, List.mem_flatMap, List.mem_append, List.mem_map,
        Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
        ⟨s, -, ⟨rfl, rfl, rfl⟩ | ⟨c, hc, rfl, rfl, rfl⟩⟩) |
        ⟨c, -, ⟨rfl, rfl, rfl⟩ | ⟨t, -, rfl, rfl, rfl⟩⟩) |
        ⟨c, hc, b, -, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨_, _, rfl, rfl, .startCopy⟩
      · exact ⟨_, _, rfl, rfl, .startSkip⟩
      · exact ⟨_, _, rfl, rfl, .copyOne s⟩
      · exact ⟨_, _, rfl, rfl, .copyZero s c ((hz c).mp hc)⟩
      · exact ⟨_, _, rfl, rfl, .skipBit c⟩
      · exact ⟨_, _, rfl, rfl, .freeLetter c t⟩
      · exact ⟨_, _, rfl, rfl, .skipEnd b c ((hz c).mp hc)⟩
      · exact ⟨_, _, rfl, rfl, .lastOne c b ((hz c).mp hc)⟩
      · exact ⟨_, _, rfl, rfl, .zeros c b ((hz c).mp hc)⟩
    · rcases List.mem_append.mp h with h | h
      · exact hside _ h
      · exact hside _ h
  · rintro ⟨p, q, rfl, rfl, h⟩
    have hbool : ∀ b : Bool, b ∈ [true, false] := by decide
    have hall : ∀ c, c ∈ one :: zeros := fun c => by
      by_cases hc : c = one
      · exact hc ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((hz c).mpr hc)
    have hside' : ∀ b l q, (St.num (.side b), l, q) ∈ sideEdges letters zeros one e b P →
        (St.num (.side b), l, q) ∈ (table letters zeros one e P).edges := by
      intro b l q h
      refine List.mem_append_right _ (List.mem_append.mpr ?_)
      cases b
      · exact Or.inr h
      · exact Or.inl h
    have hdom : ∀ b i d c l q, P[i]? = some d → c ≠ one →
        (St.num (.side b), l, q) ∈ dominoEdges zeros one e b i (word letters b d) c →
        (St.num (.side b), l, q) ∈ (table letters zeros one e P).edges := by
      intro b i d c l q hd hc h
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hd
      refine hside' b l q (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr ⟨c, (hz c).mpr hc, ?_⟩⟩))
      rwa [List.getD_eq_getElem _ _ hi]
    have hfixed : ∀ x, x ∈ fixedEdges zeros one e → x ∈ (table letters zeros one e P).edges :=
      fun x hx => List.mem_append_left _ hx
    cases h with
    | startCopy => exact hfixed _ (by simp [fixedEdges])
    | startSkip => exact hfixed _ (by simp [fixedEdges])
    | copyOne s =>
      refine hfixed _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      exact List.mem_flatMap.mpr ⟨s, hbool s, List.mem_cons_self⟩
    | copyZero s c hc =>
      refine hfixed _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      exact List.mem_flatMap.mpr ⟨s, hbool s, List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨c, (hz c).mpr hc, rfl⟩)⟩
    | skipBit c =>
      refine hfixed _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_flatMap.mpr ⟨c, hall c, List.mem_cons_self⟩
    | freeLetter c t =>
      refine hfixed _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_flatMap.mpr ⟨c, hall c, List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨t, hbool t, rfl⟩)⟩
    | skipEnd b c hc =>
      refine hfixed _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, (hz c).mpr hc, ?_⟩))
      exact List.mem_flatMap.mpr ⟨b, hbool b, by simp⟩
    | lastOne c b hc =>
      refine hfixed _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, (hz c).mpr hc, ?_⟩))
      exact List.mem_flatMap.mpr ⟨b, hbool b, by simp⟩
    | zeros c b hc =>
      refine hfixed _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, (hz c).mpr hc, ?_⟩))
      exact List.mem_flatMap.mpr ⟨b, hbool b, by simp⟩
    | badIndex b => exact hside' b _ _ List.mem_cons_self
    | domino b i d c hd hc => exact hdom b i d c _ _ hd hc List.mem_cons_self
    | tooLong b i d c c' hd hc hc' =>
      exact hdom b i d c _ _ hd hc (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨c', (hz c').mpr hc', rfl⟩)))
    | mismatch b i d c j hd hc hj =>
      exact hdom b i d c _ _ hd hc (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))

omit [DecidableEq A] in
private theorem realizes_table_iff {zeros : List A} (hz : ∀ c, c ∈ zeros ↔ c ≠ one)
    {x : ωSequence A} {y : ωSequence B} : (table letters zeros one e P).Realizes x y ↔
      Acc (Edge letters one e P) St.Final .init x y := by
  refine realizes_iff_acc St.num_injective rfl (fun p => ?_) (mem_table_edges hz)
  change St.num p ∈ [St.num (.copy true), St.num .done] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, St.num_injective.eq_iff, St.Final]

section Primrec

variable [Finite α] [Primcodable α] [Primcodable A] [Primcodable B]

private theorem primrec_map (e : Bool → B) : Primrec fun w : List Bool => w.map e :=
  Primrec.list_map .id ((Primrec.dom_finite e).comp .snd).to₂

omit [DecidableEq A] in
private theorem primrec_replicate (one : A) : Primrec fun n => List.replicate n one :=
  (Primrec.list_map Primrec.list_range (Primrec.const one).to₂).of_eq fun n => by simp

private theorem primrec_word (letters : List α) (b : Bool) : Primrec (word letters b) := by
  have hmark : Primrec mark :=
    Primrec.list_flatMap .id ((Primrec.dom_finite fun b => [true, b]).comp .snd).to₂
  have hhot : Primrec (hot letters) :=
    Primrec.list_flatMap .id ((Primrec.dom_finite fun a : α =>
      letters.map fun b => decide (b = a)).comp .snd).to₂
  cases b
  · exact hmark.comp (hhot.comp .snd)
  · exact hmark.comp (hhot.comp .fst)

omit [DecidableEq A] in
private theorem primrec_dominoEdges (zeros : List A) (one : A) (e : Bool → B) (b : Bool) :
    Primrec fun t : (ℕ × List Bool) × A => dominoEdges zeros one e b t.1.1 t.1.2 t.2 := by
  have hi : Primrec fun t : (ℕ × List Bool) × A => List.replicate t.1.1 one :=
    (primrec_replicate one).comp (Primrec.fst.comp .fst)
  have hw : Primrec fun t : (ℕ × List Bool) × A => t.1.2 := Primrec.snd.comp .fst
  have hlong : Primrec₂ fun (t : (ℕ × List Bool) × A) (c' : A) => ((St.side b).num,
      (List.replicate t.1.1 one ++ [t.2, c'], (t.1.2 ++ [true]).map e), St.free.num) :=
    .to₂ (.pair (.const _) (.pair (.pair
      (Primrec.list_append.comp (hi.comp .fst) (Primrec.list_cons.comp (Primrec.snd.comp .fst)
        (Primrec.list_cons.comp .snd (.const []))))
      ((primrec_map e).comp (Primrec.list_append.comp (hw.comp .fst) (.const [true]))))
      (.const _)))
  have hbad : Primrec₂ fun (t : (ℕ × List Bool) × A) (j : ℕ) => ((St.side b).num,
      (List.replicate t.1.1 one ++ [t.2], (t.1.2.take j ++ [!t.1.2.getD j false]).map e),
        St.free.num) :=
    .to₂ (.pair (.const _) (.pair (.pair
      (Primrec.list_append.comp (hi.comp .fst)
        (Primrec.list_cons.comp (Primrec.snd.comp .fst) (.const [])))
      ((primrec_map e).comp (Primrec.list_append.comp
        (Primrec.list_take.comp .snd (hw.comp .fst))
        (Primrec.list_cons.comp (Primrec.not.comp
          ((Primrec.list_getD false).comp (hw.comp .fst) .snd)) (.const [])))))
      (.const _)))
  exact Primrec.list_cons.comp (.pair (.const _) (.pair (.pair
      (Primrec.list_append.comp hi (Primrec.list_cons.comp .snd (.const [one])))
      ((primrec_map e).comp hw)) (.const _)))
    (Primrec.list_append.comp (Primrec.list_map (.const zeros) hlong)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hw)) hbad))

omit [DecidableEq A] in
private theorem primrec_sideEdges (letters : List α) (zeros : List A) (one : A) (e : Bool → B)
    (b : Bool) : Primrec (sideEdges letters zeros one e b) := by
  have hedges : Primrec₂ fun (t : List (Domino α) × ℕ) (c : A) =>
      dominoEdges zeros one e b t.2 (word letters b (t.1.getD t.2 ([], []))) c :=
    (primrec_dominoEdges zeros one e b).comp (.pair (.pair (Primrec.snd.comp .fst)
      ((primrec_word letters b).comp ((Primrec.list_getD ([], [])).comp
        (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)))) .snd)
  have hindex : Primrec₂ fun (P : List (Domino α)) (i : ℕ) =>
      zeros.flatMap (dominoEdges zeros one e b i (word letters b (P.getD i ([], [])))) :=
    Primrec.list_flatMap (.const zeros) hedges
  exact Primrec.list_cons.comp (.pair (.const _) (.pair (.pair
    ((primrec_replicate one).comp Primrec.list_length) (.const _)) (.const _)))
    (Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) hindex)

omit [DecidableEq A] in
private theorem primrec_table (letters : List α) (zeros : List A) (one : A) (e : Bool → B) :
    Primrec (table letters zeros one e) := by
  have h : Primrec fun P : List (Domino α) => ((St.init.num,
      [(St.copy true).num, St.done.num], fixedEdges zeros one e ++
        (sideEdges letters zeros one e true P ++ sideEdges letters zeros one e false P)) :
      ℕ × List ℕ × List (ℕ × (List A × List B) × ℕ)) :=
    .pair (.const _) (.pair (.const _) (Primrec.list_append.comp (.const _)
      (Primrec.list_append.comp (primrec_sideEdges ..) (primrec_sideEdges ..))))
  exact (Primrec.of_equiv_symm (e := _)).comp h

end Primrec

end Reduction

/-! ### Undecidability -/

section Undecidability

/-- **Undecidability for fixed alphabets.** Let `A` be a finite input alphabet and `B` an output
alphabet, each with at least two letters and coded by natural numbers. Let `C` be a class of partial
functions from `A^ω` to `B^ω` that contains every letter-to-letter sequential function and only
continuous ones. Suppose that, for every Büchi transducer `t` whose relation has domain `A^ω`, the
property `D` holds for `t` if and only if the relation of `t` has a uniformizer in `C`. Then no
multi-stack Turing machine decides `D`. What `D` says about the other transducers is not
constrained. The proof is a reduction from the Post correspondence problem, derived here. -/
public theorem not_tm2Decidable_of_iff_uniformizableIn {A B : Type*} [Primcodable A]
    [Primcodable B] [Finite A] [Nontrivial A] [Nontrivial B]
    {C : ∀ d : Set (ωSequence A), (d → ωSequence B) → Prop}
    (hsuff : ∀ d f, IsOmegaLetterToLetter f → C d f) (hnec : ∀ d f, C d f → Continuous f)
    {D : BuchiTransducer A B → Prop}
    (hD : ∀ t, t.domain = Set.univ → (D t ↔ UniformizableIn C t.Realizes)) :
    ¬ TM2Decidable D := by
  classical
  intro hdec
  obtain ⟨α, _, _, hα⟩ := exists_not_tm2Decidable_pcp
  obtain ⟨zero, one, hz⟩ := exists_pair_ne A
  obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne B
  have := Fintype.ofFinite A
  let e : Bool → B := fun b => if b then b₁ else b₀
  have he : Function.Injective e := by
    intro b c hbc
    cases b <;> cases c <;> first | rfl | exact (hb hbc).elim | exact (hb hbc.symm).elim
  let zeros : List A := (Finset.univ.filter (· ≠ one)).toList
  have hzeros : ∀ c, c ∈ zeros ↔ c ≠ one := fun c => by simp [zeros]
  let letters : List α := Finset.univ.toList
  have hletters : ∀ a, a ∈ letters := fun a => by simp [letters]
  have hdom : ∀ P, (table letters zeros one e P).domain = Set.univ := fun P =>
    Set.eq_univ_of_forall fun x =>
      (exists_acc_init x).imp fun _ hy => (realizes_table_iff hzeros).mpr hy
  have hiff : ∀ P, Post.PCP P ↔ ¬ D (table letters zeros one e P) := by
    intro P
    constructor
    · intro hP hDP
      obtain ⟨d, f, hf, hC⟩ := (hD _ (hdom P)).mp hDP
      have hrel : (table letters zeros one e P).Realizes =
          Acc (Edge letters one e P) St.Final .init :=
        funext₂ fun _ _ => propext (realizes_table_iff hzeros)
      rw [hrel] at hf
      exact not_continuous_of_pcp he hz hP hf (hnec d f hC)
    · intro hnD
      by_contra hP
      refine hnD ((hD _ (hdom P)).mpr ⟨Set.univ, fun x => (bits one x.val).map e,
        ⟨(hdom P).symm, fun x => (realizes_table_iff hzeros).mpr
          (acc_init_bits (e := e) hletters hP x.val)⟩, hsuff _ _
        ⟨Unit, inferInstance, ⟨fun _ a => ((), e (decide (a = one))), ()⟩, fun _ _ => rfl⟩⟩)
  exact hα (tm2Decidable_of_manyOneReducible
    ⟨table letters zeros one e, (primrec_table letters zeros one e).to_comp, hiff⟩ hdec.not)

/-- **Numbered table of a transducer.** For a Büchi transducer with input alphabet `Fin m` and
output alphabet `Fin k`, replace every letter in its table by its number. States are numbers
already. -/
@[expose] public def numbered {m k : ℕ} (t : BuchiTransducer (Fin m) (Fin k)) :
    BuchiTransducer ℕ ℕ :=
  ⟨t.initial, t.finalStates,
    t.edges.map fun e => (e.1, (e.2.1.1.map Fin.val, e.2.1.2.map Fin.val), e.2.2)⟩

/-- For given sizes `m` and `k` of the two alphabets, the numbered table determines the table. -/
public theorem numbered_injective (m k : ℕ) :
    Function.Injective (numbered : BuchiTransducer (Fin m) (Fin k) → BuchiTransducer ℕ ℕ) := by
  rintro ⟨i, F, E⟩ ⟨i', F', E'⟩ h
  obtain ⟨rfl, rfl, hE⟩ := BuchiTable.mk.inj h
  refine congrArg _ (List.map_injective_iff.mpr ?_ hE)
  rintro ⟨p, ⟨u, v⟩, q⟩ ⟨p', ⟨u', v'⟩, q'⟩ he
  simpa [(List.map_injective_iff.mpr Fin.val_injective).eq_iff] using he

private theorem primrec_numbered (m k : ℕ) :
    Primrec (numbered : BuchiTransducer (Fin m) (Fin k) → BuchiTransducer ℕ ℕ) := by
  have hval : ∀ n, Primrec fun w : List (Fin n) => w.map Fin.val := fun n =>
    Primrec.list_map .id (Primrec.fin_val.comp .snd).to₂
  have hparts : Primrec fun t : BuchiTransducer (Fin m) (Fin k) =>
      (t.initial, t.finalStates, t.edges) := Primrec.of_equiv (e := _)
  have hedge : Primrec₂ fun (_ : BuchiTransducer (Fin m) (Fin k))
      (e : ℕ × (List (Fin m) × List (Fin k)) × ℕ) =>
      (e.1, (e.2.1.1.map Fin.val, e.2.1.2.map Fin.val), e.2.2) :=
    .to₂ (.pair (Primrec.fst.comp .snd) (.pair
      (.pair ((hval m).comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp .snd))))
        ((hval k).comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp .snd)))))
      (Primrec.snd.comp (Primrec.snd.comp .snd))))
  exact (Primrec.of_equiv_symm (e := _)).comp (.pair (Primrec.fst.comp hparts)
    (.pair (Primrec.fst.comp (Primrec.snd.comp hparts))
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp hparts)) hedge)))

/-- **Undecidability of uniformization in a class of functions.** Let `C` be a class of partial
functions on infinite words, given for all pairs of finite alphabets `Fin m` and `Fin k`. A Büchi
transducer with input alphabet `Fin m` and output alphabet `Fin k` is coded by the numbers `m` and
`k` and its numbered table. Uniformization in `C` is undecidable, even for relations with total
domain, if no multi-stack Turing machine decides a property `D` of codes that holds for the code of
a transducer whose relation has domain `(Fin m)^ω` if and only if this relation has a uniformizer
in `C`. What `D` says about other codes is not constrained. In particular, no machine then decides
from the code of an arbitrary transducer whether its relation has a uniformizer in `C`. -/
@[expose] public def UniformizationUndecidable
    (C : ∀ (m k : ℕ) (d : Set (ωSequence (Fin m))), (d → ωSequence (Fin k)) → Prop) : Prop :=
  ∀ D : ℕ × ℕ × BuchiTransducer ℕ ℕ → Prop,
    (∀ (m k : ℕ) (t : BuchiTransducer (Fin m) (Fin k)), t.domain = Set.univ →
      (D (m, k, t.numbered) ↔ UniformizableIn (C m k) t.Realizes)) →
    ¬ TM2Decidable D

/-- Uniformization is undecidable, even for relations with total domain, in every class of partial
functions that contains, for all pairs of finite alphabets, the letter-to-letter sequential
functions and only continuous functions. -/
public theorem uniformizationUndecidable_of_between
    {C : ∀ (m k : ℕ) (d : Set (ωSequence (Fin m))), (d → ωSequence (Fin k)) → Prop}
    (hsuff : ∀ m k d f, IsOmegaLetterToLetter f → C m k d f)
    (hnec : ∀ m k d f, C m k d f → Continuous f) : UniformizationUndecidable C := by
  intro D hD hdec
  refine not_tm2Decidable_of_iff_uniformizableIn (hsuff 2 2) (hnec 2 2) (hD 2 2)
    (tm2Decidable_of_manyOneReducible ⟨fun t => (2, 2, t.numbered), ?_, fun _ => Iff.rfl⟩ hdec)
  exact (Primrec.pair (.const 2) (.pair (.const 2) (primrec_numbered 2 2))).to_comp

/-- **Uniformizing infinitary rational relations by computable functions is undecidable.** No
multi-stack Turing machine decides, given a Büchi transducer with finite input alphabet `Σ` and
finite output alphabet `Γ`, whether its infinitary rational relation `R ⊆ Σ^ω × Γ^ω` is uniformized
by some

1. computable function,
2. continuous function,
3. sequential function,
4. letter-to-letter sequential function,

that is, whether such a partial function `f` has the domain of `R` and satisfies `(x, f x) ∈ R` for
every `x` in it. Each of the four problems stays undecidable for relations with total domain `Σ^ω`:
no machine answers correctly for all transducers with such a relation, whatever it answers for the
others. The alphabets are `Fin m` and `Fin k`, and a transducer is given by `m`, `k` and its table
with each letter replaced by its number.

A computable function is one computed by a deterministic machine with a one-way read-only input
tape, a two-way work tape and a one-way write-only output tape that visits every input cell.
Continuity refers to the prefix topology on infinite words.

Source: E. Filiot and S. Winter, "Synthesizing Computable Functions from Rational Specifications
Over Infinite Words", *International Journal of Foundations of Computer Science* 35(01n02), 2024,
179–214, <https://arxiv.org/abs/2103.05674v4>, Propositions 5 and 31 (not read; unverified), where
the relations are given by nondeterministic parity transducers. The proof is derived here. -/
public theorem not_tm2Decidable_uniformizable :
    UniformizationUndecidable (fun _ _ _ f => IsOmegaComputable f) ∧
    UniformizationUndecidable (fun _ _ _ f => Continuous f) ∧
    UniformizationUndecidable (fun _ _ _ f => IsOmegaSequential f) ∧
    UniformizationUndecidable (fun _ _ _ f => IsOmegaLetterToLetter f) :=
  ⟨uniformizationUndecidable_of_between (fun _ _ _ _ hf => hf.isOmegaComputable)
      fun _ _ _ _ hf => hf.continuous,
    uniformizationUndecidable_of_between (fun _ _ _ _ hf => hf.isOmegaSequential.continuous)
      fun _ _ _ _ hf => hf,
    uniformizationUndecidable_of_between (fun _ _ _ _ hf => hf.isOmegaSequential)
      fun _ _ _ _ hf => hf.continuous,
    uniformizationUndecidable_of_between (fun _ _ _ _ hf => hf)
      fun _ _ _ _ hf => hf.isOmegaSequential.continuous⟩

end Undecidability

end Cslib.Automata.BuchiTransducer
