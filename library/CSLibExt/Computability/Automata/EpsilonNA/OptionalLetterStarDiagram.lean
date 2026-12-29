/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Computability.RegularExpressions
import Mathlib.Data.List.ReduceOption

/-! # The composed eight-state automaton for short and long blocks -/

@[expose] public section

namespace OptionalLetterStar

/-- **The eight-state union, concatenation and star diagram.**
Read $a$ as false and $b$ as true. The fresh accepting start (zero) silently enters the branch
point (one). The upper branch visits states two through five and consumes $ab$, with a silent
step between the letters. The lower branch visits six and seven and consumes $a$. Both branch
ends accept and can restart silently at one. No edge points back to zero.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.8.1, worked construction on pp. 59–61, final diagram on p. 61. The state
indices here number the fresh start, branch point, long branch, and short branch in order. -/
def diagram : εNFA Bool (Fin 8) where
  start := {0}
  accept := {q | q = 0 ∨ q = 5 ∨ q = 7}
  step q c := {t | ((q = 0 ∨ q = 5 ∨ q = 7) ∧ c = none ∧ t = 1) ∨
    (q = 1 ∧ c = none ∧ (t = 2 ∨ t = 6)) ∨
    (q = 2 ∧ c = some false ∧ t = 3) ∨ (q = 3 ∧ c = none ∧ t = 4) ∨
    (q = 4 ∧ c = some true ∧ t = 5) ∨ (q = 6 ∧ c = some false ∧ t = 7)}

/-- **Concatenation of the chosen single-letter and two-letter blocks.**
A false tag emits $a$ and a true tag emits $ab$. Read a finite list of tags in order and
concatenate their blocks; an empty list emits the empty word. Distinct tags do not refer to
distinct alphabet symbols: both kinds of blocks begin with $a$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.8.1, pp. 59–61, displays the expression and branches for repetitions of
$ab$ or $a$. Here tags explicitly record the branch sequence. -/
def encode : List Bool → List Bool
  | [] => []
  | false::ts => false :: encode ts
  | true::ts => false :: true :: encode ts

private theorem nonB (ts s : List Bool) : encode ts ≠ true::s := by
  cases ts with
  | nil => simp [encode]
  | cons b ts => cases b <;> simp [encode]

/-- **The block choices are uniquely determined by the input word.**
Two finite tag sequences give identical binary words under the $a$ or $ab$ encoding only if
the sequences coincide. Although $a$ is a prefix of $ab$, a following $b$ cannot be the start
of the next block. The claim is about block choices, not general unambiguity of union or star.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.8.1, pp. 59–61, specifies these two blocks in the worked machine. Their
unique decodability is proved here, not asserted by the regular-language closure theorem. -/
theorem encode_injective : Function.Injective encode := by
  intro u
  induction u with
  | nil =>
    rintro (_ | ⟨b,v⟩) h
    · rfl
    · cases b <;> simp [encode] at h
  | cons b u ih =>
    rintro (_ | ⟨c,v⟩) h
    · cases b <;> simp [encode] at h
    · cases b <;> cases c <;> simp only [encode,List.cons.injEq,true_and] at h ⊢
      · exact ih h
      · exact (nonB _ _ h).elim
      · exact (nonB _ _ h.symm).elim
      · exact ih h

private abbrev Blocks (w : List Bool) := ∃ ts, encode ts = w

/-- **Raw label trace of the chosen branches.**
A short block has two silent labels and then $a$. A long block has two silent labels, then $a$,
a silent link, and $b$. The first silent label enters the branch point from the fresh start or
an old branch end; the second chooses short or long. No extra silent exit follows the last
block. The empty tag sequence has the empty trace.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.8.1, final diagram on p. 61. We record in order the silent and consuming
edges shown there, rather than comparing only the words left after erasing the silent edges. -/
def labels : List Bool → List (Option Bool)
  | [] => []
  | false::ts => none :: none :: some false :: labels ts
  | true::ts => none :: none :: some false :: none :: some true :: labels ts

private theorem erase (ts : List Bool) : (labels ts).reduceOption = encode ts := by
  induction ts with
  | nil => rfl
  | cons b ts ih => cases b <;> simp [encode,labels,List.reduceOption_cons_of_none,
      List.reduceOption_cons_of_some,ih]

private def tailOK (q : Fin 8) (cs : List (Option Bool)) : Prop :=
  if q = 1 then ∃ ts, cs = none :: some false :: labels ts ∨
    cs = none :: some false :: none :: some true :: labels ts
  else if q = 2 then ∃ ts, cs = some false :: none :: some true :: labels ts
  else if q = 3 then ∃ ts, cs = none :: some true :: labels ts
  else if q = 4 then ∃ ts, cs = some true :: labels ts
  else if q = 6 then ∃ ts, cs = some false :: labels ts else ∃ ts, cs = labels ts

private theorem sound {q r cs} (h : diagram.IsPath q r cs) :
    r ∈ diagram.accept → tailOK q cs := by
  induction h with
  | nil q => rintro (rfl | rfl | rfl) <;> exact ⟨[],rfl⟩
  | cons t s u c cs he _ ih =>
    intro hu
    have ht := ih hu
    rcases he with ⟨hs,rfl,rfl⟩ | ⟨rfl,rfl,(rfl | rfl)⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · obtain ⟨ts,rfl | rfl⟩ := ht <;> rcases hs with rfl | rfl | rfl <;>
        first | exact ⟨false::ts,rfl⟩ | exact ⟨true::ts,rfl⟩
    · obtain ⟨ts,rfl⟩ := ht; exact ⟨ts,Or.inr rfl⟩
    · obtain ⟨ts,rfl⟩ := ht; exact ⟨ts,Or.inl rfl⟩
    · obtain ⟨ts,rfl⟩ := ht; exact ⟨ts,rfl⟩
    · obtain ⟨ts,rfl⟩ := ht; exact ⟨ts,rfl⟩
    · obtain ⟨ts,rfl⟩ := ht; exact ⟨ts,rfl⟩
    · obtain ⟨ts,rfl⟩ := ht; exact ⟨ts,rfl⟩

private theorem complete (ts : List Bool) (q : Fin 8) (hq : q ∈ diagram.accept) :
    ∃ t ∈ diagram.accept, diagram.IsPath q t (labels ts) := by
  induction ts generalizing q with
  | nil => exact ⟨q,hq,.nil _⟩
  | cons b ts ih =>
    have entry : (1 : Fin 8) ∈ diagram.step q none := Or.inl ⟨hq,rfl,rfl⟩
    cases b with
    | false =>
      obtain ⟨t,ht,hpath⟩ := ih 7 (Or.inr (Or.inr rfl))
      exact ⟨t,ht,.cons 1 _ _ _ _ entry
        (.cons 6 _ _ _ _ (Or.inr (Or.inl ⟨rfl,rfl,Or.inr rfl⟩))
        (.cons 7 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))) hpath))⟩
    | true =>
      have upper : diagram.IsPath 1 5 [none,some false,none,some true] := by
        refine .cons 2 _ _ _ _ (by change _ ∨ _; decide) ?_
        refine .cons 3 _ _ _ _ (by change _ ∨ _; decide) ?_
        refine .cons 4 _ _ _ _ (by change _ ∨ _; decide) ?_
        exact .cons 5 _ _ _ _ (by change _ ∨ _; decide) (.nil _)
      obtain ⟨t,ht,hpath⟩ := ih 5 (Or.inr (Or.inl rfl))
      exact ⟨t,ht,.cons 1 _ _ _ _ entry (diagram.isPath_append.mpr ⟨5,upper,hpath⟩)⟩

/-- **Accepting paths have exactly the displayed raw branch-label sequences.**
From the fresh vertex an optional-label sequence can reach a final vertex if and only if it
is the raw trace of a list of short/long tags. Erasing silent labels then gives precisely the
word encoded by those same tags. This characterizes observable silent steps as well as words.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.8.1, worked automaton on p. 61, explicitly gives the entry, branch,
concatenation and restart edges. The complete trace characterization is verified here. -/
theorem traces_iff (cs : List (Option Bool)) :
    (∃ t ∈ diagram.accept, diagram.IsPath 0 t cs) ↔
      ∃ ts, cs = labels ts ∧ cs.reduceOption = encode ts := by
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨ts,rfl⟩ := sound h ht
    exact ⟨ts,rfl,erase ts⟩
  · rintro ⟨ts,rfl,_⟩; exact complete ts 0 (Or.inl rfl)

private theorem inner (s : List Bool) :
    s ∈ (RegularExpression.char false * RegularExpression.char true +
      RegularExpression.char false).matches' ↔ s = [false,true] ∨ s = [false] := by
  rw [RegularExpression.matches'_add,Language.mem_add,RegularExpression.matches'_mul]
  simp only [RegularExpression.matches'_char, Language.mem_mul]
  constructor
  · rintro (⟨a,ha,b,hb,rfl⟩ | hs)
    · obtain rfl : a = [false] := ha
      obtain rfl : b = [true] := hb
      exact Or.inl rfl
    · exact Or.inr hs
  · rintro (rfl | rfl)
    · exact Or.inl ⟨[false],rfl,[true],rfl,rfl⟩
    · exact Or.inr rfl

private theorem regexBlocks (w : List Bool) : w ∈ (RegularExpression.char false *
    RegularExpression.char true + RegularExpression.char false).star.matches' ↔ Blocks w := by
  rw [RegularExpression.matches'_star,Language.mem_kstar]
  constructor
  · rintro ⟨ss,rfl,hss⟩
    induction ss with
    | nil => exact ⟨[],rfl⟩
    | cons s ss ih =>
      obtain ⟨ts,he⟩ := ih (fun u hu => hss u (List.mem_cons_of_mem _ hu))
      rcases (inner s).mp (hss s List.mem_cons_self) with rfl | rfl
      · exact ⟨true::ts,congrArg (fun l => false::true::l) he⟩
      · exact ⟨false::ts,congrArg (false :: ·) he⟩
  · rintro ⟨ts,rfl⟩
    induction ts with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons b ts ih =>
      obtain ⟨ss,he,hs⟩ := ih
      let z := if b then [false,true] else [false]
      have hz := (inner z).mpr (show z = [false,true] ∨ z = [false] by cases b <;> simp [z])
      refine ⟨z::ss,?_,fun u hu => (List.mem_cons.mp hu).elim (· ▸ hz) (hs u)⟩
      cases b <;> simp [encode,z,he]

/-- **The composed automaton recognizes precisely the starred expression.**
A finite binary word is accepted by the pictured eight-state epsilon-NFA exactly if it is a
concatenation of $a$ and $ab$ blocks, including no blocks. Its native accepted language is
therefore exactly the denotation of $(ab\cup a)^*$. Every accepted word has a unique sequence
of short/long branch choices; this does not follow merely from agreement of accepted languages.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.8.1, pp. 59–61, works from the two single-letter machines through product,
union and star to display the final automaton. We verify that exact diagram and additionally
prove uniqueness of the tag sequence. -/
theorem diagram_correct : diagram.accepts = (RegularExpression.char false *
    RegularExpression.char true + RegularExpression.char false).star.matches' ∧
    ∀ w : List Bool, w ∈ diagram.accepts ↔ ∃! ts, encode ts = w := by
  have h (w : List Bool) : w ∈ diagram.accepts ↔ Blocks w := by
    rw [εNFA.mem_accepts_iff_exists_path]
    constructor
    · rintro ⟨q,t,cs,hq,ht,rfl,hp⟩
      obtain rfl : q = 0 := hq
      obtain ⟨ts,_,he⟩ := (traces_iff _).mp ⟨t,ht,hp⟩
      exact ⟨ts,he.symm⟩
    · rintro ⟨ts,rfl⟩
      obtain ⟨t,ht,hp⟩ := complete ts 0 (Or.inl rfl)
      exact ⟨0,t,labels ts,rfl,ht,erase ts,hp⟩
  refine ⟨Language.ext fun w => (h w).trans (regexBlocks w).symm, fun w => ?_⟩
  rw [h]
  constructor
  · rintro ⟨ts,rfl⟩
    exact ⟨ts,rfl,fun u hu => encode_injective hu⟩
  · exact fun H => H.exists

end OptionalLetterStar
