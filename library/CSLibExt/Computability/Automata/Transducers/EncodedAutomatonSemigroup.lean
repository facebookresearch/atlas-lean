/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.AutomatonSemigroup
public import Mathlib.Computability.RE
import CSLibExt.Computability.Decidability.ContextFree
import Mathlib.Data.List.Sublists

/-!
# The uniform word problem for automaton semigroups

The word problem of complete (Mealy) automata, given an encoded table and two nonempty state
words, is primitive recursive (`primrecPred_wordProblem`). With it, this file proves
`automaton_semigroups_and_monoids`, and it holds the definitions that statement uses.
-/

@[expose] public section

namespace Cslib.Automata.AutomatonSemigroupWanted

/-- `none` and the empty word are fixed, defined outputs preserve length, and the output on
every prefix of a defined input is defined and is a prefix of the full output. -/
def IsWordAction {A : Type*} (f : Function.End (Option (List A))) : Prop :=
  f none = none ∧ f (some []) = some [] ∧
    (∀ w v, f (some w) = some v → v.length = w.length) ∧
    (∀ w v u, f (some w) = some v → u <+: w →
      ∃ t, f (some u) = some t ∧ t <+: v)

/-- A row-major encoding of a complete (Mealy) table with `n + 1` states and `m` letters:
every state has a transition on every letter. The entry at `q * m + a` gives the successor and
the output; a missing entry reads as `(0, 0)`, and the successor and output indices are read
modulo `n + 1` and `m`. -/
def decodeTable (n m : ℕ) (entries : List (ℕ × ℕ)) :
    SynchronousAutomaton (Fin (n + 1)) (Fin m) where
  step q a :=
    let s := (entries[q.val * m + a.val]?).getD (0, 0)
    some (Fin.ofNat (n + 1) s.1, ⟨s.2 % m, Nat.mod_lt _ a.pos⟩)

/-- A pair `(n, m)` for `n + 1` states and `m` letters, an encoded complete transition table,
and two nonempty state words, each encoded as a head and a tail. The state words' indices are
read modulo `n + 1`. -/
abbrev WordProblemInput :=
  ℕ × ℕ × List (ℕ × ℕ) × (ℕ × List ℕ) × (ℕ × List ℕ)

/-- Equality of the two nonempty products of state actions in the decoded complete table. -/
def WordProblem (p : WordProblemInput) : Prop :=
  let T := decodeTable p.1 p.2.1 p.2.2.1
  let u := (p.2.2.2.1.1 :: p.2.2.2.1.2).map (Fin.ofNat (p.1 + 1))
  let v := (p.2.2.2.2.1 :: p.2.2.2.2.2).map (Fin.ofNat (p.1 + 1))
  (u.map T.stateAction).prod = (v.map T.stateAction).prod

open Cslib.Language.EncodedCFG (wordsOver mem_wordsOver primrec_wordsOver)

-- The finite types of a decoded machine depend on the input, so the search works with lists of
-- natural numbers throughout. A right fold passes a letter through a product of states, recording
-- their successors. The search looks for a relation on pairs of state lists that contains the
-- input pair and matches each output and successor. Every successor has the original length and
-- uses only canonical indices, so one finite list suffices even for unnormalised inputs.

private def initial (p : WordProblemInput) : List ℕ × List ℕ :=
  (p.2.2.2.1.1 :: p.2.2.2.1.2, p.2.2.2.2.1 :: p.2.2.2.2.2)

-- The accumulator carries the new states of the suffix and the letter it has emitted.
private def advance (p : WordProblemInput) (z : ℕ × List ℕ × ℕ) : List ℕ × ℕ :=
  let i := z.1 % (p.1 + 1) * p.2.1 + z.2.2
  let e := (p.2.2.1[i]?).getD (0, 0)
  (e.1 % (p.1 + 1) :: z.2.1, e.2 % p.2.1)

private def feed (p : WordProblemInput) (u : List ℕ) (a : ℕ) : List ℕ × ℕ :=
  u.foldr (fun q r => advance p (q, r)) ([], a)

private theorem feed_lt (p : WordProblemInput) (u : List ℕ) (a : Fin p.2.1) :
    (feed p u a.val).2 < p.2.1 := by
  cases u with
  | nil => exact a.isLt
  | cons q u => exact Nat.mod_lt _ a.pos

private theorem feed_mem (p : WordProblemInput) (u : List ℕ) (a : ℕ) :
    (feed p u a).1 ∈ wordsOver (List.range (p.1 + 1)) u.length := by
  rw [mem_wordsOver]
  induction u with
  | nil => exact ⟨rfl, by simp [feed]⟩
  | cons q u ih =>
    change (advance p (q, feed p u a)).1.length = _ ∧
      ∀ i ∈ (advance p (q, feed p u a)).1, i ∈ _
    refine ⟨congrArg Nat.succ ih.1, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))
    · exact ih.2 i hi

private def action (p : WordProblemInput) (u : List ℕ) :
    Function.End (Option (List (Fin p.2.1))) :=
  ((u.map (Fin.ofNat (p.1 + 1))).map (decodeTable p.1 p.2.1 p.2.2.1).stateAction).prod

private theorem action_fixed (p : WordProblemInput) (u : List ℕ) :
    action p u none = none ∧ action p u (some []) = some [] := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons q u ih =>
    let f := (decodeTable p.1 p.2.1 p.2.2.1).stateAction (Fin.ofNat (p.1 + 1) q)
    change f (action p u none) = none ∧ f (action p u (some [])) = some []
    rw [ih.1, ih.2]
    exact ⟨rfl, (decodeTable p.1 p.2.1 p.2.2.1).runOut_nil (Fin.ofNat (p.1 + 1) q)⟩

-- A one-letter step of the cascade computes the head of the output and the residual action.
private theorem action_cons (p : WordProblemInput) (u : List ℕ) (a : Fin p.2.1)
    (w : List (Fin p.2.1)) :
    action p u (some (a :: w)) = (action p (feed p u a.val).1 (some w)).map
      (List.cons ⟨(feed p u a.val).2, feed_lt p u a⟩) := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    let T := decodeTable p.1 p.2.1 p.2.2.1
    let b : Fin p.2.1 := ⟨(feed p u a.val).2, feed_lt p u a⟩
    let e := (p.2.2.1[q % (p.1 + 1) * p.2.1 + b.val]?).getD (0, 0)
    have he : Fin.ofNat (p.1 + 1) (e.1 % (p.1 + 1)) = Fin.ofNat (p.1 + 1) e.1 := by
      ext
      simp
    change T.stateAction (Fin.ofNat (p.1 + 1) q) (action p u (some (a :: w))) =
      (T.stateAction (Fin.ofNat (p.1 + 1) (e.1 % (p.1 + 1)))
        (action p (feed p u a.val).1 (some w))).map (List.cons ⟨e.2 % p.2.1, Nat.mod_lt _ a.pos⟩)
    rw [ih, he]
    cases action p (feed p u a.val).1 (some w) with
    | none => rfl
    | some v =>
      change T.runOut (Fin.ofNat (p.1 + 1) q) (b :: v) = _
      rw [T.runOut_cons]
      rfl

private def successor (p : WordProblemInput) (x : List ℕ × List ℕ) (a : ℕ) : List ℕ × List ℕ :=
  ((feed p x.1 a).1, (feed p x.2 a).1)

private def Agree (p : WordProblemInput) (x : List ℕ × List ℕ) : Prop :=
  action p x.1 = action p x.2

private theorem agree_step (p : WordProblemInput) (x : List ℕ × List ℕ) (hx : Agree p x)
    (a : Fin p.2.1) :
    (feed p x.1 a.val).2 = (feed p x.2 a.val).2 ∧ Agree p (successor p x a.val) := by
  have h (w) := congrFun (show action p x.1 = action p x.2 from hx) (some (a :: w))
  simp only [action_cons] at h
  have h₀ := h []
  rw [(action_fixed _ _).2, (action_fixed _ _).2] at h₀
  have he := (List.cons.inj (Option.some.inj h₀)).1
  refine ⟨congrArg Fin.val he, ?_⟩
  unfold Agree
  funext w
  cases w with
  | none => exact (action_fixed _ _).1.trans (action_fixed _ _).1.symm
  | some w =>
    have hw := h w
    rw [he] at hw
    exact (Option.map_inj_right (fun _ _ e => (List.cons.inj e).2)).mp hw

private def Valid (p : WordProblemInput) (R : List (List ℕ × List ℕ)) : Prop :=
  initial p ∈ R ∧ ∀ x ∈ R, ∀ a ∈ List.range p.2.1,
    (feed p x.1 a).2 = (feed p x.2 a).2 ∧ successor p x a ∈ R

private theorem valid_sound (p : WordProblemInput) (R : List (List ℕ × List ℕ)) (h : Valid p R) :
    WordProblem p := by
  suffices ∀ x ∈ R, Agree p x from this _ h.1
  intro x hx
  unfold Agree
  funext w
  cases w with
  | none => exact (action_fixed _ _).1.trans (action_fixed _ _).1.symm
  | some w =>
    induction w generalizing x with
    | nil => exact (action_fixed _ _).2.trans (action_fixed _ _).2.symm
    | cons a w ih =>
      obtain ⟨he, hs⟩ := h.2 x hx a.val (List.mem_range.mpr a.isLt)
      have hb : (⟨(feed p x.1 a.val).2, feed_lt p x.1 a⟩ : Fin p.2.1) =
          ⟨(feed p x.2 a.val).2, feed_lt p x.2 a⟩ := Fin.ext he
      have hw := ih _ hs
      unfold successor at hw
      rw [action_cons, action_cons, hb, hw]

private def candidates (p : WordProblemInput) : List (List ℕ × List ℕ) :=
  initial p :: (wordsOver (List.range (p.1 + 1)) (initial p).1.length).product
    (wordsOver (List.range (p.1 + 1)) (initial p).2.length)

private theorem wordProblem_iff (p : WordProblemInput) :
    WordProblem p ↔ ∃ R ∈ (candidates p).sublists', Valid p R := by
  classical
  refine ⟨fun hp => ?_, fun ⟨R, _, h⟩ => valid_sound p R h⟩
  refine ⟨(candidates p).filter (fun x => decide (Agree p x)),
    List.mem_sublists'.mpr List.filter_sublist, List.mem_filter.mpr
      ⟨List.mem_cons_self, decide_eq_true (show Agree p (initial p) from hp)⟩, ?_⟩
  intro x hx a ha
  obtain ⟨hmem, hx⟩ := List.mem_filter.mp hx
  obtain ⟨he, hs⟩ := agree_step p x (of_decide_eq_true hx) ⟨a, List.mem_range.mp ha⟩
  refine ⟨he, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ ?_, decide_eq_true hs⟩⟩
  have hl : x.1.length = (initial p).1.length ∧ x.2.length = (initial p).2.length := by
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨rfl, rfl⟩
    · obtain ⟨hu, hv⟩ := List.mem_product.mp hmem
      exact ⟨(mem_wordsOver.mp hu).1, (mem_wordsOver.mp hv).1⟩
  rw [← hl.1, ← hl.2]
  exact List.mem_product.mpr ⟨feed_mem p x.1 a, feed_mem p x.2 a⟩

section Computability

open Primrec

private theorem primrec_initial : Primrec initial := by
  have h : Primrec fun p : WordProblemInput => p.2.2.2 := snd.comp (snd.comp snd)
  exact pair (list_cons.comp (fst.comp (fst.comp h)) (snd.comp (fst.comp h)))
    (list_cons.comp (fst.comp (snd.comp h)) (snd.comp (snd.comp h)))

private theorem primrec_advance : Primrec₂ advance := by
  have hn : Primrec fun z : WordProblemInput × ℕ × List ℕ × ℕ => z.1.1 + 1 :=
    succ.comp (fst.comp fst)
  have hm : Primrec fun z : WordProblemInput × ℕ × List ℕ × ℕ => z.1.2.1 :=
    fst.comp (snd.comp fst)
  have hi := nat_add.comp (nat_mul.comp (nat_mod.comp (fst.comp snd) hn) hm)
    (snd.comp (snd.comp snd))
  have he := option_getD.comp
    (list_getElem?.comp (fst.comp (snd.comp (snd.comp fst))) hi) (const (0, 0))
  exact pair (list_cons.comp (nat_mod.comp (fst.comp he) hn) (fst.comp (snd.comp snd)))
    (nat_mod.comp (snd.comp he) hm)

private theorem primrec_feed : Primrec₂ fun p (z : List ℕ × ℕ) => feed p z.1 z.2 :=
  list_foldr (fst.comp snd) (pair (const []) (snd.comp snd))
    (primrec_advance.comp (fst.comp fst) snd).to₂

private theorem primrec_valid : PrimrecRel Valid := by
  have hmem : PrimrecRel fun (R : List (List ℕ × List ℕ)) x => x ∈ R :=
    Primrec.eq.exists_mem_list.of_eq (by simp)
  -- A bounded universal quantifier leaves the other inputs bundled in the second argument.
  have hstep : PrimrecRel fun (a : ℕ)
      (z : (List ℕ × List ℕ) × WordProblemInput × List (List ℕ × List ℕ)) =>
      (feed z.2.1 z.1.1 a).2 = (feed z.2.1 z.1.2 a).2 ∧ successor z.2.1 z.1 a ∈ z.2.2 := by
    have hp : Primrec fun z : ℕ × (List ℕ × List ℕ) × WordProblemInput ×
        List (List ℕ × List ℕ) => z.2.2.1 :=
      fst.comp (snd.comp snd)
    have hu := primrec_feed.comp hp (pair (fst.comp (fst.comp snd)) fst)
    have hv := primrec_feed.comp hp (pair (snd.comp (fst.comp snd)) fst)
    exact (Primrec.eq.comp (snd.comp hu) (snd.comp hv)).and
      (hmem.comp (snd.comp (snd.comp snd)) (pair (fst.comp hu) (fst.comp hv)))
  have hpair : PrimrecRel fun (x : List ℕ × List ℕ)
      (z : WordProblemInput × List (List ℕ × List ℕ)) =>
      ∀ a ∈ List.range z.1.2.1, (feed z.1 x.1 a).2 = (feed z.1 x.2 a).2 ∧
        successor z.1 x a ∈ z.2 :=
    hstep.forall_mem_list.comp (list_range.comp (fst.comp (snd.comp (fst.comp snd)))) Primrec.id
  exact (hmem.comp snd (primrec_initial.comp fst)).and (hpair.forall_mem_list.comp snd Primrec.id)

private theorem primrec_candidates : Primrec candidates := by
  have hA : Primrec fun p : WordProblemInput => List.range (p.1 + 1) :=
    list_range.comp (succ.comp fst)
  have hu := primrec_wordsOver.comp hA (list_length.comp (fst.comp primrec_initial))
  have hv := primrec_wordsOver.comp hA (list_length.comp (snd.comp primrec_initial))
  exact list_cons.comp primrec_initial (list_flatMap hu
    (list_map (hv.comp fst) (pair (snd.comp fst) snd).to₂).to₂)

private theorem primrec_sublists' {α : Type*} [Primcodable α] :
    Primrec (List.sublists' (α := α)) := by
  let step := fun (a : α) (r : List (List α)) => r ++ r.map (List.cons a)
  have h : Primrec fun l : List α => l.foldr step [[]] :=
    list_foldr (h := fun _ z => step z.1 z.2) Primrec.id (const [[]])
      (list_append.comp (snd.comp snd) (list_map (snd.comp snd)
        (list_cons.comp (fst.comp (snd.comp fst)) snd).to₂)).to₂
  apply h.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, List.sublists'_cons]

/-- Equality of the two state products is primitive recursive uniformly in the encoded table
and the two nonempty state words, even for missing entries and out-of-range indices. -/
theorem primrecPred_wordProblem : PrimrecPred WordProblem := by
  have h : PrimrecRel fun R p => Valid p R := primrec_valid.comp snd fst
  exact (h.exists_mem_list.comp (primrec_sublists'.comp primrec_candidates) Primrec.id).of_eq
    (fun p => (wordProblem_iff p).symm)

end Computability

/-- **Automaton semigroups and monoids.** The states of a finite deterministic synchronous
transducer with a nonempty state set act by partial length-preserving, prefix-compatible maps
on words. Their composition closure is the generated semigroup; admitting the empty product
gives the generated monoid. An abstract algebra is an automaton semigroup or monoid precisely
when it has such a presentation. Completeness is equivalent to a presentation by a Mealy
machine, and makes every generated action total. Each state's Mealy action uses `runOut`
from that state, independently of the machine's chosen start state. The alphabet may be empty.
Multiplication composes actions with the right factor acting first. Presentations quantify
semigroups and multiplicative equivalences, including for the monoid variants; when the source
is a monoid, these equivalences also preserve its identity.

There is a uniform algorithm deciding the word problem of complete (Mealy) automata, given an
encoded complete table and two nonempty state words: `ComputablePred WordProblem`.

The finiteness hypotheses on `Q` and `A` are kept because the statement is about finite
transducers; the proof does not need them.

Source: D. D'Angeli, E. Rodaro and J. P. Wächter, "Automaton semigroups and groups: on the
undecidability of problems related to freeness and finiteness", §2 and Remark 2.1,
arXiv:1712.07408v3, https://doi.org/10.1007/s11856-020-1972-5 (not read; unverified).
See also P. Gillibert, "The finiteness problem for automaton semigroups is undecidable",
introduction and §2, arXiv:1304.2295v2,
https://doi.org/10.1142/S0218196714500015 (not read; unverified). -/
@[nolint unusedArguments]
public theorem automaton_semigroups_and_monoids
    {Q A : Type*} [Finite Q] [Nonempty Q] [Finite A] (T : SynchronousAutomaton Q A) :
    T.transition.Deterministic ∧
    (∀ δ : SynchronousTransition Q A,
      δ.Deterministic ↔ ∃ U : SynchronousAutomaton Q A, U.transition = δ) ∧
    (∀ f ∈ T.generatedMonoid, IsWordAction f) ∧
    ((T.generatedMonoid : Set (Function.End (Option (List A)))) =
      {1} ∪ (T.generatedSemigroup : Set (Function.End (Option (List A))))) ∧
    (T.transition.Complete ↔
      ∃ M : MealyMachine Q A A, ∀ q a, T.step q a = some (M.step q a)) ∧
    (T.transition.Complete →
      ∀ f ∈ T.generatedMonoid, ∀ w, ∃ v, f (some w) = some v) ∧
    (∀ (M : MealyMachine Q A A), (∀ q a, T.step q a = some (M.step q a)) →
      ∀ q w, T.runOut q w = some (M.runOut q w)) ∧
    (∀ (S : Type*) (_ : Semigroup S) (withIdentity requireComplete : Bool),
      IsAutomatonAlgebra S withIdentity requireComplete ↔
        ∃ (Q' A' : Type) (_ : Finite Q') (_ : Nonempty Q') (_ : Finite A')
          (U : SynchronousAutomaton Q' A'),
          (requireComplete = true → U.transition.Complete) ∧
          (if withIdentity then Nonempty (S ≃* U.generatedMonoid)
            else Nonempty (S ≃* U.generatedSemigroup))) ∧
    ComputablePred WordProblem := by
  refine ⟨T.deterministic, SynchronousAutomaton.deterministic_iff_exists_table,
    ?_, Submonoid.closure_eq_one_union (Set.range T.stateAction),
    T.complete_iff_exists_mealy, fun h _ hf w =>
      Option.ne_none_iff_exists'.mp (T.generatedMonoid_apply_ne_none h hf w),
    T.runOut_eq_some_mealy, fun S _ => isAutomatonAlgebra_iff S,
    primrecPred_wordProblem.computablePred⟩
  intro f hf
  change f ∈ Submonoid.closure (Set.range T.stateAction) at hf
  induction hf using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨q, rfl⟩ := hg
    exact ⟨rfl, T.runOut_nil q, fun _ _ h => T.runOut_length h,
      fun _ _ _ h hu => T.runOut_prefix hu h⟩
  | one =>
    refine ⟨rfl, rfl, fun w v h => ?_, fun w v u h hu => ?_⟩
    · exact congrArg List.length (Option.some.inj h).symm
    · exact ⟨u, rfl, (Option.some.inj h : w = v) ▸ hu⟩
  | mul g k _ _ hg hk =>
    have factor {w v} (h : (g * k) (some w) = some v) :
        ∃ t, k (some w) = some t ∧ g (some t) = some v := by
      change g (k (some w)) = some v at h
      cases hw : k (some w) with
      | none => simp [hw, hg.1] at h
      | some t => exact ⟨t, rfl, hw ▸ h⟩
    refine ⟨(congrArg g hk.1).trans hg.1, (congrArg g hk.2.1).trans hg.2.1,
      fun w v h => ?_, fun w v u h hu => ?_⟩
    · obtain ⟨t, ht, hv⟩ := factor h
      exact (hg.2.2.1 t v hv).trans (hk.2.2.1 w t ht)
    · obtain ⟨t, ht, hv⟩ := factor h
      obtain ⟨s, hs, hst⟩ := hk.2.2.2 w t u ht hu
      change ∃ y, g (k (some u)) = some y ∧ y <+: v
      rw [hs]
      exact hg.2.2.2 t v s hv hst

end Cslib.Automata.AutomatonSemigroupWanted
