/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.NA.BuchiEmptiness
public import CSLibExt.Logics.MSOOverWords
public import Mathlib.Computability.Primrec.List

/-!
# Languages of Büchi automata are MSO-definable

For every nondeterministic Büchi automaton (upstream CSLib's `Cslib.Automata.NA.Buchi`) with
states `0, …, k` and start state `0` over a finite alphabet, a sentence of monadic second-order
logic holds in exactly the infinite words that the automaton accepts, and it is computed from the
automaton. The formulas are the library's `Cslib.Logic.MonadicOrder.Formula`, with the atomic
formulas `x = y`, `x < y`, `P a x` and `x ∈ X`, and set variables range over all sets of positions.

* `Cslib.Logic.MonadicOrder.omegaWordModel`: an infinite word as a structure, the positions `ℕ`
  with their order and the letter predicates.
* `Cslib.Logic.MonadicOrder.codeFormula`: a Gödel numbering of the formulas with letter
  predicates. It is injective (`codeFormula_injective`) and extends the numbering of WS1S
  (`codeFormula_eq_codeWS1S`).
* `Cslib.Logic.MonadicOrder.Formula.exSets`: a formula with its free set variables existentially
  quantified.
* `Cslib.Automata.EncodedBuchi`: Büchi automata as data, the number `k` with a list of transitions
  and a list of final states; `Cslib.Automata.EncodedBuchi.toBuchi` is the automaton that such data
  stand for, and every Büchi automaton as above arises so
  (`Cslib.Automata.EncodedBuchi.exists_toBuchi_eq`).
* `Cslib.Automata.EncodedBuchi.runFormula`: the formula saying that the sets `X₀, …, X_k` code a
  run that visits a final state infinitely often.
* `Cslib.Automata.NA.Buchi.language_mso_definable`: the theorem.

## References

* [W. Thomas, *Languages, Automata, and Logic* (proof of Theorem 3.1 and proof of
  Theorem 5.9)][thomas1996languages] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Logic.MonadicOrder

variable {A : Type*}

/-- **Infinite word model.** The structure of an infinite word $w = w_0 w_1 w_2 \cdots$ over an
alphabet $A$: its universe is the set $\mathbb{N}$ of positions with the usual order $<$, and for
each letter $a$ the unary predicate $P_a$ holds at exactly the positions $x$ with $w_x = a$. -/
def omegaWordModel (w : ωSequence A) : Model A where
  Carrier := ℕ
  order := inferInstance
  inhabited := inferInstance
  predicate := fun a => {x | w x = a}

/-- **Gödel numbering of formulas with letter predicates.** Let $A$ be an alphabet whose letters
$a$ have codes $\ulcorner a \urcorner \in \mathbb{N}$, let $\langle \cdot, \cdot \rangle$ be
Mathlib's pairing function `Nat.pair` on $\mathbb{N}$, and number the position variables and the
set variables in scope from $0$. The code $\ulcorner \varphi \urcorner$ of a monadic second-order
formula $\varphi$ over $A$ is defined by recursion:

* $\ulcorner x = y \urcorner = \langle 0, \langle \langle 0, x \rangle, \langle 0, y \rangle
  \rangle \rangle$ and $\ulcorner x < y \urcorner = \langle 1, \langle \langle 0, x \rangle,
  \langle 0, y \rangle \rangle \rangle$ for position variables numbered $x$ and $y$;
* $\ulcorner x \in X \urcorner = \langle 2, \langle \langle 0, x \rangle, s \rangle \rangle$ for a
  set variable $X$ numbered $s$;
* $\ulcorner \bot \urcorner = \langle 3, 0 \rangle$ and $\ulcorner \varphi \to \psi \urcorner =
  \langle 4, \langle \ulcorner \varphi \urcorner, \ulcorner \psi \urcorner \rangle \rangle$;
* $\ulcorner \forall x\, \varphi \urcorner = \langle 5, \ulcorner \varphi \urcorner \rangle$ and
  $\ulcorner \forall X\, \varphi \urcorner = \langle 6, \ulcorner \varphi \urcorner \rangle$;
* $\ulcorner P_a(x) \urcorner = \langle 7, \langle \ulcorner a \urcorner, x \rangle \rangle$. -/
def codeFormula [Encodable A] : {n m : ℕ} → Formula A n m → ℕ
  | _, _, .eq x y => Nat.pair 0 (Nat.pair (Nat.pair 0 x) (Nat.pair 0 y))
  | _, _, .lt x y => Nat.pair 1 (Nat.pair (Nat.pair 0 x) (Nat.pair 0 y))
  | _, _, .mem x s => Nat.pair 2 (Nat.pair (Nat.pair 0 x) s)
  | _, _, .bot => Nat.pair 3 0
  | _, _, .imp φ ψ => Nat.pair 4 (Nat.pair (codeFormula φ) (codeFormula ψ))
  | _, _, .all φ => Nat.pair 5 (codeFormula φ)
  | _, _, .allSet φ => Nat.pair 6 (codeFormula φ)
  | _, _, .pred a x => Nat.pair 7 (Nat.pair (Encodable.encode a) x)

theorem codeFormula_injective [Encodable A] {n m : ℕ} :
    Function.Injective (codeFormula (A := A) (n := n) (m := m)) := by
  intro φ ψ h
  induction φ with
  | imp φ χ hφ hχ =>
    cases ψ <;> simp only [codeFormula, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    exact congrArg₂ Formula.imp (hφ h.2.1) (hχ h.2.2)
  | all φ hφ =>
    cases ψ <;> simp only [codeFormula, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    exact congrArg Formula.all (hφ h.2)
  | allSet φ hφ =>
    cases ψ <;> simp only [codeFormula, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    exact congrArg Formula.allSet (hφ h.2)
  | _ => cases ψ <;> simp_all [codeFormula, Fin.ext_iff]

theorem codeFormula_eq_codeWS1S {n m : ℕ} (φ : Formula Empty n m) :
    codeFormula φ = WS1S.codeWS1S φ.toWS1S := by
  induction φ with
  | pred a _ => exact a.elim
  | imp φ ψ hφ hψ => simp only [codeFormula, Formula.toWS1S, WS1S.codeWS1S, hφ, hψ]
  | all φ hφ | allSet φ hφ => simp only [codeFormula, Formula.toWS1S, WS1S.codeWS1S, hφ]
  | _ => rfl

namespace Formula

/-- **Existential closure over the set variables.** For a monadic second-order formula $\varphi$
whose set variables in scope are $X_0, \dots, X_{m-1}$, this is the formula
$\exists X_{m-1} \cdots \exists X_0\, \varphi$, which has the position variables of $\varphi$ and
no set variable in scope. For $m = 0$ it is $\varphi$. -/
def exSets {n : ℕ} : {m : ℕ} → Formula A n m → Formula A n 0
  | 0, φ => φ
  | _ + 1, φ => exSets φ.exSet

theorem realize_exSets (M : Model A) (mode : SetQuantification) {n : ℕ} : {m : ℕ} →
    (φ : Formula A n m) → (elem : Fin n → M.Carrier) → (sets : Fin 0 → Set M.Carrier) →
    (φ.exSets.realize M mode elem sets ↔
      ∃ X : Fin m → Set M.Carrier, (∀ i, mode.allows (X i)) ∧ φ.realize M mode elem X)
  | 0, φ, elem, sets => by
    rw [exSets]
    exact ⟨fun h => ⟨sets, fun i => i.elim0, h⟩, fun ⟨X, _, h⟩ => Subsingleton.elim X sets ▸ h⟩
  | m + 1, φ, elem, sets => by
    rw [exSets, realize_exSets M mode φ.exSet elem sets]
    constructor
    · rintro ⟨X, hX, h⟩
      obtain ⟨s, hs, h⟩ := (realize_exSet M mode φ elem X).1 h
      exact ⟨Fin.cons s X, Fin.cases hs hX, h⟩
    · rintro ⟨X, hX, h⟩
      refine ⟨Fin.tail X, fun i => hX i.succ, (realize_exSet M mode φ elem _).2 ⟨X 0, hX 0, ?_⟩⟩
      rwa [Fin.cons_self_tail]

end Formula

end Cslib.Logic.MonadicOrder

namespace Cslib.Automata

open Logic.MonadicOrder Logic.MSOOverWordsWanted NA ωAcceptor Filter Function

variable {A : Type*}

/-- **Encoded Büchi automaton.** An encoded Büchi automaton over an alphabet $A$ is a
nondeterministic Büchi automaton given as data: a natural number $k$, a list of transitions
$((i, a), j)$ with $i, j \in \mathbb{N}$ and $a \in A$, and a list of final states in $\mathbb{N}$.
Its states are $0, \dots, k$ and its start state is $0$; entries of the lists that name a number
above $k$ as a state are ignored. -/
structure EncodedBuchi (A : Type*) where
  /-- The last state `k`: the states are `0, …, k`. -/
  last : ℕ
  /-- The transitions `((i, a), j)`: on the letter `a`, state `i` may move to state `j`. -/
  trans : List ((ℕ × A) × ℕ)
  /-- The final states. -/
  accept : List ℕ

namespace EncodedBuchi

/-- **The automaton of an encoded Büchi automaton.** An encoded Büchi automaton over $A$ with
number $k$ denotes the nondeterministic Büchi automaton over $A$ with the states $0, \dots, k$ and
the only start state $0$, which has a transition from $i$ to $j$ reading the letter $a$ exactly
when $((i, a), j)$ is in the list of transitions, and whose final states are the states in the list
of final states. -/
def toBuchi (N : EncodedBuchi A) : Buchi (Fin (N.last + 1)) A where
  Tr i a j := ((i.val, a), j.val) ∈ N.trans
  start := {0}
  accept := {i | i.val ∈ N.accept}

/-- An encoded Büchi automaton is coded as the triple of its last state, its list of transitions
and its list of final states. -/
instance instPrimcodable [Primcodable A] : Primcodable (EncodedBuchi A) :=
  Primcodable.ofEquiv (ℕ × List ((ℕ × A) × ℕ) × List ℕ)
    { toFun N := (N.last, N.trans, N.accept)
      invFun p := ⟨p.1, p.2.1, p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

theorem exists_toBuchi_eq [Finite A] {k : ℕ} (na : Buchi (Fin (k + 1)) A)
    (h : na.start = {0}) : ∃ trans accept, (EncodedBuchi.mk k trans accept).toBuchi = na := by
  obtain ⟨⟨⟨Tr⟩, start⟩, accept⟩ := na
  obtain rfl : start = {0} := h
  let code (t : (Fin (k + 1) × A) × Fin (k + 1)) : (ℕ × A) × ℕ := ((t.1.1, t.1.2), t.2)
  obtain ⟨trans, htrans⟩ := (Set.toFinite (code '' {t | Tr t.1.1 t.1.2 t.2})).exists_finset
  obtain ⟨final, hfinal⟩ := (Set.toFinite (Fin.val '' accept)).exists_finset
  refine ⟨trans.toList, final.toList, ?_⟩
  have hTr (i a j) : ((i.val, a), j.val) ∈ trans.toList ↔ Tr i a j := by
    simp [htrans, code, Fin.val_inj]
  have haccept (i) : i.val ∈ final.toList ↔ i ∈ accept := by
    simp [hfinal, Fin.val_inj]
  simp only [toBuchi, hTr, haccept, Set.ofPred_mem_eq]

/-! ### The run formula -/

section Formulas

variable {n m : ℕ}

/-- Conjunction. -/
private def conj (φ ψ : Formula A n m) : Formula A n m := (φ.imp ψ.neg).neg

/-- Disjunction of the formulas `f b` for `b` in the list `l`. -/
private def disj {β : Type*} (l : List β) (f : β → Formula A n m) : Formula A n m :=
  l.foldr (fun b ψ => (f b).neg.imp ψ) .bot

/-- The position `x` lies in the set variable numbered `i`; false if there is no such variable. -/
private def inSet (x : Fin n) (i : ℕ) : Formula A n m :=
  if h : i < m then .mem x ⟨i, h⟩ else .bot

end Formulas

/-- **Run formula of a Büchi automaton.** For an encoded Büchi automaton $\mathcal{A}$ over $A$ with
the states $0, \dots, k$, this is a monadic second-order formula in the order $<$ and the letter
predicates $P_a$, with the free set variables $X_0, \dots, X_k$, no free position variable and no
set quantifier. It is the conjunction of the following statements:

* no position lies in two of the sets $X_0, \dots, X_k$;
* every position lies in one of the sets $X_0, \dots, X_k$;
* some position that has no position before it lies in $X_0$;
* for all positions $x < y$ with no position strictly between them there is a transition
  $((i, a), j)$ of $\mathcal{A}$ with $x \in X_i$, $P_a(x)$ and $y \in X_j$;
* for every position $x$ there are a position $y > x$ and a final state $i$ of $\mathcal{A}$ with
  $y \in X_i$. -/
@[no_expose] def runFormula (N : EncodedBuchi A) : Formula A 0 (N.last + 1) :=
  let states := List.range (N.last + 1)
  -- no position lies in two of the sets
  conj (Formula.ex (disj states fun i => disj (List.range i) fun j =>
    conj (inSet 0 i) (inSet 0 j))).neg <|
  -- every position lies in one of the sets
  conj (.all (disj states fun i => inSet 0 i)) <|
  -- the first position lies in `X₀`
  conj (.ex (conj (Formula.ex (.lt 0 1)).neg (inSet 0 0))) <|
  -- consecutive positions follow a transition
  conj (.all (.all (.imp (conj (.lt 1 0) (Formula.ex (conj (.lt 2 0) (.lt 0 1))).neg)
    (disj N.trans fun t => conj (inSet 1 t.1.1) (conj (.pred t.1.2 1) (inSet 0 t.2)))))) <|
  -- every position has a later one in the set of a final state
  .all (.ex (conj (.lt 1 0) (disj N.accept fun i => inSet 0 i)))

section Semantics

variable {n m : ℕ} {M : Model A} {elem : Fin n → M.Carrier} {sets : Fin m → Set M.Carrier}

private theorem realize_conj {φ ψ : Formula A n m} : (conj φ ψ).realize M .full elem sets ↔
    φ.realize M .full elem sets ∧ ψ.realize M .full elem sets := by
  simp only [conj, Formula.neg, Formula.realize, imp_false, not_imp, not_not]

private theorem realize_disj {β : Type*} {l : List β} {f : β → Formula A n m} :
    (disj l f).realize M .full elem sets ↔ ∃ b ∈ l, (f b).realize M .full elem sets := by
  induction l with
  | nil => simp [disj, Formula.realize]
  | cons b l ih =>
    rw [List.exists_mem_cons_iff, ← ih, or_iff_not_imp_left]
    rfl

private theorem realize_inSet {x : Fin n} {i : ℕ} : (inSet x i).realize M .full elem sets ↔
    ∃ h : i < m, elem x ∈ sets ⟨i, h⟩ := by
  by_cases h : i < m <;> simp [inSet, h, Formula.realize]

private theorem realize_runFormula (N : EncodedBuchi A) (X : Fin (N.last + 1) → Set M.Carrier) :
    N.runFormula.realize M .full Fin.elim0 X ↔
      (∀ x i j, x ∈ X i → x ∈ X j → i = j) ∧ (∀ x, ∃ i, x ∈ X i) ∧
      (∃ x, (¬ ∃ y, M.order.lt y x) ∧ x ∈ X 0) ∧
      (∀ x y, (M.order.lt x y ∧ ¬ ∃ z, M.order.lt x z ∧ M.order.lt z y) →
        ∃ i a j, ((i.val, a), j.val) ∈ N.trans ∧ x ∈ X i ∧ x ∈ M.predicate a ∧ y ∈ X j) ∧
      ∀ x, ∃ y, M.order.lt x y ∧ ∃ i, i.val ∈ N.accept ∧ y ∈ X i := by
  simp only [runFormula, realize_conj, realize_disj, realize_inSet, Formula.realize,
    Formula.neg, Formula.realize_ex, imp_false, List.mem_range]
  refine and_congr ⟨fun h x i j hi hj => ?_, ?_⟩ (and_congr (forall_congr' fun x => ?_)
    (and_congr (exists_congr fun x => and_congr Iff.rfl ?_) (and_congr
      (forall₂_congr fun x y => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => exists_congr fun y => and_congr Iff.rfl ?_))))
  · by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact h ⟨x, j, j.isLt, i, hlt, ⟨j.isLt, hj⟩, i.isLt, hi⟩
    · exact h ⟨x, i, i.isLt, j, hlt, ⟨i.isLt, hi⟩, j.isLt, hj⟩
  · rintro h ⟨x, i, -, j, hlt, ⟨hi, hxi⟩, hj, hxj⟩
    exact hlt.ne' (congrArg Fin.val (h x _ _ hxi hxj))
  · exact ⟨fun ⟨i, _, h, hx⟩ => ⟨⟨i, h⟩, hx⟩, fun ⟨i, hx⟩ => ⟨i, i.isLt, i.isLt, hx⟩⟩
  · exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Nat.succ_pos _, hx⟩⟩
  · exact ⟨fun ⟨((i, a), j), ht, ⟨hi, hx⟩, ha, hj, hy⟩ => ⟨⟨i, hi⟩, a, ⟨j, hj⟩, ht, hx, ha, hy⟩,
      fun ⟨i, a, j, ht, hx, ha, hy⟩ => ⟨((i, a), j), ht, ⟨i.isLt, hx⟩, ha, j.isLt, hy⟩⟩
  · exact ⟨fun ⟨i, hi, h, hy⟩ => ⟨⟨i, h⟩, hi, hy⟩, fun ⟨i, hi, hy⟩ => ⟨i, hi, i.isLt, hy⟩⟩

end Semantics

/-! ### The run formula in an infinite word -/

section InfiniteWords

variable {N : EncodedBuchi A} {w : ωSequence A} {X : Fin (N.last + 1) → Set ℕ}

private theorem conditions_of_realize
    (h : N.runFormula.realize (omegaWordModel w) .full Fin.elim0 X) :
    Pairwise (Disjoint on X) ∧ (⋃ i, X i) = Set.univ ∧ 0 ∈ X 0 ∧
      (∀ x i j, x ∈ X i → x + 1 ∈ X j → N.toBuchi.Tr i (w x) j) ∧
      ∀ x, ∃ y, x < y ∧ y ∈ ⋃ i ∈ N.toBuchi.accept, X i := by
  obtain ⟨unique, cover, ⟨x₀, first, start⟩, step, infinite⟩ :=
    (realize_runFormula (M := omegaWordModel w) N X).1 h
  refine ⟨fun i j hij => Set.disjoint_left.2 fun x hi hj => hij (unique x i j hi hj),
    Set.iUnion_eq_univ_iff.2 cover, ?_, fun x i j hi hj => ?_, fun x => ?_⟩
  · obtain rfl : x₀ = (0 : ℕ) := Nat.eq_zero_of_not_pos fun h0 => first ⟨(0 : ℕ), h0⟩
    exact start
  · obtain ⟨i', a, j', ht, hi', ha, hj'⟩ := step x (x + 1)
      ⟨Nat.lt_succ_self x, fun ⟨z, h1, h2⟩ => absurd (Nat.lt_succ_iff.1 h2) (Nat.not_le.2 h1)⟩
    obtain rfl := unique x _ _ hi hi'
    obtain rfl := unique (x + 1) _ _ hj hj'
    obtain rfl : w x = a := ha
    exact ht
  · obtain ⟨y, hxy, i, hi, hy⟩ := infinite x
    exact ⟨y, hxy, Set.mem_iUnion₂.2 ⟨i, hi, hy⟩⟩

private theorem exists_run_of_conditions
    (h : Pairwise (Disjoint on X) ∧ (⋃ i, X i) = Set.univ ∧ 0 ∈ X 0 ∧
      (∀ x i j, x ∈ X i → x + 1 ∈ X j → N.toBuchi.Tr i (w x) j) ∧
      ∀ x, ∃ y, x < y ∧ y ∈ ⋃ i ∈ N.toBuchi.accept, X i) :
    ∃ ρ : ωSequence (Fin (N.last + 1)), N.toBuchi.Run w ρ ∧
      (∃ᶠ x in atTop, ρ x ∈ N.toBuchi.accept) ∧ ∀ i, X i = {x | ρ x = i} := by
  obtain ⟨disjoint, cover, start, step, infinite⟩ := h
  choose ρ hρ using Set.iUnion_eq_univ_iff.1 cover
  have hX (i x) : x ∈ X i ↔ ρ x = i :=
    ⟨fun hx => by_contra fun hne => Set.disjoint_left.1 (disjoint hne) (hρ x) hx, fun h => h ▸ hρ x⟩
  refine ⟨⟨ρ⟩, ⟨(hX 0 0).1 start, fun x => step x _ _ (hρ x) (hρ (x + 1))⟩,
    frequently_atTop'.2 fun x => ?_, fun i => Set.ext (hX i)⟩
  obtain ⟨y, hxy, hy⟩ := infinite x
  obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.1 hy
  obtain rfl := (hX i y).1 hy
  exact ⟨y, hxy, hi⟩

private theorem realize_of_run {ρ : ωSequence (Fin (N.last + 1))} (run : N.toBuchi.Run w ρ)
    (infinite : ∃ᶠ x in atTop, ρ x ∈ N.toBuchi.accept) (hX : ∀ i, X i = {x | ρ x = i}) :
    N.runFormula.realize (omegaWordModel w) .full Fin.elim0 X := by
  obtain rfl : X = fun i => {x | ρ x = i} := funext hX
  refine (realize_runFormula (M := omegaWordModel w) N _).2 ⟨fun x i j hi hj => hi.symm.trans hj,
    fun x => ⟨ρ x, rfl⟩, ⟨(0 : ℕ), fun ⟨y, hy⟩ => Nat.not_lt_zero y hy, run.start⟩,
    fun (x y : ℕ) ⟨hxy, hno⟩ => ?_, fun x => ?_⟩
  · obtain rfl : y = x + 1 := Nat.le_antisymm
      (Nat.not_lt.1 fun h => hno ⟨x + 1, Nat.lt_succ_self x, h⟩) (Nat.succ_le_of_lt hxy)
    exact ⟨ρ x, w x, ρ (x + 1), run.trans x, rfl, rfl, rfl⟩
  · obtain ⟨y, hxy, hy⟩ := frequently_atTop'.1 infinite x
    exact ⟨y, hxy, ρ y, hy, rfl⟩

end InfiniteWords

/-! ### No finite word satisfies the sentence -/

private theorem exists_of_realizeEmpty_exSets : {m : ℕ} → (φ : Formula A 0 m) →
    realizeEmpty .full φ.exSets Fin.elim0 Fin.elim0 → ∃ X, realizeEmpty .full φ Fin.elim0 X
  | 0, _, h => ⟨_, h⟩
  | _ + 1, φ, h => by
    obtain ⟨X, hX⟩ := exists_of_realizeEmpty_exSets φ.exSet h
    exact by_contra fun hno => hX fun s _ hs => hno ⟨_, hs⟩

private theorem not_wordHolds (N : EncodedBuchi A) (u : List A) :
    ¬ wordHolds N.runFormula.exSets u .full := by
  intro h
  cases u with
  | nil =>
    obtain ⟨X, hX⟩ := exists_of_realizeEmpty_exSets _ h
    rw [runFormula] at hX
    exact hX fun _ h => h fun _ h => h fun h _ => h fun a => a.elim
  | cons a u =>
    obtain ⟨X, -, hX⟩ := (Formula.realize_exSets _ .full _ _ _).1 h
    obtain ⟨y, hy, -⟩ := ((realize_runFormula N X).1 hX).2.2.2.2 (Fin.last u.length)
    exact absurd (Fin.le_last y) (not_le.2 hy)

/-! ### The code of the sentence is primitive recursive in the automaton -/

section Computability

variable {S β : Type*} [Primcodable S] [Primcodable β] [Primcodable A] {n : ℕ} {m : S → ℕ}

private theorem primrec_imp {φ ψ : (x : S) → Formula A n (m x)}
    (hφ : Primrec fun x => codeFormula (φ x)) (hψ : Primrec fun x => codeFormula (ψ x)) :
    Primrec fun x => codeFormula ((φ x).imp (ψ x)) :=
  Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp hφ hψ)

private theorem primrec_all {φ : (x : S) → Formula A (n + 1) (m x)}
    (hφ : Primrec fun x => codeFormula (φ x)) : Primrec fun x => codeFormula (φ x).all :=
  Primrec₂.natPair.comp (.const 5) hφ

private theorem primrec_neg {φ : (x : S) → Formula A n (m x)}
    (hφ : Primrec fun x => codeFormula (φ x)) : Primrec fun x => codeFormula (φ x).neg :=
  primrec_imp hφ (.const _)

private theorem primrec_ex {φ : (x : S) → Formula A (n + 1) (m x)}
    (hφ : Primrec fun x => codeFormula (φ x)) : Primrec fun x => codeFormula (φ x).ex :=
  primrec_neg (primrec_all (primrec_neg hφ))

private theorem primrec_conj {φ ψ : (x : S) → Formula A n (m x)}
    (hφ : Primrec fun x => codeFormula (φ x)) (hψ : Primrec fun x => codeFormula (ψ x)) :
    Primrec fun x => codeFormula (conj (φ x) (ψ x)) :=
  primrec_neg (primrec_imp hφ (primrec_neg hψ))

private theorem primrec_disj {l : S → List β} {f : (x : S) → β → Formula A n (m x)}
    (hl : Primrec l) (hf : Primrec₂ fun x b => codeFormula (f x b)) :
    Primrec fun x => codeFormula (disj (l x) (f x)) := by
  refine (Primrec.list_foldr (g := fun _ => Nat.pair 3 0) (h := fun x p => Nat.pair 4
    (Nat.pair (Nat.pair 4 (Nat.pair (codeFormula (f x p.1)) (Nat.pair 3 0))) p.2))
    hl (.const _) ?_).of_eq fun x => ?_
  · exact Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp
      (Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp
        (hf.comp .fst (Primrec.fst.comp .snd)) (.const _))) (Primrec.snd.comp .snd))
  · induction l x with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl

private theorem primrec_inSet {x : Fin n} {i : S → ℕ} (hm : Primrec m) (hi : Primrec i) :
    Primrec fun s => codeFormula (inSet x (i s) : Formula A n (m s)) :=
  (Primrec.ite (Primrec.nat_lt.comp hi hm) (Primrec₂.natPair.comp (.const 2)
    (Primrec₂.natPair.comp (.const (Nat.pair 0 x)) hi)) (.const (Nat.pair 3 0))).of_eq fun s => by
      unfold inSet; split <;> rfl

private theorem primrec_exSets {φ : (x : S) → Formula A n (m x)} (hm : Primrec m)
    (hφ : Primrec fun x => codeFormula (φ x)) : Primrec fun x => codeFormula (φ x).exSets := by
  let close (c : ℕ) : ℕ := Nat.pair 4 (Nat.pair (Nat.pair 6 (Nat.pair 4 (Nat.pair c
    (Nat.pair 3 0)))) (Nat.pair 3 0))
  have h : {m : ℕ} → (φ : Formula A n m) → close^[m] (codeFormula φ) = codeFormula φ.exSets := by
    intro m φ
    induction m with
    | zero => rfl
    | succ m ih => exact ih φ.exSet
  have hclose : Primrec close := Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp
    (Primrec₂.natPair.comp (.const 6) (Primrec₂.natPair.comp (.const 4)
      (Primrec₂.natPair.comp .id (.const _)))) (.const _))
  exact (Primrec.nat_iterate hm hφ (hclose.comp .snd).to₂).of_eq fun x => h (φ x)

private theorem primrec_codeFormula_exSets_runFormula :
    Primrec fun N : EncodedBuchi A => codeFormula N.runFormula.exSets := by
  have hdata : Primrec fun N : EncodedBuchi A => (N.last, N.trans, N.accept) := .of_equiv
  have hk : Primrec fun N : EncodedBuchi A => N.last + 1 :=
    Primrec.succ.comp (Primrec.fst.comp hdata)
  have hstates : Primrec fun N : EncodedBuchi A => List.range (N.last + 1) :=
    Primrec.list_range.comp hk
  have htrans : Primrec fun N : EncodedBuchi A => N.trans :=
    Primrec.fst.comp (Primrec.snd.comp hdata)
  have haccept : Primrec fun N : EncodedBuchi A => N.accept :=
    Primrec.snd.comp (Primrec.snd.comp hdata)
  unfold runFormula
  refine primrec_exSets hk (primrec_conj (primrec_neg (primrec_ex (primrec_disj hstates
      (primrec_disj (Primrec.list_range.comp .snd) (primrec_conj ?_ ?_)))))
    (primrec_conj (primrec_all (primrec_disj hstates ?_)) (primrec_conj ?_ (primrec_conj
      (primrec_all (primrec_all (primrec_imp ?_ (primrec_disj htrans (primrec_conj ?_
        (primrec_conj ?_ ?_)))))) (primrec_all (primrec_ex (primrec_conj ?_
          (primrec_disj haccept ?_))))))))
  · exact primrec_inSet (hk.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst)
  · exact primrec_inSet (hk.comp (Primrec.fst.comp .fst)) .snd
  · exact primrec_inSet (hk.comp .fst) .snd
  · exact primrec_ex (primrec_conj (primrec_neg (primrec_ex (.const _)))
      (primrec_inSet hk (.const 0)))
  · exact primrec_conj (.const _) (primrec_neg (primrec_ex (primrec_conj (.const _) (.const _))))
  · exact primrec_inSet (hk.comp .fst) (Primrec.fst.comp (Primrec.fst.comp .snd))
  · exact Primrec₂.natPair.comp (.const 7) (Primrec₂.natPair.comp
      (Primrec.encode.comp (Primrec.snd.comp (Primrec.fst.comp .snd))) (.const _))
  · exact primrec_inSet (hk.comp .fst) (Primrec.snd.comp .snd)
  · exact .const _
  · exact primrec_inSet (hk.comp .fst) .snd

end Computability

end EncodedBuchi

open EncodedBuchi in
/-- **Languages of Büchi automata are MSO-definable.** Let $A$ be a finite alphabet. For every
nondeterministic Büchi automaton $\mathcal{A} = (Q, A, q_0, \Delta, F)$ with
$Q = \{0, \dots, k\}$ and $q_0 = 0$ there is a sentence of monadic second-order logic with
successor that holds in exactly the infinite words accepted by $\mathcal{A}$, constructed
effectively. An infinite word $w = w_0 w_1 w_2 \cdots$ is here the structure of its positions
$0, 1, 2, \dots$ with the order $<$ and the letter predicates (`omegaWordModel`), and set variables
range over all sets of positions. Successor is expressed through the order: $y$ is the successor of
$x$ when $x < y$ and no position lies strictly between them.

* The construction is effective: every such automaton $\mathcal{A}$ is given by the number $k$, a
  list of its transitions and a list of its final states (`EncodedBuchi`), and for every primitive
  recursive coding of the letters by natural numbers (`Primcodable`) the code of the sentence
  (`codeFormula`) is a computable function of these data.
* The sentence is $\exists X_k \cdots \exists X_0\, \varphi_{\mathcal{A}}$ (`Formula.exSets`,
  `EncodedBuchi.runFormula`), where sets $X_0, \dots, X_k$ of positions satisfy
  $\varphi_{\mathcal{A}}$ in $w$ if and only if they are pairwise disjoint and cover all positions,
  $0 \in X_0$, $(i, w_x, j) \in \Delta$ for all $x$, $i$ and $j$ with $x \in X_i$ and
  $x + 1 \in X_j$, and for every position $x$ some position $y > x$ lies in $\bigcup_{i \in F} X_i$.
  This holds if and only if the sets code a run $\rho$ of $\mathcal{A}$ on $w$ that visits $F$
  infinitely often: $X_i = \{x : \rho_x = i\}$ for every state $i$.
* An infinite word satisfies the sentence if and only if $\mathcal{A}$ accepts it. Formulas of
  this logic are also interpreted in finite words (`msoOverWords`), so "exactly" is read here to
  include that no finite word, the empty word included, satisfies the sentence.

Source: [W. Thomas, *Languages, Automata, and Logic* (proof of Theorem 3.1 and proof of
Theorem 5.9)][thomas1996languages] (not read; unverified). -/
theorem NA.Buchi.language_mso_definable [Finite A] :
    -- every automaton with the states `0, …, k` and the start state `0` is given by data
    (∀ (k : ℕ) (na : Buchi (Fin (k + 1)) A), na.start = {0} →
      ∃ trans accept, (EncodedBuchi.mk k trans accept).toBuchi = na) ∧
    -- the code of the sentence is computable from the data, however the letters are coded
    (∀ [Primcodable A], Computable fun N : EncodedBuchi A => codeFormula N.runFormula.exSets) ∧
    ∀ N : EncodedBuchi A,
      -- what the run formula says of sets `X₀, …, X_k` of positions
      (∀ (w : ωSequence A) (X : Fin (N.last + 1) → Set ℕ),
        (N.runFormula.realize (omegaWordModel w) .full Fin.elim0 X ↔
          Pairwise (Disjoint on X) ∧ (⋃ i, X i) = Set.univ ∧ 0 ∈ X 0 ∧
          (∀ x i j, x ∈ X i → x + 1 ∈ X j → N.toBuchi.Tr i (w x) j) ∧
          ∀ x, ∃ y, x < y ∧ y ∈ ⋃ i ∈ N.toBuchi.accept, X i) ∧
        (N.runFormula.realize (omegaWordModel w) .full Fin.elim0 X ↔
          ∃ ρ : ωSequence (Fin (N.last + 1)), N.toBuchi.Run w ρ ∧
            (∃ᶠ x in atTop, ρ x ∈ N.toBuchi.accept) ∧ ∀ i, X i = {x | ρ x = i})) ∧
      -- the sentence holds in exactly the accepted infinite words, and in no finite word
      (∀ w : ωSequence A,
        N.runFormula.exSets.holds (omegaWordModel w) .full ↔ w ∈ language N.toBuchi) ∧
      msoOverWords.language N.runFormula.exSets = 0 := by
  refine ⟨fun k na => exists_toBuchi_eq na, primrec_codeFormula_exSets_runFormula.to_comp,
    fun N => ⟨fun w X => ⟨⟨conditions_of_realize, fun h => ?_⟩,
      fun h => exists_run_of_conditions (conditions_of_realize h),
      fun ⟨ρ, run, infinite, hX⟩ => realize_of_run run infinite hX⟩, fun w => ?_, ?_⟩⟩
  · obtain ⟨ρ, run, infinite, hX⟩ := exists_run_of_conditions h
    exact realize_of_run run infinite hX
  · rw [Formula.holds, Formula.realize_exSets, Buchi.mem_language_iff]
    refine ⟨fun ⟨X, _, h⟩ => ?_, fun ⟨ρ, run, infinite⟩ =>
      ⟨fun i => {x | ρ x = i}, fun _ => trivial, realize_of_run run infinite fun _ => rfl⟩⟩
    obtain ⟨ρ, run, infinite, -⟩ := exists_run_of_conditions (conditions_of_realize h)
    exact ⟨ρ, run, infinite⟩
  · ext u
    exact iff_of_false (fun h => not_wordHolds N u ((msoOverWords.mem_language _ u).1 h))
      (Language.notMem_zero u)

end Cslib.Automata
