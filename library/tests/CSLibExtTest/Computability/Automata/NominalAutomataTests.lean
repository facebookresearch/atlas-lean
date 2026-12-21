/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.NominalAutomata
import CSLibExt.Foundations.Nominal.EqualityAtoms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for nominal automata and their encodings

Concrete checks over the atoms `ℕ`: symmetries of an encoded orbit identify tuples exactly when
they should, patterns constrain the atoms of transitions, and two small encoded automata accept
the expected words. The second one, with a single state, is universal, deterministic, residual
and non-guessing.
-/

namespace Cslib.Automata.NominalAutomataTests

open Cslib.Nominal Cslib.Automata

/-! ### Encoded orbits -/

/-- The injective pair `(a, b)` of distinct atoms. -/
private def pair (a b : ℕ) (h : a ≠ b) : Fin 2 ↪ ℕ :=
  ⟨![a, b], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- When the symmetries of an encoded orbit relate no tuples, its classes are singletons. -/
private theorem eq_of_mk_eq_of_not_rel {o : EncodedOrbit}
    (h : ∀ x y : Fin o.dim ↪ ℕ, ¬ o.Rel ℕ x y) {x y : Fin o.dim ↪ ℕ}
    (hxy : EncodedOrbit.Carrier.mk x = EncodedOrbit.Carrier.mk y) : x = y := by
  have hgen := Quot.eqvGen_exact hxy
  clear hxy
  induction hgen with
  | rel x y hr => exact absurd hr (h x y)
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- An encoded orbit without symmetries relates no tuples. -/
private theorem not_rel_nil {n : ℕ} (x y : Fin n ↪ ℕ) : ¬ (⟨n, []⟩ : EncodedOrbit).Rel ℕ x y := by
  rintro ⟨l, hl, -⟩
  simp at hl

-- The symmetry `[1, 0]` swaps the two coordinates: `[(0, 1)] = [(1, 0)]` (unordered pairs).
example : EncodedOrbit.Carrier.mk (o := ⟨2, [[1, 0]]⟩) (pair 0 1 (by decide)) =
    EncodedOrbit.Carrier.mk (pair 1 0 (by decide)) :=
  Quot.sound ⟨[1, 0], List.mem_singleton_self _, fun i => by
    fin_cases i
    exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]⟩

-- Without symmetries, `(0, 1)` and `(1, 0)` stay apart (ordered pairs).
example : EncodedOrbit.Carrier.mk (o := ⟨2, []⟩) (pair 0 1 (by decide)) ≠
    EncodedOrbit.Carrier.mk (pair 1 0 (by decide)) := fun h => by
  have h0 := DFunLike.congr_fun (eq_of_mk_eq_of_not_rel not_rel_nil h) 0
  exact absurd (h0 : (0 : ℕ) = 1) (by decide)

-- A list that is not a permutation relates no tuples: `[0, 0]` would send both coordinates of
-- `y` to the first coordinate of `x`, and `y` is injective.
example : EncodedOrbit.Carrier.mk (o := ⟨2, [[0, 0]]⟩) (pair 0 1 (by decide)) ≠
    EncodedOrbit.Carrier.mk (pair 1 0 (by decide)) := fun h => by
  have hne : ∀ x y : Fin 2 ↪ ℕ, ¬ (⟨2, [[0, 0]]⟩ : EncodedOrbit).Rel ℕ x y := by
    rintro x y ⟨l, hl, hr⟩
    rw [List.mem_singleton] at hl
    subst hl
    obtain ⟨j₀, hj₀, h₀⟩ := hr 0
    obtain ⟨j₁, hj₁, h₁⟩ := hr 1
    have e₀ : j₀ = 0 := Fin.ext (by simpa using hj₀.symm)
    have e₁ : j₁ = 0 := Fin.ext (by simpa using hj₁.symm)
    subst e₀ e₁
    exact absurd (y.injective (h₀.trans h₁.symm)) (by decide)
  have h0 := DFunLike.congr_fun (eq_of_mk_eq_of_not_rel hne h) 0
  exact absurd (h0 : (0 : ℕ) = 1) (by decide)

/-! ### Patterns -/

example : RealizesPattern [0, 1, 0] [5, 7, 5] := by
  refine ⟨fun k => if k = 0 then 5 else 7, fun a ha b hb hab => ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

-- Equal letters of the pattern need equal atoms ...
example : ¬ RealizesPattern [0, 1, 0] [5, 7, 8] := by
  rintro ⟨e, -, h⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  omega

-- ... and distinct letters need distinct atoms.
example : ¬ RealizesPattern [0, 1, 0] [5, 5, 5] := by
  rintro ⟨e, he, h⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact absurd (he (by simp) (by simp) (h.1.symm.trans h.2.1)) (by decide)

/-! ### Orbit-finiteness of automata -/

-- The alphabet of a nominal automaton is the union of finitely many orbits.
example {Sym Q : Type*} [MulAction (FinPerm ℕ) Sym] [NominalSet ℕ Sym] [MulAction (FinPerm ℕ) Q]
    [NominalSet ℕ Q] (𝒜 : NominalAutomaton ℕ Sym Q) :
    ∃ l, HasAtMostOrbits (FinPerm ℕ) (Set.univ : Set Sym) l :=
  (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mp 𝒜.alphabet_orbitFinite

/-! ### An encoded automaton: the first letter occurs again

The alphabet is the set of atoms, one orbit of dimension `1`. The states are a start point
(orbit `0`, of dimension `0`), the states remembering an atom (orbit `1`, of dimension `1`) and an
accepting point (orbit `2`). From the start point a letter `a` leads to the state remembering `a`
(pattern `[0, 0]` on `a a`); the state remembering `b` stays there on a letter `c ≠ b` (pattern
`[0, 1, 0]` on `b c b`) and moves to the accepting point on `b` (pattern `[0, 0]` on `b b`); the
accepting point stays there on every letter (pattern `[0]`). -/

/-- The automaton accepting the words whose first letter occurs again. -/
private def firstRepeats : EncodedNominalAutomaton where
  alphabet := [⟨1, []⟩]
  states := [⟨0, []⟩, ⟨1, []⟩, ⟨0, []⟩]
  initial := [0]
  final := [2]
  transitions := [(0, 0, 1, [0, 0]), (1, 0, 1, [0, 1, 0]), (1, 0, 2, [0, 0]), (2, 0, 2, [0])]

/-- The one-letter tuple `(a)`. -/
private def single (a : ℕ) : Fin 1 ↪ ℕ :=
  ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

/-- The empty tuple. -/
private def empty : Fin 0 ↪ ℕ :=
  ⟨Fin.elim0, fun i => i.elim0⟩

/-- The letter `a`. -/
private def letter (a : ℕ) : firstRepeats.alphabet.Carrier ℕ :=
  ⟨⟨0, by decide⟩, EncodedOrbit.Carrier.mk (single a)⟩

/-- The start point. -/
private def start : firstRepeats.states.Carrier ℕ :=
  ⟨⟨0, by decide⟩, EncodedOrbit.Carrier.mk empty⟩

/-- The state remembering `b`. -/
private def remember (b : ℕ) : firstRepeats.states.Carrier ℕ :=
  ⟨⟨1, by decide⟩, EncodedOrbit.Carrier.mk (single b)⟩

/-- The accepting point. -/
private def accepting : firstRepeats.states.Carrier ℕ :=
  ⟨⟨2, by decide⟩, EncodedOrbit.Carrier.mk empty⟩

/-- A run of three letters from a start state to an accepting state witnesses acceptance. -/
private theorem mem_accepts_of_run {α σ : Type*} (M : NFA α σ) {q₀ q₁ q₂ q₃ : σ} {a b c : α}
    (h₀ : q₀ ∈ M.start) (h₁ : q₁ ∈ M.step q₀ a) (h₂ : q₂ ∈ M.step q₁ b) (h₃ : q₃ ∈ M.step q₂ c)
    (hF : q₃ ∈ M.accept) : [a, b, c] ∈ M.accepts := by
  refine NFA.mem_accepts.mpr ⟨q₃, hF, ?_⟩
  simp only [NFA.evalFrom_cons, NFA.evalFrom_nil]
  exact NFA.mem_stepSet.mpr ⟨q₂, NFA.mem_stepSet.mpr ⟨q₁, NFA.mem_stepSet.mpr ⟨q₀, h₀, h₁⟩, h₂⟩,
    h₃⟩

/-- From the start point, the letter `3` leads to the state remembering `3` ... -/
private theorem start_to_remember :
    (start, letter 3, remember 3) ∈ firstRepeats.transitionSet ℕ :=
  ⟨(0, 0, 1, [0, 0]), by simp [firstRepeats], rfl, rfl, rfl, empty, single 3, single 3, rfl, rfl,
    rfl, fun _ => 3, fun a ha b hb _ => by simp_all, rfl⟩

-- ... and not to the state remembering `4`: the pattern `[0, 0]` asks for equal atoms.
example : (start, letter 3, remember 4) ∉ firstRepeats.transitionSet ℕ := by
  rintro ⟨τ, hτ, h₁, -, h₃, x, y, z, -, hy, hz, e, -, he⟩
  simp only [firstRepeats, List.mem_cons, List.not_mem_nil, or_false] at hτ
  obtain rfl | rfl | rfl | rfl := hτ
  · have hx : List.ofFn ⇑x = [] := rfl
    have hy' : List.ofFn ⇑y = [3] := by rw [eq_of_mk_eq_of_not_rel not_rel_nil hy]; rfl
    have hz' : List.ofFn ⇑z = [4] := by rw [eq_of_mk_eq_of_not_rel not_rel_nil hz]; rfl
    rw [hx, hy', hz'] at he
    simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.cons.injEq] at he
    omega
  all_goals exact absurd h₁ (by decide)

/-- The state remembering `3` stays there on `5` (pattern `[0, 1, 0]` on `3 5 3`) ... -/
private theorem remember_stays :
    (remember 3, letter 5, remember 3) ∈ firstRepeats.transitionSet ℕ :=
  ⟨(1, 0, 1, [0, 1, 0]), by simp [firstRepeats], rfl, rfl, rfl, single 3, single 5, single 3,
    rfl, rfl, rfl, fun k => if k = 0 then 3 else 5, fun a ha b hb hab => by
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all, rfl⟩

/-- ... and moves to the accepting point on `3`. -/
private theorem remember_to_accepting :
    (remember 3, letter 3, accepting) ∈ firstRepeats.transitionSet ℕ :=
  ⟨(1, 0, 2, [0, 0]), by simp [firstRepeats], rfl, rfl, rfl, single 3, single 3, empty, rfl, rfl,
    rfl, fun _ => 3, fun a ha b hb _ => by simp_all, rfl⟩

-- On `3`, the state remembering `3` does not stay there: distinct letters of the pattern
-- `[0, 1, 0]` need distinct atoms.
example : (remember 3, letter 3, remember 3) ∉ firstRepeats.transitionSet ℕ := by
  rintro ⟨τ, hτ, h₁, -, h₃, x, y, z, hx, hy, hz, e, he, hxyz⟩
  simp only [firstRepeats, List.mem_cons, List.not_mem_nil, or_false] at hτ
  obtain rfl | rfl | rfl | rfl := hτ
  · exact absurd h₁ (by decide)
  · have hx' : List.ofFn ⇑x = [3] := by rw [eq_of_mk_eq_of_not_rel not_rel_nil hx]; rfl
    have hy' : List.ofFn ⇑y = [3] := by rw [eq_of_mk_eq_of_not_rel not_rel_nil hy]; rfl
    have hz' : List.ofFn ⇑z = [3] := by rw [eq_of_mk_eq_of_not_rel not_rel_nil hz]; rfl
    rw [hx', hy', hz'] at hxyz
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.cons.injEq] at hxyz
    exact absurd (he (by simp) (by simp) (hxyz.1.symm.trans hxyz.2.1)) (by decide)
  all_goals exact absurd h₃ (by decide)

-- The word `3 5 3` is accepted, along the start point, the state remembering `3` (twice) and
-- the accepting point.
example : [letter 3, letter 5, letter 3] ∈ (firstRepeats.toNominalAutomaton ℕ).language :=
  mem_accepts_of_run _ (show (0 : ℕ) ∈ [0] from List.mem_singleton_self 0) start_to_remember
    remember_stays remember_to_accepting (show (2 : ℕ) ∈ [2] from List.mem_singleton_self 2)

-- The empty word is rejected: the start point is not accepting.
example : [] ∉ (firstRepeats.toNominalAutomaton ℕ).language := by
  intro h
  obtain ⟨q, hqF, hq⟩ := NFA.mem_accepts.mp h
  rw [NFA.evalFrom_nil] at hq
  change (q.1 : ℕ) ∈ [2] at hqF
  change (q.1 : ℕ) ∈ [0] at hq
  simp only [List.mem_singleton] at hqF hq
  omega

/-! ### A universal one-state automaton -/

/-- One state, a point; the atoms as alphabet; every transition. -/
private def loop : EncodedNominalAutomaton where
  alphabet := [⟨1, []⟩]
  states := [⟨0, []⟩]
  initial := [0]
  final := [0]
  transitions := [(0, 0, 0, [0])]

/-- The point, the only state of `loop`. -/
private def point : loop.states.Carrier ℕ :=
  ⟨⟨0, by decide⟩, EncodedOrbit.Carrier.mk empty⟩

private theorem loop_state_eq (q r : loop.states.Carrier ℕ) : q = r := by
  obtain ⟨⟨i, hi⟩, q⟩ := q
  obtain ⟨⟨j, hj⟩, r⟩ := r
  obtain rfl : i = 0 := by simpa [loop] using hi
  obtain rfl : j = 0 := by simpa [loop] using hj
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  obtain ⟨y, rfl⟩ := Quot.exists_rep r
  obtain rfl : x = y := Function.Embedding.ext fun k => k.elim0
  rfl

private theorem point_mem_initial : point ∈ (loop.toNominalAutomaton ℕ).initial :=
  show (0 : ℕ) ∈ [0] from List.mem_singleton_self 0

private theorem point_mem_final : point ∈ (loop.toNominalAutomaton ℕ).final :=
  show (0 : ℕ) ∈ [0] from List.mem_singleton_self 0

private theorem point_mem_transitions (a : loop.alphabet.Carrier ℕ) :
    (point, a, point) ∈ (loop.toNominalAutomaton ℕ).transitions := by
  obtain ⟨⟨j, hj⟩, b⟩ := a
  obtain rfl : j = 0 := by simpa [loop] using hj
  obtain ⟨y, rfl⟩ := Quot.exists_rep b
  change Fin 1 ↪ ℕ at y
  exact ⟨(0, 0, 0, [0]), List.mem_singleton_self _, rfl, rfl, rfl, empty, y, empty, rfl, rfl,
    rfl, fun _ => y 0, fun a ha b hb _ => by simp_all, rfl⟩

private theorem point_mem_evalFrom (S : Set (loop.states.Carrier ℕ)) (hS : point ∈ S)
    (w : List (loop.alphabet.Carrier ℕ)) :
    point ∈ (loop.toNominalAutomaton ℕ).toNFA.evalFrom S w := by
  induction w generalizing S with
  | nil => exact hS
  | cons a w ih =>
    rw [NFA.evalFrom_cons]
    exact ih _ (NFA.mem_stepSet.mpr ⟨point, hS, point_mem_transitions a⟩)

-- `loop` accepts every word ...
example : (loop.toNominalAutomaton ℕ).language = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  exact NFA.mem_accepts.mpr ⟨point, point_mem_final, point_mem_evalFrom _ point_mem_initial w⟩

-- ... and is deterministic, residual and non-guessing.
example : (loop.toNominalAutomaton ℕ).IsDeterministic := by
  refine ⟨⟨point, Set.ext fun q => ?_⟩, fun q a => ⟨point, ?_, fun q' _ => loop_state_eq q' point⟩⟩
  · obtain rfl := loop_state_eq q point
    exact ⟨fun _ => rfl, fun _ => point_mem_initial⟩
  · obtain rfl := loop_state_eq q point
    exact point_mem_transitions a

example : (loop.toNominalAutomaton ℕ).IsResidual := by
  intro q
  obtain rfl := loop_state_eq q point
  refine ⟨[], Set.ext fun w => ?_⟩
  change w ∈ (loop.toNominalAutomaton ℕ).toNFA.acceptsFrom {point} ↔
    [] ++ w ∈ (loop.toNominalAutomaton ℕ).toNFA.accepts
  rw [List.nil_append, NFA.mem_acceptsFrom, NFA.mem_accepts]
  exact ⟨fun _ => ⟨point, point_mem_final, point_mem_evalFrom _ point_mem_initial w⟩,
    fun _ => ⟨point, point_mem_final, point_mem_evalFrom _ rfl w⟩⟩

example : (loop.toNominalAutomaton ℕ).IsNonGuessing := by
  have hsupp : ∀ q : loop.states.Carrier ℕ, supp (Atom := ℕ) q = ∅ := fun q =>
    supp_eq_empty_of_equivariant fun _ => loop_state_eq _ _
  refine ⟨fun q₀ _ => hsupp q₀, fun q a q' _ => ?_⟩
  rw [hsupp q']
  exact Finset.empty_subset _

/-! ### An automaton without initial states -/

-- Without initial orbits, `loop`'s variant accepts the empty language.
example : (({ loop with initial := [] } : EncodedNominalAutomaton).toNominalAutomaton ℕ).language =
    0 :=
  NominalAutomaton.language_eq_zero_of_initial_eq_empty _
    (Set.eq_empty_of_forall_notMem fun q hq => by
      change (q.1 : ℕ) ∈ ([] : List ℕ) at hq
      simp at hq)

end Cslib.Automata.NominalAutomataTests
