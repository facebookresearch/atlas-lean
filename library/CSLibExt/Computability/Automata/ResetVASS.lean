/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.VASS.Basic
public import MathlibExt.TheoryOfComputation.CounterNets

/-!
# Reset vector addition systems with states

A transition reads a whole word. A run therefore carries a list of words, whose concatenation
is the input. In particular, a run on the empty input may take several steps.
-/

@[expose] public section

namespace Cslib.Automata

open CounterNetsWanted

/-- A reset vector addition system with states has a finite alphabet and finite control,
an initial state, a set of final states and a finite table of edges. Each edge names its
source, input word (possibly empty), one of the $d$ counters, an operation and its target.
Index $i$ represents counter $i+1$. The operations are the signed additions $-1,0,1$
and an unconditional reset to zero, represented by `none`. Dimension zero is allowed.

Source: R. S. Thinniyam and G. Zetzsche, [Regular Separability and Intersection Emptiness
are Independent Problems](https://arxiv.org/html/1908.04038v1), FSTTCS 2019,
[published proceedings version](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51).
ArXiv:1908.04038v1, Section 4, “Reset Vector Addition Systems” before Theorem 4.1
(not read; unverified). -/
structure ResetVASS (α Q : Type*) [Finite α] [Finite Q] (d : ℕ) where
  /-- The initial control state. -/
  init : Q
  /-- States accepting with any counter values. -/
  final : Set Q
  /-- The edges, with signed additions represented by `some`. -/
  transitions : Finset (Q × List α × Fin d × Option (Set.Icc (-1 : ℤ) 1) × Q)

namespace ResetVASS

variable {α Q : Type*} [Finite α] [Finite Q] {d : ℕ} (M : ResetVASS α Q d)

/-- In a configuration consisting of a state and $d$ natural counters, a listed edge reads
its word and changes only its chosen counter. A reset always sets it to zero. A signed
addition is enabled exactly when the result is nonnegative.

Source: R. S. Thinniyam and G. Zetzsche, [Regular Separability and Intersection Emptiness
are Independent Problems](https://arxiv.org/html/1908.04038v1), FSTTCS 2019,
[published proceedings version](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51).
ArXiv:1908.04038v1, Section 4, “Reset Vector Addition Systems” before Theorem 4.1
(not read; unverified). -/
def toLTS : LTS (VASS.Config Q d) (List α) where
  Tr x u y := ∃ i op, (x.1, u, i, op, y.1) ∈ M.transitions ∧
    match op with
    | none => y.2 = Function.update x.2 i 0
    | some z => CounterNet.vecDiff y.2 x.2 = Pi.single i z.val

/-- The language of a reset VASS consists of the concatenated edge labels of all finite runs
from the initial state with all counters zero to any configuration whose state is final.
Both the empty run and edges labelled by the empty word are allowed.

Source: R. S. Thinniyam and G. Zetzsche, [Regular Separability and Intersection Emptiness
are Independent Problems](https://arxiv.org/html/1908.04038v1), FSTTCS 2019,
[published proceedings version](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51).
ArXiv:1908.04038v1, Section 4, “Reset Vector Addition Systems” before Theorem 4.1
(not read; unverified). -/
def language : Language α :=
  {w | ∃ us y, M.toLTS.MTr (M.init, 0) us y ∧ y.1 ∈ M.final ∧ us.flatten = w}

/-- A step reads the listed word, preserves the other counters and either sets the indicated
counter to zero or adds the indicated integer to it. The target counter is natural, so a
decrement from zero cannot take a step. -/
theorem tr_iff {x y : VASS.Config Q d} {u : List α} :
    M.toLTS.Tr x u y ↔ ∃ i op, (x.1, u, i, op, y.1) ∈ M.transitions ∧
      (∀ j, j ≠ i → y.2 j = x.2 j) ∧
      match op with
      | none => y.2 i = 0
      | some z => (y.2 i : ℤ) = x.2 i + z.val := by
  refine exists_congr fun i => exists_congr fun op => and_congr_right fun _ => ?_
  cases op with
  | none =>
    change y.2 = Function.update x.2 i 0 ↔ _ ∧ y.2 i = 0
    exact Function.eq_update_iff.trans and_comm
  | some z =>
    change CounterNet.vecDiff y.2 x.2 = Pi.single i z.val ↔ _ ∧ (y.2 i : ℤ) = x.2 i + z.val
    constructor
    · intro h
      constructor
      · intro j hj
        have he := congrFun h j
        simp [CounterNet.vecDiff, hj] at he
        omega
      · have he := congrFun h i
        simp [CounterNet.vecDiff] at he
        omega
    · rintro ⟨ho, hi⟩
      funext j
      by_cases h : j = i
      · subst j; simp [CounterNet.vecDiff, hi]
      · simp [CounterNet.vecDiff, h, ho j h]

/-- The empty run accepts the empty word whenever the initial state is final. -/
theorem nil_mem_language (h : M.init ∈ M.final) : [] ∈ M.language :=
  ⟨[], (M.init, 0), .refl, h, rfl⟩

/-- A zero-dimensional reset VASS has no edges, since every edge needs a counter index. -/
theorem transitions_eq_empty_of_dim_zero (A : ResetVASS α Q 0) : A.transitions = ∅ :=
  Finset.eq_empty_of_isEmpty A.transitions

/-- At dimension zero a word is accepted exactly when it is empty and the initial state
is final. -/
theorem mem_language_zero_iff (A : ResetVASS α Q 0) {w : List α} :
    w ∈ A.language ↔ w = [] ∧ A.init ∈ A.final := by
  constructor
  · rintro ⟨us, y, hr, hf, rfl⟩
    cases hr with
    | refl => exact ⟨rfl, hf⟩
    | stepL ht _ =>
      obtain ⟨i, _⟩ := ht
      exact Fin.elim0 i
  · rintro ⟨rfl, h⟩
    exact A.nil_mem_language h

/-- The class $\mathcal R$ over the finite alphabet $\alpha$ consists of the languages
of reset VASS with any finite number of states and any natural dimension.

Source: R. S. Thinniyam and G. Zetzsche, [Regular Separability and Intersection Emptiness
are Independent Problems](https://arxiv.org/html/1908.04038v1), FSTTCS 2019,
[published proceedings version](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51).
ArXiv:1908.04038v1, Section 4, “Reset Vector Addition Systems” before Theorem 4.1
(not read; unverified). -/
def languages (α : Type*) [Finite α] : Set (Language α) :=
  {L | ∃ n d, ∃ A : ResetVASS α (Fin n) d, A.language = L}

/-- Every reset VASS over finite states presents a member of $\mathcal R$. Numbering the
states by a finite initial segment preserves the language. -/
theorem language_mem_languages : M.language ∈ languages α := by
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let f : VASS.Config Q d ≃ VASS.Config (Fin (Fintype.card Q)) d :=
    e.prodCongr (Equiv.refl _)
  let A : ResetVASS α (Fin (Fintype.card Q)) d :=
    { init := e M.init
      final := e.symm ⁻¹' M.final
      transitions := M.transitions.map (e.prodCongr ((Equiv.refl _).prodCongr
        ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr e)))).toEmbedding }
  have step (x y : VASS.Config Q d) (u : List α) :
      M.toLTS.Tr x u y ↔ A.toLTS.Tr (f x) u (f y) := by
    simp only [A, f, toLTS, Finset.mem_map_equiv, Equiv.prodCongr_apply,
      Prod.map, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply]
  have run (us : List (List α)) (x y : VASS.Config Q d) :
      M.toLTS.MTr x us y ↔ A.toLTS.MTr (f x) us (f y) := by
    induction us generalizing x with
    | nil => simp only [LTS.MTr.nil_iff, f.injective.eq_iff]
    | cons u us ih =>
      rw [LTS.MTr.cons_iff, LTS.MTr.cons_iff]
      exact f.exists_congr fun z => and_congr (step x z u) (ih z)
  refine ⟨_, d, A, ?_⟩
  ext w
  symm
  refine exists_congr fun us => f.exists_congr fun y => ?_
  refine and_congr (run us (M.init, 0) y) (and_congr ?_ Iff.rfl)
  simp [A, f]

/-- A reset VASS with only single-letter additive edges has the language of any counter net
with the same sole initial state and final states whose transitions are exactly those edges
with each addition written as an effect vector supported on the chosen counter. -/
theorem language_eq_counterNet (N : CounterNet α Q d)
    (hinit : N.init = {M.init}) (hfinal : (N.final : Set Q) = M.final)
    (hedges : ∀ p u i o q, (p, u, i, o, q) ∈ M.transitions → ∃ a z, u = [a] ∧ o = some z)
    (htable : ∀ p a v q, (p, a, v, q) ∈ N.trans ↔
      ∃ i z, (p, [a], i, some z, q) ∈ M.transitions ∧ v = Pi.single i z.val) :
    M.language = N.language := by
  have forward {x y : VASS.Config Q d} {us : List (List α)} (h : M.toLTS.MTr x us y) :
      ∃ cs, N.IsRun us.flatten (x :: cs) ∧ (x :: cs).getLast? = some y := by
    induction h with
    | refl => exact ⟨[], .single _, rfl⟩
    | @stepL x u y us z step _ ih =>
      obtain ⟨i, o, he, hv⟩ := step
      obtain ⟨a, δ, rfl, rfl⟩ := hedges _ _ _ _ _ he
      obtain ⟨cs, hr, hl⟩ := ih
      exact ⟨y :: cs, .step ((htable _ _ _ _).mpr ⟨i, δ, he, hv⟩) hr, hl⟩
  have backward {w cs} (h : N.IsRun w cs) : ∀ x y : VASS.Config Q d,
      cs.head? = some x → cs.getLast? = some y →
      ∃ us, M.toLTS.MTr x us y ∧ us.flatten = w := by
    induction h with
    | single c =>
      intro x y hx hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact ⟨[], .refl, rfl⟩
    | @step w cs p q v v' a he _ ih =>
      intro x y hx hy
      obtain rfl := Option.some.inj hx
      obtain ⟨i, δ, ht, hv⟩ := (htable _ _ _ _).mp he
      obtain ⟨us, hr, rfl⟩ := ih (q, v') y rfl hy
      exact ⟨[a] :: us, .stepL ⟨i, some δ, ht, hv⟩ hr, rfl⟩
  ext w
  constructor
  · rintro ⟨us, y, hr, hf, rfl⟩
    obtain ⟨cs, hcs, hl⟩ := forward hr
    rw [← hfinal] at hf
    exact ⟨_ :: cs, hcs, ⟨M.init, 0, rfl, by simp [hinit], rfl⟩, y.1, y.2, hl, hf⟩
  · rintro ⟨cs, hr, ⟨p, v, hx, hp, rfl⟩, q, v', hy, hq⟩
    rw [hinit, Finset.mem_singleton] at hp
    subst p
    obtain ⟨us, hu, hw⟩ := backward hr _ _ hx hy
    exact ⟨us, (q, v'), hu, hfinal ▸ (show q ∈ (N.final : Set Q) from hq), hw⟩

end ResetVASS

end Cslib.Automata
