/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.TheoryOfComputation.CounterNetsDefs
public import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring

/-!
# Determinization notions for one-counter nets

A one-counter net is a counter net with one counter (`CounterNet α Q 1`): a finite automaton whose
transitions change a natural-number counter by integer amounts and never test it for zero, a
transition being enabled only when the counter stays nonnegative. Its language depends on the
initial value of the counter. This module defines the language `CounterNet.languageFrom` of a
counter net from a given initial counter vector, proves that it grows with the initial counters,
defines the four determinization notions of one-counter nets and proves the implications between
them.

## Main definitions

* `CounterNet.languageFrom A c`: the words with a run from an initial state with counter vector `c`
  to an accepting state.
* `CounterNet.ZeroDeterminizable`, `CounterNet.ExistsDeterminizable`,
  `CounterNet.ForallDeterminizable` and `CounterNet.UniformlyDeterminizable`.

## Main statements

* `CounterNet.languageFrom_mono`: the language grows with the initial counters.
* `CounterNet.UniformlyDeterminizable.forallDeterminizable`,
  `CounterNet.ForallDeterminizable.zeroDeterminizable` and
  `CounterNet.ZeroDeterminizable.existsDeterminizable`: the implications between the notions.

## Implementation notes

* The nets are the library's counter nets `CounterNet` with one counter, and deterministic nets are
  the library's `CounterNet.IsDeterministic`: one initial state and at most one transition for each
  state and letter. The library's nets have a finite set of initial states, where the source's
  one-counter nets have one; the language from an initial counter reads the same for a set. From
  the zero vector it is the library's `CounterNet.language`.
* The library's one-counter automata `Cslib.Decidability.OneCounterAutomaton` are not used: they
  have silent transitions and accept only at one exact final configuration, while a one-counter net
  reads a letter in every transition and accepts in any accepting state with any counter value.
* Counter values are vectors `Fin 1 → ℕ`, as in `CounterNet`: the initial counter $c$ is the vector
  `fun _ => c`.
* In a determinization notion, the deterministic net has its states in a finite type in `Type`.
* The source states the implications between the notions without proof.

## References

* S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, 33rd International Conference
  on Concurrency Theory (CONCUR 2022), LIPIcs 243, 2022, Article No. 18, pp. 18:1–18:23,
  https://doi.org/10.4230/LIPIcs.CONCUR.2022.18 (Sections 1–3).
-/

public section

set_option autoImplicit false

namespace Cslib.CounterNetsWanted

namespace CounterNet

variable {α Q : Type*} [Finite α] [Finite Q] {k : ℕ}

/-- **Language of a counter net from an initial counter vector.** For a counter net $\mathcal A$
with $k$ counters and a vector $\mathbf c \in \mathbb N^k$, $\mathcal L(\mathcal A, \mathbf c)$ is
the set of words $w$ with a run of $\mathcal A$ on $w$ that starts in an initial state with counter
vector $\mathbf c$ and ends in an accepting state. A run never takes a counter below $0$. For one
counter and $\mathbf c = (c)$ this is the language $\mathcal L(\mathcal A, c)$ of the source.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 2, pp. 18:3–18:4, where it is
defined for one counter and one initial state. -/
def languageFrom (A : CounterNet α Q k) (c : Fin k → ℕ) : Language α :=
  {w | ∃ cfgs, A.IsRun w cfgs ∧
    (∃ (q₀ : Q) (v₀ : Fin k → ℕ), cfgs.head? = some (q₀, v₀) ∧ q₀ ∈ A.init ∧ v₀ = c) ∧
    (∃ (qₙ : Q) (vₙ : Fin k → ℕ), cfgs.getLast? = some (qₙ, vₙ) ∧ qₙ ∈ A.final)}

/-- **Membership in the language from an initial counter vector.** A word is in
$\mathcal L(\mathcal A, \mathbf c)$ exactly when some run of $\mathcal A$ on it starts in an initial
state with counter vector $\mathbf c$ and ends in an accepting state.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 2, pp. 18:3–18:4. -/
theorem mem_languageFrom_iff (A : CounterNet α Q k) (c : Fin k → ℕ) (w : List α) :
    w ∈ A.languageFrom c ↔ ∃ cfgs, A.IsRun w cfgs ∧
      (∃ (q₀ : Q) (v₀ : Fin k → ℕ), cfgs.head? = some (q₀, v₀) ∧ q₀ ∈ A.init ∧ v₀ = c) ∧
      (∃ (qₙ : Q) (vₙ : Fin k → ℕ), cfgs.getLast? = some (qₙ, vₙ) ∧ qₙ ∈ A.final) :=
  Iff.rfl

/-- Adding a fixed vector to every counter vector of a run gives a run. -/
private theorem isRun_map_add (A : CounterNet α Q k) (d : Fin k → ℕ) {w : List α}
    {cfgs : List (Q × (Fin k → ℕ))} (h : A.IsRun w cfgs) :
    A.IsRun w (cfgs.map fun x => (x.1, x.2 + d)) := by
  induction h with
  | single x => exact IsRun.single _
  | @step w cfgs p q u v σ hδ _ ih =>
    have hd : vecDiff (v + d) (u + d) = vecDiff v u := by
      funext j
      simp only [vecDiff, Pi.add_apply, Nat.cast_add]
      ring
    have hδ' : (p, σ, vecDiff (v + d) (u + d), q) ∈ A.trans := by
      rw [hd]
      exact hδ
    simp only [List.map_cons] at ih ⊢
    exact IsRun.step hδ' ih

/-- **The language grows with the initial counters.** For a counter net $\mathcal A$ and counter
vectors $\mathbf c \le \mathbf c'$ (coordinatewise), $\mathcal L(\mathcal A, \mathbf c) \subseteq
\mathcal L(\mathcal A, \mathbf c')$.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 2, p. 18:4, where it is
stated for one counter and one initial state. -/
theorem languageFrom_mono (A : CounterNet α Q k) {c c' : Fin k → ℕ} (h : c ≤ c') :
    A.languageFrom c ≤ A.languageFrom c' := by
  intro w hw
  obtain ⟨cfgs, hrun, ⟨q₀, v₀, hhead, hq₀, hv₀⟩, ⟨qₙ, vₙ, hlast, hqₙ⟩⟩ := hw
  rw [hv₀] at hhead
  refine ⟨cfgs.map fun x => (x.1, x.2 + (c' - c)), isRun_map_add A _ hrun,
    ⟨q₀, c', ?_, hq₀, rfl⟩, ⟨qₙ, vₙ + (c' - c), ?_, hqₙ⟩⟩
  · rw [List.head?_map, hhead]
    change some (q₀, c + (c' - c)) = some (q₀, c')
    congr 2
    funext j
    have hj : c j ≤ c' j := h j
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  · rw [List.getLast?_map, hlast]
    rfl

open Classical in
/-- The net that, started with counters $0$, accepts the words that `D` accepts from `c`: its only
initial state is `none`, it has a transition `(none, σ, e + c, some q)` for each transition
`(q₀, σ, e, q)` of `D` from an initial state `q₀`, and it keeps each transition of `D` on the
states `some q`. Its accepting states are `some q` for the accepting states `q` of `D`, and `none`
when some initial state of `D` is accepting. -/
private noncomputable def shift (D : CounterNet α Q k) (c : Fin k → ℕ) :
    CounterNet α (Option Q) k where
  init := {none}
  final := D.final.image some ∪ if (D.init ∩ D.final).Nonempty then {none} else ∅
  trans := D.trans.image (fun t => (some t.1, t.2.1, t.2.2.1, some t.2.2.2)) ∪
    (D.trans.filter fun t => t.1 ∈ D.init).image
      (fun t => (none, t.2.1, t.2.2.1 + fun j => (c j : ℤ), some t.2.2.2))

private theorem mem_shift_trans {D : CounterNet α Q k} {c : Fin k → ℕ} {p q : Option Q} {σ : α}
    {e : Fin k → ℤ} :
    (p, σ, e, q) ∈ (D.shift c).trans ↔
      (∃ p' q', p = some p' ∧ q = some q' ∧ (p', σ, e, q') ∈ D.trans) ∨
      (∃ q₀ q' e', p = none ∧ q = some q' ∧ q₀ ∈ D.init ∧ (q₀, σ, e', q') ∈ D.trans ∧
        e = e' + fun j => (c j : ℤ)) := by
  classical
  simp only [shift, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨⟨p₀, σ₀, e₀, q₀⟩, ht, he⟩ | ⟨⟨p₀, σ₀, e₀, q₀⟩, ⟨ht, hinit⟩, he⟩)
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact Or.inl ⟨p₀, q₀, rfl, rfl, ht⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact Or.inr ⟨p₀, q₀, e₀, rfl, rfl, hinit, ht, rfl⟩
  · rintro (⟨p', q', rfl, rfl, ht⟩ | ⟨q₀, q', e', rfl, rfl, hinit, ht, rfl⟩)
    · exact Or.inl ⟨(p', σ, e, q'), ht, rfl⟩
    · exact Or.inr ⟨(q₀, σ, e', q'), ⟨ht, hinit⟩, rfl⟩

private theorem some_mem_shift_final {D : CounterNet α Q k} {c : Fin k → ℕ} {q : Q} :
    some q ∈ (D.shift c).final ↔ q ∈ D.final := by
  classical
  simp only [shift, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨q', hq', h⟩ | h)
    · exact Option.some.inj h ▸ hq'
    · split_ifs at h <;> simp at h
  · exact fun h => Or.inl ⟨q, h, rfl⟩

private theorem none_mem_shift_final {D : CounterNet α Q k} {c : Fin k → ℕ} :
    none ∈ (D.shift c).final ↔ ∃ q ∈ D.init, q ∈ D.final := by
  classical
  simp only [shift, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨q', -, h⟩ | h)
    · cases h
    · split_ifs at h with hne
      · obtain ⟨q, hq⟩ := hne
        exact ⟨q, Finset.mem_of_mem_inter_left hq, Finset.mem_of_mem_inter_right hq⟩
      · simp at h
  · rintro ⟨q, hq, hf⟩
    right
    split_ifs with hne
    · exact Finset.mem_singleton_self _
    · exact absurd ⟨q, Finset.mem_inter.mpr ⟨hq, hf⟩⟩ hne

/-- The configuration of `shift` that stands for a configuration of the net. -/
private def liftCfg (x : Q × (Fin k → ℕ)) : Option Q × (Fin k → ℕ) := (some x.1, x.2)

private theorem isRun_shift_map {D : CounterNet α Q k} {c : Fin k → ℕ} {w : List α}
    {cfgs : List (Q × (Fin k → ℕ))} (h : D.IsRun w cfgs) :
    (D.shift c).IsRun w (cfgs.map liftCfg) := by
  induction h with
  | single x => exact IsRun.single _
  | @step w cfgs p q u v σ hδ _ ih =>
    simp only [List.map_cons, liftCfg] at ih ⊢
    exact IsRun.step (mem_shift_trans.mpr (Or.inl ⟨p, q, rfl, rfl, hδ⟩)) ih

private theorem exists_isRun_of_isRun_shift {D : CounterNet α Q k} {c : Fin k → ℕ} {w : List α}
    {cfgs : List (Option Q × (Fin k → ℕ))} (h : (D.shift c).IsRun w cfgs) :
    ∀ {p : Q} {u : Fin k → ℕ}, cfgs.head? = some (some p, u) →
      ∃ cfgs', cfgs = cfgs'.map liftCfg ∧ D.IsRun w cfgs' := by
  induction h with
  | single x =>
    intro p u hx
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    exact ⟨[(p, u)], rfl, IsRun.single _⟩
  | @step w cfgs p q u v σ hδ _ ih =>
    intro p' u' hx
    simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨hp, hu⟩ := hx
    rw [hp, hu] at hδ
    rw [hp, hu]
    rcases mem_shift_trans.mp hδ with ⟨p₀, q₀, hp₀, hq₀, ht⟩ | ⟨q₀, q', e', hp₀, -, -, -, -⟩
    · have hp' : p' = p₀ := Option.some.inj hp₀
      rw [← hp'] at ht
      rw [hq₀] at ih ⊢
      obtain ⟨rest, hrest, hrun⟩ := ih (p := q₀) (u := v) rfl
      rcases rest with _ | ⟨⟨r₁, r₂⟩, rest'⟩
      · simp at hrest
      · simp only [List.map_cons, liftCfg, List.cons.injEq, Prod.mk.injEq,
          Option.some.injEq] at hrest
        obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hrest
        rw [← h₁, ← h₂] at hrun
        rw [h₃]
        exact ⟨(p', u') :: (q₀, v) :: rest', rfl, IsRun.step ht hrun⟩
    · cases hp₀

private theorem vecDiff_shift (v : Fin k → ℕ) (c : Fin k → ℕ) :
    vecDiff v 0 = vecDiff v c + fun j => (c j : ℤ) := by
  funext j
  simp only [vecDiff, Pi.zero_apply, Nat.cast_zero, sub_zero, Pi.add_apply]
  ring

private theorem languageFrom_shift (D : CounterNet α Q k) (c : Fin k → ℕ) :
    (D.shift c).languageFrom 0 = D.languageFrom c := by
  ext w
  constructor
  · rintro ⟨cfgs, hrun, ⟨q₀, v₀, hhead, hq₀, rfl⟩, ⟨qₙ, vₙ, hlast, hqₙ⟩⟩
    have hq₀' : q₀ = none := Finset.mem_singleton.mp hq₀
    subst hq₀'
    cases hrun with
    | single x =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
      obtain ⟨hq, -⟩ := hlast
      rw [← hq] at hqₙ
      obtain ⟨q, hq', hf⟩ := none_mem_shift_final.mp hqₙ
      exact ⟨[(q, c)], IsRun.single _, ⟨q, c, rfl, hq', rfl⟩, ⟨q, c, rfl, hf⟩⟩
    | @step w' cfgs' p q u v σ hδ hrun' =>
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      obtain ⟨hp, hu⟩ := hhead
      rw [hp, hu] at hδ
      rcases mem_shift_trans.mp hδ with ⟨p₀, -, hp₀, -, -⟩ | ⟨q₁, q', e', -, hq, hinit, ht, he⟩
      · cases hp₀
      · rw [hq] at hrun' hlast
        obtain ⟨rest, hrest, hrunD⟩ := exists_isRun_of_isRun_shift hrun' (p := q') (u := v) rfl
        rcases rest with _ | ⟨⟨r₁, r₂⟩, rest'⟩
        · simp at hrest
        · simp only [List.map_cons, liftCfg, List.cons.injEq, Prod.mk.injEq,
            Option.some.injEq] at hrest
          obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hrest
          rw [← h₁, ← h₂] at hrunD
          rw [h₃, List.getLast?_cons_cons] at hlast
          have hlast' : (((q', v) :: rest').getLast?).map liftCfg = some (qₙ, vₙ) := by
            rw [← List.getLast?_map]
            exact hlast
          obtain ⟨⟨rₙ, wₙ⟩, hr, hlift⟩ := Option.map_eq_some_iff.mp hlast'
          simp only [liftCfg, Prod.mk.injEq] at hlift
          obtain ⟨hq', -⟩ := hlift
          rw [← hq'] at hqₙ
          have he' : vecDiff v c = e' := by
            have h₁ := vecDiff_shift v c
            rw [he] at h₁
            exact (add_right_cancel h₁).symm
          have ht' : (q₁, σ, vecDiff v c, q') ∈ D.trans := by
            rw [he']
            exact ht
          refine ⟨(q₁, c) :: (q', v) :: rest', IsRun.step ht' hrunD, ⟨q₁, c, rfl, hinit, rfl⟩,
            ⟨rₙ, wₙ, ?_, some_mem_shift_final.mp hqₙ⟩⟩
          rw [List.getLast?_cons_cons]
          exact hr
  · rintro ⟨cfgs, hrun, ⟨q₀, v₀, hhead, hq₀, hv₀⟩, ⟨qₙ, vₙ, hlast, hqₙ⟩⟩
    rw [hv₀] at hhead
    cases hrun with
    | single x =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
      obtain ⟨hq, -⟩ := hlast
      rw [← hq] at hqₙ
      exact ⟨[(none, 0)], IsRun.single _, ⟨none, 0, rfl, Finset.mem_singleton_self _, rfl⟩,
        ⟨none, 0, rfl, none_mem_shift_final.mpr ⟨q₀, hq₀, hqₙ⟩⟩⟩
    | @step w' cfgs' p q u v σ hδ hrun' =>
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      obtain ⟨hp, hu⟩ := hhead
      rw [hp, hu] at hδ
      rw [List.getLast?_cons_cons] at hlast
      have hlift : (D.shift c).IsRun w' ((some q, v) :: cfgs'.map liftCfg) :=
        isRun_shift_map hrun'
      have hδ' : (none, σ, vecDiff v 0, some q) ∈ (D.shift c).trans :=
        mem_shift_trans.mpr (Or.inr ⟨q₀, q, vecDiff v c, rfl, rfl, hq₀, hδ, vecDiff_shift v c⟩)
      refine ⟨(none, 0) :: (some q, v) :: cfgs'.map liftCfg, IsRun.step hδ' hlift,
        ⟨none, 0, rfl, Finset.mem_singleton_self _, rfl⟩,
        ⟨some qₙ, vₙ, ?_, some_mem_shift_final.mpr hqₙ⟩⟩
      rw [List.getLast?_cons_cons]
      change (List.map liftCfg ((q, v) :: cfgs')).getLast? = some (some qₙ, vₙ)
      rw [List.getLast?_map, hlast]
      rfl

private theorem isDeterministic_shift {D : CounterNet α Q k} (hD : D.IsDeterministic)
    (c : Fin k → ℕ) : (D.shift c).IsDeterministic := by
  obtain ⟨hinit, htrans⟩ := hD
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hinit
  refine ⟨Finset.card_singleton _, ?_⟩
  intro p σ e₁ q₁ e₂ q₂ h₁ h₂
  rcases mem_shift_trans.mp h₁ with
      ⟨p₁, q₁', hp₁, hq₁, ht₁⟩ | ⟨r₁, q₁', e₁', hp₁, hq₁, hr₁, ht₁, he₁⟩ <;>
    rcases mem_shift_trans.mp h₂ with
      ⟨p₂, q₂', hp₂, hq₂, ht₂⟩ | ⟨r₂, q₂', e₂', hp₂, hq₂, hr₂, ht₂, he₂⟩
  · rw [hp₁] at hp₂
    have h₁₂ : p₁ = p₂ := Option.some.inj hp₂
    rw [← h₁₂] at ht₂
    have h := htrans p₁ σ e₁ q₁' e₂ q₂' ht₁ ht₂
    rw [hq₁, hq₂]
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, congrArg some h.2⟩
  · rw [hp₁] at hp₂
    cases hp₂
  · rw [hp₁] at hp₂
    cases hp₂
  · rw [hs₀, Finset.mem_singleton] at hr₁ hr₂
    rw [hr₁] at ht₁
    rw [hr₂] at ht₂
    have h := htrans s₀ σ e₁' q₁' e₂' q₂' ht₁ ht₂
    simp only [Prod.mk.injEq] at h
    rw [hq₁, hq₂, he₁, he₂, h.1, h.2]

/-- **0-determinizable one-counter net.** A one-counter net $\mathcal A$ is *0-determinizable* if
some deterministic one-counter net $\mathcal D$ over the same alphabet has
$\mathcal L(\mathcal A, 0) = \mathcal L(\mathcal D, 0)$.

The source's one-counter nets have one initial state; here $\mathcal A$ may have several, a
generalization.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 1, p. 18:2. -/
def ZeroDeterminizable (A : CounterNet α Q 1) : Prop :=
  ∃ (P : Type) (_ : Finite P) (D : CounterNet α P 1), D.IsDeterministic ∧
    A.languageFrom (fun _ => 0) = D.languageFrom (fun _ => 0)

/-- **0-determinizability unfolded.** A one-counter net is 0-determinizable exactly when some
deterministic one-counter net over the same alphabet, with states in a finite type, has the same
language from counter $0$.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 1, p. 18:2. -/
theorem zeroDeterminizable_iff (A : CounterNet α Q 1) :
    A.ZeroDeterminizable ↔
      ∃ (P : Type) (_ : Finite P) (D : CounterNet α P 1), D.IsDeterministic ∧
        A.languageFrom (fun _ => 0) = D.languageFrom (fun _ => 0) :=
  Iff.rfl

/-- **∃-determinizable one-counter net.** A one-counter net $\mathcal A$ is *∃-determinizable* if
for some $c \in \mathbb N$ some deterministic one-counter net $\mathcal D$ over the same alphabet
has $\mathcal L(\mathcal A, c) = \mathcal L(\mathcal D, 0)$.

The source's one-counter nets have one initial state; here $\mathcal A$ may have several, a
generalization.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 1, p. 18:2. -/
def ExistsDeterminizable (A : CounterNet α Q 1) : Prop :=
  ∃ c : ℕ, ∃ (P : Type) (_ : Finite P) (D : CounterNet α P 1), D.IsDeterministic ∧
    A.languageFrom (fun _ => c) = D.languageFrom (fun _ => 0)

/-- **∃-determinizability unfolded.** A one-counter net is ∃-determinizable exactly when for some
$c \in \mathbb N$ some deterministic one-counter net over the same alphabet, with states in a
finite type, has from counter $0$ the language of the net from counter $c$.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 1, p. 18:2. -/
theorem existsDeterminizable_iff (A : CounterNet α Q 1) :
    A.ExistsDeterminizable ↔
      ∃ c : ℕ, ∃ (P : Type) (_ : Finite P) (D : CounterNet α P 1), D.IsDeterministic ∧
        A.languageFrom (fun _ => c) = D.languageFrom (fun _ => 0) :=
  Iff.rfl

/-- **∀-determinizable one-counter net.** A one-counter net $\mathcal A$ is *∀-determinizable* if
for every $c \in \mathbb N$ some deterministic one-counter net $\mathcal D$ over the same alphabet
has $\mathcal L(\mathcal A, c) = \mathcal L(\mathcal D, 0)$.

The source's one-counter nets have one initial state; here $\mathcal A$ may have several, a
generalization.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 1, p. 18:2. -/
def ForallDeterminizable (A : CounterNet α Q 1) : Prop :=
  ∀ c : ℕ, ∃ (P : Type) (_ : Finite P) (D : CounterNet α P 1), D.IsDeterministic ∧
    A.languageFrom (fun _ => c) = D.languageFrom (fun _ => 0)

/-- **∀-determinizability unfolded.** A one-counter net is ∀-determinizable exactly when for every
$c \in \mathbb N$ some deterministic one-counter net over the same alphabet, with states in a
finite type, has from counter $0$ the language of the net from counter $c$.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 1, p. 18:2. -/
theorem forallDeterminizable_iff (A : CounterNet α Q 1) :
    A.ForallDeterminizable ↔
      ∀ c : ℕ, ∃ (P : Type) (_ : Finite P) (D : CounterNet α P 1), D.IsDeterministic ∧
        A.languageFrom (fun _ => c) = D.languageFrom (fun _ => 0) :=
  Iff.rfl

/-- **Uniformly determinizable one-counter net.** A one-counter net $\mathcal A$ is *uniformly
determinizable* if some deterministic one-counter net $\mathcal D$ over the same alphabet has
$\mathcal L(\mathcal A, c) = \mathcal L(\mathcal D, c)$ for every $c \in \mathbb N$.

The source's one-counter nets have one initial state; here $\mathcal A$ may have several, a
generalization.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 1, p. 18:2. -/
def UniformlyDeterminizable (A : CounterNet α Q 1) : Prop :=
  ∃ (P : Type) (_ : Finite P) (D : CounterNet α P 1), D.IsDeterministic ∧
    ∀ c : ℕ, A.languageFrom (fun _ => c) = D.languageFrom (fun _ => c)

/-- **Uniform determinizability unfolded.** A one-counter net is uniformly determinizable exactly
when some deterministic one-counter net over the same alphabet, with states in a finite type, has
the same language as the net from every counter $c \in \mathbb N$.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Section 1, p. 18:2. -/
theorem uniformlyDeterminizable_iff (A : CounterNet α Q 1) :
    A.UniformlyDeterminizable ↔
      ∃ (P : Type) (_ : Finite P) (D : CounterNet α P 1), D.IsDeterministic ∧
        ∀ c : ℕ, A.languageFrom (fun _ => c) = D.languageFrom (fun _ => c) :=
  Iff.rfl

/-- **A uniformly determinizable one-counter net is ∀-determinizable.**

The source states it for one-counter nets with one initial state; for several it is derived here.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Observation 1, p. 18:4, stated there
for nets with one initial state. -/
theorem UniformlyDeterminizable.forallDeterminizable {A : CounterNet α Q 1}
    (h : A.UniformlyDeterminizable) : A.ForallDeterminizable := by
  obtain ⟨P, _, D, hD, hL⟩ := h
  intro c
  refine ⟨Option P, inferInstance, D.shift (fun _ => c), isDeterministic_shift hD _, ?_⟩
  rw [hL c]
  exact (languageFrom_shift D _).symm

/-- **A ∀-determinizable one-counter net is 0-determinizable.**

The source states it for one-counter nets with one initial state; for several it is derived here.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Observation 1, p. 18:4, stated there
for nets with one initial state. -/
theorem ForallDeterminizable.zeroDeterminizable {A : CounterNet α Q 1}
    (h : A.ForallDeterminizable) : A.ZeroDeterminizable :=
  h 0

/-- **A 0-determinizable one-counter net is ∃-determinizable.**

The source states it for one-counter nets with one initial state; for several it is derived here.

Source: S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, CONCUR 2022, LIPIcs 243,
Article No. 18, https://doi.org/10.4230/LIPIcs.CONCUR.2022.18, Observation 1, p. 18:4, stated there
for nets with one initial state. -/
theorem ZeroDeterminizable.existsDeterminizable {A : CounterNet α Q 1}
    (h : A.ZeroDeterminizable) : A.ExistsDeterminizable :=
  ⟨0, h⟩

end CounterNet

end Cslib.CounterNetsWanted
