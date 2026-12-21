/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Data.Finset.Prod

/-!
# Zero-dimensional counter nets and regular languages

A `0`-dimensional counter net is a nondeterministic finite automaton, so a
language over a finite alphabet is accepted by some `0`-counter net if and only
if it is regular. This module defines the counter-net model (`CounterNet`, with
runs, accepting runs and the accepted language) and proves this correspondence
(`isRegular_iff_exists_zeroCN_language`): one direction passes through the
underlying NFA and Mathlib's subset construction (`NFA.toDFA`), and the other
turns a DFA into a `0`-counter net with the same states and steps.

Source: Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun,
"Dimension-Minimality and Primality of Counter Nets", in *Foundations of
Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in
Computer Science, Springer, 2024, pp. 229–249,
https://doi.org/10.1007/978-3-031-57231-9_11; read in arXiv:2307.14492v2:
Section 1 and Remark 1 (the result), Section 2 (counter nets, runs and languages).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CounterNetsWanted

/-- A `k`-dimensional counter net (`k`-CN): a tuple `𝒜 = (Σ, Q, Q₀, δ, F)`
with a finite alphabet `Σ`, a finite set `Q` of states, initial states
`Q₀ ⊆ Q`, accepting states `F ⊆ Q` and a finite set of transitions
`δ ⊆ Q × Σ × ℤ^k × Q`. The vector `𝐞` of a transition `(p, σ, 𝐞, q)`
is its *effect*. -/
structure CounterNet (α : Type*) (Q : Type*) (k : ℕ) [Finite α] [Finite Q] where
  /-- The set `Q₀` of initial states. -/
  init : Finset Q
  /-- The set `F` of accepting states. -/
  final : Finset Q
  /-- The finite transition set `δ ⊆ Q × Σ × ℤ^k × Q`. -/
  trans : Finset (Q × α × (Fin k → ℤ) × Q)

namespace CounterNet

/-- `vecDiff 𝐯' 𝐯` is the effect `𝐯' - 𝐯` of a step from `𝐯` to `𝐯'`: the coordinate-wise
difference of the two counter vectors, as integers. -/
def vecDiff {k : ℕ} (v u : Fin k → ℕ) : Fin k → ℤ :=
  fun j => (v j : ℤ) - (u j : ℤ)

/-- A *run* of a counter net on a word: a sequence of configurations
`(q, 𝐯) ∈ Q × ℕ^k`, one more than the number of letters, where each step
`(qᵢ₋₁, σᵢ, 𝐯ᵢ - 𝐯ᵢ₋₁, qᵢ)` is a transition. Since every vector lies in
`ℕ^k`, a transition can be taken only if no counter becomes negative. -/
inductive IsRun {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) : List α → List (Q × (Fin k → ℕ)) → Prop
  | single (c : Q × (Fin k → ℕ)) : IsRun A [] [c]
  | step {w : List α} {cfgs : List (Q × (Fin k → ℕ))} {p q : Q} {u v : Fin k → ℕ}
      {σ : α} (hδ : (p, σ, vecDiff v u, q) ∈ A.trans)
      (h : IsRun A w ((q, v) :: cfgs)) : IsRun A (σ :: w) ((p, u) :: (q, v) :: cfgs)

/-- A run is *accepting* when it starts in an initial state with all counters
zero and ends in an accepting state. -/
def IsAccepting {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (w : List α) (cfgs : List (Q × (Fin k → ℕ))) : Prop :=
  A.IsRun w cfgs ∧
    (∃ (q₀ : Q) (v₀ : Fin k → ℕ),
      cfgs.head? = some (q₀, v₀) ∧ q₀ ∈ A.init ∧ v₀ = 0) ∧
    (∃ (qₙ : Q) (vₙ : Fin k → ℕ),
      cfgs.getLast? = some (qₙ, vₙ) ∧ qₙ ∈ A.final)

/-- The *language* `L(𝒜) ⊆ Σ*` of a counter net: the set of words with an
accepting run. -/
def language {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) : Language α :=
  {w | ∃ cfgs, A.IsAccepting w cfgs}

/-- Every `0`-dimensional counter vector is `0`. -/
private theorem vec0_eq_zero (v : Fin 0 → ℕ) : v = 0 :=
  funext fun j => Fin.elim0 j

/-- Every `0`-dimensional effect vector is `0`. -/
private theorem eff0_eq_zero (e : Fin 0 → ℤ) : e = 0 :=
  funext fun j => Fin.elim0 j

/-- The effect of a step between `0`-dimensional vectors is `0`. -/
private theorem vecDiff_zero (v u : Fin 0 → ℕ) : vecDiff v u = 0 :=
  eff0_eq_zero _

/-- Inversion for runs over the empty word: the configuration list is a singleton. -/
private theorem isRun_nil_inv {α : Type*} {Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) {cfgs : List (Q × (Fin 0 → ℕ))} (h : A.IsRun [] cfgs) :
    ∃ c, cfgs = [c] := by
  cases h with
  | single c => exact ⟨c, rfl⟩

/-- Inversion for runs over a nonempty word: the configuration list splits into
its first two configurations and the rest, with a transition between the first two. -/
private theorem isRun_cons_inv {α : Type*} {Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) {a : α} {x : List α} {cfgs : List (Q × (Fin 0 → ℕ))}
    (h : A.IsRun (a :: x) cfgs) :
    ∃ p u q v rest, cfgs = (p, u) :: (q, v) :: rest ∧
      (p, a, vecDiff v u, q) ∈ A.trans ∧ A.IsRun x ((q, v) :: rest) := by
  cases h with
  | step hδ h' => exact ⟨_, _, _, _, _, rfl, hδ, h'⟩

/-- The nondeterministic finite automaton underlying a `0`-dimensional counter net:
the same states with the initial and accepting sets, and one step per transition
(the effect is always `0`). -/
private def cnToNFA {α : Type*} {Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) : NFA α Q where
  step := fun p σ => {q | ∃ e, (p, σ, e, q) ∈ A.trans}
  start := ↑A.init
  accept := ↑A.final

/-- Steps of the underlying NFA are the transitions of the counter net. -/
private theorem mem_cnToNFA_step {α : Type*} {Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) (p : Q) (σ : α) (q : Q) :
    q ∈ (cnToNFA A).step p σ ↔ ∃ e, (p, σ, e, q) ∈ A.trans :=
  Iff.rfl

/-- Initial states of the underlying NFA are the initial states of the net. -/
private theorem mem_cnToNFA_start {α : Type*} {Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) (q : Q) : q ∈ (cnToNFA A).start ↔ q ∈ A.init :=
  Iff.rfl

/-- Accepting states of the underlying NFA are the accepting states of the net. -/
private theorem mem_cnToNFA_accept {α : Type*} {Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) (q : Q) : q ∈ (cnToNFA A).accept ↔ q ∈ A.final :=
  Iff.rfl

/-- A state is reachable after reading `w` from `S` exactly when some run over `w`
starts in `S` and ends in that state. -/
private theorem mem_evalFrom_iff {α : Type*} {Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) (w : List α) :
    ∀ (S : Set Q) (t : Q), t ∈ (cnToNFA A).evalFrom S w ↔
      ∃ cfgs, A.IsRun w cfgs ∧ (∃ s₀ ∈ S, ∃ v₀, cfgs.head? = some (s₀, v₀)) ∧
        ∃ vₙ, cfgs.getLast? = some (t, vₙ) := by
  induction w with
  | nil =>
    intro S t
    constructor
    · intro ht
      exact ⟨[(t, 0)], IsRun.single _, ⟨t, ht, 0, rfl⟩, 0, rfl⟩
    · rintro ⟨cfgs, hrun, ⟨s₀, hs₀, v₀, hhead⟩, vₙ, hlast⟩
      obtain ⟨c, hc⟩ := isRun_nil_inv A hrun
      have h1 : c = (s₀, v₀) := by simpa [hc] using hhead
      have h2 : c = (t, vₙ) := by simpa [hc] using hlast
      have hst : s₀ = t := congrArg Prod.fst (h1.symm.trans h2)
      rwa [hst] at hs₀
  | cons a x ih =>
    intro S t
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨cfgs, hrun, ⟨s', hs', v', hhead⟩, vₙ, hlast⟩
      rw [NFA.mem_stepSet] at hs'
      obtain ⟨s₀, hs₀, hstep⟩ := hs'
      obtain ⟨e, he⟩ := (mem_cnToNFA_step A s₀ a s').mp hstep
      have hve : vecDiff v' 0 = e := (vecDiff_zero v' 0).trans (eff0_eq_zero e).symm
      cases x with
      | nil =>
        obtain ⟨c, hc⟩ := isRun_nil_inv A hrun
        have hc' : c = (s', v') := by simpa [hc] using hhead
        subst hc'
        subst hc
        refine ⟨(s₀, 0) :: (s', v') :: [], IsRun.step ?hδ (IsRun.single _),
          ⟨s₀, hs₀, 0, rfl⟩, vₙ, ?hlast'⟩
        · rwa [hve]
        · simpa [List.getLast?_cons_cons] using hlast
      | cons a' x' =>
        obtain ⟨p, u, q, v, rest, hcfgs, hδ', h⟩ := isRun_cons_inv A hrun
        have hpu : (p, u) = (s', v') := by simpa [hcfgs] using hhead
        have hp : p = s' := congrArg Prod.fst hpu
        have hu : u = v' := congrArg Prod.snd hpu
        rw [hp, hu] at hδ' hcfgs
        subst hcfgs
        have hδfull : (s₀, a, vecDiff v' 0, s') ∈ A.trans := by rwa [hve]
        have hrun' : A.IsRun (a :: a' :: x')
            ((s₀, 0) :: (s', v') :: (q, v) :: rest) :=
          IsRun.step hδfull (IsRun.step hδ' h)
        have hlast'' : ((s₀, 0) :: (s', v') :: (q, v) :: rest).getLast? =
            some (t, vₙ) := by simpa [List.getLast?_cons_cons] using hlast
        exact ⟨_, hrun', ⟨s₀, hs₀, 0, rfl⟩, vₙ, hlast''⟩
    · rintro ⟨cfgs, hrun, ⟨s₀, hs₀, v₀, hhead⟩, vₙ, hlast⟩
      obtain ⟨p, u, q, v, rest, hcfgs, hδ, h⟩ := isRun_cons_inv A hrun
      have hpu : (p, u) = (s₀, v₀) := by simpa [hcfgs] using hhead
      have hp : p = s₀ := congrArg Prod.fst hpu
      have hu : u = v₀ := congrArg Prod.snd hpu
      rw [hp, hu] at hδ hcfgs
      subst hcfgs
      have hq' : q ∈ (cnToNFA A).stepSet S a := by
        rw [NFA.mem_stepSet]
        exact ⟨s₀, hs₀, (mem_cnToNFA_step A s₀ a q).mpr ⟨vecDiff v v₀, hδ⟩⟩
      have hlast'' : ((q, v) :: rest).getLast? = some (t, vₙ) := by
        simpa [List.getLast?_cons_cons] using hlast
      exact ⟨_, h, ⟨q, hq', v, rfl⟩, vₙ, hlast''⟩

/-- A `0`-counter net accepts the same language as its underlying NFA. -/
private theorem cnToNFA_language {α : Type*} {Q : Type*} [Finite α] [Finite Q]
    (A : CounterNet α Q 0) : A.language = (cnToNFA A).accepts := by
  ext w
  simp only [language]
  constructor
  · rintro ⟨cfgs, hrun, ⟨q₀, v₀, hhead, hq₀, _hv₀⟩, ⟨qₙ, vₙ, hlast, hqn⟩⟩
    refine NFA.mem_accepts.mpr ⟨qₙ, (mem_cnToNFA_accept A qₙ).mpr hqn, ?_⟩
    exact (mem_evalFrom_iff A w _ _).mpr
      ⟨cfgs, hrun, ⟨q₀, (mem_cnToNFA_start A q₀).mpr hq₀, v₀, hhead⟩, vₙ, hlast⟩
  · intro hw
    obtain ⟨s, hs_acc, hs_eval⟩ := NFA.mem_accepts.mp hw
    obtain ⟨cfgs, hrun, ⟨s₀, hs₀, v₀, hhead⟩, vₙ, hlast⟩ :=
      (mem_evalFrom_iff A w _ _).mp hs_eval
    exact ⟨cfgs, hrun, ⟨s₀, v₀, hhead, (mem_cnToNFA_start A s₀).mp hs₀,
      vec0_eq_zero v₀⟩, ⟨s, vₙ, hlast, (mem_cnToNFA_accept A s).mp hs_acc⟩⟩

open scoped Classical in
/-- The `0`-dimensional counter net of a DFA: the same states, the start state as
the unique initial state, the accepting set, and one transition per DFA step
with effect `0`. -/
private noncomputable def dfaToCN {α : Type*} {σ : Type*} [Fintype α] [Fintype σ]
    (M : DFA α σ) : CounterNet α σ 0 where
  init := {M.start}
  final := Finset.univ.filter (· ∈ M.accept)
  trans := ((Finset.univ : Finset σ) ×ˢ (Finset.univ : Finset α)).image
    fun (p, a) => (p, a, 0, M.step p a)

/-- The initial state of the DFA's net is the DFA's start state. -/
private theorem dfaToCN_init_mem {α : Type*} {σ : Type*} [Fintype α] [Fintype σ]
    (M : DFA α σ) (q : σ) : q ∈ (dfaToCN M).init ↔ q = M.start := by
  simp only [dfaToCN, Finset.mem_singleton]

/-- The accepting states of the DFA's net are the DFA's accepting states. -/
private theorem dfaToCN_final_mem {α : Type*} {σ : Type*} [Fintype α] [Fintype σ]
    (M : DFA α σ) (q : σ) : q ∈ (dfaToCN M).final ↔ q ∈ M.accept := by
  simp only [dfaToCN, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The transitions of the DFA's net are the DFA's steps with effect `0`. -/
private theorem dfaToCN_trans_mem {α : Type*} {σ : Type*} [Fintype α] [Fintype σ]
    (M : DFA α σ) (p : σ) (a : α) (e : Fin 0 → ℤ) (q : σ) :
    (p, a, e, q) ∈ (dfaToCN M).trans ↔ e = 0 ∧ q = M.step p a := by
  simp only [dfaToCN, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p', a'⟩ := x
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, h0, hq⟩ := hx
    exact ⟨h0.symm, hq.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(p, a), rfl⟩

/-- Configurations along the DFA's run on a word: each visited state paired
with the zero vector. -/
private def runCfgs {α : Type*} {σ : Type*} (M : DFA α σ) :
    List α → σ → List (σ × (Fin 0 → ℕ))
  | [], s => [(s, 0)]
  | a :: x, s => (s, 0) :: runCfgs M x (M.step s a)

/-- The DFA's configurations always start with the starting state. -/
private theorem runCfgs_shape {α : Type*} {σ : Type*} (M : DFA α σ) (x : List α)
    (s : σ) : ∃ q v rest, runCfgs M x s = (q, v) :: rest ∧ q = s ∧ v = 0 := by
  cases x with
  | nil => exact ⟨s, 0, [], rfl, rfl, rfl⟩
  | cons a x' => exact ⟨s, 0, _, rfl, rfl, rfl⟩

/-- The DFA's configurations form a run of the DFA's counter net. -/
private theorem runCfgs_isRun {α : Type*} {σ : Type*} [Fintype α] [Fintype σ]
    (M : DFA α σ) : ∀ (w : List α) (s : σ),
    (dfaToCN M).IsRun w (runCfgs M w s) := by
  intro w s
  induction w generalizing s with
  | nil => exact IsRun.single _
  | cons a x ih =>
    obtain ⟨q, v, rest, htail, rfl, rfl⟩ := runCfgs_shape M x (M.step s a)
    change (dfaToCN M).IsRun (a :: x) ((s, 0) :: runCfgs M x (M.step s a))
    rw [htail]
    refine IsRun.step ?hδ ?h
    · have hve : vecDiff (0 : Fin 0 → ℕ) 0 = 0 := vecDiff_zero 0 0
      rw [hve]
      exact (dfaToCN_trans_mem M s a 0 (M.step s a)).mpr ⟨rfl, rfl⟩
    · rw [← htail]
      exact ih _

/-- The DFA's configurations start in the starting state. -/
private theorem runCfgs_head {α : Type*} {σ : Type*} (M : DFA α σ) (w : List α)
    (s : σ) : (runCfgs M w s).head? = some (s, 0) := by
  cases w with
  | nil => rfl
  | cons a x => rfl

/-- The DFA's configurations end in the state the DFA evaluates to. -/
private theorem runCfgs_last {α : Type*} {σ : Type*} (M : DFA α σ) :
    ∀ (w : List α) (s : σ),
    (runCfgs M w s).getLast? = some (M.evalFrom s w, 0) := by
  intro w s
  induction w generalizing s with
  | nil =>
    rw [DFA.evalFrom_nil]
    rfl
  | cons a x ih =>
    obtain ⟨q, v, rest, htail, rfl, rfl⟩ := runCfgs_shape M x (M.step s a)
    change ((s, 0) :: runCfgs M x (M.step s a)).getLast? =
      some (M.evalFrom s (a :: x), 0)
    rw [htail, List.getLast?_cons_cons, ← htail, ih, DFA.evalFrom_cons]

/-- Every run of the DFA's counter net follows the DFA's evaluation: a run
starting in `q₀` ends in the state the DFA evaluates to from `q₀`. -/
private theorem isRun_evalFrom {α : Type*} {σ : Type*} [Fintype α] [Fintype σ]
    (M : DFA α σ) {w : List α} {cfgs : List (σ × (Fin 0 → ℕ))}
    (h : (dfaToCN M).IsRun w cfgs) :
    ∀ (q₀ : σ) (v₀ : Fin 0 → ℕ), cfgs.head? = some (q₀, v₀) →
    ∃ vₙ, cfgs.getLast? = some (M.evalFrom q₀ w, vₙ) := by
  induction h with
  | single c =>
    intro q₀ v₀ hhead
    have hc : c = (q₀, v₀) := by simpa using hhead
    subst hc
    exact ⟨v₀, by rw [DFA.evalFrom_nil]; rfl⟩
  | step hδ _h ih =>
    intro q₀ v₀ hhead
    have hpu : _ = (q₀, v₀) := Option.some_inj.mp hhead
    have hp : _ = q₀ := congrArg Prod.fst hpu
    dsimp only at hp
    obtain ⟨_, hq⟩ := (dfaToCN_trans_mem M _ _ _ _).mp hδ
    rw [hp] at hq
    obtain ⟨vₙ, hlast'⟩ := ih _ _ rfl
    refine ⟨vₙ, ?_⟩
    rw [List.getLast?_cons_cons, hlast']
    congr 1
    rw [DFA.evalFrom_cons, ← hq]

/-- The DFA's counter net accepts the DFA's language. -/
private theorem dfaToCN_language {α : Type*} {σ : Type*} [Fintype α] [Fintype σ]
    (M : DFA α σ) : (dfaToCN M).language = M.accepts := by
  ext w
  simp only [language]
  constructor
  · rintro ⟨cfgs, hrun, ⟨q₀, _v₀, hhead, hq₀, _hv₀⟩, ⟨qₙ, vₙ, hlast, hqn⟩⟩
    have hstart : q₀ = M.start := (dfaToCN_init_mem M q₀).mp hq₀
    subst hstart
    obtain ⟨vₙ', hlast'⟩ := isRun_evalFrom M hrun _ _ hhead
    have hpair : (qₙ, vₙ) = (M.evalFrom M.start w, vₙ') := by
      simpa using hlast.symm.trans hlast'
    have hq_eq : qₙ = M.evalFrom M.start w := congrArg Prod.fst hpair
    subst hq_eq
    exact (DFA.mem_acceptsFrom M).mpr ((dfaToCN_final_mem M _).mp hqn)
  · intro hw
    have heval : M.evalFrom M.start w ∈ M.accept :=
      (DFA.mem_acceptsFrom M).mp hw
    exact ⟨runCfgs M w M.start, runCfgs_isRun M w M.start,
      ⟨M.start, 0, runCfgs_head M w M.start, (dfaToCN_init_mem M _).mpr rfl,
        rfl⟩,
      ⟨M.evalFrom M.start w, 0, runCfgs_last M w M.start,
        (dfaToCN_final_mem M _).mpr heval⟩⟩

end CounterNet

-- The `hQ` binder is used as the `Finite Q` instance but never named explicitly.
set_option linter.unusedVariables false in
/-- **Zero-dimensional counter nets accept exactly the regular languages.** A
`0`-dimensional counter net is a nondeterministic finite automaton, so a
language over a finite alphabet is accepted by some `0`-counter net (over finite
states) if and only if it is regular.

Source: Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun,
"Dimension-Minimality and Primality of Counter Nets", in *Foundations of
Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in
Computer Science, Springer, 2024, pp. 229–249,
https://doi.org/10.1007/978-3-031-57231-9_11; read in arXiv:2307.14492v2:
Section 1 and Remark 1 (the result), Section 2 (counter nets, runs and languages). -/
public theorem isRegular_iff_exists_zeroCN_language {α : Type*} [Finite α]
    (L : Language α) :
    L.IsRegular ↔
      ∃ (Q : Type*) (hQ : Finite Q) (A : CounterNet α Q 0), A.language = L := by
  constructor
  · intro hreg
    obtain ⟨σ, hfin, M, rfl⟩ := Language.isRegular_iff.mp hreg
    have := hfin
    have := Fintype.ofFinite α
    exact ⟨σ, inferInstance, CounterNet.dfaToCN M, CounterNet.dfaToCN_language M⟩
  · rintro ⟨Q, hQ, A, rfl⟩
    have := hQ
    have := Fintype.ofFinite Q
    refine Language.isRegular_iff.mpr
      ⟨Set Q, Set.fintype, (CounterNet.cnToNFA A).toDFA, ?_⟩
    exact NFA.toDFA_correct.trans (CounterNet.cnToNFA_language A).symm

end Cslib.CounterNetsWanted
