/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy.Internal.Clock
public import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy.Internal.Universal

/-! # The diagonal program -/

noncomputable section

namespace Cslib.Complexity.NondetTimeHierarchy.Internal

open scoped Computability
open _root_.Turing

variable {σ ι : Type} [DecidableEq ι] {Z I K : ι} {s t : Store ι (Sym σ)}

/-! ### Splitting the input -/

-- The letter that copies the bit `b` from tape `Z` to tape `I`.
def copyBit (Z I : ι) (b : Bool) : Letter ι (Sym σ) :=
  open scoped Classical in on₂ Z I fun y _ ↦ if y = .bit b then some ((y, 1), (y, 1)) else none

theorem fire_copyBit {l a : List (Sym σ)} {v : List Bool} (hs : s Z = tp l (bits v))
    (hI : s I = tp a []) (b : Bool) : fire (copyBit Z I b) s = some t ↔ ∃ v', v = b :: v' ∧
      t = Function.update (Function.update s Z (tp (.bit b :: l) (bits v'))) I
        (tp (.bit b :: a) []) := by
  rw [copyBit, fire_on₂, hs, hI, tp_zero]
  cases v with
  | nil => simp [bits, default_sym]
  | cons c v =>
    by_cases h : c = b
    · subst h
      simp [bits, eq_comm]
    · simp [bits, h]

-- Copy the word on tape `Z` up to its last `0` to tape `I`, and the ones that follow this `0` to
-- tape `K`.
def split (Z I K : ι) : Language (Letter ι (Sym σ)) :=
  (anyOf fun b ↦ one (copyBit Z I b))∗ * (one (copyBit Z I false) * ((one (copyBit Z K true))∗ *
    one (scan Z (· = default) (-1))))

theorem run_copy_star (hne : Z ≠ I) {P : Bool → Prop} {l a : List (Sym σ)} {v : List Bool}
    (hs : s Z = tp l (bits v)) (hI : s I = tp a []) {Q : Language (Letter ι (Sym σ))}
    (hQ : ∀ s t, Run Q s t → ∃ b, P b ∧ fire (copyBit Z I b) s = some t) (h : Run Q∗ s t) :
    ∃ u v', v = u ++ v' ∧ (∀ b ∈ u, P b) ∧ t = Function.update (Function.update s Z
      (tp ((bits u).reverse ++ l) (bits v'))) I (tp ((bits u).reverse ++ a) []) := by
  rw [run_star] at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing l v a with
  | refl =>
    refine ⟨[], v, rfl, by simp, ?_⟩
    change t = Function.update (Function.update t Z (tp l (bits v))) I (tp a [])
    rw [← hs, ← hI, Function.update_eq_self, Function.update_eq_self]
  | head h _ ih =>
    obtain ⟨b, hb, h⟩ := hQ _ _ h
    obtain ⟨v', rfl, rfl⟩ := (fire_copyBit hs hI b).mp h
    obtain ⟨u, v'', rfl, hu, h'⟩ := ih (by rw [Function.update_of_ne hne, Function.update_self])
      (Function.update_self _ _ _)
    refine ⟨b :: u, v'', rfl, List.forall_mem_cons.mpr ⟨hb, hu⟩, ?_⟩
    rw [h', Function.update_comm hne.symm, Function.update_idem, Function.update_idem]
    simp [bits]

theorem runIn_copy_star (hne : Z ≠ I) {l a : List (Sym σ)} {u v : List Bool}
    (hs : s Z = tp l (bits (u ++ v))) (hI : s I = tp a []) {Q : Language (Letter ι (Sym σ))}
    (hQ : ∀ s t, ∀ b ∈ u, fire (copyBit Z I b) s = some t → RunIn Q 1 s t) :
    RunIn Q∗ u.length s (Function.update (Function.update s Z
      (tp ((bits u).reverse ++ l) (bits v))) I (tp ((bits u).reverse ++ a) [])) := by
  induction u generalizing s l a with
  | nil =>
    change RunIn Q∗ 0 s (Function.update (Function.update s Z (tp l (bits v))) I (tp a []))
    rw [show tp l (bits v) = s Z from hs.symm, ← hI, Function.update_eq_self,
      Function.update_eq_self]
    exact RunIn.star_nil s
  | cons b u ih =>
    have h1 := hQ s _ b List.mem_cons_self ((fire_copyBit hs hI b).mpr ⟨u ++ v, rfl, rfl⟩)
    have h2 := ih (s := Function.update (Function.update s Z (tp (.bit b :: l) (bits (u ++ v)))) I
      (tp (.bit b :: a) [])) (by rw [Function.update_of_ne hne, Function.update_self])
      (Function.update_self _ _ _) fun s t b hb ↦ hQ s t b (List.mem_cons_of_mem _ hb)
    rw [Function.update_comm hne.symm, Function.update_idem, Function.update_idem] at h2
    have h3 : RunIn Q∗ (u.length + 1) s _ := (h1.star_cons h2).mono (by omega)
    simpa [bits] using h3

theorem split_unique {p u w : List Bool} {m : ℕ}
    (h : p ++ false :: List.replicate m true = u ++ false :: w) (hw : ∀ b ∈ w, b = true) :
    u = p ∧ w = List.replicate m true := by
  obtain ⟨j, rfl⟩ : ∃ j, w = List.replicate j true := ⟨w.length, List.eq_replicate_of_mem hw⟩
  have h1 : uno m ++ p.reverse = uno j ++ u.reverse := by
    have := congrArg List.reverse h
    simpa [uno] using this
  obtain ⟨rfl, h2⟩ := uno_append_inj h1
  exact ⟨(List.reverse_injective h2).symm, rfl⟩

-- The store `s` with new contents of three tapes.
def upd₃ (s : Store ι (Sym σ)) (Z I K : ι) (z i k : ℤ → Sym σ) : Store ι (Sym σ) :=
  Function.update (Function.update (Function.update s Z z) I i) K k

section Upd

variable (hZI : Z ≠ I) (hZK : Z ≠ K) (hIK : I ≠ K) (z i k z' i' k' : ℤ → Sym σ)

include hZI hZK in
theorem upd₃_fst : upd₃ s Z I K z i k Z = z := by
  rw [upd₃, Function.update_of_ne hZK, Function.update_of_ne hZI, Function.update_self]

include hIK in
theorem upd₃_snd : upd₃ s Z I K z i k I = i := by
  rw [upd₃, Function.update_of_ne hIK, Function.update_self]

theorem upd₃_trd : upd₃ s Z I K z i k K = k := Function.update_self _ _ _

include hZI hZK in
theorem update_upd₃_fst : Function.update (upd₃ s Z I K z i k) Z z' = upd₃ s Z I K z' i k := by
  rw [upd₃, Function.update_comm hZK.symm, Function.update_comm hZI.symm, Function.update_idem,
    upd₃]

include hIK in
theorem update_upd₃_snd : Function.update (upd₃ s Z I K z i k) I i' = upd₃ s Z I K z i' k := by
  rw [upd₃, Function.update_comm hIK.symm, Function.update_idem, upd₃]

theorem update_upd₃_trd : Function.update (upd₃ s Z I K z i k) K k' = upd₃ s Z I K z i k' := by
  rw [upd₃, Function.update_idem, upd₃]

theorem upd₃_self : upd₃ s Z I K (s Z) (s I) (s K) = s := by
  simp [upd₃]

end Upd

theorem det_split (hZI : Z ≠ I) (hZK : Z ≠ K) (hIK : I ≠ K) {p : List Bool} {m : ℕ}
    (hs : s Z = tp [] (bits (p ++ false :: List.replicate m true))) (hI : s I = tp [] [])
    (hK : s K = tp [] []) :
    Det (split Z I K) (p.length + m + 2) s (upd₃ s Z I K
      (tl (bits (p ++ false :: List.replicate m true)).reverse [])
        (tp (bits (p ++ [false])).reverse []) (tp (bits (List.replicate m true)).reverse [])) := by
  -- the states on the way, for a splitting `u ++ false :: w` of the word
  have h0 : ∀ z i, Function.update (Function.update s Z z) I i = upd₃ s Z I K z i (tp [] []) := by
    intro z i
    conv_lhs => rw [← upd₃_self (s := s) (Z := Z) (I := I) (K := K)]
    rw [update_upd₃_fst hZI hZK, update_upd₃_snd hIK, hK]
  have hlast : ∀ (l : List (Sym σ)) (i k : ℤ → Sym σ),
      fire (scan Z (· = default) (-1)) (upd₃ s Z I K (tp l []) i k) =
        some (upd₃ s Z I K (tl l []) i k) := by
    intro l i k
    refine fire_scan.mpr ⟨by rw [upd₃_fst hZI hZK]; simp, ?_⟩
    rw [upd₃_fst hZI hZK, put_step_left, update_upd₃_fst hZI hZK]
  have hfin : ∀ (u w : List Bool), upd₃ s Z I K
      (tl ((bits w).reverse ++ (.bit false :: ((bits u).reverse ++ []))) [])
      (tp (.bit false :: ((bits u).reverse ++ [])) []) (tp ((bits w).reverse ++ []) []) =
      upd₃ s Z I K (tl (bits (u ++ false :: w)).reverse []) (tp (bits (u ++ [false])).reverse [])
        (tp (bits w).reverse []) := by
    intro u w
    simp [bits]
  constructor
  · intro t h
    obtain ⟨u₁, h1, h⟩ := run_mul.mp h
    obtain ⟨u, v, hv, -, rfl⟩ := run_copy_star (P := fun _ ↦ True) hZI hs hI
      (fun s t h ↦ (run_anyOf.mp h).imp fun b hb ↦ ⟨trivial, run_one.mp hb⟩) h1
    rw [h0] at h
    obtain ⟨u₂, h2, h⟩ := run_mul.mp h
    obtain ⟨v, rfl, rfl⟩ := (fire_copyBit (upd₃_fst hZI hZK _ _ _) (upd₃_snd hIK _ _ _) false).mp
      (run_one.mp h2)
    rw [update_upd₃_fst hZI hZK, update_upd₃_snd hIK] at h
    obtain ⟨u₃, h3, h⟩ := run_mul.mp h
    obtain ⟨w, v, rfl, hw, rfl⟩ := run_copy_star (P := (· = true)) hZK (upd₃_fst hZI hZK _ _ _)
      (upd₃_trd _ _ _) (fun s t h ↦ ⟨true, rfl, run_one.mp h⟩) h3
    rw [update_upd₃_fst hZI hZK, update_upd₃_trd] at h
    have h4 := (fire_scan.mp (run_one.mp h)).1
    rw [upd₃_fst hZI hZK] at h4
    obtain rfl : v = [] := by
      cases v with
      | nil => rfl
      | cons b v => simp [bits, default_sym] at h4
    obtain ⟨rfl, rfl⟩ := split_unique (by simpa using hv) hw
    rw [← hfin]
    exact (Option.some.inj ((hlast _ _ _).symm.trans (run_one.mp h))).symm
  · have h1 := runIn_copy_star (u := p) (v := false :: List.replicate m true) hZI hs hI
      (Q := anyOf fun b ↦ one (copyBit Z I b)) fun s t b _ h ↦ (Det.one h).2.anyOf b
    rw [h0] at h1
    have h2 := (fire_copyBit (s := upd₃ s Z I K (tp ((bits p).reverse ++ [])
      (bits (false :: List.replicate m true))) (tp ((bits p).reverse ++ []) []) (tp [] []))
      (t := _) (upd₃_fst hZI hZK _ _ _) (upd₃_snd hIK _ _ _) false).mpr ⟨_, rfl, rfl⟩
    rw [update_upd₃_fst hZI hZK, update_upd₃_snd hIK] at h2
    have h3 := runIn_copy_star (u := List.replicate m true) (v := []) hZK
      (l := .bit false :: ((bits p).reverse ++ []))
      (s := upd₃ s Z I K
        (tp (.bit false :: ((bits p).reverse ++ [])) (bits (List.replicate m true)))
        (tp (.bit false :: ((bits p).reverse ++ [])) []) (tp [] []))
      (by rw [upd₃_fst hZI hZK, List.append_nil (List.replicate m true)]) (upd₃_trd _ _ _)
      (Q := one (copyBit Z K true))
      fun s t b hb h ↦ (Det.one (List.eq_of_mem_replicate hb ▸ h)).2
    rw [update_upd₃_fst hZI hZK, update_upd₃_trd] at h3
    have h4 := (h1.mul ((Det.one h2).2.mul (h3.mul (Det.one (hlast _ _ _)).2)))
    rw [hfin] at h4
    refine h4.mono ?_
    rw [List.length_replicate]
    omega

/-! ### Running a deterministic machine against a clock -/

section Simulate

variable {k : ℕ} {State : Type} {Q : ι} {T : Fin k → ι} {x : List Bool}

-- The bit of a tape symbol.
def unob : Sym σ → Option Bool
  | .bit b => some b
  | _ => none

theorem unob_ob (a : Option Bool) : unob (ob a : Sym σ) = a := by cases a <;> rfl

-- One step of a deterministic machine that reads a blank on its input tape: the next state, the
-- symbol emitted, and the symbols written with the head moves. A halted machine stays as it is.
def nextOf (M : MultiTapeTM k Bool State) (q : Option State) (w : Fin k → Option Bool) :
    Option State × Option Bool × (Fin k → Option Bool × SignType) :=
  match q with
  | none => (none, none, fun j ↦ (w j, 0))
  | some q => ((M.tr q none w).state, (M.tr q none w).output,
      fun j ↦ (((M.tr q none w).workTapes j).1.getD (w j), ((M.tr q none w).workTapes j).2))

-- The letter that simulates one step of `M` on the tapes `T`, with the state of `M` and the last
-- symbol emitted by `M` on tape `Q`, and uses one mark on tape `K`.
def simStep (M : MultiTapeTM k Bool State) (K Q : ι) (T : Fin k → ι) :
    Letter ι (Sym (Option State × Option Bool)) :=
  open scoped Classical in fun r ↦ match r K, r Q with
  | .bit true, .st (q, o) => some fun i ↦
      if i = K then (r K, -1)
      else if i = Q then (.st ((nextOf M q fun j ↦ unob (r (T j))).1,
        (nextOf M q fun j ↦ unob (r (T j))).2.1.or o), 0)
      else if h : ∃ j, T j = i then (ob ((nextOf M q fun j ↦ unob (r (T j))).2.2 h.choose).1,
        ((nextOf M q fun j ↦ unob (r (T j))).2.2 h.choose).2)
      else (r i, 0)
  | _, _ => none

-- The tapes `Q` and `T` hold the configuration `c`.
structure Holds (Q : ι) (T : Fin k → ι) (c : Cfg k Bool State x)
    (s : Store ι (Sym (Option State × Option Bool))) : Prop where
  state : s Q 0 = .st (c.state, c.output.getLast?)
  tapes : ∀ j, s (T j) = obT fun z ↦ c.workTapes j (c.workTapePos j + z)

theorem step_eq_nextOf (M : MultiTapeTM k Bool State) {c : Cfg k Bool State x}
    (hc : c.inputSymbol = none) : (M.step c).state = (nextOf M c.state c.workTapeSymbols).1 ∧
      (M.step c).output.getLast? =
        (nextOf M c.state c.workTapeSymbols).2.1.or c.output.getLast? ∧
      ∀ j, (put ((nextOf M c.state c.workTapeSymbols).2.2 j)
        fun z ↦ c.workTapes j (c.workTapePos j + z)) =
          fun z ↦ (M.step c).workTapes j ((M.step c).workTapePos j + z) := by
  cases hq : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt hq]
    refine ⟨hq, rfl, fun j ↦ ?_⟩
    have := put_same fun z ↦ c.workTapes j (c.workTapePos j + z)
    simpa [nextOf, Cfg.workTapeSymbols] using this
  | some q =>
    rw [MultiTapeTM.step_of_state hq, hc]
    refine ⟨rfl, ?_, put_workTape c (M.tr q none c.workTapeSymbols)⟩
    simp only [nextOf, Action.apply]
    cases (M.tr q none c.workTapeSymbols).output <;> simp

theorem fire_simStep (M : MultiTapeTM k Bool State) (hT : Function.Injective T) (hKQ : K ≠ Q)
    (hTK : ∀ j, T j ≠ K) (hTQ : ∀ j, T j ≠ Q) {c : Cfg k Bool State x}
    {s : Store ι (Sym (Option State × Option Bool))} (hc : c.inputSymbol = none)
    (hs : Holds Q T c s) (hK : s K 0 = .bit true) :
    ∃ s', fire (simStep M K Q T) s = some s' ∧ Holds Q T (M.step c) s' ∧
      s' K = put (.bit true, -1) (s K) ∧ ∀ i, i ≠ K → i ≠ Q → (∀ j, T j ≠ i) → s' i = s i := by
  have hw : (fun j ↦ unob (s (T j) 0)) = c.workTapeSymbols := by
    funext j
    rw [hs.tapes]
    simp [obT, unob_ob, Cfg.workTapeSymbols]
  obtain ⟨h1, h2, h3⟩ := step_eq_nextOf M hc
  refine ⟨_, by simp only [fire, simStep, hK, hs.state]; rfl, ⟨?_, fun j ↦ ?_⟩, ?_,
    fun i h4 h5 h6 ↦ ?_⟩
  · simp only [ite_eq_right hKQ.symm, ite_true, hw, ← h1, h2]
    simp [put]
  · have hj : ∃ j', T j' = T j := ⟨j, rfl⟩
    have hj' : hj.choose = j := hT hj.choose_spec
    simp only [ite_eq_right (hTK j), ite_eq_right (hTQ j), dite_eq_left hj, hw]
    rw [hj', hs.tapes, put_obT, h3 j]
  · simp
  · have h7 : ¬ ∃ j, T j = i := fun ⟨j, hj⟩ ↦ h6 j hj
    simp only [ite_eq_right h4, ite_eq_right h5, dite_eq_right h7]
    exact put_same _

-- Run `M` for as many steps as there are marks on tape `K`.
def simulate (M : MultiTapeTM k Bool State) (K Q : ι) (T : Fin k → ι) :
    Language (Letter ι (Sym (Option State × Option Bool))) :=
  (one (simStep M K Q T))∗ * one (scan K (· = default) 0)

theorem det_simulate (M : MultiTapeTM k Bool State) (hT : Function.Injective T) (hKQ : K ≠ Q)
    (hTK : ∀ j, T j ≠ K) (hTQ : ∀ j, T j ≠ Q) (m : ℕ) {c : Cfg k Bool State x}
    {s : Store ι (Sym (Option State × Option Bool))} {r : List (Sym (Option State × Option Bool))}
    (hc : ∀ n, (M.runFrom c n).inputSymbol = none) (hs : Holds Q T c s)
    (hK : s K = tl (List.replicate m (.bit true)) r) :
    ∃ s', Det (simulate M K Q T) (m + 1) s s' ∧ Holds Q T (M.runFrom c m) s' ∧
      ∀ i, i ≠ K → i ≠ Q → (∀ j, T j ≠ i) → s' i = s i := by
  induction m generalizing s c r with
  | zero =>
    have h0 : s K 0 = default := by rw [hK]; rfl
    have h1 : fire (scan K (· = default) 0) s = some s :=
      fire_scan.mpr ⟨h0, by rw [put_same, Function.update_eq_self]⟩
    refine ⟨s, ⟨fun t h ↦ ?_, (Det.one h1).2.star_exit⟩, hs, fun _ _ _ _ ↦ rfl⟩
    rcases run_star_mul.mp h with h | ⟨s', h, -⟩
    · exact (Option.some.inj (h1.symm.trans (run_one.mp h))).symm
    · have h2 := run_one.mp h
      simp [fire, simStep, h0, default_sym] at h2
  | succ m ih =>
    have h0 : s K 0 = .bit true := by rw [hK]; rfl
    obtain ⟨s₁, h1, h2, h3, h4⟩ := fire_simStep M hT hKQ hTK hTQ (hc 0) hs h0
    obtain ⟨s', ⟨h5, h6⟩, h7, h8⟩ := ih (c := M.step c) (r := .bit true :: r)
      (fun n ↦ hc (n + 1)) h2 (by
        rw [h3, hK, put_tl_left]
        rfl)
    refine ⟨s', ⟨fun t h ↦ ?_, ((Det.one h1).2.star_step h6).mono (by omega)⟩, h7,
      fun i a b c ↦ (h8 i a b c).trans (h4 i a b c)⟩
    rcases run_star_mul.mp h with h | ⟨s'', h, h'⟩
    · have := (fire_scan.mp (run_one.mp h)).1
      simp [h0, default_sym] at this
    · obtain rfl := Option.some.inj (h1.symm.trans (run_one.mp h))
      exact h5 t h'

end Simulate

/-! ### The diagonal program -/

section Diagonal

variable {k : ℕ} {State : Type}

-- The tapes of the diagonal program: four tapes for the universal program, the clock and the
-- state of the simulated machine, and the tapes of the simulated machine.
public abbrev Ix (k : ℕ) := Fin 4 ⊕ Bool ⊕ Fin (k + 2)

-- The tapes of the simulated machine.
def simTapes (k : ℕ) (j : Fin (k + 2)) : Ix k := .inr (.inr j)

-- The tape symbols of the diagonal program.
public abbrev DSym (State : Type) := Sym (Option State × Option Bool)

-- Prepare the simulation of `M`: on a word that ends with `0` and `m` ones, write the part up to
-- this `0` on the input tape of the simulated machine, and `m` marks on the clock tape.
def prepare (M : MultiTapeTM k Bool State) : Language (Letter (Ix k) (DSym State)) :=
  split (.inl 0) (simTapes k (Fin.natAdd k 0)) (.inr (.inl false)) *
    (rewind (.inl 0) * (goBack (simTapes k (Fin.natAdd k 0)) *
      (setFlag (simTapes k (Fin.natAdd k 1)) *
        (one (on (.inr (.inl true)) fun _ ↦ some (.st (some M.q₀, none), 0)) *
          one (scan (.inr (.inl false)) (fun _ ↦ True) (-1))))))

theorem det_prepare (M : MultiTapeTM k Bool State) (p : List Bool) (m : ℕ) :
    ∃ s, Det (prepare M) (3 * (p.length + 1 + m) + 8)
      (initStore (.inl 0) .bit (p ++ false :: List.replicate m true)) s ∧
      s (.inl 0) = tp [] (bits (p ++ false :: List.replicate m true)) ∧
      s (.inl 1) = tp [] [] ∧ s (.inl 2) = tp [] [] ∧ s (.inl 3) = tp [] [] ∧
      s (.inr (.inl false)) = tl (List.replicate m (.bit true)) [] ∧
      Holds (.inr (.inl true)) (simTapes k)
        (MultiTapeTM.inCfg true (M.initCfg (p ++ [false])) []) s := by
  have hI : simTapes k (Fin.natAdd k 0) ≠ simTapes k (Fin.natAdd k 1) := by
    simp [simTapes, Fin.ext_iff]
  have hc : ∀ (j : Fin k) (i : Fin 2),
      simTapes k (Fin.castAdd 2 j) ≠ simTapes k (Fin.natAdd k i) := by
    intro j i h
    have := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Store (Ix k) (DSym State),
    s₀ = initStore (.inl 0) .bit (p ++ false :: List.replicate m true) := ⟨_, rfl⟩
  have h0 : ∀ i, i ≠ .inl 0 → s₀ i = tp [] [] := by
    intro i hi
    rw [hs₀, initStore, ite_eq_right hi, tp_nil]
  have hZ₀ : s₀ (.inl 0) = tp [] (bits (p ++ false :: List.replicate m true)) := by
    rw [hs₀, initStore, ite_eq_left rfl]
    rfl
  rw [← hs₀]
  -- split
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = upd₃ s₀ (.inl 0) (simTapes k (Fin.natAdd k 0)) (.inr (.inl false))
      (tl (bits (p ++ false :: List.replicate m true)).reverse [])
      (tp (bits (p ++ [false])).reverse []) (tp (bits (List.replicate m true)).reverse []) :=
    ⟨_, rfl⟩
  have d1 := det_split (Z := .inl 0) (I := simTapes k (Fin.natAdd k 0)) (K := .inr (.inl false))
    (by simp [simTapes]) (by simp) (by simp [simTapes]) hZ₀ (h0 _ (by simp [simTapes]))
    (h0 _ (by simp))
  rw [← hs₁] at d1
  have hZ₁ : s₁ (.inl 0) = tl (bits (p ++ false :: List.replicate m true)).reverse [] := by
    rw [hs₁, upd₃_fst (by simp [simTapes]) (by simp)]
  have hI₁ : s₁ (simTapes k (Fin.natAdd k 0)) = tp (bits (p ++ [false])).reverse [] := by
    rw [hs₁, upd₃_snd (by simp [simTapes])]
  have hK₁ : s₁ (.inr (.inl false)) = tp (bits (List.replicate m true)).reverse [] := by
    rw [hs₁, upd₃_trd]
  have h1 : ∀ i, i ≠ .inl 0 → i ≠ simTapes k (Fin.natAdd k 0) → i ≠ .inr (.inl false) →
      s₁ i = tp [] [] := by
    intro i h h' h''
    rw [hs₁, upd₃, Function.update_of_ne h'', Function.update_of_ne h', Function.update_of_ne h,
      h0 i h]
  -- rewind the input
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = Function.update s₁ (.inl 0)
    (tp [] (bits (p ++ false :: List.replicate m true))) := ⟨_, rfl⟩
  have d2 := det_rewind hZ₁ fun y hy ↦ bits_ne_blank _ y (List.mem_reverse.mp hy)
  rw [List.reverse_reverse, List.append_nil, ← hs₂] at d2
  have h2 : ∀ i, i ≠ .inl 0 → s₂ i = s₁ i := fun i hi ↦ by rw [hs₂, Function.update_of_ne hi]
  -- go back on the tape of the simulated input
  obtain ⟨s₃, hs₃⟩ : ∃ s₃, s₃ = Function.update s₂ (simTapes k (Fin.natAdd k 0))
    (tp [] (bits (p ++ [false]))) := ⟨_, rfl⟩
  have d3 := det_goBack ((h2 _ (by simp [simTapes])).trans hI₁) (bits_ne_blank _)
  rw [List.append_nil, ← hs₃] at d3
  have h3 : ∀ i, i ≠ simTapes k (Fin.natAdd k 0) → s₃ i = s₂ i := fun i hi ↦ by
    rw [hs₃, Function.update_of_ne hi]
  -- mark the left end
  obtain ⟨s₄, hs₄⟩ : ∃ s₄, s₄ = Function.update s₃ (simTapes k (Fin.natAdd k 1)) (obT flagTape) :=
    ⟨_, rfl⟩
  have d4 := det_setFlag (s := s₃) (F := simTapes k (Fin.natAdd k 1))
    (by rw [h3 _ hI.symm, h2 _ (by simp [simTapes]), h1 _ (by simp [simTapes]) hI.symm
      (by simp [simTapes])])
  rw [← hs₄] at d4
  have h4 : ∀ i, i ≠ simTapes k (Fin.natAdd k 1) → s₄ i = s₃ i := fun i hi ↦ by
    rw [hs₄, Function.update_of_ne hi]
  -- the initial state
  obtain ⟨s₅, hs₅⟩ : ∃ s₅, s₅ = Function.update s₄ (.inr (.inl true))
    (put (.st (some M.q₀, none), 0) (s₄ (.inr (.inl true)))) := ⟨_, rfl⟩
  have d5 : fire (on (.inr (.inl true)) fun _ ↦ some (.st (some M.q₀, none), 0)) s₄ = some s₅ := by
    rw [fire_on, hs₅]
    rfl
  have h5 : ∀ i, i ≠ .inr (.inl true) → s₅ i = s₄ i := fun i hi ↦ by
    rw [hs₅, Function.update_of_ne hi]
  -- the clock
  obtain ⟨s₆, hs₆⟩ : ∃ s₆, s₆ = Function.update s₅ (.inr (.inl false))
    (tl (List.replicate m (.bit true)) []) := ⟨_, rfl⟩
  have hK₅ : s₅ (.inr (.inl false)) = tp (List.replicate m (.bit true)) [] := by
    rw [h5 _ (by simp), h4 _ (by simp [simTapes]), h3 _ (by simp [simTapes]), h2 _ (by simp), hK₁]
    simp [bits]
  have d6 : fire (scan (.inr (.inl false)) (fun _ ↦ True) (-1)) s₅ = some s₆ :=
    fire_scan.mpr ⟨trivial, by rw [hK₅, put_step_left, hs₆]⟩
  have h6 : ∀ i, i ≠ .inr (.inl false) → s₆ i = s₅ i := fun i hi ↦ by
    rw [hs₆, Function.update_of_ne hi]
  have hbase : ∀ a : Fin 4, a ≠ 0 → s₆ (.inl a) = tp [] [] := by
    intro a ha
    rw [h6 _ (by simp), h5 _ (by simp), h4 _ (by simp [simTapes]), h3 _ (by simp [simTapes]),
      h2 _ (by simpa using ha), h1 _ (by simpa using ha) (by simp [simTapes]) (by simp)]
  refine ⟨s₆, ?_, ?_, hbase 1 (by decide), hbase 2 (by decide), hbase 3 (by decide), ?_, ?_, ?_⟩
  · have d := Det.mul d1 (Det.mul d2 (Det.mul d3 (Det.mul d4 (Det.mul (Det.one d5) (Det.one d6)))))
    refine ⟨d.1, d.2.mono ?_⟩
    simp [bits]
    omega
  · rw [h6 _ (by simp), h5 _ (by simp), h4 _ (by simp [simTapes]), h3 _ (by simp [simTapes]), hs₂,
      Function.update_self]
  · rw [hs₆, Function.update_self]
  · rw [h6 _ (by simp), hs₅, Function.update_self]
    rfl
  · intro j
    have hj : ∀ j, s₆ (simTapes k j) = s₄ (simTapes k j) := fun j ↦ by
      rw [h6 _ (by simp [simTapes]), h5 _ (by simp [simTapes])]
    rw [hj]
    induction j using Fin.addCases with
    | left j =>
      rw [h4 _ (hc j 1), h3 _ (hc j 0), h2 _ (by simp [simTapes]),
        h1 _ (by simp [simTapes]) (hc j 0) (by simp [simTapes]), tp_nil]
      funext z
      simp [obT, ob, default_sym]
    | right i =>
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [h4 _ hI, hs₃, Function.update_self, tp_bits]
        congr 1
        funext z
        simp
      · rw [hs₄, Function.update_self]
        congr 1
        funext z
        simp [flagTape]

-- The diagonal program for a deterministic machine `M`: on a word that ends with `0` and `m` ones,
-- run `M` for `m` steps on the part up to this `0`; if `M` has halted, accept when it has emitted
-- `false`, and if it has not halted, go on with the universal program.
public def diagonal (M : MultiTapeTM k Bool State) : Language (Letter (Ix k) (DSym State)) :=
  prepare M * (simulate M.inputFromTape (.inr (.inl false)) (.inr (.inl true)) (simTapes k) *
    (one (scan (.inr (.inl true)) (· = .st (none, some false)) 0) +
      one (scan (.inr (.inl true)) (fun y ↦ ∃ q o, y = .st (some q, o)) 0) *
        universal (.inl 0) (.inl 1) (.inl 2) (.inl 3)))

public theorem isRegular_diagonal (M : MultiTapeTM k Bool State) : (diagonal M).IsRegular := by
  have h1 : (split (.inl 0) (simTapes k (Fin.natAdd k 0)) (.inr (.inl false)) :
      Language (Letter (Ix k) (DSym State))).IsRegular :=
    Language.IsRegular.mul (Language.IsRegular.kstar (isRegular_anyOf fun _ ↦ isRegular_one _))
      (Language.IsRegular.mul (isRegular_one _) (Language.IsRegular.mul
        (Language.IsRegular.kstar (isRegular_one _)) (isRegular_one _)))
  have h2 : (prepare M).IsRegular :=
    Language.IsRegular.mul h1 (Language.IsRegular.mul (isRegular_rewind _)
      (Language.IsRegular.mul (isRegular_goBack _) (Language.IsRegular.mul (isRegular_setFlag _)
        (Language.IsRegular.mul (isRegular_one _) (isRegular_one _)))))
  have h3 : (simulate M.inputFromTape (.inr (.inl false)) (.inr (.inl true)) (simTapes k) :
      Language (Letter (Ix k) (DSym State))).IsRegular :=
    Language.IsRegular.mul (Language.IsRegular.kstar (isRegular_one _)) (isRegular_one _)
  exact Language.IsRegular.mul h2 (Language.IsRegular.mul h3 (Language.IsRegular.add
    (isRegular_one _) (Language.IsRegular.mul (isRegular_one _) (isRegular_universal _ _ _ _))))

public theorem run_diagonal (M : MultiTapeTM k Bool State) (p : List Bool) (m : ℕ) :
    ∃ s : Store (Ix k) (DSym State),
      s (.inl 0) = tp [] (bits (p ++ false :: List.replicate m true)) ∧
      s (.inl 1) = tp [] [] ∧ s (.inl 2) = tp [] [] ∧ s (.inl 3) = tp [] [] ∧
      ∀ c, c = M.runFrom (M.initCfg (p ++ [false])) m →
        (∀ t, Run (diagonal M) (initStore (.inl 0) .bit (p ++ false :: List.replicate m true)) t →
          (c.state = none ∧ c.output.getLast? = some false) ∨ (c.state ≠ none ∧
            Run (universal (.inl 0) (.inl 1) (.inl 2) (.inl 3)) s t)) ∧
        (c.state = none → c.output.getLast? = some false → ∃ t,
          RunIn (diagonal M) (4 * (p.length + 1 + m) + 10)
            (initStore (.inl 0) .bit (p ++ false :: List.replicate m true)) t) ∧
        (c.state ≠ none → ∀ n t, RunIn (universal (.inl 0) (.inl 1) (.inl 2) (.inl 3)) n s t →
          RunIn (diagonal M) (4 * (p.length + 1 + m) + 10 + n)
            (initStore (.inl 0) .bit (p ++ false :: List.replicate m true)) t) := by
  obtain ⟨s₁, d1, hZ, hA, hF, hS, hK, hs₁⟩ := det_prepare M p m
  have hrun : ∀ n, M.inputFromTape.runFrom
      (MultiTapeTM.inCfg true (M.initCfg (p ++ [false])) []) n =
        MultiTapeTM.inCfg true (M.runFrom (M.initCfg (p ++ [false])) n) [] := fun n ↦
    MultiTapeTM.runFrom_map (MultiTapeTM.inCfgHom M true []) _ n
  obtain ⟨s₂, ⟨h1, h2⟩, h3, h4⟩ := det_simulate M.inputFromTape (K := .inr (.inl false))
    (Q := .inr (.inl true)) (T := simTapes k) (fun i j h ↦ Sum.inr.inj (Sum.inr.inj h)) (by simp)
    (by simp [simTapes]) (by simp [simTapes]) m
    (fun n ↦ by rw [hrun]; exact inputSymbol_eq_none_of_boundary (Or.inr rfl)) hs₁ hK
  have hbase : ∀ a : Fin 4, s₂ (.inl a) = s₁ (.inl a) := fun a ↦
    h4 _ (by simp) (by simp) (by simp [simTapes])
  refine ⟨s₂, (hbase 0).trans hZ, (hbase 1).trans hA, (hbase 2).trans hF, (hbase 3).trans hS, ?_⟩
  rintro c rfl
  have hQ := h3.state
  rw [hrun] at hQ
  change s₂ (.inr (.inl true)) 0 = .st ((M.runFrom (M.initCfg (p ++ [false])) m).state,
    (M.runFrom (M.initCfg (p ++ [false])) m).output.getLast?) at hQ
  have hstay : ∀ P : DSym State → Prop, P (s₂ (.inr (.inl true)) 0) →
      fire (scan (.inr (.inl true)) P 0) s₂ = some s₂ := fun P hP ↦
    fire_scan.mpr ⟨hP, by rw [put_same, Function.update_eq_self]⟩
  refine ⟨fun t h ↦ ?_, fun hn ho ↦ ?_, fun hn n t h ↦ ?_⟩
  · obtain ⟨u, h5, h⟩ := run_mul.mp h
    obtain rfl := d1.1 u h5
    obtain ⟨u, h5, h⟩ := run_mul.mp h
    obtain rfl := h1 u h5
    rcases run_add.mp h with h | h
    · have h6 := (fire_scan.mp (run_one.mp h)).1
      rw [hQ] at h6
      simp only [Sym.st.injEq, Prod.mk.injEq] at h6
      exact Or.inl h6
    · obtain ⟨u, h5, h⟩ := run_mul.mp h
      obtain ⟨q, o, h6⟩ := (fire_scan.mp (run_one.mp h5)).1
      obtain rfl := Option.some.inj ((hstay _ ⟨q, o, h6⟩).symm.trans (run_one.mp h5))
      refine Or.inr ⟨fun h7 ↦ ?_, h⟩
      rw [hQ, h7] at h6
      simp at h6
  · refine ⟨s₂, (d1.2.mul (h2.mul (RunIn.inl (Det.one (hstay _ ?_)).2))).mono (by omega)⟩
    rw [hQ, hn, ho]
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hn
    refine (d1.2.mul (h2.mul (RunIn.inr ((Det.one (hstay _ ?_)).2.mul h)))).mono (by omega)
    exact ⟨q, _, by rw [hQ, hq]⟩

end Diagonal

end Cslib.Complexity.NondetTimeHierarchy.Internal
