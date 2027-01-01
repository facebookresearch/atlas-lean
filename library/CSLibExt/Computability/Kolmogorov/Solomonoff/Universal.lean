/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Solomonoff.Machine

/-!
# A universal monotone machine

The interpreter reads a unary header coding the program and its initial work state. It
spends silent steps increasing the fuel for one bounded evaluation at a time. A simulated
read is performed directly on the remaining input. In particular a blocked read can leave
the interpreter at a nonzero fuel value indefinitely.
-/

@[expose] public section

namespace Cslib.Solomonoff

open Encodable Denumerable Function
open Nat.Partrec (Code)

variable {X : Type} [Primcodable X]

private abbrev State := ℕ × Option (ℕ × ℕ)

private def parse (n : ℕ) := encode ((n, none) : State)

private def sim (i w t : ℕ) := encode ((i, some (w, t)) : State)

private def launch (n : ℕ) : Bool × Option X × ℕ × ℕ :=
  let iw := ofNat (ℕ × ℕ) n
  (true, none, sim iw.1 iw.2 0, parse (n + 1))

private def execute (i z : ℕ) : Bool × Option X × ℕ × ℕ :=
  let a := (decode (α := Bool × Option X × ℕ × ℕ) z).getD (false, none, 0, 0)
  (a.1, a.2.1, sim i a.2.2.1 0, sim i a.2.2.2 0)

private def dispatch (i : ℕ) (s : ℕ × ℕ) : Bool × Option X × ℕ × ℕ :=
  Option.casesOn (Code.evaln s.2 (ofNat Code i) s.1)
    (false, none, sim i s.1 (s.2 + 1), 0) (execute i)

private def command (n : ℕ) : Bool × Option X × ℕ × ℕ :=
  let s := (decode (α := State) n).getD (0, none)
  Option.casesOn s.2 (launch s.1) (dispatch s.1)

private theorem comp_sim {A : Type} [Primcodable A] {i w t : A → ℕ} (hi : Computable i)
    (hw : Computable w) (ht : Computable t) : Computable (fun a => sim (i a) (w a) (t a)) :=
  Computable.encode.comp (hi.pair (Computable.option_some_iff.mpr (hw.pair ht)))

private theorem comp_launch : Computable (launch (X := X)) := by
  have iw := Computable.ofNat (ℕ × ℕ)
  have start := comp_sim (Computable.fst.comp iw) (Computable.snd.comp iw) (.const 0)
  have next := Computable.encode.comp
    (Computable.succ.pair (.const (none : Option (ℕ × ℕ))))
  exact (Computable.const true).pair ((Computable.const none).pair (start.pair next))

private theorem comp_execute : Computable₂ (execute (X := X)) := by
  have a := ((Computable.decode (α := Bool × Option X × ℕ × ℕ)).comp
    (Computable.snd (α := ℕ))).option_getD (.const (false, none, 0, 0))
  have tail := Computable.snd.comp a
  have br := Computable.snd.comp tail
  exact ((Computable.fst.comp a).pair ((Computable.fst.comp tail).pair
    ((comp_sim .fst (Computable.fst.comp br) (.const 0)).pair
      (comp_sim .fst (Computable.snd.comp br) (.const 0))))).to₂

private theorem comp_dispatch : Computable₂ (dispatch (X := X)) := by
  have w := Computable.fst.comp (Computable.snd (α := ℕ) (β := ℕ × ℕ))
  have t := Computable.snd.comp (Computable.snd (α := ℕ) (β := ℕ × ℕ))
  have ev := Code.primrec_evaln.to_comp.comp
    ((t.pair ((Computable.ofNat Code).comp .fst)).pair w)
  have next := comp_sim .fst w (Computable.succ.comp t)
  exact (ev.option_casesOn ((Computable.const false).pair
    ((Computable.const none).pair (next.pair (.const 0))))
    (Computable.to₂ (comp_execute.comp (Computable.fst.comp .fst) .snd))).to₂

private def interpreter (X : Type) [Primcodable X] : Machine X where
  initial := parse 0
  cmd := command
  effective := by
    have s := (Computable.decode (α := State)).option_getD (.const (0, none))
    have i := Computable.fst.comp s
    exact (Computable.snd.comp s).option_casesOn (comp_launch.comp i)
      (Computable.to₂ (comp_dispatch.comp (i.comp .fst) .snd))

private theorem parse_cmd (n : ℕ) : (interpreter X).cmd (parse n) = launch n := by
  simp only [interpreter, command, parse, encodek]
  rfl

private theorem sim_cmd (i w t : ℕ) :
    (interpreter X).cmd (sim i w t) = dispatch i (w, t) := by
  simp only [interpreter, command, sim, encodek]
  rfl

private theorem read_header (n j : ℕ) (p : List Bool) :
    (tick (interpreter X))^[n + 1]
      (parse j, List.replicate n true ++ false :: p, []) =
      (sim (ofNat (ℕ × ℕ) (j + n)).1 (ofNat (ℕ × ℕ) (j + n)).2 0, p, []) := by
  induction n generalizing j with
  | zero => simp [tick, parse_cmd, launch]
  | succ n ih =>
    rw [iterate_succ_apply, List.replicate_succ]
    simpa [tick, parse_cmd, launch, Nat.add_assoc, Nat.add_comm 1 n] using
      ih (j + 1)

private def embed (i t : ℕ) (s : ℕ × List Bool × List X) :=
  (sim i s.1 t, s.2)

variable (T : Machine X) (c : Code) (hc : ∀ w, encode (T.cmd w) ∈ c.eval w)

private theorem simulate_ready (s : ℕ × List Bool × List X) (t : ℕ)
    (he : Code.evaln t c s.1 = some (encode (T.cmd s.1))) :
    ∃ u, tick (interpreter X) (embed (encode c) t s) = embed (encode c) u (tick T s) := by
  obtain ⟨w, p, x⟩ := s
  dsimp only at he
  simp only [tick, embed, sim_cmd, dispatch, ofNat_encode, he, execute,
    encodek, Option.getD_some]
  obtain ⟨init, f, hf⟩ := T
  dsimp only
  by_cases hr : (f w).1 = true
  · simp only [ite_eq_left hr]
    cases p with
    | nil => exact ⟨t, rfl⟩
    | cons b p => cases b <;> exact ⟨0, rfl⟩
  · simp only [ite_eq_right hr]
    exact ⟨0, rfl⟩

include hc in
private theorem simulate_step (s : ℕ × List Bool × List X) (t : ℕ) :
    ∃ m u, (tick (interpreter X))^[m + 1] (embed (encode c) t s) =
      embed (encode c) u (tick T s) := by
  obtain ⟨k, hk⟩ := Code.evaln_complete.mp (hc s.1)
  have h : encode (T.cmd s.1) ∈ Code.evaln (t + k) c s.1 :=
    Code.evaln_mono (Nat.le_add_left k t) hk
  clear hk
  induction k generalizing t with
  | zero =>
    obtain ⟨u, hu⟩ := simulate_ready T c s t h
    exact ⟨0, u, hu⟩
  | succ k ih =>
    cases he : Code.evaln t c s.1 with
    | some z =>
      have hz : z = encode (T.cmd s.1) := Part.mem_unique (Code.evaln_sound he) (hc s.1)
      subst z
      obtain ⟨u, hu⟩ := simulate_ready T c s t he
      exact ⟨0, u, hu⟩
    | none =>
      have hw : tick (interpreter X) (embed (encode c) t s) = embed (encode c) (t + 1) s := by
        simp only [tick, embed, sim_cmd, dispatch, ofNat_encode, he]
        simp
      obtain ⟨m, u, hu⟩ := ih (t + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
      exact ⟨m + 1, u, by rw [iterate_succ_apply, hw, hu]⟩

private def header (i w : ℕ) := List.replicate (encode (i, w)) true ++ [false]

include hc in
private theorem simulate_run (p : List Bool) (n : ℕ) :
    ∃ m ≥ n, ∃ t, (tick (interpreter X))^[m]
        (parse 0, header (encode c) T.initial ++ p, []) =
      embed (encode c) t ((tick T)^[n] (T.initial, p, [])) := by
  induction n with
  | zero =>
    refine ⟨encode (encode c, T.initial) + 1, Nat.zero_le _, 0, ?_⟩
    simpa only [header, List.append_assoc, List.singleton_append, Nat.zero_add, ofNat_encode,
      iterate_zero_apply, embed] using read_header (X := X) (encode (encode c, T.initial)) 0 p
  | succ n ih =>
    obtain ⟨m, hm, t, ht⟩ := ih
    obtain ⟨k, u, hu⟩ := simulate_step T c hc ((tick T)^[n] (T.initial, p, [])) t
    refine ⟨k + 1 + m, by omega, u, ?_⟩
    rw [iterate_add_apply, ht, iterate_succ_apply' (tick T)]
    exact hu

/-- There exists a universal monotone machine over any primcodable output alphabet.
The interpreter uses `Nat.Partrec.Code.evaln` to implement successively longer silent
searches for the next command of any given machine. -/
theorem exists_universal (X : Type) [Primcodable X] : ∃ U : Machine X, Universal U := by
  refine ⟨interpreter X, fun T => ?_⟩
  obtain ⟨c, hc⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (Computable.encode.comp T.effective).partrec)
  have he : ∀ w, encode (T.cmd w) ∈ c.eval w := by
    intro w
    rw [hc]
    exact Part.mem_some _
  refine ⟨header (encode c) T.initial, fun p x => ?_⟩
  have same (n : ℕ) : ∃ m ≥ n,
      out (interpreter X) (header (encode c) T.initial ++ p) m = out T p n := by
    obtain ⟨m, hm, t, ht⟩ := simulate_run T c he p n
    exact ⟨m, hm, congrArg (fun s => s.2.2) ht⟩
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, h⟩ := same n
    exact ⟨n, h ▸ hn.trans (out_prefix_time _ _ hm)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, _, h⟩ := same n
    exact ⟨m, h.symm ▸ hn⟩

end Cslib.Solomonoff
