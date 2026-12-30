/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Cycle
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Automaton
import all CSLibExt.Computability.BusyBeaverOnesFive.Slices
import Mathlib.Tactic

/-!
# Finding the machines with a closed regular set

For a given automaton for the left part of the tape, saturate the transition matrices for the
right part in all lanes, and find the lanes in which the closure conditions hold.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-! ### Saturation -/

/-- Evaluate a list of columns. -/
noncomputable def forceBlocks {γ : Type} (xs : List (Five ℕ)) (k : γ) : γ :=
  List.rec (motive := fun _ => γ) k (fun x _ ih =>
    force x.a (force x.b (force x.c (force x.d (force x.e ih))))) xs

/-- Evaluate a row. -/
noncomputable def Row.force {γ : Type} (r : Row ℕ) (k : γ) : γ :=
  busyBeaverOnes_five_wanted.force r.h (forceBlocks r.b k)

/-- Evaluate five rows. -/
noncomputable def forceRows {γ : Type} (x : Five (Row ℕ)) (k : γ) : γ :=
  x.a.force (x.b.force (x.c.force (x.d.force (x.e.force k))))

/-- Change one entry of a list. -/
noncomputable def change {γ : Type} (g : γ → γ) (xs : List γ) : ℕ → List γ :=
  List.rec (motive := fun _ => ℕ → List γ) (fun _ => []) (fun x xs ih l =>
    Nat.rec (motive := fun _ => List γ) (g x :: xs) (fun l _ => x :: ih l) l) xs

/-- Add the entries that moves to the left need, for the rows `r` of a symbol and a state of the
first automaton; `d` is the next state of the first automaton. -/
noncomputable def pull {γ : Type} (I0 I1 : Five (Instr ℕ)) (r : Five (Row ℕ)) (d : ℕ) (R : Aut ℕ)
    (k : Aut ℕ → γ) : γ :=
  (fun c0 c1 => (fun x0 x1 => forceRows x0 (forceRows x1
      (k ⟨change (fun _ => x0) R.m0 d, change (fun _ => x1) R.m1 d⟩)))
    (I0.zip (fun I r => pullRow Nat.land Nat.lor 0 I c0 c1 r)
      (nth (.all (.none 0)) R.m0 d))
    (I1.zip (fun I r => pullRow Nat.land Nat.lor 0 I c0 c1 r)
      (nth (.all (.none 0)) R.m1 d)))
  (follow Nat.land Nat.lor 0 r R.m0) (follow Nat.land Nat.lor 0 r R.m1)

/-- One round of saturation. -/
noncomputable def pullAll {γ : Type} (I0 I1 : Five (Instr ℕ)) (ds : List (ℕ × ℕ)) :
    ℕ → Aut ℕ → (Aut ℕ → γ) → γ :=
  List.rec (motive := fun _ => ℕ → Aut ℕ → (Aut ℕ → γ) → γ) (fun _ R k => k R)
    (fun d _ ih l R k => pull I0 I1 (nth (.all (.none 0)) R.m0 l) d.1 R fun R =>
      pull I0 I1 (nth (.all (.none 0)) R.m1 l) d.2 R fun R => ih (Nat.succ l) R k) ds

/-- Evaluate all entries of a matrix. -/
noncomputable def forceMat {γ : Type} (M : List (Five (Row ℕ))) (k : γ) : γ :=
  List.rec (motive := fun _ => γ) k (fun x _ ih => forceRows x ih) M

/-- The matrices after `r` rounds of saturation. -/
noncomputable def saturate {γ : Type} (t : Tab ℕ) (one : ℕ) (ds : List (ℕ × ℕ)) (r : ℕ)
    (k : Aut ℕ → γ) : γ :=
  (fun I0 I1 => (fun R : Aut ℕ => forceMat R.m0 (forceMat R.m1
      (Nat.rec (motive := fun _ => Aut ℕ → γ) k (fun _ ih R => pullAll I0 I1 ds 0 R ih) r R)))
    ⟨ds.map fun d => I0.map fun I => moveRow Nat.land Nat.lor 0 one I d.1 d.2 ds,
      ds.map fun d => I1.map fun I => moveRow Nat.land Nat.lor 0 one I d.1 d.2 ds⟩)
    (t.decode Nat.land Nat.lor Nat.xor one false) (t.decode Nat.land Nat.lor Nat.xor one true)

/-- The accepting states after `r` rounds. -/
noncomputable def accepting {γ : Type} (M : List (Five (Row ℕ))) (r : ℕ)
    (k : List (Five ℕ) → γ) : γ :=
  Nat.rec (motive := fun _ => List (Five ℕ) → γ) k (fun _ ih acc =>
    (fun acc' => forceBlocks acc' (ih acc')) (M.map fun x => x.map fun r =>
      meets Nat.land Nat.lor 0 r acc)) r []

/-- The mirror images of a list of tables. -/
def Tab.flip (one : ℕ) (t : Tab ℕ) : Tab ℕ := { t with d := t.d.map (Nat.xor one) }

/-- The lanes for which the automaton with one state gives no closed regular set; if `m` holds, the
mirror images are used. -/
noncomputable def undecided (t : Tab ℕ) (one : ℕ) (m : Bool) (k : ℕ → Bool) : Bool :=
  (fun t => saturate t one [(0, 0)] 6 fun R => accepting R.m0 4 fun acc =>
    (fun x => force x (k x)) (autBad Nat.land Nat.lor Nat.xor 0 one t R acc [(0, 0)]))
    (Bool.rec t (t.flip one) m)

theorem tabFits_flip {t : Tab ℕ} {one i : ℕ} (hone : one.testBit i = true) {M : Machine 5}
    (hM : TabFits (t.lane i) M) : TabFits ((t.flip one).lane i) (mirror M) := by
  intro q a
  rcases hM q a with h | ⟨q', h, hq⟩
  · exact .inl h
  · refine .inr ⟨q', h, ?_⟩
    have hd : ((t.flip one).lane i).d.at q a = !(t.lane i).d.at q a := by
      change ((t.d.map (Nat.xor one)).map fun n => n.testBit i).at q a =
        !(t.d.map fun n => n.testBit i).at q a
      rw [Ten.at_map, Ten.at_map, Ten.at_map, testBit_xor', hone, Bool.true_xor]
    rw [hd]
    change ((M q (sym a)).1, Opp (M q (sym a)).2.1, (M q (sym a)).2.2) = _
    rw [hq]
    cases (t.lane i).d.at q a <;> rfl

theorem not_halts_of_autBad_lane {t : Tab ℕ} {one : ℕ} {R : Aut ℕ} {acc : List (Five ℕ)}
    {ds : List (ℕ × ℕ)} (hds : dfaOK ds = true) {i : ℕ} (hone : one.testBit i = true)
    (h : (autBad Nat.land Nat.lor Nat.xor 0 one t R acc ds).testBit i = false) {M : Machine 5}
    (hM : TabFits (t.lane i) M) : ¬ Halts M := by
  rw [map_autBad (isHom_testBit i), hone] at h
  exact not_halts_of_autBad hM hds h

theorem saturate_eq {γ : Type} (t : Tab ℕ) (one : ℕ) (ds : List (ℕ × ℕ)) (r : ℕ) (k : Aut ℕ → γ) :
    ∃ R, saturate t one ds r k = k R := by
  have hblocks : ∀ (xs : List (Five ℕ)) (k : γ), forceBlocks xs k = k := by
    intro xs k
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change force _ (force _ (force _ (force _ (force _ (forceBlocks xs k))))) = k
      simp only [force_eq, ih]
  have hrows : ∀ (x : Five (Row ℕ)) (k : γ), forceRows x k = k := by
    intro x k
    simp only [forceRows, Row.force, force_eq, hblocks]
  have hmat : ∀ (M : List (Five (Row ℕ))) (k : γ), forceMat M k = k := by
    intro M k
    induction M with
    | nil => rfl
    | cons x M ih => exact (hrows _ _).trans ih
  have hpull : ∀ (I0 I1 : Five (Instr ℕ)) x d R (k : Aut ℕ → γ), ∃ R', pull I0 I1 x d R k = k R' :=
    fun I0 I1 x d R k => ⟨_, by simp only [pull, hrows]; rfl⟩
  have hall : ∀ (I0 I1 : Five (Instr ℕ)) (es : List (ℕ × ℕ)) l R (k : Aut ℕ → γ),
      ∃ R', pullAll I0 I1 es l R k = k R' := by
    intro I0 I1 es
    induction es with
    | nil => exact fun _ R _ => ⟨R, rfl⟩
    | cons d es ih =>
      intro l R k
      obtain ⟨R₁, h₁⟩ := hpull I0 I1 (nth (.all (.none 0)) R.m0 l) d.1 R fun R =>
        pull I0 I1 (nth (.all (.none 0)) R.m1 l) d.2 R fun R => pullAll I0 I1 es (Nat.succ l) R k
      obtain ⟨R₂, h₂⟩ := hpull I0 I1 (nth (.all (.none 0)) R₁.m1 l) d.2 R₁ fun R =>
        pullAll I0 I1 es (Nat.succ l) R k
      obtain ⟨R₃, h₃⟩ := ih (Nat.succ l) R₂ k
      exact ⟨R₃, h₁.trans (h₂.trans h₃)⟩
  simp only [saturate, hmat]
  generalize (Aut.mk _ _ : Aut ℕ) = R
  induction r generalizing R with
  | zero => exact ⟨R, rfl⟩
  | succ r ih =>
    obtain ⟨R₁, h₁⟩ := hall _ _ ds 0 R (Nat.rec (motive := fun _ => Aut ℕ → γ) k (fun _ ih R =>
      pullAll (t.decode Nat.land Nat.lor Nat.xor one false)
        (t.decode Nat.land Nat.lor Nat.xor one true) ds 0 R ih) r)
    obtain ⟨R₂, h₂⟩ := ih R₁
    exact ⟨R₂, h₁.trans h₂⟩

theorem accepting_eq {γ : Type} (M : List (Five (Row ℕ))) (r : ℕ) (k : List (Five ℕ) → γ) :
    ∃ acc, accepting M r k = k acc := by
  have hblocks : ∀ (xs : List (Five ℕ)) (k : γ), forceBlocks xs k = k := by
    intro xs k
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change force _ (force _ (force _ (force _ (force _ (forceBlocks xs k))))) = k
      simp only [force_eq, ih]
  unfold accepting
  generalize ([] : List (Five ℕ)) = acc
  induction r generalizing acc with
  | zero => exact ⟨acc, rfl⟩
  | succ r ih =>
    obtain ⟨acc', h⟩ := ih (M.map fun x => x.map fun r => meets Nat.land Nat.lor 0 r acc)
    refine ⟨acc', Eq.trans ?_ h⟩
    exact hblocks _ _

theorem undecided_sound {t : Tab ℕ} {one : ℕ} {m : Bool} {k : ℕ → Bool}
    (h : undecided t one m k = true) : ∃ x, k x = true ∧ ∀ i, one.testBit i = true →
      x.testBit i = false → ∀ M, TabFits (t.lane i) M → ¬ Halts M := by
  unfold undecided at h
  beta_reduce at h
  obtain ⟨R, hR⟩ := saturate_eq (Bool.rec t (t.flip one) m) one [(0, 0)] 6 fun R =>
    accepting R.m0 4 fun acc => (fun x => force x (k x)) (autBad Nat.land Nat.lor Nat.xor 0 one
      (Bool.rec t (t.flip one) m) R acc [(0, 0)])
  obtain ⟨acc, hacc⟩ := accepting_eq R.m0 4 fun acc => (fun x => force x (k x)) (autBad Nat.land
    Nat.lor Nat.xor 0 one (Bool.rec t (t.flip one) m) R acc [(0, 0)])
  have h := hacc.symm.trans (hR.symm.trans h)
  beta_reduce at h
  rw [force_eq] at h
  refine ⟨_, h, fun i hone hx M hM => ?_⟩
  cases m with
  | false => exact not_halts_of_autBad_lane (by decide) hone hx hM
  | true =>
    rw [← halts_mirror]
    exact not_halts_of_autBad_lane (by decide) hone hx (tabFits_flip hone hM)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
