/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Tauto
import MathlibExt.Computability.TuringMachine.Iteration
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentDefs

/-!
# SAT reduces to 3-dimensional assignment

The theorem `satDec_polyManyOneRed_threeDimensionalAssignment` reduces SAT through dense CNF-SAT.
A cycle of triples forces one truth value per variable. Clause triples consume unused literal
vertices, and cost two excludes all other triples under budget one.

The matching formulation is from R. M. Karp, "Reducibility among combinatorial problems",
Complexity of Computer Computations, Plenum Press (1972), 85-103.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

@[expose] public section

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open scoped BigOperators

/-! ### The matching gadget -/

private abbrev Tag (n : ℕ) := Bool × Fin (n + 1) × Fin (n + 1)

private def next {n : ℕ} (j : Fin (n + 1)) (b : Bool) : Fin (n + 1) :=
  if b then j + 1 else j

private def allowed {n : ℕ} (required : Fin (n + 1) → Bool)
    (lit : Fin (n + 1) → Fin (n + 1) → Option Bool) (x y z : Tag n) : Prop :=
  if x.1 then
    y = x ∧ (x.2.1 = Fin.last n ∧ required x.2.2 = true →
      z.2.1 ≠ Fin.last n ∧ z.2.2 = x.2.2 ∧ lit z.2.1 x.2.2 = some z.1)
  else
    y = (false, x.2.1, next x.2.2 z.1) ∧ z.2 = x.2

open scoped Fin.NatCast Fin.CommRing in
private theorem cycle_const {n : ℕ} (b : Fin (n + 1) → Bool)
    (h : Function.Injective fun j => next j (b j)) (j : Fin (n + 1)) : b j = b 0 := by
  have step (i : Fin (n + 1)) (hi : b i = true) : b (i + 1) = true := by
    cases hj : b (i + 1) with
    | true => rfl
    | false =>
      have e := h (a₁ := i) (a₂ := i + 1) (by simp [next, hi, hj])
      simp [← e, hi] at hj
  have all (i : Fin (n + 1)) (hi : b i = true) (k : ℕ) :
      b (i + (Nat.cast k : Fin (n + 1))) = true := by
    induction k with
    | zero => simpa using hi
    | succ k ih => simpa [Nat.cast_succ, add_assoc] using step (i + (Nat.cast k : Fin _)) ih
  have reach (i j : Fin (n + 1)) (hi : b i = true) : b j = true := by
    have hh := all i hi (j - i).val
    have cast_eq : (Nat.cast (j - i).val : Fin (n + 1)) = j - i := by
      apply Fin.ext
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (j - i).isLt]
    rw [cast_eq, add_comm i, sub_add_cancel] at hh
    exact hh
  cases hj : b j <;> cases h0 : b 0
  · rfl
  · simpa [hj] using reach 0 j h0
  · simpa [h0] using reach j 0 hj
  · rfl

private theorem allowed_iff {n : ℕ} (required : Fin (n + 1) → Bool)
    (lit : Fin (n + 1) → Fin (n + 1) → Option Bool) :
    (∃ f g : Equiv.Perm (Tag n), ∀ x, allowed required lit x (f x) (g x)) ↔
    ∃ a : Fin (n + 1) → Bool, ∀ j, required j = true →
      ∃ v, v ≠ Fin.last n ∧ lit v j = some (a v) := by
  classical
  let normal (v j : Fin (n + 1)) : Tag n := (false, v, j)
  let other (v j : Fin (n + 1)) : Tag n := (true, v, j)
  constructor
  · rintro ⟨f, g, h⟩
    have hn v j : f (normal v j) = normal v (next j (g (normal v j)).1) ∧
        (g (normal v j)).2 = (v, j) := by
      simpa [allowed, normal] using h (normal v j)
    have hc v j : (g (normal v j)).1 = (g (normal v 0)).1 := by
      refine cycle_const (fun k => (g (normal v k)).1) ?_ j
      intro i j he
      have e : f (normal v i) = f (normal v j) :=
        (hn v i).1.trans ((congrArg (normal v) he).trans (hn v j).1.symm)
      exact congrArg (fun t : Tag n => t.2.2) (f.injective e)
    refine ⟨fun v => !(g (normal v 0)).1, fun j hj => ?_⟩
    let z := g (other (Fin.last n) j)
    have hz : z.2.1 ≠ Fin.last n ∧ z.2.2 = j ∧ lit z.2.1 j = some z.1 := by
      have ha := h (other (Fin.last n) j)
      change f (other (Fin.last n) j) = other (Fin.last n) j ∧
        (Fin.last n = Fin.last n ∧ required j = true →
          z.2.1 ≠ Fin.last n ∧ z.2.2 = j ∧ lit z.2.1 j = some z.1) at ha
      exact ha.2 ⟨rfl, hj⟩
    have hb : z.1 = !(g (normal z.2.1 j)).1 := by
      have hne : z.1 ≠ (g (normal z.2.1 j)).1 := by
        intro he
        have hs : z.2 = (z.2.1, j) := Prod.ext rfl hz.2.1
        have ht : z = g (normal z.2.1 j) := Prod.ext he (hs.trans (hn z.2.1 j).2.symm)
        have hfalse := congrArg (fun t : Tag n => t.1) (g.injective ht)
        cases hfalse
      cases hz₁ : z.1 <;> cases hg₁ : (g (normal z.2.1 j)).1 <;> simp_all
    refine ⟨z.2.1, hz.1, ?_⟩
    change lit z.2.1 j = some (!(g (normal z.2.1 0)).1)
    rw [← hc z.2.1 j, ← hb]
    exact hz.2.2
  · rintro ⟨a, ha⟩
    let v (j : Fin (n + 1)) := if h : required j = true then (ha j h).choose else Fin.last n
    have hv j (hj : required j = true) :
        v j ≠ Fin.last n ∧ lit (v j) j = some (a (v j)) := by
      simpa [v, hj] using (ha j hj).choose_spec
    let swap (j : Fin (n + 1)) := Equiv.swap (Fin.last n) (v j)
    let f (x : Tag n) : Tag n :=
      if x.1 then x else normal x.2.1 (next x.2.2 (!a x.2.1))
    let g (x : Tag n) : Tag n :=
      if x.1 then (a (swap x.2.2 x.2.1), swap x.2.2 x.2.1, x.2.2)
      else (!a x.2.1, x.2.1, x.2.2)
    have fi : Function.Injective f := by
      rintro ⟨b, v₁, j₁⟩ ⟨c, v₂, j₂⟩ h
      cases b <;> cases c <;>
        simp only [f, normal, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
          Prod.mk.injEq, true_and, false_and] at h ⊢
      · obtain ⟨rfl, h⟩ := h
        refine ⟨rfl, ?_⟩
        cases ha : a v₁ <;> simpa [next, ha] using h
      · exact h
    have gi : Function.Injective g := by
      rintro ⟨b, v₁, j₁⟩ ⟨c, v₂, j₂⟩ h
      cases b <;> cases c <;>
        simp only [g, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
          Prod.mk.injEq, true_and, false_and] at h ⊢
      · exact ⟨h.2.1, h.2.2⟩
      · obtain ⟨hb, hv, rfl⟩ := h
        simp [hv] at hb
      · obtain ⟨hb, hv, rfl⟩ := h
        simp [hv] at hb
      · obtain ⟨_, hv, rfl⟩ := h
        exact ⟨(swap j₁).injective hv, rfl⟩
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi),
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi), ?_⟩
    rintro ⟨b, i, j⟩
    cases b
    · simp [allowed, f, g, normal]
    · simp only [Equiv.ofBijective_apply, allowed, ite_true, f, g, true_and]
      rintro ⟨hi, hj⟩
      change i = Fin.last n at hi
      subst i
      simpa [swap] using hv j hj

/-! ### Perfect matchings as cost tables -/

private def cube {α : Type} (keys : List α) (price : α → α → α → ℕ) :
    ThreeDimensionalAssignmentInstance :=
  (keys.length, keys.length, keys.length,
    keys.map fun x => keys.map fun y => keys.map (price x y), 1)

private theorem cube_wellFormed {α : Type} (keys : List α) (price : α → α → α → ℕ) :
    WellFormed (cube keys price) := by
  simp [WellFormed, cube, List.mem_map, forall_exists_index, and_imp]

private theorem cube_cost {α : Type} (keys : List α) (price : α → α → α → ℕ)
    (t : Triple (cube keys price)) :
    cost (cube keys price) t = price (keys.get t.1) (keys.get t.2.1) (keys.get t.2.2) := by
  simp [cost, cube, List.getD]

private theorem unique_fibers {α β : Type} [DecidableEq β] (A : Finset α) (f : α → β) (y : β) :
    (A.filter fun x => f x = y).card = 1 ↔ ∃! x, x ∈ A ∧ f x = y := by
  classical
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have he z : z ∈ A ∧ f z = y ↔ z = x := by
      have hm : z ∈ A.filter (fun u => f u = y) ↔ z = x := by rw [hx, Finset.mem_singleton]
      simpa only [Finset.mem_filter] using hm
    exact ⟨x, (he x).2 rfl, fun z hz => (he z).1 hz⟩
  · rintro ⟨x, hx, hu⟩
    refine ⟨x, Finset.ext fun z => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨hu z, fun h => h.symm ▸ hx⟩

open Classical in
private theorem cube_feasible {α : Type} (keys : List α) (P : α → α → α → Prop)
    (e : Fin keys.length ≃ α) (he : ∀ x, e x = keys.get x) :
    ThreeDimensionalAssignmentFeasible (cube keys fun x y z => if P x y z then 0 else 2) ↔
    ∃ f g : Equiv.Perm α, ∀ x, P x (f x) (g x) := by
  let i := cube keys fun x y z => if P x y z then 0 else 2
  change ThreeDimensionalAssignmentFeasible i ↔ _
  have hc (t : Triple i) : cost i t = if P (e t.1) (e t.2.1) (e t.2.2) then 0 else 2 := by
    calc
      cost i t = (if P (keys.get t.1) (keys.get t.2.1) (keys.get t.2.2) then 0 else 2) :=
        cube_cost keys _ t
      _ = _ := by rw [he t.1, he t.2.1, he t.2.2]
  constructor
  · rintro ⟨A, hx, hy, hz, hsum⟩
    have h₁ x := (unique_fibers A Prod.fst x).mp (hx x)
    have h₂ y := (unique_fibers A (fun t => t.2.1) y).mp (hy y)
    have h₃ z := (unique_fibers A (fun t => t.2.2) z).mp (hz z)
    let t (x : Fin keys.length) : Triple i := (h₁ x).choose
    have ht x : (t x ∈ A ∧ (t x).1 = x) ∧
        ∀ z, z ∈ A ∧ z.1 = x → z = t x := (h₁ x).choose_spec
    let f (x : Fin keys.length) := (t x).2.1
    let g (x : Fin keys.length) := (t x).2.2
    have fi : Function.Injective f := by
      intro x y h
      have hu := (h₂ (f y)).choose_spec.2
      have eq := (hu (t x) ⟨(ht x).1.1, h⟩).trans (hu (t y) ⟨(ht y).1.1, rfl⟩).symm
      rw [← (ht x).1.2, ← (ht y).1.2, eq]
    have gi : Function.Injective g := by
      intro x y h
      have hu := (h₃ (g y)).choose_spec.2
      have eq := (hu (t x) ⟨(ht x).1.1, h⟩).trans (hu (t y) ⟨(ht y).1.1, rfl⟩).symm
      rw [← (ht x).1.2, ← (ht y).1.2, eq]
    refine ⟨(e.symm.trans (Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi))).trans e,
      (e.symm.trans (Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi))).trans e, ?_⟩
    intro a
    let x := e.symm a
    have hp : P (e (t x).1) (e (t x).2.1) (e (t x).2.2) := by
      by_contra h
      have hh := (Finset.single_le_sum (f := cost i) (fun t _ => Nat.zero_le (cost i t))
        (ht x).1.1).trans hsum
      rw [hc, ite_eq_right h] at hh
      exact (by decide : ¬ 2 ≤ 1) hh
    rw [(ht x).1.2, Equiv.apply_symm_apply] at hp
    exact hp
  · rintro ⟨f, g, h⟩
    let f' := (e.trans f).trans e.symm
    let g' := (e.trans g).trans e.symm
    let row : Fin keys.length ↪ Triple i :=
      ⟨fun x => (x, f' x, g' x), fun _ _ h => congrArg Prod.fst h⟩
    let A := Finset.univ.map row
    have hm (x : Triple i) : x ∈ A ↔ ∃ a, row a = x := by simp [A]
    refine ⟨A, fun x => (unique_fibers A Prod.fst x).mpr ?_,
      fun y => (unique_fibers A (fun t => t.2.1) y).mpr ?_,
      fun z => (unique_fibers A (fun t => t.2.2) z).mpr ?_, ?_⟩
    · refine ⟨row x, ⟨(hm _).2 ⟨x, rfl⟩, rfl⟩, ?_⟩
      rintro t ⟨ht, hx⟩
      obtain ⟨a, rfl⟩ := (hm _).1 ht
      exact congrArg row hx
    · refine ⟨row (f'.symm y), ⟨(hm _).2 ⟨_, rfl⟩, f'.apply_symm_apply _⟩, ?_⟩
      rintro t ⟨ht, hy⟩
      obtain ⟨a, rfl⟩ := (hm _).1 ht
      exact congrArg row (f'.injective (hy.trans (f'.apply_symm_apply y).symm))
    · refine ⟨row (g'.symm z), ⟨(hm _).2 ⟨_, rfl⟩, g'.apply_symm_apply _⟩, ?_⟩
      rintro t ⟨ht, hz⟩
      obtain ⟨a, rfl⟩ := (hm _).1 ht
      exact congrArg row (g'.injective (hz.trans (g'.apply_symm_apply z).symm))
    · have hs : ∑ t ∈ A, cost i t = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        obtain ⟨x, rfl⟩ := (hm _).1 ht
        have hh : P (e (row x).1) (e (row x).2.1) (e (row x).2.2) := by
          simpa [row, f', g'] using h (e x)
        simp [hc, hh]
      rw [hs]
      exact Nat.zero_le _

/-! ### Bounded frame traversal -/

private abbrev Word := List Bool

private def frames (ws : List Word) : Word := (ws.map delimit).flatten

private theorem bitEncode_list {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = frames (xs.map bitEncode) := by
  rfl

private theorem polyId : IsPolyTime (id : Word → Word) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyTailPair :
    IsPolyTime (fun s : Word => delimit (firstFrame s).tail ++ (afterFrame s).tail) :=
  polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail)

private def dropStep (s : Word) : Word :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem dropStep_iterate (a b : Word) (k : ℕ) (hk : a.length ≤ k) :
    dropStep^[k] (delimit a ++ b) = delimit [] ++ b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [Function.iterate_fixed (f := dropStep) (by simp [dropStep])]
    rfl
  | cons c a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      simp only [dropStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, List.tail_cons]
      rw [ih _ _ (by simpa using hk)]
      cases b <;> simp

private theorem polyDrop {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => (g s).drop (f s).length := by
  have hstep : IsPolyTime dropStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polyId polyTailPair
  have hi := hstep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    have hb := length_frames s
    simp only [dropStep]
    split
    · omega
    · rename_i hn
      have ha : 0 < (firstFrame s).length := List.length_pos_iff.mpr (by simpa using hn)
      simp [List.length_tail, length_delimit]
      omega)
  have hp := ((polyPack hf hg).comp hi).comp polyAfterFrame
  convert hp using 2 with s
  simp only [Function.comp_apply, length_bitEncode_bits, List.length_append, length_delimit]
  rw [dropStep_iterate _ _ _ (by omega), afterFrame_delimit]

private def render (f : Word → Word → Word) (c s : Word) : Word :=
  match _h : undelimit s with
  | none => []
  | some (_p, r) => f c s ++ render f c r
termination_by s.length
decreasing_by
  have he := (Cslib.CookLevin.undelimit_eq_some_iff s _p r).mp _h
  rw [he, List.length_append, length_delimit]
  omega

private theorem render_cons (f : Word → Word → Word) (c p r : Word) :
    render f c (delimit p ++ r) = f c (delimit p ++ r) ++ render f c r := by
  rw [render, undelimit_delimit]

private theorem render_frames (f : Word → Word → Word) (c : Word) (ps : List Word) :
    render (fun c r => f c (firstFrame r)) c (frames ps) = (ps.map (f c)).flatten := by
  induction ps with
  | nil => rw [show frames [] = [] from rfl, render]; rfl
  | cons p ps ih =>
    change render (fun c r => f c (firstFrame r)) c (delimit p ++ frames ps) =
      f c p ++ (ps.map (f c)).flatten
    rw [render_cons, firstFrame_delimit, ih]

private def work (c todo pad acc : Word) : Word :=
  delimit c ++ (delimit todo ++ (delimit pad ++ acc))

private def renderStep (f : Word → Word → Word) (s : Word) : Word :=
  let c := firstFrame s
  let todo := firstFrame (afterFrame s)
  let pad := firstFrame (afterFrame (afterFrame s))
  let acc := afterFrame (afterFrame (afterFrame s))
  let out := f c todo
  let t := work c (afterFrame todo) (pad.drop out.length) (acc ++ out)
  if (undelimit todo).isSome && decide (t.length ≤ s.length) then t else s

private theorem renderStep_run (f : Word → Word → Word) (c todo pad acc : Word) (k : ℕ)
    (hk : todo.length ≤ k) (hp : (render f c todo).length ≤ pad.length) :
    afterFrame (afterFrame (afterFrame
      ((renderStep f)^[k] (work c todo pad acc)))) = acc ++ render f c todo := by
  induction k generalizing todo pad acc with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    subst todo
    simp [work, render, undelimit]
  | succ k ih =>
    cases h : undelimit todo with
    | none =>
      rw [Function.iterate_fixed (f := renderStep f) (by simp [renderStep, work, h])]
      rw [render, h]
      simp [work]
    | some pr =>
      obtain ⟨p, r⟩ := pr
      rw [(Cslib.CookLevin.undelimit_eq_some_iff todo p r).mp h] at hp hk ⊢
      rw [render_cons] at hp ⊢
      let out := f c (delimit p ++ r)
      have hlen : (work c r (pad.drop out.length) (acc ++ out)).length ≤
          (work c (delimit p ++ r) pad acc).length := by
        simp only [work, List.length_append, List.length_drop, length_delimit] at hp ⊢
        change out.length + (render f c r).length ≤ pad.length at hp
        omega
      have hstep : renderStep f (work c (delimit p ++ r) pad acc) =
          work c r (pad.drop out.length) (acc ++ out) := by
        simp only [renderStep, work, firstFrame_delimit, afterFrame_delimit, undelimit_delimit,
          Option.isSome_some, Bool.true_and, decide_eq_true_eq]
        exact ite_eq_left hlen
      rw [Function.iterate_succ_apply, hstep, ih, List.append_assoc]
      · simp only [List.length_append, length_delimit] at hk
        omega
      · rw [List.length_append] at hp
        change out.length + (render f c r).length ≤ pad.length at hp
        rw [List.length_drop]
        omega

private theorem render_length (f : Word → Word → Word) (c todo : Word) (B N : ℕ)
    (ht : todo.length ≤ N) (h : ∀ r : Word, r.length ≤ N → (f c r).length ≤ B) :
    (render f c todo).length ≤ todo.length * B := by
  induction todo using (measure (List.length (α := Bool))).wf.induction with
  | _ todo ih =>
    rw [render]
    split
    · simp
    · rename_i p r hr
      have he := (Cslib.CookLevin.undelimit_eq_some_iff todo p r).mp hr
      have hl : r.length < todo.length := by rw [he, List.length_append, length_delimit]; omega
      simp only [List.length_append]
      calc
        _ ≤ B + r.length * B := Nat.add_le_add (h todo ht) (ih r hl (hl.le.trans ht))
        _ = (r.length + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ todo.length * B := Nat.mul_le_mul_right _ hl

private theorem polyRender {f : Word → Word → Word}
    (hf : IsPolyTime fun s : Word => f (firstFrame s) (afterFrame s)) :
    IsPolyTime (fun s : Word => render f (firstFrame s) (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let Q : Polynomial ℕ := Polynomial.X * q.comp (2 * Polynomial.X + 1)
  let pad (s : Word) := List.replicate (Q.eval s.length) false
  let init (s : Word) := work (firstFrame s) (afterFrame s) (pad s) []
  have hi : IsPolyTime init :=
    polyPack polyFirstFrame (polyPack polyAfterFrame (polyPack (polySize Q) (polyConst [])))
  have htodo := polyAfterFrame.comp polyFirstFrame
  have hpad := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hacc := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have he : IsPolyTime (fun s : Word => f (firstFrame s) (firstFrame (afterFrame s))) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame htodo).comp hf
  have ht := polyPack polyFirstFrame
    (polyPack (htodo.comp polyAfterFrame) (polyPack (polyDrop he hpad) (polyAppend hacc he)))
  have hs : IsPolyTime (renderStep f) := by
    have h := (htodo.comp polyUndelimitIsSome).combine Bool.and ((polyPair polyId ht).comp
      polyLengthLe)
    exact polyIte h ht polyId
  have hit := hs.iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    simp only [renderStep]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · omega
  have htotal := (hi.comp hit).comp hacc
  convert htotal using 2 with s
  simp only [Function.comp_apply]
  change _ = afterFrame (afterFrame (afterFrame
    ((renderStep f)^[(bitEncode (init s)).length + 1] (init s))))
  symm
  have hp : (render f (firstFrame s) (afterFrame s)).length ≤ (pad s).length := by
    simp only [pad, List.length_replicate, Q, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_one]
    have ht := length_frames s
    refine (render_length f _ _ (q.eval (2 * s.length + 1)) s.length (by omega) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro r hr
    have hh := hq (delimit (firstFrame s) ++ r)
    rw [firstFrame_delimit, afterFrame_delimit] at hh
    refine hh.trans (MetaMathlibExt.TM2Composition.eval_mono q ?_)
    simp only [List.length_append, length_delimit]
    omega
  simpa only [init, List.nil_append] using renderStep_run f (firstFrame s) (afterFrame s)
    (pad s) ([] : Word) ((bitEncode (init s)).length + 1) (by
      simp only [length_bitEncode_bits, init, work, List.length_append, length_delimit]
      omega) hp

private def mapFrames (f : Word → Word → Word) (c input : Word) : Word :=
  render (fun a r => f a (firstFrame r)) c input

private theorem mapFrames_frames (f : Word → Word → Word) (c : Word) (ws : List Word) :
    mapFrames f c (frames ws) = (ws.map (f c)).flatten := render_frames f c ws

private theorem polyMap {f : Word → Word → Word} {c ws : Word → Word}
    (hf : IsPolyTime fun s : Word => f (firstFrame s) (afterFrame s))
    (hc : IsPolyTime c) (hw : IsPolyTime ws) :
    IsPolyTime fun s => mapFrames f (c s) (ws s) := by
  have hp : IsPolyTime (fun s => f (firstFrame s) (firstFrame (afterFrame s))) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp hf
  have h := (polyPack hc hw).comp (polyRender (f := fun a r => f a (firstFrame r)) hp)
  simpa only [mapFrames, Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h

/-! ### Reading dense SAT -/

private def quoteBits (s : Word) : Word := s.flatMap fun b => [true, b]

private theorem quote_delimit (s : Word) : quoteBits s ++ [false] = delimit s := by
  induction s with
  | nil => rfl
  | cons b s ih => simpa [quoteBits, delimit] using ih

private theorem undelimit_quote (s : Word) : undelimit (quoteBits s) = none := by
  induction s with
  | nil => rfl
  | cons b s ih => simpa [quoteBits, undelimit] using ih

private def slotWord : Option Bool → Word
  | none => []
  | some b => [true, b]

private def clauseWord (c : Cslib.Complexity.DenseSAT.Clause) : Word :=
  frames (c.map slotWord)

private def denseStep : Option Bool → Bool → Option Bool × Word
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, quoteBits (delimit []))
  | some true, b => (none, quoteBits (delimit (slotWord (some (!b)))))

private def denseRead := scan denseStep (fun _ => []) none

private theorem denseRead_suffix (s : Word) (cur : Cslib.Complexity.DenseSAT.Clause) :
    ∃ t, quoteBits (clauseWord cur.reverse) ++ denseRead s =
      frames ((Cslib.Complexity.DenseSAT.decodeAux s cur).map clauseWord) ++ quoteBits t := by
  induction s using (measure (List.length (α := Bool))).wf.induction generalizing cur with
  | _ s ih =>
    match s with
    | [] => exact ⟨clauseWord cur.reverse, by simp [denseRead, scan,
        Cslib.Complexity.DenseSAT.decodeAux, frames]⟩
    | [b] => exact ⟨clauseWord cur.reverse, by simp [denseRead, scan, denseStep,
        Cslib.Complexity.DenseSAT.decodeAux, frames]⟩
    | b :: d :: r =>
      cases b <;> cases d
      · obtain ⟨t, ht⟩ := ih r (show r.length < _ by simp) []
        use t
        rw [Cslib.Complexity.DenseSAT.decodeAux]
        change quoteBits (clauseWord cur.reverse) ++ ([false] ++ denseRead r) =
          (delimit (clauseWord cur.reverse) ++
            frames ((Cslib.Complexity.DenseSAT.decodeAux r []).map clauseWord)) ++ quoteBits t
        rw [← List.append_assoc, quote_delimit, List.append_assoc, ← ht]
        rfl
      all_goals
        first
        | simpa [Cslib.Complexity.DenseSAT.decodeAux, denseRead, scan, denseStep,
            clauseWord, quoteBits, frames, List.append_assoc, slotWord, delimit] using
            ih r (show r.length < _ by simp) (none :: cur)
        | simpa [Cslib.Complexity.DenseSAT.decodeAux, denseRead, scan, denseStep,
            clauseWord, quoteBits, frames, List.append_assoc, slotWord, delimit] using
            ih r (show r.length < _ by simp) (some true :: cur)
        | simpa [Cslib.Complexity.DenseSAT.decodeAux, denseRead, scan, denseStep,
            clauseWord, quoteBits, frames, List.append_assoc, slotWord, delimit] using
            ih r (show r.length < _ by simp) (some false :: cur)

private def formulaWord (s : Word) : Word :=
  render (fun _ r => delimit (firstFrame r)) [] (denseRead s)

private theorem formulaWord_eq (s : Word) :
    formulaWord s = frames ((Cslib.Complexity.DenseSAT.decodeCNF s).map clauseWord) := by
  obtain ⟨t, ht⟩ := denseRead_suffix s []
  change denseRead s =
    frames ((Cslib.Complexity.DenseSAT.decodeCNF s).map clauseWord) ++ quoteBits t at ht
  rw [formulaWord, ht]
  generalize (Cslib.Complexity.DenseSAT.decodeCNF s).map clauseWord = ps
  induction ps with
  | nil =>
    rw [show frames [] ++ quoteBits t = quoteBits t from rfl, render, undelimit_quote]
    rfl
  | cons p ps ih =>
    change render _ [] ((delimit p ++ frames ps) ++ quoteBits t) = delimit p ++ frames ps
    rw [List.append_assoc, render_cons, firstFrame_delimit, ih]

private theorem polyFormulaWord : IsPolyTime formulaWord :=
  polyMap (f := fun _ r => delimit r) (polyAfterFrame.comp polyDelimit) (polyConst [])
    (polyScan _ _ _)

private theorem dense_bounds (s : Word) (cur : Cslib.Complexity.DenseSAT.Clause) :
    let φ := Cslib.Complexity.DenseSAT.decodeAux s cur
    φ.length ≤ s.length ∧ ∀ c ∈ φ, c.length ≤ s.length + cur.length := by
  induction s using (measure (List.length (α := Bool))).wf.induction generalizing cur with
  | _ s ih =>
    match s with
    | [] => simp [Cslib.Complexity.DenseSAT.decodeAux]
    | [b] => simp [Cslib.Complexity.DenseSAT.decodeAux]
    | b :: d :: r =>
      cases b <;> cases d
      · obtain ⟨hl, hc⟩ := ih r (show r.length < _ by simp) []
        simp only [Cslib.Complexity.DenseSAT.decodeAux, List.length_cons, List.mem_cons]
        refine ⟨by omega, ?_⟩
        rintro c (rfl | h)
        · simp
        · have := hc c h
          simp only [List.length_nil] at this
          omega
      all_goals
        simp only [Cslib.Complexity.DenseSAT.decodeAux, List.length_cons]
        constructor
        · exact (ih r (show r.length < _ by simp) _).1.trans (by omega)
        · intro c hm
          have hl := (ih r (show r.length < _ by simp) _).2 c hm
          simp only [List.length_cons] at hl
          omega

private def requiredAt (s : Word) (j : Fin (s.length + 1)) : Bool :=
  decide (j.val < (Cslib.Complexity.DenseSAT.decodeCNF s).length)

private def literalAt (s : Word) (v j : Fin (s.length + 1)) : Option Bool :=
  (((Cslib.Complexity.DenseSAT.decodeCNF s).getD j []).getD v none)

private theorem dense_iff (s : Word) :
    Cslib.Complexity.DenseSAT.SAT s ↔
    ∃ a : Fin (s.length + 1) → Bool, ∀ j, requiredAt s j = true →
      ∃ v, v ≠ Fin.last s.length ∧ literalAt s v j = some (a v) := by
  let φ := Cslib.Complexity.DenseSAT.decodeCNF s
  have hb : φ.length ≤ s.length ∧ ∀ c ∈ φ, c.length ≤ s.length := by
    simpa [φ, Cslib.Complexity.DenseSAT.decodeCNF] using dense_bounds s []
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun v => a.getD v false, fun j hj => ?_⟩
    have hj' : j.val < φ.length := of_decide_eq_true hj
    let c := φ[j.val]
    obtain ⟨v, b, hv, hav⟩ := ha c (List.getElem_mem hj')
    have hv' : v < c.length := List.getElem?_eq_some_iff.mp hv |>.choose
    let i : Fin (s.length + 1) := ⟨v, Nat.lt_succ_of_lt (hv'.trans_le (hb.2 c (by simp [c])))⟩
    refine ⟨i, fun h => ?_, ?_⟩
    · have hh := congrArg Fin.val h
      change v = s.length at hh
      have := hb.2 c (List.getElem_mem hj')
      omega
    · change (φ.getD j.val []).getD v none = some (a.getD v false)
      rw [List.getD_eq_getElem _ _ hj']
      change c[v]?.getD none = some (a[v]?.getD false)
      simp only [hv, hav, Option.getD_some]
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn a, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    let i : Fin (s.length + 1) := ⟨j, Nat.lt_succ_of_lt (hj.trans_le hb.1)⟩
    obtain ⟨v, _, h⟩ := ha i (by exact decide_eq_true hj)
    change (φ.getD j []).getD v.val none = some (a v) at h
    rw [List.getD_eq_getElem _ _ hj] at h
    refine ⟨v, a v, ?_, ?_⟩
    · change φ[j][v.val]? = some (some (a v))
      change φ[j][v.val]?.getD none = some (a v) at h
      cases hv : φ[j][v.val]? <;> simp only [hv, Option.getD_none, Option.getD_some] at h
      · contradiction
      · exact congrArg some h
    · rw [List.getElem?_ofFn]
      simp only [v.isLt, dite_true]

open Turing MetaMathlibExt.TM2Program Cslib.Complexity.Karp in
private theorem polyLengthCode : IsPolyTime (fun s : Word => encodeNat s.length) := by
  let c := Cslib.Complexity.PolynomialEncoding.UnaryNat.component false
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro s
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (s.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ :=
    Cslib.Complexity.PolynomialEncoding.UnaryNat.run_raw s.length [] false S
      (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  refine ⟨w, U, ?_, ?_⟩
  · simpa [c, S, Cslib.Complexity.PolynomialEncoding.UnaryNat.component] using hr
  · change U .O = (encodeNat s.length).map id
    simpa using ho

/-! ### Generating labels and costs -/

private def ordinalWords (s : Word) : Word :=
  render (fun _ r => delimit (encodeNat r.tail.length)) [] (List.replicate (s.length + 1) false)

private theorem ordinalWords_eq (s : Word) :
    ordinalWords s = frames ((List.range (s.length + 1)).reverse.map encodeNat) := by
  have run (k : ℕ) :
      render (fun (_ : Word) r => delimit (encodeNat r.tail.length)) []
          (List.replicate k false) = frames ((List.range k).reverse.map encodeNat) := by
    induction k with
    | zero => rw [render]; rfl
    | succ k ih =>
      change render _ [] (delimit [] ++ List.replicate k false) = _
      rw [render_cons, List.range_succ, List.reverse_append, List.map_append]
      simpa [frames, List.length_replicate] using congrArg (delimit (encodeNat k) ++ ·) ih
  exact run _

private theorem polyOrdinalWords : IsPolyTime ordinalWords := by
  have h := (polyPack (polyConst []) (polySize (Polynomial.X + 1))).comp
    (polyRender (f := fun _ r => delimit (encodeNat r.tail.length))
      (polyAfterFrame.comp (polyTail.comp (polyLengthCode.comp polyDelimit))))
  unfold ordinalWords
  simpa [Function.comp_def] using h

private def indices (n : ℕ) := (List.finRange (n + 1)).reverse

private def keys (n : ℕ) : List (Tag n) :=
  [false, true].product ((indices n).product (indices n))

private theorem indices_mem {n : ℕ} (v : Fin (n + 1)) : v ∈ indices n := by
  simp [indices]

private theorem keys_mem {n : ℕ} (x : Tag n) : x ∈ keys n := by
  rcases x with ⟨b, v, j⟩
  cases b <;> simp [keys, indices_mem]

private theorem keys_nodup (n : ℕ) : (keys n).Nodup := by
  have hd : (indices n).Nodup := (List.nodup_reverse).2 (List.nodup_finRange _)
  exact (by decide : ([false, true] : List Bool).Nodup).product (hd.product hd)

private noncomputable def keyEquiv (n : ℕ) : Fin (keys n).length ≃ Tag n :=
  Equiv.ofBijective (keys n).get
    ⟨(List.nodup_iff_injective_get.mp (keys_nodup n)), fun t => by
      obtain ⟨i, hi, ht⟩ := List.getElem_of_mem (keys_mem t)
      exact ⟨⟨i, hi⟩, ht⟩⟩

private def encodeTag {n : ℕ} (x : Tag n) : Word :=
  delimit [x.1] ++ (delimit (encodeNat x.2.1.val) ++ encodeNat x.2.2.val)

private def tagPairs (ord : Word) : Word :=
  mapFrames (fun os v => mapFrames (fun a b => delimit (delimit a ++ b)) v os) ord ord

private theorem polyTagPairs : IsPolyTime tagPairs := by
  unfold tagPairs
  refine polyMap (f := fun os v => mapFrames (fun a b => delimit (delimit a ++ b)) v os)
    ?_ polyId polyId
  exact polyMap (f := fun a b => delimit (delimit a ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp polyDelimit) polyAfterFrame polyFirstFrame

private def tagWords (ord : Word) : Word :=
  let ps := tagPairs ord
  mapFrames (fun _ r => delimit (delimit [false] ++ r)) [] ps ++
    mapFrames (fun _ r => delimit (delimit [true] ++ r)) [] ps

private theorem polyTagWords : IsPolyTime tagWords := by
  unfold tagWords
  apply polyAppend
  · exact polyMap (f := fun _ r => delimit (delimit [false] ++ r))
      ((polyPack (polyConst [false]) polyAfterFrame).comp polyDelimit) (polyConst []) polyTagPairs
  · exact polyMap (f := fun _ r => delimit (delimit [true] ++ r))
      ((polyPack (polyConst [true]) polyAfterFrame).comp polyDelimit) (polyConst []) polyTagPairs

private theorem frames_append (a b : List Word) : frames (a ++ b) = frames a ++ frames b := by
  simp [frames]

private theorem indices_code (n : ℕ) :
    (indices n).map (fun i => encodeNat i.val) = (List.range (n + 1)).reverse.map encodeNat := by
  have h : (List.finRange (n + 1)).map Fin.val = List.range (n + 1) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp
  simp only [indices, List.map_reverse, ← h, List.map_map, Function.comp_def]

private theorem tagPairs_frames (ws : List Word) :
    tagPairs (frames ws) = frames ((ws.product ws).map (fun p => delimit p.1 ++ p.2)) := by
  unfold tagPairs
  simp only [mapFrames_frames]
  simp [frames, List.product, List.map_map, Function.comp_def, List.flatMap_def,
    List.flatten_flatten]

private def tagBit (t : Word) : Bool := (firstFrame t).headD false

private def tagVar (t : Word) : Word := firstFrame (afterFrame t)

private def tagPos (t : Word) : Word := afterFrame (afterFrame t)

private theorem polyTagBit : IsPolyTime tagBit := polyHead polyFirstFrame

private theorem polyTagVar : IsPolyTime tagVar := polyAfterFrame.comp polyFirstFrame

private theorem polyTagPos : IsPolyTime tagPos := polyAfterFrame.comp polyAfterFrame

private theorem decode_nat (n : ℕ) : decodeNat (encodeNat n) = n :=
  Option.some.inj (bitDecode_bitEncode n)

private def numEq (a b : Word) : Bool := decide (decodeNat a = decodeNat b)

private theorem numEq_poly {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => numEq (a s) (b s) := polyNatEq ha hb

private def cellBit (s : Word) : Bool :=
  let ctx := firstFrame s
  let y := firstFrame ctx
  let x := firstFrame (afterFrame ctx)
  let rest := afterFrame (afterFrame (afterFrame ctx))
  let n := firstFrame rest
  let φ := afterFrame rest
  let z := afterFrame s
  let clause := frameAt (tagPos x) φ
  let slot := frameAt (tagVar z) clause
  let moved := if tagBit z then
    if numEq (tagPos x) n then [] else encodeNat (decodeNat (tagPos x) + 1)
    else tagPos x
  let yAligned := numEq (tagVar y) (tagVar x)
  if tagBit x then
    tagBit y && yAligned && numEq (tagPos y) (tagPos x) &&
      (!(numEq (tagVar x) n && frameLt (tagPos x) φ) ||
        (!numEq (tagVar z) n && numEq (tagPos z) (tagPos x) &&
          slot.headD false && ((slot.tail.headD false) == tagBit z)))
  else
    (!tagBit y) && yAligned && numEq (tagPos y) moved &&
      numEq (tagVar z) (tagVar x) && numEq (tagPos z) (tagPos x)

private theorem polyCellBit : IsPolyTime cellBit := by
  let hctx := polyFirstFrame
  let hy := hctx.comp polyFirstFrame
  let hx := (hctx.comp polyAfterFrame).comp polyFirstFrame
  let hrest := ((hctx.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  let hn := hrest.comp polyFirstFrame
  let hφ := hrest.comp polyAfterFrame
  let hz := polyAfterFrame
  let hxp := hx.comp polyTagPos
  let hzp := hz.comp polyTagPos
  let hyp := hy.comp polyTagPos
  let hxv := hx.comp polyTagVar
  let hyv := hy.comp polyTagVar
  let hzv := hz.comp polyTagVar
  let hxb := hx.comp polyTagBit
  let hyb := hy.comp polyTagBit
  let hzb := hz.comp polyTagBit
  let hslot := polyFrameAt hzv (polyFrameAt hxp hφ)
  let hmove := polyIte hzb
    (polyIte (numEq_poly hxp hn) (polyConst [])
      (by simpa only [decode_nat] using polyEncodeAdd hxp (polyConst (encodeNat 1)))) hxp
  have htest := ((numEq_poly hxv hn).combine Bool.and (polyFrameLt hxp hφ))
  have hsign := (polyHead (hslot.comp polyTail)).combine (· == ·) hzb
  have hclause := ((polyNotB (numEq_poly hzv hn)).combine Bool.and (numEq_poly hzp hxp))
    |>.combine Bool.and (polyHead hslot) |>.combine Bool.and hsign
  have hleft := (hyb.combine Bool.and (numEq_poly hyv hxv))
    |>.combine Bool.and (numEq_poly hyp hxp)
    |>.combine Bool.and ((polyNotB htest).combine Bool.or hclause)
  have hright := ((polyNotB hyb).combine Bool.and (numEq_poly hyv hxv))
    |>.combine Bool.and (numEq_poly hyp hmove)
    |>.combine Bool.and (numEq_poly hzv hxv)
    |>.combine Bool.and (numEq_poly hzp hxp)
  unfold cellBit
  simpa only [Bool.and_assoc, Function.comp_apply] using polyIteB hxb hleft hright

private def cellWord (c z : Word) : Word :=
  if cellBit (delimit c ++ z) then delimit (encodeNat 0) else delimit (encodeNat 2)

private def rowWord (c : Word) : Word :=
  mapFrames cellWord c
    (firstFrame (afterFrame (afterFrame c)))

private def planeWord (c : Word) : Word :=
  mapFrames (fun c y => delimit (rowWord (delimit y ++ c))) c
    (firstFrame (afterFrame c))

private def tableWord (c : Word) : Word :=
  mapFrames (fun c x => delimit (planeWord (delimit x ++ c))) c (firstFrame c)

private theorem polyCellWord :
    IsPolyTime fun s => cellWord (firstFrame s) (afterFrame s) := by
  exact polyIte ((polyPack polyFirstFrame polyAfterFrame).comp polyCellBit)
    (polyConst (delimit (encodeNat 0))) (polyConst (delimit (encodeNat 2)))

private theorem polyRowWord : IsPolyTime rowWord :=
  polyMap polyCellWord polyId ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem polyPlaneWord : IsPolyTime planeWord :=
  polyMap (f := fun c y => delimit (rowWord (delimit y ++ c)))
    (((polyPack polyAfterFrame polyFirstFrame).comp polyRowWord).comp polyDelimit)
    polyId (polyAfterFrame.comp polyFirstFrame)

private theorem polyTableWord : IsPolyTime tableWord :=
  polyMap (f := fun c x => delimit (planeWord (delimit x ++ c)))
    (((polyPack polyAfterFrame polyFirstFrame).comp polyPlaneWord).comp polyDelimit)
    polyId polyFirstFrame

private theorem map_product_map {α β γ δ ε : Type} (xs : List α) (ys : List β)
    (f : α → γ) (g : β → δ) (h : γ × δ → ε) :
    ((xs.map f).product (ys.map g)).map h =
      (xs.product ys).map (fun p => h (f p.1, g p.2)) := by
  simp [List.product, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def]

private theorem tagWords_eq (s : Word) :
    tagWords (ordinalWords s) = frames ((keys s.length).map encodeTag) := by
  rw [ordinalWords_eq, ← indices_code]
  simp only [tagWords, tagPairs_frames, map_product_map, mapFrames_frames, List.map_map,
    Function.comp_def]
  simp [keys, List.product, frames, encodeTag, List.map_map, Function.comp_def]

private theorem next_val {n : ℕ} (j : Fin (n + 1)) (b : Bool) :
    (next j b).val = if b then if j.val = n then 0 else j.val + 1 else j.val := by
  cases b
  · rfl
  · simp [next, Fin.val_add_one, Fin.ext_iff]

private theorem cellBit_correct (s ks : Word) (x y z : Tag s.length) :
    cellBit (delimit (delimit (encodeTag y) ++ (delimit (encodeTag x) ++
      (delimit ks ++ (delimit (encodeNat s.length) ++ formulaWord s)))) ++ encodeTag z) = true
      ↔ allowed (requiredAt s) (literalAt s) x y z := by
  let φ := Cslib.Complexity.DenseSAT.decodeCNF s
  have hdec (ps : List Word) : undelimitBlocks (frames ps) = some ps :=
    undelimitBlocks_flatten_delimit ps
  have hlookup (j : ℕ) :
      (φ.map clauseWord).getD j [] = clauseWord (φ.getD j []) := by
    cases h : φ[j]? <;> simp [List.getD, h, clauseWord, frames]
  have hslot (v j : ℕ) :
      ((φ.getD j []).map slotWord).getD v [] =
        slotWord ((φ.getD j []).getD v none) := by
    generalize φ.getD j [] = row
    cases h : row[v]? <;> simp [List.getD, h, slotWord]
  have htest (v j : Fin (s.length + 1)) :
      frameAt (encodeNat v.val) (frameAt (encodeNat j.val) (formulaWord s)) =
        slotWord (literalAt s v j) := by
    rw [formulaWord_eq]
    change frameAt _ (frameAt _ (frames (φ.map clauseWord))) = _
    simp only [frameAt, hdec, decode_nat, hlookup, clauseWord, hslot]
    rfl
  have hreq (j : Fin (s.length + 1)) :
      frameLt (encodeNat j.val) (formulaWord s) = requiredAt s j := by
    simp only [formulaWord_eq, frameLt, hdec, decode_nat, List.length_map, requiredAt]
  have hmove (j : Fin (s.length + 1)) (b : Bool) :
      decodeNat (if b then if j.val = s.length then [] else encodeNat (j.val + 1)
        else encodeNat j.val) = (next j b).val := by
    rw [next_val]
    cases b <;> by_cases hj : j.val = s.length <;> simp [hj, show decodeNat [] = 0 from rfl]
  have hinj (a b : Fin (s.length + 1)) : a.val = b.val ↔ a = b := Fin.ext_iff.symm
  have hl (a : Fin (s.length + 1)) : a.val = s.length ↔ a = Fin.last s.length :=
    hinj a (Fin.last s.length)
  simp only [cellBit, tagBit, tagVar, tagPos, encodeTag, firstFrame_delimit,
    afterFrame_delimit, List.headD_cons, numEq, decode_nat, htest, hreq, decide_eq_true_eq]
  simp only [hmove]
  simp only [hinj, hl]
  rcases x with ⟨xb, xv, xj⟩
  rcases y with ⟨yb, yv, yj⟩
  rcases z with ⟨zb, zv, zj⟩
  cases xb <;> cases yb <;> cases zb <;>
    cases h : literalAt s (zv : Fin _) xj <;>
    cases hr : requiredAt s xj <;>
    simp [allowed, h, hr, slotWord, Bool.and_eq_true, Bool.or_eq_true] <;> tauto

open Classical in
private noncomputable def priceOf (s : Word) (x y z : Tag s.length) : ℕ :=
  if allowed (requiredAt s) (literalAt s) x y z then 0 else 2

private noncomputable def denseCube (s : Word) : ThreeDimensionalAssignmentInstance :=
  cube (keys s.length) (priceOf s)

private def reduction (s : Word) : Word :=
  let ks := tagWords (ordinalWords s)
  let d := encodeNat (2 * ((s.length + 1) * (s.length + 1)))
  let c := delimit ks ++ (delimit (encodeNat s.length) ++ formulaWord s)
  delimit d ++ (delimit d ++ (delimit d ++ (delimit (tableWord c) ++ encodeNat 1)))

private theorem polyReduction : IsPolyTime reduction := by
  have hk := polyOrdinalWords.comp polyTagWords
  have hn := polyLengthCode
  have hm : IsPolyTime fun s : Word => encodeNat (s.length + 1) := by
    simpa only [decode_nat] using polyEncodeAdd hn (polyConst (encodeNat 1))
  have hd₀ : IsPolyTime fun s : Word => encodeNat ((s.length + 1) * (s.length + 1)) := by
    simpa only [decode_nat] using polyEncodeMul hm hm
  have hd : IsPolyTime fun s : Word => encodeNat (2 * ((s.length + 1) * (s.length + 1))) := by
    simpa only [decode_nat] using polyEncodeMul (polyConst (encodeNat 2)) hd₀
  have hc := polyPack hk (polyPack hn polyFormulaWord)
  exact polyPack hd (polyPack hd (polyPack hd (polyPack (hc.comp polyTableWord)
    (polyConst (encodeNat 1)))))

private theorem reduction_eq (s : Word) : reduction s = bitEncode (denseCube s) := by
  classical
  let K := keys s.length
  let ks := frames (K.map encodeTag)
  let cs := delimit (encodeNat s.length) ++ formulaWord s
  let price := priceOf s
  have hcell (x y z : Tag s.length) :
      cellWord (delimit (encodeTag y) ++ (delimit (encodeTag x) ++ (delimit ks ++ cs)))
        (encodeTag z) = delimit (encodeNat (price x y z)) := by
    simp only [cellWord]
    have he := cellBit_correct s ks x y z
    by_cases h : allowed (requiredAt s) (literalAt s) x y z
    · simp [price, priceOf, h, cs, he.mpr h]
    · have hb : ¬ cellBit (delimit (delimit (encodeTag y) ++ (delimit (encodeTag x) ++
          (delimit ks ++ cs))) ++ encodeTag z) = true := fun ht => h (he.mp ht)
      simp [price, priceOf, h, hb]
  have enum (f : Word → Word → Word) (c : Word) :
      mapFrames f c ks = (K.map fun x => f c (encodeTag x)).flatten := by
    rw [show ks = frames (K.map encodeTag) from rfl, mapFrames_frames, List.map_map]
    rfl
  have hrow (x y : Tag s.length) :
      rowWord (delimit (encodeTag y) ++ (delimit (encodeTag x) ++ (delimit ks ++ cs))) =
        bitEncode (K.map (price x y)) := by
    unfold rowWord
    simp only [afterFrame_delimit, firstFrame_delimit]
    rw [enum]
    simp only [hcell, bitEncode_list, frames, List.map_map, Function.comp_def,
      BinaryNatEncoding.bitEncode_nat]
  have hplane (x : Tag s.length) :
      planeWord (delimit (encodeTag x) ++ (delimit ks ++ cs)) =
        bitEncode (K.map (fun y => K.map (price x y))) := by
    unfold planeWord
    simp only [afterFrame_delimit, firstFrame_delimit]
    rw [enum]
    simp only [hrow, bitEncode_list, frames, List.map_map, Function.comp_def]
  have htable : tableWord (delimit ks ++ cs) =
      bitEncode (K.map fun x => K.map fun y => K.map (price x y)) := by
    unfold tableWord
    simp only [firstFrame_delimit]
    rw [enum]
    simp only [hplane, bitEncode_list, frames, List.map_map, Function.comp_def]
  have hlen : K.length = 2 * ((s.length + 1) * (s.length + 1)) := by
    unfold K keys
    have len {α β : Type} (xs : List α) (ys : List β) :
        (xs.product ys).length = xs.length * ys.length :=
      List.length_product xs ys
    rw [len, len]
    simp [indices]
  let d := encodeNat (2 * ((s.length + 1) * (s.length + 1)))
  change (let ts := tagWords (ordinalWords s)
          delimit d ++ (delimit d ++ (delimit d ++
            (delimit (tableWord (delimit ts ++ cs)) ++ encodeNat 1)))) = _
  rw [tagWords_eq]
  change delimit d ++ (delimit d ++ (delimit d ++
      (delimit (tableWord (delimit ks ++ cs)) ++ encodeNat 1))) = _
  rw [htable]
  have hd : d = encodeNat K.length := congrArg encodeNat hlen.symm
  rw [hd]
  change _ = bitEncode (cube K price)
  have pairCode {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [cube, pairCode, BinaryNatEncoding.bitEncode_nat]

private theorem dense_correct (s : Word) :
    Cslib.Complexity.DenseSAT.denseSatDec s = threeDimensionalAssignmentDec (reduction s) := by
  classical
  rw [Bool.eq_iff_iff, reduction_eq]
  simp only [Cslib.Complexity.DenseSAT.denseSatDec, threeDimensionalAssignmentDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  refine (dense_iff s).trans ?_
  rw [denseCube, and_iff_right (cube_wellFormed _ _)]
  exact ((cube_feasible _ _ (keyEquiv s.length) (fun _ => rfl)).trans (allowed_iff _ _)).symm

/-- **SAT reduces to 3-DIMENSIONAL ASSIGNMENT.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM 3-DIMENSIONAL ASSIGNMENT; Crama
and Spieksma (1992); Karp (1972). -/
public theorem satDec_polyManyOneRed_threeDimensionalAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeDimensionalAssignmentDec := by
  obtain ⟨f, hf, he⟩ := Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard
    Cslib.CookLevin.satDec Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨reduction ∘ f, hf.comp polyReduction, fun x => (he x).trans (dense_correct (f x))⟩

/-- A polynomial-time map takes every bit string to a well-formed assignment cube of positive
side with costs zero or two and budget one. SAT accepts the input exactly when two permutations
of the indices select zero entries, using each index on each axis exactly once. -/
public theorem satDec_reduction_zeroCostPermutations :
    ∃ r : List Bool → List Bool, IsPolyTime r ∧ ∀ s, ∃ q : ℕ, ∃ t : List (List (List ℕ)),
      0 < q ∧ r s = bitEncode (q, q, q, t, (1 : ℕ)) ∧ WellFormed (q, q, q, t, 1) ∧
      (∀ a, cost (q, q, q, t, 1) a = 0 ∨ cost (q, q, q, t, 1) a = 2) ∧
      (Cslib.CookLevin.satDec s = true ↔ ∃ f g : Equiv.Perm (Fin q),
        ∀ x, cost (q, q, q, t, 1) (x, f x, g x) = 0) := by
  classical
  obtain ⟨u, hu, he⟩ := Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard
    Cslib.CookLevin.satDec Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  refine ⟨reduction ∘ u, hu.comp polyReduction, fun s => ?_⟩
  let v := u s
  let K := keys v.length
  let e := keyEquiv v.length
  let P := allowed (requiredAt v) (literalAt v)
  have hp : 0 < K.length := List.length_pos_of_mem (keys_mem (false, 0, 0))
  refine ⟨K.length, (denseCube v).2.2.2.1, hp, reduction_eq v, cube_wellFormed K (priceOf v),
    ?_, ?_⟩
  · intro a
    have h := cube_cost K (priceOf v) a
    unfold priceOf at h
    split at h
    · exact Or.inl h
    · exact Or.inr h
  · rw [he s, dense_correct, reduction_eq]
    simp only [threeDimensionalAssignmentDec, bitDecode_bitEncode, decide_eq_true_eq,
      denseCube, and_iff_right (cube_wellFormed _ _)]
    refine (cube_feasible K P e (fun _ => rfl)).trans ?_
    have hz (x y z : Fin K.length) : cost (cube K (priceOf v)) (x, y, z) = 0 ↔
        P (e x) (e y) (e z) := by
      have h : cost (cube K (priceOf v)) (x, y, z) = (if P (e x) (e y) (e z) then 0 else 2) :=
        cube_cost K (priceOf v) (x, y, z)
      exact (congrArg (· = 0) h).to_iff.trans (by split <;> simp [*])
    constructor
    · rintro ⟨f, g, h⟩
      refine ⟨e.trans (f.trans e.symm), e.trans (g.trans e.symm), fun x => (hz _ _ _).2 ?_⟩
      simpa using h (e x)
    · rintro ⟨f, g, h⟩
      refine ⟨e.symm.trans (f.trans e), e.symm.trans (g.trans e), fun x => ?_⟩
      simpa using (hz _ _ _).1 (h (e.symm x))

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment
