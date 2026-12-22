/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Mahaney's theorem

`MetaMathlibExt.Complexity.KeyTheorems.Mahaney.mahaney` proves that a sparse NP-complete
language implies P = NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Mahaney

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Sparse decision problems.** A decision problem $L$ is sparse when there is a polynomial $p$
with natural-number coefficients such that, for every natural number $n$, the set of bitstrings
of length at most $n$ accepted by $L$ is finite and has at most $p(n)$ elements. -/
def Sparse (L : MetaMathlibExt.ComplexityTheory.DecisionProblem) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n,
    Set.Finite {x : List Bool | x.length ≤ n ∧ L x = true} ∧
    Set.ncard {x : List Bool | x.length ≤ n ∧ L x = true} ≤ p.eval n

/-- **NP-complete decision problems.** A decision problem $L$ is NP-complete when $L$ is in NP
and every decision problem in NP has a polynomial-time many-one reduction to $L$. -/
def NPComplete (L : MetaMathlibExt.ComplexityTheory.DecisionProblem) : Prop :=
  L ∈ MetaMathlibExt.ComplexityTheory.NP ∧
    ∀ L' : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L' ∈ MetaMathlibExt.ComplexityTheory.NP →
      Cslib.CookLevin.PolyManyOneRed L' L

section Helpers

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Words := List Bits

private def pack (a b : Bits) := delimit a ++ b

private def frames (xs : Words) := (xs.map delimit).flatten

private theorem pid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩

private theorem ple {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => decide ((a x).length ≤ (b x).length)) :=
  (polyPair hb ha).comp polyLengthLe

private def strip (s : Bits) :=
  if (firstFrame s).isEmpty then s else pack (firstFrame s).tail (afterFrame s).tail

private theorem strip_run (x y : Bits) (n : ℕ) (h : x.length ≤ n) :
    strip^[n] (pack x y) = pack [] (y.drop x.length) := by
  induction n generalizing x y with
  | zero =>
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases x with
    | nil =>
      have e : strip (pack [] y) = pack [] y := by simp [strip, pack]
      rw [e, Function.iterate_fixed e]
      simp
    | cons b x =>
      have he : strip (pack (b :: x) y) = pack x y.tail := by simp [strip, pack]
      rw [he, ih x y.tail (by simpa using h)]
      cases y <;> simp

private theorem pdrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have h : IsPolyTime strip := polyIte (polyFirstFrame.comp polyIsEmpty) pid
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := h.iterate 3 (by
    intro s
    have := length_frames s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold strip
    split
    · omega
    · simp only [pack, List.length_append, length_delimit, List.length_tail]
      omega)
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 1
  funext x
  simp only [Function.comp_apply]
  erw [strip_run (a x) (b x) _ (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit]
    omega)]
  simp [pack]

-- Pad each state to the initial allocation so that a single transition never increases
-- the length of a well-formed machine input.
private def pad (s space : Bits) := pack s (space.drop (s ++ s).length)

private def transition (f : Bits → Bits) (s : Bits) :=
  let a := firstFrame s
  let b := f a
  let space := (a ++ a) ++ afterFrame s
  if (b ++ b).length ≤ space.length then pad b space else s

private theorem transition_poly {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (transition f) := by
  have hb := polyFirstFrame.comp hf
  have hs := polyAppend (polyAppend polyFirstFrame polyFirstFrame) polyAfterFrame
  unfold transition pad pack
  simpa only [decide_eq_true_eq, Function.comp_apply] using
    polyIte (ple (polyAppend hb hb) hs) (polyPack hb (pdrop (polyAppend hb hb) hs)) pid


private theorem transition_bound (f : Bits → Bits) (s : Bits) :
    (bitEncode (transition f s)).length ≤ (bitEncode s).length + 3 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := length_frames s
  simp only [transition, List.length_append]
  split
  · simp only [pad, pack, List.length_append, length_delimit, List.length_drop]
    omega
  · omega

private theorem pad_length {s space : Bits} (h : 2 * s.length ≤ space.length) :
    (pad s space).length = space.length + 1 := by
  simp only [pad, pack, List.length_append, length_delimit, List.length_drop]
  omega

private theorem transition_run (f : Bits → Bits) (s space : Bits)
    (h : ∀ i, 2 * (f^[i] s).length ≤ space.length) (n : ℕ) :
    firstFrame ((transition f)^[n] (pad s space)) = f^[n] s ∧
    ((transition f)^[n] (pad s space)).length = space.length + 1 ∧
    2 * (firstFrame ((transition f)^[n] (pad s space))).length +
      (afterFrame ((transition f)^[n] (pad s space))).length = space.length := by
  induction n with
  | zero =>
    have h₀ : 2 * s.length ≤ space.length := h 0
    simp only [Function.iterate_zero_apply, pad, pack, firstFrame_delimit, afterFrame_delimit,
      List.length_append, length_delimit, List.length_drop, true_and, eq_self]
    omega
  | succ n ih =>
    have hn := h (n + 1)
    rw [Function.iterate_succ_apply'] at hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f]
    obtain ⟨ha, _, hb⟩ := ih
    rw [ha] at hb
    simp only [transition, ha, List.length_append]
    rw [ite_eq_left (by omega)]
    simp only [pad, pack, List.length_append] at hb
    simp only [pad, pack, firstFrame_delimit, afterFrame_delimit, List.length_append,
      length_delimit, List.length_drop, true_and, eq_self]
    omega

private class Code (α : Type) where
  enc : α → Bits

open Code

private instance : Code Bits := ⟨id⟩
private instance : Code Words := ⟨frames⟩
private instance : Code Bool := ⟨fun b => [b]⟩

variable {A B C : Type}

private instance [Code A] [Code B] : Code (A × B) := ⟨fun z => pack (enc z.1) (enc z.2)⟩

private def Fast [Code A] [Code B] (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ a, g (enc a) = enc (f a)

private theorem Fast.thenDo [Code A] [Code B] [Code C] {f : A → B} {g : B → C}
    (hf : Fast f) (hg : Fast g) :
    Fast (fun x => g (f x)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, hu.comp hv, fun x => by simp [eu, ev]⟩

private theorem fid [Code A] : Fast (fun x : A => x) := ⟨_, pid, fun _ => rfl⟩

private theorem fc [Code A] [Code B] (b : B) : Fast (fun _ : A => b) :=
  ⟨_, polyConst (enc b), fun _ => rfl⟩

private theorem Fast.pair [Code A] [Code B] [Code C] {f : A → B} {g : A → C}
    (hf : Fast f) (hg : Fast g) :
    Fast (fun x => (f x, g x)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyPack hu hv, fun x => by rw [eu, ev]; rfl⟩

private theorem Fast.left [Code A] [Code B] [Code C] {f : A → B × C}
    (hf : Fast f) : Fast (fun x => (f x).1) :=
  hf.thenDo (g := Prod.fst) ⟨_, polyFirstFrame, fun _ => firstFrame_delimit _ _⟩

private theorem Fast.right [Code A] [Code B] [Code C] {f : A → B × C}
    (hf : Fast f) : Fast (fun x => (f x).2) :=
  hf.thenDo (g := Prod.snd) ⟨_, polyAfterFrame, fun _ => afterFrame_delimit _ _⟩

private theorem Fast.branch [Code A] [Code B] {b : A → Bool} {f g : A → B}
    (hb : Fast b)
    (hf : Fast f)
    (hg : Fast g) : Fast (fun x => if b x then f x else g x) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  obtain ⟨w, hw, ew⟩ := hb
  refine ⟨_, polyIte (polyHead hw) hu hv, fun x => ?_⟩
  rw [eu, ev, ew]
  change (if (b x) then _ else _) = _
  by_cases e : b x = true <;> simp [e]

private theorem Fast.loop [Code A] [Code B] {f : B → B} {init : A → B} {space : A → Bits}
    (hf : Fast f) (hi : Fast init) (hs : Fast space)
    (bound : ∀ x i, 2 * (enc (f^[i] (init x))).length ≤ (space x).length)
    {ans : A → B} (done : ∀ x n, (space x).length ≤ n → f^[n] (init x) = ans x) :
    Fast ans := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨u, hu, eu⟩ := hi
  obtain ⟨v, hv, ev⟩ := hs
  have hp := polyPack hu (pdrop (polyAppend hu hu) hv)
  have ht := (transition_poly hg).iterate 3 (transition_bound g)
  refine ⟨_, (hp.comp ht).comp polyFirstFrame, fun x => ?_⟩
  have eq (i : ℕ) : g^[i] (enc (init x)) = enc (f^[i] (init x)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, eg]
  simp only [Function.comp_apply, eu, ev]
  let s := pad (enc (init x)) (space x)
  change firstFrame ((transition g)^[(bitEncode s).length + 1] s) = _
  have h (i : ℕ) : 2 * (g^[i] (enc (init x))).length ≤ (space x).length := by
    rw [eq]
    exact bound x i
  rw [(transition_run g _ _ h _).1, eq, done]
  rw [length_bitEncode_bits, pad_length (show 2 * (enc (init x)).length ≤ (space x).length
    from bound x 0)]
  omega

private theorem Fast.raw [Code A] {f : A → Bits} {g : Bits → Bits}
    (hf : Fast f) (hg : IsPolyTime g) : Fast (fun x => g (f x)) :=
  hf.thenDo (g := g) ⟨_, hg, fun _ => rfl⟩

private theorem Fast.out [Code A] [Code B] {f : A → B} (hf : Fast f) :
    Fast (fun x => enc (f x)) :=
  hf.thenDo (g := enc) ⟨_, pid, fun _ => rfl⟩

private theorem Fast.join [Code A] {f g : A → Bits} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x ++ g x) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyAppend hu hv, fun x => congrArg₂ (· ++ ·) (eu x) (ev x)⟩

private theorem Fast.test [Code A] {f : A → Bits} {g : Bits → Bool}
    (hf : Fast f) (hg : IsPolyTime g) : Fast (fun x => g (f x)) :=
  hf.thenDo (g := g) ⟨_, hg.comp polyEncode, fun _ => rfl⟩

private theorem Fast.le [Code A] {f g : A → Bits} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => decide ((f x).length ≤ (g x).length)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, (ple hu hv).comp polyEncode, fun x => ?_⟩
  simp only [Function.comp_apply, eu, ev]
  rfl

private theorem Fast.cons [Code A] {f : A → Bits} {g : A → Words}
    (hf : Fast f) (hg : Fast g) : Fast (fun x => f x :: g x) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyPack hu hv, fun x => ?_⟩
  rw [eu, ev]
  rfl

private theorem Fast.cat [Code A] {f g : A → Words} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x ++ g x) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyAppend hu hv, fun x => ?_⟩
  rw [eu, ev]
  change frames _ ++ frames _ = frames _
  simp [frames]

private theorem Fast.hd [Code A] {f : A → Words} (hf : Fast f) :
    Fast (fun x => (f x).headD []) := by
  apply hf.thenDo (g := fun xs => xs.headD [])
  refine ⟨_, polyFirstFrame, ?_⟩
  rintro (_ | ⟨a, xs⟩)
  · rfl
  · exact firstFrame_delimit a (frames xs)

private theorem Fast.tl [Code A] {f : A → Words} (hf : Fast f) :
    Fast (fun x => (f x).tail) := by
  apply hf.thenDo (g := List.tail)
  refine ⟨_, polyAfterFrame, ?_⟩
  rintro (_ | ⟨a, xs⟩)
  · rfl
  · exact afterFrame_delimit a (frames xs)

private theorem fany [Code A] {P : A → Bits → Bool}
    (hp : Fast (fun z : A × Bits => P z.1 z.2)) :
    Fast (fun z : A × Words => z.2.any (P z.1)) := by
  obtain ⟨u, hu, eu⟩ := hp
  let q := fun a b => (u (pack a b)).headD false
  have hq : IsPolyTime (fun s => q (firstFrame s) (afterFrame s)) :=
    polyHead ((polyPack polyFirstFrame polyAfterFrame).comp hu)
  refine ⟨_, (polyAnyF hq polyFirstFrame polyAfterFrame).comp polyEncode, ?_⟩
  rintro ⟨a, xs⟩
  have eq : q (enc a) = P a := by
    funext b
    have e : u (pack (enc a) b) = [P a b] := eu (a, b)
    simp [q, e]
  change bitEncode (anyF q (firstFrame (delimit (enc a) ++ frames xs))
    (afterFrame (delimit (enc a) ++ frames xs))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, anyF, frames,
    undelimitBlocks_flatten_delimit, eq]
  rfl

private theorem frame_cons (a : Bits) (xs : Words) :
    (frames (a :: xs)).length = 2 * a.length + 1 + (frames xs).length := by
  change (delimit a ++ frames xs).length = _
  rw [List.length_append, length_delimit]

private theorem frame_append (xs ys : Words) :
    (frames (xs ++ ys)).length = (frames xs).length + (frames ys).length := by
  simp [frames]

private theorem count_le (xs : Words) : xs.length ≤ (frames xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [frame_cons, List.length_cons]; omega

private theorem pair_len [Code A] [Code B] (a : A) (b : B) :
    (enc (a, b)).length = 2 * (enc a).length + 1 + (enc b).length := by
  change (delimit (enc a) ++ enc b).length = _
  rw [List.length_append, length_delimit]

private def walk (emit : A → Bits → Words → Words) (a : A) : Words → Words
  | [] => []
  | b :: xs => emit a b xs ++ walk emit a xs

private def scanStep (emit : A → Bits → Words → Words) (z : A × Words × Words) :
    A × Words × Words :=
  if (frames z.2.1).isEmpty then z
  else (z.1, z.2.1.tail, z.2.2 ++ emit z.1 (z.2.1.headD []) z.2.1.tail)

private theorem scan_run (emit : A → Bits → Words → Words) (a : A)
    (xs ys : Words) (n : ℕ) (hn : xs.length ≤ n) :
    (scanStep emit)^[n] (a, xs, ys) = (a, [], ys ++ walk emit a xs) := by
  induction xs generalizing n ys with
  | nil =>
    rw [Function.iterate_fixed (show scanStep emit (a, [], ys) = (a, [], ys) by rfl)]
    simp [walk]
  | cons b xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Function.iterate_succ_apply]
      have eq : scanStep emit (a, b :: xs, ys) = (a, xs, ys ++ emit a b xs) := by
        have he : (frames (b :: xs)).isEmpty = false := by
          cases b <;> rfl
        simp [scanStep, he]
      rw [eq, ih _ n (by simpa using hn), walk, List.append_assoc]

private theorem fast_walk [Code A] (emit : A → Bits → Words → Words)
    (he : Fast (fun z : A × Bits × Words => emit z.1 z.2.1 z.2.2))
    (hb : ∀ a b xs, (frames (emit a b xs)).length ≤ 6 * (2 * b.length + 1)) :
    Fast (fun z : A × Words => walk emit z.1 z.2) := by
  have i : Fast (fun z : A × Words × Words => z) := fid
  have j : Fast (fun z : A × Words => z) := fid
  have step : Fast (scanStep emit) :=
    (i.right.left.out.test polyIsEmpty).branch i
      (i.left.pair (i.right.left.tl.pair (i.right.right.cat
        ((i.left.pair (i.right.left.hd.pair i.right.left.tl)).thenDo he))))
  let size := fun z : A × Words × Words =>
    2 * (enc z.1).length + 2 + 6 * (frames z.2.1).length + (frames z.2.2).length
  have dec (z) : size (scanStep emit z) ≤ size z := by
    rcases z with ⟨a, xs, ys⟩
    simp only [scanStep]
    split
    · exact le_rfl
    · cases xs with
      | nil => simp [frames] at *
      | cons b xs =>
        simp only [size, List.tail_cons, List.headD_cons, frame_append, frame_cons]
        have := hb a b xs
        omega
  let p : Polynomial ℕ := Polynomial.C 20 * Polynomial.X + Polynomial.C 10
  have h : Fast (fun z : A × Words => (z.1, ([] : Words), walk emit z.1 z.2)) := by
    apply step.loop (j.left.pair (j.right.pair (fc ([] : Words)))) (j.out.raw (polySize p))
    · rintro ⟨a, xs⟩ n
      have aux (z : A × Words × Words) : (enc z).length ≤ size z := by
        rcases z with ⟨a, us, vs⟩
        rw [pair_len, pair_len]
        change 2 * (enc a).length + 1 + (2 * (frames us).length + 1 + (frames vs).length) ≤ _
        simp only [size]
        omega
      have mono (z) : size ((scanStep emit)^[n] z) ≤ size z := by
        induction n with
        | zero => exact le_rfl
        | succ n ih => rw [Function.iterate_succ_apply']; exact (dec _).trans ih
      refine (Nat.mul_le_mul_left 2 ((aux _).trans (mono _))).trans ?_
      simp only [List.length_replicate, p, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, pair_len, size]
      change 2 * (2 * (enc a).length + 2 + 6 * (frames xs).length + 0) ≤
        20 * (2 * (enc a).length + 1 + (frames xs).length) + 10
      omega
    · rintro ⟨a, xs⟩ n hn
      simp only [List.length_replicate, p, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, pair_len] at hn
      have : xs.length ≤ (enc xs).length := count_le xs
      simpa using scan_run emit a xs [] n (by omega)
  exact h.right.right

private theorem Fast.same [Code A] {f g : A → Bits} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => decide (f x = g x)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  let q := fun (_ a b : Bits) => a.headD false == b.headD false
  have hq : IsPolyTime (fun s => q (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :=
    IsPolyTime.combine (· == ·) (polyHead (polyAfterFrame.comp polyFirstFrame))
      (polyHead (polyAfterFrame.comp polyAfterFrame))
  have e (x y : Bits) : all2 q [] (bitEncode x) (bitEncode y) = decide (x = y) := by
    change all2 q [] ((x.map bitEncode).map delimit).flatten
      ((y.map bitEncode).map delimit).flatten = _
    rw [all2_frames]
    apply Bool.eq_iff_iff.mpr
    induction x generalizing y with
    | nil => cases y <;> simp
    | cons b x ih =>
      cases y with
      | nil => simp
      | cons c y =>
        have hb (d : Bool) : (bitEncode d).headD false = d := rfl
        simp only [List.length_map, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
        simp only [List.length_cons, Nat.succ.injEq, List.map_cons, List.zip_cons_cons,
          List.all_cons, Bool.and_eq_true, q, hb, beq_iff_eq, List.cons.injEq]
        specialize ih y
        unfold q at ih
        tauto
  refine ⟨_, (polyAll2 hq (polyConst []) (hu.comp polyEncode)
    (hv.comp polyEncode)).comp polyEncode, fun x => ?_⟩
  simp only [Function.comp_apply, eu, ev, e]
  rfl

-- Keep the last representative of each fibre of the reduction.
private def keep (k : Bits → Bits) (b : Bits) (xs : Words) : Words :=
  if xs.any (fun c => decide (k b = k c)) then [] else [b]

private def reps (k : Bits → Bits) : Words → Words :=
  walk (fun (_ : Bits) => keep k) []

private theorem reps_spec (k : Bits → Bits) (xs : Words) :
    reps k xs ⊆ xs ∧ (frames (reps k xs)).length ≤ (frames xs).length ∧
    ((reps k xs).map k).Nodup ∧ ∀ b ∈ xs, k b ∈ (reps k xs).map k := by
  induction xs with
  | nil => simp [reps, walk]
  | cons b xs ih =>
    obtain ⟨sub, len, nd, cov⟩ := ih
    have eq : reps k (b :: xs) = keep k b xs ++ reps k xs := rfl
    rw [eq, frame_cons]
    unfold keep
    split
    next h =>
      obtain ⟨c, hc, e⟩ := List.any_eq_true.mp h
      rw [List.nil_append]
      refine ⟨fun _ hx => List.mem_cons_of_mem _ (sub hx), by omega, nd, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rw [of_decide_eq_true e]
        exact cov c hc
      · exact cov d hd
    next h =>
      rw [List.singleton_append, frame_cons, List.map_cons, List.nodup_cons]
      refine ⟨List.cons_subset_cons _ sub, by omega, ⟨?_, nd⟩, ?_⟩
      · intro hm
        obtain ⟨c, hc, e⟩ := List.mem_map.mp hm
        exact h (List.any_eq_true.mpr ⟨c, sub hc, decide_eq_true e.symm⟩)
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (cov d hd)

private theorem fast_reps [Code A] (k : A → Bits → Bits)
    (hk : Fast (fun z : A × Bits => k z.1 z.2)) :
    Fast (fun z : A × Words => reps (k z.1) z.2) := by
  let emit := fun a => keep (k a)
  have he : Fast (fun z : A × Bits × Words => emit z.1 z.2.1 z.2.2) := by
    have i : Fast (fun z : A × Bits × Words => z) := fid
    have j : Fast (fun z : (A × Bits) × Bits => z) := fid
    have h := fany (P := fun z : A × Bits => fun b => decide (k z.1 z.2 = k z.1 b))
      ((j.left.thenDo hk).same ((j.left.left.pair j.right).thenDo hk))
    exact (((i.left.pair i.right.left).pair i.right.right).thenDo h).branch
      (fc ([] : Words)) (i.right.left.cons (fc ([] : Words)))
  have eq (a : A) (xs : Words) : reps (k a) xs = walk emit a xs := by
    unfold reps
    induction xs with
    | nil => rfl
    | cons b xs ih => simp only [walk, ih]; rfl
  simp only [eq]
  apply fast_walk emit he
  intro a b xs
  unfold emit keep
  split
  · simp [frames]
  · rw [frame_cons]
    change 2 * b.length + 1 + 0 ≤ _
    omega

private abbrev Key := Bits → Bits → Bits → Bits

private def trim (k : Key) (x cap : Bits) (xs : Words) : Words :=
  let a := xs.headD []
  let ys := reps (k x a) xs.tail
  if (frames xs.tail).length ≤ cap.length then xs
  else if (frames ys).length ≤ cap.length then a :: ys else ys

private theorem fast_trim (k : Key)
    (hk : Fast (fun z : (Bits × Bits) × Bits => k z.1.1 z.1.2 z.2)) :
    Fast (fun z : Bits × Bits × Words => trim k z.1 z.2.1 z.2.2) := by
  have i : Fast (fun z : Bits × Bits × Words => z) := fid
  have xs := i.right.right
  have ys := ((i.left.pair xs.hd).pair xs.tl).thenDo
    (fast_reps (fun z : Bits × Bits => k z.1 z.2) hk)
  have h := (xs.tl.out.le i.right.left).branch xs
    ((ys.out.le i.right.left).branch (xs.hd.cons ys) ys)
  simpa only [decide_eq_true_eq, trim, Code.enc, instCodeWords] using h

private theorem trim_len (k : Key) (x cap : Bits) (xs : Words) :
    (frames (trim k x cap xs)).length ≤ (frames xs).length ∧
    (cap.length < (frames xs.tail).length →
      (frames (trim k x cap xs)).length < (frames xs).length) := by
  cases xs with
  | nil => simp [trim, frames]
  | cons b xs =>
    have hl := (reps_spec (k x b) xs).2.1
    have e : trim k x cap (b :: xs) =
        if (frames xs).length ≤ cap.length then b :: xs else
        if (frames (reps (k x b) xs)).length ≤ cap.length then b :: reps (k x b) xs
        else reps (k x b) xs := rfl
    rw [e, List.tail_cons, frame_cons]
    split
    · rw [frame_cons]; omega
    · split
      · rw [frame_cons]; omega
      · omega

private def prune (k : Key) (x cap : Bits) (xs : Words) :=
  (trim k x cap)^[(frames xs).length] xs

private theorem trim_done (k : Key) (x cap : Bits) (xs : Words) (n : ℕ)
    (hn : (frames xs).length ≤ n) :
    (frames ((trim k x cap)^[n] xs).tail).length ≤ cap.length := by
  induction n generalizing xs with
  | zero =>
    have := count_le xs
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hx, frames]
  | succ n ih =>
    by_cases h : (frames xs.tail).length ≤ cap.length
    · rw [Function.iterate_fixed (show trim k x cap xs = xs by simp [trim, h])]
      exact h
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have := (trim_len k x cap xs).2 (by omega); omega)

private theorem fast_prune (k : Key)
    (hk : Fast (fun z : (Bits × Bits) × Bits => k z.1.1 z.1.2 z.2)) :
    Fast (fun z : Bits × Bits × Words => prune k z.1 z.2.1 z.2.2) := by
  let step := fun z : Bits × Bits × Words => (z.1, z.2.1, trim k z.1 z.2.1 z.2.2)
  have i : Fast (fun z : Bits × Bits × Words => z) := fid
  have st : Fast step := i.left.pair (i.right.left.pair (fast_trim k hk))
  have eq (x c : Bits) (xs : Words) (n : ℕ) :
      step^[n] (x, c, xs) = (x, c, (trim k x c)^[n] xs) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  have h : Fast (fun z : Bits × Bits × Words => (z.1, z.2.1, prune k z.1 z.2.1 z.2.2)) := by
    apply st.loop i (i.out.join i.out)
    · rintro ⟨x, c, xs⟩ n
      have hl : (frames ((trim k x c)^[n] xs)).length ≤ (frames xs).length := by
        induction n with
        | zero => exact le_rfl
        | succ n ih => rw [Function.iterate_succ_apply']; exact (trim_len _ _ _ _).1.trans ih
      rw [eq, List.length_append, pair_len, pair_len, pair_len, pair_len]
      change (enc ((trim k x c)^[n] xs)).length ≤ (enc xs).length at hl
      omega
    · rintro ⟨x, c, xs⟩ n hn
      rw [eq]
      simp only [List.length_append, pair_len] at hn
      have le : (frames xs).length ≤ n := by
        change (enc xs).length ≤ n
        omega
      have hfix : trim k x c (prune k x c xs) = prune k x c xs := by
        have he := trim_done k x c xs _ le_rfl
        unfold prune
        simp only [trim, he, ite_true]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
      unfold prune at hfix
      rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed hfix]
      rfl
  exact h.right.right

private def live (P : Bits → Prop) (xs : Words) := ∃ a ∈ xs, P a

private theorem live_cons (P : Bits → Prop) (b : Bits) (xs : Words) :
    live P (b :: xs) ↔ P b ∨ live P xs := by simp [live]

private theorem prune_spec (k : Key) (x cap : Bits) (P : Bits → Prop) (m : ℕ)
    (L : DecisionProblem) (hk : ∀ a b : Bits, a.length = m → b.length = m →
      (L (k x a b) ↔ P a ∨ P b))
    (small : ∀ a : Bits, a.length = m → P a → ∀ ys : Words,
      (∀ b ∈ ys, b.length = m) → (ys.map (k x a)).Nodup →
      (frames ys).length ≤ cap.length)
    (xs : Words) (hx : ∀ b ∈ xs, b.length = m) :
    (∀ b ∈ prune k x cap xs, b.length = m) ∧
    (live P (prune k x cap xs) ↔ live P xs) ∧
    (frames (prune k x cap xs)).length ≤ 2 * m + 1 + cap.length := by
  have step (us : Words) (hu : ∀ b ∈ us, b.length = m) :
      (∀ b ∈ trim k x cap us, b.length = m) ∧ (live P (trim k x cap us) ↔ live P us) := by
    cases us with
    | nil => simp [trim, frames]
    | cons a us =>
      have ha := hu a List.mem_cons_self
      have ht (b) (h : b ∈ us) := hu b (List.mem_cons_of_mem _ h)
      let ys := reps (k x a) us
      obtain ⟨sub, _, nd, cov⟩ := reps_spec (k x a) us
      have hy : ∀ b ∈ ys, b.length = m := fun b h => ht b (sub h)
      have eq : (P a ∨ live P ys) ↔ (P a ∨ live P us) := by
        constructor
        · rintro (h | ⟨b, hb, ph⟩)
          · exact Or.inl h
          · exact Or.inr ⟨b, sub hb, ph⟩
        · rintro (h | ⟨b, hb, ph⟩)
          · exact Or.inl h
          obtain ⟨c, hc, e⟩ := List.mem_map.mp (cov b hb)
          have he := (hk a b ha (ht b hb)).mpr (Or.inr ph)
          rw [← e] at he
          exact ((hk a c ha (hy c hc)).mp he).imp_right fun h => ⟨c, hc, h⟩
      change (∀ b ∈ (if (frames us).length ≤ cap.length then a :: us else
        if (frames ys).length ≤ cap.length then a :: ys else ys), b.length = m) ∧
        (live P (if (frames us).length ≤ cap.length then a :: us else
          if (frames ys).length ≤ cap.length then a :: ys else ys) ↔ live P (a :: us))
      by_cases h : (frames us).length ≤ cap.length
      · rw [ite_eq_left h]; exact ⟨hu, Iff.rfl⟩
      rw [ite_eq_right h]
      by_cases h' : (frames ys).length ≤ cap.length
      · rw [ite_eq_left h', live_cons, live_cons]
        exact ⟨by simpa only [List.forall_mem_cons] using And.intro ha hy, eq⟩
      · rw [ite_eq_right h', live_cons]
        have hp : ¬ P a := fun p => h' (small a ha p ys hy nd)
        exact ⟨hy, by simpa only [hp, false_or] using eq⟩
  have iter (n : ℕ) :
      (∀ b ∈ (trim k x cap)^[n] xs, b.length = m) ∧
      (live P ((trim k x cap)^[n] xs) ↔ live P xs) := by
    induction n with
    | zero => exact ⟨hx, Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hh := step _ ih.1
      exact ⟨hh.1, hh.2.trans ih.2⟩
  obtain ⟨hl, he⟩ := iter (frames xs).length
  refine ⟨hl, he, ?_⟩
  have ht := trim_done k x cap xs _ le_rfl
  unfold prune
  generalize (trim k x cap)^[(frames xs).length] xs = ys at ht hl ⊢
  cases ys with
  | nil => simp [frames]
  | cons b ys =>
    rw [frame_cons, hl b List.mem_cons_self]
    exact Nat.add_le_add_left ht _

private abbrev Ver := Bits × Bits → Bool

private theorem fast_ver {R : Ver} (hr : IsPolyTime R) : Fast R := by
  refine ⟨_, ((polyPair polyFirstFrame polyAfterFrame).comp hr).comp polyEncode, ?_⟩
  rintro ⟨a, b⟩
  change bitEncode (R (firstFrame (delimit a ++ b), afterFrame (delimit a ++ b))) = _
  rw [firstFrame_delimit, afterFrame_delimit]
  rfl

private theorem ver_fast {R : Ver} (hr : Fast R) : IsPolyTime R := by
  obtain ⟨f, hf, ef⟩ := hr
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  apply polyFromRaw (polyHead ((polyPack (polyFirstFrame.comp hu)
    (polyAfterFrame.comp hu)).comp hf))
  rintro ⟨x, y⟩
  have h : f (delimit x ++ y) = [R (x, y)] := ef (x, y)
  change (f (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode y))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode y)))).headD false = _
  simp [unframeBits_encode, h]

private def good (R : Ver) (d : Polynomial ℕ) (x a : Bits) :=
  ∃ w : Bits, (a ++ w).length = d.eval x.length ∧ R (x, firstFrame (a ++ w))

private def checkWord (R : Ver) (d : Polynomial ℕ) (x a w : Bits) : Bool :=
  let limit := List.replicate (d.eval x.length) false
  if decide ((a ++ w).length ≤ limit.length) then
    if decide (limit.length ≤ (a ++ w).length) then R (x, firstFrame (a ++ w)) else false
  else false

private theorem check_spec (R : Ver) (d : Polynomial ℕ) (x a w : Bits) :
    checkWord R d x a w ↔ (a ++ w).length = d.eval x.length ∧ R (x, firstFrame (a ++ w)) := by
  simp only [checkWord, List.length_replicate, decide_eq_true_eq]
  split_ifs <;> simp_all <;> omega

private theorem fast_check [Code A] {R : Ver} (hr : IsPolyTime R) (d : Polynomial ℕ)
    {x a w : A → Bits} (hx : Fast x) (ha : Fast a) (hw : Fast w) :
    Fast (fun z => checkWord R d (x z) (a z) (w z)) := by
  have lim := hx.raw (polySize d)
  have u := ha.join hw
  exact (u.le lim).branch ((lim.le u).branch
    ((hx.pair (u.raw polyFirstFrame)).thenDo (fast_ver hr)) (fc false)) (fc false)

private def query (R : Ver) (d : Polynomial ℕ) (z : Bits × Bits) :=
  let x := firstFrame z.1
  let a := firstFrame (afterFrame z.1)
  let b := afterFrame (afterFrame z.1)
  if checkWord R d x a z.2 then true else checkWord R d x b z.2

private theorem query_poly {R : Ver} (hr : IsPolyTime R) (d : Polynomial ℕ) :
    IsPolyTime (query R d) := by
  have i : Fast (fun z : Bits × Bits => z) := fid
  have x := i.left.raw polyFirstFrame
  have u := i.left.raw polyAfterFrame
  exact ver_fast ((fast_check hr d x (u.raw polyFirstFrame) i.right).branch
    (fc true) (fast_check hr d x (u.raw polyAfterFrame) i.right))

private def ask (R : Ver) (d : Polynomial ℕ) (s : Bits) :=
  ∃ w : Bits, w.length ≤ d.eval s.length ∧ query R d (s, w)

private theorem ask_spec (R : Ver) (d : Polynomial ℕ) (x a b : Bits) :
    ask R d (pack x (pack a b)) ↔ good R d x a ∨ good R d x b := by
  have h (w : Bits) : query R d (pack x (pack a b), w) ↔
      checkWord R d x a w ∨ checkWord R d x b w := by
    simp only [query, pack, firstFrame_delimit, afterFrame_delimit]
    cases checkWord R d x a w <;> simp
  have le := TM2Composition.eval_mono d
    (show x.length ≤ (pack x (pack a b)).length by
      simp only [pack, List.length_append, length_delimit]
      omega)
  unfold ask good
  simp only [h, check_spec, List.length_append] at *
  constructor
  · rintro ⟨w, _, hw | hw⟩
    · exact Or.inl ⟨w, hw⟩
    · exact Or.inr ⟨w, hw⟩
  · rintro (⟨w, e, hw⟩ | ⟨w, e, hw⟩)
    · exact ⟨w, by omega, Or.inl ⟨e, hw⟩⟩
    · exact ⟨w, by omega, Or.inr ⟨e, hw⟩⟩

private theorem frame_uniform (xs : Words) (m : ℕ) (h : ∀ b ∈ xs, b.length = m) :
    (frames xs).length = xs.length * (2 * m + 1) := by
  induction xs with
  | nil => simp [frames]
  | cons a xs ih =>
    rw [frame_cons, h _ List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      List.length_cons, Nat.succ_mul xs.length, Nat.add_comm]

private theorem keys {L : DecisionProblem} (hs : Sparse L) (hc : NPComplete L)
    {R : Ver} (hr : IsPolyTime R) (d : Polynomial ℕ) :
    ∃ (k : Key) (c : Polynomial ℕ),
      Fast (fun z : (Bits × Bits) × Bits => k z.1.1 z.1.2 z.2) ∧
      ∀ (x : Bits) (m : ℕ), m ≤ d.eval x.length → ∀ xs : Words,
      (∀ b ∈ xs, b.length = m) →
      let ys := prune k x (List.replicate (c.eval x.length) false) xs
      (∀ b ∈ ys, b.length = m) ∧
      (live (good R d x) ys ↔ live (good R d x) xs) ∧
      (frames ys).length ≤ 2 * m + 1 + c.eval x.length := by
  classical
  let Q : DecisionProblem := fun s => decide (ask R d s)
  have hn : Q ∈ NP := ⟨d, query R d, query_poly hr d, fun _ => decide_eq_true_iff⟩
  obtain ⟨f, hf, he⟩ := hc.2 Q hn
  obtain ⟨q, hq⟩ := hf.length_bound
  obtain ⟨p, hp⟩ := hs
  let k : Key := fun x a b => f (pack x (pack a b))
  let size := Polynomial.C 2 * Polynomial.X + Polynomial.C 3 * d + Polynomial.C 2
  let c := (p.comp (q.comp size)) * (Polynomial.C 2 * d + 1)
  have hk (x a b : Bits) : L (k x a b) ↔ good R d x a ∨ good R d x b := by
    unfold k
    rw [← he]
    exact decide_eq_true_iff.trans (ask_spec R d x a b)
  refine ⟨k, c, ?_, ?_⟩
  · have i : Fast (fun z : (Bits × Bits) × Bits => z) := fid
    exact ((i.left.left.pair (i.left.right.pair i.right)).out.raw hf)
  intro x m hm xs hx
  let cap := List.replicate (c.eval x.length) false
  have hcap : cap.length = c.eval x.length := List.length_replicate
  suffices hh : ∀ a : Bits, a.length = m → good R d x a → ∀ ys : Words,
      (∀ b ∈ ys, b.length = m) → (ys.map (k x a)).Nodup →
      (frames ys).length ≤ cap.length by
    simpa only [hcap] using prune_spec k x cap (good R d x) m L (fun a b _ _ => hk x a b) hh xs hx
  intro a ha pa ys hy nd
  let n := q.eval (size.eval x.length)
  have sub : (↑(ys.map (k x a)).toFinset : Set Bits) ⊆
      {w | w.length ≤ n ∧ L w = true} := by
    intro w hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    refine ⟨(hq _).trans (TM2Composition.eval_mono q ?_), (hk x a b).mpr (Or.inl pa)⟩
    simp only [pack, List.length_append, length_delimit, size, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ha, hy b hb]
    omega
  have hl := (Set.ncard_le_ncard sub (hp n).1).trans (hp n).2
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nd, List.length_map] at hl
  rw [frame_uniform ys m hy, hcap]
  simp only [c, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_one]
  exact Nat.mul_le_mul hl (by omega)

private def children (_ a : Bits) (_ : Words) : Words := [a ++ [false], a ++ [true]]

private def expand : Words → Words := walk children []

private theorem fast_expand : Fast expand := by
  have i : Fast (fun z : Bits × Bits × Words => z) := fid
  have h := fast_walk children
    ((i.right.left.join (fc [false])).cons
      ((i.right.left.join (fc [true])).cons (fc ([] : Words)))) (by
        intro a b xs
        simp only [children, frame_cons, List.length_append, List.length_cons, List.length_nil]
        change 2 * (b.length + (0 + 1)) + 1 + (2 * (b.length + (0 + 1)) + 1 + 0) ≤ _
        omega)
  exact ((fc ([] : Bits)).pair fid).thenDo h

private theorem expand_mem (xs : Words) (a : Bits) :
    a ∈ expand xs ↔ ∃ b ∈ xs, ∃ v : Bool, a = b ++ [v] := by
  unfold expand
  induction xs with
  | nil => simp [walk]
  | cons b xs ih =>
    simp only [walk, children, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, ih, Bool.exists_bool, or_and_right, exists_or, exists_eq_left]

private theorem expand_live (R : Ver) (d : Polynomial ℕ) (x : Bits) (xs : Words)
    (h : ∀ a ∈ xs, a.length < d.eval x.length) :
    live (good R d x) (expand xs) ↔ live (good R d x) xs := by
  constructor
  · rintro ⟨a, ha, w, he, hr⟩
    obtain ⟨b, hb, v, rfl⟩ := (expand_mem xs a).mp ha
    exact ⟨b, hb, v :: w, by simpa using he, by simpa using hr⟩
  · rintro ⟨a, ha, w, he, hr⟩
    cases w with
    | nil =>
      rw [List.append_nil] at he
      exact absurd he (h a ha).ne
    | cons v w =>
      exact ⟨_, (expand_mem xs _).mpr ⟨a, ha, v, rfl⟩, w,
        by simpa using he, by simpa using hr⟩

private def advance (k : Key) (c : Polynomial ℕ) (x : Bits) (xs : Words) :=
  prune k x (List.replicate (c.eval x.length) false) (expand xs)

private def searchStep (k : Key) (c : Polynomial ℕ) (z : Bits × Bits × Words) :=
  if z.2.1.isEmpty then z else (z.1, z.2.1.tail, advance k c z.1 z.2.2)

private theorem search_run (k : Key) (c : Polynomial ℕ) (x t : Bits) (xs : Words) (n : ℕ) :
    (searchStep k c)^[n] (x, t, xs) =
      (x, t.drop n, (advance k c x)^[min n t.length] xs) := by
  induction n generalizing t xs with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases t with
    | nil => simpa [searchStep] using ih [] xs
    | cons b t =>
      change (searchStep k c)^[n] (x, t, advance k c x xs) = _
      rw [ih, List.length_cons, show min (n + 1) (t.length + 1) = min n t.length + 1 by omega,
        Function.iterate_succ_apply]
      rfl

private theorem decide_good {L : DecisionProblem} (hs : Sparse L) (hc : NPComplete L)
    {R : Ver} (hr : IsPolyTime R) (d : Polynomial ℕ) :
    ∃ A : DecisionProblem, IsPolyTime A ∧ ∀ x, A x ↔ good R d x [] := by
  obtain ⟨k, c, hk, spec⟩ := keys hs hc hr d
  let level := fun x n => (advance k c x)^[n] [[]]
  have inv (x : Bits) (n : ℕ) (hn : n ≤ d.eval x.length) :
      (∀ b ∈ level x n, b.length = n) ∧
      (live (good R d x) (level x n) ↔ good R d x []) ∧
      (frames (level x n)).length ≤ 2 * n + 1 + c.eval x.length := by
    induction n with
    | zero =>
      change (∀ b ∈ ([[]] : Words), b.length = 0) ∧
        (live (good R d x) [[]] ↔ good R d x []) ∧
        (frames [[]]).length ≤ 2 * 0 + 1 + c.eval x.length
      simp [live, frames, delimit]
    | succ n ih =>
      obtain ⟨hl, he, _⟩ := ih (by omega)
      have ht (a) (ha : a ∈ expand (level x n)) : a.length = n + 1 := by
        obtain ⟨b, hb, v, rfl⟩ := (expand_mem _ _).mp ha
        simp [hl b hb]
      obtain ⟨hu, hv, hw⟩ := spec x _ hn _ ht
      have ee := expand_live R d x (level x n) (fun a h => by rw [hl a h]; omega)
      have eq : level x (n + 1) = advance k c x (level x n) := Function.iterate_succ_apply' _ _ _
      rw [eq]
      exact ⟨hu, hv.trans (ee.trans he), hw⟩
  have i : Fast (fun z : Bits × Bits × Words => z) := fid
  have step : Fast (searchStep k c) :=
    (i.right.left.test polyIsEmpty).branch i (i.left.pair
      ((i.right.left.raw polyTail).pair
        ((i.left.pair ((i.left.raw (polySize c)).pair
          (i.right.right.thenDo fast_expand))).thenDo (fast_prune k hk))))
  let p := Polynomial.C 10 * (Polynomial.X + d + c + 1)
  let clock := fun x : Bits => List.replicate (d.eval x.length) false
  let last := fun x : Bits => level x (d.eval x.length)
  have j : Fast (fun x : Bits => x) := fid
  have run : Fast (fun x : Bits => (x, ([] : Bits), last x)) := by
    apply step.loop (j.pair ((j.raw (polySize d)).pair (fc ([[]] : Words)))) (j.raw (polySize p))
    · intro x n
      change 2 * (enc ((searchStep k c)^[n] (x, clock x, [[]]))).length ≤ _
      rw [search_run, pair_len, pair_len, List.length_replicate]
      change 2 * (2 * x.length + 1 + (2 * ((clock x).drop n).length + 1 +
        (frames (level x (min n (d.eval x.length)))).length)) ≤ _
      simp only [clock, List.length_drop, List.length_replicate, p, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
      have := (inv x _ (min_le_right n _)).2.2
      omega
    · intro x n hn
      simp only [List.length_replicate, p, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C] at hn
      change (searchStep k c)^[n] (x, clock x, [[]]) = _
      have ht : (clock x).length ≤ n := by simp only [clock, List.length_replicate]; omega
      rw [search_run, List.drop_eq_nil_of_le ht, min_eq_right ht]
      simp only [clock, List.length_replicate]
      rfl
  let test := fun (x a : Bits) => R (x, firstFrame a)
  have ff : Fast (fun z : Bits × Bits => z) := fid
  have ht := fany (P := test) ((ff.left.pair (ff.right.raw polyFirstFrame)).thenDo (fast_ver hr))
  obtain ⟨u, hu, eu⟩ := (j.pair run.right.right).thenDo ht
  let A := fun x => (last x).any (test x)
  have hA : IsPolyTime A := by
    have eq : A = fun x => (u x).headD false := by
      funext x
      have e : u x = [A x] := eu x
      rw [e]
      rfl
    rw [eq]
    exact polyHead hu
  refine ⟨A, hA, fun x => ?_⟩
  obtain ⟨hl, he, _⟩ := inv x _ le_rfl
  apply Iff.trans _ he
  rw [show A x = (last x).any (test x) from rfl, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, [], by simpa using hl a ha, by simpa [test] using h⟩
  · rintro ⟨a, ha, w, hw, h⟩
    rw [List.length_append, hl a ha] at hw
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact ⟨a, ha, by simpa [test] using h⟩

private theorem mem_P {L : DecisionProblem} (hs : Sparse L) (hc : NPComplete L) : L ∈ P := by
  obtain ⟨d, R, hr, hL⟩ := hc.1
  obtain ⟨A, hA, eA⟩ := decide_good hs hc hr (Polynomial.C 2 * d + 1)
  have eq : L = A := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [hL, eA]
    simp only [good, List.nil_append, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one]
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨delimit w ++ List.replicate (2 * d.eval x.length + 1 - (2 * w.length + 1)) false,
        ?_, by simpa using h⟩
      simp only [List.length_append, length_delimit, List.length_replicate]
      omega
    · rintro ⟨w, hw, h⟩
      have := length_frames w
      exact ⟨_, by omega, h⟩
  rw [eq]
  exact hA

end Helpers

/-- **Mahaney's theorem: sparse NP-complete sets imply P = NP.** If some decision problem is both
sparse and NP-complete, then the complexity classes $\mathsf{P}$ and $\mathsf{NP}$ are equal.

Source: S. R. Mahaney,
"Sparse complete sets for NP: solution of a conjecture of Berman and Hartmanis", Journal
of Computer and System Sciences 25 (1982), 130-143. -/
public theorem mahaney :
    (∃ L : MetaMathlibExt.ComplexityTheory.DecisionProblem, Sparse L ∧ NPComplete L) →
      MetaMathlibExt.ComplexityTheory.P = MetaMathlibExt.ComplexityTheory.NP
    := by
  rintro ⟨L, hs, hc⟩
  exact Cslib.Complexity.NPComplete.P_eq_NP hc (mem_P hs hc)

end MetaMathlibExt.Complexity.KeyTheorems.Mahaney
