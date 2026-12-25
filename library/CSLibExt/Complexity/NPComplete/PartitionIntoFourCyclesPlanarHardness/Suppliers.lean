/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Network

/-!
# Boolean switches with binary demands

Every switch delivers to all its neighbors or none. For a binary demand the two
incident switches must carry opposite values. A rank on the switches allows the
converse propagation argument to proceed by induction, from the input switches outward.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Switch

open Network

@[expose] public section

variable {X : Type} [DecidableEq X]

/-- Indices of all switches incident to a point, with one occurrence per wire. -/
def readers (x : X) : List (List X) → List ℕ
  | [] => []
  | l :: ls => List.replicate (l.count x) 0 ++ (readers x ls).map Nat.succ

def tally (v : ℕ → Bool) (l : List ℕ) := (l.map fun i => (v i).toNat).sum

def output (l : List (List X)) (v : ℕ → Bool) (x : X) := tally v (readers x l)

private theorem output_cons (l : List X) (ls : List (List X)) (v : ℕ → Bool) (x : X) :
    output (l :: ls) v x = (if v 0 then l.count x else 0) + output ls (v ∘ Nat.succ) x := by
  cases h : v 0 <;> simp [output, tally, readers, List.map_replicate, h, Function.comp_def]

/-- An arbitrary list of switch choices can be recorded by a single Boolean function. -/
theorem gives_switches {α : Type} (p : α → (X → ℕ) → Prop) (pts : α → List X)
    (l : List α) (h : ∀ a ∈ l, ∀ v, p a v ↔
      ∃ b : Bool, v = fun x => if b then (pts a).count x else 0) (g : X → ℕ) :
    Gives p l g ↔ ∃ v, g = output (l.map pts) v := by
  induction l generalizing g with
  | nil =>
    rw [gives_nil]
    have he (v : ℕ → Bool) : output ([] : List (List X)) v = 0 := by funext; rfl
    simp [he]
  | cons a l ih =>
    rw [gives_cons, List.map_cons]
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    constructor
    · rintro ⟨u, w, hu, hw, rfl⟩
      obtain ⟨b, rfl⟩ := (h a (by simp) _).mp hu
      obtain ⟨v, rfl⟩ := (ht _).mp hw
      let y := fun j => Nat.casesOn (motive := fun _ => Bool) j b v
      refine ⟨y, ?_⟩
      funext x
      rw [output_cons]
      rfl
    · rintro ⟨v, rfl⟩
      refine ⟨_, _, (h _ (by simp) _).mpr ⟨v 0, rfl⟩, (ht _).mpr ⟨v ∘ Nat.succ, rfl⟩, ?_⟩
      funext x; exact output_cons _ _ _ _

/-- A signed signal name and a rank for induction along the relay links. -/
structure Tag where
  name : ℕ
  neg : Bool
  rank : ℕ
  deriving DecidableEq, BEq

abbrev Signed := ℕ × Bool

def tag (ts : List Tag) (i : ℕ) := ts.getD i ⟨100, false, 0⟩

def literal (ts : List Tag) (i : ℕ) : Signed := ((tag ts i).name, (tag ts i).neg)

def value (a : ℕ → Bool) (s : Signed) := if s.2 then !(a s.1) else a s.1

def names (ts : List Tag) (rs : List ℕ) := rs.map (literal ts)

def opposing (l : List Signed) : Bool :=
  match l with
  | [a, b] => a.1 == b.1 && a.2 != b.2
  | _ => false

/-- A parent must be the other endpoint of a binary demand internal to the distributor. -/
def ancestor (ts : List Tag) (i : ℕ) (rs : List ℕ) : Bool :=
  match rs with
  | [a, b] =>
    let j := if i = a then b else a
    decide ((i = a ∨ i = b) ∧ (tag ts j).rank < (tag ts i).rank) && opposing (names ts rs)
  | _ => false

/-- At rank zero the source is an input switch. Each other switch is forced by a
lower-rank neighbor with the opposite sign and the same signal name. -/
def linked (ls : List (List X)) (ts : List Tag) (roots : ℕ → ℕ) (relay : X → Bool) :=
  (List.range ls.length).all fun i =>
    (roots (tag ts i).name == i && !(tag ts i).neg) ||
      ((ls.getD i []).any fun x => relay x && ancestor ts i (readers x ls))

theorem readers_lt (x : X) (ls : List (List X)) : ∀ i ∈ readers x ls, i < ls.length := by
  induction ls with
  | nil => simp [readers]
  | cons a l ih =>
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hi; simp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; exact Nat.succ_lt_succ (ih j hj)

private theorem outputs_diff (a : ℕ → Bool) (p q : Signed)
    (h : opposing [p, q] = true) : value a p ≠ value a q := by
  simp only [opposing, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  unfold value
  rw [h.1]
  cases e : p.2 <;> cases e' : q.2 <;> simp_all

private theorem parent_step {ts : List Tag} {i : ℕ} {rs : List ℕ} {v a : ℕ → Bool}
    (h : ancestor ts i rs = true) (h1 : tally v rs = 1)
    (ih : ∀ j ∈ rs, (tag ts j).rank < (tag ts i).rank → v j = value a (literal ts j)) :
    v i = value a (literal ts i) := by
  match rs with
  | [p, q] =>
    simp only [ancestor, Bool.and_eq_true, decide_eq_true_eq] at h
    have diff := outputs_diff a (literal ts p) (literal ts q) h.2
    have ne : v p ≠ v q := by
      intro he
      simp only [tally, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he] at h1
      omega
    rcases h.1.1 with rfl | rfl
    · have hl : (tag ts q).rank < (tag ts i).rank := by simpa using h.1.2
      rw [ih q (by simp) hl] at ne
      exact (Bool.eq_not_of_ne ne).trans (Bool.eq_not_of_ne diff).symm
    · have hi : i ≠ p := fun e => ne (congrArg v e.symm)
      have hl : (tag ts p).rank < (tag ts i).rank := by simpa [hi] using h.1.2
      rw [ih p (by simp) hl] at ne
      exact (Bool.eq_not_of_ne (Ne.symm ne)).trans (Bool.eq_not_of_ne (Ne.symm diff)).symm
  | [] | [_] | _ :: _ :: _ :: _ => simp [ancestor] at h

/-- For a linked switch list, reconstruct signed inputs from any assignment giving every
relay destination in the list exactly one unit. -/
theorem recover {ls : List (List X)} {ts : List Tag} {roots : ℕ → ℕ} {relay : X → Bool}
    (h : linked ls ts roots relay = true) (v : ℕ → Bool)
    (hv : ∀ x ∈ ls.flatten, relay x = true → output ls v x = 1) :
    ∃ a, ∀ i < ls.length, v i = value a (literal ts i) := by
  let a := v ∘ roots
  refine ⟨a, fun i hi => ?_⟩
  suffices ∀ n, ∀ k < ls.length, (tag ts k).rank < n → v k = value a (literal ts k) from
    this _ i hi (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro k _ hk; omega
  | succ n ih =>
    intro k hk hr
    have he := List.all_eq_true.mp h k (List.mem_range.mpr hk)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.any_eq_true] at he
    rcases he with ⟨hroot, hn⟩ | ⟨x, hx, hf, hpar⟩
    · simp [literal, value, a, hn, hroot]
    · have hm : x ∈ ls.flatten := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hx
        exact List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hx⟩
      exact parent_step hpar (hv _ hm hf) (fun j hj hl => ih _ (readers_lt x ls j hj) (by omega))

theorem output_congr {ls : List (List X)} {ts : List Tag} {v a : ℕ → Bool}
    (hv : ∀ i < ls.length, v i = value a (literal ts i)) (x : X) :
    output ls v x = ((names ts (readers x ls)).map (fun p => (value a p).toNat)).sum := by
  unfold output tally names
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [hv _ (readers_lt _ _ i hi)]; rfl

theorem complementary {l : List Signed} (h : opposing l = true) (a : ℕ → Bool) :
    (l.map (fun p => (value a p).toNat)).sum = 1 := by
  match l with
  | [x, y] =>
    have hn := outputs_diff a _ _ h
    cases h₁ : value a x <;> cases h₂ : value a y <;> simp_all
  | [] | [_] | _ :: _ :: _ :: _ => simp [opposing] at h

end

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Switch
