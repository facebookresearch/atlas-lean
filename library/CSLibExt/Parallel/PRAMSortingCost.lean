/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.PRAMOnline

/-!
# Reduction of priority CRCW simulation to EREW sorting

Addresses in `PramProg` are fixed by the instruction. Two sorted arrays therefore
determine one list of exclusive stages for every initial memory. The storage and
time of this list, the online generation of its indices, and the worst-case lower
bound are separate results.
-/

@[expose] public section

namespace Cslib.Parallel.PRAM

/-- Given a `p`-processor EREW key sorter taking at most `Tsort` rounds,
one fixed-address priority step has a schedule determined by sorting both request arrays.
Every round is EREW with disjoint read and write sets. At most `2 * Nat.clog 2 p + 2`
payload rounds suffice. Charging two sorting budgets and twelve further rounds gives
at most `2 * Tsort + 2 * Nat.clog 2 p + 14`. The output at every address shifted by
`2 * p` is exact for arbitrary initial contents below that offset.

The source states the bound for `p ≥ 2`; the extension to `p ≤ 1` is derived here, as the
construction works at all widths. See `sortedStages_legal` for the two-bank footprint and
`priority_step_online`
for online index generation, which charges an additional comparison per doubling and
accounts for the sorter's workspace separately. -/
theorem priority_step_sorting_reduction {α : Type*} {p Tsort : ℕ}
    (sort : KeySorter p Tsort) (s : PramProg α p) :
    ∃ stages : List (PramProg α p),
      stages = sortedStages s (sort.order (readKey s)) (sort.order (writeKey s)) ∧
      (∀ r ∈ stages, EREW r ∧ SeparateBanks r) ∧
      stages.length ≤ 2 * Nat.clog 2 p + 2 ∧
      2 * Tsort + stages.length + 12 ≤ 2 * Tsort + 2 * Nat.clog 2 p + 14 ∧
      (∀ mem : ℕ → α, ∀ init : ℕ → α, (∀ a, init (2 * p + a) = mem a) →
        ∀ a, run stages init (2 * p + a) = stepCRCW mem s a) := by
  have hs := sort.sorted (readKey s)
  have ht := sort.sorted (writeKey s)
  refine ⟨_, rfl, ?_, (sortedStages_length ..).le, ?_, run_sortedStages hs ht⟩
  · intro r hr
    obtain ⟨he, hb, _⟩ := sortedStages_legal hs ht r hr
    exact ⟨he, hb⟩
  · rw [sortedStages_length]
    omega

open Finset

variable {p : ℕ}

/-- Copy the Boolean at zero to the `p` distinct cells numbered one through `p`. -/
def fanout (p : ℕ) : PramProg Bool p where
  readAddr _ := 0
  compute _ := id
  writeAddr i := some (i.val + 1)

private theorem differences {α : Type*} (stages : List (PramProg α p))
    (legal : ∀ r ∈ stages, EREW r) (m n : ℕ → α) (d : Finset ℕ) (hd : ∀ a, a ∉ d → m a = n a) :
    ∃ e : Finset ℕ, e.card ≤ d.card * 2 ^ stages.length ∧
      ∀ a, a ∉ e → run stages m a = run stages n a := by
  induction stages generalizing m n d with
  | nil => exact ⟨d, by simp, hd⟩
  | cons r rs ih =>
    have hr := legal r List.mem_cons_self
    let changed := univ.filter fun i => r.readAddr i ∈ d
    let dest i := (r.writeAddr i).getD 0
    let next := d ∪ changed.image dest
    have hc : changed.card ≤ d.card :=
      card_le_card_of_injOn r.readAddr (fun _ hi => (mem_filter.mp hi).2) hr.1.injOn
    have hsize : next.card ≤ d.card * 2 := calc
      _ ≤ d.card + (changed.image dest).card := card_union_le ..
      _ ≤ d.card + d.card := Nat.add_le_add_left (card_image_le.trans hc) _
      _ = _ := (Nat.mul_two _).symm
    have hn (a : ℕ) (ha : a ∉ next) : stepCRCW m r a = stepCRCW n r a := by
      by_cases hw : (writers r a).Nonempty
      · obtain ⟨i, hi⟩ := hw
        have hi' : r.writeAddr i = some a := (mem_filter.mp hi).2
        have ho : r.readAddr i ∉ d := by
          intro hin
          apply ha
          exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hin⟩,
            by simp [dest, hi']⟩)
        rw [stepCRCW_of_crew m hr.crew hi', stepCRCW_of_crew n hr.crew hi']
        exact congrArg (r.compute i) (hd _ ho)
      · simp only [stepCRCW, dite_eq_right hw]
        exact hd _ (fun h => ha (mem_union_left _ h))
    obtain ⟨e, he, hout⟩ := ih (fun t ht => legal t (List.mem_cons_of_mem _ ht)) _ _ next hn
    refine ⟨e, he.trans ?_, hout⟩
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ rs.length), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hsize

/-- Any fixed list of `p`-processor EREW stages simulating the Boolean fanout on
all memories shifted by an arbitrary fixed offset, for all initial scratch contents,
takes at least `Nat.clog 2 p` rounds. This is a worst-case bound for one source step. -/
theorem fanout_lower_bound (offset : ℕ) (stages : List (PramProg Bool p))
    (legal : ∀ r ∈ stages, EREW r)
    (sim : ∀ mem init : ℕ → Bool, (∀ a, init (offset + a) = mem a) →
      ∀ a, run stages init (offset + a) = stepCRCW mem (fanout p) a) :
    Nat.clog 2 p ≤ stages.length := by
  let m := fun _ : ℕ => false
  let n := fun a => decide (a = offset)
  obtain ⟨e, he, hout⟩ := differences stages legal m n {offset} (by simp [m, n])
  have copy (v : ℕ → Bool) (i : Fin p) :
      run stages v (offset + (i.val + 1)) = v offset := by
    have hc : CREW (fanout p) := by
      intro i j h
      right
      apply Fin.ext
      simpa [fanout] using h
    rw [sim (fun a => v (offset + a)) v (fun _ => rfl),
      stepCRCW_of_crew _ hc (i := i) (a := i.val + 1) rfl]
    rfl
  have hp : (univ : Finset (Fin p)).card ≤ e.card := by
    apply card_le_card_of_injOn (fun i => offset + (i.val + 1))
    · intro i _
      by_contra h
      have hh := hout _ h
      rw [copy m i, copy n i] at hh
      simp [m, n] at hh
    · intro i _ j _ h
      exact Fin.ext (Nat.add_right_cancel (Nat.add_left_cancel h))
  apply Nat.clog_le_of_le_pow
  simpa using hp.trans he

end Cslib.Parallel.PRAM
