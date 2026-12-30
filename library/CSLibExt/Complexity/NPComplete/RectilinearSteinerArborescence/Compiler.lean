/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Routing
import Mathlib.Data.List.Perm.Basic

/-!
# Compiling ordered programs to rectangular sheets

For a program passing `fits lim p n m`, there is a rectangular sheet of width `lim + 2` whose
sweep on every packed word of length `n` produces the packed program results up to permutation.
Two extra columns leave room for bends when routing arguments and repacking outputs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic

private theorem arities (o : Op) : o.lead + o.arity ≤ o.gates.length ∧
    o.follow + o.out ≤ o.gates.length ∧ o.gates.length ≤ o.arity + 2 := by
  cases o <;> decide

private theorem out_length (o : Op) (x : Word) (hx : x.length = o.arity)
    {y : Word} (hy : y ∈ o.apply x) : y.length = o.out := by
  have h : x.length ≤ 2 := hx.le.trans (by cases o <;> decide)
  suffices (o.apply x).all (fun v => v.length == o.out) = true from
    eq_of_beq (List.all_eq_true.mp this y hy)
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, x⟩⟩⟩
  · cases o <;> decide
  · cases o <;> cases a <;> decide
  · cases o <;> cases a <;> cases b <;> decide
  · simp at h

private def pattern (l a n b r d : ℕ) : Word :=
  List.replicate l true ++ (List.replicate a false ++ List.replicate n true ++
    List.replicate b false) ++ (List.replicate r true ++ List.replicate d false)

private theorem rearrange (l a n b r d w : ℕ) (hw : l + a + n + b + r + d = w) :
    (pattern l a n b r d).Perm (packed w (l + n + r)) := by
  apply perm_packed
  · simpa only [pattern, List.length_append, List.length_replicate, Nat.add_assoc] using hw
  · simp [pattern, List.count_replicate, Nat.add_assoc]

private def display (L : Word) (a b : ℕ) (x R : Word) (d : ℕ) : Stripe :=
  L.map some ++ pad a b x ++ (R.map some ++ blanks d)

private theorem display_mask (L : Word) (a b : ℕ) (x R : Word) (d : ℕ) :
    mask (display L a b x R d) = pattern L.length a x.length b R.length d := by
  simp [display, pad, mask, blanks, pattern, Function.comp_def, List.map_const']

private theorem display_bits (L : Word) (a b : ℕ) (x R : Word) (d : ℕ) :
    bits (display L a b x R d) = L ++ x ++ R := by
  simp [display, pad, bits, List.reduceOption, blanks]

private theorem instruction (o : Op) (l r w : ℕ) (hw : l + o.arity + r + 2 ≤ w) :
    ∃ S : Sheet, Rect w S ∧ ∀ L x R : Word,
      L.length = l → x.length = o.arity → R.length = r →
      (sweep S (pack w (L ++ x ++ R))).Perm ((o.apply x).map fun y => pack w (L ++ y ++ R)) := by
  obtain ⟨ha, hb, hc⟩ := arities o
  let b := o.gates.length - o.lead - o.arity
  let c := o.gates.length - o.follow - o.out
  let d := w - (l + o.gates.length + r)
  have hin : l + o.lead + o.arity + b + r + d = w := by unfold b d; omega
  have hout : l + o.follow + o.out + c + r + d = w := by unfold c d; omega
  obtain ⟨P, hP, hpre⟩ := route (rearrange _ _ _ _ _ _ _ hin).symm
  obtain ⟨Q, hQ, hpost⟩ := route (rearrange _ _ _ _ _ _ _ hout)
  have hlp : (packed w (l + o.arity + r)).length = w := by
    simp only [packed, List.length_append, List.length_replicate]; omega
  have hlq : (pattern l o.follow o.out c r d).length = w := by
    simpa only [pattern, List.length_append, List.length_replicate, Nat.add_assoc] using hout
  rw [hlp] at hP
  rw [hlq] at hQ
  let A := List.replicate l true
  let B := List.replicate r true ++ List.replicate d false
  let middle := relay A ++ o.gates ++ relay B
  have hmid : middle.length = w := by
    simp only [middle, relay, List.length_append, List.length_map, A, B, List.length_replicate]
    unfold d
    omega
  refine ⟨P ++ middle :: Q, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with hp | hq
    · exact hP _ hp
    rcases List.mem_cons.mp hq with rfl | ht'
    · exact hmid
    · exact hQ _ ht'
  intro L x R hL hx hR
  have hpre' : sweep P (pack w (L ++ x ++ R)) = [display L o.lead b x R d] := by
    apply hpre
    · rw [mask_pack, List.length_append, List.length_append, hL, hx, hR]
    · rw [display_mask, hL, hx, hR]
    · rw [bits_pack, display_bits]
  let y₀ (y : Word) := display L o.follow c y R d
  have hpost' (y) (hy : y ∈ o.apply x) : sweep Q (y₀ y) = [pack w (L ++ y ++ R)] := by
    have hy' := out_length o x hx hy
    apply hpost
    · unfold y₀
      rw [display_mask, hL, hy', hR]
    · rw [mask_pack, List.length_append, List.length_append, hL, hy', hR]
    · unfold y₀
      rw [display_bits, bits_pack]
  have hlen : (o.inPins x).length = o.gates.length := by
    simp only [Op.inPins, pad, blanks, List.length_append, List.length_replicate, List.length_map]
    omega
  have hcore : (closed middle (display L o.lead b x R d)).Perm ((o.apply x).map y₀) := by
    have he := extend_row (L.map some) (R.map some ++ blanks d) (o.inPins x) o.gates
      ((o.apply x).map o.outPins) hlen (by rw [List.map_map]; exact primitive _ _ hx)
    rw [mask_live, hL, mask, List.map_append, ← mask, mask_live, hR, blanks,
      List.map_replicate, Option.isSome_none, List.map_map] at he
    exact he
  rw [sweep_append, hpre', List.flatMap_singleton, sweep]
  refine (hcore.flatMap_right (sweep Q)).trans ?_
  rw [List.flatMap_map, List.map_eq_flatMap]
  rw [List.flatMap_congr hpost']

private theorem exec_one (i : Instr) (n w : ℕ) (hi : i.1 + i.2.arity ≤ n) (hw : n + 2 ≤ w) :
    ∃ S : Sheet, Rect w S ∧ ∀ x : Word, x.length = n →
      (sweep S (pack w x)).Perm ((replace i x).map (pack w)) ∧
      ∀ y ∈ replace i x, y.length = n - i.2.arity + i.2.out := by
  let r := n - (i.1 + i.2.arity)
  obtain ⟨S, hS, h⟩ := instruction i.2 i.1 r w (by unfold r; omega)
  refine ⟨S, hS, fun x hx => ?_⟩
  let L := x.take i.1
  let u := (x.drop i.1).take i.2.arity
  let R := x.drop (i.1 + i.2.arity)
  have hl : L.length = i.1 := List.length_take_of_le (by omega)
  have hu : u.length = i.2.arity := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hr : R.length = r := by simp only [R, List.length_drop, hx, r]
  have he : L ++ u ++ R = x := by
    unfold L u R
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hh := h L u R hl hu hr
  rw [he] at hh
  refine ⟨?_, ?_⟩
  · rw [replace, List.map_map]
    exact hh
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    change (L ++ v ++ R).length = _
    rw [List.length_append, List.length_append, hl, hr, out_length i.2 u hu hv]
    unfold r
    omega

/-- If `fits lim p n m` succeeds, some sheet of width `lim + 2` sends every packed length-`n`
input to the list of packed results of `run p`, up to permutation. -/
theorem compile {lim n m : ℕ} {p : Program} (h : fits lim p n m = true) :
    ∃ S : Sheet, Rect (lim + 2) S ∧ ∀ x : Word, x.length = n →
      (sweep S (pack (lim + 2) x)).Perm ((run p x).map (pack (lim + 2))) := by
  induction p generalizing n with
  | nil => exact ⟨[], by simp [Rect], fun _ _ => .refl _⟩
  | cons i p ih =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hi⟩, ht⟩ := h
    obtain ⟨S, hS, hs⟩ := exec_one i n (lim + 2) hi (by omega)
    obtain ⟨T, hT, hf⟩ := ih ht
    refine ⟨S ++ T, fun r hr => (List.mem_append.mp hr).elim (hS r) (hT r), fun x hx => ?_⟩
    obtain ⟨hp, hy⟩ := hs x hx
    rw [sweep_append, run, List.map_flatMap]
    refine (hp.flatMap_right (sweep T)).trans ?_
    rw [List.flatMap_map]
    exact List.Perm.flatMap_left _ fun y hmem => hf y (hy y hmem)

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic
