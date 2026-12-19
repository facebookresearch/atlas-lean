/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import MathlibExt.Combinatorics.Enumerative.LuckyCarsIncreasing

/-!
# Dyck words and nondecreasing parking functions

For each semilength `n`, counting the down steps before each successive up step gives a bijection
from Dyck words of that semilength to nondecreasing parking functions of length `n`. In zero-based
indexing, the inverse places up step `i` at position `i + f i` and fills the remaining positions
with down steps. The correspondence includes the empty word and empty preference map at `n = 0`.

## References

* Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton, Alex Moon,
  John O. Museus, and Eric Redmon, *On Some Discrete Statistics of Parking Functions*, Journal of
  Integer Sequences 27 (2024), Article 24.8.6, pp. 1–34, Lemma 23 (p. 17).
-/

namespace MetaMathlibExt

open DyckStep

set_option quotPrecheck false in
/-- The nondecreasing parking functions of length `n`. -/
local notation "ndpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ Monotone f) Finset.univ

private lemma down_count_take (l : List DyckStep) (k : ℕ) :
    (l.take k).count D = min k l.length - (l.take k).count U := by
  have hcompl : (fun s : DyckStep => decide ((s == U) ≠ true)) = (· == D) := by
    funext s
    cases s <;> rfl
  have h := (l.take k).length_eq_countP_add_countP (· == U)
  simp only [List.length_take, hcompl, ← List.count_eq_countP] at h
  omega

private lemma count_up_before (l : List DyckStep) {i : ℕ} (hi : i < l.count U) :
    (l.take (l.idxOfNth U i)).count U = i := by
  rw [← List.countBefore_eq_count_take, List.countBefore_idxOfNth_of_lt_count hi]

private def preference {n : ℕ} (w : DyckWord) (hw : w.semilength = n) (i : Fin n) : Fin n :=
  ⟨(w.toList.take (w.toList.idxOfNth U i.val)).count D, by
    have hu : i.val < w.toList.count U := hw ▸ i.isLt
    exact ((w.count_D_le_count_U _).trans_eq (count_up_before _ hu)).trans_lt i.isLt⟩

private lemma preference_le {n : ℕ} (w : DyckWord) (hw : w.semilength = n) (i : Fin n) :
    preference w hw i ≤ i := by
  have hu : i.val < w.toList.count U := hw ▸ i.isLt
  exact (w.count_D_le_count_U _).trans_eq (count_up_before _ hu)

private lemma preference_mono {n : ℕ} (w : DyckWord) (hw : w.semilength = n) :
    Monotone (preference w hw) := by
  intro i j hij
  exact (List.take_sublist_take_left (List.idxOfNth_mono hij)).count_le D

private lemma position_eq {n : ℕ} (w : DyckWord) (hw : w.semilength = n) (i : Fin n) :
    w.toList.idxOfNth U i.val = i.val + (preference w hw i).val := by
  have hu : i.val < w.toList.count U := hw ▸ i.isLt
  have hk := List.idxOfNth_le_length (xs := w.toList) (x := U) (n := i.val)
  have hi := List.count_le_length (a := U) (l := w.toList.take (w.toList.idxOfNth U i.val))
  rw [List.length_take, min_eq_left hk, count_up_before _ hu] at hi
  change _ = i.val + (w.toList.take (w.toList.idxOfNth U i.val)).count D
  rw [down_count_take, min_eq_left hk, count_up_before _ hu, Nat.add_sub_of_le hi]

private def upPositions {n : ℕ} (f : Fin n → Fin n) : List ℕ :=
  List.ofFn fun i => i.val + (f i).val

private def parkingSteps {n : ℕ} (f : Fin n → Fin n) : List DyckStep :=
  List.ofFn fun k : Fin (2 * n) => if k.val ∈ upPositions f then U else D

private lemma idxsOf_parkingSteps {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f) :
    (parkingSteps f).idxsOf U = upPositions f := by
  have hs : (upPositions f).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun i j hij => Nat.add_lt_add_of_lt_of_le hij (hf hij.le)
  refine List.pairwise_idxsOf.eq_of_mem_iff hs fun k => ?_
  rw [List.mem_idxsOf_iff_exists_getElem_pos]
  simp only [parkingSteps, List.length_ofFn, List.getElem_ofFn, beq_iff_eq, ite_eq_left_iff,
    reduceCtorEq, imp_false, not_not]
  exact ⟨fun ⟨_, hk⟩ => hk, fun hk => ⟨by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    have := i.isLt
    have := (f i).isLt
    omega, hk⟩⟩

private lemma count_U_parkingSteps {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f) :
    (parkingSteps f).count U = n := by
  rw [← List.length_idxsOf, idxsOf_parkingSteps hf, upPositions, List.length_ofFn]

private lemma idxOfNth_parkingSteps {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f) (i : Fin n) :
    (parkingSteps f).idxOfNth U i.val = i.val + (f i).val := by
  have hi : i.val < ((parkingSteps f).idxsOf U).length := by
    rw [List.length_idxsOf, count_U_parkingSteps hf]
    exact i.isLt
  have he := congrArg (fun l : List ℕ => l[i.val]?) (idxsOf_parkingSteps hf)
  rw [List.getElem?_eq_getElem hi, List.getElem_idxOf_eq_idxOfNth] at he
  simpa [upPositions] using he

private def parkingWord {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f)
    (hle : ∀ i, f i ≤ i) : DyckWord where
  toList := parkingSteps f
  count_U_eq_count_D := by
    have hlen : (parkingSteps f).length = 2 * n := List.length_ofFn
    have hd := down_count_take (parkingSteps f) (parkingSteps f).length
    rw [List.take_length, min_self, hlen, count_U_parkingSteps hf] at hd
    rw [count_U_parkingSteps hf, hd]
    omega
  count_D_le_count_U k := by
    rw [down_count_take]
    let l := parkingSteps f
    have hl : l.length = 2 * n := List.length_ofFn
    by_cases hi : (l.take k).count U < n
    · -- The next up step is outside the prefix, but it is no later than twice its rank.
      let i : Fin n := ⟨(l.take k).count U, hi⟩
      have hcnt : i.val < l.count U := by rw [count_U_parkingSteps hf]; exact i.isLt
      have hpos : l.idxOfNth U i.val = i.val + (f i).val := idxOfNth_parkingSteps hf i
      have hfirst : k ≤ l.idxOfNth U i.val := by
        by_contra! hk
        have hp := List.idxOfNth_lt_length_iff.mpr hcnt
        have hs := List.count_getElem_take_succ (xs := l) (hi := hp)
        rw [List.getElem_idxOfNth_eq, count_up_before _ hcnt] at hs
        have hsub := (List.take_sublist_take_left (l := l)
          (show l.idxOfNth U i.val + 1 ≤ k by omega)).count_le U
        rw [hs] at hsub
        exact Nat.not_succ_le_self i.val hsub
      have hb : (f i).val ≤ i.val := hle i
      change min k l.length - i.val ≤ i.val
      omega
    · change min k l.length - (l.take k).count U ≤ (l.take k).count U
      omega

private lemma getElem_eq_of_up_iff {a b : DyckStep} (h : a = U ↔ b = U) : a = b := by
  cases a <;> cases b <;> simp_all

/-- **Dyck words and nondecreasing parking functions.** For every $n$ there is a map $g$ from Dyck
words to maps $\{0, \dots, n-1\} \to \{0, \dots, n-1\}$ such that, for every Dyck word $w$ of
semilength $n$ and every $i < n$, $g(w)(i)$ is the number of down steps $D$ of $w$ before its
$(i+1)$st up step $U$, and $g$ restricts to a bijection from the Dyck words of semilength $n$
onto the nondecreasing parking functions of length $n$.

With one-based entries, the $i$th entry of the parking function is one plus the number of $D$s
before the $i$th $U$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6,
Lemma 23 (`jis-2024-24.8.6-lem-23`). -/
public theorem exists_dyckWord_nondecreasing_parkingFunction_bijOn (n : ℕ) :
    ∃ g : DyckWord → Fin n → Fin n,
      (∀ w : DyckWord, w.semilength = n → ∀ (i : Fin n) (k : ℕ),
        w.toList[k]? = some DyckStep.U → (w.toList.take k).count DyckStep.U = i.val →
        ((g w i : Fin n) : ℕ) = (w.toList.take k).count DyckStep.D) ∧
      Set.BijOn g {w | w.semilength = n} ↑(ndpfSet n) := by
  let g (w : DyckWord) : Fin n → Fin n :=
    if hw : w.semilength = n then preference w hw else id
  have hg (w : DyckWord) (hw : w.semilength = n) : g w = preference w hw := dite_eq_left hw
  have hpos (w : DyckWord) {i : Fin n} {k : ℕ} (hu : w.toList[k]? = some U)
      (hi : (w.toList.take k).count U = i.val) : w.toList.idxOfNth U i.val = k := by
    obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp hu
    rw [← hi, ← List.countBefore_eq_count_take]
    exact List.idxOfNth_countBefore_of_lt_length_of_beq (h := hk) (by rw [he]; rfl)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro w hw i k hu hi
    rw [hg w hw]
    change (w.toList.take (w.toList.idxOfNth U i.val)).count D = _
    rw [hpos w hu hi]
  · intro w hw
    change w.semilength = n at hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hg w hw]
    have hm := preference_mono w hw
    exact ⟨(isParkingFunction_iff_le_id_of_monotone hm).mpr (preference_le w hw), hm⟩
  · intro w hw v hv he
    change w.semilength = n at hw
    change v.semilength = n at hv
    have hlen : w.toList.length = v.toList.length := by
      rw [← w.two_mul_semilength_eq_length, ← v.two_mul_semilength_eq_length, hw, hv]
    have hcount (x : DyckWord) (hx : x.semilength = n) : (x.toList.idxsOf U).length = n :=
      List.length_idxsOf.trans hx
    have hind : w.toList.idxsOf U = v.toList.idxsOf U := by
      apply List.ext_getElem ((hcount w hw).trans (hcount v hv).symm)
      intro j hj hj'
      let i : Fin n := ⟨j, hcount w hw ▸ hj⟩
      rw [List.getElem_idxOf_eq_idxOfNth, List.getElem_idxOf_eq_idxOfNth]
      change w.toList.idxOfNth U i.val = v.toList.idxOfNth U i.val
      rw [position_eq w hw, position_eq v hv, ← hg w hw, ← hg v hv, he]
    apply DyckWord.ext
    apply List.ext_getElem hlen
    intro k hk hk'
    apply getElem_eq_of_up_iff
    simpa only [List.mem_idxsOf_iff_getElem_pos hk, List.mem_idxsOf_iff_getElem_pos hk', beq_iff_eq]
      using (show k ∈ w.toList.idxsOf U ↔ k ∈ v.toList.idxsOf U by rw [hind])
  · intro f hf
    obtain ⟨hp, hm⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
    let w := parkingWord hm ((isParkingFunction_iff_le_id_of_monotone hm).mp hp)
    have hw : w.semilength = n := count_U_parkingSteps hm
    refine ⟨w, hw, ?_⟩
    funext i
    apply Fin.ext
    have h := position_eq w hw i
    rw [hg w hw]
    change (parkingSteps f).idxOfNth U i.val = _ at h
    rw [idxOfNth_parkingSteps hm i] at h
    omega

end MetaMathlibExt
