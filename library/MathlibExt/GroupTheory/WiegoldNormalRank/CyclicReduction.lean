/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.AlternatingRelator

/-!
# Reducing any proposed normal generator to an alternating relator

Minimize syllable length over the spellings of all normal generators. At every cyclic cut the
first letter is nonidentity and the first two letters have different colors: otherwise shorten
the spelling. A spelling of length zero or one misses one of the factor projections. Reading the
minimal circular spelling starting at a left letter now gives an even periodic sequence.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod Function

variable {A : Type*} [Group A]

private abbrev Full (w : List (Syllable A)) := Subgroup.normalClosure {spellingValue w} = ⊤

private theorem rotate_full {w : List (Syllable A)} (h : Full w) (i : ℕ) : Full (w.rotate i) := by
  let N := Subgroup.normalClosure {spellingValue (w.rotate i)}
  have mem : spellingValue (w.rotate i) ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton _)
  obtain ⟨t, ht⟩ := isConj_iff.mp (spelling_rotate_isConj w i).symm
  have le : Subgroup.normalClosure {spellingValue w} ≤ N := Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (ht ▸ Subgroup.normalClosure_normal.conj_mem _ mem t))
  exact top_unique (h ▸ le)

private theorem at_least_two [Nontrivial A] {w : List (Syllable A)} (h : Full w) :
    2 ≤ w.length := by
  have detects (φ : A ∗ A →* A) (t : A ∗ A) (kill : φ (spellingValue w) = 1) (test : φ t ≠ 1) :
      False := by
    have bound : Subgroup.normalClosure {spellingValue w} ≤ φ.ker :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr kill)
    exact test (bound (h ▸ Subgroup.mem_top t))
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  cases w with
  | nil => exact (detects fst (inl a) (by simp [spellingValue]) (by simpa)).elim
  | cons u us =>
    cases us with
    | nil =>
      obtain ⟨b, z⟩ := u
      cases b
      · exact (detects snd (inr a) (by simp [spellingValue, syllableValue]) (by simpa)).elim
      · exact (detects fst (inl a) (by simp [spellingValue, syllableValue]) (by simpa)).elim
    | cons => simp

private theorem first_two {u v : Syllable A} {l : List (Syllable A)} (full : Full (u :: v :: l))
    (minimal : ∀ t : List (Syllable A), Full t → (u :: v :: l).length ≤ t.length) :
    u.2 ≠ 1 ∧ u.1 ≠ v.1 := by
  have shorter (t : Syllable A) (eq : spellingValue (t :: l) = spellingValue (u :: v :: l)) :
      False := by
    have hs := minimal (t :: l) (by unfold Full; rw [eq]; exact full)
    simp at hs
  obtain ⟨b, u⟩ := u
  obtain ⟨c, v⟩ := v
  constructor
  · rintro rfl
    apply shorter ⟨c, v⟩
    cases b <;> simp [spellingValue, syllableValue]
  · rintro rfl
    apply shorter ⟨b, u * v⟩
    cases b <;> simp [spellingValue, syllableValue, mul_assoc]

private def circular (w : List (Syllable A)) (hw : 0 < w.length) (i : ℕ) : Syllable A :=
  w.get ⟨i % w.length, Nat.mod_lt _ hw⟩

private theorem cyclic_pairs [Nontrivial A] {w : List (Syllable A)} (full : Full w)
    (minimal : ∀ t : List (Syllable A), Full t → w.length ≤ t.length) :
    let hw : 0 < w.length := by have lower := at_least_two full; omega
    ∀ i, (circular w hw i).2 ≠ 1 ∧ (circular w hw i).1 ≠ (circular w hw (i+1)).1 := by
  intro hw i
  have len := at_least_two full
  have minRot (t : List (Syllable A)) (h : Full t) : (w.rotate i).length ≤ t.length := by
    simpa only [List.length_rotate] using minimal t h
  have h0 : 0 < (w.rotate i).length := by simpa using hw
  have h1 : 1 < (w.rotate i).length := by rw [List.length_rotate]; omega
  have c0 : (w.rotate i)[0] = circular w hw i := by simp [circular, List.getElem_rotate]
  have c1 : (w.rotate i)[1] = circular w hw (i+1) := by
    simp [circular, List.getElem_rotate, Nat.add_comm]
  have h := rotate_full full i
  generalize eq : w.rotate i = u at h minRot h0 h1 c0 c1
  rcases u with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at h0
  · simp at h1
  · have hp := first_two h minRot
    exact (c0 ▸ c1 ▸ hp)

/-- No single element normally generates the free product of two copies of a nontrivial group
acting faithfully by increasing automorphisms of the line. -/
public theorem line_free_product_ne_top [Nontrivial A] (ρ : A →* ℝ ≃o ℝ) (faithful : Injective ρ)
    (z : A ∗ A) : Subgroup.normalClosure {z} ≠ ⊤ := by
  classical
  intro top
  obtain ⟨u, hu⟩ := spelling_surjective z
  have ex : ∃ n, ∃ w : List (Syllable A), w.length = n ∧ Full w :=
    ⟨u.length, u, rfl, by unfold Full; rw [hu]; exact top⟩
  obtain ⟨w, len, full⟩ := Nat.find_spec ex
  have minW (t : List (Syllable A)) (ht : Full t) : w.length ≤ t.length :=
    len ▸ Nat.find_min' ex ⟨t, rfl, ht⟩
  have pos : 0 < w.length := by have h := at_least_two full; omega
  have pair := cyclic_pairs full minW
  let j : ℕ := if (circular w pos 0).1 then 1 else 0
  let l := w.rotate j
  have hl : Full l := rotate_full full j
  have pl : 0 < l.length := by simpa [l] using pos
  have hmin (t : List (Syllable A)) (ht : Full t) : l.length ≤ t.length := by
    simpa only [l, List.length_rotate] using minW t ht
  have adj := cyclic_pairs hl hmin
  let g (i : ℕ) := (circular l pl i).2
  let b (i : ℕ) := (circular l pl i).1
  have start : b 0 = false := by
    have base : b 0 = (circular w pos j).1 := by
      simp [b, circular, l, List.getElem_rotate]
    rw [base]
    have neq := (pair 0).2
    cases e : (circular w pos 0).1 <;> simp only [j, e, Bool.false_eq_true, ite_false, ite_true]
    cases e' : (circular w pos 1).1 <;> simp_all
  have alternate (i : ℕ) : b i = decide (i % 2 ≠ 0) := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have ne : b i ≠ b (i+1) := (adj i).2
      rw [ih] at ne
      by_cases ev : i % 2 = 0
      · simpa [ev, show (i + 1) % 2 ≠ 0 by omega] using ne
      · simpa [ev, show (i + 1) % 2 = 0 by omega] using ne
  have period : Periodic g l.length := fun i ↦ by simp [g, circular]
  have even : l.length % 2 = 0 := by
    have eq : b l.length = b 0 := by simp [b, circular]
    rw [alternate, start] at eq
    simpa using eq
  have spelled : alternatingSpelling g l.length = l := by
    apply List.ext_getElem (by simp [alternatingSpelling])
    intro i _ hi
    simp only [alternatingSpelling, List.getElem_map, List.getElem_range]
    have atom : circular l pl i = l[i] := by simp [circular, Nat.mod_eq_of_lt hi]
    change (⟨decide (i % 2 ≠ 0), g i⟩ : Syllable A) = _
    rw [← alternate, ← atom]
  have bad := alternating_ne_top ρ faithful g l.length period pl even (fun i ↦ (adj i).1)
  exact bad ((congrArg (fun t ↦ Subgroup.normalClosure {t})
    ((alternatingSpelling_value g l.length).symm.trans (congrArg spellingValue spelled))).trans hl)

end MathlibExt.GroupTheory.WiegoldNormalRank
