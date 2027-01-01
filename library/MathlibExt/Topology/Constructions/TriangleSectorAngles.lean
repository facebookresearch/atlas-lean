/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic

/-! # Marked angular coordinates for an alternating sector cycle -/

public noncomputable section
open Set Function
open scoped unitInterval
namespace TriangleSurface
namespace Angle

variable {n : ℕ}

-- The index after `i` in the cyclic order is `finRotate n i`, with value `i + 1` modulo `n`.
lemma rotate_eq (i : Fin n) :
    finRotate n i = ⟨(i.val + 1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  cases n with
  | zero => exact i.elim0
  | succ n => rw [finRotate_apply]; ext; simp [Fin.val_add]

private lemma rotate_val (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  rw [rotate_eq]; split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

-- A full cyclic turn has n units. One unit traverses two adjacent sectors, the second
-- with its interval parameter reversed. The two meet at the half-integer.
@[expose]
def offset (b : Bool) (t : I) : ℝ := if b then 1 - t.val / 2 else t.val / 2

@[expose]
def coord (i : Fin n) (b : Bool) (t : I) : AddCircle (n : ℝ) := ((i.val : ℝ) + offset b t : ℝ)

lemma continuous_coord (i : Fin n) (b : Bool) : Continuous (coord i b) := by
  cases b <;> unfold coord offset <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private lemma half_mem (b : Bool) (t : I) : offset b t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨t, lo, hi⟩ := t; cases b <;> constructor <;> simp [offset] <;> linarith

private lemma fullStep (i : Fin n) :
    (((i.val : ℝ) + 1 : ℝ) : AddCircle (n : ℝ)) = ((finRotate n i).val : ℝ) := by
  rw [rotate_val]; split_ifs with h
  · have eq : (i.val : ℝ) + 1 = n := by exact_mod_cast h
    rw [eq, AddCircle.coe_period]; simp
  · push_cast; rfl

private lemma halfKernel (i j : Fin n) {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (h : (((i.val : ℝ) + a : ℝ) : AddCircle (n : ℝ)) = ((j.val : ℝ) + b : ℝ)) :
    (i = j ∧ a = b) ∨ (finRotate n i = j ∧ a = 1 ∧ b = 0) ∨
      (finRotate n j = i ∧ b = 1 ∧ a = 0) := by
  let _ : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast Nat.zero_lt_of_lt i.isLt⟩
  have hlo {k : Fin n} {u : ℝ} (hu : u ∈ Icc 0 1) (hh : u < 1) :
      (k.val : ℝ) + u ∈ Ico 0 (0 + (n : ℝ)) := by
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    constructor <;> linarith [hu.1, Nat.cast_nonneg (α:=ℝ) k.val]
  have uniq {i j : Fin n} {a b : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1)
      (e : (((i.val : ℝ) + a : ℝ) : AddCircle (n : ℝ)) = ((j.val : ℝ) + b : ℝ)) :
      i = j ∧ a = b := by
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (hlo (k:=i) ⟨ha.1, ha.2.le⟩ ha.2) (hlo (k:=j) ⟨hb.1, hb.2.le⟩ hb.2)).mp e
    have ij : i = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with lt | gt
      · have gap : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast lt
        linarith [ha.2, hb.1]
      · have gap : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast gt
        linarith [hb.2, ha.1]
    exact ⟨ij, by subst j; linarith⟩
  by_cases a1 : a = 1 <;> by_cases b1 : b = 1
  · subst a; subst b; rw [fullStep, fullStep] at h
    obtain ⟨z, _⟩ := uniq (i:=finRotate n i) (j:=finRotate n j) (a:=0) (b:=0)
      (by constructor <;> norm_num) (by constructor <;> norm_num) (by simpa using h)
    have e := congrArg Fin.val z; simp only [rotate_val] at e
    exact .inl ⟨Fin.ext (by split_ifs at e <;> omega), rfl⟩
  · subst a; rw [fullStep] at h
    obtain ⟨eq, eb⟩ := uniq (i:=finRotate n i) (j:=j) (a:=0) (b:=b) (by constructor <;> norm_num)
      ⟨hb.1, lt_of_le_of_ne hb.2 b1⟩ (by simpa using h)
    exact .inr (.inl ⟨eq, rfl, eb.symm⟩)
  · subst b; rw [fullStep] at h
    obtain ⟨eq, ea⟩ := uniq (i:=finRotate n j) (j:=i) (a:=0) (b:=a) (by constructor <;> norm_num)
      ⟨ha.1, lt_of_le_of_ne ha.2 a1⟩ (by simpa using h.symm)
    exact .inr (.inr ⟨eq, rfl, ea.symm⟩)
  · exact .inl (uniq ⟨ha.1, lt_of_le_of_ne ha.2 a1⟩ ⟨hb.1, lt_of_le_of_ne hb.2 b1⟩ h)

/-- **The marked half-arc angles identify just the prescribed neighboring endpoints.**

Measure a full turn in $n$ units. The two sectors with index $i$ have angular coordinates
$i+t/2$ and $i+1-t/2$ modulo $n$, for $0\le t\le1$. Equality forces the same interval
parameter. Besides equality inside a sector, the two sectors of a single index meet at
$t=1$, and consecutive indices meet at $t=0$, including the last-to-first join.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(a), printed p. 131. -/
lemma fibers (i j : Fin n) (b c : Bool) (s t : I) :
    coord i b s = coord j c t ↔ s = t ∧
      ((i = j ∧ b = c) ∨ (s = 1 ∧ i = j) ∨
        (s = 0 ∧ ((b = true ∧ c = false ∧ finRotate n i = j) ∨
          (b = false ∧ c = true ∧ finRotate n j = i)))) := by
  have atZero (b : Bool) (s : I) (h : offset b s = 0) : b = false ∧ s = 0 := by
    have hi := s.2.2
    cases b
    · exact ⟨rfl, Subtype.ext (by change s.val = 0; change s.val / 2 = 0 at h; linarith)⟩
    · change 1 - s.val / 2 = 0 at h; exfalso; linarith
  have atOne (b : Bool) (s : I) (h : offset b s = 1) : b = true ∧ s = 0 := by
    have hi := s.2.2
    cases b
    · change s.val / 2 = 1 at h; exfalso; linarith
    · exact ⟨rfl, Subtype.ext (by change s.val = 0; change 1 - s.val / 2 = 1 at h; linarith)⟩
  constructor
  · intro h
    rcases halfKernel i j (half_mem b s) (half_mem c t) h with ⟨rfl, e⟩ | ⟨e, es, et⟩ | ⟨e, et, es⟩
    · have hi := s.2.2; have hj := t.2.2
      by_cases bc : b = c
      · subst c; refine ⟨Subtype.ext ?_, .inl ⟨rfl, rfl⟩⟩
        cases b <;> simp only [offset, Bool.false_eq_true, ↓reduceIte] at e <;> linarith
      · have sum : s.val + t.val = 2 := by
          cases b <;> cases c
          · exact (bc rfl).elim
          · change s.val / 2 = 1 - t.val / 2 at e; linarith
          · change 1 - s.val / 2 = t.val / 2 at e; linarith
          · exact (bc rfl).elim
        have hs : s = 1 := Subtype.ext (by change s.val = 1; linarith)
        exact ⟨Subtype.ext (by linarith), .inr (.inl ⟨hs, rfl⟩)⟩
    · obtain ⟨rfl, rfl⟩ := atOne b s es; obtain ⟨rfl, rfl⟩ := atZero c t et
      exact ⟨rfl, .inr (.inr ⟨rfl, .inl ⟨rfl, rfl, e⟩⟩)⟩
    · obtain ⟨rfl, rfl⟩ := atOne c t et; obtain ⟨rfl, rfl⟩ := atZero b s es
      exact ⟨rfl, .inr (.inr ⟨rfl, .inr ⟨rfl, rfl, e⟩⟩)⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩⟩
    · rfl
    · have one (v : Bool) : offset v 1 = 1 / 2 := by cases v <;> norm_num [offset]
      unfold coord; rw [one, one]
    · simpa [coord, offset] using fullStep i
    · simpa [coord, offset] using (fullStep j).symm

lemma onto (hn : 0 < n) (z : AddCircle (n : ℝ)) : ∃ i b t, coord i b t = z := by
  let _ : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico z
  let k := ⌊x⌋₊
  have hk : k < n := (Nat.floor_lt hx.1).mpr hx.2
  have low : (k : ℝ) ≤ x := Nat.floor_le hx.1
  have high : x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases mid : x - (k : ℝ) ≤ 1 / 2
  · refine ⟨⟨k, hk⟩, false, ⟨2 * (x - k), by constructor <;> linarith⟩, ?_⟩
    apply congrArg (fun a : ℝ ↦ (a : AddCircle (n : ℝ)))
    change (k : ℝ) + 2 * (x - k) / 2 = x; ring
  · refine ⟨⟨k, hk⟩, true, ⟨2 * (1 - (x - k)), by constructor <;> linarith⟩, ?_⟩
    apply congrArg (fun a : ℝ ↦ (a : AddCircle (n : ℝ)))
    change (k : ℝ) + (1 - 2 * (1 - (x - k)) / 2) = x; ring

end Angle
end TriangleSurface
