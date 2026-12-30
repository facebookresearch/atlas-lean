/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith

/-!
# Comparison with a constant as disjoint bit patterns

For a register of $R$ bits and a constant $w \le 2^R$, the test $x < w$ is the disjunction, over
the levels $j \le R$ where $w$ has a $1$ bit, of the pattern at level $j$: bit $j$ of $x$ is $0$
when $j < R$, and every bit of $x$ above $j$ agrees with $w$. At most one pattern holds for any
$x$, and one holds exactly when $x < w$, so the XOR of the pattern tests is the comparison. Each
pattern is a list of constraints (position, bit) on the register.

Source: D. E. Knuth, The Art of Computer Programming, Vol. 2, 3rd ed., Addison-Wesley, 1997,
Section 4.1 (positional number systems: the most significant differing digit decides the order).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest

set_option autoImplicit false

/-- **Comparison pattern.** The constraints, as (register position, bit) pairs, of the pattern at
level $j$ for the constant $w$: bit $j$ is $0$ when $j < R$, and every register bit above $j$
agrees with $w$. -/
def cmpPattern (R w j : ℕ) : List (ℕ × Bool) :=
  (if j < R then [(j, false)] else []) ++
    ((List.range R).filter (fun k => j < k)).map (fun k => (k, w.testBit k))

/-- **Comparison levels.** The positions $j \le R$ of the $1$ bits of $w$. -/
def cmpLevels (R w : ℕ) : List ℕ := (List.range (R + 1)).filter (fun j => w.testBit j)

/-- **Pattern match.** The register value $x$ meets every constraint of the pattern at level $j$. -/
def CmpMatch (R w j x : ℕ) : Prop := ∀ c ∈ cmpPattern R w j, x.testBit c.1 = c.2

instance (R w j x : ℕ) : Decidable (CmpMatch R w j x) := by
  unfold CmpMatch
  infer_instance

/-- **Patterns stay in the register.** Every constrained position is below $R$. -/
theorem cmpPattern_fst_lt {R w j : ℕ} {c : ℕ × Bool} (hc : c ∈ cmpPattern R w j) : c.1 < R := by
  simp only [cmpPattern, List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hc
  rcases hc with hc | ⟨k, ⟨hk, _⟩, rfl⟩
  · split_ifs at hc with h
    · simp only [List.mem_singleton] at hc
      subst hc
      exact h
    · simp at hc
  · exact hk

/-- **Distinct positions.** A pattern constrains each position at most once. -/
theorem cmpPattern_fst_nodup (R w j : ℕ) : ((cmpPattern R w j).map Prod.fst).Nodup := by
  simp only [cmpPattern, List.map_append, List.map_map]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> simp
  · have : (Prod.fst ∘ fun k => (k, w.testBit k)) = id := rfl
    rw [this, List.map_id]
    exact List.nodup_range.filter _
  · intro a ha b hb
    split_ifs at ha
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
      have : (Prod.fst ∘ fun k => (k, w.testBit k)) = id := rfl
      rw [this, List.map_id] at hb
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      omega
    · simp at ha

/-- **Pattern size.** A pattern has at most $R$ constraints. -/
theorem length_cmpPattern_le (R w j : ℕ) : (cmpPattern R w j).length ≤ R := by
  have hsub : (cmpPattern R w j).map Prod.fst ⊆ List.range R := by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    exact List.mem_range.mpr (cmpPattern_fst_lt hc)
  have h := ((cmpPattern_fst_nodup R w j).subperm hsub).length_le
  simpa using h

private theorem cmpMatch_iff {R w j x : ℕ} :
    CmpMatch R w j x ↔ (j < R → x.testBit j = false) ∧
      ∀ k, j < k → k < R → x.testBit k = w.testBit k := by
  unfold CmpMatch cmpPattern
  constructor
  · intro h
    refine ⟨fun hj => ?_, fun k hjk hkR => ?_⟩
    · exact h (j, false) (by simp [hj])
    · exact h (k, w.testBit k) (by simp [hjk, hkR])
  · rintro ⟨h1, h2⟩ c hc
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hc
    rcases hc with hc | ⟨k, ⟨hk, hjk⟩, rfl⟩
    · split_ifs at hc with hj
      · simp only [List.mem_singleton] at hc
        subst hc
        exact h1 hj
      · simp at hc
    · exact h2 k hjk hk

private theorem testBit_eq_false_of_le {w R k : ℕ} (hw : w ≤ 2 ^ R) (hk : R < k) :
    w.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_le_of_lt hw (Nat.pow_lt_pow_right (by norm_num) hk))

private theorem eq_two_pow_of_testBit {w R : ℕ} (hw : w ≤ 2 ^ R) (h : w.testBit R = true) :
    w = 2 ^ R :=
  le_antisymm hw (Nat.ge_two_pow_of_testBit h)

private theorem good_unique {R w x j j' : ℕ} (hw : w ≤ 2 ^ R) (hj : j < R + 1)
    (hj' : j' < R + 1) (hwj : w.testBit j = true) (hwj' : w.testBit j' = true)
    (hm : CmpMatch R w j x) (hm' : CmpMatch R w j' x) (hlt : j < j') : False := by
  rw [cmpMatch_iff] at hm hm'
  by_cases hj'R : j' < R
  · have e1 := hm.2 j' hlt hj'R
    have e2 := hm'.1 hj'R
    rw [e2, hwj'] at e1
    exact absurd e1 (by decide)
  · have hj'eq : j' = R := by omega
    subst hj'eq
    have hw2 := eq_two_pow_of_testBit hw hwj'
    rw [hw2, Nat.testBit_two_pow_of_ne (by omega)] at hwj
    exact absurd hwj (by decide)

private theorem lt_of_good {R w x j : ℕ} (hx : x < 2 ^ R) (hw : w ≤ 2 ^ R) (hj : j < R + 1)
    (hwj : w.testBit j = true) (hm : CmpMatch R w j x) : x < w := by
  rw [cmpMatch_iff] at hm
  by_cases hjR : j < R
  · refine Nat.lt_of_testBit j (hm.1 hjR) hwj (fun k hjk => ?_)
    by_cases hkR : k < R
    · exact hm.2 k hjk hkR
    · have hxk : x.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hxk]
      by_cases hkeq : k = R
      · subst hkeq
        by_contra hne
        have hwR : w.testBit k = true := by simpa using Ne.symm hne
        have hw2 := eq_two_pow_of_testBit hw hwR
        rw [hw2, Nat.testBit_two_pow_of_ne (by omega)] at hwj
        exact absurd hwj (by decide)
      · exact (testBit_eq_false_of_le hw (by omega)).symm
  · have hjeq : j = R := by omega
    subst hjeq
    rw [eq_two_pow_of_testBit hw hwj]
    exact hx

private theorem exists_good {R w x : ℕ} (hx : x < 2 ^ R) (hw : w ≤ 2 ^ R) (hxw : x < w) :
    ∃ j, j < R + 1 ∧ w.testBit j = true ∧ CmpMatch R w j x := by
  classical
  have hne : x ≠ w := Nat.ne_of_lt hxw
  have hex : ∃ k, x.testBit k ≠ w.testBit k := by
    by_contra h
    exact hne (Nat.eq_of_testBit_eq (fun k => by
      by_contra hk
      exact h ⟨k, hk⟩))
  have hhigh : ∀ k, R < k → x.testBit k = w.testBit k := by
    intro k hk
    rw [testBit_eq_false_of_le hw hk,
      Nat.testBit_lt_two_pow (lt_trans hx (Nat.pow_lt_pow_right (by norm_num) hk))]
  obtain ⟨k0, hk0⟩ := hex
  have hk0R : k0 ≤ R := by
    by_contra h
    exact hk0 (hhigh k0 (by omega))
  set j := Nat.findGreatest (fun k => x.testBit k ≠ w.testBit k) R with hj_def
  have hPj : x.testBit j ≠ w.testBit j :=
    Nat.findGreatest_spec (P := fun k => x.testBit k ≠ w.testBit k) hk0R hk0
  have hjR : j ≤ R := Nat.findGreatest_le R
  have habove : ∀ k, j < k → x.testBit k = w.testBit k := by
    intro k hk
    by_cases hkR : k ≤ R
    · have := Nat.findGreatest_is_greatest hk hkR
      simpa using this
    · exact hhigh k (by omega)
  have hxj : x.testBit j = false := by
    by_contra hxj
    have hxj' : x.testBit j = true := by simpa using hxj
    have hwj : w.testBit j = false := by
      rw [hxj'] at hPj
      simpa using Ne.symm hPj
    exact absurd (Nat.lt_of_testBit j hwj hxj' (fun k hk => (habove k hk).symm))
      (Nat.lt_asymm hxw)
  have hwj : w.testBit j = true := by
    rw [hxj] at hPj
    simpa using Ne.symm hPj
  refine ⟨j, by omega, hwj, ?_⟩
  rw [cmpMatch_iff]
  exact ⟨fun _ => hxj, fun k hjk _ => habove k hjk⟩

private theorem countP_eq_of_unique {l : List ℕ} (hnd : l.Nodup) (p : ℕ → Bool)
    (huniq : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) :
    l.countP p = if ∃ a ∈ l, p a = true then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have ih' := ih hnd' (fun x hx y hy => huniq x (List.mem_cons_of_mem a hx) y
      (List.mem_cons_of_mem a hy))
    rw [List.countP_cons]
    by_cases hpa : p a = true
    · have hzero : l.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro b hb hpb
        exact ha (huniq a List.mem_cons_self b (List.mem_cons_of_mem a hb) hpa hpb ▸ hb)
      rw [hzero, ite_eq_left hpa, ite_eq_left ⟨a, List.mem_cons_self, hpa⟩]
    · rw [ih', ite_eq_right hpa]
      by_cases hex : ∃ b ∈ l, p b = true
      · obtain ⟨b, hb, hpb⟩ := hex
        rw [ite_eq_left ⟨b, hb, hpb⟩, ite_eq_left ⟨b, List.mem_cons_of_mem a hb, hpb⟩]
      · rw [ite_eq_right hex, ite_eq_right]
        rintro ⟨b, hb, hpb⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hpa hpb
        · exact hex ⟨b, hb, hpb⟩

/-- **Comparison as disjoint patterns.** For $x < 2^R$ and $w \le 2^R$, exactly one comparison
pattern of $w$ holds at $x$ when $x < w$, and none otherwise. -/
theorem countP_cmpMatch {R w x : ℕ} (hx : x < 2 ^ R) (hw : w ≤ 2 ^ R) :
    (cmpLevels R w).countP (fun j => decide (CmpMatch R w j x)) = if x < w then 1 else 0 := by
  unfold cmpLevels
  rw [countP_eq_of_unique ((List.nodup_range).filter _)]
  · by_cases hxw : x < w
    · obtain ⟨j, hj, hwj, hm⟩ := exists_good hx hw hxw
      rw [ite_eq_left hxw, ite_eq_left]
      exact ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, hwj⟩, by simpa using hm⟩
    · rw [ite_eq_right hxw, ite_eq_right]
      rintro ⟨j, hj, hm⟩
      rw [List.mem_filter, List.mem_range] at hj
      exact hxw (lt_of_good hx hw hj.1 hj.2 (by simpa using hm))
  · intro a ha b hb hpa hpb
    rw [List.mem_filter, List.mem_range] at ha hb
    have hma : CmpMatch R w a x := by simpa using hpa
    have hmb : CmpMatch R w b x := by simpa using hpb
    rcases lt_trichotomy a b with h | h | h
    · exact (good_unique hw ha.1 hb.1 ha.2 hb.2 hma hmb h).elim
    · exact h
    · exact (good_unique hw hb.1 ha.1 hb.2 ha.2 hmb hma h).elim

end Cslib.Complexity.Classes.QMA.EnergyTest
