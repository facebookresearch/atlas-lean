/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.EnergyTest.PatternNot
public import CSLibExt.Computability.Complexity.QMA.EnergyTest.Comparator

/-!
# Label selection on a kept index register

The index register above an `m`-qubit work register holds a label index (`K` qubits at
`m, …, m + K - 1`) and a weight value (`R` qubits at `m + K, …, m + K + R - 1`). For a label
index `i < 2 ^ K` and a weight `w ≤ 2 ^ R`, the selection gate list flips the flag qubit `f`
of the work register exactly in the branches whose label index is `i` and whose weight value is
below `w`. It is a sequence of pattern-controlled NOTs on `f`, one per comparison pattern of `w`,
each also requiring the label index `i`; the patterns are disjoint, so the flips add up to the
selection indicator.

Source: M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Cambridge
University Press, 2000, Section 4.3 (controlled operations conditioned on several qubits).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

/-- **Constraints on the index register.** Every constraint holds in branch $r$, with qubit $q$ read
as bit $q - m$ of the index part. -/
def IndexMatch {t : ℕ} (m : ℕ) (r : Fin (2 ^ t)) (cs : List (ℕ × Bool)) : Prop :=
  ∀ c ∈ cs, qBit (c.1 - m) r.val = bitOf c.2

instance {t : ℕ} (m : ℕ) (r : Fin (2 ^ t)) (cs : List (ℕ × Bool)) :
    Decidable (IndexMatch m r cs) := by
  unfold IndexMatch
  infer_instance

/-- **Pattern-controlled NOTs on index constraints.** A sequence of pattern-controlled NOTs on
the work-qubit target $f$, all of whose constraints lie on index qubits, flips $f$ in branch $r$
when an odd number of the patterns hold there. -/
theorem applyCircuit_flatMap_pcnot_branchState {m t f spec : ℕ} {ws : List ℕ}
    (css : List (List (ℕ × Bool)))
    (hcs : ∀ cs ∈ css, (cs.map Prod.fst ++ f :: ws).Nodup ∧
      (∀ q ∈ cs.map Prod.fst, m ≤ q ∧ q < m + t) ∧ cs.length - 2 ≤ ws.length)
    (hf : f < m) (hws : ∀ w ∈ ws, w < m) (hfws : f ∉ ws) (hspec : spec ≠ f) (hspecm : spec < m)
    (α : Fin (2 ^ t) → ℂ) (ψ : Fin (2 ^ t) → (Fin (2 ^ m) → ℂ))
    (hψ : ∀ r (u : Fin (2 ^ m)), (∃ w ∈ ws, qBit w u.val = 1) → ψ r u = 0) :
    applyCircuit (m + t) (css.flatMap (fun cs => pcnotGates cs f spec ws)) (branchState α ψ) =
      branchState α (fun r =>
        if css.countP (fun cs => decide (IndexMatch m r cs)) % 2 = 1 then
          (fun u => ψ r (flipBit m f u)) else ψ r) := by
  induction css generalizing ψ with
  | nil =>
    change branchState α ψ = _
    congr 1
  | cons cs css ih =>
    obtain ⟨hnd, hrange, hlen⟩ := hcs cs List.mem_cons_self
    have hN : ∀ q ∈ cs.map Prod.fst ++ f :: ws, q < m + t := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact (hrange q hq).2
      · rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · have := hws q hq
          omega
    rw [List.flatMap_cons, applyCircuit_append,
      applyCircuit_pcnotGates_branchState hnd hN hlen hspec (by omega) hf hws α ψ hψ]
    have hsb : ∀ (r : Fin (2 ^ t)) (u : Fin (2 ^ m)), ∀ c ∈ cs,
        splitBit r u c.1 = qBit (c.1 - m) r.val := by
      intro r u c hc
      have := (hrange c.1 (List.mem_map_of_mem hc)).1
      unfold splitBit
      rw [ite_eq_right (by omega)]
    have hψ1 : (fun r (u : Fin (2 ^ m)) =>
        ψ r (if ∀ c ∈ cs, splitBit r u c.1 = bitOf c.2 then flipBit m f u else u)) =
        (fun r => if IndexMatch m r cs then (fun u => ψ r (flipBit m f u)) else ψ r) := by
      funext r u
      have hiff : (∀ c ∈ cs, splitBit r u c.1 = bitOf c.2) ↔ IndexMatch m r cs := by
        constructor
        · intro h c hc
          rw [← hsb r u c hc]
          exact h c hc
        · intro h c hc
          rw [hsb r u c hc]
          exact h c hc
      by_cases hM : IndexMatch m r cs
      · rw [ite_eq_left (hiff.mpr hM), ite_eq_left hM]
      · rw [ite_eq_right (fun h => hM (hiff.mp h)), ite_eq_right hM]
    rw [hψ1]
    have hclean : ∀ r (u : Fin (2 ^ m)), (∃ w ∈ ws, qBit w u.val = 1) →
        (if IndexMatch m r cs then (fun u => ψ r (flipBit m f u)) else ψ r) u = 0 := by
      rintro r u ⟨w, hw, h1⟩
      split_ifs
      · apply hψ r
        refine ⟨w, hw, ?_⟩
        rw [qBit_flipBit_of_ne (by rintro rfl; exact hfws hw)]
        exact h1
      · exact hψ r u ⟨w, hw, h1⟩
    rw [ih (fun cs' hcs' => hcs cs' (List.mem_cons_of_mem cs hcs')) _ hclean]
    congr 1
    funext r
    rw [List.countP_cons]
    have e1 : ∀ n : ℕ, (n + 1) % 2 = 1 ↔ ¬ n % 2 = 1 := fun n => by omega
    by_cases hM : IndexMatch m r cs
    · by_cases hc : css.countP (fun cs => decide (IndexMatch m r cs)) % 2 = 1
      · simp only [hM, hc, decide_true, ite_true, e1, not_true_eq_false, ite_false]
        funext u
        rw [flipBit_flipBit]
      · simp only [hM, hc, decide_true, ite_true, e1, not_false_eq_true, ite_false]
    · simp only [hM, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]

/-! ## Selection constraints -/

/-- **Label-index constraints.** Index qubit $m + k$ reads bit $k$ of $i$, for $k < K$. -/
def indexCtrls (m K i : ℕ) : List (ℕ × Bool) :=
  (List.range K).map (fun k => (m + k, i.testBit k))

/-- **Shifted constraints.** The constraints with every position shifted by $o$. -/
def shiftCtrls (o : ℕ) (cs : List (ℕ × Bool)) : List (ℕ × Bool) :=
  cs.map (fun c => (o + c.1, c.2))

/-- **Selection patterns.** The label index $i$ together with one comparison pattern of $w$ on the
weight qubits, for every comparison level. -/
def selectCtrls (m K R i w : ℕ) : List (List (ℕ × Bool)) :=
  (cmpLevels R w).map (fun j => indexCtrls m K i ++ shiftCtrls (m + K) (cmpPattern R w j))

/-- **Selection gates.** Flip the flag $f$ in the branches with label index $i$ and weight value
below $w$. -/
def selectGates (m K R i w f spec : ℕ) (ws : List ℕ) : List QGate :=
  (selectCtrls m K R i w).flatMap (fun cs => pcnotGates cs f spec ws)

/-- **Qubit values are bits.** Qubit $k$ of a basis index reads its binary digit $k$. -/
theorem qBit_eq_bitOf (k n : ℕ) : qBit k n = bitOf (n.testBit k) := by
  have h := Nat.toNat_testBit n k
  apply Fin.ext
  cases hn : n.testBit k
  · rw [hn] at h
    simp at h
    simp [qBit, bitOf]
    exact h.symm
  · rw [hn] at h
    simp at h
    simp [qBit, bitOf]
    exact h.symm

private theorem mod_two_pow_eq_iff {r i K : ℕ} (hi : i < 2 ^ K) :
    r % 2 ^ K = i ↔ ∀ k < K, r.testBit k = i.testBit k := by
  constructor
  · rintro rfl k hk
    rw [Nat.testBit_mod_two_pow]
    simp [hk]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < K
    · simp [hk, h k hk]
    · simp [hk, Nat.testBit_lt_two_pow (i := k)
        (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega : K ≤ k)))]

/-- **Label index of a branch.** The low $K$ bits of the index part. -/
def labelIdx (K : ℕ) (r : ℕ) : ℕ := r % 2 ^ K

/-- **Weight value of a branch.** The next $R$ bits of the index part. -/
def weightVal (K R : ℕ) (r : ℕ) : ℕ := r / 2 ^ K % 2 ^ R

private theorem indexMatch_select {t m K R i w j : ℕ} (hi : i < 2 ^ K) (r : Fin (2 ^ t)) :
    IndexMatch m r (indexCtrls m K i ++ shiftCtrls (m + K) (cmpPattern R w j)) ↔
      labelIdx K r.val = i ∧ CmpMatch R w j (weightVal K R r.val) := by
  unfold IndexMatch labelIdx weightVal
  rw [mod_two_pow_eq_iff hi]
  simp only [List.mem_append, indexCtrls, shiftCtrls, List.mem_map, List.mem_range]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun c hc => ?_⟩
    · have := h (m + k, i.testBit k) (Or.inl ⟨k, hk, rfl⟩)
      rw [Nat.add_sub_cancel_left, qBit_eq_bitOf] at this
      exact bitOf_inj.mp this
    · have := h (m + K + c.1, c.2) (Or.inr ⟨c, hc, rfl⟩)
      have hcR := cmpPattern_fst_lt hc
      rw [show m + K + c.1 - m = K + c.1 by omega, qBit_eq_bitOf] at this
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      simp only [hcR, decide_true, Bool.true_and]
      rw [Nat.add_comm]
      exact bitOf_inj.mp this
  · rintro ⟨h1, h2⟩ c hc
    rcases hc with ⟨k, hk, rfl⟩ | ⟨c', hc', rfl⟩
    · rw [Nat.add_sub_cancel_left, qBit_eq_bitOf, h1 k hk]
    · have hcR := cmpPattern_fst_lt hc'
      have := h2 c' hc'
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at this
      simp only [hcR, decide_true, Bool.true_and] at this
      change qBit (m + K + c'.1 - m) r.val = bitOf c'.2
      rw [show m + K + c'.1 - m = K + c'.1 by omega, qBit_eq_bitOf, Nat.add_comm, this]

/-- **Selection count.** The number of selection patterns holding in branch $r$ is $1$ when its
label index is $i$ and its weight value is below $w$, and $0$ otherwise. -/
theorem countP_selectCtrls {t m K R i w : ℕ} (hi : i < 2 ^ K) (hw : w ≤ 2 ^ R)
    (r : Fin (2 ^ t)) :
    (selectCtrls m K R i w).countP (fun cs => decide (IndexMatch m r cs)) =
      if labelIdx K r.val = i ∧ weightVal K R r.val < w then 1 else 0 := by
  unfold selectCtrls
  rw [List.countP_map]
  by_cases hidx : labelIdx K r.val = i
  · have hcongr : (cmpLevels R w).countP
        ((fun cs => decide (IndexMatch m r cs)) ∘
          (fun j => indexCtrls m K i ++ shiftCtrls (m + K) (cmpPattern R w j))) =
        (cmpLevels R w).countP (fun j => decide (CmpMatch R w j (weightVal K R r.val))) := by
      apply List.countP_congr
      intro j _
      simp only [Function.comp_apply, decide_eq_true_eq]
      rw [indexMatch_select hi r]
      exact ⟨fun h => h.2, fun h => ⟨hidx, h⟩⟩
    rw [hcongr, countP_cmpMatch
      (show weightVal K R r.val < 2 ^ R from Nat.mod_lt _ (by positivity)) hw]
    by_cases hlt : weightVal K R r.val < w
    · rw [ite_eq_left hlt, ite_eq_left ⟨hidx, hlt⟩]
    · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.2)]
  · rw [ite_eq_right (fun h => hidx h.1), List.countP_eq_zero]
    intro j _ h
    simp only [Function.comp_apply, decide_eq_true_eq] at h
    exact hidx ((indexMatch_select hi r).mp h).1

private theorem selectCtrls_length_le {m K R i w : ℕ} {cs : List (ℕ × Bool)}
    (hcs : cs ∈ selectCtrls m K R i w) : cs.length ≤ K + R := by
  unfold selectCtrls at hcs
  simp only [List.mem_map] at hcs
  obtain ⟨j, _, rfl⟩ := hcs
  simp only [List.length_append, indexCtrls, shiftCtrls, List.length_map, List.length_range]
  have := length_cmpPattern_le R w j
  omega

private theorem selectCtrls_range {m K R i w t : ℕ} (ht : K + R ≤ t) {cs : List (ℕ × Bool)}
    (hcs : cs ∈ selectCtrls m K R i w) : ∀ q ∈ cs.map Prod.fst, m ≤ q ∧ q < m + t := by
  unfold selectCtrls at hcs
  simp only [List.mem_map] at hcs
  obtain ⟨j, _, rfl⟩ := hcs
  intro q hq
  simp only [List.map_append, List.mem_append, indexCtrls, shiftCtrls, List.map_map,
    List.mem_map, List.mem_range, Function.comp_apply] at hq
  rcases hq with ⟨k, hk, rfl⟩ | ⟨c, hc, rfl⟩
  · omega
  · have := cmpPattern_fst_lt hc
    omega

private theorem selectCtrls_nodup {m K R i w f : ℕ} {ws : List ℕ} (hfws : (f :: ws).Nodup)
    (hf : f < m) (hws : ∀ w ∈ ws, w < m) {cs : List (ℕ × Bool)}
    (hcs : cs ∈ selectCtrls m K R i w) : (cs.map Prod.fst ++ f :: ws).Nodup := by
  have hrange := selectCtrls_range (t := K + R) le_rfl hcs
  unfold selectCtrls at hcs
  simp only [List.mem_map] at hcs
  obtain ⟨j, _, rfl⟩ := hcs
  rw [List.nodup_append]
  refine ⟨?_, hfws, ?_⟩
  · simp only [List.map_append, indexCtrls, shiftCtrls, List.map_map]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
    · have h := cmpPattern_fst_nodup R w j
      have : (Prod.fst ∘ fun c : ℕ × Bool => (m + K + c.1, c.2)) =
          (fun q => m + K + q) ∘ Prod.fst := rfl
      rw [this, ← List.map_map]
      exact List.Nodup.map (fun a b h => by simpa using h) h
    · intro a ha b hb
      simp only [List.mem_map, List.mem_range, Function.comp_apply] at ha hb
      obtain ⟨k, hk, rfl⟩ := ha
      obtain ⟨c, hc, rfl⟩ := hb
      omega
  · intro a ha b hb
    have := (hrange a ha).1
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := hws b hb
      omega

/-- **Selection gates on a branch state.** With the label index $i < 2^K$, the weight
$w \le 2^R$, a work-qubit flag $f$, at least $K + R - 2$ clean work-qubit ancillas, and every
branch vanishing wherever an ancilla reads $1$, the selection gates flip the flag exactly in the
branches with label index $i$ and weight value below $w$. -/
theorem applyCircuit_selectGates_branchState {m t K R i w f spec : ℕ} {ws : List ℕ}
    (ht : K + R ≤ t) (hi : i < 2 ^ K) (hw : w ≤ 2 ^ R) (hfws : (f :: ws).Nodup) (hf : f < m)
    (hws : ∀ q ∈ ws, q < m) (hlen : K + R - 2 ≤ ws.length) (hspec : spec ≠ f)
    (hspecm : spec < m) (α : Fin (2 ^ t) → ℂ) (ψ : Fin (2 ^ t) → (Fin (2 ^ m) → ℂ))
    (hψ : ∀ r (u : Fin (2 ^ m)), (∃ q ∈ ws, qBit q u.val = 1) → ψ r u = 0) :
    applyCircuit (m + t) (selectGates m K R i w f spec ws) (branchState α ψ) =
      branchState α (fun r =>
        if labelIdx K r.val = i ∧ weightVal K R r.val < w then
          (fun u => ψ r (flipBit m f u)) else ψ r) := by
  unfold selectGates
  rw [applyCircuit_flatMap_pcnot_branchState _
    (fun cs hcs => ⟨selectCtrls_nodup hfws hf hws hcs, selectCtrls_range ht hcs,
      by have := selectCtrls_length_le hcs; omega⟩)
    hf hws (List.nodup_cons.mp hfws).1 hspec hspecm α ψ hψ]
  congr 1
  funext r
  rw [countP_selectCtrls hi hw r]
  by_cases hB : labelIdx K r.val = i ∧ weightVal K R r.val < w
  · have e : (if labelIdx K r.val = i ∧ weightVal K R r.val < w then 1 else 0) % 2 = 1 := by
      rw [ite_eq_left hB]
    rw [ite_eq_left e, ite_eq_left hB]
  · have e : ¬ (if labelIdx K r.val = i ∧ weightVal K R r.val < w then 1 else 0) % 2 = 1 := by
      rw [ite_eq_right hB]
      omega
    rw [ite_eq_right e, ite_eq_right hB]

/-- **Well-formed selection.** Every gate of the selection list is well-formed. -/
theorem selectGates_wellFormed {m t K R i w f spec : ℕ} {ws : List ℕ} (ht : K + R ≤ t)
    (hfws : (f :: ws).Nodup) (hf : f < m) (hws : ∀ q ∈ ws, q < m) (hspec : spec ≠ f)
    (hspecm : spec < m) : ∀ g ∈ selectGates m K R i w f spec ws, QGateWellFormed (m + t) g := by
  intro g hg
  unfold selectGates at hg
  simp only [List.mem_flatMap] at hg
  obtain ⟨cs, hcs, hg⟩ := hg
  have hrange := selectCtrls_range ht hcs
  refine pcnotGates_wellFormed (selectCtrls_nodup hfws hf hws hcs) ?_ hspec (by omega) g hg
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact (hrange q hq).2
  · rcases List.mem_cons.mp hq with rfl | hq
    · omega
    · have := hws q hq
      omega

private theorem length_cmpLevels_le (R w : ℕ) : (cmpLevels R w).length ≤ R + 1 := by
  unfold cmpLevels
  exact (List.length_filter_le _ _).trans (by simp)

/-- **Size of the selection list.** At most $(R + 1) (12 (K + R) + 1)$ gates. -/
theorem selectGates_length_le (m K R i w f spec : ℕ) (ws : List ℕ) :
    (selectGates m K R i w f spec ws).length ≤ (R + 1) * (12 * (K + R) + 1) := by
  unfold selectGates
  have hper : ∀ cs ∈ selectCtrls m K R i w,
      (pcnotGates cs f spec ws).length ≤ 12 * (K + R) + 1 := by
    intro cs hcs
    have h1 := pcnotGates_length_le cs f spec ws
    have h2 := selectCtrls_length_le hcs
    nlinarith
  have hgen : ∀ l : List (List (ℕ × Bool)), (∀ cs ∈ l, (pcnotGates cs f spec ws).length ≤
      12 * (K + R) + 1) → (l.flatMap (fun cs => pcnotGates cs f spec ws)).length ≤
        l.length * (12 * (K + R) + 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := hl x List.mem_cons_self
      have := ih (fun cs hcs => hl cs (List.mem_cons_of_mem x hcs))
      nlinarith
  have h := hgen _ hper
  have hlen : (selectCtrls m K R i w).length ≤ R + 1 := by
    unfold selectCtrls
    rw [List.length_map]
    exact length_cmpLevels_le R w
  exact h.trans (Nat.mul_le_mul_right _ hlen)

end Cslib.Complexity.Classes.QMA.EnergyTest
