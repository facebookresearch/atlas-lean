/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelOneTwo
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelThree0
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelThree1
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelThree2
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelThree3
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelThree4
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelThree5
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelThree6
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelThree7
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.LevelThree8
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Gram
import Mathlib.Tactic.Positivity

/-!
# The fifteen theorem: the escalation tree up to dimension four

Bhargava's escalation: start from a vector of norm `1` of a positive definite integral form
`Q` that represents `1, …, 15`. Given vectors whose Gram matrix is a canonical escalator `C` of
dimension `k ≤ 3`, take a vector `y` of norm the truant `t` of `C`. The Gram matrix
`[[C, a], [aᵀ, t]]` of the `k + 1` vectors has its column `a` in the Cauchy–Schwarz box (after
changing the signs of the vectors whose row of `C` vanishes off the diagonal, the corresponding
entries of `a` are nonnegative), so the certificate of `C` (checked by `decide +kernel` in the
`Escalation.*` files) covers it: either
some integer vector has negative value under it, which is impossible, or an integer matrix `U`
turns it into the next canonical escalator. Replacing the vectors by their combinations along
`U` gives vectors whose Gram matrix is that escalator (`exists_gram_succ`). Three steps lead to
one of the 207 escalators `escalators4` (`exists_gram_escalators4`).

`U` need not be unimodular: only the inclusion of lattices is used.

## References

* M. Bhargava, *On the Conway–Schneeberger fifteen theorem*, in *Quadratic forms and their
  applications* (Dublin, 1999), Contemp. Math. 272, Amer. Math. Soc., 2000, 27–37.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

open Matrix

variable {n : ℕ}

/-- The certificates of the escalators of dimension 1. -/
def cert1 : List (List ℕ) := [cert1_0]

/-- The certificates of the escalators of dimension 2. -/
def cert2 : List (List ℕ) := [cert2_0, cert2_1]

/-- The certificates of the escalators of dimension 3. -/
def cert3 : List (List ℕ) :=
  [cert3_0, cert3_1, cert3_2, cert3_3, cert3_4, cert3_5, cert3_6, cert3_7, cert3_8]

theorem checkEsc_one : ∀ p < escalators1.length,
    checkEsc 1 (escalators1.getD p []) (truants1.getD p 0) (boxLower1.getD p [])
      (boxBounds1.getD p []) (cert1.getD p []) escalators2 = true := by
  intro p hp
  have hp : p < 1 := hp
  interval_cases p
  exact checkEsc_1_0

theorem checkEsc_two : ∀ p < escalators2.length,
    checkEsc 2 (escalators2.getD p []) (truants2.getD p 0) (boxLower2.getD p [])
      (boxBounds2.getD p []) (cert2.getD p []) escalators3 = true := by
  intro p hp
  have hp : p < 2 := hp
  interval_cases p
  exacts [checkEsc_2_0, checkEsc_2_1]

theorem checkEsc_three : ∀ p < escalators3.length,
    checkEsc 3 (escalators3.getD p []) (truants3.getD p 0) (boxLower3.getD p [])
      (boxBounds3.getD p []) (cert3.getD p []) escalators4 = true := by
  intro p hp
  have hp : p < 9 := hp
  interval_cases p
  exacts [checkEsc_3_0, checkEsc_3_1, checkEsc_3_2, checkEsc_3_3, checkEsc_3_4, checkEsc_3_5,
    checkEsc_3_6, checkEsc_3_7, checkEsc_3_8]

/-- One escalation step: vectors with Gram matrix `C`, a certified escalator, extend to vectors
whose Gram matrix is one of the escalators `next` of the next dimension. -/
theorem exists_gram_succ {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (h15 : ∀ m ∈ Finset.Icc (1 : ℤ) 15, Represents Q m) {k : ℕ} {C : List (List ℤ)} {t : ℤ}
    {lo up : List ℕ} {cert : List ℕ} {next : List (List (List ℤ))}
    (hc : checkEsc k C t lo up cert next = true) {v : Fin k → Fin n → ℤ}
    (hv : gram Q v = ofList k C) :
    ∃ j < next.length, ∃ w : Fin (k + 1) → Fin n → ℤ,
      gram Q w = ofList (k + 1) (next.getD j []) := by
  simp only [checkEsc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, allR_eq_true,
    Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hlo, hup⟩, ht1⟩, ht15⟩, hbd⟩, hw⟩ := hc
  obtain ⟨y, hy⟩ := h15 t (Finset.mem_Icc.mpr ⟨ht1, ht15⟩)
  have hsymm := hQ.isHermitian.isSymm
  have hvij : ∀ i j : Fin k, bil Q (v i) (v j) = entL C i j := fun i j => by
    simpa [gram, ofList_eq_finMat, finMat] using congrFun (congrFun hv i) j
  -- Change the signs of the vectors that `flipOK` allows, to make their products with `y`
  -- nonnegative; this keeps the Gram matrix `C`.
  set s : Fin k → ℤ := fun i => if flipOK k C lo i = true ∧ bil Q (v i) y < 0 then -1 else 1
    with hs
  have hs1 : ∀ i, s i = 1 ∨ (s i = -1 ∧ flipOK k C lo i = true) := fun i => by
    by_cases h : flipOK k C lo i = true ∧ bil Q (v i) y < 0
    · exact Or.inr ⟨by simp [hs, h], h.1⟩
    · exact Or.inl (by simp [hs, h])
  have hzero : ∀ i j : Fin k, i ≠ j → flipOK k C lo i = true → entL C i j = 0 ∧ entL C j i = 0 :=
    fun i j hij h => by
      simp only [flipOK, Bool.and_eq_true, beq_iff_eq, allR_eq_true, Bool.or_eq_true] at h
      exact (h.2 j j.2).resolve_left fun h' => hij (Fin.ext h'.symm)
  set v1 : Fin k → Fin n → ℤ := fun i => s i • v i with hv1def
  have hv1 : ∀ i j : Fin k, bil Q (v1 i) (v1 j) = entL C i j := fun i j => by
    rw [hv1def, bil_smul_smul, hvij]
    by_cases hij : i = j
    · subst hij
      rcases hs1 i with h | ⟨h, -⟩ <;> simp [h]
    · rcases hs1 i with hi | hi
      · rcases hs1 j with hj | hj
        · simp [hi, hj]
        · simp [(hzero j i (Ne.symm hij) hj.2).2]
      · simp [(hzero i j hij hi.2).1]
  set a : Fin k → ℤ := fun i => bil Q (v1 i) y with ha
  have ha0 : ∀ i : Fin k, flipOK k C lo i = true → 0 ≤ a i := fun i h => by
    simp only [ha, hv1def, bil_smul_left, hs]
    by_cases hneg : bil Q (v i) y < 0
    · simp only [h, hneg, and_self, ↓reduceIte]
      linarith
    · simp only [hneg, and_false, ↓reduceIte]
      linarith
  have hbox : List.ofFn a ∈ box lo up := by
    refine ofFn_mem_box hlo hup fun i => ?_
    have hcs := bil_sq_le hsymm (evalQ_nonneg_of_posDef hQ) (v1 i) y
    rw [evalQ_eq_bil Q (v1 i), hv1, hy] at hcs
    have hlt : a i ^ 2 < ((up.getD i 0 : ℤ) + 1) ^ 2 := lt_of_le_of_lt hcs (hbd i i.2).1
    have habs := Int.lt_add_one_iff.mp (abs_lt_of_sq_lt_sq hlt (by positivity))
    rw [abs_le] at habs
    refine ⟨?_, habs.2⟩
    rcases (hbd i i.2).2 with h | h
    · rw [h]
      exact habs.1
    · have := ha0 i h
      have : (0 : ℤ) ≤ lo.getD i 0 := by positivity
      linarith
  set v' : Fin (k + 1) → Fin n → ℤ := Fin.snoc (α := fun _ => Fin n → ℤ) v1 y with hv'
  set G := extG k (entL C) (fun i => (List.ofFn a).getD i 0) t with hGdef
  have hG : finMat (k + 1) G = gram Q v' := by
    ext p q
    simp only [finMat, gram, of_apply]
    refine Fin.lastCases ?_ (fun i => ?_) p <;> refine Fin.lastCases ?_ (fun j => ?_) q
    · simp [hGdef, extG, hv', ← evalQ_eq_bil, hy]
    · simp [hGdef, extG, hv', ha, List.getD_eq_getElem?_getD, bil_comm hsymm y]
    · simp [hGdef, extG, hv', ha, List.getD_eq_getElem?_getD]
    · simp [hGdef, extG, hv', hv1]
  rcases walk_sound hw (List.ofFn a) hbox with hneg | ⟨c, hc⟩
  · rw [qfR_eq, hG] at hneg
    exact absurd (evalQ_gram_nonneg hQ v' _) (not_le.mpr hneg)
  · simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hj, heq⟩ := hc
    refine ⟨decodeIdx (k + 1) c, hj, fun p : Fin (k + 1) => ∑ i : Fin (k + 1),
      decodeCols (k + 1) c p i • v' i, ?_⟩
    rw [gram_sum_smul, ofList_eq_finMat, ← finMat_eq_of_eqR heq]
    ext p q
    change bil (gram Q v') _ _ = bilR (k + 1) G _ _
    rw [bilR_eq, hG]

/-- One step through a whole level of the tree. -/
theorem exists_gram_level {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (h15 : ∀ m ∈ Finset.Icc (1 : ℤ) 15, Represents Q m) {k : ℕ} {cur next : List (List (List ℤ))}
    {ts : List ℤ} {ls us : List (List ℕ)} {cs : List (List ℕ)}
    (hc : ∀ p < cur.length, checkEsc k (cur.getD p []) (ts.getD p 0) (ls.getD p [])
      (us.getD p []) (cs.getD p []) next = true)
    (h : ∃ p < cur.length, ∃ v : Fin k → Fin n → ℤ, gram Q v = ofList k (cur.getD p [])) :
    ∃ j < next.length, ∃ w : Fin (k + 1) → Fin n → ℤ,
      gram Q w = ofList (k + 1) (next.getD j []) := by
  obtain ⟨p, hp, v, hv⟩ := h
  exact exists_gram_succ hQ h15 (hc p hp) hv

/-- A positive definite integral form representing `1, …, 15` has vectors whose Gram matrix is
one of the 207 four-dimensional escalators. -/
theorem exists_gram_escalators4 {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (h15 : ∀ m ∈ Finset.Icc (1 : ℤ) 15, Represents Q m) :
    ∃ j < escalators4.length, ∃ w : Fin 4 → Fin n → ℤ,
      gram Q w = ofList 4 (escalators4.getD j []) := by
  obtain ⟨y, hy⟩ := h15 1 (by simp)
  have h1 : ∃ p < escalators1.length, ∃ v : Fin 1 → Fin n → ℤ,
      gram Q v = ofList 1 (escalators1.getD p []) := by
    refine ⟨0, by decide, fun _ => y, ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    exact (evalQ_eq_bil Q y).symm.trans hy
  exact exists_gram_level hQ h15 checkEsc_three
    (exists_gram_level hQ h15 checkEsc_two (exists_gram_level hQ h15 checkEsc_one h1))

end MathlibExt.NumberTheory.FifteenTheorem
