/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Order.SuccPred.Nat

@[expose] public section

namespace MetaMathlibExt

/-! # Minimal descent permutations
-/

private def descents (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  Finset.filter (fun i => f (i + 1) < f i) (Finset.Icc 1 (n - 1))

private lemma exists_descent_between (f : ℕ → ℕ) (a b : ℕ) (hab : a < b)
    (hba : f b < f a) :
    ∃ j, a ≤ j ∧ j < b ∧ f (j + 1) < f j := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hlast : f (b + 1) < f b
    · exact ⟨b, by omega, by omega, hlast⟩
    · have hle : f b ≤ f (b + 1) := by omega
      by_cases hab' : a = b
      · subst a
        omega
      · have hab' : a < b := by omega
        obtain ⟨j, haj, hjb, hd⟩ := ih hab' (lt_of_le_of_lt hle hba)
        exact ⟨j, haj, by omega, hd⟩

private lemma descent_card_le_of_pattern (n k : ℕ) (f g φ : ℕ → ℕ)
    (hmap : Set.MapsTo φ (Set.Icc 1 k) (Set.Icc 1 n))
    (hinc : ∀ a ∈ Set.Icc 1 k, ∀ b ∈ Set.Icc 1 k, a < b → φ a < φ b)
    (hpat : ∀ a ∈ Set.Icc 1 k, ∀ b ∈ Set.Icc 1 k,
      (g a < g b ↔ f (φ a) < f (φ b))) :
    (descents g k).card ≤ (descents f n).card := by
  classical
  have hasDesc : ∀ i ∈ descents g k,
      ∃ j, φ i ≤ j ∧ j < φ (i + 1) ∧ f (j + 1) < f j := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hiI : i ∈ Finset.Icc 1 (k - 1) := hi'.1
    have hiD : g (i + 1) < g i := hi'.2
    have hib : 1 ≤ i ∧ i ≤ k - 1 := Finset.mem_Icc.mp hiI
    have hii : i ∈ Set.Icc 1 k := ⟨hib.1, by omega⟩
    have his : i + 1 ∈ Set.Icc 1 k := ⟨by omega, by omega⟩
    exact exists_descent_between f (φ i) (φ (i + 1))
      (hinc i hii (i + 1) his (by omega)) ((hpat (i + 1) his i hii).mp hiD)
  let pick : ℕ → ℕ := fun i =>
    if hi : i ∈ descents g k then
      Nat.find (hasDesc i hi)
    else 0
  apply Finset.card_le_card_of_injOn pick
  · intro i hi
    have hiF : i ∈ descents g k := hi
    have hi' := Finset.mem_filter.mp hiF
    have hib := Finset.mem_Icc.mp hi'.1
    have hp := Nat.find_spec (hasDesc i hiF)
    have hleft := hmap ⟨hib.1, by omega⟩
    have hright := hmap (show i + 1 ∈ Set.Icc 1 k from ⟨by omega, by omega⟩)
    simp only [Set.mem_Icc] at hleft hright
    rw [show pick i = Nat.find (hasDesc i hiF) by simp [pick, hiF]]
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp.2.2⟩
  · intro i hi j hj heq
    have hiF : i ∈ descents g k := hi
    have hjF : j ∈ descents g k := hj
    have hi' := Finset.mem_filter.mp hiF
    have hj' := Finset.mem_filter.mp hjF
    have hib := Finset.mem_Icc.mp hi'.1
    have hjb := Finset.mem_Icc.mp hj'.1
    have hpi := Nat.find_spec (hasDesc i hiF)
    have hpj := Nat.find_spec (hasDesc j hjF)
    rw [show pick i = Nat.find (hasDesc i hiF) by simp [pick, hiF]] at heq
    rw [show pick j = Nat.find (hasDesc j hjF) by simp [pick, hjF]] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hbetween : φ (i + 1) ≤ φ j := by
        rcases lt_or_eq_of_le (show i + 1 ≤ j by omega) with hlt | he
        · exact (hinc (i + 1) ⟨by omega, by omega⟩ j ⟨hjb.1, by omega⟩ hlt).le
        · exact (congrArg φ he).le
      omega
    · have hbetween : φ (j + 1) ≤ φ i := by
        rcases lt_or_eq_of_le (show j + 1 ≤ i by omega) with hlt | he
        · exact (hinc (j + 1) ⟨by omega, by omega⟩ i ⟨hib.1, by omega⟩ hlt).le
        · exact (congrArg φ he).le
      omega

private def skipIndex (j a : ℕ) : ℕ :=
  if a < j then a else a + 1

private def eraseValue (r x : ℕ) : ℕ :=
  if x < r then x else x - 1

private def deletePerm (f : ℕ → ℕ) (j a : ℕ) : ℕ :=
  eraseValue (f j) (f (skipIndex j a))

private def unskipIndex (j x : ℕ) : ℕ :=
  if x < j then x else x - 1

private lemma skip_unskip (j x : ℕ) (hx : x ≠ j) (hxp : 0 < x) :
    skipIndex j (unskipIndex j x) = x := by
  by_cases h : x < j
  · simp [unskipIndex, skipIndex, h]
  · have hjx : j < x := by omega
    have hnlt : ¬ x - 1 < j := by omega
    simp [unskipIndex, skipIndex, h, hnlt]
    omega

private lemma unskip_mem (n j x : ℕ) (hj : j ∈ Set.Icc 1 n)
    (hx : x ∈ Set.Icc 1 n) (hne : x ≠ j) :
    unskipIndex j x ∈ Set.Icc 1 (n - 1) := by
  simp only [Set.mem_Icc] at hj hx ⊢
  simp only [unskipIndex]
  split <;> omega

private lemma unskip_lt_iff (j x y : ℕ) (hy : y ≠ j)
    (hxp : 0 < x) (hyp : 0 < y) :
    unskipIndex j x < unskipIndex j y ↔ x < y := by
  simp only [unskipIndex]
  split <;> split <;> omega

private lemma skipIndex_mem (n j a : ℕ) (hj : j ∈ Set.Icc 1 n)
    (ha : a ∈ Set.Icc 1 (n - 1)) :
    skipIndex j a ∈ Set.Icc 1 n := by
  simp only [Set.mem_Icc] at hj ha ⊢
  simp only [skipIndex]
  split <;> omega

private lemma skipIndex_ne (j a : ℕ) : skipIndex j a ≠ j := by
  simp only [skipIndex]
  split <;> omega

/-- `skipIndex j` is injective on all of `ℕ`. -/
private lemma skipIndex_injective (j : ℕ) : Function.Injective (skipIndex j) := by
  intro a b heq
  simp only [skipIndex] at heq
  split at heq <;> split at heq <;> omega

private lemma skipIndex_strictMonoOn (n j : ℕ) :
    ∀ a ∈ Set.Icc 1 (n - 1), ∀ b ∈ Set.Icc 1 (n - 1), a < b →
      skipIndex j a < skipIndex j b := by
  intro a ha b hb hab
  simp only [skipIndex]
  split <;> split <;> omega

private lemma eraseValue_lt_iff (r x y : ℕ) (hr : 0 < r) (hy : y ≠ r) :
    eraseValue r x < eraseValue r y ↔ x < y := by
  simp only [eraseValue]
  split <;> split <;> omega

private lemma deletePerm_pattern (n j : ℕ) (σ : ℕ → ℕ)
    (hσ : Set.BijOn σ (Set.Icc 1 n) (Set.Icc 1 n)) (hj : j ∈ Set.Icc 1 n) :
    Set.MapsTo (skipIndex j) (Set.Icc 1 (n - 1)) (Set.Icc 1 n) ∧
      (∀ a ∈ Set.Icc 1 (n - 1), ∀ b ∈ Set.Icc 1 (n - 1), a < b →
        skipIndex j a < skipIndex j b) ∧
      ∀ a ∈ Set.Icc 1 (n - 1), ∀ b ∈ Set.Icc 1 (n - 1),
        (deletePerm σ j a < deletePerm σ j b ↔
          σ (skipIndex j a) < σ (skipIndex j b)) := by
  refine ⟨?_, skipIndex_strictMonoOn n j, ?_⟩
  · exact fun _ ha => skipIndex_mem n j _ hj ha
  · intro a ha b hb
    have hsa := skipIndex_mem n j a hj ha
    have hsb := skipIndex_mem n j b hj hb
    have hr := hσ.mapsTo hj
    have hneb : σ (skipIndex j b) ≠ σ j := fun h =>
      skipIndex_ne j b (hσ.injOn hsb hj h)
    exact eraseValue_lt_iff (σ j) (σ (skipIndex j a)) (σ (skipIndex j b)) hr.1 hneb

private lemma deletePerm_bijOn (n j : ℕ) (σ : ℕ → ℕ)
    (hσ : Set.BijOn σ (Set.Icc 1 n) (Set.Icc 1 n)) (hj : j ∈ Set.Icc 1 n) :
    Set.BijOn (deletePerm σ j) (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) := by
  have hrangej := hσ.mapsTo hj
  simp only [Set.mem_Icc] at hrangej
  apply Set.BijOn.mk
  · intro a ha
    have hskip := skipIndex_mem n j a hj ha
    have hx := hσ.mapsTo hskip
    have hnepos : skipIndex j a ≠ j := skipIndex_ne j a
    have hneval : σ (skipIndex j a) ≠ σ j := fun h =>
      hnepos (hσ.injOn hskip hj h)
    simp only [Set.mem_Icc] at ha hx ⊢
    simp only [deletePerm, eraseValue]
    split <;> omega
  · intro a ha b hb heq
    have hpat := (deletePerm_pattern n j σ hσ hj).2.2
    have hab := hpat a ha b hb
    have hba := hpat b hb a ha
    exact skipIndex_injective j
      (hσ.injOn (skipIndex_mem n j a hj ha) (skipIndex_mem n j b hj hb) (by omega))
  · intro y hy
    have hjv := hσ.mapsTo hj
    simp only [Set.mem_Icc] at hj hy hjv
    let x := if y < σ j then y else y + 1
    have hx : x ∈ Set.Icc 1 n := by
      simp only [Set.mem_Icc, x]
      split <;> omega
    obtain ⟨p, hp, hsp⟩ := hσ.surjOn hx
    simp only [Set.mem_Icc] at hp
    have hpj : p ≠ j := by
      intro h
      subst p
      simp only [x] at hsp
      split at hsp <;> omega
    refine ⟨unskipIndex j p, unskip_mem n j p hj hp hpj, ?_⟩
    have hskip : skipIndex j (unskipIndex j p) = p := skip_unskip j p hpj (by omega)
    simp only [deletePerm, hskip, hsp, x, eraseValue]
    by_cases hylt : y < σ j
    · simp [hylt]
    · have hnlt : ¬ y + 1 < σ j := by omega
      simp [hylt, hnlt]

/-- If `p ∈ [1, n - 1]` is not a descent of `f`, and for every `a ∈ [1, n - 2]` the index `a` is
a descent of `g` exactly when `skipIndex p a` is a descent of `f`, then `g` on `[1, n - 1]` and
`f` on `[1, n]` have the same number of descents. -/
private lemma descents_card_eq_of_skip (n p : ℕ) (f g : ℕ → ℕ) (hp : p ∈ Set.Icc 1 (n - 1))
    (hskip : p ∉ descents f n)
    (hiff : ∀ a ∈ Finset.Icc 1 ((n - 1) - 1),
      (g (a + 1) < g a ↔ f (skipIndex p a + 1) < f (skipIndex p a))) :
    (descents g (n - 1)).card = (descents f n).card := by
  classical
  apply Finset.card_bij (fun a _ => skipIndex p a)
  · intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr (skipIndex_mem (n - 1) p a hp (Finset.mem_Icc.mp ha'.1)),
        (hiff a ha'.1).mp ha'.2⟩
  · intro a _ b _ heq
    exact skipIndex_injective p heq
  · intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hbb := Finset.mem_Icc.mp hb'.1
    have hbp : b ≠ p := by
      rintro rfl
      exact hskip hb
    have ha : unskipIndex p b ∈ Finset.Icc 1 ((n - 1) - 1) :=
      Finset.mem_Icc.mpr (unskip_mem (n - 1) p b hp hbb hbp)
    have hsa : skipIndex p (unskipIndex p b) = b := skip_unskip p b hbp hbb.1
    refine ⟨unskipIndex p b, Finset.mem_filter.mpr ⟨ha, (hiff _ ha).mpr ?_⟩, hsa⟩
    rw [hsa]
    exact hb'.2

/-- Let `σ` permute `[1, n]`, let `i ∈ [1, n - 1]` not be a descent of `σ`, and let `j` be `i` or
`i + 1`. Suppose that, whenever `1 < j < n`, `σ (j + 1) < σ (j - 1)` holds exactly when
`σ (p + 1) < σ p` for `p = skipIndex i (j - 1)`. Then deleting position `j` from `σ` keeps the
number of descents. -/
private lemma delete_card_eq_of_bridge (n i j : ℕ) (σ : ℕ → ℕ)
    (hσ : Set.BijOn σ (Set.Icc 1 n) (Set.Icc 1 n)) (hi : i ∈ Set.Icc 1 (n - 1))
    (hskip : i ∉ descents σ n) (hij : j = i ∨ j = i + 1)
    (hbridge : 1 < j → j < n → (σ (j + 1) < σ (j - 1) ↔
      σ (skipIndex i (j - 1) + 1) < σ (skipIndex i (j - 1)))) :
    (descents (deletePerm σ j) (n - 1)).card = (descents σ n).card := by
  simp only [Set.mem_Icc] at hi
  refine descents_card_eq_of_skip n i σ (deletePerm σ j) hi hskip fun a ha => ?_
  have hab := Finset.mem_Icc.mp ha
  rw [(deletePerm_pattern n j σ hσ ⟨by omega, by omega⟩).2.2
    (a + 1) ⟨by omega, by omega⟩ a ⟨by omega, by omega⟩]
  by_cases heq : a + 1 = j
  · subst heq
    simpa [skipIndex] using hbridge (by omega) (by omega)
  · have hsucc : skipIndex j (a + 1) = skipIndex i a + 1 := by
      simp only [skipIndex]
      split <;> split <;> omega
    have hsame : skipIndex j a = skipIndex i a := by
      simp only [skipIndex]
      split <;> split <;> omega
    rw [hsucc, hsame]

private lemma delete_card_lt_of_diamonds (n j : ℕ) (σ : ℕ → ℕ)
    (hσ : Set.BijOn σ (Set.Icc 1 n) (Set.Icc 1 n)) (hj : j ∈ Set.Icc 1 n)
    (hn : 1 < n)
    (hdiamond : ∀ i ∈ Finset.Icc 1 (n - 1), σ i < σ (i + 1) →
      2 ≤ i ∧ i ≤ n - 2 ∧
        (σ i < σ (i - 1) ∧ σ (i - 1) < σ (i + 2) ∧ σ (i + 2) < σ (i + 1) ∨
          σ i < σ (i + 2) ∧ σ (i + 2) < σ (i - 1) ∧ σ (i - 1) < σ (i + 1))) :
    (descents (deletePerm σ j) (n - 1)).card < (descents σ n).card := by
  classical
  simp only [Set.mem_Icc] at hj
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hne : ∀ a, 1 ≤ a → a < n → σ a ≠ σ (a + 1) := fun a ha han h => by
    have := hσ.injOn ⟨ha, han.le⟩ ⟨by omega, han⟩ h
    omega
  have hdesc : ∀ a ∈ descents (deletePerm σ (j + 1)) (n - 1), 1 ≤ a ∧ a + 1 < n ∧
      σ (skipIndex (j + 1) (a + 1)) < σ (skipIndex (j + 1) a) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have hab := Finset.mem_Icc.mp ha'.1
    exact ⟨hab.1, by omega, ((deletePerm_pattern n (j + 1) σ hσ hj).2.2
      (a + 1) ⟨by omega, by omega⟩ a ⟨by omega, by omega⟩).mp ha'.2⟩
  -- An ascent at `j` would put `σ j` below `σ (j + 2)`, so deletion creates no descent at `j`.
  have hleft : 1 ≤ j → j + 1 < n → σ (j + 2) < σ j → σ (j + 1) < σ j := by
    intro h1 hn' hlt
    by_contra hnot
    have := hdiamond j (Finset.mem_Icc.mpr ⟨h1, by omega⟩) (by have := hne j h1 (by omega); omega)
    omega
  obtain ⟨p, hpT, hp⟩ : ∃ p ∈ descents σ n,
      ∀ a ∈ descents (deletePerm σ (j + 1)) (n - 1), skipIndex (j + 1) a ≠ p := by
    by_cases hdes : j + 1 < n ∧ σ (j + 2) < σ (j + 1)
    · exact ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdes.2⟩,
        fun a _ => skipIndex_ne (j + 1) a⟩
    · have hlast : 1 ≤ j ∧ σ (j + 1) < σ j ∧ (j + 1 < n → σ j < σ (j + 2)) := by
        by_cases hjn : j + 1 < n
        · have hne' : σ (j + 1) ≠ σ (j + 2) := hne (j + 1) (by omega) hjn
          have hd := hdiamond (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (show σ (j + 1) < σ (j + 2) by omega)
          simp only [Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd] at hd
          omega
        · by_contra hnot
          have := hdiamond j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (by have := hne j (by omega) (by omega); omega)
          omega
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlast.2.1⟩, ?_⟩
      rintro a ha heq
      obtain ⟨-, han, hlt⟩ := hdesc a ha
      obtain rfl : a = j := by
        simp only [skipIndex] at heq
        split at heq <;> omega
      simp only [skipIndex, lt_irrefl, Nat.lt_succ_self, ite_true, ite_false] at hlt
      exact (hlast.2.2 han).not_gt hlt
  refine (Finset.card_le_card_of_injOn (skipIndex (j + 1)) (t := (descents σ n).erase p) ?_
    (skipIndex_injective _).injOn).trans_lt (Finset.card_erase_lt_of_mem hpT)
  intro a ha
  obtain ⟨h1, han, hlt⟩ := hdesc a ha
  refine Finset.mem_erase.mpr ⟨hp a ha, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ?_, ?_⟩⟩
  · simp only [skipIndex]
    split <;> omega
  · by_cases heq : a = j
    · subst heq
      simp only [skipIndex, lt_irrefl, Nat.lt_succ_self, ite_true, ite_false] at hlt ⊢
      exact hleft h1 han hlt
    · have hsucc : skipIndex (j + 1) (a + 1) = skipIndex (j + 1) a + 1 := by
        simp only [skipIndex]
        split <;> split <;> omega
      rwa [hsucc] at hlt

/--
**Characterization of minimal permutations with a given number of descents.** Let $\sigma$ be a
permutation of $\{1, \dots, n\}$ and let $d$ be a natural number. A descent of a permutation
$\tau$ of $\{1, \dots, k\}$ is an index $1 \le i \le k - 1$ with $\tau(i+1) < \tau(i)$, and $\tau$
occurs in $\sigma$ if there are positions $\varphi(1) < \dots < \varphi(k)$ in $\{1, \dots, n\}$
with $\tau(a) < \tau(b)$ exactly when $\sigma(\varphi(a)) < \sigma(\varphi(b))$. Then $\sigma$ has
exactly $d$ descents and no permutation $\tau$ of $\{1, \dots, k\}$ with $0 < k < n$ occurring in
$\sigma$ has exactly $d$ descents if and only if $\sigma$ has exactly $d$ descents and every
ascent $i$ of $\sigma$ (an index $1 \le i \le n - 1$ with $\sigma(i) < \sigma(i+1)$) satisfies
$2 \le i \le n - 2$ and either $\sigma(i) < \sigma(i-1) < \sigma(i+2) < \sigma(i+1)$ or
$\sigma(i) < \sigma(i+2) < \sigma(i-1) < \sigma(i+1)$; that is, the entries at positions
$i-1, i, i+1, i+2$ form the pattern $2143$ or $3142$.

Source: Stefano Bilotta, Elisabetta Grazzini, and Elisa Pergola, "Enumeration of Two Particular Sets
of Minimal Permutations", Journal of Integer Sequences 18 (2015), Article 15.10.2, Theorem
`thm:characterization`, lines 230-237,
<https://cs.uwaterloo.ca/journals/JIS/VOL18/Grazzini/graz3.tex>.

Proves `Wanted` entry `descent_minimal_iff`.
-/
theorem descent_minimal_iff (n d : ℕ) (σ : ℕ → ℕ)
    (hσ : Set.BijOn σ (Set.Icc 1 n) (Set.Icc 1 n)) :
    ((Finset.filter (fun i => σ (i + 1) < σ i) (Finset.Icc 1 (n - 1))).card = d ∧
      ∀ (k : ℕ) (τ : ℕ → ℕ), 0 < k → k < n → Set.BijOn τ (Set.Icc 1 k) (Set.Icc 1 k) →
        (∃ φ : ℕ → ℕ, Set.MapsTo φ (Set.Icc 1 k) (Set.Icc 1 n) ∧
          (∀ a ∈ Set.Icc 1 k, ∀ b ∈ Set.Icc 1 k, a < b → φ a < φ b) ∧
          ∀ a ∈ Set.Icc 1 k, ∀ b ∈ Set.Icc 1 k, (τ a < τ b ↔ σ (φ a) < σ (φ b))) →
        (Finset.filter (fun i => τ (i + 1) < τ i) (Finset.Icc 1 (k - 1))).card ≠ d) ↔
    ((Finset.filter (fun i => σ (i + 1) < σ i) (Finset.Icc 1 (n - 1))).card = d ∧
      ∀ i ∈ Finset.Icc 1 (n - 1), σ i < σ (i + 1) →
        2 ≤ i ∧ i ≤ n - 2 ∧
          (σ i < σ (i - 1) ∧ σ (i - 1) < σ (i + 2) ∧ σ (i + 2) < σ (i + 1) ∨
            σ i < σ (i + 2) ∧ σ (i + 2) < σ (i - 1) ∧ σ (i - 1) < σ (i + 1))) := by
  constructor
  · rintro ⟨hcard, hmin⟩
    refine ⟨hcard, ?_⟩
    intro i hi hasi
    have hib := Finset.mem_Icc.mp hi
    have hn : 1 < n := by omega
    have hiS : i ∈ Set.Icc 1 n := ⟨hib.1, by omega⟩
    have hisS : i + 1 ∈ Set.Icc 1 n := ⟨by omega, by omega⟩
    have hne : ∀ a ∈ Set.Icc 1 n, ∀ b ∈ Set.Icc 1 n, a ≠ b → σ a ≠ σ b :=
      fun a ha b hb hab h => hab (hσ.injOn ha hb h)
    have deletion_ne : ∀ j, j ∈ Set.Icc 1 n →
        (descents (deletePerm σ j) (n - 1)).card ≠ d := by
      intro j hj
      apply hmin (n - 1) (deletePerm σ j) (by omega) (by omega)
        (deletePerm_bijOn n j σ hσ hj)
      exact ⟨skipIndex j, (deletePerm_pattern n j σ hσ hj).1,
        (deletePerm_pattern n j σ hσ hj).2⟩
    have hi_not_desc : i ∉ descents σ n := by
      intro h
      exact (not_lt_of_ge hasi.le) (Finset.mem_filter.mp h).2
    have no_bridge : ∀ j, j = i ∨ j = i + 1 → ¬ (1 < j → j < n → (σ (j + 1) < σ (j - 1) ↔
        σ (skipIndex i (j - 1) + 1) < σ (skipIndex i (j - 1)))) := fun j hij hbridge =>
      deletion_ne j ⟨by omega, by omega⟩ ((delete_card_eq_of_bridge n i j σ hσ
        ⟨hib.1, hib.2⟩ hi_not_desc hij hbridge).trans hcard)
    have hleft := no_bridge i (Or.inl rfl)
    have hright := no_bridge (i + 1) (Or.inr rfl)
    rw [show skipIndex i (i - 1) = i - 1 from ite_eq_left (by omega),
      show i - 1 + 1 = i by omega] at hleft
    rw [show skipIndex i (i + 1 - 1) = i + 1 from ite_eq_right (by omega),
      show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 from rfl] at hright
    have himS : i - 1 ∈ Set.Icc 1 n := ⟨by omega, by omega⟩
    have hi2S : i + 2 ∈ Set.Icc 1 n := ⟨by omega, by omega⟩
    have h1 := hne (i - 1) himS (i + 1) hisS (by omega)
    have h2 := hne i hiS (i + 2) hi2S (by omega)
    have h3 := hne (i - 1) himS (i + 2) hi2S (by omega)
    omega
  · rintro ⟨hcard, hdiamond⟩
    refine ⟨hcard, ?_⟩
    intro k τ hk hkn hτ hex
    obtain ⟨φ, hmap, hinc, hpat⟩ := hex
    classical
    have hn : 1 < n := by omega
    obtain ⟨j, hjB, hjomit⟩ : ∃ j ∈ Finset.Icc 1 n, j ∉ (Finset.Icc 1 k).image φ :=
      Finset.exists_mem_notMem_of_card_lt_card
        (Finset.card_image_le.trans_lt (by simpa only [Nat.card_Icc, Nat.add_sub_cancel]))
    have hj : j ∈ Set.Icc 1 n := Finset.mem_Icc.mp hjB
    have hφne : ∀ a ∈ Set.Icc 1 k, φ a ≠ j := fun a ha hEq =>
      hjomit (Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ha, hEq⟩)
    let ψ : ℕ → ℕ := fun a => unskipIndex j (φ a)
    have hψmap : Set.MapsTo ψ (Set.Icc 1 k) (Set.Icc 1 (n - 1)) := by
      intro a ha
      exact unskip_mem n j (φ a) hj (hmap ha) (hφne a ha)
    have hψinc : ∀ a ∈ Set.Icc 1 k, ∀ b ∈ Set.Icc 1 k, a < b → ψ a < ψ b := by
      intro a ha b hb hab
      exact (unskip_lt_iff j (φ a) (φ b) (hφne b hb)
        (hmap ha).1 (hmap hb).1).mpr (hinc a ha b hb hab)
    have hψpat : ∀ a ∈ Set.Icc 1 k, ∀ b ∈ Set.Icc 1 k,
        (τ a < τ b ↔ deletePerm σ j (ψ a) < deletePerm σ j (ψ b)) := by
      intro a ha b hb
      have hpa := hmap ha
      have hpb := hmap hb
      have hsa : skipIndex j (ψ a) = φ a :=
        skip_unskip j (φ a) (hφne a ha) hpa.1
      have hsb : skipIndex j (ψ b) = φ b :=
        skip_unskip j (φ b) (hφne b hb) hpb.1
      rw [(deletePerm_pattern n j σ hσ hj).2.2 (ψ a) (hψmap ha) (ψ b) (hψmap hb)]
      rw [hsa, hsb]
      exact hpat a ha b hb
    have hle : (descents τ k).card ≤
        (descents (deletePerm σ j) (n - 1)).card :=
      descent_card_le_of_pattern (n - 1) k (deletePerm σ j) τ ψ
        hψmap hψinc hψpat
    have hlt := delete_card_lt_of_diamonds n j σ hσ hj hn hdiamond
    change (descents τ k).card ≠ d
    change (descents σ n).card = d at hcard
    omega
end MetaMathlibExt
