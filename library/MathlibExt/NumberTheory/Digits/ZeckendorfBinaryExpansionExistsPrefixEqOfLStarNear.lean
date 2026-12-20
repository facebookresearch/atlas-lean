/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfMaxBlockScaling

/-!
# Nearby expansions share long prefixes

Let $L$ be a list of natural numbers of length at least $2$ with nonzero first entry, and let
$Q$ be a strictly decreasing sequence in $(0, 1)$ such that
$\varepsilon \mapsto \sum_k \varepsilon_k Q_k$ is a bijection from the $L^*$-collection $E^*$
onto $(0, 1)$. The main result, `exists_prefix_eq_of_lStar_near`, is Lemma 5 of Sungkon Chang,
*Distribution of Zeckendorf Expressions*: for $\varepsilon \in E^*$ with value $x$ and every $n$,
the members of $E^*$ with value slightly above $x$ agree with $\varepsilon$ at the indices
$i \le n$, and those with value slightly below $x$ agree there with $\inf(\varepsilon)$.

The proof first reads off from `tsum_lStarInf_mul_eq` (applied to the unit coefficient
functions) and `tsum_maxLStarBlock_mul_eq` that $Q_k = \omega^{k+1}$ with $\omega = Q_0$ and that
the maximal block starting at $s$ has value $\omega^s$. Then:

* if a block sum $\alpha$ has all its blocks ending before $b$, gluing $\alpha$ below $b$ to
  members $\eta$ of $E^*$ shifted to start at $b$ gives members of $E^*$ whose values fill the
  interval from $\sum_{k < b} \alpha_k Q_k$ to $\sum_{k < b} \alpha_k Q_k + \omega^b$; by
  injectivity every member of $E^*$ with value in that interval is such a gluing;
* a member of $E^*$ whose first digit different from the maximal block starting at $0$ has index
  at most $m$ has value below $\sum_{k \le m} (\bar\beta_0)_k Q_k < 1$, since its tail after
  that digit has value below $\omega^{j+1} = Q_j$.

For values above $x$, and for values below $x$ when $\varepsilon$ has infinite support, we glue
along an index $b > n$ that no block of $\varepsilon$ runs across. When $\varepsilon$ has last
nonzero digit $c$, the values below $x$ are gluings at $c + 1$ of $\varepsilon$ with digit
$c$ lowered by one, and the glued member has value close to $1$, so it starts like the maximal
block.

## References

* Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
  Lemma 5 (arXiv:2308.12872v1, Section 2.3).
-/

namespace MetaMathlibExt

open Finset

section Helpers

variable {L : List ℕ}

/-- Translating a maximal block and the index by the same amount. -/
private theorem maxLStarBlock_add_add (s b i : ℕ) :
    maxLStarBlock L (s + b) (i + b) = maxLStarBlock L s i := by
  simp [maxLStarBlock, show i + b - (s + b) = i - s by omega]

/-- A coefficient function equal to `α` below `b` and to `τ` shifted to start at `b` from `b`
on. -/
private def glue (b : ℕ) (α τ : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < b then α i else τ (i - b)

private theorem glue_of_lt {b i : ℕ} (α τ : ℕ → ℕ) (h : i < b) : glue b α τ i = α i := by
  simp [glue, h]

private theorem glue_add (b : ℕ) (α τ : ℕ → ℕ) (i : ℕ) : glue b α τ (i + b) = τ i := by
  simp [glue]

/-- The digits of a block sum below an index `b` that no block runs across form a block sum. -/
private theorem isLStarBlockSum_restrict {I : Set (ℕ × ℕ)} {η : ℕ → ℕ}
    (h : IsLStarBlockSum L I η) {b : ℕ} (hb : ∀ p ∈ I, p.1 < b → p.2 < b) :
    IsLStarBlockSum L {p ∈ I | p.2 < b} (fun i => if i < b then η i else 0) := by
  refine ⟨fun p hp => h.1 p hp.1, h.2.1.subset fun p hp => hp.1, fun p hp => ?_, fun i hi => ?_⟩
  · obtain ⟨hmid, hend⟩ := h.2.2.1 p hp.1
    have hpb := hp.2
    exact ⟨fun i h1 h2 => by simp [show i < b by omega, hmid i h1 h2], by simpa [hp.2] using hend⟩
  · by_cases hib : i < b
    · simp only [hib, ite_true]
      exact h.2.2.2 i fun p hp hmem => hi p ⟨hp, hb p hp (lt_of_le_of_lt hmem.1 hib)⟩ hmem
    · simp [hib]

/-- The digits of a block sum from an index `b` that no block runs across, shifted to start at
`0`, form a block sum. -/
private theorem isLStarBlockSum_shift {I : Set (ℕ × ℕ)} {η : ℕ → ℕ}
    (h : IsLStarBlockSum L I η) {b : ℕ} (hb : ∀ p ∈ I, p.1 < b → p.2 < b) :
    IsLStarBlockSum L ((fun p : ℕ × ℕ => (p.1 + b, p.2 + b)) ⁻¹' I) (fun i => η (i + b)) := by
  refine ⟨fun p hp => by simpa using h.1 _ hp, fun p hp q hq hpq => ?_, fun p hp => ?_,
    fun i hi => ?_⟩
  · have hne : (p.1 + b, p.2 + b) ≠ (q.1 + b, q.2 + b) := fun heq =>
      hpq (Prod.ext (by simpa using congrArg Prod.fst heq) (by simpa using congrArg Prod.snd heq))
    refine Set.disjoint_left.mpr fun i hi hi' => Set.disjoint_left.mp (h.2.1 hp hq hne)
      (show i + b ∈ Set.Icc (p.1 + b) (p.2 + b) from ?_)
      (show i + b ∈ Set.Icc (q.1 + b) (q.2 + b) from ?_)
    · simp only [Set.mem_Icc] at hi ⊢
      omega
    · simp only [Set.mem_Icc] at hi' ⊢
      omega
  · obtain ⟨hmid, hend⟩ := h.2.2.1 _ hp
    refine ⟨fun i h1 h2 => ?_, ?_⟩
    · dsimp only
      rw [hmid (i + b) (by simpa using h1) (by simpa using h2), maxLStarBlock_add_add]
    · simpa [maxLStarBlock_add_add] using hend
  · refine h.2.2.2 _ fun p hp hmem => ?_
    have h1 : b ≤ p.1 := by
      by_contra hlt
      push Not at hlt
      have := hb p hp hlt
      have := hmem.2
      omega
    have hp' : (p.1 - b + b, p.2 - b + b) ∈ I := by
      rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel (h1.trans (h.1 p hp))]
      exact hp
    refine hi (p.1 - b, p.2 - b) hp' ⟨?_, ?_⟩
    · have := hmem.1
      dsimp only
      omega
    · have := hmem.2
      dsimp only
      omega

/-- Gluing a block sum whose blocks end before `b` to a block sum shifted to start at `b` gives a
block sum. -/
private theorem isLStarBlockSum_glue {I J : Set (ℕ × ℕ)} {α τ : ℕ → ℕ}
    (hα : IsLStarBlockSum L I α) {b : ℕ} (hI : ∀ p ∈ I, p.2 < b) (hτ : IsLStarBlockSum L J τ) :
    IsLStarBlockSum L (I ∪ (fun p : ℕ × ℕ => (p.1 + b, p.2 + b)) '' J) (glue b α τ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p (hp | ⟨q, hq, rfl⟩)
    · exact hα.1 p hp
    · have := hτ.1 q hq
      dsimp only
      omega
  · rintro p (hp | ⟨p', hp', rfl⟩) q (hq | ⟨q', hq', rfl⟩) hpq
    · exact hα.2.1 hp hq hpq
    · refine Set.disjoint_left.mpr fun i hi hi' => ?_
      have := hI p hp
      simp only [Set.mem_Icc] at hi hi'
      omega
    · refine Set.disjoint_left.mpr fun i hi hi' => ?_
      have := hI q hq
      simp only [Set.mem_Icc] at hi hi'
      omega
    · have hne : p' ≠ q' := fun heq => hpq (by rw [heq])
      refine Set.disjoint_left.mpr fun i hi hi' => Set.disjoint_left.mp (hτ.2.1 hp' hq' hne)
        (show i - b ∈ Set.Icc p'.1 p'.2 from ?_) (show i - b ∈ Set.Icc q'.1 q'.2 from ?_)
      · simp only [Set.mem_Icc] at hi ⊢
        omega
      · simp only [Set.mem_Icc] at hi' ⊢
        omega
  · rintro p (hp | ⟨q, hq, rfl⟩)
    · obtain ⟨hmid, hend⟩ := hα.2.2.1 p hp
      have hpb := hI p hp
      exact ⟨fun i h1 h2 => by rw [glue_of_lt _ _ (by omega), hmid i h1 h2], by
        rwa [glue_of_lt _ _ hpb]⟩
    · obtain ⟨hmid, hend⟩ := hτ.2.2.1 q hq
      refine ⟨fun i h1 h2 => ?_, ?_⟩
      · dsimp only at h1 h2
        obtain ⟨t, rfl⟩ : ∃ t, i = t + b := ⟨i - b, by omega⟩
        rw [glue_add, maxLStarBlock_add_add, hmid t (by omega) (by omega)]
      · dsimp only
        rwa [glue_add, maxLStarBlock_add_add]
  · intro i hi
    by_cases hib : i < b
    · rw [glue_of_lt _ _ hib]
      exact hα.2.2.2 i fun p hp hmem => hi p (Or.inl hp) hmem
    · obtain ⟨t, rfl⟩ : ∃ t, i = t + b := ⟨i - b, by omega⟩
      rw [glue_add]
      refine hτ.2.2.2 t fun q hq hmem => hi _ (Or.inr ⟨q, hq, rfl⟩) ?_
      simp only [Set.mem_Icc] at hmem ⊢
      omega

/-- The unit coefficient function at `j` lies in `E*`. -/
private theorem unit_mem (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (j : ℕ) :
    (fun i => if i = j then 1 else 0) ∈ lStarCollection L := by
  classical
  refine ⟨fun h => by simpa using congrFun h j, ?_⟩
  have hex : ∃ r, (if r = 0 then 1 else 0) < L.getD (r % L.length) 0 :=
    ⟨L.length, by simpa [show L.length ≠ 0 by omega] using Nat.pos_of_ne_zero he⟩
  have hrspec := Nat.find_spec hex
  refine ⟨{(j, j + Nat.find hex)}, ⟨by simp, Set.pairwiseDisjoint_singleton _ _, ?_, ?_⟩⟩
  · simp only [Set.mem_singleton_iff, forall_eq]
    refine ⟨fun i hi1 hi2 => ?_, ?_⟩
    · have hmin := Nat.find_min hex (show i - j < Nat.find hex by omega)
      rw [maxLStarBlock_of_le hi1]
      by_cases hij : i = j
      · subst hij
        simp only [Nat.sub_self, Nat.zero_mod, ite_true, not_lt] at hmin ⊢
        omega
      · simp only [hij, ite_false, show i - j ≠ 0 by omega, not_lt, Nat.le_zero] at hmin ⊢
        exact hmin.symm
    · rw [maxLStarBlock_of_le (by omega), show j + Nat.find hex - j = Nat.find hex by omega]
      by_cases hr0 : Nat.find hex = 0
      · simpa [hr0] using hrspec
      · simpa [hr0, show j + Nat.find hex ≠ j by omega] using hrspec
  · intro i hi
    have := hi (j, j + Nat.find hex) rfl
    simp only [Set.mem_Icc, not_and_or, not_le] at this
    simp only [ite_eq_right_iff]
    omega

/-- Members of `E*` have summable series, as their values are positive. -/
private theorem summable_of_mem {Q : ℕ → ℝ}
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L) :
    Summable fun k => (ε k : ℝ) * Q k := by
  by_contra hns
  have := (hbij.mapsTo hε).1
  simp only [tsum_eq_zero_of_not_summable hns, lt_irrefl] at this

/-- **The fundamental sequence is geometric.** For a list of length at least two with nonzero
first digit, if evaluation at a strictly decreasing sequence `Q` in `(0, 1)` maps the
`L`-star collection bijectively onto `(0, 1)`, then `Q k = Q 0 ^ (k + 1)` and the maximal
block starting at `s` has value `Q 0 ^ s`. -/
public theorem geometric_of_bijOn_lStarCollection
    (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) {Q : ℕ → ℝ} (hQ : StrictAnti Q)
    (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) :
    (∀ k, Q k = Q 0 ^ (k + 1)) ∧ ∀ s, ∑' k, (maxLStarBlock L s k : ℝ) * Q k = Q 0 ^ s := by
  set A := ∑' k, (maxLStarBlock L 0 k : ℝ) * Q k
  have hunit (j : ℕ) : Q j = Q 0 ^ (j + 1) * A := by
    have hinf : lStarInf L (fun i => if i = j then 1 else 0) = maxLStarBlock L (j + 1) := by
      obtain ⟨hbefore, hat, hafter⟩ := lStarInf_of_last_nonzero L (ε := fun i =>
        if i = j then 1 else 0) (c := j) (by simp) (fun i hi => by simp [hi.ne'])
      funext i
      rcases lt_trichotomy i j with hi | rfl | hi
      · rw [hbefore i hi, maxLStarBlock_of_lt (by omega)]
        simp [hi.ne]
      · rw [hat, maxLStarBlock_of_lt (by omega)]
        simp
      · exact hafter i hi
    have h := tsum_lStarInf_mul_eq L hL he hQ hQ01 hbij (unit_mem hL he j)
    rw [hinf, tsum_maxLStarBlock_mul_eq L L hL he hL he hQ hQ01 hbij,
      tsum_eq_single j fun k hk => by simp [hk]] at h
    simpa using h
  have hA : A = 1 := by
    have h0 := hunit 0
    have hpos := (hQ01 0).1
    rw [zero_add, pow_one] at h0
    nlinarith
  refine ⟨fun k => by rw [hunit k, hA, mul_one], fun s => ?_⟩
  rw [tsum_maxLStarBlock_mul_eq L L hL he hL he hQ hQ01 hbij]
  exact (congrArg (Q 0 ^ s * ·) hA).trans (mul_one _)

/-- The series of a glued coefficient function splits into the digits below `b` and `Q 0 ^ b`
times the series of the shifted part. -/
private theorem tsum_glue {Q : ℕ → ℝ} (hgeom : ∀ k, Q k = Q 0 ^ (k + 1)) (α τ : ℕ → ℕ) (b : ℕ)
    (hτ : Summable fun k => (τ k : ℝ) * Q k) :
    Summable (fun k => (glue b α τ k : ℝ) * Q k) ∧
      ∑' k, (glue b α τ k : ℝ) * Q k =
        ∑ k ∈ range b, (α k : ℝ) * Q k + Q 0 ^ b * ∑' k, (τ k : ℝ) * Q k := by
  have hshift : (fun i => (glue b α τ (i + b) : ℝ) * Q (i + b)) =
      fun i => Q 0 ^ b * ((τ i : ℝ) * Q i) := by
    funext i
    rw [glue_add, hgeom (i + b), hgeom i]
    ring
  have hs : Summable (fun k => (glue b α τ k : ℝ) * Q k) := by
    rw [← summable_nat_add_iff b, hshift]
    exact hτ.mul_left _
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add b, hshift, tsum_mul_left]
  congr 1
  exact sum_congr rfl fun k hk => by rw [glue_of_lt _ _ (mem_range.mp hk)]

/-- Block sums have summable series of value in `[0, 1)`: they are `0` or members of `E*`. -/
private theorem summable_tsum_lt_one {Q : ℕ → ℝ} (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) {J : Set (ℕ × ℕ)} {τ : ℕ → ℕ} (hτ : IsLStarBlockSum L J τ) :
    Summable (fun k => (τ k : ℝ) * Q k) ∧ 0 ≤ ∑' k, (τ k : ℝ) * Q k ∧
      ∑' k, (τ k : ℝ) * Q k < 1 := by
  refine ⟨?_, tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (hQ01 k).1.le, ?_⟩
  · by_cases h0 : τ = 0
    · simp [h0]
    · exact summable_of_mem hbij ⟨h0, J, hτ⟩
  · by_cases h0 : τ = 0
    · simp [h0]
    · exact (hbij.mapsTo ⟨h0, J, hτ⟩).2

/-- **Cylinders.** Let `α` be a block sum whose blocks end before `b`, with
`H = ∑_{k < b} α_k Q_k`. Every member of `E*` with value strictly between `H` and
`H + Q 0 ^ b` is `α` below `b`, glued to a member `η` of `E*` shifted to start at `b`. -/
private theorem eq_glue_of_mem (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) {Q : ℕ → ℝ}
    (hQ : StrictAnti Q) (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) {I : Set (ℕ × ℕ)} {α : ℕ → ℕ} (hα : IsLStarBlockSum L I α) {b : ℕ}
    (hI : ∀ p ∈ I, p.2 < b) {ε' : ℕ → ℕ} (hε' : ε' ∈ lStarCollection L)
    (h1 : ∑ k ∈ range b, (α k : ℝ) * Q k < ∑' k, (ε' k : ℝ) * Q k)
    (h2 : ∑' k, (ε' k : ℝ) * Q k < ∑ k ∈ range b, (α k : ℝ) * Q k + Q 0 ^ b) :
    ∃ η ∈ lStarCollection L, ε' = glue b α η ∧
      ∑' k, (ε' k : ℝ) * Q k =
        ∑ k ∈ range b, (α k : ℝ) * Q k + Q 0 ^ b * ∑' k, (η k : ℝ) * Q k := by
  have hgeom := (geometric_of_bijOn_lStarCollection hL he hQ hQ01 hbij).1
  set H := ∑ k ∈ range b, (α k : ℝ) * Q k
  set y := ∑' k, (ε' k : ℝ) * Q k
  have hω : 0 < Q 0 ^ b := pow_pos (hQ01 0).1 b
  have ht : (y - H) / Q 0 ^ b ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hω, (div_lt_one hω).mpr (by linarith)⟩
  obtain ⟨η, hη, hηt⟩ := hbij.surjOn ht
  simp only at hηt
  obtain ⟨hη0, J, hJ⟩ := hη
  have hval := (tsum_glue hgeom α η b (summable_of_mem hbij ⟨hη0, J, hJ⟩)).2
  rw [hηt, mul_div_cancel₀ _ hω.ne', add_sub_cancel] at hval
  have hmem : glue b α η ∈ lStarCollection L := by
    refine ⟨fun h0 => hη0 (funext fun i => ?_), _, isLStarBlockSum_glue hα hI hJ⟩
    simpa [glue_add] using congrFun h0 (i + b)
  have heq : ε' = glue b α η := hbij.injOn hε' hmem hval.symm
  refine ⟨η, ⟨hη0, J, hJ⟩, heq, ?_⟩
  rw [hηt, mul_div_cancel₀ _ hω.ne', add_sub_cancel]

/-- A block sum splits at an index `b` that no block runs across. -/
private theorem tsum_split (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) {Q : ℕ → ℝ}
    (hQ : StrictAnti Q) (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) {I : Set (ℕ × ℕ)} {η : ℕ → ℕ} (hη : IsLStarBlockSum L I η) {b : ℕ}
    (hb : ∀ p ∈ I, p.1 < b → p.2 < b) :
    ∑' k, (η k : ℝ) * Q k = ∑ k ∈ range b, (η k : ℝ) * Q k +
      Q 0 ^ b * ∑' k, (η (k + b) : ℝ) * Q k ∧ 0 ≤ ∑' k, (η (k + b) : ℝ) * Q k ∧
      ∑' k, (η (k + b) : ℝ) * Q k < 1 := by
  have hgeom := (geometric_of_bijOn_lStarCollection hL he hQ hQ01 hbij).1
  obtain ⟨hs, hnn, hlt⟩ := summable_tsum_lt_one hQ01 hbij (isLStarBlockSum_shift hη hb)
  have hglue : glue b η (fun i => η (i + b)) = η := by
    funext i
    by_cases hib : i < b
    · exact glue_of_lt _ _ hib
    · simp [glue, hib, Nat.sub_add_cancel (not_lt.mp hib)]
  refine ⟨?_, hnn, hlt⟩
  have := (tsum_glue hgeom η (fun i => η (i + b)) b hs).2
  rwa [hglue] at this

/-- Let $L$ have length at least two and nonzero first digit, and let $Q$ be strictly decreasing
in $(0,1)$ with evaluation bijecting the $L^*$-collection with $(0,1)$. For every $m$ there is
$0 < \delta \le 1$ such that each member with value greater than $1-\delta$ agrees with the
maximal block starting at zero at all indices from $0$ through $m$.

Source: derived here. -/
public theorem exists_eq_maxLStarBlock_of_near_one (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    {Q : ℕ → ℝ} (hQ : StrictAnti Q) (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) (m : ℕ) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ η ∈ lStarCollection L, 1 - δ < ∑' k, (η k : ℝ) * Q k →
      ∀ i ≤ m, η i = maxLStarBlock L 0 i := by
  classical
  obtain ⟨hgeom, hβ⟩ := geometric_of_bijOn_lStarCollection hL he hQ hQ01 hbij
  have hnn (ε : ℕ → ℕ) (k : ℕ) : 0 ≤ (ε k : ℝ) * Q k :=
    mul_nonneg (Nat.cast_nonneg _) (hQ01 k).1.le
  set S := ∑ k ∈ range (m + 1), (maxLStarBlock L 0 k : ℝ) * Q k
  have hβs : Summable fun k => (maxLStarBlock L 0 k : ℝ) * Q k := by
    by_contra hns
    have := hβ 0
    rw [tsum_eq_zero_of_not_summable hns, pow_zero] at this
    exact zero_ne_one this
  have hSlt : S < 1 := by
    have hsplit := (hβs.sum_add_tsum_nat_add (m + 1)).symm
    rw [hβ 0, pow_zero] at hsplit
    have hidx : m + 1 ≤ L.length * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have htail : 0 < ∑' i, (maxLStarBlock L 0 (i + (m + 1)) : ℝ) * Q (i + (m + 1)) := by
      refine ((summable_nat_add_iff (m + 1)).mpr hβs).tsum_pos (fun i => hnn _ _)
        (L.length * (m + 1) - (m + 1)) ?_
      rw [Nat.sub_add_cancel hidx, maxLStarBlock_of_le (Nat.zero_le _), Nat.sub_zero,
        Nat.mul_mod_right]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero he) (hQ01 _).1
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => hnn _ k
  refine ⟨1 - S, by linarith, by linarith, fun η hη hval i hi => ?_⟩
  by_contra hne
  have hex : ∃ j, η j ≠ maxLStarBlock L 0 j := ⟨i, hne⟩
  set j := Nat.find hex
  have hjm : j ≤ m := (Nat.find_min' hex hne).trans hi
  have hjne : η j ≠ maxLStarBlock L 0 j := Nat.find_spec hex
  have hbelow : ∀ k < j, η k = maxLStarBlock L 0 k := fun k hk => by
    simpa using Nat.find_min hex hk
  obtain ⟨-, I, hI⟩ := hη
  -- a block containing `j` is the block `[0, j]`
  have hcov : ∀ p ∈ I, p.1 ≤ j → j ≤ p.2 → p.1 = 0 ∧ p.2 = j := by
    intro p hp h1 h2
    have hp1 : p.1 = 0 := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · omega
      obtain ⟨q, hq, hq0⟩ : ∃ q ∈ I, 0 ∈ Set.Icc q.1 q.2 := by
        by_contra hnone
        push Not at hnone
        have h0 := hI.2.2.2 0 hnone
        rw [hbelow 0 hjpos] at h0
        exact he (by simpa [maxLStarBlock] using h0)
      have hq1 : q.1 = 0 := by
        have := hq0.1
        omega
      have hq2 : j ≤ q.2 := by
        by_contra hlt
        push Not at hlt
        have hend := (hI.2.2.1 q hq).2
        rw [hbelow q.2 hlt, hq1] at hend
        exact lt_irrefl _ hend
      have hpq : p = q := by
        by_contra hpq
        exact Set.disjoint_left.mp (hI.2.1 hp hq hpq) (show j ∈ Set.Icc p.1 p.2 from ⟨h1, h2⟩)
          (show j ∈ Set.Icc q.1 q.2 from ⟨by omega, hq2⟩)
      rw [hpq, hq1]
    refine ⟨hp1, ?_⟩
    by_contra hp2
    exact hjne (by rw [(hI.2.2.1 p hp).1 j h1 (by omega), hp1])
  have hlow : η j < maxLStarBlock L 0 j := by
    by_cases hc : ∃ p ∈ I, p.1 ≤ j ∧ j ≤ p.2
    · obtain ⟨p, hp, h1, h2⟩ := hc
      obtain ⟨hp1, hp2⟩ := hcov p hp h1 h2
      have := (hI.2.2.1 p hp).2
      rwa [hp1, hp2] at this
    · push Not at hc
      have h0 : η j = 0 := hI.2.2.2 j fun p hp hmem =>
        absurd hmem.2 (by have := hc p hp hmem.1; omega)
      omega
  have hfree : ∀ p ∈ I, p.1 < j + 1 → p.2 < j + 1 := by
    intro p hp h1
    by_contra h2
    have := hcov p hp (by omega) (by omega)
    omega
  obtain ⟨hsplit, -, hlt⟩ := tsum_split hL he hQ hQ01 hbij hI hfree
  have hhead : ∑ k ∈ range (j + 1), (η k : ℝ) * Q k =
      ∑ k ∈ range j, (maxLStarBlock L 0 k : ℝ) * Q k + (η j : ℝ) * Q j := by
    rw [sum_range_succ]
    congr 1
    exact sum_congr rfl fun k hk => by rw [hbelow k (mem_range.mp hk)]
  have hdigit : (η j : ℝ) + 1 ≤ maxLStarBlock L 0 j := by exact_mod_cast hlow
  have hle : ∑ k ∈ range (j + 1), (maxLStarBlock L 0 k : ℝ) * Q k ≤ S :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => hnn _ k
  rw [sum_range_succ] at hle
  rw [hhead, ← hgeom j] at hsplit
  have hQj := (hQ01 j).1
  nlinarith

/-- There is an index above `n` that no block runs across. -/
private theorem exists_free_index {I : Set (ℕ × ℕ)} {ε : ℕ → ℕ} (h : IsLStarBlockSum L I ε)
    (n : ℕ) : ∃ b, n < b ∧ ∀ p ∈ I, p.1 < b → p.2 < b := by
  by_cases hc : ∃ p ∈ I, n ∈ Set.Icc p.1 p.2
  · obtain ⟨p, hp, hn⟩ := hc
    refine ⟨p.2 + 1, by have := hn.2; omega, fun q hq h1 => ?_⟩
    by_contra h2
    have hqp : q = p := by
      by_contra hqp
      exact Set.disjoint_left.mp (h.2.1 hq hp hqp) (show p.2 ∈ Set.Icc q.1 q.2 from
        ⟨by omega, by omega⟩) (show p.2 ∈ Set.Icc p.1 p.2 from ⟨h.1 p hp, le_rfl⟩)
    rw [hqp] at h2
    omega
  · push Not at hc
    refine ⟨n + 1, by omega, fun q hq h1 => ?_⟩
    by_contra h2
    exact hc q hq ⟨by omega, by omega⟩

/-- Lowering the last nonzero digit `c` of a block sum by one, and dropping the digits after
`c`, gives a block sum whose blocks end at or before `c`. -/
private theorem isLStarBlockSum_lower {I : Set (ℕ × ℕ)} {ε : ℕ → ℕ} (h : IsLStarBlockSum L I ε)
    {c : ℕ} (hc : ε c ≠ 0) :
    ∃ I' : Set (ℕ × ℕ), IsLStarBlockSum L I'
      (fun i => if i < c then ε i else if i = c then ε c - 1 else 0) ∧ ∀ p ∈ I', p.2 < c + 1 := by
  obtain ⟨p, hp, hcp⟩ : ∃ p ∈ I, c ∈ Set.Icc p.1 p.2 := by
    by_contra hnone
    push Not at hnone
    exact hc (h.2.2.2 c hnone)
  obtain ⟨hmid, hend⟩ := h.2.2.1 p hp
  have hle : ε c ≤ maxLStarBlock L p.1 c := by
    rcases eq_or_lt_of_le hcp.2 with heq | hlt
    · rw [heq]
      exact hend.le
    · exact (hmid c hcp.1 hlt).le
  refine ⟨{q ∈ I | q.2 < p.1} ∪ {(p.1, c)}, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro q (hq | hq)
    · exact h.1 q hq.1
    · rw [Set.mem_singleton_iff.mp hq]
      exact hcp.1
  · rw [Set.union_singleton, Set.pairwiseDisjoint_insert]
    refine ⟨h.2.1.subset fun q hq => hq.1, fun q hq _ => ?_⟩
    refine Set.disjoint_left.mpr fun i hi hi' => ?_
    have := hq.2
    simp only [Set.mem_Icc] at hi hi'
    omega
  · rintro q (hq | hq)
    · obtain ⟨hqmid, hqend⟩ := h.2.2.1 q hq.1
      have hqc : q.2 < c := lt_of_lt_of_le hq.2 hcp.1
      refine ⟨fun i h1 h2 => ?_, ?_⟩
      · simp [show i < c by omega, hqmid i h1 h2]
      · simpa [hqc] using hqend
    · rw [Set.mem_singleton_iff.mp hq]
      refine ⟨fun i h1 h2 => ?_, ?_⟩
      · dsimp only at h1 h2 ⊢
        simp [h2, hmid i h1 (by have := hcp.2; omega)]
      · dsimp only
        simp only [lt_irrefl, ite_false, ite_true]
        omega
  · intro i hi
    rcases lt_trichotomy i c with hic | rfl | hic
    · simp only [hic, ite_true]
      refine h.2.2.2 i fun q hq hmem => ?_
      by_cases hq2 : q.2 < p.1
      · exact hi q (Or.inl ⟨hq, hq2⟩) hmem
      · by_cases hqp : q = p
        · rw [hqp] at hmem
          exact hi (p.1, c) (Or.inr rfl) ⟨hmem.1, hic.le⟩
        · push Not at hq2
          exact Set.disjoint_left.mp (h.2.1 hq hp hqp)
            (show max q.1 p.1 ∈ Set.Icc q.1 q.2 from
              ⟨le_max_left _ _, max_le (hmem.1.trans hmem.2) hq2⟩)
            (show max q.1 p.1 ∈ Set.Icc p.1 p.2 from ⟨le_max_right _ _, max_le (by
              have := hmem.1; have := hcp.2; omega) (hcp.1.trans hcp.2)⟩)
    · exact absurd ⟨hcp.1, le_rfl⟩ (hi (p.1, i) (Or.inr rfl))
    · simp [show ¬ i < c by omega, hic.ne']
  · rintro q (hq | hq)
    · have := hq.2
      have := hcp.1
      omega
    · rw [Set.mem_singleton_iff.mp hq]
      dsimp only
      omega

end Helpers

/-- **Nearby expansions share long prefixes.** Let $L$ be a list of natural numbers of length at
least $2$ with nonzero first entry, let $E^*$ be its $L^*$-collection, and let $Q$ be a strictly
decreasing sequence in $(0, 1)$ such that $\varepsilon \mapsto \sum_k \varepsilon_k Q_k$ is a
bijection from $E^*$ onto $(0, 1)$; indices start at $0$. Let $\varepsilon \in E^*$, put
$x = \sum_k \varepsilon_k Q_k$, and let $n \in \mathbb N$. Define $\inf(\varepsilon)$ as follows:
if $\varepsilon$ has infinitely many nonzero entries, then $\inf(\varepsilon) = \varepsilon$;
otherwise, with $c$ the largest index such that $\varepsilon_c \ne 0$, $\inf(\varepsilon)$ agrees
with $\varepsilon$ at indices below $c$, has entry $\varepsilon_c - 1$ at index $c$, and agrees
at indices above $c$ with the maximal $L^*$-block starting at index $c + 1$. Then there is
$\delta > 0$ such that every $\varepsilon' \in E^*$ with
$x < \sum_k \varepsilon'_k Q_k < x + \delta$ satisfies $\varepsilon'_i = \varepsilon_i$ for all
$i \le n$, and every $\varepsilon' \in E^*$ with $x - \delta < \sum_k \varepsilon'_k Q_k < x$
satisfies $\varepsilon'_i = \inf(\varepsilon)_i$ for all $i \le n$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 5 (`integers-2025-A25-lem-5`; arXiv:2308.12872v1, Section 2.3). -/
public theorem exists_prefix_eq_of_lStar_near (L : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) {Q : ℕ → ℝ} (hQ : StrictAnti Q) (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L) (n : ℕ) :
    ∃ δ > 0,
      (∀ ε' ∈ lStarCollection L, ∑' k, (ε k : ℝ) * Q k < ∑' k, (ε' k : ℝ) * Q k →
        ∑' k, (ε' k : ℝ) * Q k < ∑' k, (ε k : ℝ) * Q k + δ → ∀ i ≤ n, ε' i = ε i) ∧
      (∀ ε' ∈ lStarCollection L, ∑' k, (ε k : ℝ) * Q k - δ < ∑' k, (ε' k : ℝ) * Q k →
        ∑' k, (ε' k : ℝ) * Q k < ∑' k, (ε k : ℝ) * Q k → ∀ i ≤ n, ε' i = lStarInf L ε i) := by
  classical
  have hgeom := (geometric_of_bijOn_lStarCollection hL he hQ hQ01 hbij).1
  have hω (b : ℕ) : 0 < Q 0 ^ b := pow_pos (hQ01 0).1 b
  obtain ⟨hε0, I, hI⟩ := hε
  obtain ⟨b, hnb, hb⟩ := exists_free_index hI n
  obtain ⟨hsplit, hτ0, hτ1⟩ := tsum_split hL he hQ hQ01 hbij hI hb
  have hres := isLStarBlockSum_restrict hI hb
  have hresI : ∀ p ∈ {p ∈ I | p.2 < b}, p.2 < b := fun p hp => hp.2
  have hreseq : ∑ k ∈ range b, ((if k < b then ε k else 0 : ℕ) : ℝ) * Q k =
      ∑ k ∈ range b, (ε k : ℝ) * Q k :=
    sum_congr rfl fun k hk => by rw [ite_eq_left (mem_range.mp hk)]
  -- the right-hand side
  set T := ∑' k, (ε (k + b) : ℝ) * Q k
  have hright : ∀ ε' ∈ lStarCollection L, ∑' k, (ε k : ℝ) * Q k < ∑' k, (ε' k : ℝ) * Q k →
      ∑' k, (ε' k : ℝ) * Q k < ∑' k, (ε k : ℝ) * Q k + Q 0 ^ b * (1 - T) →
      ∀ i ≤ n, ε' i = ε i := by
    intro ε' hε' h1 h2 i hi
    obtain ⟨η, -, heq, -⟩ := eq_glue_of_mem hL he hQ hQ01 hbij hres hresI hε'
      (by rw [hreseq]; nlinarith [hω b]) (by rw [hreseq]; nlinarith [hω b])
    rw [heq, glue_of_lt _ _ (by omega), ite_eq_left (by omega)]
  -- the left-hand side
  by_cases hlast : ∃ c, ε c ≠ 0 ∧ ∀ i, c < i → ε i = 0
  · obtain ⟨c, hc, hzero⟩ := hlast
    obtain ⟨hbefore, hat, hafter⟩ := lStarInf_of_last_nonzero L hc hzero
    obtain ⟨I', hI', hI'c⟩ := isLStarBlockSum_lower hI hc
    obtain ⟨δ', hδ', hδ'1, hnear⟩ :=
      exists_eq_maxLStarBlock_of_near_one hL he hQ hQ01 hbij n
    set α : ℕ → ℕ := fun i => if i < c then ε i else if i = c then ε c - 1 else 0
    have hx : ∑' k, (ε k : ℝ) * Q k = ∑ k ∈ range (c + 1), (α k : ℝ) * Q k + Q 0 ^ (c + 1) := by
      rw [tsum_eq_sum (s := range (c + 1)) fun k hk => by
        simp [hzero k (by simpa using hk)], sum_range_succ, sum_range_succ, ← hgeom c]
      have hαc : (α c : ℝ) = ε c - 1 := by
        simp only [α, lt_irrefl, ite_false, ite_true]
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc), Nat.cast_one]
      have hsumα : ∑ k ∈ range c, (α k : ℝ) * Q k = ∑ k ∈ range c, (ε k : ℝ) * Q k :=
        sum_congr rfl fun k hk => by simp [α, mem_range.mp hk]
      rw [hαc, hsumα]
      ring
    refine ⟨min (Q 0 ^ b * (1 - T)) (Q 0 ^ (c + 1) * δ'),
      lt_min (mul_pos (hω b) (by linarith)) (mul_pos (hω _) hδ'),
      fun ε' hε' h1 h2 => hright ε' hε' h1 (lt_of_lt_of_le h2 (by gcongr; exact min_le_left _ _)),
      fun ε' hε' h1 h2 i hi => ?_⟩
    have h1' : ∑' k, (ε k : ℝ) * Q k - Q 0 ^ (c + 1) * δ' < ∑' k, (ε' k : ℝ) * Q k :=
      lt_of_le_of_lt (by gcongr; exact min_le_right _ _) h1
    obtain ⟨η, hη, heq, hval⟩ := eq_glue_of_mem hL he hQ hQ01 hbij hI' hI'c hε'
      (by nlinarith [hω (c + 1)]) (by linarith)
    have hηnear : 1 - δ' < ∑' k, (η k : ℝ) * Q k := by
      by_contra hle
      push Not at hle
      have := mul_le_mul_of_nonneg_left hle (hω (c + 1)).le
      nlinarith
    rw [heq]
    rcases lt_trichotomy i c with hic | rfl | hic
    · rw [glue_of_lt _ _ (by omega), hbefore i hic]
      simp [α, hic]
    · rw [glue_of_lt _ _ (by omega), hat]
      simp [α]
    · obtain ⟨t, rfl⟩ : ∃ t, i = t + (c + 1) := ⟨i - (c + 1), by omega⟩
      rw [glue_add, hafter _ hic, hnear η hη hηnear t (by omega), ← maxLStarBlock_add_add 0,
        zero_add]
  · have hsupp : ∀ c, ∃ i, c < i ∧ ε i ≠ 0 := by
      intro c
      by_contra hall
      push Not at hall
      obtain ⟨d, hd⟩ : ∃ d, ε d ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hε0 (funext h0)
      -- the last nonzero digit up to `c`
      have hex : ∃ m, m ≤ c ∧ ε (c - m) ≠ 0 := by
        refine ⟨c - d, Nat.sub_le _ _, ?_⟩
        have hdc : d ≤ c := by
          by_contra hdc
          exact hd (hall d (by omega))
        rwa [Nat.sub_sub_self hdc]
      obtain ⟨hmc, hm⟩ := Nat.find_spec hex
      refine hlast ⟨c - Nat.find hex, hm, fun i hi => ?_⟩
      by_cases hic : c < i
      · exact hall i hic
      · by_contra hne
        have := Nat.find_min' hex (m := c - i) ⟨Nat.sub_le _ _, by
          rwa [Nat.sub_sub_self (by omega)]⟩
        omega
    have hinf : lStarInf L ε = ε := lStarInf_of_infinite_support L hsupp
    have hTpos : 0 < T := by
      obtain ⟨i, hi, hne⟩ := hsupp b
      have hs := (summable_tsum_lt_one hQ01 hbij (isLStarBlockSum_shift hI hb)).1
      refine hs.tsum_pos (fun k => mul_nonneg (Nat.cast_nonneg _) (hQ01 k).1.le) (i - b) ?_
      rw [Nat.sub_add_cancel hi.le]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hne) (hQ01 _).1
    refine ⟨min (Q 0 ^ b * (1 - T)) (Q 0 ^ b * T),
      lt_min (mul_pos (hω b) (by linarith)) (mul_pos (hω b) hTpos),
      fun ε' hε' h1 h2 => hright ε' hε' h1 (lt_of_lt_of_le h2 (by gcongr; exact min_le_left _ _)),
      fun ε' hε' h1 h2 i hi => ?_⟩
    have h1' : ∑' k, (ε k : ℝ) * Q k - Q 0 ^ b * T < ∑' k, (ε' k : ℝ) * Q k :=
      lt_of_le_of_lt (by gcongr; exact min_le_right _ _) h1
    obtain ⟨η, -, heq, -⟩ := eq_glue_of_mem hL he hQ hQ01 hbij hres hresI hε'
      (by rw [hreseq]; linarith) (by rw [hreseq]; nlinarith [hω b])
    rw [hinf, heq, glue_of_lt _ _ (by omega), ite_eq_left (by omega)]

end MetaMathlibExt
