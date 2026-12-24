/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks
public import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollection
import MathlibExt.NumberTheory.Digits.ZeckendorfReversal

/-!
# Periodic Zeckendorf collections

For a digit list of length at least two with nonzero first digit, sums of disjoint blocks form
a Zeckendorf collection. For `m ≥ 1`, the maximal block of width `m` immediately precedes the
basis digit at `m`.

## References

* [S. Chang, *Distribution of Zeckendorf Expressions* (Theorem 4)][chang2025distribution]
* [S. Chang, *Distribution of Zeckendorf expressions* (§2.2, Theorem 2.10)][chang2023distribution]
* [S. Chang, *The weak converse of Zeckendorf’s theorem* (Theorem 7, cited in the journal
  article's Theorem 4)][chang2021weak]
-/

namespace MetaMathlibExt

private abbrev Digits := ℕ →₀ ℕ
private abbrev Block := Digits × ℕ × ℕ

-- Read the low `n` digits from high to low, with `t` the end of the current block.
-- A digit strictly below its bound closes the block and frees all lower positions.
private def Fits (L : List ℕ) (x : Digits) : ℕ → ℕ → Prop
  | 0, _ => True
  | n + 1, t => x n ≤ periodicTheta L t n ∧
      Fits L x n (if x n = periodicTheta L t n then t else n)

variable {L : List ℕ} {x y : Digits} {m n t : ℕ}

private theorem fits_congr (h : ∀ i < n, x i = y i) : Fits L x n t ↔ Fits L y n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [Fits, h n n.lt_succ_self, ih (fun i hi => h i (by omega))]

-- Matching maximal digits do not change the end of the current block.
private theorem fits_strip (hm : m ≤ n) (h : ∀ i, m ≤ i → i < n → x i = periodicTheta L t i) :
    Fits L x n t ↔ Fits L x m t := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    simpa only [Fits, h n hn n.lt_succ_self, le_refl, ite_true, true_and] using
      ih (fun i hi hi' => h i hi (by omega))

private theorem theta_top (hL : 0 < L.length) (n : ℕ) :
    periodicTheta L (n + 1) n = L.getD 0 0 := by
  rw [periodicTheta_apply, ite_eq_left n.lt_succ_self, Nat.add_sub_cancel, Nat.sub_self,
    Nat.mod_eq_of_lt hL]

-- Leading zeros between blocks are strict decreases at the first digit of fresh blocks.
private theorem fits_pad (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0) (hm : m ≤ n)
    (hz : ∀ i, m ≤ i → x i = 0) (hx : Fits L x m m) : Fits L x n n := by
  induction n, hm using Nat.le_induction with
  | base => exact hx
  | succ n hn ih =>
    simpa only [Fits, hz n hn, theta_top hL, ite_eq_right he.symm, Nat.zero_le, true_and] using ih

private theorem fits_zero_digits (hz : ∀ i < n, x i = 0) : Fits L x n t := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih => exact ⟨by simp [hz n n.lt_succ_self], ih fun i hi => hz i (by omega)⟩

private theorem fits_fork (hk : m < n) (hlt : x m < y m)
    (h : ∀ i, m < i → i < n → x i = y i) (hy : Fits L y n t) :
    Fits L x n t ↔ Fits L x m m := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hmn | rfl
    · simpa only [Fits, h n hmn n.lt_succ_self, hy.1, true_and] using
        ih hmn (fun i hi hi' => h i hi (by omega)) hy.2
    · have hs := hlt.trans_le hy.1
      simp [Fits, hs.ne, hs.le]

private theorem fits_add_block {z : Digits} {lo u : ℕ} (hb : IsLBlock L z lo u)
    (hy : Fits L y lo lo) (hz : ∀ i, lo ≤ i → y i = 0) : Fits L (z + y) u u := by
  rcases hb.2.2 with ⟨rfl, rfl⟩ | ⟨hhi, hlt, _⟩
  · apply (fits_strip (m := 0) (Nat.zero_le _) ?_).mpr trivial
    intro i hi _
    simp [hz i hi]
  · apply (fits_strip (m := lo + 1) hb.2.1 ?_).mpr
    · have hd : (z + y) lo < periodicTheta L u lo := by simpa [hz lo le_rfl] using hlt
      refine ⟨hd.le, ?_⟩
      rw [ite_eq_right hd.ne]
      apply (fits_congr (y := y) ?_).mpr hy
      intro i hi
      simp [hb.digit_zero (j := i) (fun h => hi.not_ge h.1)]
    · intro i hi _
      have heq := DFunLike.congr_fun hhi i
      simpa [Finsupp.filter_apply, show lo < i by omega, hz i (by omega)] using heq

private abbrev Separated (a b : Block) := a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1

private abbrev Tiling (L : List ℕ) (n : ℕ) (bs : List Block) :=
  (∀ b ∈ bs, IsLBlock L b.1 b.2.1 b.2.2 ∧ b.2.2 ≤ n) ∧ bs.Pairwise Separated

private theorem tiling_zero_above {bs : List Block} (hb : Tiling L n bs) {i : ℕ} (hi : n ≤ i) :
    (bs.map Prod.fst).sum i = 0 := by
  change Finsupp.applyAddHom i _ = _
  rw [map_list_sum, List.map_map]
  apply List.sum_eq_zero
  rintro _ h
  obtain ⟨b, hmem, rfl⟩ := List.mem_map.mp h
  exact (hb.1 b hmem).1.digit_zero fun h => h.2.not_ge ((hb.1 b hmem).2.trans hi)

-- Remove a block ending at the current width, or skip a leading zero if there is none.
private theorem tiling_fits (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0) {bs : List Block}
    (hb : Tiling L n bs) : Fits L (bs.map Prod.fst).sum n n := by
  classical
  induction n using Nat.strong_induction_on generalizing bs with
  | ind n ih =>
    cases n with
    | zero => trivial
    | succ n =>
      by_cases h : ∃ b ∈ bs, b.2.2 = n + 1
      · obtain ⟨b, hmem, hend⟩ := h
        have perm := List.perm_cons_erase hmem
        have sep := List.pairwise_cons.mp ((perm.pairwise_iff (fun h => h.symm)).mp hb.2)
        have tail : Tiling L b.2.1 (bs.erase b) := by
          refine ⟨fun c hc => ?_, sep.2⟩
          have hc' := hb.1 c (perm.mem_iff.mpr (List.mem_cons_of_mem _ hc))
          exact ⟨hc'.1, (sep.1 c hc).resolve_left (by
            have := hc'.1.2.1
            have := hc'.2
            omega)⟩
        rw [(perm.map Prod.fst).sum_eq, List.map_cons, List.sum_cons, ← hend]
        have hlo := (hb.1 b hmem).1.2.1
        exact fits_add_block (hb.1 b hmem).1 (ih _ (by omega) tail)
          (fun _ => tiling_zero_above tail)
      · have hn : Tiling L n bs := ⟨fun b hmem => ⟨(hb.1 b hmem).1,
            Nat.lt_succ_iff.mp ((hb.1 b hmem).2.lt_of_ne (fun eq => h ⟨b, hmem, eq⟩))⟩, hb.2⟩
        exact fits_pad hL he n.le_succ (fun _ => tiling_zero_above hn) (ih n n.lt_succ_self hn)

private theorem member_fits (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0)
    (hx : x ∈ periodicZeckendorfCollection L) :
    ∃ N, ∀ n ≥ N, Fits L x n n ∧ ∀ i, n ≤ i → x i = 0 := by
  obtain ⟨bs, hb, hp, rfl⟩ := hx
  refine ⟨(bs.map (·.2.2)).sum, fun n hn => ?_⟩
  have cover : Tiling L n bs := ⟨fun b hmem => ⟨hb b hmem,
    (List.le_sum_of_mem (List.mem_map.mpr ⟨b, hmem, rfl⟩)).trans hn⟩, hp⟩
  exact ⟨tiling_fits hL he cover, fun _ => tiling_zero_above cover⟩

open subcollectionLT_eval_eq_eval_bar (asc_iff)

private theorem last_difference (h : x ≠ y) : ∃ k, x k ≠ y k ∧ ∀ j > k, x j = y j := by
  rcases lt_or_gt_of_ne (toColex.injective.ne h) with hlt | hlt
  · obtain ⟨k, hk, heq⟩ := asc_iff.mpr hlt
    exact ⟨k, hk.ne, heq⟩
  · obtain ⟨k, hk, heq⟩ := asc_iff.mpr hlt
    exact ⟨k, hk.ne', fun j hj => (heq j hj).symm⟩

-- At the highest departure from the maximal block, split off a proper block.
private theorem tiling_of_fits (hx : Fits L x n n) (hz : ∀ i ≥ n, x i = 0) :
    ∃ bs, Tiling L n bs ∧ x = (bs.map Prod.fst).sum := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨[], ⟨by simp, by simp⟩, Finsupp.ext fun i => hz i (Nat.zero_le _)⟩
    by_cases heq : x = periodicTheta L n
    · refine ⟨[(x, 0, n)], ⟨?_, by simp⟩, by simp⟩
      rintro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨⟨Nat.pos_of_ne_zero hn, Nat.pos_of_ne_zero hn, Or.inl ⟨rfl, heq⟩⟩, le_rfl⟩
    obtain ⟨k, hne, hmatch⟩ := last_difference heq
    have hk : k < n := by
      by_contra! h
      exact hne (by rw [hz _ h, periodicTheta_apply, ite_eq_right h.not_gt])
    have hkfit := (fits_strip (m := k + 1) hk fun i hi _ => hmatch i hi).mp hx
    have hlt := hkfit.1.lt_of_ne hne
    have hlow : Fits L (x.filter (· < k)) k k := by
      apply (fits_congr (y := x) (fun i hi => by simp [hi])).mpr
      simpa only [ite_eq_right hne] using hkfit.2
    obtain ⟨bs, hb, hsum⟩ := ih k hk hlow (fun i hi => by simp [hi.not_gt])
    let z := x.filter (k ≤ ·)
    have block : IsLBlock L z k n := by
      refine ⟨by omega, hk, Or.inr ⟨?_, by simpa [z] using hlt, ?_⟩⟩
      · ext i
        by_cases hi : k < i
        · simp [z, hi, hi.le, hmatch i hi]
        · simp [hi]
      · ext i
        by_cases hi : i < k
        · simp [z, hi, hi.not_ge]
        · simp [hi]
    refine ⟨(z, k, n) :: bs, ⟨?_, List.pairwise_cons.mpr ⟨fun b hm => Or.inr (hb.1 b hm).2, hb.2⟩⟩,
      ?_⟩
    · intro b hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨block, le_rfl⟩
      · exact ⟨(hb.1 b hm).1, (hb.1 b hm).2.trans hk.le⟩
    · rw [List.map_cons, List.sum_cons, ← hsum]
      ext i
      rcases lt_or_ge i k with hi | hi
      · simp [z, hi, hi.not_ge]
      · simp [z, hi, hi.not_gt]

private theorem mem_of_fits (hx : Fits L x n n) (hz : ∀ i ≥ n, x i = 0) :
    x ∈ periodicZeckendorfCollection L := by
  obtain ⟨bs, hb, hsum⟩ := tiling_of_fits hx hz
  exact ⟨bs, fun b h => (hb.1 b h).1, hb.2, hsum⟩

private theorem basis_mem (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0) (m : ℕ) :
    Finsupp.single m 1 ∈ periodicZeckendorfCollection L := by
  apply mem_of_fits (n := m + 1)
  · refine ⟨?_, fits_zero_digits (fun i hi => by simp [hi.ne'])⟩
    rw [Finsupp.single_eq_same, theta_top hL]
    exact Nat.pos_of_ne_zero he
  · intro i hi
    simp [show m ≠ i by omega]

-- Borrow one unit at `m`, filling the newly freed low digits with their maximal block.
private noncomputable def borrow (L : List ℕ) (y : Digits) (m : ℕ) : Digits :=
  y.filter (m < ·) + Finsupp.single m (y m - 1) + periodicTheta L m

private theorem borrow_low (hi : n < m) : borrow L y m n = periodicTheta L m n := by
  simp [borrow, hi.not_gt, hi.ne']

private theorem borrow_at : borrow L y m m = y m - 1 := by
  simp [borrow, periodicTheta_apply]

private theorem borrow_high (hi : m < n) : borrow L y m n = y n := by
  simp [borrow, periodicTheta_apply, hi, hi.ne, hi.not_gt]

private theorem borrow_mem (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0)
    (hy : y ∈ periodicZeckendorfCollection L) (hp : 0 < y m) :
    borrow L y m ∈ periodicZeckendorfCollection L := by
  obtain ⟨N, hN⟩ := member_fits hL he hy
  let n := max N (m + 1)
  obtain ⟨hfit, hz⟩ := hN n (le_max_left ..)
  have hm : m < n := lt_of_lt_of_le m.lt_succ_self (le_max_right ..)
  apply mem_of_fits (n := n) _ (fun i hi => (borrow_high (hm.trans_le hi)).trans (hz i hi))
  apply (fits_fork hm (by rw [borrow_at]; omega) (fun i hi _ => borrow_high hi) hfit).mpr
  exact (fits_strip (m := 0) (Nat.zero_le m) (fun i _ hi => borrow_low hi)).mpr trivial

private theorem fits_below_drop (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0)
    (hx : x ∈ periodicZeckendorfCollection L) (hy : y ∈ periodicZeckendorfCollection L)
    (hlt : x m < y m) (heq : ∀ i > m, x i = y i) : Fits L x m m := by
  obtain ⟨Nx, hNx⟩ := member_fits hL he hx
  obtain ⟨Ny, hNy⟩ := member_fits hL he hy
  let n := max (m + 1) (max Nx Ny)
  exact (fits_fork (n := n) (by dsimp [n]; omega) hlt (fun i hi _ => heq i hi)
    (hNy n (by dsimp [n]; omega)).1).mp (hNx n (by dsimp [n]; omega)).1

-- Once a smaller digit closes a block, no admissible suffix exceeds the maximal fill.
private theorem le_borrow (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0)
    (hx : x ∈ periodicZeckendorfCollection L) (hy : y ∈ periodicZeckendorfCollection L)
    (hlt : x m < y m) (heq : ∀ i > m, x i = y i) : toColex x ≤ toColex (borrow L y m) := by
  apply le_of_not_gt
  intro h
  obtain ⟨i, hi, hagree⟩ := asc_iff.mpr h
  rcases lt_trichotomy i m with him | rfl | hmi
  · have hfit := fits_below_drop hL he hx hy hlt heq
    have hstrip := (fits_strip (m := i + 1) him (fun j hj hjm =>
      (hagree j hj).symm.trans (borrow_low hjm))).mp hfit
    rw [borrow_low him] at hi
    exact hi.not_ge hstrip.1
  · rw [borrow_at] at hi
    omega
  · rw [borrow_high hmi, heq i hmi] at hi
    exact (lt_irrefl _) hi

private theorem borrow_pred (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0)
    (hy : y ∈ periodicZeckendorfCollection L) (hp : 0 < y m) (hz : ∀ i < m, y i = 0) :
    IsImmediatePredecessor (periodicZeckendorfCollection L) y (borrow L y m) := by
  refine ⟨borrow_mem hL he hy hp, ⟨m, by rw [borrow_at]; omega, fun _ => borrow_high⟩, ?_⟩
  rintro z hmem ⟨k, hk, hgt⟩
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · rw [hz k hkm] at hk
    exact (Nat.not_lt_zero _ hk).elim
  · exact (le_borrow hL he hmem hy hk hgt).eq_or_lt.imp (fun h => toColex.injective h) asc_iff.mpr
  · exact Or.inr ⟨k, by rwa [borrow_high hmk], fun i hi =>
      (hgt i hi).trans (borrow_high (hmk.trans hi)).symm⟩

private theorem theta_pred (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0) (m : ℕ) :
    IsImmediatePredecessor (periodicZeckendorfCollection L) (Finsupp.single m 1)
      (periodicTheta L m) := by
  simpa [borrow, Finsupp.filter_single_of_neg] using
    borrow_pred hL he (basis_mem hL he m) (m := m) (by simp) (fun i hi => by simp [hi.ne'])

private theorem finite_below (L : List ℕ) (y : Digits) :
    {z | z ∈ periodicZeckendorfCollection L ∧ AscLexLT z y}.Finite :=
  (ZeckendorfReversal.finite_segment L y).subset fun _ hz => ⟨hz.1, (asc_iff.mp hz.2).le⟩

-- Reading a borrow backwards gives exactly the carry required by the collection axiom.
private theorem undo_borrow (hp : 0 < y m) (hz : ∀ i < m, y i = 0) :
    y = Finsupp.single m 1 + (borrow L y m).filter (m ≤ ·) := by
  ext i
  rcases lt_trichotomy i m with hi | rfl | hi
  · simp [hz i hi, hi.not_ge, hi.ne']
  · simp [borrow_at]
    omega
  · simp [hi.ne, hi.le, borrow_high hi]

private theorem borrow_filter : (borrow L y m).filter (· < m) = periodicTheta L m := by
  ext i
  rcases lt_or_ge i m with hi | hi
  · simp [hi, borrow_low hi]
  · simp [hi.not_gt, periodicTheta_apply]

private theorem carry_of_successor (hL : 0 < L.length) (he : L.getD 0 0 ≠ 0)
    (hx : x ∈ periodicZeckendorfCollection L)
    (hs : IsImmediateSuccessor (periodicZeckendorfCollection L) x y)
    (hne : y ≠ Finsupp.single 0 1 + x) :
    ∃ m, 1 ≤ m ∧ IsImmediatePredecessor (periodicZeckendorfCollection L)
      (Finsupp.single m 1) (x.filter (· < m)) ∧ y = Finsupp.single m 1 + x.filter (m ≤ ·) := by
  classical
  obtain ⟨k, hk, _⟩ := hs.2.1
  have hex : ∃ i, 0 < y i := ⟨k, (Nat.zero_le _).trans_lt hk⟩
  let m := Nat.find hex
  have hp : 0 < y m := Nat.find_spec hex
  have hz (i) (hi : i < m) : y i = 0 := Nat.eq_zero_of_not_pos (Nat.find_min hex hi)
  have hb := borrow_pred hL he hs.1 hp hz
  have eq : x = borrow L y m := by
    rcases hb.2.2 x hx hs.2.1 with eq | hlt
    · exact eq
    rcases hs.2.2 _ hb.1 hlt with eq | hgt
    · exact ((asc_iff.mp hb.2.1).ne eq).elim
    · exact (lt_asymm (asc_iff.mp hb.2.1) (asc_iff.mp hgt)).elim
  have step := undo_borrow (L := L) hp hz
  rw [← eq] at step
  refine ⟨m, ?_, eq ▸ (borrow_filter ▸ theta_pred hL he m), step⟩
  by_contra! h
  have hm : m = 0 := by omega
  have hfilter : x.filter (0 ≤ ·) = x := Finsupp.ext fun i => by simp
  exact hne (by simpa only [hm, hfilter] using step)

/-- **Periodic collections are Zeckendorf collections.** Let $L = (e_1, \dots, e_N)$ be a list of
natural numbers with $N \ge 2$ and $e_1 \ne 0$, and let $E$ be the periodic Zeckendorf collection
determined by $L$ (the sums of finitely many $L$-blocks with pairwise disjoint support
intervals). Index coefficient functions from $1$ and let $\beta^n$ be the basis coefficient
function with entry $1$ at index $n$. Then $E$ is a Zeckendorf collection, and for every
$n \ge 2$ the immediate predecessor of $\beta^n$ in $E$ is the maximal $L$-block $\theta^n$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 4 (`integers-2025-A25-thm-4`; arXiv:2308.12872v1, Section 2.2, quoting Chang 2021). -/
public theorem isZeckendorfCollection_periodic (L : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) :
    IsZeckendorfCollection (periodicZeckendorfCollection L) ∧
      ∀ m, 1 ≤ m → IsImmediatePredecessor (periodicZeckendorfCollection L)
        (Finsupp.single m 1) (periodicTheta L m) := by
  have hlen : 0 < L.length := by omega
  exact ⟨⟨⟨[], by simp⟩, basis_mem hlen he, fun y _ => finite_below L y,
    fun _ hx _ => carry_of_successor hlen he hx⟩, fun m _ => theta_pred hlen he m⟩

end MetaMathlibExt
