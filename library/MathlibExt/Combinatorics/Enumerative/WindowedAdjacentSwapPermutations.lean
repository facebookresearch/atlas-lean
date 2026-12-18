/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.Enumerative.RestrictedCombinations
import Mathlib.Data.Fintype.Perm

/-!
# Counting windowed adjacent-swap permutations

A permutation with displacement at most one is a set of disjoint adjacent swaps. Label a swap
by its larger position. The window condition rules out exactly the pairs of labels separated
by the window length, and every swap contributes one excedance.

* Michael A. Allen, *Connections Between Combinations Without Specified Separations and
  Strongly Restricted Permutations, Compositions, and Bit Strings*, JIS 28 (2025),
  Article 25.3.7, Theorem 8.
-/

open Finset

namespace MetaMathlibExt
namespace windowedAdjacentSwapProof

private def UnitMoves {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∀ i, (π i : ℕ) ≤ i.val + 1 ∧ i.val ≤ (π i : ℕ) + 1

-- The preimage of the lower position must be its neighbor on the right. If it were on
-- the left, the induction hypothesis for that earlier upward move would contradict this move.
private theorem up_is_swap {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : UnitMoves π)
    (i j : Fin (n + 1)) (hij : j.val = i.val + 1) (hup : (π i : ℕ) = j.val) : π j = i := by
  have e : ∀ a : ℕ, ∀ x y : Fin (n + 1), x.val = a → y.val = x.val + 1 →
      (π x : ℕ) = y.val → π y = x := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro x y hx hxy hxy'
      let z := π.symm x
      have hz : π z = x := π.apply_symm_apply x
      have hzv : (π z : ℕ) = x.val := congrArg Fin.val hz
      have hw := hπ z
      have hzx : z.val ≠ x.val := by
        intro h
        have : z = x := Fin.ext h
        have hv : (π x : ℕ) = x.val := by simpa only [this] using hzv
        omega
      by_cases hlt : z.val < a
      · have hstep : x.val = z.val + 1 := by omega
        have hs := ih z.val hlt z x rfl hstep hzv
        have hv : (π x : ℕ) = z.val := congrArg Fin.val hs
        omega
      · have he : z = y := Fin.ext (by omega)
        rwa [he] at hz
  exact e i.val i j rfl hij hup

private theorem symm_unitMoves {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : UnitMoves π) :
    UnitMoves π.symm := by
  intro i
  have h := hπ (π.symm i)
  rw [π.apply_symm_apply i] at h
  exact h.symm

private theorem down_is_swap {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : UnitMoves π)
    (i j : Fin (n + 1)) (hij : j.val = i.val + 1) (hdown : (π j : ℕ) = i.val) : π i = j := by
  have e : π j = i := Fin.ext hdown
  have he : π.symm i = j := π.symm_apply_eq.mpr e.symm
  have h := up_is_swap π.symm (symm_unitMoves π hπ) i j hij (congrArg Fin.val he)
  exact (π.symm_apply_eq.mp h).symm

private def starts {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Finset ℕ :=
  (univ.filter fun i => i < π i).image fun i => i.val + 1

private theorem starts_card {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    (starts π).card = excedanceCount (n + 1) π := by
  unfold starts excedanceCount
  exact card_image_of_injective _ (fun _ _ h => Fin.ext (Nat.succ.inj h))

private theorem starts_bounds {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    {a : ℕ} (ha : a ∈ starts π) : a ∈ Icc 1 n := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  have hlt : i.val < (π i : ℕ) := (mem_filter.mp hi).2
  have hm := (π i).isLt
  exact mem_Icc.mpr ⟨by omega, by omega⟩

private theorem start_after_iff {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : UnitMoves π)
    (i : Fin (n + 1)) : i.val + 1 ∈ starts π ↔ (π i : ℕ) = i.val + 1 := by
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := mem_image.mp h
    have e : j = i := Fin.ext (Nat.succ.inj hj')
    subst j
    have hlt : i.val < (π i : ℕ) := (mem_filter.mp hj).2
    have hm := (hπ i).1
    omega
  · intro h
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, show i.val < (π i : ℕ) by omega⟩, rfl⟩

private theorem start_at_iff {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : UnitMoves π)
    (i : Fin (n + 1)) : i.val ∈ starts π ↔ (π i : ℕ) + 1 = i.val := by
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := mem_image.mp h
    have hlt : j.val < (π j : ℕ) := (mem_filter.mp hj).2
    have hu := (hπ j).1
    have hd := up_is_swap π hπ j i (by omega) (by omega)
    rw [hd]
    exact hj'
  · intro h
    let j := π i
    have hu := down_is_swap π hπ j i (by omega) rfl
    have hj : j.val + 1 ∈ starts π := (start_after_iff π hπ j).mpr (by rw [hu]; exact h.symm)
    change j.val + 1 = i.val at h
    rwa [h] at hj

private theorem starts_no_adjacent {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : UnitMoves π)
    {a : ℕ} (ha : a ∈ starts π) (hb : a + 1 ∈ starts π) : False := by
  have h := mem_Icc.mp (starts_bounds π ha)
  let i : Fin (n + 1) := ⟨a, by omega⟩
  have hup := (start_after_iff π hπ i).mp hb
  have hdown := (start_at_iff π hπ i).mp ha
  omega

private def InBounds (n : ℕ) (s : Finset ℕ) : Prop := ∀ a ∈ s, a ∈ Icc 1 n

private def NoAdjacent (s : Finset ℕ) : Prop := ∀ a ∈ s, a + 1 ∉ s

-- `a ∈ s` indexes the swap across positions `a-1` and `a`.
private def swapValue {n : ℕ} (s : Finset ℕ) (hs : InBounds n s) (i : Fin (n + 1)) :
    Fin (n + 1) :=
  if hi : i.val + 1 ∈ s then
    ⟨i.val + 1, Nat.lt_succ_of_le (mem_Icc.mp (hs _ hi)).2⟩
  else if i.val ∈ s then ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  else i

private theorem swap_up {n : ℕ} {s : Finset ℕ} (hs : InBounds n s) (i : Fin (n + 1))
    (hi : i.val + 1 ∈ s) : (swapValue s hs i).val = i.val + 1 := by
  simp only [swapValue, dite_eq_left hi]

private theorem swap_down {n : ℕ} {s : Finset ℕ} (hs : InBounds n s) (i : Fin (n + 1))
    (hu : i.val + 1 ∉ s) (hi : i.val ∈ s) : (swapValue s hs i).val = i.val - 1 := by
  simp only [swapValue, dite_eq_right hu, ite_eq_left hi]

private theorem swap_fixed {n : ℕ} {s : Finset ℕ} (hs : InBounds n s) (i : Fin (n + 1))
    (hu : i.val + 1 ∉ s) (hi : i.val ∉ s) : swapValue s hs i = i := by
  simp only [swapValue, dite_eq_right hu, ite_eq_right hi]

private theorem swap_involution {n : ℕ} {s : Finset ℕ} (hs : InBounds n s) (ha : NoAdjacent s) :
    Function.Involutive (swapValue s hs) := by
  intro i
  let j := swapValue s hs i
  change swapValue s hs j = i
  by_cases hu : i.val + 1 ∈ s
  · have hj : j.val = i.val + 1 := swap_up hs i hu
    have hjs : j.val ∈ s := by rwa [hj]
    have hno : j.val + 1 ∉ s := ha j.val hjs
    apply Fin.ext
    rw [swap_down hs j hno hjs, hj, Nat.add_sub_cancel]
  · by_cases hi : i.val ∈ s
    · have hj : j.val = i.val - 1 := swap_down hs i hu hi
      have hpos := (mem_Icc.mp (hs _ hi)).1
      have hstep : j.val + 1 = i.val := by omega
      have hjs : j.val + 1 ∈ s := by rwa [hstep]
      exact Fin.ext ((swap_up hs j hjs).trans hstep)
    · have hj : j = i := swap_fixed hs i hu hi
      rw [hj, swap_fixed hs i hu hi]

private def swapEquiv {n : ℕ} {s : Finset ℕ} (hs : InBounds n s) (ha : NoAdjacent s) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := swapValue s hs
  invFun := swapValue s hs
  left_inv := swap_involution hs ha
  right_inv := swap_involution hs ha

private theorem swapEquiv_unitMoves {n : ℕ} {s : Finset ℕ} (hs : InBounds n s)
    (ha : NoAdjacent s) : UnitMoves (swapEquiv hs ha) := by
  intro i
  change (swapValue s hs i).val ≤ i.val + 1 ∧ i.val ≤ (swapValue s hs i).val + 1
  by_cases hu : i.val + 1 ∈ s
  · rw [swap_up hs i hu]
    omega
  · by_cases hi : i.val ∈ s
    · rw [swap_down hs i hu hi]
      omega
    · rw [swap_fixed hs i hu hi]
      omega

private theorem starts_swapEquiv {n : ℕ} {s : Finset ℕ} (hs : InBounds n s) (ha : NoAdjacent s) :
    starts (swapEquiv hs ha) = s := by
  ext a
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have ht : i.val < (swapEquiv hs ha i : ℕ) := (mem_filter.mp hi).2
    change i.val < (swapValue s hs i).val at ht
    by_contra hnot
    by_cases hprev : i.val ∈ s
    · rw [swap_down hs i hnot hprev] at ht
      omega
    · rw [swap_fixed hs i hnot hprev] at ht
      omega
  · intro h
    have hb := mem_Icc.mp (hs a h)
    let i : Fin (n + 1) := ⟨a - 1, by omega⟩
    have hi : i.val + 1 = a := by dsimp [i]; omega
    have himem : i.val + 1 ∈ s := by rwa [hi]
    have hup : (swapEquiv hs ha i : ℕ) = i.val + 1 := swap_up hs i himem
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, show i.val < (swapEquiv hs ha i : ℕ) by
      omega⟩, hi⟩

private theorem swapEquiv_starts {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : UnitMoves π) :
    swapEquiv (fun _ ha => starts_bounds π ha)
      (fun _ ha hb => starts_no_adjacent π hπ ha hb) = π := by
  apply Equiv.ext
  intro i
  let hb : InBounds n (starts π) := fun _ ha => starts_bounds π ha
  apply Fin.ext
  change (swapValue (starts π) hb i).val = (π i : ℕ)
  by_cases hu : i.val + 1 ∈ starts π
  · exact (swap_up hb i hu).trans ((start_after_iff π hπ i).mp hu).symm
  · by_cases hd : i.val ∈ starts π
    · have hv := swap_down hb i hu hd
      have h := (start_at_iff π hπ i).mp hd
      omega
    · have hv := congrArg Fin.val (swap_fixed hb i hu hd)
      have hu' : (π i : ℕ) ≠ i.val + 1 := fun h => hu ((start_after_iff π hπ i).mpr h)
      have hd' : (π i : ℕ) + 1 ≠ i.val := fun h => hd ((start_at_iff π hπ i).mpr h)
      have h := hπ i
      omega

private def WindowOK {n : ℕ} (q : ℕ) (π : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∀ a < n + 2 - q, ∀ i j : Fin (n + 1), a ≤ i.val → i.val < a + q →
    a ≤ j.val → j.val < a + q → (π i : ℕ) ≤ (π j : ℕ) + q

private def NoGap (q : ℕ) (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → b - a ≠ q

-- A window can widen by more than one only when both end positions move outward.
private theorem window_iff_noGap {n : ℕ} (q : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (hπ : UnitMoves π) : WindowOK q π ↔ NoGap q (starts π) := by
  constructor
  · intro hw a ha b hb hab hq
    have ha' := mem_Icc.mp (starts_bounds π ha)
    have hb' := mem_Icc.mp (starts_bounds π hb)
    let i : Fin (n + 1) := ⟨b - 1, by omega⟩
    let j : Fin (n + 1) := ⟨a, by omega⟩
    have hi : i.val = b - 1 := rfl
    have hj : j.val = a := rfl
    have hib : i.val + 1 ∈ starts π := by simpa only [hi, Nat.sub_add_cancel hb'.1] using hb
    have hja : j.val ∈ starts π := ha
    have hright := (start_after_iff π hπ i).mp hib
    have hleft := (start_at_iff π hπ j).mp hja
    have hbound := hw a (by omega) i j (by omega) (by omega) (by omega) (by omega)
    omega
  · intro hg a _ i j hai hia haj hja
    by_contra! h
    have hi := (hπ i).1
    have hj := (hπ j).2
    have hright : (π i : ℕ) = i.val + 1 := by omega
    have hleft : (π j : ℕ) + 1 = j.val := by omega
    have hib := (start_after_iff π hπ i).mpr hright
    have hja := (start_at_iff π hπ j).mpr hleft
    exact hg j.val hja (i.val + 1) hib (by omega) (by omega)

private theorem mem_combinations_iff {q n k : ℕ} {s : Finset ℕ} :
    s ∈ restrictedCombinations {1, q} n k ↔
      InBounds n s ∧ NoAdjacent s ∧ NoGap q s ∧ s.card = k := by
  rw [restrictedCombinations, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hbound, hcard⟩, hsep⟩
    refine ⟨hbound, ?_, ?_, hcard⟩
    · intro a ha hb
      apply hsep a ha (a + 1) hb (by omega)
      rw [show a + 1 - a = 1 by omega]
      exact mem_insert_self _ _
    · intro a ha b hb hab he
      apply hsep a ha b hb hab
      rw [he]
      exact mem_insert_of_mem (mem_singleton_self _)
  · rintro ⟨hbound, hadj, hgap, hcard⟩
    refine ⟨⟨hbound, hcard⟩, ?_⟩
    intro a ha b hb hab he
    rcases mem_insert.mp he with h | h
    · have hb' : a + 1 ∈ s := by rwa [show a + 1 = b by omega]
      exact hadj a ha hb'
    · exact hgap a ha b hb hab (mem_singleton.mp h)

private def PermClass (q n k : ℕ) :=
  {π : Equiv.Perm (Fin (n + 1)) // UnitMoves π ∧ WindowOK q π ∧ excedanceCount (n + 1) π = k}

private def encode (q n k : ℕ) (s : ↥(restrictedCombinations {1, q} n k)) : PermClass q n k := by
  have hs := mem_combinations_iff.mp s.property
  let π := swapEquiv hs.1 hs.2.1
  have hm : UnitMoves π := swapEquiv_unitMoves hs.1 hs.2.1
  have he : starts π = s.val := starts_swapEquiv hs.1 hs.2.1
  refine ⟨π, hm, (window_iff_noGap q π hm).mpr ?_, ?_⟩
  · rw [he]
    exact hs.2.2.1
  · rw [← starts_card, he]
    exact hs.2.2.2

private def decode (q n k : ℕ) (π : PermClass q n k) : ↥(restrictedCombinations {1, q} n k) := by
  rcases π with ⟨π, hup, hwindow, hc⟩
  refine ⟨starts π, mem_combinations_iff.mpr ⟨fun _ h => starts_bounds π h, ?_, ?_, ?_⟩⟩
  · exact fun _ h ha => starts_no_adjacent π hup h ha
  · exact (window_iff_noGap q π hup).mp hwindow
  · exact (starts_card π).trans hc

private def swapCountEquiv (q n k : ℕ) :
    ↥(restrictedCombinations {1, q} n k) ≃ PermClass q n k where
  toFun := encode q n k
  invFun := decode q n k
  left_inv s := by
    have hs := mem_combinations_iff.mp s.property
    exact Subtype.ext (starts_swapEquiv hs.1 hs.2.1)
  right_inv π := Subtype.ext (swapEquiv_starts π.val π.property.1)

end windowedAdjacentSwapProof

open windowedAdjacentSwapProof in
/-- **Forbidden differences 1 and q and windowed adjacent-swap permutations.** For all natural
numbers $q$, $n$ and $k$, the number of $k$-subsets of $\{1, \dots, n\}$ in which no two
distinct elements differ by $1$ or by $q$ equals the number of permutations $\pi$ of
$\{0, 1, \dots, n\}$ such that $|\pi(i) - i| \le 1$ for every $i$; for every $i_0 \ge 0$ with
$i_0 + q \le n + 1$, all $i, j$ with $i_0 \le i, j < i_0 + q$ satisfy
$\pi(i) \le \pi(j) + q$ (every window of $q$ consecutive values has maximum minus minimum
at most $q$); and $\pi$ has exactly $k$ excedances (points $i$ with $\pi(i) > i$).

The paper takes $q \ge 2$; for $q \le 1$ the statement reduces to the case $Q = \{1\}$. The
condition $|\pi(i) - i| \le 1$ cannot be dropped: for $q = n = 2$ all $6$ permutations of
$\{0, 1, 2\}$ satisfy the window condition, while only $3$ subsets of $\{1, 2\}$ have no two
elements differing by $1$ or $2$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Theorem 8. -/
public theorem restrictedCombinationCount_one_q_eq_card_windowedAdjacentSwapPerms
    (q n k : ℕ) :
    restrictedCombinationCount {1, q} n k =
      Nat.card {π : Equiv.Perm (Fin (n + 1)) //
        (∀ i : Fin (n + 1), (π i : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ π i + 1) ∧
        (∀ i₀ < n + 2 - q, ∀ i j : Fin (n + 1), i₀ ≤ (i : ℕ) → (i : ℕ) < i₀ + q →
          i₀ ≤ (j : ℕ) → (j : ℕ) < i₀ + q → (π i : ℕ) ≤ π j + q) ∧
        excedanceCount (n + 1) π = k} := by
  change (restrictedCombinations {1, q} n k).card = Nat.card (PermClass q n k)
  calc
    _ = Nat.card ↥(restrictedCombinations {1, q} n k) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := Nat.card_congr (swapCountEquiv q n k)

end MetaMathlibExt
