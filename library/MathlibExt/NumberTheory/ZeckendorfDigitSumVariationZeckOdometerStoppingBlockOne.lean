/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfOdometer
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Stopping condition for a block of size one

The theorem `zeckOdometer_stopping_block_one` shows the following. Let `x` be a
Zeckendorf-adic integer with zeros at the indices `ℓ, …, ℓ + 5`, where `ℓ ≥ 2`, and let `r`
have Zeckendorf digits `r_{ℓ+1} = r_{ℓ+5} = 0` and `r_{ℓ+3} = 1`. Write `r̃` for the part of `r`
of index at most `ℓ`. Then adding `r̃ + F_{ℓ+3}` or `r̃` to `x` leaves the digits of index at least
`ℓ + 4` unchanged. Adding `r`, `r̃ + F_{ℓ+3}` or `r̃` gives the same digits of index `2` to
`ℓ + 2`.

Each digit of a finite iterate of the odometer depends only on a finite prefix of the input.
Applying `zeckOdometer_iterate_eq_of_two_zeros` to a truncation of `x` therefore reduces the
statement to addition of natural numbers: `T^a(x)` agrees with the Zeckendorf digits of `v + a`
on the relevant window, where `v` is the value of a long enough prefix of `x`. The Zeckendorf
representations of `v + r̃` and `v + r̃ + F_{ℓ+3}` are then written down explicitly. The
remaining summand of `r`, of index at least `ℓ + 6`, is handled by
`zeckOdometer_iterate_low_digits` applied at `ℓ + 4`.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Corollary 12.
-/

namespace MetaMathlibExt

namespace ZeckOdometerStoppingBlockOne

open Nat (fib zeckendorf)

-- A finite window of iterates of `T` on `x` is the Zeckendorf digit sequence of `V + a`.
private theorem exists_nat_model {x : ℕ → Bool} (hx : x ∈ zeckAdic) (B : ℕ) :
    ∃ V : ℕ, ∀ a k, k + a ≤ B → zeckOdometer^[a] x k = zeckAdicOfNat (V + a) k := by
  have hlocal {x y : ℕ → Bool} (r k : ℕ)
      (h : ∀ i ≤ k + r, x i = y i) : zeckOdometer^[r] x k = zeckOdometer^[r] y k := by
    induction r generalizing x y with
    | zero => exact h k (by omega)
    | succ r ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      apply ih
      intro j hj
      apply Bool.eq_iff_iff.mpr
      rw [zeckOdometer_apply_eq_true_iff, zeckOdometer_apply_eq_true_iff]
      have hs (i : ℕ) (hi : i ≤ j) :
          (2 ≤ i ∧ x i = false ∧ x (i + 1) = false) ↔
            (2 ≤ i ∧ y i = false ∧ y (i + 1) = false) := by
        rw [h i (by omega), h (i + 1) (by omega)]
      rw [hs j le_rfl, h j (by omega)]
      constructor
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, i, hi, h₂⟩)
        · exact Or.inl ⟨h₁, fun i hi => (hs i hi.le).not.mp (h₂ i hi)⟩
        · exact Or.inr ⟨h₁, i, hi, (hs i hi.le).mp h₂⟩
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, i, hi, h₂⟩)
        · exact Or.inl ⟨h₁, fun i hi => (hs i hi.le).not.mpr (h₂ i hi)⟩
        · exact Or.inr ⟨h₁, i, hi, (hs i hi.le).mpr h₂⟩
  let y : ℕ → Bool := fun i => x i && decide (i ≤ B)
  have hy : y ∈ zeckAdic := by
    obtain ⟨h0, h1, h⟩ := hx
    refine ⟨by simp [y, h0], by simp [y, h1], fun k => ?_⟩
    rcases h k with h' | h' <;> simp [y, h']
  refine ⟨∑ i ∈ Finset.Icc 2 (B + 3), if y i then fib i else 0, fun a k hk => ?_⟩
  have hfib : a < fib (B + 2 + 1) := by
    have := Nat.le_fib_add_one (B + 2 + 1)
    omega
  rw [hlocal a k (y := y) (fun i hi => by simp [y]; omega),
    zeckOdometer_iterate_eq_of_two_zeros hy (ℓ := B + 2) (by omega) hfib
      (by simp only [y, decide_eq_false (by omega : ¬B + 2 + 2 ≤ B), Bool.and_false])
      (by simp only [y, decide_eq_false (by omega : ¬B + 2 + 3 ≤ B), Bool.and_false]) k,
      ite_eq_left (by omega)]

-- The statement for the digit sequences of natural numbers.
private theorem nat_version {V ℓ r : ℕ} (hℓ : 2 ≤ ℓ)
    (hV : ∀ i, ℓ ≤ i → i ≤ ℓ + 5 → i ∉ zeckendorf V)
    (hr1 : ℓ + 1 ∉ zeckendorf r) (hr5 : ℓ + 5 ∉ zeckendorf r)
    (hr3 : ℓ + 3 ∈ zeckendorf r) (k : ℕ) :
    let rt := (((zeckendorf r).filter (· ≤ ℓ)).map fib).sum
    (ℓ + 4 ≤ k → zeckAdicOfNat (V + (rt + fib (ℓ + 3))) k = zeckAdicOfNat (V + rt) k ∧
        zeckAdicOfNat (V + rt) k = zeckAdicOfNat V k) ∧
      (2 ≤ k → k ≤ ℓ + 2 →
        zeckAdicOfNat (V + r) k = zeckAdicOfNat (V + (rt + fib (ℓ + 3))) k ∧
        zeckAdicOfNat (V + (rt + fib (ℓ + 3))) k = zeckAdicOfNat (V + rt) k) := by
  intro rt
  let : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun _ _ _ h₁ h₂ => by omega⟩
  have hVr := Nat.isZeckendorfRep_zeckendorf V
  have hrr := Nat.isZeckendorfRep_zeckendorf r
  -- Split `V` at `ℓ`.
  let H := (zeckendorf V).filter (fun i => !decide (i < ℓ))
  let L := (zeckendorf V).filter (fun i => decide (i < ℓ))
  have hH : H.IsZeckendorfRep :=
    hVr.sublist ((List.filter_sublist (l := zeckendorf V)).append_right [0])
  have hL : L.IsZeckendorfRep :=
    hVr.sublist ((List.filter_sublist (l := zeckendorf V)).append_right [0])
  have memH (i : ℕ) : i ∈ H ↔ i ∈ zeckendorf V ∧ ℓ ≤ i := by simp [H]
  have memL (i : ℕ) : i ∈ L ↔ i ∈ zeckendorf V ∧ i < ℓ := by simp [L]
  have hHb (i : ℕ) (hi : i ∈ H) : ℓ + 6 ≤ i := by
    obtain ⟨hi, hl⟩ := (memH i).mp hi
    by_contra! h
    exact hV i hl (by omega) hi
  have hVsplit : (H.map fib).sum + (L.map fib).sum = V := by
    rw [Nat.add_comm, ← Nat.sum_zeckendorf_fib V]
    exact List.sum_map_filter_add_sum_map_filter_not _ _ _
  have hLlt : (L.map fib).sum < fib ℓ := hL.sum_fib_lt fun i hi => by
    rcases List.mem_append.mp (List.mem_of_mem_head? hi) with hi | hi
    · exact ((memL i).mp hi).2
    · simp only [List.mem_singleton] at hi
      omega
  have hrtlt : rt < fib (ℓ + 1) := by
    have hrt : ((zeckendorf r).filter (· ≤ ℓ)).IsZeckendorfRep :=
      hrr.sublist ((List.filter_sublist (l := zeckendorf r)).append_right [0])
    apply hrt.sum_fib_lt
    intro i hi
    rcases List.mem_append.mp (List.mem_of_mem_head? hi) with hi | hi
    · have : i ≤ ℓ := by simpa using (List.mem_filter.mp hi).2
      omega
    · simp only [List.mem_singleton] at hi
      omega
  -- The low part of `V + rt`.
  let M := zeckendorf ((L.map fib).sum + rt)
  have hM : M.IsZeckendorfRep := Nat.isZeckendorfRep_zeckendorf _
  have hMb (i : ℕ) (hi : i ∈ M) : i < ℓ + 2 := by
    have hsum : (L.map fib).sum + rt < fib (ℓ + 2) := by
      rw [Nat.fib_add_two]
      omega
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := fib) hi)
    rw [Nat.sum_zeckendorf_fib] at hle
    by_contra! h
    exact (hsum.trans_le ((Nat.fib_mono h).trans hle)).false
  have hMsum : (M.map fib).sum = (L.map fib).sum + rt := Nat.sum_zeckendorf_fib _
  have hHM : (H ++ M).IsZeckendorfRep := by
    change List.IsChain _ ((H ++ M) ++ [0])
    rw [List.append_assoc]
    apply List.isChain_iff_pairwise.mpr
    have hHp := List.isChain_iff_pairwise.mp hH
    have hMp := List.isChain_iff_pairwise.mp hM
    refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hHp).1, hMp,
      fun a ha b hb => ?_⟩
    have := hHb a ha
    rcases List.mem_append.mp hb with hb | hb
    · have := hMb b hb
      omega
    · simp only [List.mem_singleton] at hb
      omega
  have hHFM : (H ++ (ℓ + 3) :: M).IsZeckendorfRep := by
    change List.IsChain _ ((H ++ (ℓ + 3) :: M) ++ [0])
    rw [List.append_assoc, List.cons_append]
    apply List.isChain_iff_pairwise.mpr
    have hHp := List.isChain_iff_pairwise.mp hH
    have hMp := List.isChain_iff_pairwise.mp hM
    refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hHp).1,
      List.pairwise_cons.mpr ⟨fun b hb => ?_, hMp⟩, fun a ha b hb => ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · have := hMb b hb
        omega
      · simp only [List.mem_singleton] at hb
        omega
    · have := hHb a ha
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · rcases List.mem_append.mp hb with hb | hb
        · have := hMb b hb
          omega
        · simp only [List.mem_singleton] at hb
          omega
  have e1 : V + rt = ((H ++ M).map fib).sum := by
    simp only [List.map_append, List.sum_append, hMsum]
    omega
  have e2 : V + (rt + fib (ℓ + 3)) = ((H ++ (ℓ + 3) :: M).map fib).sum := by
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hMsum]
    omega
  have dV : zeckAdicOfNat V k = decide (k ∈ zeckendorf V) := rfl
  -- The high part of `r`.
  let R := (zeckendorf r).filter (fun i => decide (ℓ + 6 ≤ i))
  have hR : R.IsZeckendorfRep :=
    hrr.sublist ((List.filter_sublist (l := zeckendorf r)).append_right [0])
  have hRb (i : ℕ) (hi : i ∈ R) : ℓ + 6 ≤ i := by simpa using (List.mem_filter.mp hi).2
  have hrval : (R.map fib).sum + rt + fib (ℓ + 3) = r := by
    have hp := (List.pairwise_append.mp (List.isChain_iff_pairwise.mp hrr)).1
    have hnd : (zeckendorf r).Nodup := hp.imp fun {a b} h => by omega
    have hap {i : ℕ} (hi : i ∈ zeckendorf r) : i + 1 ∉ zeckendorf r := by
      have hne := List.Pairwise.forall_of_forall_of_flip (R := fun a b : ℕ => a + 1 ≠ b)
        (fun a _ => by omega) (hp.imp fun {a b} h => by omega)
        (hp.imp fun {a b} h => by change b + 1 ≠ a; omega)
      exact fun hj => hne hi hj rfl
    let G := (zeckendorf r).filter (fun i => !decide (i ≤ ℓ))
    have h₁ := List.sum_map_filter_add_sum_map_filter_not (fun i => i ≤ ℓ) fib (zeckendorf r)
    have h₂ := List.sum_map_filter_add_sum_map_filter_not (fun i => ℓ + 6 ≤ i) fib G
    simp only [decide_not] at h₁ h₂
    have hGR : G.filter (fun i => decide (ℓ + 6 ≤ i)) = R := by
      simp only [G, R, List.filter_filter]
      apply List.filter_congr
      intro i _
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        not_le]
      omega
    have hGF : G.filter (fun i => !decide (ℓ + 6 ≤ i)) = [ℓ + 3] := by
      have : G.filter (fun i => !decide (ℓ + 6 ≤ i)) = (zeckendorf r).filter (· == ℓ + 3) := by
        simp only [G, List.filter_filter]
        apply List.filter_congr
        intro i hi
        have h2 : ℓ + 2 ∉ zeckendorf r := fun h => hap h hr3
        have h4 : ℓ + 4 ∉ zeckendorf r := hap hr3
        have : i ≠ ℓ + 1 ∧ i ≠ ℓ + 2 ∧ i ≠ ℓ + 4 ∧ i ≠ ℓ + 5 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
          not_le]
        omega
      rw [this, List.filter_beq, List.count_eq_one_of_mem hnd hr3, List.replicate_one]
    rw [hGR] at h₂
    rw [hGF] at h₂
    rw [Nat.sum_zeckendorf_fib] at h₁
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h₂
    change rt + (G.map fib).sum = r at h₁
    omega
  refine ⟨fun hk => ?_, fun hk2 hk => ⟨?_, ?_⟩⟩
  · have hkM : k ∉ M := fun h => by have := hMb k h; omega
    have hkV : k ∈ zeckendorf V ↔ k ∈ H := by
      rw [memH]
      exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
    rw [e1, e2, zeckAdicOfNat, zeckAdicOfNat, Nat.zeckendorf_sum_fib hHM,
      Nat.zeckendorf_sum_fib hHFM, dV]
    simp [hkM, hkV, show k ≠ ℓ + 3 by omega]
  · -- The high part of `r` does not reach the low digits.
    have hadic : zeckAdicOfNat (V + (rt + fib (ℓ + 3))) ∈ zeckAdic := by
      apply mem_zeckAdic_iff.mpr
      have hz := Nat.isZeckendorfRep_zeckendorf (V + (rt + fib (ℓ + 3)))
      have hp := List.isChain_iff_pairwise.mp hz
      have hb := (List.pairwise_append.mp hp).2.2
      simp only [List.mem_singleton, forall_eq, zero_add] at hb
      refine ⟨?_, ?_, fun i _ hi => ?_⟩
      · simp only [zeckAdicOfNat, decide_eq_false_iff_not]
        intro hi
        have := hb 0 hi
        omega
      · simp only [zeckAdicOfNat, decide_eq_false_iff_not]
        intro hi
        have := hb 1 hi
        omega
      · simp only [zeckAdicOfNat, decide_eq_true_eq] at hi
        simp only [zeckAdicOfNat, decide_eq_false_iff_not]
        have hp := (List.pairwise_append.mp hp).1
        have hne := List.Pairwise.forall_of_forall_of_flip (R := fun a b : ℕ => a + 1 ≠ b)
          (fun a _ => by omega) (hp.imp fun {a b} h => by omega)
          (hp.imp fun {a b} h => by change b + 1 ≠ a; omega)
        exact fun hj => hne hi hj rfl
    have hw := zeckOdometer_iterate_low_digits hadic
      (ℓ := ℓ + 4) (r := (R.map fib).sum) (by omega)
      (by rw [e2, zeckAdicOfNat, Nat.zeckendorf_sum_fib hHFM]; simp; grind)
      (by rw [e2, zeckAdicOfNat, Nat.zeckendorf_sum_fib hHFM]; simp; grind)
      (fun j _ hj hm => by
        rw [Nat.zeckendorf_sum_fib hR] at hm
        have := hRb j hm
        omega) k hk2 (by omega)
    rw [zeckOdometer_iterate_zeckAdicOfNat] at hw
    rw [← hw]
    congr 1
    omega
  · have hkH : k ∉ H := fun h => by have := hHb k h; omega
    rw [e1, e2, zeckAdicOfNat, zeckAdicOfNat, Nat.zeckendorf_sum_fib hHM,
      Nat.zeckendorf_sum_fib hHFM]
    simp [hkH, show k ≠ ℓ + 3 by omega]

end ZeckOdometerStoppingBlockOne

open ZeckOdometerStoppingBlockOne in
/-- **Stopping condition for a block of size one.** Write $F_j$ for the Fibonacci numbers
($F_1 = F_2 = 1$). For $r \in \mathbb{N}$ let $Z(r)$ be the set of indices in the Zeckendorf
representation $r = \sum_{j \in Z(r)} F_j$ (all indices $\ge 2$, no two consecutive), and let
$r_j = 1$ if $j \in Z(r)$ and $r_j = 0$ otherwise. Let $\mathbb{X} \subseteq \{0,1\}^{\mathbb{N}}$
be the set of Zeckendorf-adic integers (sequences with $x_0 = x_1 = 0$ and no two consecutive
ones), and write $x + n = T^n(x)$ for the $n$-th iterate of the Zeckendorf odometer $T$. Let
$x \in \mathbb{X}$ and $\ell \ge 2$ with $x_i = 0$ for $\ell \le i \le \ell + 5$, and let $r$
satisfy $r_{\ell+1} = r_{\ell+5} = 0$ and $r_{\ell+3} = 1$. Let
$\tilde r = \sum_{j \in Z(r),\, j \le \ell} F_j$ be the part of $r$ of index at most $\ell$. Then
$(x + \tilde r + F_{\ell+3})_k = (x + \tilde r)_k = x_k$ for every $k \ge \ell + 4$, and
$(x + r)_k = (x + \tilde r + F_{\ell+3})_k = (x + \tilde r)_k$ for every $k$ with
$2 \le k \le \ell + 2$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Corollary 12 (`jis-2024-24.3.2-cor-12`). -/
public theorem zeckOdometer_stopping_block_one {x : ℕ → Bool} (hx : x ∈ zeckAdic)
    {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hx0 : ∀ i, ℓ ≤ i → i ≤ ℓ + 5 → x i = false)
    (hr1 : ℓ + 1 ∉ Nat.zeckendorf r) (hr5 : ℓ + 5 ∉ Nat.zeckendorf r)
    (hr3 : ℓ + 3 ∈ Nat.zeckendorf r) :
    let rt := (((Nat.zeckendorf r).filter (· ≤ ℓ)).map Nat.fib).sum
    (∀ k, ℓ + 4 ≤ k → zeckOdometer^[rt + Nat.fib (ℓ + 3)] x k = zeckOdometer^[rt] x k ∧
        zeckOdometer^[rt] x k = x k) ∧
      ∀ k, 2 ≤ k → k ≤ ℓ + 2 → zeckOdometer^[r] x k = zeckOdometer^[rt + Nat.fib (ℓ + 3)] x k ∧
        zeckOdometer^[rt + Nat.fib (ℓ + 3)] x k = zeckOdometer^[rt] x k := by
  intro rt
  suffices ∀ k, (ℓ + 4 ≤ k → zeckOdometer^[rt + Nat.fib (ℓ + 3)] x k = zeckOdometer^[rt] x k ∧
      zeckOdometer^[rt] x k = x k) ∧
      (2 ≤ k → k ≤ ℓ + 2 → zeckOdometer^[r] x k = zeckOdometer^[rt + Nat.fib (ℓ + 3)] x k ∧
        zeckOdometer^[rt + Nat.fib (ℓ + 3)] x k = zeckOdometer^[rt] x k) from
    ⟨fun k hk => (this k).1 hk, fun k hk2 hk => (this k).2 hk2 hk⟩
  intro k
  obtain ⟨V, hV⟩ := exists_nat_model hx (k + r + rt + Nat.fib (ℓ + 3) + ℓ + 6)
  have hVz (i : ℕ) (h₁ : ℓ ≤ i) (h₂ : i ≤ ℓ + 5) : i ∉ Nat.zeckendorf V := by
    intro hi
    have := hV 0 i (by omega)
    simp [hx0 i h₁ h₂, zeckAdicOfNat, hi] at this
  have h0 : x k = zeckAdicOfNat V k := by simpa using hV 0 k (by omega)
  rw [hV r k (by omega), hV rt k (by omega), hV (rt + Nat.fib (ℓ + 3)) k (by omega), h0]
  exact nat_version hℓ hVz hr1 hr5 hr3 k

end MetaMathlibExt
