/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Additive.WeightedDavenport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted Davenport constant for weights prime to a divisor of the modulus

For a positive modulus `n` and a prime `p ∣ n`, the weights in `[1, n - 1]` not divisible by `p`
give weighted Davenport constant `vₚ(n) + 1` in `ZMod n`. The upper bound uses a singleton
whose representative is divisible by the full power of `p`, or a pair with equal valuations.
For the lower bound, in a sequence of successive powers of `p` the least exponent in any
nonempty support prevents its weighted sum from vanishing.

## References

* Xingwu Xia, *Two Generalized Constants Related to Zero-Sum Problems for Two Special Sets*,
  INTEGERS 7 (2007), Article A52, pp. 1–5, Theorem 1 and its proof of the Davenport value (p. 3).
  https://math.colgate.edu/~integers/h52/h52.pdf
* Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum Constants*,
  INTEGERS 26 (2026), Article A89, pp. 1–14, Theorem 2 (p. 3), restating Xia's Davenport formula.
  The condition `p ∣ n` makes the weight restriction well-defined on residue classes.
  https://math.colgate.edu/~integers/aa89/aa89.pdf
-/

namespace MetaMathlibExt

private theorem isWeightedZeroSumFree_powers {A : Finset ℕ} {n p k : ℕ} (hp : p.Prime)
    (hk : p ^ k ∣ n) (hA : ∀ a ∈ A, ¬ p ∣ a) :
    IsWeightedZeroSumFree A (List.ofFn fun i : Fin k => ((p ^ (i : ℕ) : ℕ) : ZMod n)) := by
  classical
  let s := List.ofFn fun i : Fin k => ((p ^ (i : ℕ) : ℕ) : ZMod n)
  change IsWeightedZeroSumFree A s
  intro I hI a ha hz
  let i := I.min' hI
  have hi : i ∈ I := I.min'_mem hI
  have hik : (i : ℕ) + 1 ≤ k := by
    simpa [s, Nat.succ_le_iff] using i.isLt
  let b (j : Fin s.length) := a j * p ^ ((j : ℕ) - (i : ℕ))
  have hfactor : ∑ j ∈ I, a j * p ^ (j : ℕ) = p ^ (i : ℕ) * ∑ j ∈ I, b j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : (i : ℕ) ≤ j := I.min'_le j hj
    dsimp [b]
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hij]
  have hdiv : n ∣ ∑ j ∈ I, a j * p ^ (j : ℕ) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sum, Nat.cast_mul, ← nsmul_eq_mul, s, List.get_eq_getElem,
      List.getElem_ofFn] using hz
  have hpSum : p ∣ ∑ j ∈ I, b j := by
    have hd := (pow_dvd_pow p hik).trans (hk.trans hdiv)
    rw [hfactor, pow_succ] at hd
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hd
  have hpErase : p ∣ ∑ j ∈ I.erase i, b j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hij : (i : ℕ) < j := lt_of_le_of_ne (I.min'_le j (Finset.mem_of_mem_erase hj))
      (fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h.symm))
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hd : p ∣ (∑ j ∈ I.erase i, b j) + b i := by
    rwa [Finset.sum_erase_add I b hi]
  exact hA _ (ha i hi) (by simpa [b] using (Nat.dvd_add_iff_right hpErase).mpr hd)

private theorem not_isWeightedZeroSumFree_of_length {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hpn : p ∣ n) (s : List (ZMod n)) (hs : s.length = multiplicity p n + 1) :
    ¬ IsWeightedZeroSumFree ((Finset.Icc 1 (n - 1)).filter (fun a => ¬ p ∣ a)) s := by
  classical
  intro hfree
  let k := multiplicity p n
  let m := n.divMaxPow p
  have hn := NeZero.ne n
  have memWeight {a : ℕ} (hlt : a < n) (ha : ¬ p ∣ a) :
      a ∈ (Finset.Icc 1 (n - 1)).filter (fun a => ¬ p ∣ a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (fun h => ha (h ▸ dvd_zero p)), by omega⟩, ha⟩
  by_cases hlarge : ∃ i : Fin s.length, p ^ k ∣ (s.get i).val
  · obtain ⟨i, q, hq⟩ := hlarge
    have hfac : p ^ k * m = n := Nat.pow_multiplicity_mul_divMaxPow p n
    have hpm : ¬ p ∣ m := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hm : m < n := by
      apply lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨p ^ k, by
        rw [Nat.mul_comm]; exact hfac.symm⟩)
      intro h
      exact hpm (h.symm ▸ hpn)
    refine hfree {i} (by simp) (fun _ => m) (fun _ _ => memWeight hm hpm) ?_
    rw [Finset.sum_singleton, nsmul_eq_mul, ← ZMod.natCast_zmod_val (s.get i), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
    exact ⟨q, by rw [hq, ← hfac]; ac_rfl⟩
  · let v (i : Fin s.length) := multiplicity p (s.get i).val
    let u (i : Fin s.length) := (s.get i).val.divMaxPow p
    have hvalNe (i : Fin s.length) : (s.get i).val ≠ 0 := fun h =>
      hlarge ⟨i, h ▸ dvd_zero (p ^ k)⟩
    have hv (i : Fin s.length) : v i < k := by
      rw [← not_le, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one (hvalNe i)]
      exact fun hd => hlarge ⟨i, hd⟩
    let f (i : Fin s.length) : Fin k := ⟨v i, hv i⟩
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [hs, k])
    have hvEq : v i = v j := congrArg Fin.val heq
    have hu (l : Fin s.length) : p ^ v l * u l = (s.get l).val :=
      Nat.pow_multiplicity_mul_divMaxPow p _
    have huLt (l : Fin s.length) : u l < n := by
      calc
        u l ≤ p ^ v l * u l := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
        _ = (s.get l).val := hu l
        _ < n := (s.get l).val_lt
    have hpu (l : Fin s.length) : ¬ p ∣ u l := Nat.not_dvd_divMaxPow hp.one_lt (hvalNe l)
    have hComp : ¬ p ∣ n - u i := fun hd =>
      hpu i ((Nat.dvd_sub_iff_right (huLt i).le hpn).mp hd)
    let a (l : Fin s.length) := if l = i then u j else n - u i
    have hai : a i = u j := ite_eq_left rfl
    have haj : a j = n - u i := ite_eq_right hij.symm
    refine hfree {i, j} (by simp) a ?_ ?_
    · intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · rw [hai]
        exact memWeight (huLt _) (hpu _)
      · rw [haj]
        exact memWeight (Nat.sub_lt (Nat.pos_of_ne_zero hn)
          (Nat.pos_of_ne_zero (fun h => hpu i (h ▸ dvd_zero p)))) hComp
    · have hcast (l : Fin s.length) : s.get l = (p : ZMod n) ^ v l * (u l : ZMod n) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, hu, ZMod.natCast_zmod_val]
      rw [Finset.sum_pair hij, hai, haj, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (huLt i).le,
        ZMod.natCast_self, zero_sub, hcast i, hcast j, ← hvEq]
      ring

/-- **Weighted Davenport constant of $\mathbb{Z}/n\mathbb{Z}$ for the weights prime to $p$.** Let
$n$ be a positive integer, $p$ a prime dividing $n$ and $k = v_p(n)$ the exponent of $p$ in $n$.
For the weight set $A = \{a \in \{1, \dots, n - 1\} : p \nmid a\}$, the $A$-weighted Davenport
constant of $\mathbb{Z}/n\mathbb{Z}$ is $D_A(\mathbb{Z}/n\mathbb{Z}) = k + 1$.

This is Xia's theorem. Without the hypothesis $p \mid n$ the formula fails: for $n = 10$ and
$p = 3$ one has $v_3(10) = 0$ but $D_A(\mathbb{Z}/10\mathbb{Z}) = 2$.

Source: Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum
Constants*, INTEGERS 26 (2026), Article A89, Theorem 2 (`integers-2026-A89-thm-2`). -/
public theorem weightedDavenport_zmod_not_dvd_prime (n p : ℕ) (hp : p.Prime)
    (hpn : p ∣ n) (hn : 0 < n) :
    weightedDavenport ((Finset.Icc 1 (n - 1)).filter (fun a => ¬ p ∣ a)) (ZMod n) =
      ((padicValNat p n + 1 : ℕ) : ℕ∞) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Nat.padicValNat_def]
  apply le_antisymm
  · exact weightedDavenport_le (not_isWeightedZeroSumFree_of_length hp hpn)
  · have hk : p ^ multiplicity p n ∣ n :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn.ne').mpr le_rfl
    have hfree := isWeightedZeroSumFree_powers hp hk (A := (Finset.Icc 1 (n - 1)).filter
      (fun a => ¬ p ∣ a)) (fun _ ha => (Finset.mem_filter.mp ha).2)
    have hlt := lt_weightedDavenport hfree
    rw [List.length_ofFn] at hlt
    simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt

end MetaMathlibExt
