/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HardyLittlewoodPrimeTuple
public import MathlibExt.NumberTheory.PrimeClusters.PrimeClusterDetection
import Mathlib.Tactic

/-!
# Prime translates of admissible sets

Subtract the least shift, and extend the prescribed class one prime at a time.
After detecting a translate of the nonnegative shifts, undo the translation to
obtain the original integer shifts in the prescribed class.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset

open MetaMathlibExt

private lemma extend_class {q k : ℕ} (hq : 0 < q) (a : ZMod q) (h : Fin k → ℕ)
    (hu : ∀ i, IsUnit (a + (h i : ZMod q)))
    (hm : ∀ p : ℕ, p.Prime → ∃ v : ZMod p, ∀ i, v + (h i : ZMod p) ≠ 0)
    (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    ∃ W : ℕ, 0 < W ∧ (∀ p ∈ T, p ∣ W) ∧ ∃ b : ZMod W,
      (∀ x : ℕ, b = (x : ZMod W) → a = (x : ZMod q)) ∧ ∀ i, IsUnit (b + (h i : ZMod W)) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨q,hq,by simp,a,fun _ he ↦ he,hu⟩
  | @insert p T _ ih =>
    obtain ⟨W,hW,hd,b,hb,hb'⟩ := ih (fun t ht ↦ hT t (mem_insert_of_mem ht))
    by_cases hp : p ∣ W
    · exact ⟨W,hW,(forall_mem_insert _ _ _).mpr ⟨hp,hd⟩,b,hb,hb'⟩
    have hpr := hT p (mem_insert_self ..)
    have : Fact p.Prime := ⟨hpr⟩
    obtain ⟨v,hv⟩ := hm p hpr
    let E := ZMod.chineseRemainder (hpr.coprime_iff_not_dvd.mpr hp).symm
    refine ⟨W * p,Nat.mul_pos hW hpr.pos,(forall_mem_insert _ _ _).mpr ⟨dvd_mul_left ..,
      fun t ht ↦ dvd_mul_of_dvd_left (hd t ht) p⟩,E.symm (b,v),?_,?_⟩
    · intro x hx
      rw [RingEquiv.symm_apply_eq, map_natCast] at hx
      exact hb x (congrArg Prod.fst hx)
    intro i
    rw [← isUnit_map_iff E, map_add, map_natCast, RingEquiv.apply_symm_apply, Prod.isUnit_iff]
    exact ⟨hb' i,isUnit_iff_ne_zero.mpr (hv i)⟩

/-- For every `m ≥ 2` there is a `k` such that for every admissible finite set `H` of at
least `k` integers, every `q > 0` and every class `a` modulo `q` with `a + t` a unit for
all `t ∈ H`, infinitely many integers `n` in that class have `n + t` a positive prime for
at least `m` elements `t ∈ H`. -/
public theorem maynard_tao_admissible_tuples_mod (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, ∀ H : Finset ℤ, IsAdmissibleFinset H → k ≤ H.card →
      ∀ q : ℕ, 0 < q → ∀ a : ZMod q, (∀ t ∈ H, IsUnit (a + (t : ZMod q))) →
        {n : ℤ | (n : ZMod q) = a ∧
          m ≤ (H.filter (fun t ↦ (n + t).toNat.Prime)).card}.Infinite := by
  obtain ⟨k,D,hk,hD⟩ := prime_shifts_presieved (m - 1)
  refine ⟨k,fun H hH hcard q hq a ha ↦ ?_⟩
  -- Select k distinct entries, shifting by the minimum of H.
  let t : Fin k → ℤ := fun i ↦ (H.equivFin.symm (Fin.castLE hcard i)).val
  have ht (i) : t i ∈ H := (H.equivFin.symm (Fin.castLE hcard i)).property
  have hti : Function.Injective t :=
    Subtype.val_injective.comp (H.equivFin.symm.injective.comp (Fin.castLE_injective hcard))
  let c := H.min' (card_pos.mp (hk.trans_le hcard))
  let h : Fin k → ℕ := fun i ↦ (t i - c).toNat
  have he (i) : (h i : ℤ) = t i - c := Int.toNat_of_nonneg (sub_nonneg.mpr (min'_le H _ (ht i)))
  have hi : Function.Injective h := by
    intro i j hij
    apply hti
    have := he i
    have := he j
    omega
  have hu (i) : IsUnit (a + c + (h i : ZMod q)) := by
    rw [← Int.cast_natCast, he, Int.cast_sub, add_add_sub_cancel]
    exact ha _ (ht i)
  have hmiss (p : ℕ) (hp : p.Prime) : ∃ v : ZMod p, ∀ i, v + (h i : ZMod p) ≠ 0 := by
    obtain ⟨v,hv⟩ := hH p hp
    refine ⟨c - v,fun i hi ↦ hv _ (ht i) ?_⟩
    rw [← Int.cast_natCast, he, Int.cast_sub] at hi
    linear_combination hi
  let B := max D (max k (univ.sup h))
  obtain ⟨W,hW,hd,b,hb,hb'⟩ := extend_class hq _ h hu hmiss B.primesLE
    (fun _ hp ↦ (Nat.mem_primesLE.mp hp).2)
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨x,hx,heq,hp⟩ := hD h hi W hW
    (fun p hpr hl ↦ hd p (Nat.mem_primesLE.mpr ⟨hl,hpr⟩)) b hb' (L + c).toNat
  refine ⟨x - c,⟨?_,?_⟩,by omega⟩
  · rw [Int.cast_sub,Int.cast_natCast,← hb x heq,add_sub_cancel_right]
  refine le_trans (show m ≤ #{i | (x + h i).Prime} by omega) (card_le_card_of_injOn t ?_ hti.injOn)
  intro i hi
  refine mem_filter.mpr ⟨ht i,?_⟩
  have he' : (x : ℤ) - c + t i = ↑(x + h i) := by rw [Nat.cast_add,he]; ring
  rw [he',Int.toNat_natCast]
  exact (mem_filter.mp hi).2

end MathlibExt.NumberTheory.PrimeClusters

namespace MetaMathlibExt

open MathlibExt.NumberTheory.PrimeClusters

/-- **Maynard–Tao theorem.** For every natural number $m \ge 2$ there is a natural number $k$
such that for every admissible finite set $H$ of at least $k$ integers there are infinitely many
integers $n$ for which $n + h$ is a (positive) prime for at least $m$ elements $h \in H$.

Source: Carol Wu, *On Smooth Gaps between Primes Using the Maynard-Tao Sieve*,
INTEGERS 25 (2025), Article A44, Theorem 2 (`integers-2025-A44-thm-2`), citing
J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015). -/
public theorem maynard_tao_admissible_tuples (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, ∀ H : Finset ℤ, IsAdmissibleFinset H → k ≤ H.card →
      {n : ℤ | m ≤ (H.filter (fun h => (n + h).toNat.Prime)).card}.Infinite := by
  obtain ⟨k,hk⟩ := maynard_tao_admissible_tuples_mod m hm
  refine ⟨k,fun H hH hcard ↦ ?_⟩
  have hu (t : ℤ) (_ : t ∈ H) : IsUnit ((0 : ZMod 1) + (t : ZMod 1)) := by
    rw [Subsingleton.elim (0 + (t : ZMod 1)) 1]
    exact isUnit_one
  refine Set.Infinite.mono ?_ (hk H hH hcard 1 (by decide) 0 hu)
  exact fun _ hn ↦ hn.2

end MetaMathlibExt
