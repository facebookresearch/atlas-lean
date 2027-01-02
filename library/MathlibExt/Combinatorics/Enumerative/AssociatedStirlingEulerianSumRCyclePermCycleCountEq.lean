/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
-- Reuse the order-preserving splicing of two blocks and its inverse on permutations.
import all MathlibExt.Combinatorics.AssociatedStirlingEulerian
-- Reuse the cycle-type description and the count of permutations with one cycle length.
import all MathlibExt.Combinatorics.UniformCycleLengthSeries
-- Reuse the excedance weight of the circular permutations in any commutative ring.
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq

/-!
# Excedances and cycles of permutations with all cycles of one length

A permutation all of whose cycles have `r` points is determined by its orbits and by a circular
permutation on each orbit, relabelled in increasing order; excedances add over the orbits. So
the permutations with prescribed orbits contribute `C_r(x) ^ k`, where `C_r(x)` is the excedance
weight of the circular permutations of `r` points and `k` the number of orbits. Specializing at
`x = 1` and comparing with the number of permutations of cycle type `(r, …, r)` counts the
possible orbit decompositions, `(r k)! / ((r!)^k k!)`.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Corollary 24 (`jis-2025-25.5.7-cor-24`), and the proof of
  Theorem 22.
-/

namespace MetaMathlibExt

open Equiv Equiv.Perm

private theorem orbitFinset_eq_of_mem {α : Type*} [Fintype α] {p : Perm α} {x y : α}
    (h : y ∈ orbitFinset p x) : orbitFinset p y = orbitFinset p x := by
  ext z
  rw [mem_orbitFinset] at h
  rw [mem_orbitFinset, mem_orbitFinset]
  exact ⟨fun hz => h.trans hz, fun hz => h.symm.trans hz⟩

private theorem isRCyclePerm_iff_card_orbitFinset {r n : ℕ} (σ : Perm (Fin n)) :
    IsRCyclePerm r n σ ↔ ∀ i, (orbitFinset σ i).card = r := by
  have h (i : Fin n) : orbitFinset σ i = Finset.univ.filter (σ.SameCycle i) := by
    ext j
    simp [mem_orbitFinset]
  simp only [IsRCyclePerm, h]

/-- The permutations with the same orbits as `σ₀`, all of `r` points, have total excedance weight
the `k`-th power of that of the circular permutations of `r` points. Split off the orbit of the
first point and splice. -/
private theorem sum_orbitFinset_eq {R : Type*} [CommSemiring R] (x : R) {r : ℕ} (hr : 1 ≤ r) :
    ∀ (k N : ℕ), N = r * k → ∀ σ₀ : Perm (Fin N), (∀ i, (orbitFinset σ₀ i).card = r) →
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin N) => orbitFinset σ = orbitFinset σ₀),
          x ^ excedanceCount N σ =
        (∑ p ∈ Finset.univ.filter (fun p : Perm (Fin r) => ∀ a b, p.SameCycle a b),
          x ^ excedanceCount r p) ^ k := by
  intro k
  induction k with
  | zero =>
    intro N hN σ₀ _
    have h0 : N = 0 := by simpa using hN
    subst h0
    have hset : Finset.univ.filter
        (fun σ : Perm (Fin 0) => orbitFinset σ = orbitFinset σ₀) = {1} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact iff_of_true (funext fun i => i.elim0) (Subsingleton.elim σ 1)
    rw [hset, Finset.sum_singleton, pow_zero]
    simp [excedanceCount]
  | succ k ih =>
    intro N hN σ₀ hσ₀
    have hNpos : 0 < N := by rw [hN]; positivity
    let i₀ : Fin N := ⟨0, hNpos⟩
    let s := orbitFinset σ₀ i₀
    have ha : s.card = r := hσ₀ i₀
    have hb : sᶜ.card = r * k := by
      rw [Finset.card_compl, Fintype.card_fin, ha, hN, Nat.mul_succ, Nat.add_sub_cancel]
    have hi₀ : i₀ ∈ s := mem_orbitFinset.mpr (SameCycle.refl _ _)
    have hs (y : Fin N) (hy : y ∈ s) : orbitFinset σ₀ y = s := orbitFinset_eq_of_mem hy
    have hpres {σ : Perm (Fin N)} (hσ : orbitFinset σ i₀ = s) (y : Fin N) :
        σ y ∈ s ↔ y ∈ s := by
      rw [← hσ, mem_orbitFinset, mem_orbitFinset, sameCycle_apply_right]
    have hcpres {σ : Perm (Fin N)} (h : ∀ y, σ y ∈ s ↔ y ∈ s) (y : Fin N) :
        σ y ∈ sᶜ ↔ y ∈ sᶜ := by
      simpa only [Finset.mem_compl] using not_congr (h y)
    have hpres₀ := hpres (σ := σ₀) rfl
    let p₀ := restrictBlock s ha σ₀ hpres₀
    let q₀ := restrictBlock sᶜ hb σ₀ (hcpres hpres₀)
    have hjoin₀ : spliceBlocks s ha hb p₀ q₀ = σ₀ := spliceBlocks_restrictBlock s ha hb σ₀ hpres₀
    have hq₀ (v : Fin (r * k)) : (orbitFinset q₀ v).card = r := by
      have h := congrArg Finset.card (spliceBlocks_orbit_right s ha hb p₀ q₀ v)
      rw [Finset.card_map, hjoin₀] at h
      rw [h]
      exact hσ₀ _
    rw [pow_succ', ← ih (r * k) rfl q₀ hq₀, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun pq _ => spliceBlocks s ha hb pq.1 pq.2) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hpq
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
      have hp : ∀ a b, p.SameCycle a b := (Finset.mem_filter.mp hp).2
      have hq : orbitFinset q = orbitFinset q₀ := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun y => ?_⟩
      by_cases hy : y ∈ s
      · rw [(spliceBlocks_orbit_eq_iff s ha hb p q hy).mpr hp, hs y hy]
      · obtain ⟨v, rfl⟩ : y ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hy
        rw [← spliceBlocks_orbit_right s ha hb p q v, hq, spliceBlocks_orbit_right s ha hb p₀ q₀ v,
          hjoin₀]
    · rintro ⟨p, q⟩ - ⟨p', q'⟩ - h
      exact spliceBlocks_injective s ha hb h
    · intro σ hσ
      have hσ' : orbitFinset σ = orbitFinset σ₀ := (Finset.mem_filter.mp hσ).2
      have hσi : orbitFinset σ i₀ = s := congrFun hσ' i₀
      have hp' := hpres hσi
      let p := restrictBlock s ha σ hp'
      let q := restrictBlock sᶜ hb σ (hcpres hp')
      have hj : spliceBlocks s ha hb p q = σ := spliceBlocks_restrictBlock s ha hb σ hp'
      refine ⟨(p, q), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hj⟩
      · apply (spliceBlocks_orbit_eq_iff s ha hb p q hi₀).mp
        rw [hj]
        exact hσi
      · funext v
        apply Finset.map_injective (sᶜ.orderEmbOfFin hb).toEmbedding
        rw [spliceBlocks_orbit_right s ha hb p q v, hj, spliceBlocks_orbit_right s ha hb p₀ q₀ v,
          hjoin₀]
        exact congrFun hσ' _
    · rintro ⟨p, q⟩ -
      rw [spliceBlocks_excedances, pow_add]

/-- Grouping the permutations with all cycles of `r` points by their orbits, each class
contributes the `k`-th power of the excedance weight of the circular permutations of `r`
points. -/
private theorem sum_rCyclePerm_excedance {R : Type*} [CommSemiring R] (x : R) {r k N : ℕ}
    (hr : 1 ≤ r) (hN : N = r * k) :
    ∑ σ ∈ Finset.univ.filter (IsRCyclePerm r N), x ^ excedanceCount N σ =
      ((Finset.univ.filter (IsRCyclePerm r N)).image (orbitFinset ·)).card •
        (∑ p ∈ Finset.univ.filter (fun p : Perm (Fin r) => ∀ a b, p.SameCycle a b),
          x ^ excedanceCount r p) ^ k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ => orbitFinset σ)
    (fun σ hσ => Finset.mem_image_of_mem _ hσ), ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro ω hω
  obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hω
  have hσ₀' := (isRCyclePerm_iff_card_orbitFinset σ₀).mp (Finset.mem_filter.mp hσ₀).2
  rw [← sum_orbitFinset_eq x hr k N hN σ₀ hσ₀', Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rw [isRCyclePerm_iff_card_orbitFinset, h]
  exact hσ₀'

private theorem card_rCyclePerm_mul {r k N : ℕ} (hr : 2 ≤ r) (hN : N = r * k) :
    (Finset.univ.filter (IsRCyclePerm r N)).card * (r ^ k * k.factorial) = N.factorial := by
  subst hN
  exact rCyclePerm_card_mul r k hr

/-- The number of orbit decompositions of `{0, …, r k - 1}` into blocks of `r` points that come
from permutations is `(r k)! / ((r!)^k k!)`, an exact division. -/
private theorem card_image_orbitFinset {r k N : ℕ} (hr : 2 ≤ r) (hN : N = r * k) :
    ((Finset.univ.filter (IsRCyclePerm r N)).image (orbitFinset ·)).card =
      (r * k).factorial / (r.factorial ^ k * k.factorial) := by
  have hcirc : Finset.univ.filter (fun p : Perm (Fin r) => ∀ a b, p.SameCycle a b) =
      Finset.univ.filter (IsRCyclePerm r r) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRCyclePerm_iff_card_orbitFinset]
    constructor
    · intro hp i
      have hu : orbitFinset p i = Finset.univ :=
        Finset.eq_univ_of_forall fun j => mem_orbitFinset.mpr (hp i j)
      rw [hu, Finset.card_univ, Fintype.card_fin]
    · intro hp a b
      have hu : orbitFinset p a = Finset.univ :=
        (Finset.card_eq_iff_eq_univ _).mp (by rw [hp, Fintype.card_fin])
      exact mem_orbitFinset.mp (hu ▸ Finset.mem_univ b)
  have hc : (Finset.univ.filter (fun p : Perm (Fin r) => ∀ a b, p.SameCycle a b)).card * r =
      r.factorial := by
    have h := card_rCyclePerm_mul (k := 1) (N := r) hr (Nat.mul_one r).symm
    rwa [pow_one, Nat.factorial_one, Nat.mul_one, ← hcirc] at h
  have hS := sum_rCyclePerm_excedance (1 : ℕ) (by omega : 1 ≤ r) hN
  simp only [one_pow, Finset.sum_const, smul_eq_mul, mul_one] at hS
  have hcount := card_rCyclePerm_mul hr hN
  rw [hS] at hcount
  rw [← hN]
  symm
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [← hcount, ← hc, mul_pow]
  ring

/-- A permutation of $\{0, \dots, n-1\}$ all of whose cycles have $r \ge 2$ points has
$n = r c$, where $c$ is its number of cycles. -/
private theorem eq_mul_cycleQuotientCount {r n : ℕ} (hr : 2 ≤ r) {σ : Perm (Fin n)}
    (hσ : IsRCyclePerm r n σ) : n = r * cycleQuotientCount σ := by
  classical
  obtain ⟨j, hn, ht⟩ := (rCyclePerm_witness hr σ).mp hσ
  have hc : cycleQuotientCount σ = j := by
    rw [cycleQuotientCount_eq, σ.card_fixedPoints, ht]
    simp [Multiset.sum_replicate, hn, Nat.mul_comm]
  rw [hc, hn]

/-- **Excedance and cycle polynomial of permutations with k cycles, all of length r.** Let $R$ be
a commutative ring, let $x, q \in R$, let $r \ge 2$ and let $n, k \ge 0$. For a permutation
$\pi$ write $e(\pi)$ for its number of excedances (the $i$ with $\pi(i) > i$) and $c(\pi)$ for
its number of cycles, fixed points included, and let $A_{r-1}(x) = \sum_{\sigma} x^{e(\sigma)}$,
summed over the permutations $\sigma$ of $\{1, \dots, r - 1\}$. Summing over the permutations
$\pi$ of $\{1, \dots, n\}$ that have exactly $k$ cycles, all of length exactly $r$,
$$\sum_{\pi} x^{e(\pi)} q^{c(\pi)} = \frac{(rk)!}{(r!)^k\, k!}\, x^k q^k A_{r-1}(x)^k$$
if $n = kr$, and the sum is $0$ otherwise.

The quotient $(rk)!/((r!)^k k!)$ is an exact natural-number division.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 24 (`jis-2025-25.5.7-cor-24`). -/
public theorem sum_rCyclePerm_cycleCount_eq {R : Type*} [CommRing R] (x q : R)
    (r n k : ℕ) (hr : 2 ≤ r) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k),
      x ^ excedanceCount n σ * q ^ cycleQuotientCount σ =
    if n = k * r then
      (((r * k).factorial / (r.factorial ^ k * k.factorial) : ℕ) : R) * x ^ k * q ^ k *
        (∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) ^ k
    else 0 := by
  split_ifs with hn
  · have hN : n = r * k := by rw [hn, Nat.mul_comm]
    have hfilter : Finset.univ.filter
        (fun σ : Perm (Fin n) => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k) =
        Finset.univ.filter (IsRCyclePerm r n) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hσ
      exact Nat.eq_of_mul_eq_mul_left (by omega) ((eq_mul_cycleQuotientCount hr hσ).symm.trans hN)
    have hcirc : Finset.univ.filter (fun p : Perm (Fin r) => ∀ a b, p.SameCycle a b) =
        Finset.univ.filter (fun p : Perm (Fin r) => 0 < r ∧ ∀ a b, p.SameCycle a b) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨by omega, h⟩, And.right⟩
    rw [hfilter]
    calc
      ∑ σ ∈ Finset.univ.filter (IsRCyclePerm r n),
          x ^ excedanceCount n σ * q ^ cycleQuotientCount σ =
          ∑ σ ∈ Finset.univ.filter (IsRCyclePerm r n), x ^ excedanceCount n σ * q ^ k := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have h := eq_mul_cycleQuotientCount hr (Finset.mem_filter.mp hσ).2
        rw [Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (h.symm.trans hN)]
      _ = (∑ σ ∈ Finset.univ.filter (IsRCyclePerm r n), x ^ excedanceCount n σ) * q ^ k :=
        Finset.sum_mul _ _ _ |>.symm
      _ = _ := by
        rw [sum_rCyclePerm_excedance x (by omega) hN, card_image_orbitFinset hr hN, hcirc,
          sum_circular_excedance_eq x hr, nsmul_eq_mul]
        ring
  · refine Finset.sum_eq_zero fun σ hσ => absurd ?_ hn
    obtain ⟨hσ, hk⟩ := (Finset.mem_filter.mp hσ).2
    rw [eq_mul_cycleQuotientCount hr hσ, hk, Nat.mul_comm]

end MetaMathlibExt
