/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import Mathlib.RingTheory.PowerSeries.Derivative
-- Ordered restriction and gluing preserve the orbit relation and excedances.
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq

/-!
# Removing a cycle of prescribed length through a distinguished label

With $s+1$ distinguished labels and $n$ ordinary ones, split off the cycle of label $s$.
Its other labels form a subset of the ordinary labels. The increasing relabeling of the
complement leaves each of the first $s$ labels in its original position. Thus their length
prescriptions survive independently of the cycle just removed.

See [Rakotoson and Rakotondrajao, Theorem 62, equation (58),
p. 27](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=27).
-/

namespace MetaMathlibExt.PrescribedCycleLengths

open Equiv Finset PowerSeries

private abbrev Good (r : ℕ → ℕ) (s : ℕ) {N : ℕ} (σ : Perm (Fin N)) :=
  FirstPointsInDistinctCycles s N σ ∧ ∀ i : Fin N, i.val < s →
    (univ.filter (σ.SameCycle i)).card = r i.val

private abbrev Family (r : ℕ → ℕ) (s n : ℕ) := {σ : Perm (Fin (n + s)) // Good r s σ}
private abbrev Subsets (n h : ℕ) := ↥((univ : Finset (Fin n)).powersetCard h)

private def tail (s n : ℕ) : Fin n ↪ Fin (n + (s + 1)) := Fin.addNatEmb (s + 1)

private def pivot (s n : ℕ) : Fin (n + (s + 1)) := ⟨s, by omega⟩

private def block {n h : ℕ} (s : ℕ) (t : Subsets n h) := insert (pivot s n) (t.val.map (tail s n))

private lemma mem_block {n h : ℕ} (s : ℕ) (t : Subsets n h) (i : Fin (n + (s + 1))) :
    i ∈ block s t ↔ i = pivot s n ∨ ∃ j ∈ t.val, tail s n j = i := by simp [block]

private lemma mem_block_tail {n h : ℕ} (s : ℕ) (t : Subsets n h) (j : Fin n) :
    tail s n j ∈ block s t ↔ j ∈ t.val := by
  have ne : tail s n j ≠ pivot s n := by
    intro e; have := congrArg Fin.val e; change j.val + (s + 1) = s at this; omega
  simp [mem_block, ne]

private lemma block_card {n h : ℕ} (s : ℕ) (t : Subsets n h) : (block s t).card = h + 1 := by
  rw [block, card_insert_of_notMem, card_map, (mem_powersetCard.mp t.property).2]
  rintro hin; obtain ⟨j, _, e⟩ := mem_map.mp hin
  have := congrArg Fin.val e; change j.val + (s + 1) = s at this; omega

private lemma comp_card {n h : ℕ} (s : ℕ) (t : Subsets n h) : (block s t)ᶜ.card = n - h + s := by
  rw [card_compl, Fintype.card_fin, block_card]
  have le := card_le_univ t.val; rw [Fintype.card_fin, (mem_powersetCard.mp t.property).2] at le
  omega

private lemma early {n h s : ℕ} (t : Subsets n h) (i : Fin (n + (s + 1))) (hi : i.val < s) :
    i ∈ (block s t)ᶜ := by
  rw [mem_compl, mem_block]; rintro (rfl | ⟨j, _, rfl⟩)
  · exact (Nat.lt_irrefl s) hi
  · change j.val + (s + 1) < s at hi; omega

-- Order compression preserves the actual values on an initial segment contained in the set.
private lemma prefix_emb {N m s : ℕ} (S : Finset (Fin N)) (hm : S.card = m)
    (hs : s ≤ N) (hin : ∀ i : Fin N, i.val < s → i ∈ S) (j : Fin m) (hj : j.val < s) :
    (S.orderEmbOfFin hm j).val = j.val := by
  let y : Fin N := ⟨j.val, by omega⟩
  let e := S.orderEmbOfFin hm
  obtain ⟨k, hk⟩ : y ∈ Set.range e := by simpa [e] using hin y hj
  have cut : (Iio k).map e.toEmbedding = Iio y := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
      exact mem_Iio.mpr (hk ▸ e.strictMono (mem_Iio.mp ha))
    · intro hv
      have lt := mem_Iio.mp hv
      obtain ⟨a, rfl⟩ : v ∈ Set.range e := by simpa [e] using hin v (lt_trans lt hj)
      exact mem_map.mpr ⟨a, mem_Iio.mpr (e.lt_iff_lt.mp (hk.symm ▸ lt)), rfl⟩
  have h := congrArg Finset.card cut
  simp only [card_map, Fin.card_Iio] at h
  rw [← show k = j from Fin.ext h]
  exact (congrArg Fin.val hk).trans h.symm

private noncomputable abbrev assemble {n h : ℕ} (s : ℕ) (t : Subsets n h) (p : Perm (Fin (h + 1)))
    (q : Perm (Fin (n - h + s))) := spliceBlocks (block s t) (block_card s t) (comp_card s t) p q

private lemma previous {n h s : ℕ} (t : Subsets n h) (u : Fin (n - h + s)) (hu : u.val < s) :
    ((block s t)ᶜ.orderEmbOfFin (comp_card s t) u).val = u.val :=
  prefix_emb _ _ (by omega : s ≤ n + (s + 1)) (early t) u hu

private lemma in_previous {n h s : ℕ} (t : Subsets n h) (i : Fin (n + (s + 1))) (hi : i.val < s) :
    (block s t)ᶜ.orderEmbOfFin (comp_card s t) (⟨i.val, by omega⟩ : Fin (n - h + s)) = i :=
  Fin.ext (previous t _ hi)

private lemma orbit_card {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) :
    (univ.filter (σ.SameCycle i)).card = (orbitFinset σ i).card := by
  congr 1; ext j; simp [mem_orbitFinset]

private lemma before_iff {n h s : ℕ} (r : ℕ → ℕ) (t : Subsets n h) (p : Perm (Fin (h + 1)))
    (q : Perm (Fin (n - h + s))) : Good r s (assemble s t p q) ↔ Good r s q := by
  let e := (block s t)ᶜ.orderEmbOfFin (comp_card s t)
  have same (u v) : (assemble s t p q).SameCycle (e u) (e v) ↔ q.SameCycle u v :=
    splice_sameCycle_right _ _ _ _ _ _ _
  have size (u) : (orbitFinset (assemble s t p q) (e u)).card = (orbitFinset q u).card := by
    rw [← spliceBlocks_orbit_right, card_map]
  simp only [Good, orbit_card]; constructor
  · rintro ⟨sep, len⟩; constructor
    · intro u v hu hv h; exact e.injective (sep _ _ (by rwa [previous t u hu])
        (by rwa [previous t v hv]) ((same u v).mpr h))
    · intro u hu; rw [← size, len _ (by rwa [previous t u hu]), previous t u hu]
  · rintro ⟨sep, len⟩; constructor
    · intro i j hi hj hc
      let u : Fin (n - h + s) := ⟨i.val, by omega⟩
      let v : Fin (n - h + s) := ⟨j.val, by omega⟩
      have ei : e u = i := in_previous t i hi
      have ej : e v = j := in_previous t j hj
      rw [← ei, ← ej] at hc ⊢
      exact congrArg e (sep u v hi hj ((same u v).mp hc))
    · intro i hi
      let u : Fin (n - h + s) := ⟨i.val, by omega⟩
      have ei : e u = i := in_previous t i hi
      rw [← ei, size, len u hi, previous t u hi]

private lemma with_pivot {n h s : ℕ} (r : ℕ → ℕ) (hr : r s = h + 1) (t : Subsets n h)
    (σ : Perm (Fin (n + (s + 1)))) (orb : orbitFinset σ (pivot s n) = block s t) :
    Good r (s + 1) σ ↔ Good r s σ := by
  have cross (i : Fin (n + (s + 1))) (hi : i.val < s) : ¬ σ.SameCycle (pivot s n) i := by
    rw [← mem_orbitFinset, orb]; exact mem_compl.mp (early t i hi)
  constructor
  · rintro ⟨sep, len⟩
    exact ⟨fun i j hi hj hc => sep i j (by omega) (by omega) hc, fun i hi => len i (by omega)⟩
  · rintro ⟨sep, len⟩; constructor
    · intro i j hi hj hc
      by_cases ei : i.val < s <;> by_cases ej : j.val < s
      · exact sep _ _ ei ej hc
      · obtain rfl : j = pivot s n := Fin.ext (by change j.val = s; omega)
        exact (cross i ei hc.symm).elim
      · obtain rfl : i = pivot s n := Fin.ext (by change i.val = s; omega)
        exact (cross j ej hc).elim
      · exact Fin.ext (by omega)
    · intro i hi
      by_cases ei : i.val < s
      · exact len _ ei
      · obtain rfl : i = pivot s n := Fin.ext (by change i.val = s; omega)
        rw [orbit_card, orb, block_card]; exact hr.symm

private abbrev Choices (r : ℕ → ℕ) (s n h : ℕ) :=
  Subsets n h × CircPerm (h + 1) × Family r s (n - h)

private noncomputable def join {s n h : ℕ} (r : ℕ → ℕ) (hr : r s = h + 1)
    (v : Choices r s n h) : Family r (s + 1) n := by
  obtain ⟨t, p, q⟩ := v
  let σ := assemble s t p.val q.val
  have orb : orbitFinset σ (pivot s n) = block s t := (spliceBlocks_orbit_eq_iff _ _ _ _ _
    (mem_insert_self _ _ : pivot s n ∈ block s t)).mpr p.property.2
  exact ⟨σ, (with_pivot r hr t σ orb).mpr ((before_iff r t p.val q.val).mpr q.property)⟩

private lemma injective_join {s n h : ℕ} (r : ℕ → ℕ) (hr : r s = h + 1) :
    Function.Injective (join (n := n) r hr) := by
  rintro ⟨t, p, q⟩ ⟨u, a, b⟩ he
  have eq : assemble s t p.val q.val = assemble s u a.val b.val := congrArg Subtype.val he
  have labs (v : Subsets n h) (p : CircPerm (h + 1)) (q : Family r s (n - h)) :
      orbitFinset (assemble s v p.val q.val) (pivot s n) = block s v :=
    (spliceBlocks_orbit_eq_iff _ _ _ _ _ (mem_insert_self _ _)).mpr p.property.2
  have et : block s t = block s u := (labs t p q).symm.trans (eq ▸ labs u a b)
  obtain rfl : t = u := by
    apply Subtype.ext; ext j
    rw [← mem_block_tail s t j, et, mem_block_tail]
  have ep := spliceBlocks_injective (block s t) (block_card s t) (comp_card s t)
    (a₁ := (p.val, q.val)) (a₂ := (a.val, b.val)) eq
  obtain rfl : p = a := Subtype.ext (congrArg Prod.fst ep)
  obtain rfl : q = b := Subtype.ext (congrArg Prod.snd ep)
  rfl

private lemma surjective_join {s n h : ℕ} (r : ℕ → ℕ) (hr : r s = h + 1) :
    Function.Surjective (join (n := n) r hr) := by
  classical
  rintro ⟨σ, hσ⟩
  let a := pivot s n
  let O := orbitFinset σ a
  let T := univ.filter fun j : Fin n => tail s n j ∈ O
  have lab : insert a (T.map (tail s n)) = O := by
    ext i; constructor
    · intro hi; rcases mem_insert.mp hi with rfl | hh
      · exact mem_orbitFinset.mpr (Perm.SameCycle.refl _ _)
      · obtain ⟨j, hj, rfl⟩ := mem_map.mp hh; exact (mem_filter.mp hj).2
    · intro hi
      by_cases hm : i.val < s + 1
      · have eq := hσ.1 a i (show s < s + 1 by omega) hm (mem_orbitFinset.mp hi)
        exact eq ▸ mem_insert_self _ _
      · let j : Fin n := ⟨i.val - (s + 1), by have := i.isLt; omega⟩
        have he : tail s n j = i := Fin.ext (by change (i.val - (s + 1)) + (s + 1) = i.val; omega)
        apply mem_insert_of_mem; exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, he ▸ hi⟩, he⟩
  have cardT : T.card = h := by
    have c := congrArg Finset.card lab
    have ne : a ∉ T.map (tail s n) := by
      rintro hh; obtain ⟨j, _, e⟩ := mem_map.mp hh
      have := congrArg Fin.val e; change j.val + (s + 1) = s at this; omega
    rw [card_insert_of_notMem ne, card_map] at c
    have d := hσ.2 a (show s < s + 1 by omega)
    rw [orbit_card] at d; change O.card = r s at d; omega
  let t : Subsets n h := ⟨T, mem_powersetCard.mpr ⟨subset_univ _, cardT⟩⟩
  have stable (i) : σ i ∈ block s t ↔ i ∈ block s t := by
    change σ i ∈ insert a _ ↔ i ∈ insert a _
    rw [lab]; simp [O, mem_orbitFinset, Perm.sameCycle_apply_right]
  let p := restrictBlock (block s t) (block_card s t) σ stable
  let q := restrictBlock (block s t)ᶜ (comp_card s t) σ
    (fun i => by simpa using not_congr (stable i))
  have built : assemble s t p q = σ := spliceBlocks_restrictBlock _ _ _ _ stable
  have Ho : orbitFinset (assemble s t p q) a = block s t := by rw [built]; exact lab.symm
  have hp := (spliceBlocks_orbit_eq_iff _ _ _ p q (mem_insert_self _ _ : a ∈ block s t)).mp Ho
  have good := (with_pivot r hr t σ lab.symm).mp hσ
  have hq := (before_iff r t p q).mp (built ▸ good)
  exact ⟨⟨t, ⟨p, Nat.succ_pos _, hp⟩, ⟨q, hq⟩⟩, Subtype.ext built⟩

private noncomputable def splitEquiv {s n h : ℕ} (r : ℕ → ℕ) (hr : r s = h + 1) :
    Choices r s n h ≃ Family r (s + 1) n := Equiv.ofBijective (join r hr)
      ⟨injective_join r hr, surjective_join r hr⟩

variable {R : Type*} [CommRing R]

private noncomputable abbrev total (r : ℕ → ℕ) (x : R) (s n : ℕ) :=
  ∑ σ : Family r s n, x ^ excedanceCount (n + s) σ.val

private noncomputable abbrev circ (x : R) (h : ℕ) :=
  ∑ p : CircPerm h, x ^ excedanceCount h p.val

private lemma split_total (r : ℕ → ℕ) (x : R) (s n h : ℕ) (hr : r s = h + 1) :
    total r x (s + 1) n = (n.choose h : R) * (circ x (h + 1) * total r x s (n - h)) := by
  unfold total
  rw [← (splitEquiv (n := n) r hr).sum_comp, Fintype.sum_prod_type]
  have pair (t : Subsets n h) :
      (∑ pq : CircPerm (h + 1) × Family r s (n - h), x ^ excedanceCount _
        (assemble s t pq.1.val pq.2.val)) = circ x (h + 1) * total r x s (n - h) := by
    rw [Fintype.sum_prod_type, circ, total, Fintype.sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [assemble, spliceBlocks_excedances, pow_add]
  change (∑ t : Subsets n h, ∑ pq : CircPerm (h + 1) × Family r s (n - h),
    x ^ excedanceCount _ (assemble s t pq.1.val pq.2.val)) = _
  simp only [pair, sum_const, card_univ, Fintype.card_coe, card_powersetCard, Fintype.card_fin,
    nsmul_eq_mul]

variable [Algebra ℚ R]

private noncomputable abbrev D (r : ℕ → ℕ) (x : R) (s : ℕ) :=
  (derivative (R := R))^[s] (permExcedanceCycleEGF (fun _ σ => Good r s σ) x 1)

private lemma coeff_D (r : ℕ → ℕ) (x : R) (s n : ℕ) : coeff n (D r x s) =
    ((n.factorial : ℚ)⁻¹) • total r x s n := by
  rw [coeff_iterate_derivative, coeff_permExcedanceCycleEGF]
  simp only [one_pow, mul_one]
  rw [sum_subtype (p := Good r s) (univ.filter (Good r s)) (fun σ => by simp)
    (fun σ => x ^ excedanceCount (n + s) σ)]
  change (((n + 1).ascFactorial s : ℕ) : R) *
    (((n + s).factorial : ℚ)⁻¹ • total r x s n) = _
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hm : ((n + s).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have rat : (((n + 1).ascFactorial s : ℕ) : ℚ) * ((n + s).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ := by
    field_simp; rw [mul_comm]; exact_mod_cast Nat.factorial_mul_ascFactorial n s
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
    ← map_mul, rat]

private noncomputable abbrev A (x : R) (n : ℕ) := ∑ σ : Perm (Fin n), x ^ excedanceCount n σ

omit [Algebra ℚ R] in
private lemma circ_eq (x : R) (h : ℕ) (hh : 1 ≤ h) : circ x (h + 1) = x * A x h := by
  have weight := sum_circular_pow_excedanceCount_eq_mul_of_polynomial (h + 1) (by omega) x
    (circularEulerian_eq_eulerian.2.2 _ (by omega))
  rw [sum_subtype (p := fun p : Perm (Fin (h + 1)) => 0 < h + 1 ∧ ∀ i j, p.SameCycle i j) _
    (fun _ => by simp) (fun σ => x ^ excedanceCount (h + 1) σ)] at weight
  exact weight

private noncomputable abbrev term (x : R) (h : ℕ) : PowerSeries R :=
  C (((h.factorial : ℚ)⁻¹) • A x h) * X ^ h

private lemma step (r : ℕ → ℕ) (x : R) (s h : ℕ) (hr : r s = h + 1) (hh : 1 ≤ h) :
    D r x (s + 1) = C x * term x h * D r x s := by
  apply PowerSeries.ext; intro n
  rw [coeff_D, split_total r x s n h hr, circ_eq x h hh]
  conv_rhs => rw [term, mul_assoc, mul_assoc (C _), coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
  by_cases hn : h ≤ n
  · rw [ite_eq_left hn, coeff_D, inv_factorial_smul_mul_inv_factorial_sub_smul n h hn]
    simp only [Algebra.smul_def]; ring
  · rw [ite_eq_right hn, Nat.choose_eq_zero_of_lt (by omega : n < h)]; simp

private lemma product (r : ℕ → ℕ) (x : R) (s : ℕ) (hr : ∀ i < s, 2 ≤ r i) :
    D r x s = C (x ^ s) * (∏ i ∈ range s, term x (r i - 1)) *
      permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  induction s with
  | zero =>
    simp only [D, Function.iterate_zero_apply, pow_zero, map_one, prod_range_zero, one_mul]
    have ok {n : ℕ} (σ : Perm (Fin n)) : Good r 0 σ := by
      exact ⟨fun i _ hi => False.elim (Nat.not_lt_zero _ hi),
        fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
    ext n; simp only [coeff_permExcedanceCycleEGF]
    congr 2
    apply filter_congr; intro σ _; exact ⟨fun _ => trivial, fun _ => ok σ⟩
  | succ s ih =>
    have hs := hr s (by omega)
    rw [step r x s (r s - 1) (by omega) (by omega), ih (fun i hi => hr i (by omega)),
      prod_range_succ, pow_succ, map_mul]; ring

end MetaMathlibExt.PrescribedCycleLengths

namespace MetaMathlibExt

/-- **Derivative formula for prescribed cycle lengths through the first $s$ points.** Let $R$ be
a commutative $\mathbb{Q}$-algebra, $x \in R$, $s \in \mathbb{N}$ and
$r : \mathbb{N} \to \mathbb{N}$ with $r(i) \ge 2$ for all $i < s$. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with $\sigma(i) > i$, and for $m \ge 0$
let $A_m(x) = \sum_{\sigma} x^{e(\sigma)}$ over all permutations $\sigma$ of
$\{0, \dots, m-1\}$. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F(x,u)$ be the same series with
the inner sum restricted to the $\sigma$ in which no two distinct points less than $s$ lie in
the same cycle and each point $i < s$ lies in a cycle of length $r(i)$. Then the $s$-th
derivative in $u$ is
$$\frac{d^s}{du^s} F(x,u) = x^s \Bigl(\prod_{i=0}^{s-1}
\frac{A_{r(i)-1}(x)\, u^{r(i)-1}}{(r(i)-1)!}\Bigr) A(x,u).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 62 (`jis-2025-25.5.7-thm-62`). -/
public theorem prescribedCyclePermEGF_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (s : ℕ) (r : ℕ → ℕ) (hr : ∀ i < s, 2 ≤ r i) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
            (Finset.univ.filter (σ.SameCycle i)).card = r i) x 1) =
      PowerSeries.C (x ^ s) *
        (∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1)) *
        permExcedanceCycleEGF (fun _ _ => True) x 1 :=
  PrescribedCycleLengths.product r x s hr

end MetaMathlibExt
