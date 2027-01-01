/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
import Mathlib.Order.Interval.Finset.Fin

/-!
# Separated points in permutations with uniform cycle length

Remove the cycle of the last marked point. Its other labels are all larger, so the earlier
marked points still form the initial segment of the complement. We use the increasing block
splice from `AssociatedStirlingEulerianPermEGFCycleCountEq` to sum over each choice of labels.
Keeping the condition on the cycle count arbitrary gives the same recursion for the full and
fixed-count series, identifying the derivative of the logarithm without computing it first.
-/

namespace MetaMathlibExt

open Finset PowerSeries

namespace UniformCycles

-- An increasing enumeration cannot skip a point below the cut if all such points are present.
private lemma before_cut {N b : ℕ} {T : Finset (Fin N)} (hb : T.card = b) (a : Fin N)
    (ha : Iio a ⊆ T) (i : Fin b) : T.orderEmbOfFin hb i < a ↔ i.val < a.val := by
  let e := T.orderEmbOfFin hb
  rw [← Fin.card_Iio i, ← Fin.card_Iio a, ← card_map e.toEmbedding]
  constructor
  · intro hi
    apply card_lt_card
    refine ⟨?_, fun h => ?_⟩
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact mem_Iio.mpr ((e.strictMono (mem_Iio.mp hj)).trans hi)
    · obtain ⟨j, hj, he⟩ := mem_map.mp (h (mem_Iio.mpr hi))
      exact (mem_Iio.mp hj).ne (e.injective he)
  · contrapose!
    intro hi
    apply card_le_card
    intro y hy
    obtain ⟨j, rfl⟩ : y ∈ Set.range e := by simpa [e] using ha hy
    exact mem_map.mpr ⟨j, mem_Iio.mpr (e.lt_iff_lt.mp ((mem_Iio.mp hy).trans_le hi)), rfl⟩

private lemma separated_splice {N r b : ℕ} (S : Finset (Fin N)) (hr : S.card = r)
    (hb : Sᶜ.card = b) (a : Fin N) (ha : Iio a ⊆ Sᶜ)
    (p : Equiv.Perm (Fin r)) (q : Equiv.Perm (Fin b))
    (ho : orbitFinset (spliceBlocks S hr hb p q) a = S) :
    FirstPointsInDistinctCycles (a.val + 1) N (spliceBlocks S hr hb p q) ↔
      FirstPointsInDistinctCycles a.val b q := by
  let e := Sᶜ.orderEmbOfFin hb
  have hcut := before_cut hb a ha
  constructor
  · intro h i j hi hj hij
    exact e.injective (h (e i) (e j) (Nat.lt_succ_of_lt ((hcut i).mpr hi))
      (Nat.lt_succ_of_lt ((hcut j).mpr hj)) ((splice_sameCycle_right S hr hb p q i j).mpr hij))
  · intro h i j hi hj hij
    have hex (y : Fin N) (hy : y < a) : y ∈ Set.range e := by
      simpa [e] using ha (mem_Iio.mpr hy)
    rcases (show i ≤ a from Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi'
    · by_contra hne
      have hj' : j < i := lt_of_le_of_ne (Nat.le_of_lt_succ hj) (Ne.symm hne)
      exact mem_compl.mp (ha (mem_Iio.mpr hj')) (ho ▸ mem_orbitFinset.mpr hij)
    rcases (show j ≤ a from Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
    · exact (mem_compl.mp (ha (mem_Iio.mpr hi')) (ho ▸ mem_orbitFinset.mpr hij.symm)).elim
    obtain ⟨u, rfl⟩ := hex i hi'
    obtain ⟨v, rfl⟩ := hex j hj'
    exact congrArg e (h u v ((hcut u).mp hi') ((hcut v).mp hj')
      ((splice_sameCycle_right S hr hb p q u v).mp hij))

private lemma uniform_iff {n r : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRCyclePerm r n σ ↔ ∀ i, (orbitFinset σ i).card = r := by
  have he (i : Fin n) : orbitFinset σ i = univ.filter (σ.SameCycle i) := by
    ext j
    simp [mem_orbitFinset]
  simp only [he, IsRCyclePerm]

private lemma uniform_splice {N r b : ℕ} (S : Finset (Fin N)) (hr : S.card = r)
    (hb : Sᶜ.card = b) (a : Fin N) (p : Equiv.Perm (Fin r)) (q : Equiv.Perm (Fin b))
    (ho : orbitFinset (spliceBlocks S hr hb p q) a = S) :
    IsRCyclePerm r N (spliceBlocks S hr hb p q) ↔ IsRCyclePerm r b q := by
  let σ := spliceBlocks S hr hb p q
  have outside (i : Fin b) : (orbitFinset σ (Sᶜ.orderEmbOfFin hb i)).card =
      (orbitFinset q i).card := by
    rw [← spliceBlocks_orbit_right S hr hb p q i, card_map]
  rw [uniform_iff, uniform_iff]
  constructor
  · intro h i
    rw [← outside]
    exact h _
  · intro h i
    by_cases hi : i ∈ S
    · have hai : σ.SameCycle a i := mem_orbitFinset.mp (ho.symm ▸ hi)
      have heq : orbitFinset σ i = orbitFinset σ a := by
        ext j
        rw [mem_orbitFinset, mem_orbitFinset]
        exact ⟨hai.trans, hai.symm.trans⟩
      rw [heq, ho, hr]
    · obtain ⟨j, rfl⟩ : i ∈ Set.range (Sᶜ.orderEmbOfFin hb) := by simpa using hi
      rw [outside]
      exact h j

private noncomputable def family (r s : ℕ) (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :=
  univ.filter fun σ : Equiv.Perm (Fin n) =>
    (IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧ P (cycleQuotientCount σ)

section Counting

variable {R : Type*} [Semiring R] (x : R)

-- For one fixed set S of labels of the marked cycle, the two blocks contribute independently.
private lemma sum_one_block {N r b : ℕ} (S : Finset (Fin N)) (hr : S.card = r)
    (hb : Sᶜ.card = b) (a : Fin N) (ha : a ∈ S) (hcut : Iio a ⊆ Sᶜ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ k, P (k + 1) ↔ Q k) :
    ∑ σ ∈ (family r (a.val + 1) P N).filter (fun σ => orbitFinset σ a = S),
      x ^ excedanceCount N σ =
    cycWeightSum x r * ∑ q ∈ family r a.val Q b, x ^ excedanceCount b q := by
  let A := univ.filter (fun p : Equiv.Perm (Fin r) => 0 < r ∧ ∀ i j, p.SameCycle i j)
  let B := family r a.val Q b
  let F := fun pq : Equiv.Perm (Fin r) × Equiv.Perm (Fin b) => spliceBlocks S hr hb pq.1 pq.2
  have hmem (p : Equiv.Perm (Fin r)) (q : Equiv.Perm (Fin b)) :
      F (p, q) ∈ (family r (a.val + 1) P N).filter (fun σ => orbitFinset σ a = S) ↔
      (p, q) ∈ A ×ˢ B := by
    have hpos : 0 < r := hr ▸ card_pos.mpr ⟨a, ha⟩
    simp only [F, A, B, family, mem_product, mem_filter, mem_univ, true_and, hpos]
    by_cases hp : ∀ i j, p.SameCycle i j
    · have ho := (spliceBlocks_orbit_eq_iff S hr hb p q ha).mpr hp
      rw [uniform_splice S hr hb a p q ho, separated_splice S hr hb a hcut p q ho,
        cycleQuotientCount_splice, cycleQuotientCount_circular p hpos hp, add_comm, hPQ]
      rw [and_iff_left ho, and_iff_right hp]
    · simp only [spliceBlocks_orbit_eq_iff S hr hb p q ha, hp, and_false, false_and]
  symm
  rw [cycWeightSum, sum_mul_sum, ← sum_product']
  refine sum_bij (fun pq _ => F pq) (fun pq h => (hmem pq.1 pq.2).mpr h)
    (fun _ _ _ _ h => spliceBlocks_injective S hr hb h) ?_ ?_
  · intro σ hσ
    have ho := (mem_filter.mp hσ).2
    have hpres (y : Fin N) : σ y ∈ S ↔ y ∈ S := by
      rw [← ho, mem_orbitFinset, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]
    let p := restrictBlock S hr σ hpres
    let q := restrictBlock Sᶜ hb σ (fun y => by simpa using not_congr (hpres y))
    have hF : F (p, q) = σ := spliceBlocks_restrictBlock S hr hb σ hpres
    refine ⟨(p, q), (hmem p q).mp ?_, hF⟩
    rwa [hF]
  · intro pq _
    simp only [F, spliceBlocks_excedances, pow_add]

-- Group by the companions of the last marked point a. Even when there are too few
-- available labels, the formula holds because the indexing powerset is empty.
private lemma sum_marked (n s r : ℕ) (hr : 1 ≤ r) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ k, P (k + 1) ↔ Q k) :
    ∑ σ ∈ family r (s + 1) P (n + (s + 1)), x ^ excedanceCount _ σ =
      (n.choose (r - 1) : R) * (cycWeightSum x r *
        ∑ q ∈ family r s Q (n - (r - 1) + s), x ^ excedanceCount _ q) := by
  let a : Fin (n + (s + 1)) := ⟨s, by omega⟩
  let labels := (Ioi a).powersetCard (r - 1)
  have ha (σ : Equiv.Perm (Fin (n + (s + 1)))) : a ∈ orbitFinset σ a :=
    mem_orbitFinset.mpr (.refl _ _)
  have hlabels (σ) (hσ : σ ∈ family r (s + 1) P (n + (s + 1))) :
      (orbitFinset σ a).erase a ∈ labels := by
    obtain ⟨⟨hu, hs⟩, _⟩ := (mem_filter.mp hσ).2
    apply mem_powersetCard.mpr
    refine ⟨?_, by rw [card_erase_of_mem (ha σ), (uniform_iff σ).mp hu a]⟩
    intro i hi
    obtain ⟨hne, h⟩ := mem_erase.mp hi
    apply mem_Ioi.mpr
    by_contra! hle
    exact hne (hs a i (Nat.lt_succ_self s) (Nat.lt_succ_of_le hle) (mem_orbitFinset.mp h)).symm
  have hc : labels.card = n.choose (r - 1) := by simp [labels, Fin.card_Ioi, a]
  rw [← sum_fiberwise_of_maps_to hlabels, ← hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨ht', hcard⟩ := mem_powersetCard.mp ht
  have hat : a ∉ t := fun h => (lt_irrefl a) (mem_Ioi.mp (ht' h))
  have hleft : (insert a t).card = r := by
    rw [card_insert_of_notMem hat, hcard, Nat.sub_add_cancel hr]
  have hright : (insert a t)ᶜ.card = n - (r - 1) + s := by
    have hle := card_le_card ht'
    rw [Fin.card_Ioi] at hle
    change t.card ≤ n + (s + 1) - 1 - s at hle
    rw [card_compl, Fintype.card_fin, hleft]
    omega
  have hcut : Iio a ⊆ (insert a t)ᶜ := by
    intro i hi
    have hia := mem_Iio.mp hi
    exact mem_compl.mpr fun h => (mem_insert.mp h).elim hia.ne
      (fun hit => hia.asymm (mem_Ioi.mp (ht' hit)))
  have he (σ : Equiv.Perm (Fin (n + (s + 1)))) :
      (orbitFinset σ a).erase a = t ↔ orbitFinset σ a = insert a t := by
    constructor
    · intro h
      rw [← h, insert_erase (ha σ)]
    · intro h
      rw [h, erase_insert hat]
  simp only [he]
  exact sum_one_block x _ hleft hright a (mem_insert_self _ _) hcut P Q hPQ

end Counting

variable {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)

private noncomputable def marked (r s : ℕ) (P : ℕ → Prop) [DecidablePred P] : PowerSeries R :=
  (derivative (R := R))^[s] (permExcedanceCycleEGF (fun n σ =>
    (IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧ P (cycleQuotientCount σ)) x 1)

private noncomputable def markedCycle (r : ℕ) : PowerSeries R :=
  C ((((r - 1).factorial : ℚ)⁻¹) • cycWeightSum x r) * X ^ (r - 1)

private lemma coeff_marked (r s : ℕ) (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    n.factorial • coeff n (marked x r s P) =
      ∑ σ ∈ family r s P (n + s), x ^ excedanceCount _ σ := by
  rw [marked, coeff_iterate_derivative, coeff_permExcedanceCycleEGF, ← nsmul_eq_mul,
    smul_smul, Nat.factorial_mul_ascFactorial, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  simp only [family, one_pow, mul_one]

private lemma step (r s : ℕ) (hr : 1 ≤ r) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k, P (k + 1) ↔ Q k) :
    marked x r (s + 1) P = markedCycle x r * marked x r s Q := by
  ext n
  have hu : IsUnit (n.factorial : R) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) :
      (n.factorial : ℚ) ≠ 0)).map (algebraMap ℚ R)
  apply hu.mul_left_cancel
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, coeff_marked, sum_marked x n s r hr P Q hPQ,
    markedCycle, mul_assoc (C _), coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · rw [← Nat.choose_mul_factorial_mul_factorial h, mul_smul, ← mul_smul_comm, coeff_marked,
      mul_smul, ← smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℚ (r - 1).factorial,
      smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), nsmul_eq_mul]
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

private lemma unmark (r : ℕ) (hr : 1 ≤ r) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k, P (k + 1) ↔ Q k) :
    derivative (marked x r 0 P) = markedCycle x r * marked x r 0 Q := by
  have h (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : ℕ) (hs : s ≤ 1) :
      FirstPointsInDistinctCycles s n σ := by
    intro i j hi hj _
    exact Fin.ext (by omega)
  have he : derivative (marked x r 0 P) = marked x r 1 P := by
    simp only [marked, Function.iterate_one, Function.iterate_zero_apply]
    congr 1
    ext n
    simp [coeff_permExcedanceCycleEGF, h n _ 0 (by decide), h n _ 1 le_rfl]
  rw [he]
  exact step x r 0 hr P Q hPQ

-- Differentiating the given exponential identifies the marked cycle factor. Cancellation is
-- valid even over rings with zero divisors, since the exponential is a unit.
private lemma log_derivative (r : ℕ) (hr : 1 ≤ r) (L : PowerSeries R) (hL0 : constantCoeff L = 0)
    (hL : subst L (exp R) = permExcedanceCycleEGF (IsRCyclePerm r) x 1) :
    derivative L = markedCycle x r := by
  have hsub := HasSubst.of_constantCoeff_zero' hL0
  have hu : IsUnit (subst L (exp R)) := by
    rw [← coe_substAlgHom hsub]
    exact (isUnit_exp R).map _
  have hall : marked x r 0 (fun _ => True) = subst L (exp R) := by
    rw [hL]
    ext n
    rw [marked, Function.iterate_zero_apply, coeff_permExcedanceCycleEGF,
      coeff_permExcedanceCycleEGF]
    simp [FirstPointsInDistinctCycles]
  have h := unmark x r hr (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
  rw [hall, derivative_subst hsub, derivative_exp, mul_comm] at h
  exact hu.mul_right_cancel h

/-- For $r\ge1$, if $L$ has zero constant term and derivative the marked cycle series,
the unmarked series for $k$ cycles of length $r$ is $L^k/k!$. The induction by derivative
and constant term follows `kCyc_eq_pow` in `AssociatedStirlingEulerianPermEGFCycleCountEq`. -/
private lemma unmarked_fixed (r : ℕ) (hr : 1 ≤ r) (L : PowerSeries R)
    (hL0 : constantCoeff L = 0) (hd : derivative L = markedCycle x r) (k : ℕ) :
    marked x r 0 (fun c => c = k) = ((k.factorial : ℚ)⁻¹) • L ^ k := by
  have hc (m : ℕ) : constantCoeff (marked x r 0 (fun c => c = m)) =
      if 0 = m then 1 else 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, marked, Function.iterate_zero_apply,
      coeff_permExcedanceCycleEGF]
    cases m <;> simp [IsRCyclePerm, FirstPointsInDistinctCycles, cycleQuotientCount_eq,
      excedanceCount, filter_singleton]
  induction k with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, hc]
    | succ n =>
      have hp (σ : Equiv.Perm (Fin (n + 1))) : cycleQuotientCount σ ≠ 0 :=
        Nat.ne_of_gt Nat.card_pos
      simp [marked, coeff_permExcedanceCycleEGF, hp]
  | succ k ih =>
    have := HasUniqueDiv.of_module_rat R
    apply derivative.ext
    · rw [unmark x r hr _ (fun c => c = k) (fun _ => by simp),
        ih, map_rat_smul (derivative (R := R)), derivative_pow, Nat.add_sub_cancel, hd,
        ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mul_assoc, smul_smul, mul_smul_comm,
        Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), mul_one, mul_comm]
    · simp [hc, constantCoeff_smul, hL0]

private lemma fixed (r s k : ℕ) (hr : 1 ≤ r) (hk : s ≤ k) (L : PowerSeries R)
    (hL0 : constantCoeff L = 0)
    (hL : subst L (exp R) = permExcedanceCycleEGF (IsRCyclePerm r) x 1) :
    marked x r s (fun c => c = k) =
      markedCycle x r ^ s * ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  induction s generalizing k with
  | zero => simpa using unmarked_fixed x r hr L hL0 (log_derivative x r hr L hL0 hL) k
  | succ s ih =>
    obtain _ | k := k
    · omega
    rw [step x r s hr _ (fun c => c = k) (fun _ => by simp),
      ih k (by omega), Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

private lemma markedCycle_eq (r : ℕ) (hr : 2 ≤ r) :
    markedCycle x r = C x * (C ((((r - 1).factorial : ℚ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) * X ^ (r - 1)) := by
  have h := congrArg (coeff r) (circularRCyclePermEGF_eq x r hr)
  rw [coeff_permExcedanceCycleEGF, coeff_C_mul_X_pow, ite_eq_left rfl] at h
  have he := congrArg (fun v : R => (r.factorial : ℚ) • v) h
  simp only [smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r) :
    (r.factorial : ℚ) ≠ 0), and_true, one_pow, mul_one] at he
  rw [markedCycle, cycWeightSum, he, ← mul_smul_comm, map_mul, mul_assoc]

end UniformCycles

/-- **Derivative formula for $r$-cycle permutations with $k$ cycles and separated first points.**
Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r, s, k$ be natural numbers
with $r \ge 2$ and $s \le k$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$
for its number of excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its number of
cycles, fixed points included, and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Call
$\sigma$ an $r$-cycle permutation when every cycle of $\sigma$, fixed points included, has exactly
$r$ elements, and say that its first $s$ points are separated when the points $i < \min(s, n)$
lie in pairwise distinct cycles. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the $r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F(u)$ be the same series
with the inner sum restricted to those $\sigma$ with $c(\sigma) = k$ whose first $s$ points are
separated. If $L \in R[[u]]$ has zero constant term and $\exp(L) = A^{(r)}(x,u)$, where $\exp$ of
a series with zero constant term is its substitution into the exponential series, then the
$s$-th derivative of $F$ with respect to $u$ is
$$F^{(s)}(u) = x^s \left(\frac{A_{r-1}(x)\, u^{r-1}}{(r-1)!}\right)^s \frac{L^{k-s}}{(k-s)!}.$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 28 (`jis-2025-25.5.7-thm-28`). -/
public theorem rCyclePermEGF_firstPoints_cycleCount_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (r s k : ℕ) (hr : 2 ≤ r) (hk : s ≤ k)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) = permExcedanceCycleEGF (IsRCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
            cycleQuotientCount σ = k) x 1) =
      PowerSeries.C (x ^ s) *
        (PowerSeries.C ((((r - 1).factorial : ℚ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) *
          PowerSeries.X ^ (r - 1)) ^ s *
        ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  have h := UniformCycles.fixed x r s k (by omega) hk L hL0 hL
  rw [UniformCycles.markedCycle_eq x r hr, mul_pow, ← map_pow] at h
  exact h

end MetaMathlibExt
