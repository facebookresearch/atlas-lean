/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Excedance generating functions with a prescribed number of cycles

This module proves `exp_circularPermEGF_eq_permEGF`, that the exponential of the circular
permutation series is the series of all permutations, and `permEGF_cycleCount_eq`, which gives
the series
`permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1` restricted to
permutations with `k` cycles as `L ^ k / k!` for any exponential logarithm `L` of the
full series. Pointing at the cycle containing the largest point gives a differential
equation relating the fixed-count series to the cycle series, whose unique solution is
the divided power of the cycle series; the logarithm then identifies any exponential
logarithm of the full series with the cycle series. The proof uses a private auxiliary
series `cycleEGF`.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorem 6 (`jis-2025-25.5.7-thm-6`) and Corollary 43
  (`jis-2025-25.5.7-cor-43`).
-/

namespace MetaMathlibExt

/-- Cycle exponential generating function: the excedance generating function restricted to
circular permutations (single-cycle permutations of a positive number of points). -/
private noncomputable def cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries R :=
  permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1

/-- For $x$ in a semiring and $n$ a natural number, the sum of $x^{e(σ)}$ over permutations
of $\{0,\ldots,n-1\}$ consisting of a single cycle, where $e(σ)$ counts points $i$ with
$σ(i)>i$. The sum is empty if $n=0$. -/
@[expose] public noncomputable def cycWeightSum {R : Type*} [Semiring R] (x : R) (n : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter
    (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j),
    x ^ excedanceCount n σ

/-- Total excedance weight of the permutations of `n` points with exactly `k` cycles. -/
private noncomputable def kCycWeightSum {R : Type*} [CommRing R] (x : R) (n k : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter
    (fun σ : Equiv.Perm (Fin n) => cycleQuotientCount σ = k),
    x ^ excedanceCount n σ

private theorem coeff_cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n : ℕ) :
    PowerSeries.coeff n (cycleEGF x) = ((n.factorial : ℚ)⁻¹) • cycWeightSum x n := by
  rw [cycleEGF, coeff_permExcedanceCycleEGF]
  simp only [cycWeightSum, one_pow, mul_one]

private theorem coeff_kCyc {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n k : ℕ) :
    PowerSeries.coeff n
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1) =
      ((n.factorial : ℚ)⁻¹) • kCycWeightSum x n k := by
  rw [coeff_permExcedanceCycleEGF]
  simp only [kCycWeightSum, one_pow, mul_one]

private theorem coeff_full {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n : ℕ) :
    PowerSeries.coeff n (permExcedanceCycleEGF (fun _ _ => True) x 1) =
      ((n.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ := by
  rw [coeff_permExcedanceCycleEGF]
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial), one_pow, mul_one]

private theorem logOf_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0) :
    PowerSeries.logOf (PowerSeries.subst L (PowerSeries.exp R)) = L := by
  have hsubst : PowerSeries.HasSubst L :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  rw [PowerSeries.logOf_eq]
  have hsub : PowerSeries.subst L (PowerSeries.exp R) - 1 =
      PowerSeries.subst L (PowerSeries.exp R - 1) := by
    rw [PowerSeries.subst_sub hsubst]
    simp [← PowerSeries.coe_substAlgHom hsubst]
  rw [hsub, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.exp_sub_one (A := R)) hsubst]
  rw [PowerSeries.subst_log_exp_sub_one R, PowerSeries.subst_X hsubst]

private theorem permEGF_zeroCycles {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 0) x 1 = 1 := by
  classical
  ext n
  rw [coeff_permExcedanceCycleEGF]
  cases n with
  | zero =>
    have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
    have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by
      rw [cycleQuotientCount_eq]
      simp
    simp only [Finset.univ_unique, Finset.filter_singleton]
    simp [he, hc]
  | succ n =>
    have hcard : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (n + 1)) => cycleQuotientCount σ = 0)).card = 0 := by
      rw [← Fintype.card_subtype]
      simpa only [cycleQuotientCount_eq, Nat.stirlingFirst_succ_zero] using
        card_perm_cycleCount_eq_stirlingFirst (n + 1) 0
    rw [Finset.card_eq_zero.mp hcard]
    simp

-- Working with the orbit rather than the support also accounts for fixed points.
/-- The cycle of `x` under `p`, including `x` even when it is fixed. -/
@[expose] public noncomputable def orbitFinset {α : Type*} [Fintype α] (p : Equiv.Perm α) (x : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (p.SameCycle x)

/-- An element belongs to the orbit finset exactly when it is in the same cycle. -/
public theorem mem_orbitFinset {α : Type*} [Fintype α] {p : Equiv.Perm α} {x y : α} :
    y ∈ orbitFinset p x ↔ p.SameCycle x y := by
  classical
  simp [orbitFinset]

private theorem orbitFinset_map {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (p : Equiv.Perm α) (q : Equiv.Perm β) (he : ∀ x, e (p x) = q (e x))
    (x : α) :
    (orbitFinset p x).map e = orbitFinset q (e x) := by
  have hpow (k : ℕ) (y : α) : e ((p ^ k) y) = (q ^ k) (e y) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', Equiv.Perm.mul_apply, he, ih]
  ext y
  simp only [Finset.mem_map, mem_orbitFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := hz.exists_nat_pow_eq
    exact ⟨(k : ℤ), by rw [zpow_natCast, ← hpow, hk]⟩
  · intro hy
    obtain ⟨k, hk⟩ := hy.exists_nat_pow_eq
    exact ⟨(p ^ k) x, ⟨(k : ℤ), by rw [zpow_natCast]⟩, (hpow k x).trans hk⟩

private noncomputable def blockLabel {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => p.SameCycle (Fin.last n) x.castSucc

private theorem markedBlock_label {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    insert (Fin.last n) ((blockLabel p).map Fin.castSuccEmb) =
      orbitFinset p (Fin.last n) := by
  ext x
  refine Fin.lastCases ?_ (fun y => ?_) x
  · exact iff_of_true (Finset.mem_insert_self _ _)
      (mem_orbitFinset.mpr (Equiv.Perm.SameCycle.refl _ _))
  · classical
    simp [blockLabel, mem_orbitFinset, Fin.castSucc_ne_last]

-- Increasing relabeling preserves comparisons, and each block acts trivially on the other.
/-- Combine permutations on a set and its complement by relabelling each in increasing order. -/
@[expose] public noncomputable def spliceBlocks {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) : Equiv.Perm (Fin N) :=
  p.viaEmbedding (s.orderEmbOfFin ha).toEmbedding *
    q.viaEmbedding (sᶜ.orderEmbOfFin hb).toEmbedding

private theorem spliceBlocks_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x : Fin a) :
    spliceBlocks s ha hb p q (s.orderEmbOfFin ha x) = s.orderEmbOfFin ha (p x) := by
  have hx : s.orderEmbOfFin ha x ∉
      Set.range (sᶜ.orderEmbOfFin hb).toEmbedding := by
    change s.orderEmbOfFin ha x ∉ Set.range (sᶜ.orderEmbOfFin hb)
    simp [Finset.orderEmbOfFin_mem]
  rw [spliceBlocks, Equiv.Perm.mul_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
  exact Equiv.Perm.viaEmbedding_apply _ _ _

private theorem spliceBlocks_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x : Fin b) :
    spliceBlocks s ha hb p q (sᶜ.orderEmbOfFin hb x) = sᶜ.orderEmbOfFin hb (q x) := by
  have hx : sᶜ.orderEmbOfFin hb (q x) ∉
      Set.range (s.orderEmbOfFin ha).toEmbedding := by
    change sᶜ.orderEmbOfFin hb (q x) ∉ Set.range (s.orderEmbOfFin ha)
    simpa using (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem sᶜ hb (q x)))
  rw [spliceBlocks, Equiv.Perm.mul_apply]
  have he := Equiv.Perm.viaEmbedding_apply q (sᶜ.orderEmbOfFin hb).toEmbedding x
  rw [show q.viaEmbedding (sᶜ.orderEmbOfFin hb).toEmbedding (sᶜ.orderEmbOfFin hb x) =
    sᶜ.orderEmbOfFin hb (q x) from he]
  exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx

/-- The number of excedances is additive under splicing in increasing order. -/
public theorem spliceBlocks_excedances {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) :
    excedanceCount N (spliceBlocks s ha hb p q) =
      excedanceCount a p + excedanceCount b q := by
  classical
  let e := s.orderEmbOfFin ha
  let f := sᶜ.orderEmbOfFin hb
  let ep := (Finset.univ.filter fun x : Fin a => x < p x).map e.toEmbedding
  let eq := (Finset.univ.filter fun x : Fin b => x < q x).map f.toEmbedding
  have he (y : Fin a) : e y ∈ ep ↔ y < p y := by simp [ep]
  have hf (y : Fin b) : f y ∈ eq ↔ y < q y := by simp [eq]
  have hp {x : Fin N} : x ∈ ep → x ∈ s := by
    intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact s.orderEmbOfFin_mem ha y
  have hq {x : Fin N} : x ∈ eq → x ∉ s := by
    intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem sᶜ hb y)
  have hex : (Finset.univ.filter fun x => x < spliceBlocks s ha hb p q x) = ep ∪ eq := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hx : x ∈ s
    · obtain ⟨y, rfl⟩ : x ∈ Set.range e := by simpa [e] using hx
      rw [or_iff_left (fun h => hq h hx), he]
      change e y < spliceBlocks s ha hb p q (s.orderEmbOfFin ha y) ↔ _
      rw [spliceBlocks_left]
      exact e.lt_iff_lt
    · obtain ⟨y, rfl⟩ : x ∈ Set.range f := by simpa [f] using hx
      rw [or_iff_right (fun h => hx (hp h)), hf]
      change f y < spliceBlocks s ha hb p q (sᶜ.orderEmbOfFin hb y) ↔ _
      rw [spliceBlocks_right]
      exact f.lt_iff_lt
  symm
  simp only [excedanceCount, hex]
  have hd : Disjoint ep eq := Finset.disjoint_left.2 (fun _ hp' hq' => hq hq' (hp hp'))
  rw [Finset.card_union_of_disjoint hd]
  simp [ep, eq]

private theorem spliceBlocks_orbit_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x : Fin a) :
    (orbitFinset p x).map (s.orderEmbOfFin ha).toEmbedding =
      orbitFinset (spliceBlocks s ha hb p q) (s.orderEmbOfFin ha x) :=
  orbitFinset_map _ p _ (fun y => (spliceBlocks_left s ha hb p q y).symm) x

/-- The increasing embedding into the complement sends each orbit of the second permutation
to the corresponding orbit of the splice. -/
public theorem spliceBlocks_orbit_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x : Fin b) :
    (orbitFinset q x).map (sᶜ.orderEmbOfFin hb).toEmbedding =
      orbitFinset (spliceBlocks s ha hb p q) (sᶜ.orderEmbOfFin hb x) :=
  orbitFinset_map _ q _ (fun y => (spliceBlocks_right s ha hb p q y).symm) x

/-- The orbit of a point in the first block is that entire block exactly when all points
of the first permutation lie in one cycle. -/
public theorem spliceBlocks_orbit_eq_iff {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) {x : Fin N} (hx : x ∈ s) :
    orbitFinset (spliceBlocks s ha hb p q) x = s ↔ ∀ y z, p.SameCycle y z := by
  obtain ⟨u, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
  rw [← spliceBlocks_orbit_left s ha hb p q u]
  constructor
  · intro h y z
    have hall (w : Fin a) : p.SameCycle u w := by
      have hw : s.orderEmbOfFin ha w ∈
          (orbitFinset p u).map (s.orderEmbOfFin ha).toEmbedding := by
        rw [h]
        exact s.orderEmbOfFin_mem ha w
      obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp hw
      have hvw' : v = w := (s.orderEmbOfFin ha).injective hvw
      simpa [hvw', mem_orbitFinset] using hv
    exact (hall y).symm.trans (hall z)
  · intro h
    have huniv : orbitFinset p u = Finset.univ :=
      Finset.eq_univ_of_forall fun y => mem_orbitFinset.mpr (h u y)
    rw [huniv, Finset.map_orderEmbOfFin_univ]

/-- Restrict a permutation to an invariant block and relabel it in increasing order. -/
@[expose] public noncomputable def restrictBlock {N a : ℕ} (s : Finset (Fin N)) (ha : s.card = a)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ x, σ x ∈ s ↔ x ∈ s) : Equiv.Perm (Fin a) :=
  (s.orderIsoOfFin ha).symm.toEquiv.permCongr (σ.subtypePerm hσ)

private theorem restrictBlock_apply {N a : ℕ} (s : Finset (Fin N)) (ha : s.card = a)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ x, σ x ∈ s ↔ x ∈ s) (x : Fin a) :
    s.orderEmbOfFin ha (restrictBlock s ha σ hσ x) = σ (s.orderEmbOfFin ha x) := by
  change (↑((s.orderIsoOfFin ha) ((s.orderIsoOfFin ha).symm
    ((σ.subtypePerm hσ) ((s.orderIsoOfFin ha) x)))) : Fin N) = _
  simp

/-- For fixed blocks, the splice determines both permutations. -/
public theorem spliceBlocks_injective {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) :
    Function.Injective fun pq : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) =>
      spliceBlocks s ha hb pq.1 pq.2 := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ h
  change spliceBlocks s ha hb p q = spliceBlocks s ha hb p' q' at h
  apply Prod.ext
  · apply Equiv.ext
    intro x
    apply (s.orderEmbOfFin ha).injective
    rw [← spliceBlocks_left s ha hb p q, ← spliceBlocks_left s ha hb p' q', h]
  · apply Equiv.ext
    intro x
    apply (sᶜ.orderEmbOfFin hb).injective
    rw [← spliceBlocks_right s ha hb p q, ← spliceBlocks_right s ha hb p' q', h]

/-- Splicing the restrictions to an invariant set and its complement recovers the permutation. -/
public theorem spliceBlocks_restrictBlock {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ x, σ x ∈ s ↔ x ∈ s) :
    spliceBlocks s ha hb (restrictBlock s ha σ hσ)
      (restrictBlock sᶜ hb σ (fun x => by
        simpa only [Finset.mem_compl] using not_congr (hσ x))) =
      σ := by
  ext x
  by_cases hx : x ∈ s
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
    rw [spliceBlocks_left, restrictBlock_apply]
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hx
    rw [spliceBlocks_right, restrictBlock_apply]

private theorem splice_sameCycle_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u v : Fin a) :
    (spliceBlocks s ha hb p q).SameCycle (s.orderEmbOfFin ha u)
        (s.orderEmbOfFin ha v) ↔
      p.SameCycle u v := by
  rw [← mem_orbitFinset, ← spliceBlocks_orbit_left, ← mem_orbitFinset]
  exact Finset.mem_map' _

/-- The increasing embedding into the complement preserves and reflects the cycle relation. -/
public theorem splice_sameCycle_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u v : Fin b) :
    (spliceBlocks s ha hb p q).SameCycle (sᶜ.orderEmbOfFin hb u)
        (sᶜ.orderEmbOfFin hb v) ↔
      q.SameCycle u v := by
  rw [← mem_orbitFinset, ← spliceBlocks_orbit_right, ← mem_orbitFinset]
  exact Finset.mem_map' _

private theorem splice_not_sameCycle {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u : Fin a) (v : Fin b) :
    ¬(spliceBlocks s ha hb p q).SameCycle (s.orderEmbOfFin ha u) (sᶜ.orderEmbOfFin hb v) := by
  rw [← mem_orbitFinset, ← spliceBlocks_orbit_left, Finset.mem_map]
  rintro ⟨w, _, hw⟩
  exact Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem hb v) (hw ▸ s.orderEmbOfFin_mem ha w)

private noncomputable def spliceQuotientEquiv {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) :
    Quotient (Equiv.Perm.SameCycle.setoid p) ⊕ Quotient (Equiv.Perm.SameCycle.setoid q) ≃
      Quotient (Equiv.Perm.SameCycle.setoid (spliceBlocks s ha hb p q)) := by
  refine Equiv.ofBijective (Sum.elim
    (Quotient.map (s.orderEmbOfFin ha) fun u v => (splice_sameCycle_left s ha hb p q u v).mpr)
    (Quotient.map (sᶜ.orderEmbOfFin hb) fun u v =>
      (splice_sameCycle_right s ha hb p q u v).mpr)) ⟨?_, ?_⟩
  · rintro (⟨⟨u⟩⟩ | ⟨⟨u⟩⟩) (⟨⟨v⟩⟩ | ⟨⟨v⟩⟩) h
    · exact congrArg Sum.inl (Quotient.sound
        ((splice_sameCycle_left s ha hb p q u v).mp (Quotient.exact h)))
    · exact (splice_not_sameCycle s ha hb p q u v (Quotient.exact h)).elim
    · exact (splice_not_sameCycle s ha hb p q v u (Quotient.exact h.symm)).elim
    · exact congrArg Sum.inr (Quotient.sound
        ((splice_sameCycle_right s ha hb p q u v).mp (Quotient.exact h)))
  · rintro ⟨x⟩
    by_cases hx : x ∈ s
    · obtain ⟨u, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
      exact ⟨Sum.inl (Quotient.mk _ u), rfl⟩
    · obtain ⟨u, rfl⟩ : x ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hx
      exact ⟨Sum.inr (Quotient.mk _ u), rfl⟩

/-- Splicing adds the numbers of cycles, including fixed points. -/
public theorem cycleQuotientCount_splice {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) :
    cycleQuotientCount (spliceBlocks s ha hb p q) =
      cycleQuotientCount p + cycleQuotientCount q := by
  simp only [cycleQuotientCount]
  rw [← Nat.card_congr (spliceQuotientEquiv s ha hb p q), Nat.card_sum]

/-- A permutation of a nonempty finite ordinal with all points in the same cycle has one cycle. -/
public theorem cycleQuotientCount_circular {m : ℕ} (p : Equiv.Perm (Fin m))
    (hm : 0 < m) (hp : ∀ x y, p.SameCycle x y) : cycleQuotientCount p = 1 := by
  simp only [cycleQuotientCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quotient.mk _ ⟨0, hm⟩⟩⟩
  intro r t
  refine Quotient.inductionOn₂ r t ?_
  intro x y
  exact Quotient.sound (hp x y)

private abbrev KCycPerm (n k : ℕ) :=
  {σ : Equiv.Perm (Fin n) // cycleQuotientCount σ = k}

private abbrev CircPerm (n : ℕ) :=
  {p : Equiv.Perm (Fin n) // 0 < n ∧ ∀ x y, p.SameCycle x y}

private abbrev CycleCase (n k : ℕ) :=
  Σ j : ↥(Finset.range (n + 1)),
    ↥((Finset.univ : Finset (Fin n)).powersetCard j.val) ×
    (CircPerm (j.val + 1) × KCycPerm (n - j.val) k)

private theorem card_insert_last {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j)) :
    (insert (Fin.last n) (t.val.map Fin.castSuccEmb)).card = j + 1 := by
  rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
    (Finset.mem_powersetCard.mp t.property).2]

private theorem card_compl_insert_last {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j)) :
    (insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.card = n - j := by
  rw [Finset.card_compl, Fintype.card_fin, card_insert_last, Nat.add_sub_add_right]

private noncomputable def joinChoice {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j))) :
    Equiv.Perm (Fin (n + 1)) :=
  spliceBlocks _ (card_insert_last t) (card_compl_insert_last t) p q

private theorem joinChoice_orbit {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j)))
    (hp : ∀ x y, p.SameCycle x y) :
    orbitFinset (joinChoice t p q) (Fin.last n) =
      insert (Fin.last n) (t.val.map Fin.castSuccEmb) :=
  (spliceBlocks_orbit_eq_iff _ _ _ p q (Finset.mem_insert_self _ _)).mpr hp

private theorem joinChoice_cycles {n j k : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j)))
    (hp : ∀ x y, p.SameCycle x y) (hq : cycleQuotientCount q = k) :
    cycleQuotientCount (joinChoice t p q) = k + 1 := by
  rw [joinChoice, cycleQuotientCount_splice,
    cycleQuotientCount_circular p (Nat.succ_pos j) hp, hq, add_comm]

private theorem joinChoice_excedances {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j))) :
    excedanceCount (n + 1) (joinChoice t p q) =
      excedanceCount (j + 1) p + excedanceCount (n - j) q :=
  spliceBlocks_excedances _ _ _ p q

private noncomputable def joinCase {n k : ℕ} (c : CycleCase n k) :
    KCycPerm (n + 1) (k + 1) :=
  ⟨joinChoice c.2.1 c.2.2.1.val c.2.2.2.val,
    joinChoice_cycles _ _ _ c.2.2.1.property.2 c.2.2.2.property⟩

private theorem joinChoice_label_injective {n j l : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (u : ↥((Finset.univ : Finset (Fin n)).powersetCard l))
    (p : Equiv.Perm (Fin (j + 1)))
    (q : Equiv.Perm (Fin (n - j))) (p' : Equiv.Perm (Fin (l + 1)))
    (q' : Equiv.Perm (Fin (n - l))) (hp : ∀ x y, p.SameCycle x y)
    (hp' : ∀ x y, p'.SameCycle x y)
    (h : joinChoice t p q = joinChoice u p' q') : t.val = u.val := by
  have hblock := joinChoice_orbit t p q hp
  rw [h, joinChoice_orbit u p' q' hp'] at hblock
  ext i
  simpa [Fin.castSucc_ne_last] using (Finset.ext_iff.mp hblock i.castSucc).symm

private theorem joinChoice_injective {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p p' : Equiv.Perm (Fin (j + 1))) (q q' : Equiv.Perm (Fin (n - j)))
    (h : joinChoice t p q = joinChoice t p' q') : (p, q) = (p', q') :=
  spliceBlocks_injective _ _ _ h

private theorem joinCase_injective (n k : ℕ) :
    Function.Injective (joinCase (n := n) (k := k)) := by
  rintro ⟨j, t, p, q⟩ ⟨j', t', p', q'⟩ h
  have hval : joinChoice t p.val q.val = joinChoice t' p'.val q'.val := congrArg Subtype.val h
  clear h
  have ht : t.val = t'.val :=
    joinChoice_label_injective t t' p.val q.val p'.val q'.val p.property.2
      p'.property.2 hval
  have hj : j = j' := Subtype.ext
    ((Finset.mem_powersetCard.mp t.property).2.symm.trans
      ((congrArg Finset.card ht).trans (Finset.mem_powersetCard.mp t'.property).2))
  subst j'
  obtain rfl : t = t' := Subtype.ext ht
  obtain ⟨hp, hq⟩ := Prod.ext_iff.mp (joinChoice_injective _ _ _ _ _ hval)
  clear hval
  obtain rfl : p = p' := Subtype.ext hp
  obtain rfl : q = q' := Subtype.ext hq
  rfl

private theorem joinCase_surjective (n k : ℕ) :
    Function.Surjective (joinCase (n := n) (k := k)) := by
  rintro ⟨σ, hσ⟩
  let j : ↥(Finset.range (n + 1)) := ⟨(blockLabel σ).card, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (blockLabel σ)))⟩
  let t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val) :=
    ⟨blockLabel σ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  let s := insert (Fin.last n) (t.val.map Fin.castSuccEmb)
  have hs : s = orbitFinset σ (Fin.last n) := markedBlock_label σ
  have hpres (x : Fin (n + 1)) : σ x ∈ s ↔ x ∈ s := by
    rw [hs, mem_orbitFinset, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]
  let p := restrictBlock s (card_insert_last t) σ hpres
  let q := restrictBlock sᶜ (card_compl_insert_last t) σ (fun x =>
    by simpa only [Finset.mem_compl] using not_congr (hpres x))
  have hjoin : joinChoice t p q = σ := spliceBlocks_restrictBlock s _ _ σ hpres
  have hp : ∀ x y, p.SameCycle x y :=
    (spliceBlocks_orbit_eq_iff s _ _ p q (Finset.mem_insert_self _ _)).mp
      ((congrArg (orbitFinset · (Fin.last n)) hjoin).trans hs.symm)
  have hq : cycleQuotientCount q = k := by
    rw [← hjoin, joinChoice_cycles t p q hp rfl] at hσ
    exact Nat.succ.inj hσ
  exact ⟨⟨j, t, ⟨p, Nat.succ_pos _, hp⟩, ⟨q, hq⟩⟩, Subtype.ext hjoin⟩

private noncomputable def joinEquiv (n k : ℕ) :
    CycleCase n k ≃ KCycPerm (n + 1) (k + 1) :=
  Equiv.ofBijective joinCase ⟨joinCase_injective n k, joinCase_surjective n k⟩

private theorem pointing_identity {R : Type*} [CommRing R] (x : R) (n k : ℕ) :
    kCycWeightSum x (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (cycWeightSum x (j + 1) * kCycWeightSum x (n - j) k) := by
  have hC (m : ℕ) : cycWeightSum x m = ∑ p : CircPerm m, x ^ excedanceCount m p.val :=
    Finset.sum_subtype _ (by simp) _
  have hK (m l : ℕ) : kCycWeightSum x m l = ∑ q : KCycPerm m l, x ^ excedanceCount m q.val :=
    Finset.sum_subtype _ (by simp) _
  rw [hK, ← (joinEquiv n k).sum_comp, Fintype.sum_sigma,
    ← Finset.sum_coe_sort (Finset.range (n + 1)) fun j =>
      (n.choose j : R) * (cycWeightSum x (j + 1) * kCycWeightSum x (n - j) k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hweight (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val)) :
      ∑ pq : CircPerm (j.val + 1) × KCycPerm (n - j.val) k,
        x ^ excedanceCount (n + 1) (joinEquiv n k ⟨j, t, pq⟩).val =
      cycWeightSum x (j.val + 1) * kCycWeightSum x (n - j.val) k := by
    rw [hC, hK, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun pq _ => ?_
    rw [← pow_add, ← joinChoice_excedances t]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun t _ => hweight t]
  simp

private theorem constantCoeff_cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    PowerSeries.constantCoeff (cycleEGF x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_cycleEGF]
  simp only [cycWeightSum]
  have hempty : Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 0) => 0 < 0 ∧ ∀ i j, σ.SameCycle i j) = ∅ :=
    Finset.filter_false_of_mem (fun σ _ => by simp)
  rw [hempty]
  simp

private theorem cycleQuotientCount_le (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    cycleQuotientCount σ ≤ n := by
  unfold cycleQuotientCount
  calc Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))
      ≤ Nat.card (Fin n) :=
        Nat.card_le_card_of_surjective _ Quotient.mk_surjective
    _ = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem coeff_kCyc_of_lt {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1) = 0 := by
  rw [coeff_kCyc, kCycWeightSum, Finset.filter_false_of_mem
    fun σ _ => ((cycleQuotientCount_le n σ).trans_lt h).ne]
  simp

private theorem constantCoeff_kCyc_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (k : ℕ) :
    PowerSeries.constantCoeff
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = (k + 1)) x 1) =
      0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_kCyc_of_lt x k.succ_pos]

private theorem constantCoeff_pow_cycleEGF_succ {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (k : ℕ) :
    PowerSeries.constantCoeff
        (((((k + 1).factorial : ℚ)⁻¹) • (cycleEGF x) ^ (k + 1) :
          PowerSeries R)) = 0 := by
  rw [PowerSeries.constantCoeff_smul]
  have hC : PowerSeries.constantCoeff ((cycleEGF x) ^ (k + 1)) = 0 := by
    rw [map_pow, constantCoeff_cycleEGF, zero_pow (Nat.succ_ne_zero k)]
  rw [hC, smul_zero]

private theorem derivative_kCyc {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    (k : ℕ) :
    PowerSeries.derivative
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = (k + 1)) x 1) =
      PowerSeries.derivative (cycleEGF x) *
        permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1 := by
  ext n
  have hscalar : ∀ j ≤ n,
      (((n + 1).factorial : ℚ)⁻¹ * (n.choose j : ℚ) * ((n + 1 : ℕ) : ℚ)) =
        (((j + 1).factorial : ℚ)⁻¹ * ((j + 1 : ℕ) : ℚ) *
        (((n - j).factorial : ℚ))⁻¹) := by
    intro j hj
    rw [Nat.cast_choose ℚ hj, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (PowerSeries.derivative (cycleEGF x)) *
        PowerSeries.coeff b
          (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1)) n,
    coeff_kCyc _ _ (k + 1)]
  simp only [PowerSeries.coeff_derivative, coeff_cycleEGF, coeff_kCyc,
    Algebra.smul_def]
  rw [pointing_identity x n k, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hsR := congrArg (algebraMap ℚ R)
    (hscalar j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  simp only [map_mul, map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one] at hsR
  linear_combination
    (cycWeightSum x (j + 1) * kCycWeightSum x (n - j) k) * hsR

private theorem kCyc_eq_pow {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (k : ℕ) :
    permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • (cycleEGF x) ^ k := by
  induction k with
  | zero => simpa using permEGF_zeroCycles x
  | succ k ih =>
    change permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = (k + 1)) x 1 =
      (((k + 1).factorial : ℚ)⁻¹) • (cycleEGF x) ^ (k + 1)
    have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
    apply PowerSeries.derivative.ext
    · rw [derivative_kCyc, ih, map_rat_smul (PowerSeries.derivative (R := R)),
        PowerSeries.derivative_pow, Nat.add_sub_cancel]
      have hscal : (k.factorial : ℚ)⁻¹ = ((k + 1).factorial : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      have hsR := congrArg (algebraMap ℚ (PowerSeries R)) hscal
      simp only [map_mul, map_natCast] at hsR
      rw [Algebra.smul_def, Algebra.smul_def]
      linear_combination
        (PowerSeries.derivative (cycleEGF x) * (cycleEGF x) ^ k) * hsR
    · rw [constantCoeff_kCyc_succ, constantCoeff_pow_cycleEGF_succ]

private theorem subst_cycleEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.subst (cycleEGF x) (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  have hC0 : PowerSeries.constantCoeff (cycleEGF x) = 0 := constantCoeff_cycleEGF x
  have hsubst : PowerSeries.HasSubst (cycleEGF x) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hC0
  have hterm : ∀ (n d : ℕ), PowerSeries.coeff d (PowerSeries.exp R) •
      PowerSeries.coeff n ((cycleEGF x) ^ d) =
      PowerSeries.coeff n
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = d) x 1) := by
    intro n d
    have h := congrArg (PowerSeries.coeff n) (kCyc_eq_pow x d)
    rw [PowerSeries.coeff_smul] at h
    rw [PowerSeries.coeff_exp, h]
    simp only [smul_eq_mul, Algebra.smul_def, one_div]
  ext n
  rw [PowerSeries.coeff_subst' hsubst, coeff_full]
  simp only [hterm]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _
    (Function.support_subset_iff'.mpr fun d hd => coeff_kCyc_of_lt x (by simpa using hd))]
  simp only [coeff_kCyc, Algebra.smul_def]
  rw [← Finset.mul_sum]
  congr 1
  simp only [kCycWeightSum]
  rw [Finset.sum_fiberwise_of_maps_to (fun σ _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (cycleQuotientCount_le n σ)))]

/-- **Logarithm of the Eulerian generating function.** Let $R$ be a commutative $\mathbb{Q}$-algebra
and $x \in R$, and work with formal power series in $u$ over $R$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (points $i$ with $\sigma(i) > i$), and let $S_n$ be the
set of permutations of $\{0, \dots, n-1\}$. Let
$A(x,u) = \sum_{n \ge 0} \sum_{\sigma \in S_n} x^{e(\sigma)} u^n/n!$ be the exponential generating
function of excedances over all permutations, and let $C(x,u)$ be the same sum restricted to
circular permutations, that is, to the permutations of $n \ge 1$ points that consist of a single
cycle. Then $\exp C(x,u) = A(x,u)$, that is, $C(x,u) = \ln A(x,u)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 6 (`jis-2025-25.5.7-thm-6`). -/
public theorem exp_circularPermEGF_eq_permEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  simpa only [cycleEGF] using subst_cycleEGF_eq x

/-- **Excedance generating function of permutations with $k$ cycles.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x \in R$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let
$e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ the number of cycles of
$\sigma$, fixed points included. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and for $k \ge 0$ let $A_k(x,u)$ be the
same series with the inner sum restricted to the $\sigma$ with $c(\sigma) = k$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A(x,u)$, where
$\exp(F) = \sum_{m \ge 0} F^m/m!$, then $A_k(x,u) = L^k/k!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 43 (`jis-2025-25.5.7-cor-43`). -/
public theorem permEGF_cycleCount_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (k : ℕ) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1 = ((k.factorial : ℚ)⁻¹) • L ^ k
    := by
  have hC0 : PowerSeries.constantCoeff (cycleEGF x) = 0 := constantCoeff_cycleEGF x
  have hLC : L = cycleEGF x := by
    have e1 := logOf_subst_exp L hL0
    have e2 := logOf_subst_exp (cycleEGF x) hC0
    rw [hL] at e1
    rw [subst_cycleEGF_eq] at e2
    exact e1.symm.trans e2
  rw [hLC]
  exact kCyc_eq_pow x k

end MetaMathlibExt
