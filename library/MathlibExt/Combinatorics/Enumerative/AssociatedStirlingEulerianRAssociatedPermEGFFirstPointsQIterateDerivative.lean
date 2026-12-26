/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.RCyclePermCount
public import MathlibExt.Combinatorics.FixedPointFreeInvolutionWeights
public import MathlibExt.Combinatorics.UniformCycleLengthSeries
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionExcedanceCycleSum
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointFreeInvolutionEGFQEqExp
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Marked cycles of length greater than a prescribed bound

`MetaMathlibExt.rAssociatedPermEGF_firstPoints_q_iterate_derivative` follows by removing
the cycle of the last marked point and increasingly relabelling the remaining points.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem long_iff {r n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRAssociatedCyclePerm r n σ ↔
      ∀ i : Fin n, r < (Finset.univ.filter (σ.SameCycle i)).card := by
  have key : ∀ i, σ i ≠ i →
      Finset.univ.filter (σ.SameCycle i) = (σ.cycleOf i).supportFinset := by
    intro i hi
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.Perm.mem_supportFinset_cycleOf_iff]
    exact ⟨fun h => ⟨h, Equiv.Perm.mem_supportFinset_iff.mpr hi⟩, fun h => h.1⟩
  have fixed : ∀ i, σ i = i → Finset.univ.filter (σ.SameCycle i) = {i} := by
    intro i hi
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact (h.eq_of_left hi).symm
    · rintro rfl
      exact Equiv.Perm.SameCycle.refl σ j
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases hi : σ i = i
    · rw [fixed i hi, Finset.card_singleton]
      exact h1 i hi
    · rw [key i hi]
      apply h2
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map]
      exact ⟨σ.cycleOf i, Finset.mem_val.mpr
        (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_supportFinset_iff.mpr hi)),
        rfl⟩
  · intro h
    constructor
    · intro i hi
      have hle := h i
      rw [fixed i hi, Finset.card_singleton] at hle
      exact hle
    · intro k hk
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map] at hk
      obtain ⟨c, hc, rfl⟩ := hk
      have hc' : c ∈ σ.cycleFactorsFinset := Finset.mem_val.mp hc
      obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hca : c = σ.cycleOf a := Equiv.Perm.cycle_is_cycleOf ha hc'
      have hσa : σ a ≠ a :=
        Equiv.Perm.mem_supportFinset_iff.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc' ha)
      simp only [Function.comp_apply]
      rw [hca, ← key a hσa]
      exact h a

private theorem long_orbits {r n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRAssociatedCyclePerm r n σ ↔ ∀ i, r < (orbitFinset σ i).card := by
  classical
  have he (i : Fin n) : orbitFinset σ i = Finset.univ.filter (σ.SameCycle i) := by
    ext; simp [mem_orbitFinset]
  simp only [he, long_iff]

-- Increasing relabelling fixes every point below the mark when all of them remain.
private theorem initial_segment {N b : ℕ} (d : Fin N) (S : Finset (Fin N))
    (hb : S.card = b) (hs : ∀ i < d, i ∈ S) (u : Fin b) :
    S.orderEmbOfFin hb u < d ↔ u.val < d.val := by
  let e := S.orderEmbOfFin hb
  have fix (k : ℕ) (hk : k < d.val) : ∀ v : Fin b, (e v).val = k → v.val = k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hv
      apply le_antisymm
      · by_contra! h
        let w : Fin b := ⟨k, by omega⟩
        have hlt : e w < e v := e.strictMono (show w < v from h)
        have hw : (e w).val < k := by omega
        have := ih _ hw (by omega) w rfl
        exact (Nat.ne_of_lt hw) this.symm
      · by_contra! h
        let i : Fin N := ⟨v.val, by omega⟩
        obtain ⟨w, hw⟩ : i ∈ Set.range e := by
          simpa [e] using hs i (show i.val < d.val from h.trans hk)
        have hw' : (e w).val = v.val := by rw [hw]
        have he := ih _ h (by omega) w hw'
        have : w = v := Fin.ext he
        rw [this] at hw'
        omega
  constructor
  · intro h
    exact (fix _ h u rfl).trans_lt h
  · intro h
    let i : Fin N := ⟨u.val, by omega⟩
    obtain ⟨w, hw⟩ : i ∈ Set.range e := by
      simpa [e] using hs i h
    have he : w = u := Fin.ext (fix _ h w (by rw [hw]))
    exact (show e u = i by rw [← he, hw]) ▸ (show i < d from h)

private abbrev good (r s n : ℕ) (σ : Equiv.Perm (Fin n)) :=
  IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ

private theorem good_splice {N a b r : ℕ} (d : Fin N) (S : Finset (Fin N))
    (ha : S.card = a) (hb : Sᶜ.card = b) (hd : d ∈ S) (hs : ∀ i < d, i ∈ Sᶜ)
    (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (hp : ∀ i j, p.SameCycle i j) :
    good r (d.val + 1) N (spliceBlocks S ha hb p q) ↔ r < a ∧ good r d.val b q := by
  let σ := spliceBlocks S ha hb p q
  have ho : orbitFinset σ d = S := (spliceBlocks_orbit_eq_iff S ha hb p q hd).mpr hp
  let e := Sᶜ.orderEmbOfFin hb
  have he := initial_segment d Sᶜ hb hs
  have hcard (u : Fin b) : (orbitFinset σ (e u)).card = (orbitFinset q u).card := by
    rw [← spliceBlocks_orbit_right S ha hb p q u, Finset.card_map]
  have hsep (i : Fin N) (hi : i < d) : ¬σ.SameCycle d i := by
    rw [← mem_orbitFinset, ho]
    exact Finset.mem_compl.mp (hs i hi)
  simp only [good, long_orbits]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨ha ▸ (show r < S.card by rw [← ho]; exact h d), fun u => ?_, ?_⟩
    · rw [← hcard]; exact h _
    · intro u v hu hv huv
      exact e.injective (h' (e u) (e v) (Nat.lt_succ_of_lt ((he u).mpr hu))
        (Nat.lt_succ_of_lt ((he v).mpr hv)) ((splice_sameCycle_right S ha hb p q u v).mpr huv))
  · rintro ⟨hr, h, h'⟩
    constructor
    · intro i
      by_cases hi : i ∈ S
      · rw [(spliceBlocks_orbit_eq_iff S ha hb p q hi).mpr hp, ha]
        exact hr
      · obtain ⟨u, rfl⟩ : i ∈ Set.range e := by simpa [e] using hi
        rw [hcard]
        exact h u
    · intro i j hi hj hij
      rcases lt_or_eq_of_le (show i ≤ d by omega) with hi' | rfl
      · rcases lt_or_eq_of_le (show j ≤ d by omega) with hj' | rfl
        · obtain ⟨u, rfl⟩ : i ∈ Set.range e := by simpa [e] using hs i hi'
          obtain ⟨v, rfl⟩ : j ∈ Set.range e := by simpa [e] using hs j hj'
          exact congrArg e (h' u v ((he u).mp hi') ((he v).mp hj')
            ((splice_sameCycle_right S ha hb p q u v).mp hij))
        · exact (hsep i hi' hij.symm).elim
      · by_cases hji : j < i
        · exact (hsep j hji hij).elim
        · omega

variable {R : Type*} [CommRing R]

private noncomputable def wt (x q : R) {n : ℕ} (σ : Equiv.Perm (Fin n)) : R :=
  x ^ excedanceCount n σ * q ^ cycleQuotientCount σ

private noncomputable def total (x q : R) (r s n : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter (good r s n), wt x q σ

private abbrev circle (r j : ℕ) (p : Equiv.Perm (Fin (j + 1))) :=
  r ≤ j ∧ ∀ i k, p.SameCycle i k

private noncomputable def cycleSum (x q : R) (r j : ℕ) : R :=
  ∑ p ∈ Finset.univ.filter (circle r j), wt x q p

private noncomputable def rest {N : ℕ} (d : Fin N) (σ : Equiv.Perm (Fin N)) :=
  (orbitFinset σ d).erase d

private theorem rest_eq {N : ℕ} (d : Fin N) (σ : Equiv.Perm (Fin N))
    (t : Finset (Fin N)) (ht : d ∉ t) :
    rest d σ = t ↔ orbitFinset σ d = insert d t := by
  constructor
  · rintro rfl
    exact (Finset.insert_erase (mem_orbitFinset.mpr (Equiv.Perm.SameCycle.refl σ d))).symm
  · intro h
    simp [rest, h, ht]

-- Fix the other members of the marked cycle and sum over the two independent permutations.
private theorem fiber_sum (x q : R) {N b j : ℕ} (r : ℕ) (d : Fin N)
    (t : Finset (Fin N)) (ht : t ⊆ Finset.Ioi d) (hj : t.card = j)
    (hb : (insert d t)ᶜ.card = b) :
    ∑ σ ∈ (Finset.univ.filter (good r (d.val + 1) N)).filter (fun σ => rest d σ = t),
      wt x q σ = cycleSum x q r j * total x q r d.val b := by
  have hn : d ∉ t := fun h => lt_irrefl d (Finset.mem_Ioi.mp (ht h))
  let S := insert d t
  have ha : S.card = j + 1 := by unfold S; rw [Finset.card_insert_of_notMem hn, hj]
  have hd : d ∈ S := Finset.mem_insert_self _ _
  have hs : ∀ i < d, i ∈ Sᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hi.ne h
    · exact hi.not_gt (Finset.mem_Ioi.mp (ht h))
  unfold cycleSum total
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun pq _ => spliceBlocks S ha hb pq.1 pq.2)
  · rintro ⟨p, v⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (rest_eq d _ t hn).mpr ((spliceBlocks_orbit_eq_iff S ha hb p v hd).mpr h.1.2)⟩
    exact (good_splice d S ha hb hd hs p v h.1.2).mpr ⟨Nat.lt_succ_of_le h.1.1, h.2⟩
  · exact fun _ _ _ _ h => spliceBlocks_injective S ha hb h
  · intro σ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    have ho : orbitFinset σ d = S := (rest_eq d _ t hn).mp h.2
    have pres (i : Fin N) : σ i ∈ S ↔ i ∈ S := by
      rw [← ho, mem_orbitFinset, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]
    let p := restrictBlock S ha σ pres
    let v := restrictBlock Sᶜ hb σ (fun i => by
      simpa only [Finset.mem_compl] using not_congr (pres i))
    have he : spliceBlocks S ha hb p v = σ := spliceBlocks_restrictBlock S ha hb σ pres
    have hp := (spliceBlocks_orbit_eq_iff S ha hb p v hd).mp (by rw [he, ho])
    have hv := (good_splice (r := r) d S ha hb hd hs p v hp).mp (by rw [he]; exact h.1)
    refine ⟨(p, v), ?_, he⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨Nat.le_of_lt_succ hv.1, hp⟩, hv.2⟩
  · rintro ⟨p, v⟩ _
    simp only [wt, spliceBlocks_excedances, cycleQuotientCount_splice, pow_add]
    ring

-- Group first by the size of the remaining part of the cycle, then by its members.
private theorem recurrence (x q : R) (r s n : ℕ) :
    total x q r (s + 1) (n + s + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * cycleSum x q r j * total x q r s (n - j + s) := by
  let d : Fin (n + s + 1) := ⟨s, by omega⟩
  have hc : (Finset.Ioi d).card = n := by rw [Fin.card_Ioi]; simp [d]
  let U := Finset.univ.filter (good r (s + 1) (n + s + 1))
  have sub (σ) (h : σ ∈ U) : rest d σ ⊆ Finset.Ioi d := by
    intro i hi
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    apply Finset.mem_Ioi.mpr
    by_contra! hle
    exact hne ((Finset.mem_filter.mp h).2.2 d i (by simp [d])
      (by change i.val ≤ d.val at hle; simp [d] at hle; omega) (mem_orbitFinset.mp hmem)).symm
  have bound (σ) (h : σ ∈ U) : (rest d σ).card ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_card (sub σ h)).trans_eq hc))
  change ∑ σ ∈ U, wt x q σ = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ => (rest d σ).card) bound]
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Finset.mem_range.mp hj
  have maps (σ) (h : σ ∈ U.filter (fun σ => (rest d σ).card = j)) :
      rest d σ ∈ (Finset.Ioi d).powersetCard j := by
    obtain ⟨h, he⟩ := Finset.mem_filter.mp h
    exact Finset.mem_powersetCard.mpr ⟨sub σ h, he⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := rest d) maps]
  calc
    _ = ∑ _t ∈ (Finset.Ioi d).powersetCard j,
        cycleSum x q r j * total x q r s (n - j + s) := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨hst, hjt⟩ := Finset.mem_powersetCard.mp ht
      have hn : d ∉ t := fun h => lt_irrefl d (Finset.mem_Ioi.mp (hst h))
      have hb : (insert d t)ᶜ.card = n - j + s := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hn, hjt]
        omega
      refine Eq.trans ?_ (fiber_sum x q r d t hst hjt hb)
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext σ
      change σ ∈ (U.filter _).filter _ ↔ σ ∈ U.filter _
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2, hjt]⟩, h.2⟩⟩
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, hc, nsmul_eq_mul, mul_assoc]

private theorem sum_excedance_weight {R : Type*} [Semiring R]
    (n : ℕ) (s : Finset (Equiv.Perm (Fin n))) (x : R) :
    ∑ σ ∈ s, x ^ excedanceCount n σ =
      ∑ m ∈ Finset.range (n + 1),
        ((s.filter (fun σ => excedanceCount n σ = m)).card : R) * x ^ m := by
  classical
  symm
  calc
    _ = ∑ m ∈ Finset.range (n + 1),
        ∑ σ ∈ s.filter (fun σ => excedanceCount n σ = m), x ^ excedanceCount n σ := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (g := excedanceCount n)
      (fun σ _ => Finset.mem_range.mpr (by
        have h := Finset.card_le_card
          (Finset.filter_subset (fun i : Fin n => i < σ i) Finset.univ)
        simpa [excedanceCount] using Nat.lt_succ_of_le h))
      (fun σ => x ^ excedanceCount n σ)

private theorem circular_weight_of_polynomial {R : Type*} [CommRing R]
    (n : ℕ) (hn : 2 ≤ n) (x : R)
    (hp : (∑ m ∈ Finset.range (n + 1),
        (circularEulerian n m : Polynomial ℤ) * Polynomial.X ^ m) =
      Polynomial.X * ∑ m ∈ Finset.range n,
        (rAssociatedStirlingEulerian 0 (n - 1) m : Polynomial ℤ) * Polynomial.X ^ m) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        0 < n ∧ ∀ i j, σ.SameCycle i j), x ^ excedanceCount n σ =
      x * ∑ σ : Equiv.Perm (Fin (n - 1)), x ^ excedanceCount (n - 1) σ := by
  classical
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom R) x) hp
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_natCast] at heval
  have hperm (σ : Equiv.Perm (Fin (n - 1))) :
      IsRAssociatedCyclePerm 0 (n - 1) σ := by
    constructor
    · simp
    · intro m hm
      exact lt_trans Nat.zero_lt_one
        (Equiv.Perm.one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp hm))
  have hc := sum_excedance_weight n
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      0 < n ∧ ∀ i j, σ.SameCycle i j)) x
  have ha := sum_excedance_weight (n - 1) Finset.univ x
  have hs : n - 1 + 1 = n := by omega
  simp only [hs] at ha
  rw [hc, ha]
  simpa [circularEulerian, rAssociatedStirlingEulerian, hperm,
    Finset.filter_filter, and_assoc] using heval

private theorem eq_of_linear_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (a f g : PowerSeries R) (hf : PowerSeries.derivative f = a * f)
    (hg : PowerSeries.derivative g = a * g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  classical
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hp : PowerSeries.coeff n (a * f) = PowerSeries.coeff n (a * g) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hpn := Finset.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
      have h := congrArg (PowerSeries.coeff n) hf
      have h' := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative] at h h'
      have he : PowerSeries.coeff (n + 1) f * (n + 1) =
          PowerSeries.coeff (n + 1) g * (n + 1) := h.trans (hp.trans h'.symm)
      have hu : IsUnit (n + 1 : R) := by
        have hq : IsUnit (n + 1 : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
        simpa only [map_add, map_natCast, map_one] using hq.map (algebraMap ℚ R)
      exact hu.mul_right_cancel he

private theorem eq_subst_exp_of_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (F A : PowerSeries R) (hF : PowerSeries.constantCoeff F = 0)
    (hA : PowerSeries.constantCoeff A = 1)
    (hd : PowerSeries.derivative A = PowerSeries.derivative F * A) :
    A = PowerSeries.subst F (PowerSeries.exp R) := by
  apply eq_of_linear_derivative (PowerSeries.derivative F) A _ hd
  · rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF),
      PowerSeries.derivative_exp, mul_comm]
  · rw [hA]
    symm
    exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF
      (PowerSeries.exp R)).trans (by simp)

private theorem factorial_succ_weight {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (a : R) :
    (((n + 1).factorial : ℚ)⁻¹) • a * (n + 1) = ((n.factorial : ℚ)⁻¹) • a := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.derivative_exp R)
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_exp] at h
  simpa only [Algebra.smul_def, one_div, mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun c => c * a) h

private theorem factorial_choose_weight {R : Type*} [CommRing R] [Algebra ℚ R]
    (n j : ℕ) (hj : j ≤ n) (a b : R) :
    (((j.factorial : ℚ)⁻¹) • a) * ((((n - j).factorial : ℚ)⁻¹) • b) =
      ((n.factorial : ℚ)⁻¹) • ((n.choose j : R) * a * b) := by
  have hc : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hjf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnj : ((n - j).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - j)
  have hq : (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) := by
    field_simp
    nlinarith [hc]
  simp only [Algebra.smul_def]
  calc
    _ = algebraMap ℚ R ((j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹) * (a * b) := by
      rw [map_mul]
      ring
    _ = _ := by rw [hq, map_mul, map_natCast]; ring

private theorem cycleSum_eq (x q : R) (r j : ℕ) (hr : 1 ≤ r) :
    cycleSum x q r j = if r ≤ j then
      q * x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ else 0 := by
  by_cases h : r ≤ j
  · rw [ite_eq_left h, mul_assoc]
    have hj : 2 ≤ j + 1 := by omega
    have hw := circular_weight_of_polynomial (j + 1) hj x
      (circularEulerian_eq_eulerian.2.2 _ hj)
    rw [Nat.add_sub_cancel] at hw
    rw [← hw, Finset.mul_sum]
    unfold cycleSum
    refine Finset.sum_congr (by simp [circle, h]) ?_
    intro p hp
    have he : ∀ i k, p.SameCycle i k := (Finset.mem_filter.mp hp).2.2
    rw [wt, cycleQuotientCount_circular p (by omega) he, pow_one, mul_comm]
  · simp [cycleSum, circle, h]

variable [Algebra ℚ R]

private noncomputable def marked (x q : R) (r s : ℕ) : PowerSeries R :=
  (PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF (good r s) x q)

private noncomputable def eulerTail (x : R) (r : ℕ) : PowerSeries R :=
  permExcedanceCycleEGF (fun _ _ => True) x 1 - ∑ n ∈ Finset.range r,
    PowerSeries.C (((n.factorial : ℚ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ) * PowerSeries.X ^ n

private theorem coeff_marked (x q : R) (r s n : ℕ) :
    PowerSeries.coeff n (marked x q r s) =
      ((n.factorial : ℚ)⁻¹) • total x q r s (n + s) := by
  unfold marked
  suffices ∀ m n, PowerSeries.coeff n ((PowerSeries.derivative (R := R))^[m]
      (permExcedanceCycleEGF (good r s) x q)) =
      ((n.factorial : ℚ)⁻¹) • total x q r s (n + m) from this s n
  intro m
  induction m with
  | zero => intro i; simp [coeff_permExcedanceCycleEGF, total, wt]
  | succ m ih =>
    intro i
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih, factorial_succ_weight,
      Nat.add_right_comm i 1 m, Nat.add_assoc]

private theorem coeff_factor (x q : R) (r j : ℕ) (hr : 1 ≤ r) :
    PowerSeries.coeff j (PowerSeries.C (q * x) * eulerTail x r) =
      ((j.factorial : ℚ)⁻¹) • cycleSum x q r j := by
  rw [cycleSum_eq x q r j hr, PowerSeries.coeff_C_mul, eulerTail, map_sub,
    coeff_permExcedanceCycleEGF, map_sum]
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial), one_pow, mul_one,
    PowerSeries.coeff_C_mul_X_pow]
  by_cases h : r ≤ j
  · have hn : ¬j < r := by omega
    simp [h, hn, Algebra.smul_def, mul_left_comm]
  · have hj : j < r := by omega
    simp [h, hj]

private theorem marked_succ (x q : R) (r s : ℕ) (hr : 1 ≤ r) :
    marked x q r (s + 1) = PowerSeries.C (q * x) * eulerTail x r * marked x q r s := by
  apply PowerSeries.ext
  intro n
  rw [coeff_marked, ← Nat.add_assoc, recurrence, Finset.smul_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.C (q * x) * eulerTail x r) *
        PowerSeries.coeff j (marked x q r s)) n]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeff_factor x q r j hr, coeff_marked, factorial_choose_weight n j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

private noncomputable def unmarked (x q : R) (r : ℕ) :=
  permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x q

private theorem trivial_marks (x q : R) (r s : ℕ) (hs : s ≤ 1) :
    permExcedanceCycleEGF (good r s) x q = unmarked x q r := by
  apply PowerSeries.ext
  intro n
  have h (σ : Equiv.Perm (Fin n)) : FirstPointsInDistinctCycles s n σ := by
    intro i j hi hj _
    omega
  simp [unmarked, coeff_permExcedanceCycleEGF, good, h]

private theorem unmarked_derivative (x q : R) (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.derivative (unmarked x q r) =
      PowerSeries.C (q * x) * eulerTail x r * unmarked x q r := by
  simpa only [marked, trivial_marks x q r 1 le_rfl, trivial_marks x q r 0 (by decide),
    Nat.zero_add, Function.iterate_one, Function.iterate_zero_apply] using marked_succ x q r 0 hr

private theorem unmarked_constant (x q : R) (r : ℕ) :
    PowerSeries.constantCoeff (unmarked x q r) = 1 := by
  have hp : IsRAssociatedCyclePerm r 0 (1 : Equiv.Perm (Fin 0)) := by
    simp [IsRAssociatedCyclePerm]
  have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by
    rw [cycleQuotientCount_eq]
    simp
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [unmarked, coeff_permExcedanceCycleEGF, Finset.filter_singleton, hp, hc, excedanceCount]

-- At weight one the differential equation determines the derivative of the given logarithm.
private theorem unmarked_exp (x q : R) (r : ℕ) (hr : 1 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) = unmarked x 1 r) :
    unmarked x q r = PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  have hu : IsUnit (unmarked x 1 r) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [unmarked_constant]; exact isUnit_one)
  have hd : PowerSeries.derivative L = PowerSeries.C x * eulerTail x r := by
    apply hu.mul_right_cancel
    have he := congrArg (PowerSeries.derivative (R := R)) hL
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hL0),
      PowerSeries.derivative_exp, hL, unmarked_derivative x 1 r hr, one_mul, mul_comm] at he
    exact he
  apply eq_subst_exp_of_derivative _ _ (by simp [hL0]) (unmarked_constant x q r)
  rw [unmarked_derivative x q r hr, Derivation.leibniz, hd]
  simp [mul_comm, mul_left_comm]

end Helpers

/-- **Iterated derivative of the $q$-analogue for cycles longer than $r$, $s$ points apart.**
Let $R$ be a commutative $\mathbb{Q}$-algebra, $x, q \in R$, and let $r$, $s$ be natural
numbers with $r \ge 1$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let
$\operatorname{exc}(\sigma)$ be the number of points $i$ with $\sigma(i) > i$ and
$\operatorname{cyc}(\sigma)$ its number of cycles (fixed points counted as cycles of length
one), let $A_n(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed over all permutations
of $\{0, \dots, n-1\}$, and let $A(x,u) = \sum_{n \ge 0} A_n(x) u^n/n!$. Let $A^r(x,u)$ be the
series $\sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$ with the inner sum
over the permutations of $\{0, \dots, n-1\}$ all of whose cycles have length greater than $r$,
and let $[A^r(q,x,u)]_s$ be the series
$\sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} q^{\operatorname{cyc}(\sigma)} u^n/n!$
with the inner sum over the permutations of $\{0, \dots, n-1\}$ all of whose cycles have length
greater than $r$ and whose points among $0, \dots, s-1$ lie in pairwise distinct cycles. If $L$
is a formal power series in $u$ over $R$ with $L(0) = 0$ and $\exp L = A^r(x,u)$, then the
$s$-th formal derivative in $u$ satisfies
$$\frac{\partial^s}{\partial u^s} [A^r(q,x,u)]_s =
q^s x^s \left(A(x,u) - \sum_{n=0}^{r-1} \frac{A_n(x)\, u^n}{n!}\right)^s \exp(qL).$$

The factor $\exp(qL)$ is the paper's $(A^r(x,u))^q$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 38 (`jis-2025-25.5.7-thm-38`). -/
public theorem rAssociatedPermEGF_firstPoints_q_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x q : R) (r s : ℕ) (hr : 1 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x q) =
      PowerSeries.C (q ^ s * x ^ s) *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 - ∑ n ∈ Finset.range r,
          PowerSeries.C (((n.factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ) * PowerSeries.X ^ n) ^ s *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R)
    := by
  change marked x q r s = PowerSeries.C (q ^ s * x ^ s) * eulerTail x r ^ s *
    PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R)
  induction s with
  | zero =>
    simpa [marked, trivial_marks x q r 0 (by decide)] using unmarked_exp x q r hr L hL0 hL
  | succ s ih =>
    rw [marked_succ x q r s hr, ih, pow_succ, pow_succ, pow_succ]
    simp only [map_mul]
    ring

end

end MetaMathlibExt
