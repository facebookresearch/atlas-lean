/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.HOORandomTies
public import CSLibExt.MachineLearning.OptimisticOptimization.NearOptimalityPacking
public import CSLibExt.MachineLearning.OptimisticOptimization.PseudoRegret

/-!
# Regret of HOO

For hierarchical optimistic optimization (HOO) on a tree of coverings whose regions shrink
geometrically with constants `ν₁ > 0`, `0 < ρ < 1` and `ν₂ > 0`, with noisy evaluations whose
mean-payoff function `f` is weakly Lipschitz, the expected cumulative pseudo-regret after `n ≥ 2`
rounds is at most `γ n^{(d'+1)/(d'+2)} (log n)^{1/(d'+2)}` for every `d'` larger than the
`4 ν₁ / ν₂`-near-optimality dimension `d` of `f` (Bubeck, Munos, Stoltz and Szepesvári,
Theorem 6). The proof follows the source's: the near-optimal nodes `I_h`, of suboptimality at most
`2 ν₁ ρ^h`, are counted by packing numbers; the nodes `J_{h+1}` that leave them are played below
a logarithmic number of times in expectation (the source's Lemma 17); each round is charged
through the first ancestor of its node that is not near-optimal; and the depth `H` balances the
two kinds of terms.

## Main statements

* `HOO.integral_pseudoRegret_coinRun_le`: the regret bound for the source's run, with random
  tie-breaking (`HOO.coinRun`).
* `HOO.exists_integral_pseudoRegret_le`: the same bound for given tie-breaking rules, uniformly in
  these rules.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Theorem 6 (p. 1670) and its proof in Appendix A.1
  (pp. 1682–1684).
-/

@[expose] public section

open Finset MeasureTheory unitInterval

namespace Cslib.MachineLearning.OptimisticOptimization

namespace TreeOfCoverings

variable {X : Type*} [MeasurableSpace X] {T : TreeOfCoverings X} {ℓ : Dissimilarity X}
  {ν₁ ρ ν₂ : ℝ}

/-! ### Packing numbers under geometrically shrinking regions -/

/- Under geometrically shrinking regions with constants `ν₁`, `ρ`, `ν₂`, if `ν₁ ρ^g < ε`, a packing
of any set with open balls of radius `ε` has at most `2^g` balls: two centers in one region of
depth `g` would lie in each other's balls. -/
theorem ShrinksGeometrically.le_two_pow_of_isPacking (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂)
    {g : ℕ} {ε : ℝ} (hε : ν₁ * ρ ^ (g : ℝ) < ε) {A : Set X} {m : ℕ} {x : Fin m → X}
    (hx : ℓ.IsPacking A ε x) : m ≤ 2 ^ g := by
  have hcover : ∀ y : X, ∃ i : Fin (2 ^ g), y ∈ T.region g i := fun y ↦
    Set.mem_iUnion.1 (T.iUnion_region g ▸ Set.mem_univ y)
  choose r hr using hcover
  have hinj : Function.Injective (r ∘ x) := by
    intro j k hjk
    by_contra hne
    have hk : x k ∈ T.region g (r (x j)) := by
      rw [show r (x j) = r (x k) from hjk]
      exact hr (x k)
    have hpos : 0 < ε :=
      ((ℓ.apply_self (x k)).symm.le.trans ((hT g).1 _ (x k) hk (x k) hk)).trans_lt hε
    have hkj : x k ∈ ℓ.ball (x j) ε := ((hT g).1 _ (x j) (hr (x j)) (x k) hk).trans_lt hε
    exact Set.disjoint_left.1 (hx.1 hne) hkj (ℓ.mem_ball_self hpos)
  simpa using Fintype.card_le_of_injective _ hinj

/- Under geometrically shrinking regions with `ν₁ > 0` and `0 < ρ < 1`, every packing number
`N(A, ℓ, ε)`, `ε > 0`, is defined. -/
theorem ShrinksGeometrically.exists_isPackingNumber (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂)
    (hν₁ : 0 < ν₁) (hρ : ρ ∈ Set.Ioo 0 1) (A : Set X) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ℓ.IsPackingNumber A ε m := by
  obtain ⟨g, hg⟩ := exists_pow_lt_of_lt_one (div_pos hε hν₁) hρ.2
  have hε' : ν₁ * ρ ^ (g : ℝ) < ε := by
    rw [Real.rpow_natCast, mul_comm]
    exact (lt_div_iff₀ hν₁).1 hg
  have hne : {m | ∃ x : Fin m → X, ℓ.IsPacking A ε x}.Nonempty :=
    ⟨0, Fin.elim0, Dissimilarity.isPacking_zero A ε _⟩
  have hbdd : BddAbove {m | ∃ x : Fin m → X, ℓ.IsPacking A ε x} :=
    ⟨2 ^ g, fun _ ⟨_, hx⟩ ↦ hT.le_two_pow_of_isPacking hε' hx⟩
  exact ⟨sSup _, Nat.sSup_mem hne hbdd, fun _ hm ↦ le_csSup hbdd hm⟩

/- Under geometrically shrinking regions with constants `ν₁ > 0`, `0 < ρ < 1` and `ν₂`, on a
nonempty space, the `c`-near-optimality dimension through packing numbers of every family of laws is
defined, for every real `c`. -/
theorem ShrinksGeometrically.exists_isPackingNearOptimalityDimension [Nonempty X]
    (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) (hν₁ : 0 < ν₁) (hρ : ρ ∈ Set.Ioo 0 1)
    (ν : X → Measure I) (c : ℝ) : ∃ d, IsPackingNearOptimalityDimension ν ℓ c d := by
  classical
  let N : ℝ → ℕ := fun ε ↦ if hε : 0 < ε then
    (hT.exists_isPackingNumber hν₁ hρ {x | bestMeanPayoff ν - c * ε ≤ meanPayoff ν x} hε).choose
    else 0
  refine ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, N, fun ε hε ↦ ?_, rfl⟩
  simp only [N, hε.1, ↓reduceDIte]
  exact (hT.exists_isPackingNumber hν₁ hρ _ hε.1).choose_spec

/- The bound (10) of the source: under geometrically shrinking regions with constants `ν₁ > 0`,
`0 < ρ < 1` and `ν₂ > 0`, if `d` is a `c`-near-optimality dimension through packing numbers and
`d' > d` is real, there is `C ≥ 1` with `N(X_{cε}, ℓ, ε) ≤ C ε^{-d'}` for every `0 < ε ≤ ν₂`,
where `N(X_{cε}, ℓ, ε)` is the packing number of `X_{cε} = {x | f* - c ε ≤ f(x)}`. -/
theorem ShrinksGeometrically.exists_le_mul_rpow [Nonempty X]
    (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) (hν₁ : 0 < ν₁) (hρ : ρ ∈ Set.Ioo 0 1)
    (hν₂ : 0 < ν₂) {ν : X → Measure I} {c : ℝ} {d : EReal}
    (hd : IsPackingNearOptimalityDimension ν ℓ c d) {d' : ℝ} (hd' : d < d') :
    ∃ C, 1 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ ν₂ → ∀ m,
      ℓ.IsPackingNumber {x | bestMeanPayoff ν - c * ε ≤ meanPayoff ν x} ε m →
        (m : ℝ) ≤ C * ε ^ (-d') := by
  obtain ⟨εd, hεd, hle⟩ := hd.le_rpow_neg hd'
  have hd'0 : 0 < d' := EReal.coe_pos.1 (hd.nonneg.trans_lt hd')
  obtain ⟨u, hu⟩ := hT.exists_isPackingNumber hν₁ hρ Set.univ hεd.1
  refine ⟨max 1 (u * ν₂ ^ d'), le_max_left _ _, fun ε hε hεν m hm ↦ ?_⟩
  rcases le_or_gt ε εd with h | h
  · calc (m : ℝ) ≤ ε ^ (-d') := hle ε hε h m hm
      _ = 1 * ε ^ (-d') := (one_mul _).symm
      _ ≤ max 1 (u * ν₂ ^ d') * ε ^ (-d') := by
          gcongr
          exact le_max_left _ _
  · obtain ⟨m', hm', hm'u⟩ := Dissimilarity.exists_isPackingNumber_le (Set.subset_univ _) h.le hu
    have hmm' : m = m' := hm.unique hm'
    have h1 : (1 : ℝ) ≤ (ν₂ / ε) ^ d' :=
      Real.one_le_rpow (by rw [le_div_iff₀ hε]; linarith) hd'0.le
    have h2 : ν₂ ^ d' * ε ^ (-d') = (ν₂ / ε) ^ d' := by
      rw [Real.rpow_neg hε.le, Real.div_rpow hν₂.le hε.le, div_eq_mul_inv]
    calc (m : ℝ) = m' := by rw [hmm']
      _ ≤ u := by exact_mod_cast hm'u
      _ ≤ u * (ν₂ / ε) ^ d' := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
      _ = u * ν₂ ^ d' * ε ^ (-d') := by rw [mul_assoc, h2]
      _ ≤ max 1 (u * ν₂ ^ d') * ε ^ (-d') := by
          gcongr
          exact le_max_right _ _

/-! ### Near-optimal nodes and the nodes that leave them -/

open Classical in
/- The nodes `(h, i)` whose suboptimality `f* - sup_{P_{h,i}} f` is at most `2 ν₁ ρ^h`. -/
noncomputable def nearOptimalNodes [Nonempty X] (T : TreeOfCoverings X) (ν : X → Measure I)
    (ν₁ ρ : ℝ) (h : ℕ) : Finset (Fin (2 ^ h)) :=
  univ.filter fun i ↦
    bestMeanPayoff ν - ⨆ x : T.region h i, meanPayoff ν x ≤ 2 * (ν₁ * ρ ^ (h : ℝ))

theorem mem_nearOptimalNodes [Nonempty X] {ν : X → Measure I} {h : ℕ} {i : Fin (2 ^ h)} :
    i ∈ T.nearOptimalNodes ν ν₁ ρ h ↔
      bestMeanPayoff ν - ⨆ x : T.region h i, meanPayoff ν x ≤ 2 * (ν₁ * ρ ^ (h : ℝ)) := by
  simp [nearOptimalNodes]

/- Under geometrically shrinking regions with constants `ν₁ > 0`, `0 < ρ < 1` and `ν₂ > 0`, and a
weakly Lipschitz mean-payoff function, if `N(X_{(4 ν₁ / ν₂) ε}, ℓ, ε) ≤ C ε^{-d'}` for every
`0 < ε ≤ ν₂`, the set of near-optimal nodes of depth `h` has at most `C (ν₂ ρ^h)^{-d'}` elements,
from the disjoint balls of these nodes, which lie in `X_{4 ν₁ ρ^h}` by the bound on the regions of
small suboptimality. -/
theorem ShrinksGeometrically.card_nearOptimalNodes_le [Nonempty X]
    (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) (hν₁ : 0 < ν₁) (hρ : ρ ∈ Set.Ioo 0 1)
    (hν₂ : 0 < ν₂) {ν : X → Measure I} [∀ x, IsProbabilityMeasure (ν x)]
    (hf : IsWeaklyLipschitz ν ℓ) {C d' : ℝ}
    (hC : ∀ ε, 0 < ε → ε ≤ ν₂ → ∀ m,
      ℓ.IsPackingNumber {x | bestMeanPayoff ν - 4 * ν₁ / ν₂ * ε ≤ meanPayoff ν x} ε m →
        (m : ℝ) ≤ C * ε ^ (-d')) (h : ℕ) :
    ((T.nearOptimalNodes ν ν₁ ρ h).card : ℝ) ≤ C * (ν₂ * ρ ^ (h : ℝ)) ^ (-d') := by
  set ε := ν₂ * ρ ^ (h : ℝ)
  have hρh : 0 < ρ ^ (h : ℝ) := Real.rpow_pos_of_pos hρ.1 _
  have hρh1 : ρ ^ (h : ℝ) ≤ 1 := Real.rpow_le_one hρ.1.le hρ.2.le (Nat.cast_nonneg _)
  have hε : 0 < ε := mul_pos hν₂ hρh
  have hεν : ε ≤ ν₂ := mul_le_of_le_one_right hν₂.le hρh1
  set A := {x | bestMeanPayoff ν - 4 * ν₁ / ν₂ * ε ≤ meanPayoff ν x}
  obtain ⟨m, hm⟩ := hT.exists_isPackingNumber hν₁ hρ A hε
  obtain ⟨cen, hcen, hdisj⟩ := (hT h).2
  set S := T.nearOptimalNodes ν ν₁ ρ h
  let e := S.equivFin
  let x : Fin S.card → X := fun k ↦ cen (e.symm k : Fin (2 ^ h))
  have e4 : 4 * ν₁ / ν₂ * ε = max (2 * 2) (2 + 1) * (ν₁ * ρ ^ (h : ℝ)) := by
    rw [show max (2 * (2 : ℝ)) (2 + 1) = 4 by norm_num]
    simp only [ε]
    field_simp
  have hpack : ℓ.IsPacking A ε x := by
    refine ⟨fun j k hjk ↦ hdisj fun h' ↦ hjk (e.symm.injective (Subtype.ext h')), fun k y hy ↦ ?_⟩
    have hyr : y ∈ T.region h (e.symm k) := (hcen _).2 hy
    have hΔ := mem_nearOptimalNodes.1 (e.symm k).2
    have hb := hT.sub_le_meanPayoff_of_suboptimality_le hf (c := 2) hΔ hyr
    change bestMeanPayoff ν - 4 * ν₁ / ν₂ * ε ≤ meanPayoff ν y
    rw [e4]
    exact hb
  have hcard : S.card ≤ m := hm.2 ⟨x, hpack⟩
  calc (S.card : ℝ) ≤ m := by exact_mod_cast hcard
    _ ≤ C * ε ^ (-d') := hC ε hε hεν m hm

/- Steps 1 and 2 of the source's proof together: under geometrically shrinking regions with
constants `ν₁ > 0`, `0 < ρ < 1` and `ν₂ > 0`, and a weakly Lipschitz mean-payoff function, if `d`
is a `4 ν₁ / ν₂`-near-optimality dimension through packing numbers and `d' > d` is real, there is
`C ≥ 1` with `|I_h| ≤ C (ν₂ ρ^h)^{-d'}` for every depth `h`. -/
theorem ShrinksGeometrically.exists_card_nearOptimalNodes_le [Nonempty X]
    (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) (hν₁ : 0 < ν₁) (hρ : ρ ∈ Set.Ioo 0 1)
    (hν₂ : 0 < ν₂) {ν : X → Measure I} [∀ x, IsProbabilityMeasure (ν x)]
    (hf : IsWeaklyLipschitz ν ℓ) {d : EReal}
    (hd : IsPackingNearOptimalityDimension ν ℓ (4 * ν₁ / ν₂) d) {d' : ℝ} (hd' : d < d') :
    ∃ C, 1 ≤ C ∧ ∀ h,
      ((T.nearOptimalNodes ν ν₁ ρ h).card : ℝ) ≤ C * (ν₂ * ρ ^ (h : ℝ)) ^ (-d') := by
  obtain ⟨C, hC1, hC⟩ := hT.exists_le_mul_rpow hν₁ hρ hν₂ hd hd'
  exact ⟨C, hC1, hT.card_nearOptimalNodes_le hν₁ hρ hν₂ hf hC⟩

open Classical in
/- The nodes of depth `h + 1` that are not near-optimal and whose parent is. -/
noncomputable def exitNodes [Nonempty X] (T : TreeOfCoverings X) (ν : X → Measure I)
    (ν₁ ρ : ℝ) (h : ℕ) : Finset (Fin (2 ^ (h + 1))) :=
  univ.filter fun j ↦ j ∉ T.nearOptimalNodes ν ν₁ ρ (h + 1) ∧
    (⟨j / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)⟩ : Fin (2 ^ h)) ∈
      T.nearOptimalNodes ν ν₁ ρ h

theorem mem_exitNodes [Nonempty X] {ν : X → Measure I} {h : ℕ} {j : Fin (2 ^ (h + 1))} :
    j ∈ T.exitNodes ν ν₁ ρ h ↔ j ∉ T.nearOptimalNodes ν ν₁ ρ (h + 1) ∧
      (⟨j / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)⟩ : Fin (2 ^ h)) ∈
        T.nearOptimalNodes ν ν₁ ρ h := by
  simp [exitNodes]

/- Each node has two children, so `|J_{h+1}| ≤ 2 |I_h|`. -/
theorem card_exitNodes_le [Nonempty X] (ν : X → Measure I) (h : ℕ) :
    (T.exitNodes ν ν₁ ρ h).card ≤ 2 * (T.nearOptimalNodes ν ν₁ ρ h).card := by
  classical
  have hsub : T.exitNodes ν ν₁ ρ h ⊆ (T.nearOptimalNodes ν ν₁ ρ h).biUnion fun i ↦
      {⟨2 * i, two_mul_lt i⟩, ⟨2 * i + 1, two_mul_add_one_lt i⟩} := by
    intro j hj
    rw [mem_exitNodes] at hj
    refine mem_biUnion.2 ⟨_, hj.2, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h0 | h1
    · exact mem_insert.2 (Or.inl (Fin.ext (by simp only; omega)))
    · exact mem_insert.2 (Or.inr (mem_singleton.2 (Fin.ext (by simp only; omega))))
  calc (T.exitNodes ν ν₁ ρ h).card
      ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h,
          ({⟨2 * i, two_mul_lt i⟩, ⟨2 * i + 1, two_mul_add_one_lt i⟩} :
            Finset (Fin (2 ^ (h + 1)))).card := card_biUnion_le
    _ ≤ ∑ _i ∈ T.nearOptimalNodes ν ν₁ ρ h, 2 :=
        sum_le_sum fun i _ ↦ (card_insert_le _ _).trans (by simp)
    _ = 2 * (T.nearOptimalNodes ν ν₁ ρ h).card := by rw [sum_const, smul_eq_mul, mul_comm]

/- For `ν₁ ≥ 0`, the root is near-optimal: its suboptimality is `0`. -/
theorem mem_nearOptimalNodes_zero [Nonempty X] {ν : X → Measure I}
    [∀ x, IsProbabilityMeasure (ν x)] (hν₁ : 0 ≤ ν₁) (i : Fin (2 ^ 0)) :
    i ∈ T.nearOptimalNodes ν ν₁ ρ 0 := by
  rw [mem_nearOptimalNodes]
  have hmem : ∀ x : X, x ∈ T.region 0 i := fun x ↦ by rw [T.region_zero]; trivial
  have hbdd : BddAbove (Set.range fun x : T.region 0 i ↦ meanPayoff ν x) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact meanPayoff_le_one ν x⟩
  have hle : bestMeanPayoff ν ≤ ⨆ x : T.region 0 i, meanPayoff ν x :=
    ciSup_le fun x ↦ le_ciSup hbdd (⟨x, hmem x⟩ : T.region 0 i)
  have h0 : (0 : ℝ) ≤ 2 * (ν₁ * ρ ^ ((0 : ℕ) : ℝ)) := by
    rw [Nat.cast_zero, Real.rpow_zero, mul_one]
    linarith
  linarith

end TreeOfCoverings

namespace HOO

variable {X : Type*} [MeasurableSpace X] {T : TreeOfCoverings X} {ℓ : Dissimilarity X}
  {ν₁ ρ ν₂ : ℝ}

/-! ### Ancestors of a node -/

/- The index at depth `g ≤ b.1` of the ancestor of a node `b` (`isDesc_ancestorAt`), `b.2` itself
at `g = b.1`. For `g > b.1` the value is the index `b.2`, and the node of depth `g` with that index
is not an ancestor of `b`. -/
def ancestorAt (b : Node 2) (g : ℕ) : Fin (2 ^ g) :=
  ⟨b.2 / 2 ^ (b.1 - g), by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact b.2.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

theorem isDesc_ancestorAt {b : Node 2} {g : ℕ} (hg : g ≤ b.1) :
    IsDesc ⟨g, ancestorAt b g⟩ b := by
  rw [IsDesc, isDescendant_iff_div]
  exact ⟨hg, rfl⟩

theorem ancestorAt_self (b : Node 2) : ancestorAt b b.1 = b.2 :=
  Fin.ext (by simp [ancestorAt])

theorem ancestorAt_succ_div {b : Node 2} {h : ℕ} (hh : h + 1 ≤ b.1) :
    (ancestorAt b (h + 1) : ℕ) / 2 = ancestorAt b h := by
  simp only [ancestorAt, Nat.div_div_eq_div_mul, ← pow_succ]
  rw [show b.1 - (h + 1) + 1 = b.1 - h by omega]

/-! ### The cost of a round -/

/- The third step of the source's proof, for one round: under geometrically shrinking regions with
constants `ν₁ ≥ 0`, `ρ > 0` and `ν₂`, and a weakly Lipschitz mean-payoff function, the cost
`f* - f(y)` of a point `y` of the region of a node `b` is at most the sum of `4 ν₁ ρ^H`, of
`4 ν₁ ρ^h` if `b` is a near-optimal node of depth `h < H`, and of `4 ν₁ ρ^h` for each node of depth
`h + 1 ≤ H` above `b` that leaves the near-optimal nodes, its parent being near-optimal. The node
`b` is classified by its first ancestor that is not near-optimal: if there is none down to depth
`min b.1 H`, `b` is near-optimal or descends from a near-optimal node of depth `H`. -/
theorem sub_meanPayoff_le_of_mem_region [Nonempty X] (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂)
    {ν : X → Measure I} [∀ x, IsProbabilityMeasure (ν x)] (hf : IsWeaklyLipschitz ν ℓ)
    (hν₁ : 0 ≤ ν₁) (hρ : 0 < ρ) (H : ℕ) (b : Node 2) {y : X} (hy : y ∈ T.region b.1 b.2) :
    bestMeanPayoff ν - meanPayoff ν y ≤ 4 * (ν₁ * ρ ^ (H : ℝ)) +
      ∑ h ∈ range H, ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h,
        (if b = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) +
      ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h,
        (if IsDesc ⟨h + 1, j⟩ b then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) := by
  have hc0 : ∀ g : ℕ, 0 ≤ 4 * (ν₁ * ρ ^ (g : ℝ)) := fun g ↦
    mul_nonneg (by norm_num) (mul_nonneg hν₁ (Real.rpow_nonneg hρ.le _))
  have hS2 : 0 ≤ ∑ h ∈ range H, ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h,
      (if b = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) :=
    sum_nonneg fun h _ ↦ sum_nonneg fun _ _ ↦ by split_ifs; exacts [hc0 h, le_rfl]
  have hS3 : 0 ≤ ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h,
      (if IsDesc ⟨h + 1, j⟩ b then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) :=
    sum_nonneg fun h _ ↦ sum_nonneg fun _ _ ↦ by split_ifs; exacts [hc0 h, le_rfl]
  -- The cost through a near-optimal ancestor.
  have hcost : ∀ g, g ≤ b.1 → ancestorAt b g ∈ T.nearOptimalNodes ν ν₁ ρ g →
      bestMeanPayoff ν - meanPayoff ν y ≤ 4 * (ν₁ * ρ ^ (g : ℝ)) := by
    intro g hg hmem
    have hyg : y ∈ T.region g (ancestorAt b g) :=
      T.region_subset_of_isDescendant (isDesc_ancestorAt hg) hy
    have hb := hT.sub_le_meanPayoff_of_suboptimality_le hf (c := 2)
      (TreeOfCoverings.mem_nearOptimalNodes.1 hmem) hyg
    rw [show max (2 * (2 : ℝ)) (2 + 1) = 4 by norm_num] at hb
    linarith
  by_cases hex : ∃ g, g ≤ min b.1 H ∧ ancestorAt b g ∉ T.nearOptimalNodes ν ν₁ ρ g
  · -- The first ancestor that is not near-optimal, of depth `h + 1`.
    have hg0 : Nat.find hex ≠ 0 := by
      intro h0
      have hs := (Nat.find_spec hex).2
      rw [h0] at hs
      exact hs (TreeOfCoverings.mem_nearOptimalNodes_zero hν₁ _)
    obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero hg0
    have hspec := Nat.find_spec hex
    rw [hh] at hspec
    have hmin : ancestorAt b h ∈ T.nearOptimalNodes ν ν₁ ρ h := by
      by_contra hn
      exact Nat.find_min hex (show h < Nat.find hex by omega)
        ⟨(Nat.le_succ h).trans hspec.1, hn⟩
    have hhb : h + 1 ≤ b.1 := hspec.1.trans (min_le_left _ _)
    have hhH : h < H := by have := hspec.1.trans (min_le_right _ _); omega
    have hj : ancestorAt b (h + 1) ∈ T.exitNodes ν ν₁ ρ h := by
      rw [TreeOfCoverings.mem_exitNodes]
      refine ⟨hspec.2, ?_⟩
      convert hmin using 1
      exact Fin.ext (ancestorAt_succ_div hhb)
    have hterm : 4 * (ν₁ * ρ ^ (h : ℝ)) ≤ ∑ h' ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h',
        (if IsDesc ⟨h' + 1, j⟩ b then 4 * (ν₁ * ρ ^ (h' : ℝ)) else 0) := by
      refine le_trans ?_ (single_le_sum (f := fun h' ↦ ∑ j ∈ T.exitNodes ν ν₁ ρ h',
        (if IsDesc ⟨h' + 1, j⟩ b then 4 * (ν₁ * ρ ^ (h' : ℝ)) else 0))
        (fun h' _ ↦ sum_nonneg fun _ _ ↦ by split_ifs; exacts [hc0 h', le_rfl])
        (mem_range.2 hhH))
      refine le_trans ?_ (single_le_sum (f := fun j ↦
        (if IsDesc ⟨h + 1, j⟩ b then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0))
        (fun _ _ ↦ by split_ifs; exacts [hc0 h, le_rfl]) hj)
      simp only [isDesc_ancestorAt hhb, ↓reduceIte, le_refl]
    have := hcost h (by omega) hmin
    linarith [hc0 H]
  · push Not at hex
    rcases le_or_gt H b.1 with hH | hH
    · have := hcost H hH (hex H (le_min hH le_rfl))
      linarith
    · have hmem : b.2 ∈ T.nearOptimalNodes ν ν₁ ρ b.1 := by
        have := hex b.1 (le_min le_rfl hH.le)
        rwa [ancestorAt_self] at this
      have := hcost b.1 le_rfl (by rwa [ancestorAt_self])
      have hterm : 4 * (ν₁ * ρ ^ (b.1 : ℝ)) ≤ ∑ h ∈ range H, ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h,
          (if b = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) := by
        refine le_trans ?_ (single_le_sum (f := fun h ↦ ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h,
          (if b = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0))
          (fun h' _ ↦ sum_nonneg fun _ _ ↦ by split_ifs; exacts [hc0 h', le_rfl])
          (mem_range.2 hH))
        refine le_trans ?_ (single_le_sum (f := fun i ↦
          (if b = ⟨b.1, i⟩ then 4 * (ν₁ * ρ ^ (b.1 : ℝ)) else 0))
          (fun _ _ ↦ by split_ifs; exacts [hc0 _, le_rfl]) hmem)
        simp
      linarith [hc0 H]

/- Summing over the rounds: under geometrically shrinking regions with constants `ν₁ ≥ 0`, `ρ > 0`
and `ν₂`, and a weakly Lipschitz mean-payoff function, for any tie-breaking rules and any `H`, on
the histories whose points lie in the regions of their nodes, the sum of the costs `f* - f(X_t)` of
the first `n` rounds of HOO is at most
`4 ν₁ ρ^H n + ∑_{h < H} 4 ν₁ ρ^h |I_h| + ∑_{h < H} ∑_{j ∈ J_{h+1}} 4 ν₁ ρ^h T_{h+1,j}(n)`, as each
node is played at most once. -/
theorem sum_sub_meanPayoff_le [Nonempty X] (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂)
    {ν : X → Measure I} [∀ x, IsProbabilityMeasure (ν x)] (hf : IsWeaklyLipschitz ν ℓ)
    (hν₁ : 0 ≤ ν₁) (hρ : 0 < ρ) (τ : ℕ → Node 2 → Fin 2) (H : ℕ) {n : ℕ} (η : History X n)
    (hη : ∀ s : Fin n, (η s).1 ∈
      T.region (nodes ν₁ ρ τ (rewards η) s).1 (nodes ν₁ ρ τ (rewards η) s).2) :
    ∑ s : Fin n, (bestMeanPayoff ν - meanPayoff ν (η s).1) ≤
      n * (4 * (ν₁ * ρ ^ (H : ℝ))) +
      ∑ h ∈ range H, 4 * (ν₁ * ρ ^ (h : ℝ)) * (T.nearOptimalNodes ν ν₁ ρ h).card +
      ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h,
        4 * (ν₁ * ρ ^ (h : ℝ)) * count (nodes ν₁ ρ τ (rewards η)) ⟨h + 1, j⟩ := by
  set ns := nodes ν₁ ρ τ (rewards η)
  have hc0 : ∀ g : ℕ, 0 ≤ 4 * (ν₁ * ρ ^ (g : ℝ)) := fun g ↦
    mul_nonneg (by norm_num) (mul_nonneg hν₁ (Real.rpow_nonneg hρ.le _))
  have hround := fun s : Fin n ↦ sub_meanPayoff_le_of_mem_region hT hf hν₁ hρ H (ns s) (hη s)
  have e2 : ∀ (h : ℕ) (i : Fin (2 ^ h)),
      ∑ s : Fin n, (if ns s = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) ≤
        4 * (ν₁ * ρ ^ (h : ℝ)) := by
    intro h i
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter fun s : Fin n ↦ ns s = ⟨h, i⟩).card ≤ 1 :=
      card_le_one.2 fun s hs t ht ↦ nodes_injective ν₁ ρ τ (rewards η)
        ((mem_filter.1 hs).2.trans (mem_filter.1 ht).2.symm)
    calc ((univ.filter fun s : Fin n ↦ ns s = ⟨h, i⟩).card : ℝ) * (4 * (ν₁ * ρ ^ (h : ℝ)))
        ≤ 1 * (4 * (ν₁ * ρ ^ (h : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hc0 h)
      _ = _ := one_mul _
  have e3 : ∀ (h : ℕ) (j : Fin (2 ^ (h + 1))),
      ∑ s : Fin n, (if IsDesc ⟨h + 1, j⟩ (ns s) then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) =
        4 * (ν₁ * ρ ^ (h : ℝ)) * count ns ⟨h + 1, j⟩ := by
    intro h j
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  calc ∑ s : Fin n, (bestMeanPayoff ν - meanPayoff ν (η s).1)
      ≤ ∑ s : Fin n, (4 * (ν₁ * ρ ^ (H : ℝ)) +
          ∑ h ∈ range H, ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h,
            (if ns s = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) +
          ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h,
            (if IsDesc ⟨h + 1, j⟩ (ns s) then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0)) :=
        sum_le_sum fun s _ ↦ hround s
    _ = n * (4 * (ν₁ * ρ ^ (H : ℝ))) +
          ∑ h ∈ range H, ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h, ∑ s : Fin n,
            (if ns s = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) +
          ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h, ∑ s : Fin n,
            (if IsDesc ⟨h + 1, j⟩ (ns s) then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) := by
        have swap2 : ∑ s : Fin n, ∑ h ∈ range H, ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h,
            (if ns s = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) =
            ∑ h ∈ range H, ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h, ∑ s : Fin n,
              (if ns s = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun h _ ↦ sum_comm
        have swap3 : ∑ s : Fin n, ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h,
            (if IsDesc ⟨h + 1, j⟩ (ns s) then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) =
            ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h, ∑ s : Fin n,
              (if IsDesc ⟨h + 1, j⟩ (ns s) then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun h _ ↦ sum_comm
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, swap2, swap3]
    _ ≤ _ := by
        refine add_le_add (add_le_add le_rfl (sum_le_sum fun h _ ↦ ?_))
          (sum_le_sum fun h _ ↦ sum_le_sum fun j _ ↦ (e3 h j).le)
        calc ∑ i ∈ T.nearOptimalNodes ν ν₁ ρ h, ∑ s : Fin n,
              (if ns s = ⟨h, i⟩ then 4 * (ν₁ * ρ ^ (h : ℝ)) else 0)
            ≤ ∑ _i ∈ T.nearOptimalNodes ν ν₁ ρ h, 4 * (ν₁ * ρ ^ (h : ℝ)) :=
              sum_le_sum fun i _ ↦ e2 h i
          _ = 4 * (ν₁ * ρ ^ (h : ℝ)) * (T.nearOptimalNodes ν ν₁ ρ h).card := by
              rw [sum_const, nsmul_eq_mul, mul_comm]

/-! ### The expected cost of the rounds -/

/- The third step of the source's proof in expectation: under geometrically shrinking regions with
constants `ν₁ > 0`, `ρ > 0` and `ν₂`, and a weakly Lipschitz mean-payoff function, for any
tie-breaking rules, any point kernels and any `H`, the expected sum of the costs `f* - f(X_t)` of
the first `n ≥ 1` rounds of HOO is at most
`4 ν₁ ρ^H n + ∑_{h < H} 4 ν₁ ρ^h |I_h|
+ ∑_{h < H} 4 ν₁ ρ^h |J_{h+1}| (8 log n / (ν₁ ρ^{h+1})² + 4)`,
by the bound on the plays below the nodes of `J_{h+1}`, whose suboptimality exceeds
`2 ν₁ ρ^{h+1}`. -/
theorem integral_sum_sub_meanPayoff_le [Nonempty X] (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂)
    {ν : NoisyEvaluations X} (hf : IsWeaklyLipschitz ν ℓ) (hν₁ : 0 < ν₁) (hρ : 0 < ρ)
    (τ : ℕ → Node 2 → Fin 2) (κ : PointKernels T) {π : Strategy X}
    (hπ : ∀ t η, π.kernel t η = hoo T ν₁ ρ τ κ t η) (H : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ η, ∑ s : Fin n, (bestMeanPayoff ν - meanPayoff ν (η s).1) ∂interaction ν π n ≤
      n * (4 * (ν₁ * ρ ^ (H : ℝ))) +
      ∑ h ∈ range H, 4 * (ν₁ * ρ ^ (h : ℝ)) * (T.nearOptimalNodes ν ν₁ ρ h).card +
      ∑ h ∈ range H, 4 * (ν₁ * ρ ^ (h : ℝ)) * (T.exitNodes ν ν₁ ρ h).card *
        (8 * Real.log n / (ν₁ * ρ ^ ((h + 1 : ℕ) : ℝ)) ^ 2 + 4) := by
  set μ := interaction ν π n
  have hae : ∀ᵐ η ∂μ, ∀ s : Fin n, (η s).1 ∈
      T.region (nodes ν₁ ρ τ (rewards η) s).1 (nodes ν₁ ρ τ (rewards η) s).2 :=
    ae_all_iff.2 fun s ↦ ae_iff.2 (interaction_point_notMem_region ν₁ ρ τ κ hπ s)
  have hcountI : ∀ a : Node 2,
      Integrable (fun η : History X n ↦ (count (nodes ν₁ ρ τ (rewards η)) a : ℝ)) μ := fun a ↦
    (integrable_const (n : ℝ)).mono' (measurable_count_nodes ν₁ ρ τ a n).aestronglyMeasurable
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (card_filter_le _ _).trans (by simp))
  have hcostI : Integrable
      (fun η : History X n ↦ ∑ s : Fin n, (bestMeanPayoff ν - meanPayoff ν (η s).1)) μ :=
    integrable_finsetSum _ fun s _ ↦ (integrable_const (1 : ℝ)).mono'
      (measurable_const.sub ((measurable_meanPayoff ν).comp
        (measurable_pi_apply s).fst)).aestronglyMeasurable
      (ae_of_all _ fun η ↦ by
        have h1 := bestMeanPayoff_mem_Icc (ν : X → Measure I)
        have h2 := meanPayoff_mem_Icc (ν : X → Measure I) (η s).1
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  have hSI : Integrable (fun η : History X n ↦ ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h,
      4 * (ν₁ * ρ ^ (h : ℝ)) * (count (nodes ν₁ ρ τ (rewards η)) ⟨h + 1, j⟩ : ℝ)) μ :=
    integrable_finsetSum _ fun h _ ↦ integrable_finsetSum _ fun j _ ↦ (hcountI _).const_mul _
  -- The expected number of plays below a node of `J_{h+1}`.
  have hcount : ∀ h, ∀ j ∈ T.exitNodes ν ν₁ ρ h,
      ∫ η, (count (nodes ν₁ ρ τ (rewards η)) ⟨h + 1, j⟩ : ℝ) ∂μ ≤
        8 * Real.log n / (ν₁ * ρ ^ ((h + 1 : ℕ) : ℝ)) ^ 2 + 4 := by
    intro h j hj
    have hr : 0 < ν₁ * ρ ^ ((h + 1 : ℕ) : ℝ) := mul_pos hν₁ (Real.rpow_pos_of_pos hρ _)
    have hnot := (TreeOfCoverings.mem_exitNodes.1 hj).1
    rw [TreeOfCoverings.mem_nearOptimalNodes, not_le] at hnot
    have ha : ν₁ * ρ ^ (((⟨h + 1, j⟩ : Node 2).1 : ℕ) : ℝ) < bestMeanPayoff ν -
        ⨆ x : T.region (⟨h + 1, j⟩ : Node 2).1 (⟨h + 1, j⟩ : Node 2).2, meanPayoff ν x := by
      change ν₁ * ρ ^ ((h + 1 : ℕ) : ℝ) < _
      linarith
    have hb := integral_count_le hT hf τ κ hπ ha hn
    refine hb.trans ?_
    change 8 * Real.log n / (bestMeanPayoff ν - (⨆ x : T.region (h + 1) j, meanPayoff ν x) -
      ν₁ * ρ ^ ((h + 1 : ℕ) : ℝ)) ^ 2 + 4 ≤ _
    gcongr ?_ + 4
    refine div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
      (Real.log_nonneg (by exact_mod_cast hn))) (pow_pos hr 2) ?_
    nlinarith
  calc ∫ η, ∑ s : Fin n, (bestMeanPayoff ν - meanPayoff ν (η s).1) ∂μ
      ≤ ∫ η, (n * (4 * (ν₁ * ρ ^ (H : ℝ))) +
          ∑ h ∈ range H, 4 * (ν₁ * ρ ^ (h : ℝ)) * (T.nearOptimalNodes ν ν₁ ρ h).card +
          ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h,
            4 * (ν₁ * ρ ^ (h : ℝ)) * (count (nodes ν₁ ρ τ (rewards η)) ⟨h + 1, j⟩ : ℝ)) ∂μ :=
        integral_mono_ae hcostI ((integrable_const _).add hSI)
          (hae.mono fun η hη ↦ sum_sub_meanPayoff_le hT hf hν₁.le hρ τ H η hη)
    _ = n * (4 * (ν₁ * ρ ^ (H : ℝ))) +
          ∑ h ∈ range H, 4 * (ν₁ * ρ ^ (h : ℝ)) * (T.nearOptimalNodes ν ν₁ ρ h).card +
          ∑ h ∈ range H, ∑ j ∈ T.exitNodes ν ν₁ ρ h,
            4 * (ν₁ * ρ ^ (h : ℝ)) *
              ∫ η, (count (nodes ν₁ ρ τ (rewards η)) ⟨h + 1, j⟩ : ℝ) ∂μ := by
        rw [integral_add (integrable_const _) hSI, integral_const, probReal_univ, one_smul,
          integral_finsetSum _ fun h _ ↦ integrable_finsetSum _ fun j _ ↦
            (hcountI _).const_mul _]
        congr 1
        refine sum_congr rfl fun h _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ (hcountI _).const_mul _]
        exact sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ _ := by
        refine add_le_add le_rfl (sum_le_sum fun h _ ↦ ?_)
        calc ∑ j ∈ T.exitNodes ν ν₁ ρ h, 4 * (ν₁ * ρ ^ (h : ℝ)) *
              ∫ η, (count (nodes ν₁ ρ τ (rewards η)) ⟨h + 1, j⟩ : ℝ) ∂μ
            ≤ ∑ _j ∈ T.exitNodes ν ν₁ ρ h, 4 * (ν₁ * ρ ^ (h : ℝ)) *
                (8 * Real.log n / (ν₁ * ρ ^ ((h + 1 : ℕ) : ℝ)) ^ 2 + 4) :=
              sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hcount h j hj)
                (mul_nonneg (by norm_num) (mul_nonneg hν₁.le (Real.rpow_nonneg hρ.le _)))
          _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-! ### The choice of the depth `H` -/

/- For `0 < t ≤ 1`, `t t^{-d'} ≤ t^{-(1 + d')}`. -/
private theorem mul_rpow_neg_le {t d' : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t * t ^ (-d') ≤ t ^ (-(1 + d')) := by
  calc t * t ^ (-d') = t ^ (1 + -d') := by rw [Real.rpow_add ht, Real.rpow_one]
    _ ≤ t ^ (-(1 + d')) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)

private theorem mul_rpow_neg_div_sq {t d' : ℝ} (ht : 0 < t) :
    t * t ^ (-d') / t ^ 2 = t ^ (-(1 + d')) := by
  rw [show -(1 + d') = 1 + -d' - 2 by ring, Real.rpow_sub ht, Real.rpow_add ht, Real.rpow_one,
    Real.rpow_two]

/- The fourth step of the source's proof, before the choice of `H`: for `ν₁ > 0`, `0 < ρ < 1`,
`ν₂ > 0`, `C ≥ 0` and `L ≥ 0`, with `|I_h| ≤ C (ν₂ ρ^h)^{-d'}` and `|J_{h+1}| ≤ 2 |I_h|`, the two
sums are at most `K (1 + L) ∑_{h < H} q^h`, where `q = ρ^{-(1 + d')}` and `K` does not depend on `H`
or `L`. -/
private theorem sum_costs_le {ν₁ ρ ν₂ C d' L : ℝ} (hν₁ : 0 < ν₁) (hρ : ρ ∈ Set.Ioo 0 1)
    (hν₂ : 0 < ν₂) (hC : 0 ≤ C) (hL : 0 ≤ L) (nI nJ : ℕ → ℕ)
    (hI : ∀ h, (nI h : ℝ) ≤ C * (ν₂ * ρ ^ (h : ℝ)) ^ (-d')) (hJ : ∀ h, nJ h ≤ 2 * nI h)
    (H : ℕ) :
    ∑ h ∈ range H, 4 * (ν₁ * ρ ^ (h : ℝ)) * nI h +
      ∑ h ∈ range H, 4 * (ν₁ * ρ ^ (h : ℝ)) * nJ h *
        (8 * L / (ν₁ * ρ ^ ((h + 1 : ℕ) : ℝ)) ^ 2 + 4) ≤
      (36 * ν₁ * (C * ν₂ ^ (-d')) + 64 * (C * ν₂ ^ (-d')) / (ν₁ * ρ ^ 2)) * (1 + L) *
        ∑ h ∈ range H, (ρ ^ (-(1 + d'))) ^ h := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun h _ ↦ ?_
  have ht : 0 < ρ ^ (h : ℝ) := Real.rpow_pos_of_pos hρ.1 _
  have ht1 : ρ ^ (h : ℝ) ≤ 1 := Real.rpow_le_one hρ.1.le hρ.2.le (Nat.cast_nonneg _)
  have hQ : (ρ ^ (-(1 + d'))) ^ h = (ρ ^ (h : ℝ)) ^ (-(1 + d')) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.1.le, ← Real.rpow_mul hρ.1.le, mul_comm]
  have hρh1 : ρ ^ ((h + 1 : ℕ) : ℝ) = ρ ^ (h : ℝ) * ρ := by
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_add_one hρ.1.ne']
  rw [hQ, hρh1]
  set t := ρ ^ (h : ℝ)
  set D := C * ν₂ ^ (-d')
  set Q := t ^ (-(1 + d'))
  have hD : 0 ≤ D := mul_nonneg hC (Real.rpow_nonneg hν₂.le _)
  have hX1 : t * t ^ (-d') ≤ Q := mul_rpow_neg_le ht ht1
  have hX2 : t * t ^ (-d') / t ^ 2 = Q := mul_rpow_neg_div_sq ht
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg ht.le _
  have hIt : (nI h : ℝ) ≤ D * t ^ (-d') := by
    have := hI h
    rwa [Real.mul_rpow hν₂.le ht.le, ← mul_assoc] at this
  have hJt : (nJ h : ℝ) ≤ 2 * (D * t ^ (-d')) := by
    have : (nJ h : ℝ) ≤ 2 * nI h := by exact_mod_cast hJ h
    linarith
  have htne : t ≠ 0 := ht.ne'
  have hν₁ne : ν₁ ≠ 0 := hν₁.ne'
  have hρne : ρ ≠ 0 := hρ.1.ne'
  have h1 : 4 * (ν₁ * t) * nI h ≤ 4 * ν₁ * D * Q := by
    calc 4 * (ν₁ * t) * nI h ≤ 4 * (ν₁ * t) * (D * t ^ (-d')) := by gcongr
      _ = 4 * ν₁ * D * (t * t ^ (-d')) := by ring
      _ ≤ 4 * ν₁ * D * Q := by gcongr
  have h2 : 4 * (ν₁ * t) * nJ h * (8 * L / (ν₁ * (t * ρ)) ^ 2 + 4) ≤
      64 * D / (ν₁ * ρ ^ 2) * L * Q + 32 * ν₁ * D * Q := by
    calc 4 * (ν₁ * t) * nJ h * (8 * L / (ν₁ * (t * ρ)) ^ 2 + 4)
        ≤ 4 * (ν₁ * t) * (2 * (D * t ^ (-d'))) * (8 * L / (ν₁ * (t * ρ)) ^ 2 + 4) := by
          gcongr
      _ = 64 * D / (ν₁ * ρ ^ 2) * L * (t * t ^ (-d') / t ^ 2) +
            32 * ν₁ * D * (t * t ^ (-d')) := by
          field_simp
          ring
      _ ≤ 64 * D / (ν₁ * ρ ^ 2) * L * Q + 32 * ν₁ * D * Q := by
          rw [hX2]
          gcongr
  have hA : 0 ≤ 36 * ν₁ * D := by positivity
  have hB : 0 ≤ 64 * D / (ν₁ * ρ ^ 2) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hA hL) hQ0, mul_nonneg hB hQ0]

/- The regret bound of HOO for the expected sum of the costs `f* - f(X_t)` of the first `n ≥ 2`
rounds: under geometrically shrinking regions with constants `ν₁ > 0`, `0 < ρ < 1` and `ν₂ > 0`, and
a weakly Lipschitz mean-payoff function, for every real `d'` larger than a
`4 ν₁ / ν₂`-near-optimality dimension through packing numbers, there is `γ`, not depending on `n`,
the tie-breaking rules, the point kernels or the strategy, with the bound
`γ n^{(d'+1)/(d'+2)} (log n)^{1/(d'+2)}`. The depth `H` is the least integer with
`ρ^H ≤ (log n / n)^{1/(d'+2)}`. -/
theorem exists_integral_sum_sub_meanPayoff_le [Nonempty X]
    (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) {ν : NoisyEvaluations X}
    (hf : IsWeaklyLipschitz ν ℓ) (hν₁ : 0 < ν₁) (hρ : ρ ∈ Set.Ioo 0 1) (hν₂ : 0 < ν₂)
    {d : EReal} (hd : IsPackingNearOptimalityDimension ν ℓ (4 * ν₁ / ν₂) d) {d' : ℝ}
    (hd' : d < d') :
    ∃ γ, ∀ (τ : ℕ → Node 2 → Fin 2) (κ : PointKernels T) (π : Strategy X),
      (∀ t η, π.kernel t η = hoo T ν₁ ρ τ κ t η) → ∀ n : ℕ, 2 ≤ n →
        ∫ η, ∑ s : Fin n, (bestMeanPayoff ν - meanPayoff ν (η s).1) ∂interaction ν π n ≤
          γ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * Real.log n ^ (1 / (d' + 2))) := by
  obtain ⟨C, hC1, hC⟩ := hT.exists_card_nearOptimalNodes_le hν₁ hρ hν₂ hf hd hd'
  have hd'0 : 0 < d' := EReal.coe_pos.1 (hd.nonneg.trans_lt hd')
  set q := ρ ^ (-(1 + d')) with hq_def
  have hq : 1 < q := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hρ.1 hρ.2 (by linarith)
  have hD : 0 ≤ C * ν₂ ^ (-d') := mul_nonneg (by linarith) (Real.rpow_nonneg hν₂.le _)
  set K := 36 * ν₁ * (C * ν₂ ^ (-d')) + 64 * (C * ν₂ ^ (-d')) / (ν₁ * ρ ^ 2) with hK_def
  have hK : 0 ≤ K :=
    add_nonneg (mul_nonneg (by positivity) hD) (div_nonneg (mul_nonneg (by norm_num) hD)
      (by have := hρ.1; positivity))
  set γ := 4 * ν₁ + K / (q - 1) * (1 + 1 / Real.log 2) * q with hγ
  refine ⟨γ, fun τ κ π hπ n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hL_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hnR
  have hL : 0 < L := hlog2.trans_le hL2
  have hLn : L < n := (Real.log_le_sub_one_of_pos hn0).trans_lt (by linarith)
  set e := 1 / (d' + 2) with he_def
  have he : 0 < e := by positivity
  have he1 : (d' + 1) / (d' + 2) = 1 - e := by
    rw [he_def]
    field_simp
    ring
  have hLn0 : 0 ≤ L / n := (div_pos hL hn0).le
  have ha0 : 0 < (L / n) ^ e := Real.rpow_pos_of_pos (div_pos hL hn0) _
  have ha1 : (L / n) ^ e < 1 := Real.rpow_lt_one hLn0 ((div_lt_one hn0).2 hLn) he
  -- The depth `H`.
  have hex : ∃ H : ℕ, ρ ^ H ≤ (L / n) ^ e :=
    let ⟨H, hH⟩ := exists_pow_lt_of_lt_one ha0 hρ.2
    ⟨H, hH.le⟩
  set H := Nat.find hex
  have hH : ρ ^ H ≤ (L / n) ^ e := Nat.find_spec hex
  have hH0 : H ≠ 0 := by
    intro h0
    have := hH
    rw [h0, pow_zero] at this
    linarith
  have hHmin : (L / n) ^ e < ρ ^ (H - 1) := lt_of_not_ge (Nat.find_min hex (by omega))
  -- The bound before the choice of `H`.
  have hG := integral_sum_sub_meanPayoff_le hT hf hν₁ hρ.1 τ κ hπ H hn1
  rw [← hL_def] at hG
  have hS : ∑ h ∈ range H, 4 * (ν₁ * ρ ^ (h : ℝ)) * ((T.nearOptimalNodes ν ν₁ ρ h).card : ℝ) +
      ∑ h ∈ range H, 4 * (ν₁ * ρ ^ (h : ℝ)) * ((T.exitNodes ν ν₁ ρ h).card : ℝ) *
        (8 * L / (ν₁ * ρ ^ ((h + 1 : ℕ) : ℝ)) ^ 2 + 4) ≤
      K * (1 + L) * ∑ h ∈ range H, q ^ h :=
    sum_costs_le hν₁ hρ hν₂ (by linarith) hL.le
      (fun h ↦ (T.nearOptimalNodes ν ν₁ ρ h).card) (fun h ↦ (T.exitNodes ν ν₁ ρ h).card) hC
      (fun h ↦ TreeOfCoverings.card_exitNodes_le _ h) H
  have hgeom : ∑ h ∈ range H, q ^ h ≤ q ^ H / (q - 1) := by
    rw [geom_sum_eq hq.ne']
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hqH : q ^ H ≤ q * ((L / n) ^ e) ^ (-(1 + d')) := by
    have hpow : q ^ (H - 1) = (ρ ^ (H - 1)) ^ (-(1 + d')) := by
      rw [← Real.rpow_natCast ρ, ← Real.rpow_mul hρ.1.le, mul_comm, Real.rpow_mul hρ.1.le,
        Real.rpow_natCast]
    calc q ^ H = q * q ^ (H - 1) := by
          rw [← pow_succ']
          congr 1
          omega
      _ = q * (ρ ^ (H - 1)) ^ (-(1 + d')) := by rw [hpow]
      _ ≤ q * ((L / n) ^ e) ^ (-(1 + d')) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha0 hHmin.le (by linarith))
            (by linarith)
  -- The two terms at this `H`.
  have hM1 : (n : ℝ) * (L / n) ^ e = (n : ℝ) ^ ((d' + 1) / (d' + 2)) * L ^ e := by
    rw [Real.div_rpow hL.le hn0.le, he1, Real.rpow_sub hn0, Real.rpow_one]
    ring
  have hM2 : L * ((L / n) ^ e) ^ (-(1 + d')) = (n : ℝ) ^ ((d' + 1) / (d' + 2)) * L ^ e := by
    rw [← Real.rpow_mul hLn0, show e * -(1 + d') = -(1 - e) by rw [he_def]; field_simp; ring,
      Real.rpow_neg hLn0, Real.div_rpow hL.le hn0.le, inv_div, he1, Real.rpow_sub hL,
      Real.rpow_one]
    have hLe : 0 < L ^ e := Real.rpow_pos_of_pos hL _
    field_simp
  have hρH : ρ ^ (H : ℝ) = ρ ^ H := Real.rpow_natCast ρ H
  have hL' : 1 + L ≤ (1 + 1 / Real.log 2) * L := by
    have : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL2
    have e2 : (1 + 1 / Real.log 2) * L = L + L / Real.log 2 := by ring
    linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hT1 : (n : ℝ) * (4 * (ν₁ * ρ ^ (H : ℝ))) ≤
      4 * ν₁ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * L ^ e) := by
    rw [hρH, ← hM1]
    have : ν₁ * ρ ^ H ≤ ν₁ * (L / n) ^ e := mul_le_mul_of_nonneg_left hH hν₁.le
    nlinarith
  have hT2 : K * (1 + L) * ∑ h ∈ range H, q ^ h ≤
      K / (q - 1) * (1 + 1 / Real.log 2) * q *
        ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * L ^ e) := by
    rw [← hM2]
    calc K * (1 + L) * ∑ h ∈ range H, q ^ h ≤ K * (1 + L) * (q ^ H / (q - 1)) := by
          gcongr
      _ = K / (q - 1) * (1 + L) * q ^ H := by field_simp
      _ ≤ K / (q - 1) * ((1 + 1 / Real.log 2) * L) * (q * ((L / n) ^ e) ^ (-(1 + d'))) := by
          gcongr
      _ = K / (q - 1) * (1 + 1 / Real.log 2) * q * (L * ((L / n) ^ e) ^ (-(1 + d'))) := by
          ring
  calc ∫ η, ∑ s : Fin n, (bestMeanPayoff ν - meanPayoff ν (η s).1) ∂interaction ν π n
      ≤ _ := hG
    _ ≤ 4 * ν₁ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * L ^ e) +
          K / (q - 1) * (1 + 1 / Real.log 2) * q *
            ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * L ^ e) := by
        linarith
    _ = γ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * L ^ e) := by
        rw [hγ]
        ring

/-! ### The regret bound -/

/- The regret bound of HOO for given tie-breaking rules: under geometrically shrinking regions with
constants `ν₁ > 0`, `0 < ρ < 1` and `ν₂ > 0`, and a weakly Lipschitz mean-payoff function, for
every real `d'` larger than a `4 ν₁ / ν₂`-near-optimality dimension through packing numbers, there
is `γ`, not depending on `n`, the tie-breaking rules, the point kernels or the strategy, with
`E[R_n] ≤ γ n^{(d'+1)/(d'+2)} (log n)^{1/(d'+2)}` for `n ≥ 2`. -/
theorem exists_integral_pseudoRegret_le [Nonempty X]
    (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) {ν : NoisyEvaluations X}
    (hf : IsWeaklyLipschitz ν ℓ) (hν₁ : 0 < ν₁) (hρ : ρ ∈ Set.Ioo 0 1) (hν₂ : 0 < ν₂)
    {d : EReal} (hd : IsPackingNearOptimalityDimension ν ℓ (4 * ν₁ / ν₂) d) {d' : ℝ}
    (hd' : d < d') :
    ∃ γ, ∀ (τ : ℕ → Node 2 → Fin 2) (κ : PointKernels T) (π : Strategy X),
      (∀ t η, π.kernel t η = hoo T ν₁ ρ τ κ t η) → ∀ n : ℕ, 2 ≤ n →
        ∫ η, pseudoRegret ν n η ∂interaction ν π n ≤
          γ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * Real.log n ^ (1 / (d' + 2))) := by
  obtain ⟨γ, hγ⟩ := exists_integral_sum_sub_meanPayoff_le hT hf hν₁ hρ hν₂ hd hd'
  refine ⟨γ, fun τ κ π hπ n hn ↦ ?_⟩
  simp_rw [pseudoRegret_eq_sum]
  exact hγ τ κ π hπ n hn

/-- **Regret of HOO.** Let $(P_{h,i})$ be a tree of coverings of a measurable space $\mathcal X$,
$\nu_1 > 0$ and $0 < \rho < 1$, and let $\ell$ be a dissimilarity on $\mathcal X$ such that the
regions shrink geometrically with constants $\nu_1$, $\rho$ and some $\nu_2 > 0$. Let $\nu$ be a
Markov kernel from $\mathcal X$ to $[0, 1]$ whose mean-payoff function $f$ is weakly Lipschitz
with respect to $\ell$, and let $d$ be the $4\nu_1/\nu_2$-near-optimality dimension of $f$ with
respect to $\ell$, which is defined, as under these hypotheses the packing numbers it uses are
defined (see the proof). Then for every real $d' > d$ there is a constant $\gamma$ such that every
run of HOO with parameters $\nu_1$ and $\rho$ satisfies, for every $n \ge 2$,

$$
\mathbb E[R_n] \le \gamma \, n^{(d'+1)/(d'+2)} (\log n)^{1/(d'+2)},
$$

where $R_n$ is the cumulative pseudo-regret and the powers are real powers. The constant
$\gamma$ depends on $d'$, on the parameters $\nu_1$, $\rho$, $\nu_2$, $\ell$ and the tree, and on
$\nu$; it does not depend on $n$, on the tie-breaking rule or on the choice of the points. If
$d = \infty$ there is no such $d'$.

The runs are the source's run, with random tie-breaking, which is the run of HOO with random
tie-breaking (`coinRun`) with these parameters, any point kernels and the noisy evaluations given by
the Markov kernel, and every run with tie-breaking rules given for each round, the interaction
(`interaction`) of these noisy evaluations with a strategy whose kernels are those of HOO (`hoo`)
with these parameters, any tie-breaking rules and any point kernels. $R_n$ is the cumulative
pseudo-regret (`pseudoRegret`) of the history. The near-optimality dimension is an extended real
`d` with `IsPackingNearOptimalityDimension ν ℓ (4 * ν₁ / ν₂) d`: the statement says that one
exists and gives the bound for every such `d`. The constant `γ` is chosen before the tie-breaking
rules, the point kernels, the strategy and `n`, and the same `γ` bounds both kinds of runs; `log`
is the natural logarithm. The space is nonempty, as its regions are. Rounds and indices
are counted from `0`, as for `hoo`: the source's node $(h, i)$ is the node `(h, i - 1)` of
`Node 2`.

The source states: "Consider HOO tuned with parameters such that Assumptions A1 and A2 hold for
some dissimilarity $\ell$. Let $d$ be the $4\nu_1/\nu_2$–near-optimality dimension of the
mean-payoff function $f$ w.r.t. $\ell$. Then, for all $d' > d$, there exists a constant $\gamma$
such that for all $n \ge 1$,
$\mathbb E R_n \le \gamma n^{(d'+1)/(d'+2)} (\ln n)^{1/(d'+2)}$" (Theorem 6, p. 1670), with
Assumptions A1 and A2 as for the plays below a suboptimal node (`integral_count_coinRun_le`). The
statement is modified for $n = 1$: there the source's right side is $0$, while
$\mathbb E[R_1] = f^* - \mathbb E[f(X_1)]$ can be positive, so the bound is stated for $n \ge 2$.
The proof follows the four steps of the source's proof (pp. 1682–1684), with these precisions. The
packing numbers that the near-optimality dimension uses are shown to be defined: at most $2^g$
disjoint balls of radius $\varepsilon$ fit when $\nu_1 \rho^g < \varepsilon$, as two centers in one
region of depth $g$ would lie in each other's balls. The source's decomposition of the nodes into
the descendants of $I_H$, the nodes of the $I_h$, $h < H$, and the descendants of the $J_h$,
$1 \le h \le H$, is used as a covering only: each round is charged through the first ancestor of
its node that is not near-optimal. The source takes $\rho^H$ "of the order of"
$(n / \ln n)^{-1/(d'+2)}$; here $H$ is the least integer with
$\rho^H \le (\log n / n)^{1/(d'+2)}$, and $1 + \log n \le (1 + 1/\log 2) \log n$ for $n \ge 2$.
The bound for the run with random tie-breaking follows by averaging over the coins the bound for
the tie-breaking rules they give (`exists_integral_pseudoRegret_le`), which holds uniformly in these
rules.

Source: S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
Learning Research 12 (2011), 1655–1695, Section 4.1, Assumptions A1 and A2 (pp. 1665–1666),
Theorem 6 (p. 1670), and Appendix A.1, its proof (pp. 1682–1684). -/
theorem integral_pseudoRegret_coinRun_le [Nonempty X] {T : TreeOfCoverings X}
    {ℓ : Dissimilarity X} {ν₁ ρ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hρ : ρ ∈ Set.Ioo 0 1) (hν₂ : 0 < ν₂)
    (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) {ν : NoisyEvaluations X}
    (hf : IsWeaklyLipschitz ν ℓ) :
    (∃ d, IsPackingNearOptimalityDimension ν ℓ (4 * ν₁ / ν₂) d) ∧
      ∀ d, IsPackingNearOptimalityDimension ν ℓ (4 * ν₁ / ν₂) d → ∀ d' : ℝ, d < d' →
        ∃ γ : ℝ, (∀ (κ : PointKernels T) (n : ℕ), 2 ≤ n →
            ∫ p, pseudoRegret ν n p.2 ∂coinRun T ν₁ ρ κ ν n ≤
              γ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * Real.log n ^ (1 / (d' + 2)))) ∧
          ∀ (τ : ℕ → Node 2 → Fin 2) (κ : PointKernels T) (π : Strategy X),
            (∀ t η, π.kernel t η = hoo T ν₁ ρ τ κ t η) → ∀ n : ℕ, 2 ≤ n →
              ∫ η, pseudoRegret ν n η ∂interaction ν π n ≤
                γ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * Real.log n ^ (1 / (d' + 2))) := by
  refine ⟨hT.exists_isPackingNearOptimalityDimension hν₁ hρ ν _, fun d hd d' hd' ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := exists_integral_pseudoRegret_le hT hf hν₁ hρ hν₂ hd hd'
  refine ⟨γ, fun κ n hn ↦ ?_, hγ⟩
  have hg : Measurable fun p : Coins n × History X n ↦ pseudoRegret ν n p.2 :=
    (measurable_pseudoRegret ν n).comp measurable_snd
  have hgC : ∀ p : Coins n × History X n, |pseudoRegret ν n p.2| ≤ n := fun p ↦ by
    rw [abs_of_nonneg (pseudoRegret_nonneg ν _), pseudoRegret_eq_sum]
    calc ∑ s : Fin n, (bestMeanPayoff ν - meanPayoff ν (p.2 s).1)
        ≤ ∑ _s : Fin n, (1 : ℝ) := sum_le_sum fun s _ ↦ by
          have h1 := bestMeanPayoff_mem_Icc (ν : X → Measure I)
          have h2 := meanPayoff_mem_Icc (ν : X → Measure I) (p.2 s).1
          linarith [h1.2, h2.1]
      _ = n := by simp
  rw [integral_coinRun hg hgC]
  calc ∫ c, ∫ η, pseudoRegret ν n η
        ∂interaction ν (hooStrategy T ν₁ ρ (coinRule c) κ) n ∂coinLaw n
      ≤ ∫ _c, γ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * Real.log n ^ (1 / (d' + 2))) ∂coinLaw n :=
        integral_mono Integrable.of_finite (integrable_const _) fun c ↦
          hγ (coinRule c) κ _ (hooStrategy_kernel_apply T ν₁ ρ (coinRule c) κ) n hn
    _ = γ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * Real.log n ^ (1 / (d' + 2))) := by simp

end HOO

end Cslib.MachineLearning.OptimisticOptimization
