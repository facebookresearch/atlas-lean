/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Biomass in homogeneous flow stream networks

Each link carries movement both ways, so a connected simple graph records exactly the
irreducible support of the movement operator. We sum incoming minus outgoing flux on
links: collecting the outgoing terms gives the negative column sum on the diagonal.

Detailed balance gives a positive null vector. To compare states, scale one until it
first touches the other. Equality propagates along links unless a growing patch makes
the comparison strict. This also gives uniqueness without a stability assumption.

## References

* [T. D. Nguyen et al., *Impact of resource distributions on the competition of species in
  stream environment* (Definitions 4.1 and 4.2, Lemma 4.3 and Theorem 4.4, numbering of
  arXiv:2306.05555) (not read; unverified)][nguyen2023stream].
-/

@[expose] public noncomputable section

namespace MathlibExt.Biology.Ecology

/-- A homogeneous flow stream network has a connected graph of bidirectional links.
The levels cover the integers from zero through any attained level. Each link joins
consecutive levels, with positive downstream drift `q` in addition to the positive
random movement rate `d` in both directions.

Source: [T. D. Nguyen et al., *Impact of resource distributions on the competition of species
in stream environment* (Definitions 4.1 and 4.2, numbering of
arXiv:2306.05555) (not read; unverified)][nguyen2023stream]. -/
structure StreamNetwork (V : Type*) where
  graph : SimpleGraph V
  connected : graph.Connected
  level : V → ℕ
  attained : ∀ i n, n ≤ level i → ∃ j, level j = n
  step : ∀ ⦃i j⦄, graph.Adj i j → level j = level i + 1 ∨ level i = level j + 1
  d : ℝ
  q : ℝ
  d_pos : 0 < d
  q_pos : 0 < q

namespace StreamNetwork

open Finset Set

variable {V : Type*} (N : StreamNetwork V)

/-- Movement per individual from `i` to `j`, zero off the links. -/
def rate (i j : V) : ℝ := by
  classical
  exact if N.graph.Adj i j then if N.level i < N.level j then N.d + N.q else N.d else 0

/-- The geometric profile `(1 + q/d) ^ level`, equal to one at every upstream end. -/
def profile (i : V) : ℝ := (1 + N.q / N.d) ^ N.level i

lemma one_le_profile (i : V) : 1 ≤ N.profile i :=
  one_le_pow₀ (le_add_of_nonneg_right (div_nonneg N.q_pos.le N.d_pos.le))

lemma profile_pos (i : V) : 0 < N.profile i := lt_of_lt_of_le zero_lt_one (N.one_le_profile i)

private lemma rate_pos {i j : V} (h : N.graph.Adj i j) : 0 < N.rate i j := by
  simp only [rate, ite_eq_left h]
  split
  · exact add_pos N.d_pos N.q_pos
  · exact N.d_pos

private lemma rate_nonneg (i j : V) : 0 ≤ N.rate i j := by
  by_cases h : N.graph.Adj i j
  · exact (N.rate_pos h).le
  · simp [rate, h]

private lemma balance_down {i j : V} (h : N.graph.Adj i j) (e : N.level j = N.level i + 1) :
    N.rate i j * N.profile i = N.rate j i * N.profile j := by
  have hd := N.d_pos
  simp only [rate, ite_eq_left h, ite_eq_left h.symm, profile, e, Nat.lt_succ_self,
    Nat.not_succ_lt_self, ite_true, ite_false, pow_succ]
  field_simp

/-- The two fluxes on any link balance at the geometric profile. -/
theorem detailedBalance (i j : V) : N.rate i j * N.profile i = N.rate j i * N.profile j := by
  by_cases h : N.graph.Adj i j
  · rcases N.step h with e | e
    · exact N.balance_down h e
    · exact (N.balance_down h.symm e).symm
  · have h' : ¬N.graph.Adj j i := fun a => h a.symm
    simp [rate, h, h']

variable [Fintype V]

/-- On a finite set of patches, the connection operator `L` gives net movement at `i`
by summing immigration from each patch `j` minus emigration from `i` to `j`. -/
def movement (u : V → ℝ) (i : V) : ℝ := ∑ j, (N.rate j i * u j - N.rate i j * u i)

/-- On a finite set of patches, the single-species vector field at patch `i` is
`N.movement u i + r i * u i * (1 - u i / k)`, with growth rates `r` and common capacity `k`.
The definition allows `k = 0`: Lean then sets `u i / k = 0`, so the local growth term
is `r i * u i`. -/
def field (r : V → ℝ) (k : ℝ) (u : V → ℝ) (i : V) : ℝ :=
  N.movement u i + r i * u i * (1 - u i / k)

/-- On a finite set of patches, every scalar multiple of the geometric profile is a
null vector of the connection operator. -/
theorem movement_profile (c : ℝ) (i : V) : N.movement (fun j => c * N.profile j) i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  linear_combination c * N.detailedBalance j i

private lemma contact_le {u v : V → ℝ} {i : V} (huv : u ≤ v) (hi : u i = v i) :
    N.movement u i ≤ N.movement v i := by
  unfold movement
  exact Finset.sum_le_sum fun j _ => by
    rw [hi]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (huv j) (N.rate_nonneg j i)) _

/-- For ordered states on a finite set of patches, suppose net movement in the larger
state is no greater wherever both states coincide. Then a single coincidence forces
equality throughout the network. -/
theorem propagate {u v : V → ℝ} (huv : u ≤ v) {a : V} (ha : u a = v a)
    (hflow : ∀ i, u i = v i → N.movement v i ≤ N.movement u i) : u = v := by
  funext b
  have hab := (N.graph.reachable_iff_reflTransGen a b).mp (N.connected.preconnected a b)
  induction hab with
  | refl => exact ha
  | @tail i j _ hij hi =>
    by_contra hne
    apply (hflow i hi).not_gt
    unfold movement
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, mem_univ _, ?_⟩
    · rw [hi]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left (huv l) (N.rate_nonneg l i)) _
    · rw [hi]
      exact sub_lt_sub_right (mul_lt_mul_of_pos_left (lt_of_le_of_ne (huv j) hne)
        (N.rate_pos hij.symm)) _

omit [Fintype V] in
private lemma scale_to_contact [Finite V] (N : StreamNetwork V) {u v : V → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∃ c : ℝ, 0 < c ∧ u ≤ (fun i => c * v i) ∧ ∃ i, u i = c * v i := by
  let := N.connected.nonempty
  let := Fintype.ofFinite V
  obtain ⟨a, _, ha⟩ := univ.exists_max_image (fun i => u i / v i) univ_nonempty
  exact ⟨u a / v a, div_pos (hu a) (hv a),
    fun i => (div_le_iff₀ (hv i)).mp (ha i (mem_univ i)), a,
    (div_mul_cancel₀ _ (hv a).ne').symm⟩

/-- On a finite set of patches, every positive null vector of the connection operator
is a positive multiple of the geometric profile.

Source: [T. D. Nguyen et al., *Impact of resource distributions on the competition of species
in stream environment* (Lemma 4.3, numbering of
arXiv:2306.05555) (not read; unverified)][nguyen2023stream]. -/
theorem nullVector {u : V → ℝ} (hu : ∀ i, 0 < u i) (h : N.movement u = 0) :
    ∃ c : ℝ, 0 < c ∧ u = fun i => c * N.profile i := by
  obtain ⟨c, hc, hle, a, ha⟩ := N.scale_to_contact hu N.profile_pos
  refine ⟨c, hc, N.propagate hle ha fun i _ => ?_⟩
  rw [N.movement_profile, h]
  exact le_rfl

variable {r : V → ℝ} {k : ℝ}

/-- On a finite set of patches, scaling a state scales its field linearly except for
a quadratic correction from local competition. -/
theorem field_scale (v : V → ℝ) (c : ℝ) (i : V) :
    N.field r k (fun j => c * v j) i =
      c * N.field r k v i - r i * c * (c - 1) * (v i)^2 / k := by
  have hm : N.movement (fun j => c * v j) i = c * N.movement v i := by
    unfold movement
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold field
  rw [hm]
  ring

/-- On a finite set of patches, the single-species field is cooperative: at each patch
where two ordered states coincide, the rates of change have the same order. -/
theorem field_contact {u v : V → ℝ} {i : V} (huv : u ≤ v) (hi : u i = v i) :
    N.field r k u i ≤ N.field r k v i := by
  unfold field
  rw [hi]
  exact add_le_add_left (N.contact_le huv hi) _

-- A positive subsolution cannot cross a positive supersolution. If the scale exceeds
-- one, each contact point must have zero growth, but contact spreads to every patch.
private lemma compare_positive (hr : ∀ i, 0 ≤ r i) (hr' : 0 < ∑ i, r i) (hk : 0 < k)
    {u v : V → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hsub : 0 ≤ N.field r k u) (hsuper : N.field r k v ≤ 0) : u ≤ v := by
  obtain ⟨c, hc, hle, a, ha⟩ := N.scale_to_contact hu hv
  by_cases h : c ≤ 1
  · exact fun i => (hle i).trans (mul_le_of_le_one_left (hv i).le h)
  have hc' := sub_pos.mpr (lt_of_not_ge h)
  have hz (i : V) (hi : u i = c * v i) : r i = 0 := by
    by_contra hne
    have hri := lt_of_le_of_ne (hr i) (Ne.symm hne)
    have hp : 0 < r i * c * (c - 1) * (v i)^2 / k :=
      div_pos (mul_pos (mul_pos (mul_pos hri hc) hc') (sq_pos_of_pos (hv i))) hk
    have hh : 0 ≤ N.field r k (fun j => c * v j) i :=
      (hsub i).trans (N.field_contact hle hi)
    rw [field_scale] at hh
    exact hp.not_ge ((sub_nonneg.mp hh).trans (mul_nonpos_of_nonneg_of_nonpos hc.le (hsuper i)))
  have he : u = fun i => c * v i := by
    refine N.propagate hle ha fun i hi => ?_
    have hs : 0 ≤ N.field r k u i := hsub i
    have ht : N.field r k (fun j => c * v j) i ≤ 0 := by
      rw [field_scale, hz i hi]
      simpa using mul_nonpos_of_nonneg_of_nonpos hc.le (show N.field r k v i ≤ 0 from hsuper i)
    simpa only [field, hi, add_le_add_iff_right] using ht.trans hs
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hr j)).mp hr'
  exact (hi.ne' (hz i (congrFun he i))).elim

private lemma upper (hr : ∀ i, 0 ≤ r i) (hk : 0 < k) :
    N.field r k (fun i => k * N.profile i) ≤ 0 := by
  intro i
  change N.field _ _ _ _ ≤ (0 : ℝ)
  rw [field, movement_profile, zero_add]
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hr i) (mul_pos hk (N.profile_pos i)).le)
  rw [mul_div_cancel_left₀ _ hk.ne']
  exact sub_nonpos.mpr (N.one_le_profile i)

/-- On a finite set of patches with nonnegative growth rates and positive common
capacity, the single-species field has a componentwise positive equilibrium. We project
a step of the field onto a box bounded by two multiples of the null vector and apply
Brouwer's theorem. -/
theorem exists_positive_equilibrium (hr : ∀ i, 0 ≤ r i) (hk : 0 < k) :
    ∃ u : V → ℝ, (∀ i, 0 < u i) ∧ N.field r k u = 0 := by
  let := N.connected.nonempty
  obtain ⟨a, _, ha⟩ := univ.exists_max_image N.profile univ_nonempty
  let lo := fun i => k / N.profile a * N.profile i
  let hi := fun i => k * N.profile i
  have hlo (i) : lo i ≤ k := by
    calc
      _ ≤ k / N.profile a * N.profile a :=
        mul_le_mul_of_nonneg_left (ha i (mem_univ i)) (div_pos hk (N.profile_pos a)).le
      _ = k := div_mul_cancel₀ _ (N.profile_pos a).ne'
  have hlohi : lo ≤ hi := fun i =>
    (hlo i).trans (le_mul_of_one_le_right hk.le (N.one_le_profile i))
  have hpos (i) : 0 < lo i := mul_pos (div_pos hk (N.profile_pos a)) (N.profile_pos i)
  have hsub (i) : 0 ≤ N.field r k lo i := by
    rw [field, show N.movement lo i = 0 from N.movement_profile _ i, zero_add]
    exact mul_nonneg (mul_nonneg (hr i) (hpos i).le) (sub_nonneg.mpr ((div_le_one hk).mpr (hlo i)))
  let T := fun (x : V → ℝ) i => max (lo i) (min (hi i) (x i + N.field r k x i))
  have hT : Continuous T := by
    unfold T field movement
    fun_prop
  have hmap : MapsTo T (Icc lo hi) (Icc lo hi) := fun _ _ =>
    ⟨fun _ => le_max_left _ _, fun i => max_le (hlohi i) (min_le_left _ _)⟩
  obtain ⟨u, hu, he⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    isCompact_Icc (convex_Icc lo hi) (Set.nonempty_Icc.mpr hlohi) hT.continuousOn hmap
  refine ⟨u, fun i => (hpos i).trans_le (hu.1 i), ?_⟩
  funext i
  have heq : max (lo i) (min (hi i) (u i + N.field r k u i)) = u i := congrFun he i
  change N.field _ _ _ _ = (0 : ℝ)
  rcases lt_trichotomy (N.field r k u i) 0 with h | h | h
  · have hlt : lo i < u i := (hu.1 i).lt_of_ne fun e =>
      h.not_ge ((hsub i).trans (N.field_contact hu.1 e))
    exact ((max_lt hlt (lt_of_le_of_lt (min_le_right _ _) (add_lt_of_neg_right _ h))).ne heq).elim
  · exact h
  · have hlt : u i < hi i := (hu.2 i).lt_of_ne fun e =>
      h.not_ge ((N.field_contact hu.2 e).trans (N.upper hr hk i))
    exact ((lt_of_lt_of_le (lt_min hlt (lt_add_of_pos_right _ h)) (le_max_right _ _)).ne'
      heq).elim

/-- On a finite set of patches with nonnegative growth rates of positive sum and
positive common capacity, the single-species field has exactly one positive equilibrium.

Source: [T. D. Nguyen et al., *Impact of resource distributions on the competition of species
in stream environment* (Lemma 2.1, numbering of
arXiv:2306.05555) (not read; unverified)][nguyen2023stream]. -/
theorem existsUnique_positive_equilibrium (hr : ∀ i, 0 ≤ r i) (hr' : 0 < ∑ i, r i) (hk : 0 < k) :
    ∃! u : V → ℝ, (∀ i, 0 < u i) ∧ N.field r k u = 0 := by
  obtain ⟨u, hu, he⟩ := N.exists_positive_equilibrium hr hk
  refine ⟨u, ⟨hu, he⟩, ?_⟩
  rintro v ⟨hv, hv'⟩
  exact le_antisymm (N.compare_positive hr hr' hk hv hu hv'.ge he.le)
    (N.compare_positive hr hr' hk hu hv he.ge hv'.le)

/-- On a homogeneous flow stream network with finitely many patches, nonnegative growth
rates of positive sum and common capacity `k > 0`, total biomass at the positive equilibrium
is at most `k` times the sum of the geometric profile. If only level-zero patches have
resources, the equilibrium is exactly `k` times the profile and the bound is attained.

Source: [T. D. Nguyen et al., *Impact of resource distributions on the competition of species
in stream environment* (Theorem 4.4, numbering of
arXiv:2306.05555) (not read; unverified)][nguyen2023stream]. -/
theorem totalBiomass_bound (hr : ∀ i, 0 ≤ r i) (hr' : 0 < ∑ i, r i) (hk : 0 < k)
    {u : V → ℝ} (hu : ∀ i, 0 < u i) (he : N.field r k u = 0) :
    (∑ i, u i) ≤ k * ∑ i, N.profile i ∧
      ((∀ i, 0 < N.level i → r i = 0) →
        (∀ i, u i = k * N.profile i) ∧ (∑ i, u i) = k * ∑ i, N.profile i) := by
  have hp (i) := mul_pos hk (N.profile_pos i)
  have hle := N.compare_positive hr hr' hk hu hp he.ge (N.upper hr hk)
  refine ⟨by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hle i, ?_⟩
  intro hup
  have hsub : 0 ≤ N.field r k (fun i => k * N.profile i) := by
    intro i
    rw [field, movement_profile, Pi.zero_apply]
    rcases Nat.eq_zero_or_pos (N.level i) with h | h
    · simp [profile, h, hk.ne']
    · simp [hup i h]
  have heq := le_antisymm hle (N.compare_positive hr hr' hk hp hu hsub he.le)
  exact ⟨congrFun heq, by rw [heq, Finset.mul_sum]⟩

end StreamNetwork

end MathlibExt.Biology.Ecology
