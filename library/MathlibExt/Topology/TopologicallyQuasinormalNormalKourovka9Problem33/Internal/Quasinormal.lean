/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Topologically quasinormal subgroups

Let `Q` be a topologically quasinormal subgroup of a topological group. The closure of `A * Q` is a
subgroup for every subgroup `A`, topological quasinormality passes to closed subgroups and to
quotients, and an element none of whose nontrivial powers returns to a small neighbourhood of `Q`
normalizes `Q`.
-/

public section

open Filter Topology MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33Wanted
open scoped Pointwise

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Q : Subgroup G}

/-- The normalizer of a closed subgroup is closed. -/
lemma isClosed_normalizer (hQ : IsClosed (Q : Set G)) :
    IsClosed (Subgroup.normalizer (Q : Set G) : Set G) := by
  have : (Subgroup.normalizer (Q : Set G) : Set G) =
      ⋂ q ∈ Q, ((fun g => g * q * g⁻¹) ⁻¹' (Q : Set G) ∩ (fun g => g⁻¹ * q * g) ⁻¹' Q) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun h q hq => ⟨(Subgroup.mem_normalizer_iff.mp h q).mp hq,
      (Subgroup.mem_normalizer_iff''.mp h q).mp hq⟩, fun h => Subgroup.mem_normalizer_iff.mpr
      fun q => ⟨fun hq => (h q hq).1, fun hq => ?_⟩⟩
    simpa [mul_assoc] using (h _ hq).2
  rw [this]
  exact isClosed_biInter fun q _ => (hQ.preimage (by fun_prop)).inter (hQ.preimage (by fun_prop))

/-! ### Restriction, images and joins -/

private lemma of_subset (hQ : IsClosed (Q : Set G)) (h : ∀ A : Subgroup G, IsClosed (A : Set G) →
    (Q : Set G) * (A : Set G) ⊆ closure ((A : Set G) * (Q : Set G))) :
    IsTopologicallyQuasinormal Q := by
  refine ⟨hQ, fun A hA => Set.Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_minimal (h A hA) isClosed_closure)⟩
  have := Set.inv_subset_inv.mpr (h A hA)
  rwa [inv_closure, mul_inv_rev, mul_inv_rev, inv_coe_set, inv_coe_set] at this

/-- Topological quasinormality passes to closed subgroups that contain `Q`. -/
lemma isTopologicallyQuasinormal_subgroupOf (hQ : IsTopologicallyQuasinormal Q) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hQH : Q ≤ H) : IsTopologicallyQuasinormal (Q.subgroupOf H) := by
  refine of_subset (hQ.1.preimage continuous_subtype_val) fun A hA => ?_
  rintro _ ⟨q, hq, a, ha, rfl⟩
  have h1 : (q : G) * a ∈ closure (((A.map H.subtype : Subgroup G) : Set G) * (Q : Set G)) := by
    rw [hQ.2 _ (hH.isClosedEmbedding_subtypeVal.isClosedMap _ hA)]
    exact subset_closure ⟨q, hq, a, ⟨a, ha, rfl⟩, rfl⟩
  refine closure_subtype.mpr (closure_mono ?_ h1)
  rintro _ ⟨_, ⟨b, hb, rfl⟩, r, hr, rfl⟩
  exact ⟨b * ⟨r, hQH hr⟩, ⟨b, hb, _, hr, rfl⟩, rfl⟩

omit [IsTopologicalGroup G] in
/-- Topological quasinormality passes to image closures under continuous surjective morphisms. -/
lemma isTopologicallyQuasinormal_map (hQ : IsTopologicallyQuasinormal Q) {L : Type} [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] {f : G →* L} (hf : Continuous f)
    (hs : Function.Surjective f) : IsTopologicallyQuasinormal (Q.map f).topologicalClosure := by
  refine of_subset (Subgroup.isClosed_topologicalClosure _) fun A hA => ?_
  rintro _ ⟨b, hb, a, ha, rfl⟩
  obtain ⟨x, rfl⟩ := hs a
  refine closure_minimal (t := (fun z => z * f x) ⁻¹'
    closure ((A : Set L) * ((Q.map f).topologicalClosure : Set L))) ?_
    (isClosed_closure.preimage (continuous_mul_const _)) hb
  rintro _ ⟨q, hq, rfl⟩
  have h1 : q * x ∈ closure (((A.comap f : Subgroup G) : Set G) * (Q : Set G)) := by
    rw [hQ.2 _ (hA.preimage hf)]
    exact subset_closure ⟨q, hq, x, ha, rfl⟩
  rw [Set.mem_preimage, ← map_mul]
  refine map_mem_closure hf h1 ?_
  rintro _ ⟨y, hy, z, hz, rfl⟩
  exact ⟨f y, hy, f z, Subgroup.le_topologicalClosure _ ⟨z, hz, rfl⟩, (map_mul f y z).symm⟩

/-- The closed join with a normal subgroup stays topologically quasinormal. -/
lemma isTopologicallyQuasinormal_sup (hQ : IsTopologicallyQuasinormal Q) (K : Subgroup G)
    [hK : K.Normal] : IsTopologicallyQuasinormal (Q ⊔ K).topologicalClosure := by
  refine of_subset (Subgroup.isClosed_topologicalClosure _) fun A hA => ?_
  rintro _ ⟨r, hr, a, ha, rfl⟩
  refine closure_minimal (t := (fun z => z * a) ⁻¹'
    closure ((A : Set G) * ((Q ⊔ K).topologicalClosure : Set G))) ?_
    (isClosed_closure.preimage (continuous_mul_const _)) hr
  rw [Subgroup.mul_normal Q K]
  rintro _ ⟨q, hq, k, hk, rfl⟩
  have h1 : q * a ∈ closure ((A : Set G) * (Q : Set G)) := by
    rw [hQ.2 A hA]
    exact subset_closure ⟨q, hq, a, ha, rfl⟩
  rw [Set.mem_preimage, show q * k * a = q * a * (a⁻¹ * k * a) by group]
  refine map_mem_closure (f := fun z => z * (a⁻¹ * k * a)) (continuous_mul_const _) h1 ?_
  rintro _ ⟨b, hb, s, hs, rfl⟩
  exact ⟨b, hb, s * (a⁻¹ * k * a), (Q ⊔ K).le_topologicalClosure (mul_mem
    ((le_sup_left : Q ≤ Q ⊔ K) hs) ((le_sup_right : K ≤ Q ⊔ K)
      (by simpa using hK.conj_mem k hk a⁻¹))), by simp [mul_assoc]⟩

/-- The closed join with a topologically quasinormal subgroup is the closure of the product. -/
lemma coe_closure_sup (hQ : IsTopologicallyQuasinormal Q) (A : Subgroup G) :
    ((A ⊔ Q).topologicalClosure : Set G) = closure ((A : Set G) * (Q : Set G)) := by
  have h1 : (Q : Set G) * (A : Set G) ⊆ closure ((A : Set G) * (Q : Set G)) := by
    refine (Set.mul_subset_mul_left A.le_topologicalClosure).trans (subset_closure.trans ?_)
    rw [← hQ.2 _ A.isClosed_topologicalClosure]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨a, ha, q, hq, rfl⟩
    exact map_mem_closure (f := fun x => x * q) (continuous_mul_const q) ha
      fun x hx => ⟨x, hx, q, hq, rfl⟩
  let S : Subgroup G := {
    carrier := closure ((A : Set G) * (Q : Set G))
    one_mem' := subset_closure ⟨1, A.one_mem, 1, Q.one_mem, one_mul 1⟩
    mul_mem' := fun {x y} hx hy => by
      refine isClosed_closure.closure_subset (map_mem_closure₂ continuous_mul hx hy ?_)
      rintro _ ⟨a, ha, q, hq, rfl⟩ _ ⟨a', ha', q', hq', rfl⟩
      have h2 := map_mem_closure (f := fun z => a * z * q') (t := (A : Set G) * (Q : Set G))
        (by fun_prop) (h1 ⟨q, hq, a', ha', rfl⟩) (by
          rintro _ ⟨b, hb, r, hr, rfl⟩
          exact ⟨a * b, A.mul_mem ha hb, r * q', Q.mul_mem hr hq', by simp [mul_assoc]⟩)
      simpa [mul_assoc] using h2
    inv_mem' := fun {x} hx => by
      have h2 : x⁻¹ ∈ closure ((A : Set G) * (Q : Set G))⁻¹ := by rw [← inv_closure]; simpa using hx
      rw [mul_inv_rev, inv_coe_set, inv_coe_set] at h2
      exact closure_minimal h1 isClosed_closure h2 }
  refine Set.Subset.antisymm ((A ⊔ Q).topologicalClosure_minimal (t := S) (sup_le ?_ ?_)
    isClosed_closure) (closure_mono (Set.mul_subset_iff.mpr fun a ha q hq => ?_))
  · exact fun a ha => subset_closure ⟨a, ha, 1, Q.one_mem, mul_one a⟩
  · exact fun q hq => subset_closure ⟨1, A.one_mem, q, hq, one_mul q⟩
  · exact mul_mem ((le_sup_left : A ≤ A ⊔ Q) ha) ((le_sup_right : Q ≤ A ⊔ Q) hq)

/-! ### Joins with one element -/

/-- The closed subgroup generated by a subgroup and one more element. -/
@[expose] def hull (Q : Subgroup G) (g : G) : Subgroup G :=
  (Subgroup.zpowers g ⊔ Q).topologicalClosure

/-- The hull is closed. -/
lemma isClosed_hull (Q : Subgroup G) (g : G) : IsClosed (hull Q g : Set G) :=
  Subgroup.isClosed_topologicalClosure _

/-- The hull contains the element. -/
lemma mem_hull (Q : Subgroup G) (g : G) : g ∈ hull Q g :=
  Subgroup.le_topologicalClosure _ ((le_sup_left : _ ≤ Subgroup.zpowers g ⊔ Q)
    (Subgroup.mem_zpowers g))

/-- The hull contains the subgroup. -/
lemma le_hull (Q : Subgroup G) (g : G) : Q ≤ hull Q g :=
  le_sup_right.trans (Subgroup.le_topologicalClosure _)

/-- The hull is the least such closed subgroup. -/
lemma hull_le {K : Subgroup G} {g : G} (h : Q ≤ K) (hg : g ∈ K) (hK : IsClosed (K : Set G)) :
    hull Q g ≤ K :=
  Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.mpr hg) h) hK

/-- A closed set that contains all products `g ^ n * q` contains the hull. -/
lemma mem_of_mem_hull (hQ : IsTopologicallyQuasinormal Q) {g x : G} (hx : x ∈ hull Q g)
    {X : Set G} (hX : IsClosed X) (h : ∀ n : ℤ, ∀ q ∈ Q, g ^ n * q ∈ X) : x ∈ X := by
  rw [← SetLike.mem_coe, hull, coe_closure_sup hQ] at hx
  refine closure_minimal ?_ hX hx
  rintro _ ⟨_, ⟨n, rfl⟩, q, hq, rfl⟩
  exact h n q hq

private lemma exists_zpow_mul_mem (hQ : IsTopologicallyQuasinormal Q) {K : Subgroup G}
    (hQK : Q ≤ K) {g x : G} {V : Set G} (hV : V ∈ 𝓝 1) (h : ∀ y ∈ hull Q g, y ∈ V → y ∈ K)
    (hx : x ∈ hull Q g) : ∃ n : ℤ, (g ^ n)⁻¹ * x ∈ K := by
  have hx' : x ∈ closure ((Subgroup.zpowers g : Set G) * (Q : Set G)) := by
    rw [← coe_closure_sup hQ]; exact hx
  obtain ⟨_, hyV, _, ⟨n, rfl⟩, q, hq, rfl⟩ := mem_closure_iff_nhds.mp hx'
    ((fun y => y⁻¹ * x) ⁻¹' V) ((continuous_inv.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa))
  have hy : g ^ n * q ∈ hull Q g := mul_mem (zpow_mem (mem_hull Q g) n) (le_hull Q g hq)
  have := K.mul_mem (hQK hq) (h _ (mul_mem (inv_mem hy) hx) hyV)
  exact ⟨n, by simpa [mul_assoc] using this⟩

/-- A closed subgroup that contains `Q` and `g ^ p`, for a prime `p`, contains `g⁻¹ * Q * g`. -/
lemma conj_mem_of_pow_mem (hQ : IsTopologicallyQuasinormal Q) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hQK : Q ≤ K) {g q : G} {p : ℕ} (hp : p.Prime) (hg : g ^ p ∈ K)
    (hq : q ∈ Q) : g⁻¹ * q * g ∈ K := by
  by_cases hgK : g ∈ K
  · exact mul_mem (mul_mem (inv_mem hgK) (hQK hq)) hgK
  have hV : {y | ∀ i ∈ Finset.range p, g ^ i ∉ K → (g ^ i)⁻¹ * y ∉ K} ∈ 𝓝 (1 : G) := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    by_cases h : g ^ i ∈ K
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · filter_upwards [(hK.isOpen_compl.preimage (continuous_const_mul (g ^ i)⁻¹)).mem_nhds
        (show (g ^ i)⁻¹ * 1 ∉ K by simpa using h)] with y hy _ using hy
  have hJ : ∀ y ∈ hull Q g, y ∈ {y | ∀ i ∈ Finset.range p, g ^ i ∉ K → (g ^ i)⁻¹ * y ∉ K} →
      y ∈ K := by
    intro y hy hyV
    have h1 : y ∈ ⋃ i ∈ Finset.range p, (fun z => (g ^ i)⁻¹ * z) ⁻¹' (K : Set G) := by
      refine mem_of_mem_hull hQ hy ((Finset.range p).finite_toSet.isClosed_biUnion fun i _ =>
        hK.preimage (continuous_const_mul _)) fun n r hr => ?_
      have hm := Int.emod_nonneg n (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
      have hb := Int.emod_lt_of_pos n (show (0 : ℤ) < p by exact_mod_cast hp.pos)
      refine Set.mem_iUnion₂.mpr ⟨(n % p).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      have he : g ^ n = g ^ (n % p).toNat * (g ^ p) ^ (n / p) := by
        rw [← zpow_natCast, ← zpow_natCast g p, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg hm,
          Int.emod_add_mul_ediv]
      change (g ^ (n % p).toNat)⁻¹ * (g ^ n * r) ∈ K
      rw [he, mul_assoc, inv_mul_cancel_left]
      exact mul_mem (zpow_mem hg _) (hQK hr)
    obtain ⟨i, hi, h2⟩ := Set.mem_iUnion₂.mp h1
    by_cases h3 : g ^ i ∈ K
    · simpa using mul_mem h3 h2
    · exact (hyV i hi h3 h2).elim
  obtain ⟨n, hn⟩ := exists_zpow_mul_mem hQ hQK hV hJ (mul_mem (le_hull Q g hq) (mem_hull Q g))
  by_cases h1 : g ^ (n - 1) ∈ K
  · convert mul_mem h1 hn using 1
    group
  let t := g ^ (1 - n) * q
  obtain ⟨v, u, huv⟩ : IsCoprime (p : ℤ) (1 - n) := by
    refine (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ => h1 ?_
    rw [show n - 1 = p * -k by linarith, zpow_mul, zpow_natCast]
    exact zpow_mem hg _
  have hz : (g ^ (1 - n)) ^ u ∈ hull Q t :=
    zpow_mem (by simpa [t] using mul_mem (mem_hull Q t) (inv_mem (le_hull Q t hq))) u
  have htJ : hull Q t ≤ hull Q g := hull_le (le_hull Q g)
    (mul_mem (zpow_mem (mem_hull Q g) _) (le_hull Q g hq)) (isClosed_hull Q g)
  obtain ⟨m, hm⟩ := exists_zpow_mul_mem hQ hQK hV (fun y hy => hJ y (htJ hy)) hz
  have h2 : (t ^ m)⁻¹ * g ∈ K := by
    convert mul_mem hm (zpow_mem hg v) using 1
    rw [mul_assoc, ← zpow_natCast g p, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ u,
      mul_comm _ v, add_comm, huv, zpow_one]
  have h3 : g⁻¹ * (t ^ m)⁻¹ * g ∈ K := by
    have h4 : g⁻¹ * t * (g⁻¹)⁻¹ ∈ K := by
      convert hn using 1
      simp only [t]
      group
    have h5 := zpow_mem h4 (-m)
    rwa [conj_zpow, inv_inv, zpow_neg] at h5
  refine (hgK (inv_mem_iff.mp ?_)).elim
  convert mul_mem h3 (inv_mem h2) using 1
  group

/-! ### Elements without returns -/

/-- Some neighbourhood of `1` meets no coset `g ^ n * Q` with `n ≠ 0`. -/
@[expose] def Escapes (Q : Subgroup G) (g : G) : Prop :=
  ∃ V ∈ 𝓝 (1 : G), ∀ n : ℤ, ∀ q ∈ Q, g ^ n * q ∈ V → n = 0

/-- If `g` does not return to `Q`, then small elements of the hull of `g` lie in `Q`. -/
lemma Escapes.exists_nhds (hQ : IsTopologicallyQuasinormal Q) {g : G} (h : Escapes Q g) :
    ∃ V ∈ 𝓝 (1 : G), ∀ y ∈ hull Q g, y ∈ V → y ∈ Q := by
  obtain ⟨V, hV, hv⟩ := h
  refine ⟨interior V, interior_mem_nhds.mpr hV, fun y hy hyV => ?_⟩
  rw [← SetLike.mem_coe, hull, coe_closure_sup hQ] at hy
  refine closure_minimal ?_ hQ.1 (isOpen_interior.inter_closure ⟨hyV, hy⟩)
  rintro _ ⟨hz, _, ⟨n, rfl⟩, q, hq, rfl⟩
  have := hv n q hq (interior_subset hz)
  subst this
  simpa using hq

/-- An element without returns to `Q` normalizes `Q`. -/
lemma mem_normalizer_of_escapes (hQ : IsTopologicallyQuasinormal Q) {g : G} (h : Escapes Q g) :
    g ∈ Subgroup.normalizer (Q : Set G) := by
  have key : ∀ g, Escapes Q g → ∀ q ∈ Q, g⁻¹ * q * g ∈ Q := by
    intro g h q hq
    obtain ⟨U, hU, hloc⟩ := h.exists_nhds hQ
    obtain ⟨V, hV, hv⟩ := h
    have hp (p : ℕ) (hp : p.Prime) : ∃ m : ℤ, (g ^ (p * m))⁻¹ * (g⁻¹ * q * g) ∈ Q := by
      have h1 : hull Q (g ^ p) ≤ hull Q g :=
        hull_le (le_hull Q g) (pow_mem (mem_hull Q g) p) (isClosed_hull Q g)
      obtain ⟨m, hm⟩ := exists_zpow_mul_mem hQ le_rfl hU (fun y hy => hloc y (h1 hy))
        (conj_mem_of_pow_mem hQ (isClosed_hull Q _) (le_hull Q _) hp (mem_hull Q _) hq)
      exact ⟨m, by rwa [zpow_mul, zpow_natCast]⟩
    obtain ⟨m, hm⟩ := hp 2 Nat.prime_two
    obtain ⟨p, hpm, hpp⟩ := Nat.exists_infinite_primes ((2 * m).natAbs + 1)
    obtain ⟨k, hk⟩ := hp p hpp
    have h2 : (p : ℤ) * k - 2 * m = 0 := by
      refine hv _ _ (mul_mem hk (inv_mem hm)) ?_
      convert mem_of_mem_nhds hV using 1
      push_cast
      group
    have h3 : 2 * m = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ)) (x := 2 * m) ⟨k, by linarith⟩
        (by rw [Int.abs_eq_natAbs]; omega)
    rwa [show ((2 : ℕ) : ℤ) * m = 0 from h3, zpow_zero, inv_one, one_mul] at hm
  have hi : Escapes Q g⁻¹ := by
    obtain ⟨V, hV, hv⟩ := h
    exact ⟨V, hV, fun n q hq hn => neg_eq_zero.mp (hv (-n) q hq (by rwa [zpow_neg, ← inv_zpow]))⟩
  refine Subgroup.mem_normalizer_iff.mpr fun q => ⟨fun hq => by simpa using key _ hi q hq,
    fun hq => ?_⟩
  simpa [mul_assoc] using key g h _ hq

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
