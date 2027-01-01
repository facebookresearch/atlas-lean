/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import MathlibExt.GroupTheory.SchmidtSubgroup
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Focal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import MathlibExt.GroupTheory.BurnsidePaqb

/-!
# Groups whose Schmidt subgroups are ℙ-subnormal (Kourovka Notebook Problem 18.30)

Call a subgroup of a finite group `G` a Schmidt subgroup if it is not nilpotent while each of its
proper subgroups is, and call it `ℙ`-subnormal if one can climb from it to `G` through subgroups
each of prime index in the next. Kourovka Notebook Problem 18.30 is the question whether a finite
group all of whose Schmidt subgroups are `ℙ`-subnormal has to be soluble. The answer is positive:
`schmidtSubgroupsPSubnormalImpliesSoluble_holds`.

The proof is derived here. It uses the focal subgroup theorem from Mathlib and Burnside's `p^a q^b`
theorem (`BurnsidePaqb.burnside_paqb`), but no classification of simple groups.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 18.30 (A. F.
Vasil'ev, T. I. Vasil'eva, V. N. Tyutyanov) (not read; unverified). UnsolvedMath record
UM-00701459 (`KOU-18.30`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`IsPSubnormal` is the reflexive-transitive closure of the relation "`A ≤ B` and `|B : A|` is prime",
ending at `⊤`. Schmidt subgroups are `IsSchmidtSubgroup` of
`MathlibExt/GroupTheory/SchmidtSubgroup.lean`.
-/

/-- **$\mathbb{P}$-subnormal subgroup.** A subgroup $H$ of a group $G$ is $\mathbb{P}$-subnormal in
$G$ when $G$ can be reached from $H$ in finitely many steps, each of which passes from a subgroup to
a larger one in which it has prime index. No step is needed if $H = G$, so $G$ itself is
$\mathbb{P}$-subnormal in $G$. -/
def IsPSubnormal {G : Type} [Group G] (H : Subgroup G) : Prop :=
  Relation.ReflTransGen (fun A B : Subgroup G => A ≤ B ∧ (A.relIndex B).Prime) H ⊤

/-- **Claim of Kourovka Problem 18.30.** The statement that every finite group in which every
Schmidt subgroup is $\mathbb{P}$-subnormal is soluble. The problem is due to A. F. Vasil'ev,
T. I. Vasil'eva and V. N. Tyutyanov. -/
def schmidtSubgroupsPSubnormalImpliesSoluble : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∀ H : Subgroup G, IsSchmidtSubgroup H → IsPSubnormal H) → Group.IsSolvable G

open Subgroup
open scoped commutatorElement

/-! ### Frobenius' criterion for perfect groups -/

section Frobenius

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- A normal subgroup with a `p`-group as quotient, together with a Sylow `p`-subgroup, generates
the whole group. -/
private lemma sup_sylow_eq_top (S : Sylow p G) (C : Subgroup G) [C.Normal]
    (hC : IsPGroup p (G ⧸ C)) : C ⊔ (S : Subgroup G) = ⊤ := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hC
  rw [← index_eq_card] at hn
  rw [← index_eq_one]
  have h1 : (C ⊔ (S : Subgroup G)).index ∣ p ^ n := hn ▸ index_dvd_of_le le_sup_left
  have h2 : (C ⊔ (S : Subgroup G)).index ∣ (S : Subgroup G).index := index_dvd_of_le le_sup_right
  exact Nat.eq_one_of_dvd_coprimes
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr S.not_dvd_index).pow_left n) h1 h2

/-- Normalizers grow inside a finite `p`-group `P`. -/
private lemma lt_inf_normalizer_of_lt {D P : Subgroup G} (hP : IsPGroup p P) (h : D < P) :
    D < P ⊓ normalizer (D : Set G) := by
  have := hP.isNilpotent
  have h1 := map_subtype_lt_map_subtype.mpr
    (Group.normalizerCondition_of_isNilpotent (D.subgroupOf P)
      (lt_top_iff_ne_top.mpr (mt subgroupOf_eq_top.mp h.not_ge)))
  rwa [← subgroupOf_normalizer_eq h.le, subgroupOf_map_subtype, subgroupOf_map_subtype,
    inf_eq_left.mpr h.le, inf_comm] at h1

/-- The condition that every normalizer of a `p`-subgroup acts on it as a `p`-group. -/
private def ActsByPGroups (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ U : Subgroup G, IsPGroup p U → ∀ n ∈ normalizer (U : Set G),
    ∃ k : ℕ, n ^ p ^ k ∈ centralizer (U : Set G)

/-- When normalizers of `p`-subgroups act as `p`-groups, the normalizer of a `p`-subgroup `D`
is the product of its centralizer and any Sylow `p`-subgroup of the normalizer. -/
private lemma exists_centralizer_mul (h : ActsByPGroups p G) {D : Subgroup G} (hD : IsPGroup p D)
    (S : Sylow p (normalizer (D : Set G))) (n : normalizer (D : Set G)) :
    ∃ c : normalizer (D : Set G), (c : G) ∈ centralizer (D : Set G) ∧ ∃ s ∈ S, c * s = n := by
  let C := (centralizer (D : Set G)).subgroupOf (normalizer (D : Set G))
  have hN : C.Normal := by
    rw [show C = D.normalizerMonoidHom.ker from D.normalizerMonoidHom_ker.symm]
    infer_instance
  have hC : IsPGroup p (normalizer (D : Set G) ⧸ C) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H z =>
      obtain ⟨k, hk⟩ := h D hD z z.2
      exact ⟨k, (QuotientGroup.eq_one_iff _).mpr (mem_subgroupOf.mpr hk)⟩
  have hn : n ∈ C ⊔ (S : Subgroup _) := sup_sylow_eq_top S C hC ▸ mem_top n
  obtain ⟨c, hc, s, hs, rfl⟩ := mem_sup_of_normal_left.mp hn
  exact ⟨c, hc, s, hs, rfl⟩

/-- If every normalizer of a `p`-subgroup acts on it as a `p`-group, then two Sylow `p`-subgroups
are conjugate under an element centralizing their intersection. -/
private lemma exists_centralizer_smul_eq (h : ActsByPGroups p G) (D : Subgroup G) :
    ∀ P Q : Sylow p G, (P : Subgroup G) ⊓ Q = D → ∃ c ∈ centralizer (D : Set G), c • P = Q := by
  induction D using WellFoundedGT.induction with
  | ind D ih =>
    intro P Q hPQ
    by_cases hEq : P = Q
    · exact ⟨1, one_mem _, by simpa using hEq⟩
    have hDP : D < P := lt_of_le_of_ne (hPQ ▸ inf_le_left) fun he =>
      hEq (P.ext (P.maximal_isPGroup.eq_of_le Q.isPGroup (inf_eq_left.mp (hPQ.trans he))))
    have hDQ : D < Q := lt_of_le_of_ne (hPQ ▸ inf_le_right) fun he =>
      hEq (Q.ext (Q.maximal_isPGroup.eq_of_le P.isPGroup (inf_eq_right.mp (hPQ.trans he)))).symm
    have hP := lt_inf_normalizer_of_lt P.isPGroup hDP
    have hQ := lt_inf_normalizer_of_lt Q.isPGroup hDQ
    obtain ⟨S, hS⟩ := (P.isPGroup.to_inf_left (K := normalizer (D : Set G))).comap_subtype
      (K := normalizer (D : Set G)) |>.exists_le_sylow
    obtain ⟨T, hT⟩ := (Q.isPGroup.to_inf_left (K := normalizer (D : Set G))).comap_subtype
      (K := normalizer (D : Set G)) |>.exists_le_sylow
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq (normalizer (D : Set G)) S T
    obtain ⟨c, hc, s, hs, rfl⟩ :=
      exists_centralizer_mul h (P.isPGroup.to_le hDP.le) S n
    rw [mul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer hs)] at hn
    obtain ⟨P₁, hP₁⟩ := (S.isPGroup.map (normalizer (D : Set G)).subtype).exists_le_sylow
    have h1 : D < (P : Subgroup G) ⊓ P₁ := hP.trans_le <| le_inf inf_le_left fun x hx =>
      hP₁ ⟨⟨x, hx.2⟩, hS hx, rfl⟩
    have h2 : D < (((c : G) • P₁ : Sylow p G) : Subgroup G) ⊓ Q := by
      refine hQ.trans_le <| le_inf (fun x hx => ?_) inf_le_left
      have hxT : (⟨x, hx.2⟩ : normalizer (D : Set G)) ∈ T := hT hx
      rw [← hn] at hxT
      obtain ⟨y, hy, hyx⟩ := hxT
      exact ⟨y, hP₁ ⟨y, hy, rfl⟩, congrArg Subtype.val hyx⟩
    obtain ⟨a, ha, haP⟩ := ih _ h1 P P₁ rfl
    obtain ⟨d, hd, hdQ⟩ := ih _ h2 ((c : G) • P₁) Q rfl
    refine ⟨d * c * a, mul_mem (mul_mem (centralizer_le h2.le hd) hc) (centralizer_le h1.le ha), ?_⟩
    rw [mul_smul, mul_smul, haP, hdQ]

/-- Under the same condition a Sylow `p`-subgroup controls its own fusion. -/
private lemma exists_mem_sylow_conj_eq (h : ActsByPGroups p G) (P : Sylow p G) {x g : G}
    (hx : x ∈ P) (hg : g * x * g⁻¹ ∈ P) : ∃ y ∈ P, g * x * g⁻¹ = y * x * y⁻¹ := by
  obtain ⟨c, hc, hcP⟩ := exists_centralizer_smul_eq h _ P (g⁻¹ • P) rfl
  have hxc : x * c = c * x := hc x ⟨hx, g * x * g⁻¹, hg, by simp [mul_assoc]⟩
  have hn : g * c ∈ normalizer (P : Set G) :=
    Sylow.smul_eq_iff_mem_normalizer.mp (by rw [mul_smul, hcP, smul_inv_smul])
  obtain ⟨z, hz, s, hs, hzs⟩ :=
    exists_centralizer_mul h P.isPGroup (P.subtype le_normalizer) ⟨g * c, hn⟩
  have hs' : (s : G) ∈ P := hs
  have hzs' : (z : G) * s = g * c := congrArg Subtype.val hzs
  refine ⟨s, hs', ?_⟩
  have h1 : g * x * g⁻¹ = (g * c) * x * (g * c)⁻¹ := by
    rw [mul_assoc g c x, ← hxc]; group
  have h2 : (s * x * (s : G)⁻¹) * z = z * (s * x * (s : G)⁻¹) :=
    hz _ (P.mul_mem (P.mul_mem hs' hx) (P.inv_mem hs'))
  rw [h1, ← hzs', mul_inv_rev, show (z : G) * s * x * ((s : G)⁻¹ * (z : G)⁻¹) =
    z * (s * x * (s : G)⁻¹) * (z : G)⁻¹ by group, ← h2, mul_inv_cancel_right]

/-- **Frobenius' criterion for perfect groups.** In a finite perfect group whose order is divisible
by `p`, some normalizer of a `p`-subgroup does not act on it as a `p`-group. -/
private lemma not_actsByPGroups [Group.IsPerfect G] (hp : p ∣ Nat.card G) :
    ¬ ActsByPGroups p G := by
  intro h
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hfoc : (P : Subgroup G) = focalSubgroup P := by
    rw [← Subgroup.commutator_inf_eq_focalSubgroup P, Group.IsPerfect.commutator_eq_top,
      top_inf_eq]
  have hle : (P : Subgroup G) ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
    conv_lhs => rw [hfoc, focalSubgroup_def]
    rw [closure_le]
    rintro _ ⟨hmem, x, hx, u, rfl⟩
    have hu : u * x * u⁻¹ ∈ (P : Subgroup G) := by
      have := mul_mem (inv_mem hmem) hx
      simpa [commutatorElement_def, mul_assoc] using this
    obtain ⟨y, hy, hxy⟩ := exists_mem_sylow_conj_eq h P hx hu
    have : ⁅x, u⁆ = ⁅x, y⁆ := by
      rw [commutatorElement_def, commutatorElement_def, show x * u * x⁻¹ * u⁻¹ =
        x * (u * x * u⁻¹)⁻¹ by group, hxy]
      group
    exact this ▸ commutator_mem_commutator hx hy
  have := P.isPGroup.isNilpotent
  have hperf : Group.IsPerfect P :=
    Subgroup.isPerfect_iff.mpr (le_antisymm (commutator_le_self _) hle)
  have : Subsingleton P := by
    by_contra! hP
    exact Group.IsPerfect.not_isNilpotent P inferInstance
  exact P.ne_bot_of_dvd_card hp ((P : Subgroup G).eq_bot_of_subsingleton)

end Frobenius

/-! ### Elements of coprime order -/

section Coprime

variable {G : Type*} [Group G]

/-- An element with two coprime powers in a subgroup lies in it. -/
private lemma mem_of_pow_mem_of_coprime {H : Subgroup G} {g : G} {m n : ℕ} (h : m.Coprime n)
    (hm : g ^ m ∈ H) (hn : g ^ n ∈ H) : g ∈ H := by
  have h1 := H.mul_mem (H.zpow_mem hm (m.gcdA n)) (H.zpow_mem hn (m.gcdB n))
  rwa [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab,
    h.gcd_eq_one, Nat.cast_one, zpow_one] at h1

/-- If `g` has order coprime to `m` and `g ^ m` commutes with `h`, then so does `g`. -/
private lemma commute_of_pow_eq_one {g h : G} {m n : ℕ} (hmn : m.Coprime n)
    (hm : Commute (g ^ m) h) (hn : g ^ n = 1) : Commute g h := by
  have := mem_of_pow_mem_of_coprime (H := centralizer {h}) hmn
    (mem_centralizer_singleton_iff.mpr hm.symm.eq.symm)
    (by rw [hn]; exact one_mem _)
  exact mem_centralizer_singleton_iff.mp this

/-- Coprime action is semisimple: an element `x` whose commutator with `y` commutes with `x`
already commutes with `y` when the order of `x` is coprime to that of the commutator. -/
private lemma commute_of_commute_commutator {x y : G} {m n : ℕ} (hmn : m.Coprime n)
    (hx : x ^ m = 1) (hc : Commute x ⁅x, y⁆) (hn : ⁅x, y⁆ ^ n = 1) : Commute x y := by
  have hm : ⁅x, y⁆ ^ m = 1 := by
    rw [hc.commutatorElement_pow_left, hx, commutatorElement_one_left]
  exact commutatorElement_eq_one_iff_commute.mp (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hmn (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)))

/-- The powers of a product of two elements that commute with their commutator. -/
private lemma mul_pow_of_commute_commutator {a b : G} (ha : Commute a ⁅b, a⁆)
    (hb : Commute b ⁅b, a⁆) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n * ⁅b, a⁆ ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b ^ n * a = ⁅b, a⁆ ^ n * (a * b ^ n) := by
      rw [hb.commutatorElement_pow_left, commutatorElement_def]
      group
    calc (a * b) ^ (n + 1) = a ^ n * b ^ n * (⁅b, a⁆ ^ n.choose 2 * (a * b)) := by
          rw [pow_succ, ih, mul_assoc]
      _ = a ^ n * (b ^ n * a) * b * ⁅b, a⁆ ^ n.choose 2 := by
          rw [((ha.mul_left hb).pow_right _).symm.eq]
          group
      _ = a ^ n * (⁅b, a⁆ ^ n * (a * b ^ (n + 1))) * ⁅b, a⁆ ^ n.choose 2 := by
          rw [h1, pow_succ b]
          group
      _ = a ^ (n + 1) * b ^ (n + 1) * ⁅b, a⁆ ^ (n + 1).choose 2 := by
          rw [((ha.mul_left (hb.pow_left (n + 1))).pow_right n).symm.eq, Nat.choose_succ_succ' n 1,
            Nat.choose_one_right, pow_add, pow_succ a]
          group

/-- If `x ^ m = 1` and `n ≡ 1` modulo `m`, then `x ^ n = x`. -/
private lemma pow_eq_self_of_modEq {x : G} {m n : ℕ} (hn : n ≡ 1 [MOD m]) (hx : x ^ m = 1) :
    x ^ n = x := by
  conv_rhs => rw [← pow_one x]
  exact pow_eq_pow_iff_modEq.mpr (hn.of_dvd (orderOf_dvd_of_pow_eq_one hx))

/-- A prime `b` does not divide the order of an `a`-group for a prime `a ≠ b`. -/
private lemma not_dvd_card_of_isPGroup [Finite G] {a b : ℕ} [Fact a.Prime] (hb : b.Prime)
    (hab : a ≠ b) (hG : IsPGroup a G) : ¬ b ∣ Nat.card G := by
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hG
  rw [hj]
  exact fun hd => hab ((Nat.prime_dvd_prime_iff_eq hb Fact.out).mp (hb.dvd_of_dvd_pow hd)).symm

/-- Let `g` and `x` be `b`-elements and `T` a finite set, of cardinality prime to `b`, which the map
`c ↦ g * c * x⁻¹` preserves. Then this map has a fixed point in `T`. -/
private lemma exists_mul_eq_mul {b k : ℕ} [Fact b.Prime] {T : Set G} [Finite T]
    (hT : ¬ b ∣ Nat.card T) {g x : G} (hg : g ^ b ^ k = 1) (hx : x ^ b ^ k = 1)
    (h : ∀ c ∈ T, g * c * x⁻¹ ∈ T) : ∃ c ∈ T, g * c = c * x := by
  classical
  have := Fintype.ofFinite T
  let f : T → T := fun c => ⟨g * c * x⁻¹, h c c.2⟩
  have hfn : ∀ (n : ℕ) (c : T), (f^[n] c : G) = g ^ n * c * (x ^ n)⁻¹ := by
    intro n c
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change g * (f^[n] c : G) * x⁻¹ = _
      rw [ih, pow_succ' g, pow_succ' x]
      group
  have hcard := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := b) (n := k)
    (funext fun c => Subtype.ext (by rw [hfn, hg, hx]; simp))
  have hne : Fintype.card f.fixedPoints ≠ 0 := fun h0 => hT <| by
    rw [h0, ← Nat.card_eq_fintype_card] at hcard
    exact Nat.modEq_zero_iff_dvd.mp hcard
  obtain ⟨c, hc⟩ := (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).some
  exact ⟨c, c.2, mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hc)⟩

/-- Conjugation by `x` preserves the subgroup generated by a set that it preserves. -/
private lemma conj_mem_closure [Finite G] {s : Set G} {x : G} (h : ∀ y ∈ s, x * y * x⁻¹ ∈ s)
    {y : G} (hy : y ∈ closure s) : x * y * x⁻¹ ∈ closure s :=
  (mem_normalizer_iff.mp (normalizer_le_normalizer_closure s (mem_normalizer_fintype h)) y).mp hy

end Coprime

/-! ### Coprime pairs -/

section Pairs

variable {G : Type*} [Group G]

/-- For primes `a` and `b`, a coprime pair `(A, x)` consists of an `a`-subgroup `A` and a
`b`-element `x` which normalizes `A` and induces on it an automorphism of order `b`. -/
private structure IsCoprimePair (a b : ℕ) (A : Subgroup G) (x : G) : Prop where
  isPGroup : IsPGroup a A
  pow_eq_one : ∃ k : ℕ, x ^ b ^ k = 1
  conj_mem : ∀ y ∈ A, x * y * x⁻¹ ∈ A
  pow_comm : ∀ y ∈ A, Commute (x ^ b) y
  not_comm : ∃ y ∈ A, ¬ Commute x y

/-- A coprime pair `(A, x)` is minimal when `x` centralizes each proper subgroup of `A` that it
normalizes. -/
private structure IsMinimalCoprimePair (a b : ℕ) (A : Subgroup G) (x : G) : Prop
    extends IsCoprimePair a b A x where
  commute_of_lt : ∀ C < A, (∀ y ∈ C, x * y * x⁻¹ ∈ C) → ∀ y ∈ C, Commute x y

/-- A finite perfect group whose order is divisible by `p` has a `p`-subgroup with a nontrivial
coprime automorphism of prime order induced by an element of prime power order. -/
private lemma exists_coprimePair [Finite G] {p : ℕ} [Fact p.Prime] [Group.IsPerfect G]
    (hp : p ∣ Nat.card G) :
    ∃ b : ℕ, b.Prime ∧ b ≠ p ∧ ∃ (U : Subgroup G) (x : G), IsCoprimePair p b U x := by
  obtain ⟨U, hU, n, hn, hnk⟩ : ∃ U : Subgroup G, IsPGroup p U ∧ ∃ n ∈ normalizer (U : Set G),
      ∀ k : ℕ, n ^ p ^ k ∉ centralizer (U : Set G) := by
    simpa [ActsByPGroups] using not_actsByPGroups hp
  suffices H : ∀ N : ℕ, ∀ w ∈ normalizer (U : Set G), orderOf w = N → w ∉ centralizer (U : Set G) →
      p.Coprime N → ∃ b : ℕ, b.Prime ∧ b ≠ p ∧ ∃ x : G, IsCoprimePair p b U x by
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos n).ne' p
      (Fact.out : p.Prime).ne_one
    have ho : orderOf (n ^ p ^ k) = m := by
      rw [orderOf_pow_of_dvd (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (hkm ▸ dvd_mul_right _ _),
        hkm, Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos _)]
    obtain ⟨b, hb, hbp, x, hx⟩ := H m (n ^ p ^ k) (pow_mem hn _) ho (hnk k)
      (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hm)
    exact ⟨b, hb, hbp, U, x, hx⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro w hw hN hwc hpN
    have hN1 : N ≠ 1 := fun h1 => hwc (by rw [orderOf_eq_one_iff.mp (hN.trans h1)]; exact one_mem _)
    have hN0 : N ≠ 0 := hN ▸ (orderOf_pos w).ne'
    obtain ⟨b, hb, hbN⟩ := Nat.exists_prime_and_dvd hN1
    have hbp : b ≠ p := by
      rintro rfl
      exact hb.one_lt.ne' (hpN.eq_one_of_dvd hbN)
    by_cases hwb : w ^ b ∈ centralizer (U : Set G)
    · obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 b hb.ne_one
      refine ⟨b, hb, hbp, w ^ m, hU, ⟨k, ?_⟩, fun y hy => ?_, fun y hy => ?_, ?_⟩
      · rw [← pow_mul, mul_comm, ← hkm, ← hN, pow_orderOf_eq_one]
      · exact (mem_normalizer_iff.mp (pow_mem hw m) y).mp hy
      · rw [← pow_mul, mul_comm, pow_mul]
        exact (pow_mem hwb m y hy).symm
      · by_contra! hall
        exact hwc (mem_of_pow_mem_of_coprime (hb.coprime_iff_not_dvd.mpr hm) hwb
          fun y hy => (hall y hy).eq.symm)
    · refine ih (N / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hb.one_lt) (w ^ b)
        (pow_mem hw b) ?_ hwb (hpN.coprime_dvd_right (Nat.div_dvd_of_dvd hbN))
      rw [orderOf_pow_of_dvd hb.ne_zero (hN ▸ hbN), hN]

/-- In a finite perfect group, for each prime `p` dividing its order there are a distinct
prime `q` and a `q`-element inducing an automorphism of order `q` on some `p`-subgroup. -/
lemma exists_prime_action_of_perfect [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : commutator G = ⊤) (hp : p ∣ Nat.card G) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ ∃ (A : Subgroup G) (x : G), IsPGroup p A ∧
      (∃ k : ℕ, x ^ q ^ k = 1) ∧ (∀ z ∈ A, x * z * x⁻¹ ∈ A) ∧
      (∀ z ∈ A, Commute (x ^ q) z) ∧ ∃ z ∈ A, ¬ Commute x z := by
  have : Group.IsPerfect G := ⟨hG⟩
  obtain ⟨q, hq, hqp, A, x, h⟩ := exists_coprimePair hp
  exact ⟨q, hq, hqp, A, x, h.isPGroup, h.pow_eq_one, h.conj_mem, h.pow_comm, h.not_comm⟩

/-- A nontrivial finite `p`-group has a proper subgroup containing all its commutators and `p`-th
powers. -/
private lemma exists_lt_commutator_pow_mem [Finite G] {p : ℕ} [Fact p.Prime] {U : Subgroup G}
    (hU : IsPGroup p U) (hne : U ≠ ⊥) :
    ∃ M < U, (∀ y ∈ U, ∀ z ∈ U, ⁅y, z⁆ ∈ M) ∧ ∀ y ∈ U, y ^ p ∈ M := by
  have := hU.isNilpotent
  have : Nontrivial U := (U.nontrivial_iff_ne_bot).mpr hne
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup U)).resolve_left bot_ne_top
  have hn : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  have hi : M.index.Prime := (isCoatom_iff_index_prime M).mp hM
  have hip : M.index = p := by
    obtain ⟨n, hn⟩ := hU.index M
    exact ((Nat.prime_dvd_prime_iff_eq hi Fact.out).mp
      (hi.dvd_of_dvd_pow hn.dvd))
  have : Fact (Nat.card (U ⧸ M)).Prime := ⟨by rw [← index_eq_card]; exact hi⟩
  have hcyc : IsCyclic (U ⧸ M) := isCyclic_of_prime_card rfl
  refine ⟨M.map U.subtype, ?_, fun y hy z hz => ⟨⁅(⟨y, hy⟩ : U), ⟨z, hz⟩⁆, ?_, rfl⟩,
    fun y hy => ⟨(⟨y, hy⟩ : U) ^ p, ?_, rfl⟩⟩
  · refine lt_of_le_of_ne (map_subtype_le M) fun he => hM.1 (eq_top_iff.mpr fun z _ => ?_)
    obtain ⟨w, hw, hwz⟩ := he.ge z.2
    exact Subtype.ext hwz ▸ hw
  · refine (QuotientGroup.eq_one_iff _).mp ?_
    rw [← QuotientGroup.mk'_apply, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' _ _
  · have := M.pow_index_mem ⟨y, hy⟩
    rwa [hip] at this

/-- Let `p` be an odd prime. If an element `x` of order coprime to `p` normalizes the `p`-subgroup
`U` but does not centralize it, then it does not commute with some element of `U` of order `p`. -/
private lemma exists_pow_eq_one_not_commute [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : G}
    {m : ℕ} (hm : m.Coprime p) (hx : x ^ m = 1) (U : Subgroup G) (hU : IsPGroup p U)
    (hUx : ∀ y ∈ U, x * y * x⁻¹ ∈ U) (hne : ∃ y ∈ U, ¬ Commute x y) :
    ∃ z ∈ U, z ^ p = 1 ∧ ¬ Commute x z := by
  induction U using WellFoundedLT.induction with
  | ind U ih =>
  by_cases hmin : ∃ B < U, (∀ y ∈ B, x * y * x⁻¹ ∈ B) ∧ ∃ y ∈ B, ¬ Commute x y
  · obtain ⟨B, hB, hBx, hBne⟩ := hmin
    obtain ⟨z, hz, h⟩ := ih B hB (hU.to_le hB.le) hBx hBne
    exact ⟨z, hB.le hz, h⟩
  push Not at hmin
  have hp : p.Prime := Fact.out
  have hpgp : ∀ y ∈ U, ∃ k : ℕ, y ^ p ^ k = 1 := fun y hy => by
    obtain ⟨k, hk⟩ := hU ⟨y, hy⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hcomm : ∀ y ∈ U, ⁅x, y⁆ ∈ U := fun y hy => mul_mem (hUx y hy) (inv_mem hy)
  -- `x` acts nontrivially on the subgroup generated by its commutators, so that is all of `U`
  have hself : closure {c | ∃ y ∈ U, c = ⁅x, y⁆} = U := by
    have hle : closure {c | ∃ y ∈ U, c = ⁅x, y⁆} ≤ U := (closure_le _).mpr <| by
      rintro _ ⟨y, hy, rfl⟩
      exact hcomm y hy
    by_contra hlt
    obtain ⟨y, hy, hxy⟩ := hne
    obtain ⟨k, hk⟩ := hpgp _ (hcomm y hy)
    refine hxy (commute_of_commute_commutator (hm.pow_right k) hx (hmin _
      (lt_of_le_of_ne hle hlt) (fun w hw => conj_mem_closure ?_ hw) _
      (subset_closure ⟨y, hy, rfl⟩)) hk)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨x * z * x⁻¹, hUx z hz, by simp [conjugate_commutatorElement]⟩
  -- the subgroup generated by the commutators and `p`-th powers is centralized by `x`
  let gens : Set G := {w | ∃ y ∈ U, (∃ z ∈ U, w = ⁅y, z⁆) ∨ w = y ^ p}
  have hUne : U ≠ ⊥ := by
    rintro rfl
    obtain ⟨y, hy, hxy⟩ := hne
    exact hxy (by rw [mem_bot.mp hy]; exact Commute.one_right x)
  obtain ⟨M, hMU, hMc, hMp⟩ := exists_lt_commutator_pow_mem hU hUne
  have hWM : closure gens ≤ M := (closure_le _).mpr <| by
    rintro _ ⟨y, hy, ⟨z, hz, rfl⟩ | rfl⟩
    exacts [hMc y hy z hz, hMp y hy]
  have hWx : ∀ w ∈ closure gens, Commute x w := by
    refine hmin _ (hWM.trans_lt hMU) fun w hw => conj_mem_closure ?_ hw
    rintro _ ⟨y, hy, ⟨z, hz, rfl⟩ | rfl⟩
    · exact ⟨_, hUx y hy, Or.inl ⟨_, hUx z hz, conjugate_commutatorElement ..⟩⟩
    · exact ⟨_, hUx y hy, Or.inr (by rw [conj_pow])⟩
  have hWn : ∀ w ∈ closure gens, ∀ y ∈ U, y⁻¹ * w * y ∈ closure gens := fun w hw y hy => by
    rw [show y⁻¹ * w * y = ⁅y⁻¹, w⁆ * w by simp only [commutatorElement_def]; group]
    exact mul_mem (subset_closure ⟨_, inv_mem hy, Or.inl ⟨w, hMU.le (hWM hw), rfl⟩⟩) hw
  -- so it is centralized by `U` as well
  have hWU : ∀ w ∈ closure gens, ∀ u ∈ U, Commute u w := by
    intro w hw u hu
    rw [← hself] at hu
    induction hu using closure_induction with
    | mem u hu =>
      obtain ⟨y, hy, rfl⟩ := hu
      have h2 := (hWx w hw).eq
      have h3 : x⁻¹ * (y⁻¹ * w * y) = y⁻¹ * w * y * x⁻¹ := ((hWx _ (hWn w hw y hy)).inv_left).eq
      calc ⁅x, y⁆ * w = x * y * (x⁻¹ * (y⁻¹ * w * y)) * y⁻¹ := by
            simp only [commutatorElement_def]; group
        _ = x * w * y * x⁻¹ * y⁻¹ := by rw [h3]; group
        _ = w * ⁅x, y⁆ := by rw [h2]; simp only [commutatorElement_def]; group
    | one => exact Commute.one_left w
    | mul a b _ _ iha ihb => exact iha.mul_left ihb
    | inv a _ iha => exact iha.inv_left
  obtain ⟨y, hy, hxy⟩ := hne
  have hv : x * y * x⁻¹ ∈ U := hUx y hy
  have hkW : ⁅y⁻¹, x * y * x⁻¹⁆ ∈ closure gens :=
    subset_closure ⟨_, inv_mem hy, Or.inl ⟨_, hv, rfl⟩⟩
  have hypW : y ^ p ∈ closure gens := subset_closure ⟨y, hy, Or.inr rfl⟩
  have hcp : ⁅x, y⁆ ^ p = 1 := by
    have hkp : ⁅y⁻¹, x * y * x⁻¹⁆ ^ p = 1 := by
      rw [(hWU _ hkW _ (inv_mem hy)).commutatorElement_pow_left, inv_pow]
      exact commutatorElement_eq_one_iff_commute.mpr (hWU _ hypW _ hv).inv_right.symm
    obtain ⟨j, hj⟩ := hp.dvd_choose_self two_ne_zero (lt_of_le_of_ne hp.two_le hp2.symm)
    rw [commutatorElement_def, mul_pow_of_commute_commutator (hWU _ hkW _ hv)
      (hWU _ hkW _ (inv_mem hy)), hj, pow_mul, hkp, one_pow, mul_one, conj_pow,
      (hWx _ hypW).eq, mul_inv_cancel_right, inv_pow, mul_inv_cancel]
  exact ⟨⁅x, y⁆, hcomm y hy, hcp, fun hc => hxy (commute_of_commute_commutator hm hx hc hcp)⟩

end Pairs

/-! ### Lifting coprime pairs along surjective homomorphisms -/

section Lift

variable {G : Type*} [Group G]

/-- Some power `n ^ e` with `e ≡ 1` modulo `b ^ K` is a `b`-element. -/
private lemma exists_modEq_one_pow_eq_one [Finite G] {b : ℕ} (hb : b.Prime) (n : G) (K : ℕ) :
    ∃ e : ℕ, e ≡ 1 [MOD b ^ K] ∧ ∃ k : ℕ, (n ^ e) ^ b ^ k = 1 := by
  obtain ⟨k, m, hm, hkm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos n).ne' b hb.ne_one
  obtain ⟨e, he1, he0⟩ := Nat.chineseRemainder
    ((hb.coprime_iff_not_dvd.mpr hm).pow_left K) 1 0
  refine ⟨e, he1, k, ?_⟩
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hkm, mul_comm]
  exact mul_dvd_mul_right ((Nat.modEq_zero_iff_dvd).mp he0) _

/-- If `z` centralizes the `a`-group `A`, `c ∈ A` and `c * z` is a `b`-element, then `c` is central
in `A`. -/
private lemma commute_of_mul_pow_eq_one {A : Subgroup G} {a b k : ℕ} (hab : b.Coprime a)
    (hA : IsPGroup a A) {c z : G} (hc : c ∈ A) (hz : ∀ y ∈ A, Commute z y)
    (h : (c * z) ^ b ^ k = 1) {y : G} (hy : y ∈ A) : Commute c y := by
  obtain ⟨j, hj⟩ := hA ⟨c, hc⟩
  have hj' : c ^ a ^ j = 1 := congrArg Subtype.val hj
  refine commute_of_pow_eq_one (hab.pow k j) ?_ hj'
  rw [(hz c hc).symm.mul_pow, mul_eq_one_iff_eq_inv] at h
  rw [h]
  exact ((hz y hy).pow_left _).inv_left

/-- If `x` normalizes `A`, then the powers of `x` and of `c * x`, `c ∈ A`, agree modulo `A`. -/
private lemma mul_pow_mul_inv_mem {A : Subgroup G} {x c : G} (hx : ∀ y ∈ A, x * y * x⁻¹ ∈ A)
    (hc : c ∈ A) (n : ℕ) : (c * x) ^ n * (x ^ n)⁻¹ ∈ A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (c * x) ^ (n + 1) * (x ^ (n + 1))⁻¹ =
      c * (x * ((c * x) ^ n * (x ^ n)⁻¹) * x⁻¹) by rw [pow_succ' (c * x), pow_succ' x]; group]
    exact mul_mem hc (hx _ ih)

/-- Let `π` be a surjection from a finite group. Suppose an element `x` of `b`-power order
normalizes an `a`-subgroup `A`, acts nontrivially on it and has `x ^ b` centralizing it, for
distinct primes `a` and `b`. There is an `a`-subgroup `R` mapping onto `A`, normalized by a
`b`-element `y` mapping into `A * x`, and a point of `R` fixed by `y ^ b` whose image is moved
by `π y`. -/
lemma exists_lift_moving_image [Finite G] {Q : Type*} [Group Q] {π : G →* Q}
    (hπ : Function.Surjective π) {a b : ℕ} [Fact a.Prime] [Fact b.Prime] (hab : a ≠ b)
    {A : Subgroup Q} {x : Q} (hA : IsPGroup a A) (hx : ∃ k : ℕ, x ^ b ^ k = 1)
    (hnorm : ∀ z ∈ A, x * z * x⁻¹ ∈ A) (hc : ∀ z ∈ A, Commute (x ^ b) z)
    (hm : ∃ z ∈ A, ¬ Commute x z) :
    ∃ (R : Subgroup G) (y : G), IsPGroup a R ∧ R.map π = A ∧ (∃ k : ℕ, y ^ b ^ k = 1) ∧
      (∀ z ∈ R, y * z * y⁻¹ ∈ R) ∧ π y * x⁻¹ ∈ A ∧
      ∃ w ∈ R, Commute (y ^ b) w ∧ ¬ Commute (π y) (π w) := by
  have h : IsCoprimePair a b A x := ⟨hA, hx, hnorm, hc, hm⟩
  have : Finite Q := Finite.of_surjective π hπ
  have hba : b.Coprime a := (Nat.coprime_primes Fact.out Fact.out).mpr hab.symm
  obtain ⟨K, hK⟩ := h.pow_eq_one
  -- a lift of `x` normalizing a Sylow subgroup `P` of the preimage of `A`
  obtain ⟨x₀, rfl⟩ := hπ x
  have hx₀ : x₀ ∈ normalizer (A.comap π : Set G) := mem_normalizer_fintype fun y hy => by
    simpa using h.conj_mem _ hy
  obtain ⟨P⟩ : Nonempty (Sylow a (A.comap π)) := inferInstance
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (A.comap π)
    ((A.comap π).normalizerMonoidHom ⟨x₀, hx₀⟩ • P) P
  let R : Subgroup G := (P : Subgroup (A.comap π)).map (A.comap π).subtype
  have hR : IsPGroup a R := P.isPGroup.map _
  have hn : (g : G) * x₀ ∈ normalizer (R : Set G) := by
    refine mem_normalizer_fintype ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨g * (A.comap π).normalizerMonoidHom ⟨x₀, hx₀⟩ y * g⁻¹, ?_, ?_⟩
    · rw [← hg]
      exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · change (g : G) * (x₀ * y * x₀⁻¹) * (g : G)⁻¹ = g * x₀ * y * (g * x₀)⁻¹
      group
  obtain ⟨e, he, k, hk⟩ := exists_modEq_one_pow_eq_one (Fact.out : b.Prime) ((g : G) * x₀) K
  obtain ⟨y, hy⟩ : ∃ y, y = ((g : G) * x₀) ^ e := ⟨_, rfl⟩
  rw [← hy] at hk
  have hyR : ∀ z ∈ R, y * z * y⁻¹ ∈ R := fun z hz =>
    (mem_normalizer_iff.mp (hy ▸ pow_mem hn e) z).mp hz
  -- its image acts on `A` as `x` does up to an inner automorphism
  have hyx : π y * (π x₀)⁻¹ ∈ A := by
    have h1 := mul_pow_mul_inv_mem h.conj_mem (show π g ∈ A from g.2) e
    rwa [pow_eq_self_of_modEq he hK, ← map_mul, ← map_pow, ← hy] at h1
  have hyk : (π y) ^ b ^ k = 1 := by rw [← map_pow, hk, map_one]
  have hyb : ∀ z ∈ A, Commute (π y ^ b) z := by
    intro z hz
    have h1 := mul_pow_mul_inv_mem h.conj_mem hyx b
    rw [inv_mul_cancel_right] at h1
    have h2 : Commute (π y ^ b * (π x₀ ^ b)⁻¹) z :=
      commute_of_mul_pow_eq_one (k := k) hba h.isPGroup h1 h.pow_comm (by
        rw [inv_mul_cancel_right, ← pow_mul, mul_comm, pow_mul, hyk, one_pow]) hz
    simpa using h2.mul_left (h.pow_comm z hz)
  obtain ⟨z₀, hz₀, hyz₀⟩ : ∃ z ∈ A, ¬ Commute (π y) z := by
    by_contra! hall
    obtain ⟨z, hz, hxz⟩ := h.not_comm
    refine hxz ?_
    have h2 : Commute (π y * (π x₀)⁻¹)⁻¹ z :=
      commute_of_mul_pow_eq_one (k := K) hba h.isPGroup (inv_mem hyx) hall (by simpa using hK) hz
    simpa using h2.mul_left (hall z hz)
  have hRA : R.map π = A := by
    refine le_antisymm (map_le_iff_le_comap.mpr (map_subtype_le _)) ?_
    intro t ht
    let f : A.comap π →* A := (π.comp (A.comap π).subtype).codRestrict A fun u => u.2
    have hf : Function.Surjective f := fun u => by
      obtain ⟨v, hv⟩ := hπ u
      exact ⟨⟨v, by simp [hv]⟩, Subtype.ext hv⟩
    obtain ⟨j, hj⟩ := h.isPGroup.index ((P : Subgroup (A.comap π)).map f)
    have h1 : ((P : Subgroup (A.comap π)).map f).index = 1 :=
      Nat.eq_one_of_dvd_coprimes (((Fact.out : a.Prime).coprime_iff_not_dvd.mpr
        P.not_dvd_index).pow_left j) hj.dvd (index_map_dvd _ hf)
    obtain ⟨v, hv, hvz⟩ := (index_eq_one.mp h1).ge (mem_top (⟨t, ht⟩ : A))
    exact ⟨v, ⟨v, hv, rfl⟩, congrArg Subtype.val hvz⟩
  -- the action of `y ^ b` on the fibre of `R → A` above `z₀` has a fixed point
  obtain ⟨w, hw, hwz, hyw⟩ : ∃ w ∈ R, π w = z₀ ∧ Commute (y ^ b) w := by
    obtain ⟨w₀, hw₀, rfl⟩ := hRA.ge hz₀
    have hF : ¬ b ∣ Nat.card {w | w ∈ R ∧ π w = π w₀} := by
      have e : {w | w ∈ R ∧ π w = π w₀} ≃ (R ⊓ π.ker : Subgroup G) :=
        { toFun := fun w => ⟨w₀⁻¹ * w, R.mul_mem (R.inv_mem hw₀) w.2.1, by simp [w.2.2]⟩
          invFun := fun u => ⟨w₀ * u, R.mul_mem hw₀ u.2.1, by
            rw [map_mul, MonoidHom.mem_ker.mp u.2.2, mul_one]⟩
          left_inv := fun w => Subtype.ext (mul_inv_cancel_left _ _)
          right_inv := fun u => Subtype.ext (inv_mul_cancel_left _ _) }
      rw [Nat.card_congr e]
      exact not_dvd_card_of_isPGroup Fact.out hab hR.to_inf_left
    have hybk : (y ^ b) ^ b ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hk, one_pow]
    obtain ⟨w, hw, hwy⟩ := exists_mul_eq_mul hF hybk hybk fun w hw =>
      ⟨(mem_normalizer_iff.mp (pow_mem (mem_normalizer_fintype hyR) b) w).mp hw.1, by
        rw [map_mul, map_mul, map_inv, map_pow, hw.2, (hyb _ hz₀).eq, mul_inv_cancel_right]⟩
    exact ⟨w, hw.1, hw.2, hwy⟩
  exact ⟨R, y, hR, hRA, ⟨k, hk⟩, hyR, hyx, w, hw, hyw, hwz.symm ▸ hyz₀⟩

/-- Coprime pairs lift to minimal coprime pairs along surjective homomorphisms. The `b`-element of
the lift maps to `x` up to a factor in `A`. -/
private lemma IsCoprimePair.exists_lift [Finite G] {Q : Type*} [Group Q] {π : G →* Q}
    (hπ : Function.Surjective π) {a b : ℕ} [Fact a.Prime] [Fact b.Prime] (hab : a ≠ b)
    {A : Subgroup Q} {x : Q} (h : IsCoprimePair a b A x) :
    ∃ (B : Subgroup G) (y : G), IsMinimalCoprimePair a b B y ∧ π y * x⁻¹ ∈ A := by
  obtain ⟨R, y, hR, -, ⟨k, hk⟩, hyR, hyx, w, hw, hyw, hmove⟩ :=
    exists_lift_moving_image hπ hab h.isPGroup h.pow_eq_one h.conj_mem h.pow_comm h.not_comm
  have hD : R ⊓ centralizer {y ^ b} ≤ R ∧
      (∀ z ∈ R ⊓ centralizer {y ^ b}, y * z * y⁻¹ ∈ R ⊓ centralizer {y ^ b}) ∧
      (∀ z ∈ R ⊓ centralizer {y ^ b}, Commute (y ^ b) z) ∧
      ∃ z ∈ R ⊓ centralizer {y ^ b}, ¬ Commute y z := by
    refine ⟨inf_le_left, fun z hz => ⟨hyR z hz.1, mem_centralizer_singleton_iff.mpr ?_⟩,
      fun z hz => (mem_centralizer_singleton_iff.mp hz.2).symm, w,
      ⟨hw, mem_centralizer_singleton_iff.mpr hyw.symm⟩, fun hc => hmove (hc.map π)⟩
    have h1 : Commute z (y ^ b) := mem_centralizer_singleton_iff.mp hz.2
    have h2 : Commute y (y ^ b) := Commute.self_pow y b
    exact ((h2.mul_left h1).mul_left h2.inv_left).eq
  obtain ⟨B, hB⟩ := exists_minimal_of_wellFoundedLT
    (fun B : Subgroup G => B ≤ R ∧ (∀ z ∈ B, y * z * y⁻¹ ∈ B) ∧ (∀ z ∈ B, Commute (y ^ b) z) ∧
      ∃ z ∈ B, ¬ Commute y z) ⟨_, hD⟩
  refine ⟨B, y, ⟨⟨hR.to_le hB.prop.1, ⟨k, hk⟩, hB.prop.2.1, hB.prop.2.2.1, hB.prop.2.2.2⟩,
    fun C hC hCy => ?_⟩, hyx⟩
  by_contra! hne
  exact hB.not_prop_of_lt hC ⟨hC.le.trans hB.prop.1, hCy,
    fun z hz => hB.prop.2.2.1 z (hC.le hz), hne⟩

end Lift

/-! ### Minimal coprime pairs generate Schmidt subgroups -/

section Schmidt

variable {G : Type*} [Group G]

/-- If `x` normalizes `A`, each element of the group generated by `A` and `x` is `c * x ^ n` with
`c ∈ A`. -/
private lemma exists_mul_pow_of_mem [Finite G] {A : Subgroup G} {x : G}
    (hx : ∀ y ∈ A, x * y * x⁻¹ ∈ A) {s : G} (hs : s ∈ A ⊔ zpowers x) :
    ∃ c ∈ A, ∃ n : ℕ, s = c * x ^ n := by
  let N := normalizer (A : Set G)
  let x' : N := ⟨x, mem_normalizer_fintype hx⟩
  have h1 : (A.subgroupOf N ⊔ zpowers x').map N.subtype = A ⊔ zpowers x := by
    rw [Subgroup.map_sup, map_subgroupOf_eq_of_le le_normalizer, MonoidHom.map_zpowers]
    rfl
  obtain ⟨t, ht, rfl⟩ := h1.ge hs
  obtain ⟨c, hc, z, hz, rfl⟩ := mem_sup_of_normal_left.mp ht
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hz
  exact ⟨c, hc, n, rfl⟩

/-- A subgroup inside the product of two commuting nilpotent subgroups is nilpotent. -/
private lemma isNilpotent_of_forall_exists_mul {A Z : Subgroup G} [Group.IsNilpotent A]
    [Group.IsNilpotent Z] (hcomm : ∀ c ∈ A, ∀ z ∈ Z, Commute c z) {K : Subgroup G}
    (hK : ∀ k ∈ K, ∃ c ∈ A, ∃ z ∈ Z, k = c * z) : Group.IsNilpotent K := by
  let f : A × Z →* G := A.subtype.noncommCoprod Z.subtype fun c z => hcomm c c.2 z z.2
  refine Group.nilpotent_of_surjective (f.subgroupComap K) ?_
  rintro ⟨k, hk⟩
  obtain ⟨c, hc, z, hz, rfl⟩ := hK k hk
  exact ⟨⟨(⟨c, hc⟩, ⟨z, hz⟩), hk⟩, rfl⟩

variable [Finite G] {a b : ℕ} [Fact a.Prime] [Fact b.Prime] {A : Subgroup G} {x : G}

omit [Finite G] in
/-- The group generated by a coprime pair is not nilpotent. -/
private lemma IsCoprimePair.not_isNilpotent (hab : a ≠ b) (h : IsCoprimePair a b A x) :
    ¬ Group.IsNilpotent (A ⊔ zpowers x : Subgroup G) := by
  intro hnil
  obtain ⟨y, hy, hxy⟩ := h.not_comm
  obtain ⟨k, hk⟩ := h.pow_eq_one
  obtain ⟨j, hj⟩ := h.isPGroup ⟨y, hy⟩
  have hj' : y ^ a ^ j = 1 := congrArg Subtype.val hj
  let x' : (A ⊔ zpowers x : Subgroup G) := ⟨x, le_sup_right (a := A) (mem_zpowers x)⟩
  let y' : (A ⊔ zpowers x : Subgroup G) := ⟨y, le_sup_left (b := zpowers x) hy⟩
  have hc : Commute x' y' := by
    refine Group.IsNilpotent.commute_of_orderOf_coprime (Nat.Coprime.of_dvd
      (orderOf_dvd_of_pow_eq_one (Subtype.ext hk : x' ^ b ^ k = 1))
      (orderOf_dvd_of_pow_eq_one (Subtype.ext hj' : y' ^ a ^ j = 1)) ?_)
    exact ((Nat.coprime_primes Fact.out Fact.out).mpr hab.symm).pow _ _
  exact hxy (congrArg Subtype.val hc)

/-- The proper subgroups of the group generated by a minimal coprime pair are nilpotent. -/
private lemma IsMinimalCoprimePair.isNilpotent_of_lt (hab : a ≠ b)
    (h : IsMinimalCoprimePair a b A x) {K : Subgroup G} (hK : K < A ⊔ zpowers x) :
    Group.IsNilpotent K := by
  have := h.isPGroup.isNilpotent
  have hb : b.Prime := Fact.out
  obtain ⟨k, hk⟩ := h.pow_eq_one
  by_cases hKb : ∀ g ∈ K, ∃ c ∈ A, ∃ n : ℕ, b ∣ n ∧ g = c * x ^ n
  · refine isNilpotent_of_forall_exists_mul (A := A) (Z := zpowers (x ^ b)) (fun c hc z hz => ?_)
      fun g hg => ?_
    · obtain ⟨n, rfl⟩ := hz
      exact ((h.pow_comm c hc).zpow_left n).symm
    · obtain ⟨c, hc, n, ⟨m, rfl⟩, rfl⟩ := hKb g hg
      exact ⟨c, hc, _, ⟨m, rfl⟩, by simp [pow_mul]⟩
  · push Not at hKb
    obtain ⟨g₀, hg₀, hg₀b⟩ := hKb
    obtain ⟨c₀, hc₀, n, rfl⟩ := exists_mul_pow_of_mem h.conj_mem (hK.le hg₀)
    have hn : ¬ b ∣ n := fun hd => hg₀b c₀ hc₀ n hd rfl
    -- some `b`-element of `K` lies in the coset `A * x`
    obtain ⟨g, hgK, hgx, l, hl⟩ : ∃ g ∈ K, g * x⁻¹ ∈ A ∧ ∃ l : ℕ, g ^ b ^ l = 1 := by
      obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
        (((hb.coprime_iff_not_dvd.mpr hn).symm.pow_right k).coprime_dvd_right
          (orderOf_dvd_of_pow_eq_one hk))
      have h1 := mul_pow_mul_inv_mem (fun y hy => (mem_normalizer_iff.mp
        (pow_mem (mem_normalizer_fintype h.conj_mem) n) y).mp hy) hc₀ m
      rw [hm] at h1
      obtain ⟨e, he, l, hl⟩ := exists_modEq_one_pow_eq_one hb ((c₀ * x ^ n) ^ m) k
      have h2 := mul_pow_mul_inv_mem h.conj_mem h1 e
      rw [inv_mul_cancel_right, pow_eq_self_of_modEq he hk] at h2
      exact ⟨_, pow_mem (pow_mem hg₀ m) e, h2, l, hl⟩
    -- it is conjugate to `x` under `A`
    obtain ⟨c, hc, hcg⟩ : ∃ c ∈ A, g * c = c * x := by
      refine exists_mul_eq_mul (b := b) (k := l + k) (T := (A : Set G))
        (not_dvd_card_of_isPGroup hb hab h.isPGroup) ?_ ?_ fun c hc => ?_
      · rw [pow_add, pow_mul, hl, one_pow]
      · rw [add_comm, pow_add, pow_mul, hk, one_pow]
      · rw [show g * c * x⁻¹ = g * x⁻¹ * (x * c * x⁻¹) by group]
        exact A.mul_mem hgx (h.conj_mem c hc)
    -- so we may assume that `x` lies in the subgroup
    let φ : G →* G := (MulAut.conj c⁻¹).toMonoidHom
    have hφ : ∀ z, φ z = c⁻¹ * z * c := fun z => by simp [φ]
    have hφi : Function.Injective φ := (MulAut.conj c⁻¹).injective
    have hcS : c ∈ A ⊔ zpowers x := le_sup_left (b := zpowers x) hc
    have hxS : x ∈ A ⊔ zpowers x := le_sup_right (a := A) (mem_zpowers x)
    have hxK : x ∈ K.map φ := ⟨g, hgK, by rw [hφ, mul_assoc, hcg, inv_mul_cancel_left]⟩
    have hlt : K.map φ ⊓ A < A := by
      refine lt_of_le_of_ne inf_le_right fun he => hK.not_ge fun s hs => ?_
      have h1 : A ⊔ zpowers x ≤ K.map φ := sup_le (inf_eq_right.mp he) (zpowers_le.mpr hxK)
      obtain ⟨κ, hκ, hκs⟩ := h1 (mul_mem (mul_mem (inv_mem hcS) hs) hcS)
      rw [← hφ] at hκs
      exact hφi hκs ▸ hκ
    have hcent := h.commute_of_lt _ hlt fun z hz =>
      ⟨(K.map φ).mul_mem ((K.map φ).mul_mem hxK hz.1) ((K.map φ).inv_mem hxK), h.conj_mem z hz.2⟩
    have := (h.isPGroup.to_inf_right (H := K.map φ)).isNilpotent
    have hnil : Group.IsNilpotent (K.map φ) := by
      refine isNilpotent_of_forall_exists_mul (A := K.map φ ⊓ A) (Z := zpowers x)
        (fun z hz w hw => ?_) fun z hz => ?_
      · obtain ⟨n, rfl⟩ := hw
        exact ((hcent z hz).zpow_left n).symm
      · have hzS : z ∈ A ⊔ zpowers x := by
          obtain ⟨κ, hκ, rfl⟩ := hz
          rw [hφ]
          exact mul_mem (mul_mem (inv_mem hcS) (hK.le hκ)) hcS
        obtain ⟨d, hd, n, rfl⟩ := exists_mul_pow_of_mem h.conj_mem hzS
        refine ⟨d, ⟨?_, hd⟩, x ^ n, pow_mem (mem_zpowers x) n, rfl⟩
        simpa using mul_mem hz (inv_mem (pow_mem hxK n))
    exact Group.nilpotent_of_mulEquiv (K.equivMapOfInjective φ hφi).symm

omit [Fact b.Prime] in
/-- The group generated by a coprime pair is soluble, so it is a proper subgroup of an insoluble
group. -/
private lemma IsCoprimePair.sup_ne_top (h : IsCoprimePair a b A x) (hG : ¬ Group.IsSolvable G) :
    A ⊔ zpowers x ≠ ⊤ := by
  intro htop
  have hN : A.Normal := normalizer_eq_top_iff.mp <| top_le_iff.mp <| htop ▸
    sup_le le_normalizer (zpowers_le.mpr (mem_normalizer_fintype h.conj_mem))
  have := h.isPGroup.isNilpotent
  have hq : ∀ g : G, ∃ n : ℕ, (g : G ⧸ A) = (x : G ⧸ A) ^ n := fun g => by
    obtain ⟨c, hc, n, rfl⟩ := exists_mul_pow_of_mem h.conj_mem (htop ▸ mem_top g)
    exact ⟨n, by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, one_mul,
      QuotientGroup.mk_pow]⟩
  have hc : Group.IsSolvable (G ⧸ A) := Group.isSolvable_of_comm fun p q => by
    induction p using QuotientGroup.induction_on with
    | H g₁ =>
      induction q using QuotientGroup.induction_on with
      | H g₂ =>
        obtain ⟨n, hn⟩ := hq g₁
        obtain ⟨m, hm⟩ := hq g₂
        rw [hn, hm, ← pow_add, ← pow_add, add_comm]
  exact hG (Group.isSolvable_of_subgroup_quotient A)

omit [Fact a.Prime] [Fact b.Prime] in
/-- The orders of the elements of the group generated by a coprime pair for `a` and `b` have no
prime divisors besides `a` and `b`. -/
private lemma IsCoprimePair.pow_eq_one_of_mem (h : IsCoprimePair a b A x) {s : G}
    (hs : s ∈ A ⊔ zpowers x) : ∃ i j : ℕ, s ^ (b ^ i * a ^ j) = 1 := by
  obtain ⟨c, hc, n, rfl⟩ := exists_mul_pow_of_mem h.conj_mem hs
  obtain ⟨i, hi⟩ := h.pow_eq_one
  have h1 := mul_pow_mul_inv_mem (fun y hy => (mem_normalizer_iff.mp
    (pow_mem (mem_normalizer_fintype h.conj_mem) n) y).mp hy) hc (b ^ i)
  rw [← pow_mul, mul_comm n, pow_mul, hi, one_pow, inv_one, mul_one] at h1
  obtain ⟨j, hj⟩ := h.isPGroup ⟨_, h1⟩
  exact ⟨i, j, by rw [pow_mul]; exact congrArg Subtype.val hj⟩

end Schmidt

/-! ### Images and intersections of `ℙ`-subnormal subgroups -/

section PSubnormal

/-- If a subgroup `H` and a normal subgroup `N` generate the group, then `|N : H ∩ N| = |G : H|`. -/
private lemma relIndex_eq_index_of_sup_eq_top {G : Type*} [Group G] [Finite G] {H N : Subgroup G}
    [N.Normal] (h : H ⊔ N = ⊤) : H.relIndex N = H.index := by
  have h1 : N.relIndex H = N.index := by rw [← relIndex_sup_right H N, h, relIndex_top_right]
  have h2 := index_inf (H := H) (K := N)
  rw [inf_comm, index_inf (H := N) (K := H), h1, mul_comm] at h2
  exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero N.index_ne_zero_of_finite) h2).symm

/-- Intersecting an inclusion of prime index with a normal subgroup gives an equality or an
inclusion of the same index. -/
private lemma inf_le_or_relIndex_inf_eq {G : Type*} [Group G] [Finite G] {A B N : Subgroup G}
    [N.Normal] (hp : (A.relIndex B).Prime) :
    B ⊓ N ≤ A ∨ A.relIndex (B ⊓ N) = A.relIndex B := by
  have hc : IsCoatom (A.subgroupOf B) := isCoatom_of_index_prime hp
  rcases hc.le_iff.mp (le_sup_left : A.subgroupOf B ≤ A.subgroupOf B ⊔ N.subgroupOf B) with h | h
  · right
    have := relIndex_eq_index_of_sup_eq_top h
    rwa [← inf_subgroupOf_left N B, relIndex_subgroupOf inf_le_left] at this
  · left
    intro y hy
    have h1 : (⟨y, hy.1⟩ : B) ∈ A.subgroupOf B := h ▸ le_sup_right (a := A.subgroupOf B) hy.2
    exact h1

/-- Homomorphisms do not increase indices, in the sense of divisibility. -/
private lemma relIndex_map_dvd {G Q : Type*} [Group G] [Group Q] (π : G →* Q) {H K : Subgroup G} :
    (H.map π).relIndex (K.map π) ∣ H.relIndex K := by
  refine (index_dvd_of_le ?_).trans (index_map_dvd (H.subgroupOf K) (π.subgroupMap_surjective K))
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, rfl⟩

/-- Surjective homomorphisms preserve `ℙ`-subnormality. -/
private lemma IsPSubnormal.map {G Q : Type} [Group G] [Group Q] {π : G →* Q}
    (hπ : Function.Surjective π) {S : Subgroup G} (hS : IsPSubnormal S) :
    IsPSubnormal (S.map π) := by
  have key : ∀ K : Subgroup G,
      Relation.ReflTransGen (fun A B : Subgroup G => A ≤ B ∧ (A.relIndex B).Prime) S K →
      Relation.ReflTransGen (fun A B : Subgroup Q => A ≤ B ∧ (A.relIndex B).Prime)
        (S.map π) (K.map π) := by
    intro K hK
    induction hK with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases (Nat.dvd_prime hstep.2).mp (relIndex_map_dvd π) with h | h
      · rwa [le_antisymm (relIndex_eq_one.mp h) (map_mono hstep.1)]
      · exact ih.tail ⟨map_mono hstep.1, h ▸ hstep.2⟩
  simpa [IsPSubnormal, map_top_of_surjective π hπ] using key ⊤ hS

/-- The intersection of a `ℙ`-subnormal subgroup with a normal subgroup `N` is `ℙ`-subnormal in
`N`. -/
private lemma IsPSubnormal.subgroupOf {G : Type} [Group G] [Finite G] {S N : Subgroup G} [N.Normal]
    (hS : IsPSubnormal S) : IsPSubnormal (S.subgroupOf N) := by
  have key : ∀ K : Subgroup G,
      Relation.ReflTransGen (fun A B : Subgroup G => A ≤ B ∧ (A.relIndex B).Prime) S K →
      Relation.ReflTransGen (fun A B : Subgroup N => A ≤ B ∧ (A.relIndex B).Prime)
        (S.subgroupOf N) (K.subgroupOf N) := by
    intro K hK
    induction hK with
    | refl => exact .refl
    | @tail H K _ hstep ih =>
      have hle : H.subgroupOf N ≤ K.subgroupOf N := comap_mono hstep.1
      rcases inf_le_or_relIndex_inf_eq (N := N) hstep.2 with h | h
      · rwa [le_antisymm (fun y hy => h ⟨hy, y.2⟩) hle]
      · refine ih.tail ⟨hle, ?_⟩
        rw [← inf_subgroupOf_right K N, relIndex_subgroupOf inf_le_right, h]
        exact hstep.2
  simpa [IsPSubnormal] using key ⊤ hS

end PSubnormal

/-! ### The action of a `ℙ`-subnormal subgroup on an elementary abelian normal subgroup -/

section PrimeQuotient

/-- If `S` normalizes `D` and its normal subgroup `I` of prime index `r`, then an element of `S`
killed by every homomorphism from `S` to the multiplicative monoid of `ZMod r` acts trivially on
`D / I`. -/
private lemma conj_mul_inv_mem_of_forall_hom {G : Type*} [Group G] {S D I : Subgroup G}
    [hN : (I.subgroupOf D).Normal] {r : ℕ} (hr : r.Prime) (hi : I.relIndex D = r)
    (hD : ∀ s ∈ S, ∀ d ∈ D, s * d * s⁻¹ ∈ D) (hI : ∀ s ∈ S, ∀ d ∈ I, s * d * s⁻¹ ∈ I) {s : S}
    (hs : ∀ χ : S →* ZMod r, χ s = 1) {d : G} (hd : d ∈ D) : (s : G) * d * (s : G)⁻¹ * d⁻¹ ∈ I := by
  have : Fact r.Prime := ⟨hr⟩
  have hcard : Nat.card (D ⧸ I.subgroupOf D) = r := by rw [← index_eq_card]; exact hi
  have : IsCyclic (D ⧸ I.subgroupOf D) := isCyclic_of_prime_card hcard
  let c : S → D →* D := fun t =>
    { toFun := fun d => ⟨t * d * (t : G)⁻¹, hD t t.2 d d.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun d e => Subtype.ext (by simp [mul_assoc]) }
  let act : S → D ⧸ I.subgroupOf D →* D ⧸ I.subgroupOf D := fun t =>
    QuotientGroup.map _ _ (c t) fun d hd => hI t t.2 d hd
  let _ : MulDistribMulAction S (D ⧸ I.subgroupOf D) :=
    { smul := fun t q => act t q
      one_smul := fun q => by
        induction q using QuotientGroup.induction_on with
        | H d => exact congrArg _ (Subtype.ext (by simp [c]))
      mul_smul := fun t u q => by
        induction q using QuotientGroup.induction_on with
        | H d => exact congrArg _ (Subtype.ext (by simp [c, mul_assoc]))
      smul_mul := fun t => map_mul (act t)
      smul_one := fun t => map_one (act t) }
  have h1 := MulDistribMulAction.toMonoidHomZModOfIsCyclic_apply hcard s
    ((⟨d, hd⟩ : D) : D ⧸ I.subgroupOf D) 1 (by rw [hs]; simp)
  rw [zpow_one] at h1
  have h2 : (c s ⟨d, hd⟩ : D ⧸ I.subgroupOf D) = ((⟨d, hd⟩ : D) : D ⧸ I.subgroupOf D) := h1
  rw [QuotientGroup.eq_iff_div_mem] at h2
  simpa [mem_subgroupOf, div_eq_mul_inv, c] using h2

/-- Let the `ℙ`-subnormal subgroup `S` meet the normal elementary abelian `r`-subgroup `W`
trivially. An element of `S` of order prime to `r` which every homomorphism from `S` to the
multiplicative monoid of `ZMod r` kills centralizes `W`. -/
private lemma IsPSubnormal.commute_of_forall_hom {G : Type} [Group G] [Finite G] {S W : Subgroup G}
    [W.Normal] (hW : ∀ v ∈ W, ∀ w ∈ W, Commute v w) {r : ℕ} (hr : r.Prime)
    (hWr : ∀ w ∈ W, w ^ r = 1) (hS : IsPSubnormal S) (hSW : S ⊓ W = ⊥) {s : S}
    (hs : ∀ χ : S →* ZMod r, χ s = 1) {m : ℕ} (hm : m.Coprime r) (hsm : (s : G) ^ m = 1) :
    ∀ w ∈ W, Commute (s : G) w := by
  suffices key : ∀ K : Subgroup G,
      Relation.ReflTransGen (fun A B : Subgroup G => A ≤ B ∧ (A.relIndex B).Prime) S K →
      S ≤ K ∧ ∀ w ∈ K ⊓ W, Commute (s : G) w from
    fun w hw => (key ⊤ hS).2 w ⟨mem_top w, hw⟩
  intro K hK
  induction hK with
  | refl => exact ⟨le_rfl, fun w hw => by rw [mem_bot.mp (hSW.le hw)]; exact Commute.one_right _⟩
  | @tail H K _ hstep ih =>
    refine ⟨ih.1.trans hstep.1, fun w hw => ?_⟩
    rcases inf_le_or_relIndex_inf_eq (N := W) hstep.2 with h | h
    · exact ih.2 w ⟨h hw, hw.2⟩
    have hn : ((H ⊓ W).subgroupOf (K ⊓ W)).Normal := by
      constructor
      intro d hd g
      have h1 : g * d * g⁻¹ = d :=
        Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (hW g g.2.2 d d.2.2).eq)
      rwa [h1]
    have hi : (H ⊓ W).relIndex (K ⊓ W) = H.relIndex K := by
      rw [← h, ← inf_relIndex_right H (K ⊓ W), ← inf_relIndex_right (H ⊓ W) (K ⊓ W)]
      congr 1
      rw [inf_assoc, inf_left_comm W K W, inf_idem]
    have hrt : H.relIndex K = r := by
      by_contra hne
      have hc := (Nat.coprime_primes hstep.2 hr).mpr hne
      have h1 : (H ⊓ W).relIndex (K ⊓ W) = 1 := relIndex_eq_one.mpr fun d hd => by
        refine mem_of_pow_mem_of_coprime hc ?_ (by rw [hWr d hd.2]; exact one_mem _)
        have := ((H ⊓ W).subgroupOf (K ⊓ W)).pow_index_mem ⟨d, hd⟩
        rw [show ((H ⊓ W).subgroupOf (K ⊓ W)).index = H.relIndex K from hi] at this
        exact this
      exact hstep.2.ne_one (hi.symm.trans h1)
    have h2 : ⁅(s : G), w⁆ ∈ H ⊓ W := by
      refine conj_mul_inv_mem_of_forall_hom hr (hi.trans hrt) (fun t ht d hd => ?_)
        (fun t ht d hd => ?_) hs hw
      · have h3 := hstep.1 (ih.1 ht)
        exact ⟨K.mul_mem (K.mul_mem h3 hd.1) (K.inv_mem h3), ‹W.Normal›.conj_mem d hd.2 t⟩
      · have h3 := ih.1 ht
        exact ⟨H.mul_mem (H.mul_mem h3 hd.1) (H.inv_mem h3), ‹W.Normal›.conj_mem d hd.2 t⟩
    exact commute_of_commute_commutator hm hsm (ih.2 _ h2) (hWr _ h2.2)

end PrimeQuotient

/-! ### Soluble normal subgroups of perfect groups -/

section Perfect

variable {G : Type*} [Group G]

/-- Homomorphisms from a perfect group to a commutative monoid are trivial. -/
private lemma hom_eq_one_of_isPerfect [Group.IsPerfect G] {M : Type*} [CommMonoid M] (χ : G →* M)
    (g : G) : χ g = 1 := by
  have h := Group.Abelianization.commutator_le_ker χ.toHomUnits
  rw [Group.IsPerfect.commutator_eq_top] at h
  exact congrArg Units.val (MonoidHom.mem_ker.mp (h (mem_top g)))

/-- A nontrivial soluble subgroup properly contains its commutator subgroup. -/
private lemma commutator_lt_self {D : Subgroup G} [Group.IsSolvable D] (hD : D ≠ ⊥) :
    ⁅D, D⁆ < D := by
  have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr hD
  refine lt_of_le_of_ne (commutator_le_self D) fun h => ?_
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial D).ne
    (Subgroup.isPerfect_iff.mpr h).commutator_eq_top

/-- In a finite perfect group every normal soluble subgroup lies in every subgroup of prime
index. -/
private lemma le_of_index_prime [Finite G] [Group.IsPerfect G] {R M : Subgroup G} [hR : R.Normal]
    [Group.IsSolvable R] (hM : M.index.Prime) : R ≤ M := by
  by_contra hRM
  obtain ⟨D, hD⟩ := exists_minimal_of_wellFoundedLT
    (fun D : Subgroup G => D.Normal ∧ D ≤ R ∧ ¬ D ≤ M) ⟨R, hR, le_rfl, hRM⟩
  obtain ⟨hDn, hDR, hDM⟩ := hD.prop
  have hDbot : D ≠ ⊥ := fun h => hDM (h ▸ bot_le)
  have : Group.IsSolvable D := Group.isSolvable_of_isSolvable_injective (inclusion_injective hDR)
  have hDD : ⁅D, D⁆ ≤ M := by
    by_contra h
    have hlt := commutator_lt_self hDbot
    exact hlt.not_ge (hD.le_of_le ⟨inferInstance, hlt.le.trans hDR, h⟩ hlt.le)
  have hsup : M ⊔ D = ⊤ := by
    have hc := isCoatom_of_index_prime hM
    exact (hc.le_iff.mp le_sup_left).resolve_right fun h => hDM (h ▸ le_sup_right)
  have hi : (M ⊓ D).relIndex D = M.index := by
    rw [inf_relIndex_right, relIndex_eq_index_of_sup_eq_top hsup]
  have hcomm : ∀ d ∈ D, ∀ e ∈ D, ⁅d, e⁆ ∈ M := fun d hd e he =>
    hDD (commutator_mem_commutator hd he)
  have hIn : (M ⊓ D).Normal := by
    refine ⟨fun n hn g => ⟨?_, hDn.conj_mem n hn.2 g⟩⟩
    obtain ⟨m, hm, d, hd, rfl⟩ := mem_sup_of_normal_right.mp (hsup ▸ mem_top g)
    rw [show m * d * n * (m * d)⁻¹ = m * (⁅d, n⁆ * n) * m⁻¹ by
      simp only [commutatorElement_def]; group]
    exact M.mul_mem (M.mul_mem hm (M.mul_mem (hcomm d hd n hn.2) hn.1)) (M.inv_mem hm)
  have key : ∀ g : G, ∀ d ∈ D, ⁅g, d⁆ ∈ M := fun g d hd => by
    have := conj_mul_inv_mem_of_forall_hom (S := ⊤) (D := D) (I := M ⊓ D) hM hi
      (fun s _ d hd => hDn.conj_mem d hd s) (fun s _ d hd => hIn.conj_mem d hd s)
      (s := ⟨g, mem_top g⟩) (fun χ => hom_eq_one_of_isPerfect χ _) hd
    exact this.1
  have hMn : M.Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨m, hm, d, hd, rfl⟩ := mem_sup_of_normal_right.mp (hsup ▸ mem_top g)
    rw [show m * d * n * (m * d)⁻¹ = m * (⁅n, d⁆⁻¹ * n) * m⁻¹ by
      simp only [commutatorElement_def]; group]
    exact M.mul_mem (M.mul_mem hm (M.mul_mem (M.inv_mem (key n d hd)) hn)) (M.inv_mem hm)
  have : Fact M.index.Prime := ⟨hM⟩
  have : IsCyclic (G ⧸ M) := isCyclic_of_prime_card (index_eq_card M).symm
  have := Group.IsPerfect.subsingleton_of_isMulCommutative (G := G ⧸ M)
  exact hM.ne_one ((index_eq_card M).trans (Nat.card_of_subsingleton (1 : G ⧸ M)))

/-- Suppose that the normal subgroup `R` contains every proper normal subgroup of `G`, and let `M`
be a subgroup of prime index containing `R`. Then the index of `M` is the largest prime divisor of
the index of `R`, and `R` contains the elements of `M` whose order is a power of that prime. -/
private lemma prime_index_facts [Finite G] {R M : Subgroup G} [R.Normal]
    (hRmax : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ R) (hRM : R ≤ M) (hM : M.index.Prime) :
    M.index ∣ R.index ∧ (∀ q : ℕ, q.Prime → q ∣ R.index → q ≤ M.index) ∧
      ∀ x ∈ M, ∀ k : ℕ, x ^ M.index ^ k = 1 → x ∈ R := by
  have hcore : M.normalCore = R := by
    refine le_antisymm (hRmax _ inferInstance fun h => ?_) (normal_le_normalCore.mpr hRM)
    exact hM.ne_one (index_eq_one.mpr (top_le_iff.mp (h ▸ M.normalCore_le)))
  have hdvd : R.index ∣ M.index.factorial := hcore ▸ M.index_normalCore_dvd_factorial_index
  refine ⟨index_dvd_of_le hRM, fun q hq hqR => (hq.dvd_factorial).mp (hqR.trans hdvd),
    fun x hx k hxk => ?_⟩
  have hc : (R.relIndex M).Coprime M.index := by
    have h1 : R.relIndex M ∣ (M.index - 1).factorial := by
      rw [← relIndex_mul_index hRM, ← Nat.mul_factorial_pred hM.ne_zero, mul_comm] at hdvd
      exact Nat.dvd_of_mul_dvd_mul_left hM.pos hdvd
    refine (hM.coprime_iff_not_dvd.mpr fun h2 => ?_).symm
    have := (hM.dvd_factorial).mp (h2.trans h1)
    have := hM.pos
    omega
  have h1 : x ^ R.relIndex M ∈ R := (R.subgroupOf M).pow_index_mem ⟨x, hx⟩
  exact mem_of_pow_mem_of_coprime (hc.pow_right k) h1 (by rw [hxk]; exact one_mem _)

end Perfect

/-! ### Noncentral elementary abelian sections -/

section Sections

/-- `W` is a normal elementary abelian `r`-subgroup of the quotient of `G` by the normal subgroup
`U`. -/
private structure IsElementarySection {G : Type*} [Group G] (r : ℕ) (U : Subgroup G) [U.Normal]
    (W : Subgroup (G ⧸ U)) : Prop where
  normal : W.Normal
  comm : ∀ v ∈ W, ∀ w ∈ W, Commute v w
  pow_eq_one : ∀ w ∈ W, w ^ r = 1

/-- `W` is a normal elementary abelian `r`-subgroup of the quotient of `G` by the normal subgroup
`U`, and it is not central. -/
private structure IsNoncentralSection {G : Type*} [Group G] (r : ℕ) (U : Subgroup G) [U.Normal]
    (W : Subgroup (G ⧸ U)) : Prop extends IsElementarySection r U W where
  noncentral : ∃ g : G, ∃ w ∈ W, ¬ Commute (g : G ⧸ U) w

/-- A nontrivial soluble normal subgroup `W` contains properly a normal subgroup `U` of the whole
group with `W / U` elementary abelian. -/
private lemma exists_isElementarySection {G : Type*} [Group G] [Finite G] {W : Subgroup G}
    [hWn : W.Normal] [Group.IsSolvable W] (hW : W ≠ ⊥) :
    ∃ (U : Subgroup G) (_ : U.Normal), U < W ∧ ∃ s : ℕ, s.Prime ∧
      IsElementarySection s U (W.map (QuotientGroup.mk' U)) := by
  obtain ⟨U, hU⟩ := exists_maximal_of_wellFoundedGT
    (fun U : Subgroup G => U.Normal ∧ U < W ∧ ⁅W, W⁆ ≤ U)
    ⟨⁅W, W⁆, inferInstance, commutator_lt_self hW, le_rfl⟩
  obtain ⟨hUn, hUW, hUc⟩ := hU.prop
  have hcomm : ∀ v ∈ W, ∀ w ∈ W, Commute (v : G ⧸ U) (w : G ⧸ U) := fun v hv w hw =>
    commutatorElement_eq_one_iff_commute.mp
      ((QuotientGroup.eq_one_iff ⁅v, w⁆).mpr (hUc (commutator_mem_commutator hv hw)))
  -- some element of `W / U` has prime order `s`
  obtain ⟨s, hs, w, hw, hwU, hws⟩ : ∃ s : ℕ, s.Prime ∧ ∃ w ∈ W, w ∉ U ∧ (w : G ⧸ U) ^ s = 1 := by
    obtain ⟨w, hw, hwU⟩ := IsConcreteLE.exists_of_lt hUW
    obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (n := orderOf (w : G ⧸ U)) fun h =>
      hwU ((QuotientGroup.eq_one_iff w).mp (orderOf_eq_one_iff.mp h))
    refine ⟨s, hs, w ^ (orderOf (w : G ⧸ U) / s), pow_mem hw _, fun h => ?_, ?_⟩
    · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow] at h
      have hpos := orderOf_pos (w : G ⧸ U)
      exact (Nat.div_lt_self hpos hs.one_lt).not_ge
        (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos hsd) hs.pos) (orderOf_dvd_of_pow_eq_one h))
    · rw [QuotientGroup.mk_pow, ← pow_mul, Nat.div_mul_cancel hsd, pow_orderOf_eq_one]
  -- so all of them do, by maximality of `U`
  let V : Subgroup G :=
    { carrier := {v | v ∈ W ∧ (v : G ⧸ U) ^ s = 1}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := fun {v w} hv hw => ⟨mul_mem hv.1 hw.1, by
        rw [QuotientGroup.mk_mul, (hcomm v hv.1 w hw.1).mul_pow, hv.2, hw.2, one_mul]⟩
      inv_mem' := fun {v} hv => ⟨inv_mem hv.1, by
        rw [QuotientGroup.mk_inv, inv_pow, hv.2, inv_one]⟩ }
  have hVn : V.Normal := ⟨fun v hv g => ⟨hWn.conj_mem v hv.1 g, by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, conj_pow, hv.2]
    simp⟩⟩
  have hUV : U ≤ V := fun v hv => ⟨hUW.le hv, by
    rw [(QuotientGroup.eq_one_iff v).mpr hv, one_pow]⟩
  have hVW : V = W := by
    by_contra hVW
    exact hwU (hU.le_of_ge ⟨hVn, lt_of_le_of_ne (fun v hv => hv.1) hVW, hUc.trans hUV⟩ hUV
      ⟨hw, hws⟩)
  refine ⟨U, hUn, hUW, s, hs, hWn.map _ (QuotientGroup.mk'_surjective U), ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact hcomm v hv w hw
  · rintro _ ⟨v, hv, rfl⟩
    exact (hVW.ge hv).2

/-- If all proper normal subgroups lie in `R`, so do the elements acting trivially on a noncentral
section. -/
private lemma IsNoncentralSection.mem_of_forall_commute {G : Type*} [Group G] {R U : Subgroup G}
    (hRmax : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ R) [U.Normal] {r : ℕ}
    {W : Subgroup (G ⧸ U)} (hW : IsNoncentralSection r U W) {g : G}
    (hg : ∀ w ∈ W, Commute (g : G ⧸ U) w) : g ∈ R := by
  have := hW.normal
  refine hRmax ((centralizer (W : Set (G ⧸ U))).comap (QuotientGroup.mk' U)) inferInstance
    (fun h => ?_) fun w hw => (hg w hw).eq.symm
  obtain ⟨x, w, hw, hxw⟩ := hW.noncentral
  have hx : x ∈ (centralizer (W : Set (G ⧸ U))).comap (QuotientGroup.mk' U) := h ▸ mem_top x
  exact hxw (hx w hw).symm

/-- If the `a`-subgroup of a coprime pair lies in a soluble normal subgroup, then the group has a
noncentral elementary abelian section of characteristic `a`. -/
private lemma IsCoprimePair.exists_noncentralSection {G : Type*} [Group G] [Finite G]
    {R : Subgroup G} [hR : R.Normal] [Group.IsSolvable R] {a b : ℕ} [Fact a.Prime] [Fact b.Prime]
    (hab : a ≠ b) {A : Subgroup G} {x : G} (h : IsCoprimePair a b A x) (hAR : A ≤ R) :
    ∃ (U : Subgroup G) (_ : U.Normal) (W : Subgroup (G ⧸ U)), IsNoncentralSection a U W := by
  obtain ⟨z₀, hz₀, hxz₀⟩ := h.not_comm
  obtain ⟨W, hW⟩ := exists_minimal_of_wellFoundedLT
    (fun W : Subgroup G => W.Normal ∧ W ≤ R ∧ ∃ z ∈ A, z ∈ W ∧ ¬ Commute x z)
    ⟨R, hR, le_rfl, z₀, hz₀, hAR hz₀, hxz₀⟩
  obtain ⟨hWn, hWR, z, hz, hzW, hxz⟩ := hW.prop
  have : Group.IsSolvable W := Group.isSolvable_of_isSolvable_injective (inclusion_injective hWR)
  have hWbot : W ≠ ⊥ := by
    rintro rfl
    exact hxz (by rw [mem_bot.mp hzW]; exact Commute.one_right x)
  obtain ⟨U, hUn, hUW, s, hs, hsec⟩ := exists_isElementarySection hWbot
  have hcent : ∀ y ∈ A, y ∈ U → Commute x y := fun y hy hyU => by
    by_contra hxy
    exact hUW.not_ge (hW.le_of_le ⟨hUn, hUW.le.trans hWR, y, hy, hyU, hxy⟩ hUW.le)
  obtain ⟨j, hj⟩ := h.isPGroup ⟨z, hz⟩
  have hj' : z ^ a ^ j = 1 := congrArg Subtype.val hj
  have hsa : s = a := by
    by_contra hsa
    refine hxz (hcent z hz (mem_of_pow_mem_of_coprime
      (((Nat.coprime_primes hs Fact.out).mpr hsa).pow_right j)
      ((QuotientGroup.eq_one_iff (z ^ s)).mp (hsec.pow_eq_one _ ⟨z, hzW, rfl⟩)) ?_))
    rw [hj']
    exact one_mem _
  subst hsa
  refine ⟨U, hUn, W.map (QuotientGroup.mk' U), hsec, x, z, ⟨z, hzW, rfl⟩, fun hc => ?_⟩
  obtain ⟨k, hk⟩ := h.pow_eq_one
  have hxzA : ⁅x, z⁆ ∈ A := mul_mem (h.conj_mem z hz) (inv_mem hz)
  have hxzU : ⁅x, z⁆ ∈ U := (QuotientGroup.eq_one_iff _).mp
    (commutatorElement_eq_one_iff_commute.mpr hc)
  obtain ⟨i, hi⟩ := h.isPGroup ⟨_, hxzA⟩
  exact hxz (commute_of_commute_commutator
    (((Nat.coprime_primes Fact.out hs).mpr hab.symm).pow k i) hk (hcent _ hxzA hxzU)
    (congrArg Subtype.val hi))

/-- Suppose that the normal subgroup `R` contains every proper normal subgroup of `G`, that the
minimal coprime pair `(A, x)` for `a` and `b` generates a `ℙ`-subnormal subgroup, and that `G` has a
noncentral elementary abelian section of a third characteristic `r`. Then `R` contains `A` and
`x ^ (r - 1)`. -/
private lemma IsMinimalCoprimePair.le_and_pow_mem {G : Type} [Group G] [Finite G] {R : Subgroup G}
    [hR : R.Normal] (hRmax : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ R) {a b r : ℕ}
    [Fact a.Prime] [Fact b.Prime] [Fact r.Prime] (hab : a ≠ b) (hra : r ≠ a) (hrb : r ≠ b)
    {A : Subgroup G} {x : G} (h : IsMinimalCoprimePair a b A x)
    (hS : IsPSubnormal (A ⊔ zpowers x)) {U : Subgroup G} [U.Normal] {W : Subgroup (G ⧸ U)}
    (hW : IsNoncentralSection r U W) : A ≤ R ∧ x ^ (r - 1) ∈ R := by
  have hr : r.Prime := Fact.out
  have hrac : a.Coprime r := (Nat.coprime_primes Fact.out hr).mpr hra.symm
  have hrbc : b.Coprime r := (Nat.coprime_primes Fact.out hr).mpr hrb.symm
  have hbac : b.Coprime a := (Nat.coprime_primes Fact.out Fact.out).mpr hab.symm
  obtain ⟨k, hk⟩ := h.pow_eq_one
  have hWn := hW.normal
  let π := QuotientGroup.mk' U
  have hdisj : (A ⊔ zpowers x).map π ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨s, hs, rfl⟩, hsW⟩
    obtain ⟨i, j, hij⟩ := h.pow_eq_one_of_mem hs
    have h1 := hW.pow_eq_one _ hsW
    have h2 : (π s) ^ (b ^ i * a ^ j) = 1 := by rw [← map_pow, hij, map_one]
    exact mem_of_pow_mem_of_coprime (H := (⊥ : Subgroup (G ⧸ U)))
      (Nat.Coprime.mul_left (hrbc.pow_left i) (hrac.pow_left j)) (mem_bot.mpr h2) (mem_bot.mpr h1)
  -- an element of `r'`-order killed by all homomorphisms to `ZMod r` lies in `R`
  have key : ∀ (s : (A ⊔ zpowers x : Subgroup G)) (m : ℕ),
      (∀ χ : (A ⊔ zpowers x : Subgroup G) →* ZMod r, χ s = 1) → m.Coprime r →
      (s : G) ^ m = 1 → (s : G) ∈ R := by
    intro s m hs hm hsm
    refine hW.mem_of_forall_commute hRmax ?_
    refine (hS.map (QuotientGroup.mk'_surjective U)).commute_of_forall_hom hW.comm hr hW.pow_eq_one
      hdisj (s := π.subgroupMap _ s) (fun χ => hs (χ.comp (π.subgroupMap _))) hm ?_
    change (π s) ^ m = 1
    rw [← map_pow, hsm, map_one]
  have hxS : x ∈ A ⊔ zpowers x := le_sup_right (a := A) (mem_zpowers x)
  constructor
  · have hcomm : ∀ z ∈ A, ⁅x, z⁆ ∈ A ⊓ R := fun z hz => by
      have hzS : z ∈ A ⊔ zpowers x := le_sup_left (b := zpowers x) hz
      have hxzA : ⁅x, z⁆ ∈ A := mul_mem (h.conj_mem z hz) (inv_mem hz)
      obtain ⟨i, hi⟩ := h.isPGroup ⟨_, hxzA⟩
      refine ⟨hxzA, key ⁅(⟨x, hxS⟩ : (A ⊔ zpowers x : Subgroup G)), ⟨z, hzS⟩⁆ (a ^ i)
        (fun χ => ?_) (hrac.pow_left i) (congrArg Subtype.val hi)⟩
      have h1 : χ.toHomUnits ⁅(⟨x, hxS⟩ : (A ⊔ zpowers x : Subgroup G)), ⟨z, hzS⟩⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
        exact Commute.all _ _
      exact congrArg Units.val h1
    by_contra hAR
    obtain ⟨z, hz, hxz⟩ := h.not_comm
    have hlt : A ⊓ R < A := lt_of_le_of_ne inf_le_left fun he => hAR (inf_eq_left.mp he)
    obtain ⟨i, hi⟩ := h.isPGroup ⟨_, (hcomm z hz).1⟩
    exact hxz (commute_of_commute_commutator (hbac.pow k i) hk
      (h.commute_of_lt _ hlt (fun y hy => ⟨h.conj_mem y hy.1, hR.conj_mem y hy.2 x⟩) _
        (hcomm z hz))
      (congrArg Subtype.val hi))
  · refine key (⟨x, hxS⟩ ^ (r - 1)) (b ^ k) (fun χ => ?_) (hrbc.pow_left k) ?_
    · rw [map_pow]
      exact ZMod.pow_card_sub_one_eq_one ((Group.isUnit _).map χ).ne_zero
    · change (x ^ (r - 1)) ^ b ^ k = 1
      rw [← pow_mul, mul_comm, pow_mul, hk, one_pow]

end Sections

/-! ### The theorem -/

section Main

/-- A proper `ℙ`-subnormal subgroup lies in a subgroup of prime index. -/
private lemma exists_prime_index_of_isPSubnormal {G : Type} [Group G] {S : Subgroup G}
    (hS : IsPSubnormal S) (hne : S ≠ ⊤) : ∃ M : Subgroup G, S ≤ M ∧ M.index.Prime := by
  rcases Relation.ReflTransGen.cases_tail hS with h | ⟨M, hSM, hM⟩
  · exact absurd h.symm hne
  · refine ⟨M, ?_, by simpa using hM.2⟩
    clear hM hS hne
    induction hSM with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans hstep.1

/-- Suppose that the normal subgroup `R` of a finite perfect group `G` contains every proper normal
subgroup and is soluble but not central. Then `G` has a noncentral elementary abelian section, of
some characteristic `s`, such that for each odd prime divisor `b ≠ s` of the index of `R` there is a
minimal coprime pair for `s` and `b` whose `b`-element lies outside `R`. -/
private lemma exists_section_and_pairs {G : Type} [Group G] [Finite G] [Group.IsPerfect G]
    {R : Subgroup G} [hR : R.Normal] [Group.IsSolvable R]
    (hRmax : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ R) (hRc : ⁅R, (⊤ : Subgroup G)⁆ ≠ ⊥) :
    ∃ (s : ℕ) (U : Subgroup G) (_ : U.Normal) (W : Subgroup (G ⧸ U)), s.Prime ∧
      IsNoncentralSection s U W ∧ ∀ b : ℕ, b.Prime → b ≠ 2 → b ≠ s → b ∣ R.index →
        ∃ (A : Subgroup G) (x : G), IsMinimalCoprimePair s b A x ∧ x ∉ R := by
  let N : Subgroup G := ⁅R, (⊤ : Subgroup G)⁆
  have hNR : N ≤ R := commutator_le_left R ⊤
  have hNn : N.Normal := inferInstance
  have : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective (inclusion_injective hNR)
  obtain ⟨U, hUn, hUN, s, hs, hsec'⟩ := exists_isElementarySection hRc
  have hsec : IsNoncentralSection s U (N.map (QuotientGroup.mk' U)) := by
    refine ⟨hsec', ?_⟩
    by_contra! hall
    -- by the three subgroups lemma `R` would be central modulo `U`
    let π := QuotientGroup.mk' U
    have h1 : ⁅⁅R.map π, (⊤ : Subgroup (G ⧸ U))⁆, (⊤ : Subgroup (G ⧸ U))⁆ = ⊥ := by
      rw [← map_top_of_surjective π (QuotientGroup.mk'_surjective U), ← map_commutator,
        map_top_of_surjective π (QuotientGroup.mk'_surjective U), eq_bot_iff, commutator_le]
      intro w hw q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U q
      exact mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (hall g w hw).symm)
    have h2 : ⁅⁅(⊤ : Subgroup (G ⧸ U)), (⊤ : Subgroup (G ⧸ U))⁆, R.map π⁆ = ⊥ :=
      commutator_commutator_eq_bot_of_rotate (by rw [commutator_comm ⊤ (R.map π), h1]) h1
    rw [Subgroup.commutator_eq_self, commutator_comm,
      ← map_top_of_surjective π (QuotientGroup.mk'_surjective U), ← map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h2
    exact hUN.not_ge h2
  refine ⟨s, U, hUn, N.map (QuotientGroup.mk' U), hs, hsec, fun b hb hb2 hbs hbR => ?_⟩
  have : Fact b.Prime := ⟨hb⟩
  have : Fact s.Prime := ⟨hs⟩
  -- a noncentral element of order `b` in `G / N`
  obtain ⟨c, hc, hcb, P, y, hP⟩ := exists_coprimePair (G := G ⧸ N) (p := b)
    (by rw [← index_eq_card]; exact hbR.trans (index_dvd_of_le hNR))
  obtain ⟨k, hk⟩ := hP.pow_eq_one
  obtain ⟨z, -, hzb, hyz⟩ := exists_pow_eq_one_not_commute hb2
    (((Nat.coprime_primes hc hb).mpr hcb).pow_left k) hk P hP.isPGroup hP.conj_mem hP.not_comm
  obtain ⟨u₀, rfl⟩ := QuotientGroup.mk'_surjective N z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
  obtain ⟨e, he, l, hl⟩ := exists_modEq_one_pow_eq_one hb u₀ 1
  obtain ⟨u, hu⟩ : ∃ u, u = u₀ ^ e := ⟨_, rfl⟩
  rw [← hu] at hl
  have huN : QuotientGroup.mk' N u = QuotientGroup.mk' N u₀ := by
    rw [hu, map_pow, pow_eq_self_of_modEq he (by rw [pow_one]; exact hzb)]
  have huR : u ∉ R := fun huR => hyz <| by
    rw [← huN]
    exact ((commutatorElement_eq_one_iff_commute (g₁ := QuotientGroup.mk' N u)
      (g₂ := QuotientGroup.mk' N g)).mp ((QuotientGroup.eq_one_iff ⁅u, g⁆).mpr
        (commutator_mem_commutator huR (mem_top g)))).symm
  have hub : u ^ b ∈ N := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' N (u ^ b) = 1
    rw [map_pow, huN, hzb])
  -- it acts nontrivially on the section
  have hpair : IsCoprimePair s b (N.map (QuotientGroup.mk' U)) (QuotientGroup.mk' U u) := by
    refine ⟨fun w => ⟨1, Subtype.ext ?_⟩, ⟨l, by rw [← map_pow, hl, map_one]⟩,
      fun w hw => hsec.normal.conj_mem w hw _, fun w hw => ?_, ?_⟩
    · rw [pow_one]
      exact hsec.pow_eq_one w w.2
    · rw [← map_pow]
      exact hsec.comm _ ⟨_, hub, rfl⟩ w hw
    · by_contra! hall
      exact huR (hsec.mem_of_forall_commute hRmax hall)
  obtain ⟨A, x, hAx, v, hv, hvx⟩ :=
    hpair.exists_lift (QuotientGroup.mk'_surjective U) hbs.symm
  refine ⟨A, x, hAx, fun hxR => huR ?_⟩
  have h1 : v⁻¹ * (x * u⁻¹) ∈ U := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' U (v⁻¹ * (x * u⁻¹)) = 1
    rw [map_mul, map_inv, hvx, map_mul, map_inv, inv_mul_cancel]
  have h2 : x * u⁻¹ ∈ R := by
    have := mul_mem (hNR hv) (hNR (hUN.le h1))
    rwa [mul_inv_cancel_left] at this
  have h3 := mul_mem (inv_mem h2) hxR
  rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h3

/-- A Schmidt subgroup of a subgroup `N` is a Schmidt subgroup of the whole group. -/
private lemma isSchmidtSubgroup_map_subtype {G : Type} [Group G] {N : Subgroup G} {H : Subgroup N}
    (hH : IsSchmidtSubgroup H) : IsSchmidtSubgroup (H.map N.subtype) := by
  refine ⟨fun h => hH.1 (Group.nilpotent_of_mulEquiv
    (H.equivMapOfInjective N.subtype N.subtype_injective).symm), fun K hK => ?_⟩
  have hKN : K ≤ N := hK.le.trans (map_subtype_le H)
  have hlt : K.subgroupOf N < H := by
    refine lt_of_le_of_ne (fun y hy => ?_) fun h => hK.ne ?_
    · obtain ⟨w, hw, hwy⟩ := hK.le hy
      exact Subtype.ext hwy ▸ hw
    · rw [← h, map_subgroupOf_eq_of_le hKN]
  have := hH.2 _ hlt
  exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hKN)

/-- The subgroup generated by a minimal coprime pair is a Schmidt subgroup. -/
private lemma IsMinimalCoprimePair.isSchmidtSubgroup {G : Type} [Group G] [Finite G] {a b : ℕ}
    [Fact a.Prime] [Fact b.Prime] (hab : a ≠ b) {A : Subgroup G} {x : G}
    (h : IsMinimalCoprimePair a b A x) : IsSchmidtSubgroup (A ⊔ zpowers x) :=
  ⟨h.not_isNilpotent hab, fun _ hK => h.isNilpotent_of_lt hab hK⟩

/-- In a finite group let a `b`-element `x` normalize an `a`-subgroup `A` for distinct primes
`a`, `b`. If `x ^ b` centralizes `A`, and `x` centralizes every proper `x`-invariant subgroup
of `A` but not `A` itself, then `A` and `x` generate a Schmidt subgroup. -/
lemma isSchmidtSubgroup_of_minimal_action {G : Type} [Group G] [Finite G] {a b : ℕ}
    [Fact a.Prime] [Fact b.Prime] (hab : a ≠ b) {A : Subgroup G} {x : G} (hA : IsPGroup a A)
    (hx : ∃ k : ℕ, x ^ b ^ k = 1) (hn : ∀ z ∈ A, x * z * x⁻¹ ∈ A)
    (hc : ∀ z ∈ A, Commute (x ^ b) z) (hm : ∃ z ∈ A, ¬ Commute x z)
    (hmin : ∀ C < A, (∀ z ∈ C, x * z * x⁻¹ ∈ C) → ∀ z ∈ C, Commute x z) :
    IsSchmidtSubgroup (A ⊔ zpowers x) :=
  IsMinimalCoprimePair.isSchmidtSubgroup hab ⟨⟨hA, hx, hn, hc, hm⟩, hmin⟩

/--
**Finite groups with $\mathbb{P}$-subnormal Schmidt subgroups are soluble.** Every finite group in
which every Schmidt subgroup is $\mathbb{P}$-subnormal is soluble. This answers Kourovka Notebook
Problem 18.30 in the affirmative.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 18.30 (A. F.
Vasil'ev, T. I. Vasil'eva, V. N. Tyutyanov) (not read; unverified); resolution: V. N. Tyutyanov,
Probl. Fiz. Mat. Tekhn. 2015, no. 1 (22), 88-91 (Russian).
-/
theorem schmidtSubgroupsPSubnormalImpliesSoluble_holds :
    schmidtSubgroupsPSubnormalImpliesSoluble := by
  intro G _ _ hG
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_contra hns
  have hnorm : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → Group.IsSolvable N := by
    intro N hN hNt
    refine ih (Nat.card N) (hn ▸ lt_of_le_of_ne N.card_le_card_group
      fun h => hNt (N.eq_top_of_card_eq h)) N (fun H hH => ?_) rfl
    have h1 := (hG _ (isSchmidtSubgroup_map_subtype hH)).subgroupOf (N := N)
    rwa [show (H.map N.subtype).subgroupOf N = H from
      comap_map_eq_self_of_injective N.subtype_injective H] at h1
  have hperf : Group.IsPerfect G := by
    refine ⟨?_⟩
    by_contra h
    exact hns (Group.isSolvable_commutator_iff.mp (hnorm _ inferInstance h))
  -- the largest proper normal subgroup is soluble
  obtain ⟨R, hR⟩ := exists_maximal_of_wellFoundedGT
    (fun R : Subgroup G => R.Normal ∧ Group.IsSolvable R) ⟨⊥, inferInstance, inferInstance⟩
  obtain ⟨hRn, hRs⟩ := hR.prop
  have hRt : R ≠ ⊤ := by
    rintro rfl
    exact hns (Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
      fun g => ⟨⟨g, mem_top g⟩, rfl⟩)
  have hRmax : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ R := by
    intro N hN hNt
    have := hnorm N hN hNt
    have hsup : N ⊔ R ≠ ⊤ := fun h => hns <| by
      have : Group.IsSolvable (G ⧸ R) := by
        refine Group.isSolvable_of_surjective (f := (QuotientGroup.mk' R).comp N.subtype)
          fun q => ?_
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R q
        obtain ⟨m, hm, d, hd, rfl⟩ := mem_sup_of_normal_right.mp (h ▸ mem_top g)
        exact ⟨⟨m, hm⟩, by simpa using hd⟩
      exact Group.isSolvable_of_subgroup_quotient R
    exact le_sup_left.trans (hR.le_of_ge ⟨inferInstance, hnorm _ inferInstance hsup⟩ le_sup_right)
  have hquot : ¬ Group.IsSolvable (G ⧸ R) := fun h =>
    hns (Group.isSolvable_of_subgroup_quotient R)
  have hRi : R.index ≠ 0 := R.index_ne_zero_of_finite
  -- a Schmidt subgroup generated by a coprime pair lies in a subgroup of prime index
  have hchain : ∀ {a b : ℕ} [Fact a.Prime] [Fact b.Prime] {A : Subgroup G} {x : G}, a ≠ b →
      IsMinimalCoprimePair a b A x → IsPSubnormal (A ⊔ zpowers x) ∧
        ∃ M : Subgroup G, A ⊔ zpowers x ≤ M ∧ R ≤ M ∧ M.index.Prime := by
    intro a b _ _ A x hab h
    have h1 := hG _ (h.isSchmidtSubgroup hab)
    obtain ⟨M, hSM, hM⟩ := exists_prime_index_of_isPSubnormal h1 (h.sup_ne_top hns)
    exact ⟨h1, M, hSM, le_of_index_prime hM, hM⟩
  -- the prime index is the largest prime divisor `p` of the index of `R`
  obtain ⟨p, hp, hpR, hpmax, hpmem⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ R.index ∧
      (∀ q : ℕ, q.Prime → q ∣ R.index → q ≤ p) ∧
      ∀ {a b : ℕ} [Fact a.Prime] [Fact b.Prime] {A : Subgroup G} {x : G}, a ≠ b →
        IsMinimalCoprimePair a b A x → ∀ s ∈ A ⊔ zpowers x, ∀ k : ℕ, s ^ p ^ k = 1 → s ∈ R := by
    obtain ⟨q, hq, hqR⟩ := Nat.exists_prime_and_dvd (mt index_eq_one.mp hRt)
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨c, hc, hcq, P, y, hP⟩ := exists_coprimePair (G := G ⧸ R) (p := q)
      (by rwa [← index_eq_card])
    have : Fact c.Prime := ⟨hc⟩
    obtain ⟨A, x, hAx, -⟩ := hP.exists_lift (QuotientGroup.mk'_surjective R) hcq.symm
    obtain ⟨-, M, -, hRM, hM⟩ := hchain hcq.symm hAx
    obtain ⟨h1, h2, -⟩ := prime_index_facts hRmax hRM hM
    refine ⟨M.index, hM, h1, h2, fun hab h s hs k hsk => ?_⟩
    obtain ⟨-, L, hSL, hRL, hL⟩ := hchain hab h
    obtain ⟨h3, h4, h5⟩ := prime_index_facts hRmax hRL hL
    rw [le_antisymm (h4 _ hM h1) (h2 _ hL h3)] at hsk
    exact h5 s (hSL hs) k hsk
  have hpf : Fact p.Prime := ⟨hp⟩
  -- `R` is not central
  have hRc : ⁅R, (⊤ : Subgroup G)⁆ ≠ ⊥ := by
    intro hRc
    obtain ⟨c, hc, hcp, P, y, hP⟩ := exists_coprimePair (G := G) (p := p)
      (hpR.trans (index_dvd_card R))
    have : Fact c.Prime := ⟨hc⟩
    obtain ⟨A, x, hAx, -⟩ :=
      hP.exists_lift (π := MonoidHom.id G) Function.surjective_id hcp.symm
    obtain ⟨z, hz, hxz⟩ := hAx.not_comm
    obtain ⟨k, hk⟩ := hAx.isPGroup ⟨z, hz⟩
    have hzR := hpmem hcp.symm hAx z (le_sup_left (b := zpowers x) hz) k
      (congrArg Subtype.val hk)
    exact hxz (commutatorElement_eq_one_iff_commute.mp
      (mem_bot.mp (hRc.le (commutator_mem_commutator hzR (mem_top x))))).symm
  obtain ⟨s, U, hUn, W, hs, hsec, hpairs⟩ := exists_section_and_pairs hRmax hRc
  -- the smallest prime divisor `r` of the index of `R` differs from the largest one
  obtain ⟨r, hrdef⟩ : ∃ r, r = R.index.minFac := ⟨_, rfl⟩
  have hr : r.Prime := hrdef ▸ Nat.minFac_prime (mt index_eq_one.mp hRt)
  have hrR : r ∣ R.index := hrdef ▸ Nat.minFac_dvd _
  have hrmin : ∀ q : ℕ, q.Prime → q ∣ R.index → r ≤ q := fun q hq hqR =>
    hrdef ▸ Nat.minFac_le_of_dvd hq.two_le hqR
  have hrf : Fact r.Prime := ⟨hr⟩
  have hrp : r ≠ p := by
    rintro rfl
    refine hquot ?_
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd hRi fun {q} hq hqR =>
      le_antisymm (hpmax q hq hqR) (hrmin q hq hqR)
    have := (IsPGroup.of_card ((index_eq_card R).symm.trans h1)).isNilpotent
    infer_instance
  have hrltp : r < p := lt_of_le_of_ne (hrmin p hp hpR) hrp
  have hp2 : p ≠ 2 := by have := hr.two_le; omega
  -- so the section has characteristic `p`
  have hsp : s = p := by
    by_contra hsp
    obtain ⟨A, x, hAx, hxR⟩ := hpairs p hp hp2 (Ne.symm hsp) hpR
    have : Fact s.Prime := ⟨hs⟩
    obtain ⟨k, hk⟩ := hAx.pow_eq_one
    exact hxR (hpmem hsp hAx x (le_sup_right (a := A) (mem_zpowers x)) k hk)
  subst hsp
  -- an `r`-subgroup of `R` with a nontrivial coprime automorphism
  obtain ⟨U', hUn', W', hsec'⟩ : ∃ (U' : Subgroup G) (_ : U'.Normal) (W' : Subgroup (G ⧸ U')),
      IsNoncentralSection r U' W' := by
    obtain ⟨b, hb, hbr, P, y, hP⟩ := exists_coprimePair (G := G ⧸ R) (p := r)
      (by rwa [← index_eq_card])
    have : Fact b.Prime := ⟨hb⟩
    obtain ⟨A, x, hAx, hxy⟩ := hP.exists_lift (QuotientGroup.mk'_surjective R) hbr.symm
    have hxR : x ∉ R := fun hxR => by
      have hx1 : QuotientGroup.mk' R x = 1 := (QuotientGroup.eq_one_iff x).mpr hxR
      rw [hx1, one_mul] at hxy
      obtain ⟨z, -, hyz⟩ := hP.not_comm
      obtain ⟨k, hk⟩ := hP.pow_eq_one
      obtain ⟨j, hj⟩ := hP.isPGroup ⟨y⁻¹, hxy⟩
      have hj' : y⁻¹ ^ r ^ j = 1 := congrArg Subtype.val hj
      rw [inv_pow, inv_eq_one] at hj'
      have hy : y = 1 := mem_bot.mp (mem_of_pow_mem_of_coprime
        (((Nat.coprime_primes hb hr).mpr hbr).pow k j) (mem_bot.mpr hk) (mem_bot.mpr hj'))
      exact hyz (hy ▸ Commute.one_left z)
    have hbp : s ≠ b := by
      rintro rfl
      obtain ⟨k, hk⟩ := hAx.pow_eq_one
      exact hxR (hpmem hbr.symm hAx x (le_sup_right (a := A) (mem_zpowers x)) k hk)
    exact hAx.exists_noncentralSection hbr.symm
      (hAx.le_and_pow_mem hRmax hbr.symm hrp.symm hbp (hchain hbr.symm hAx).1 hsec).1
  -- a third prime divisor `b`
  obtain ⟨b, hb, hbR, hbp, hbr⟩ : ∃ b : ℕ, b.Prime ∧ b ∣ R.index ∧ b ≠ s ∧ b ≠ r := by
    by_contra! hall
    refine hquot ?_
    obtain ⟨i, m, hm, him⟩ := Nat.exists_eq_pow_mul_and_not_dvd hRi s hp.ne_one
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hm (dvd_zero s)
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd hm0 fun {q} hq hqm =>
      hall q hq (him ▸ hqm.mul_left _) fun h => hm (h ▸ hqm)
    have := Fintype.ofFinite (G ⧸ R)
    refine BurnsidePaqb.burnside_paqb s r i m.primeFactorsList.length hp hr ?_
    rw [← Nat.card_eq_fintype_card, ← index_eq_card, him, ← h1]
  have : Fact b.Prime := ⟨hb⟩
  have hrb : r < b := lt_of_le_of_ne (hrmin b hb hbR) hbr.symm
  obtain ⟨A, x, hAx, hxR⟩ := hpairs b hb (by have := hr.two_le; omega) hbp hbR
  have h1 := (hAx.le_and_pow_mem hRmax hbp.symm hrp hbr.symm (hchain hbp.symm hAx).1 hsec').2
  obtain ⟨k, hk⟩ := hAx.pow_eq_one
  refine hxR (mem_of_pow_mem_of_coprime (Nat.Coprime.pow_right k ?_) h1
    (by rw [hk]; exact one_mem _))
  refine ((hb.coprime_iff_not_dvd).mpr fun h => ?_).symm
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) h
  omega

end Main

end MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted
