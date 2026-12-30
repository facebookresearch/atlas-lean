/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable
public import MathlibExt.GroupTheory.SigmaSubnormal
import Mathlib.Data.FunLike.Fintype
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Frattini
import MathlibExt.GroupTheory.MinimalNormal
import MathlibExt.GroupTheory.SchurZassenhaus

/-!
# Subgroups covering Frattini and avoiding complemented chief factors (Kourovka Problem 19.38)

`coverAvoidTripleIntersectionCore_holds` is the theorem of Kamornikov and Shemetkova that settles
Problem 19.38 of the Kourovka Notebook in the affirmative: in a finite soluble group, a subgroup
with the two properties below intersects some two of its conjugates in its normal core.

A chief factor `A / B` consists of normal subgroups `B < A` with no normal subgroup strictly
between (`KourovkaNotebookShared.IsChiefFactor`). It is Frattini (`IsFrattiniChiefFactor`) when
every maximal subgroup containing `B` contains `A`, and complemented (`IsComplementedChiefFactor`)
when `M A = G` and `M ∩ A = B` for some subgroup `M`. The subgroup `H` must cover every Frattini
chief factor, `A ≤ H B`, and avoid every complemented one, `H ∩ A ≤ B`. The normal core is
Mathlib's `Subgroup.normalCore`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 19.38 (S. F. Kamornikov) (not read; unverified). UnsolvedMath
record UM-00701586 (`KOU-19.38`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoverAvoidIntersectionCoreKourovka19Problem38Wanted

open MathlibExt.GroupTheory.KourovkaNotebookShared
open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted
  (IsMinimalNormal)

/-- **Frattini chief factor.** For subgroups $A$ and $B$ of a group $G$, $A/B$ is a Frattini chief
factor of $G$ when $A/B$ is a chief factor of $G$ and $A$ is contained in every maximal subgroup
of $G$ that contains $B$; equivalently, $A/B \le \Phi(G/B)$, where $\Phi$ denotes the Frattini
subgroup. -/
def IsFrattiniChiefFactor {G : Type*} [Group G] (A B : Subgroup G) : Prop :=
  IsChiefFactor A B ∧ ∀ M : Subgroup G, IsCoatom M → B ≤ M → A ≤ M

/-- **Complemented chief factor.** For subgroups $A$ and $B$ of a group $G$, $A/B$ is a
complemented chief factor of $G$ when $A/B$ is a chief factor of $G$ and some subgroup $M$ of $G$
satisfies $\langle M, A \rangle = G$ and $M \cap A = B$ (as $A$ is normal, the first condition
says $MA = G$). -/
def IsComplementedChiefFactor {G : Type*} [Group G] (A B : Subgroup G) : Prop :=
  IsChiefFactor A B ∧ ∃ M : Subgroup G, M ⊔ A = ⊤ ∧ M ⊓ A = B

/-- **Kourovka Problem 19.38.** The proposition that, in every finite soluble group $G$, some two
conjugates of $H$ cut $H$ down to its normal core $H_G = \bigcap_{g \in G} gHg^{-1}$, that is,
$H \cap xHx^{-1} \cap yHy^{-1} = H_G$ for some $x, y \in G$, whenever $H$ is a subgroup of $G$ such
that $A \le \langle H, B \rangle$ for each Frattini chief factor $A/B$ of $G$ ($H$ covers $A/B$; as
$B$ is normal, $\langle H, B \rangle = HB$) and $H \cap A \le B$ for each complemented chief factor
$A/B$ of $G$ ($H$ avoids $A/B$). -/
def coverAvoidTripleIntersectionCore : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ∀ H : Subgroup G,
    (∀ A B : Subgroup G, IsFrattiniChiefFactor A B → A ≤ H ⊔ B) →
    (∀ A B : Subgroup G, IsComplementedChiefFactor A B → H ⊓ A ≤ B) →
    ∃ x y : G, H ⊓ H.map (MulAut.conj x).toMonoidHom ⊓ H.map (MulAut.conj y).toMonoidHom =
      H.normalCore

/-! ### Nilpotent groups of automorphisms of a finite reduced ring -/

/-- In a finite nilpotent group, a subgroup `K` that does not contain `N` meets `N` inside a proper
subgroup of `N` that is normalized by `N`. -/
private theorem exists_lt_of_not_le {Γ : Type*} [Group Γ] [Finite Γ] [Group.IsNilpotent Γ]
    {K N : Subgroup Γ} (h : ¬ N ≤ K) :
    ∃ M < N, (∀ g ∈ N, g ∈ K → g ∈ M) ∧ ∀ t ∈ N, ∀ g ∈ M, t⁻¹ * g * t ∈ M := by
  obtain ⟨C, hC, hle⟩ := (eq_top_or_exists_le_coatom (K.subgroupOf N)).resolve_left
    fun h' => h (Subgroup.subgroupOf_eq_top.1 h')
  have hCn : C.Normal := Subgroup.NormalizerCondition.normal_of_coatom C
    Group.normalizerCondition_of_isNilpotent hC
  refine ⟨C.map N.subtype, lt_of_le_of_ne (Subgroup.map_subtype_le C) fun h' => hC.1 ?_,
    fun g hg hgK => ⟨⟨g, hg⟩, hle hgK, rfl⟩, ?_⟩
  · rw [← Subgroup.map_subtype_inj, h', ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · rintro t ht _ ⟨g, hg, rfl⟩
    exact ⟨⟨t, ht⟩⁻¹ * g * ⟨t, ht⟩, by simpa using hCn.conj_mem g hg ⟨t, ht⟩⁻¹, rfl⟩

section Ring

open scoped Pointwise

variable {Γ R : Type*} [Group Γ] [CommRing R] [MulSemiringAction Γ R]

private theorem smul_isMaximal (g : Γ) {m : Ideal R} (hm : m.IsMaximal) : (g • m).IsMaximal := by
  rw [Ideal.pointwise_smul_def]
  exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv Γ R g)

/-- Elements prescribed modulo each maximal ideal of a finite ring can be glued. -/
private theorem exists_sub_mem_of_isMaximal [Finite R] (F : Ideal R → R) :
    ∃ r : R, ∀ m : Ideal R, m.IsMaximal → r - F m ∈ m := by
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun m : {m : Ideal R // m.IsMaximal} => m.1)
    (fun I J hIJ => by
      have _ := I.2
      have _ := J.2
      exact Ideal.isCoprime_of_isMaximal fun h => hIJ (Subtype.ext h)) (fun m => F m.1)
  exact ⟨r, fun m hm => hr ⟨m, hm⟩⟩

variable (Γ) in
/-- For a maximal ideal `m` of a finite ring `R`, some `ρ : R` has the following property: a group
element that preserves `m` and fixes `ρ` modulo `m` fixes all of `R` modulo `m`. -/
private theorem exists_regular_mod [Finite R] {m : Ideal R} (hm : m.IsMaximal) :
    ∃ ρ : R, ∀ g : Γ, g • m = m → g • ρ - ρ ∈ m → ∀ x : R, g • x - x ∈ m := by
  -- lift a generator of the unit group of the residue field
  let _ := Ideal.Quotient.field m
  have _ : Finite (R ⧸ m) := Quotient.finite _
  have _ : Finite (R ⧸ m)ˣ := inferInstance
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (R ⧸ m)ˣ)
  obtain ⟨ρ, hρ⟩ := Ideal.Quotient.mk_surjective (I := m) (u : R ⧸ m)
  refine ⟨ρ, fun g hg H x => ?_⟩
  have hgm {y : R} (hy : y ∈ m) : g • y ∈ m := by
    have := Ideal.smul_mem_pointwise_smul g y m hy
    rwa [hg] at this
  by_cases hx : x ∈ m
  · exact m.sub_mem (hgm hx) hx
  have hx0 : Ideal.Quotient.mk m x ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (hu (Units.mk0 _ hx0))
  have h1 : ρ ^ k - x ∈ m := Ideal.Quotient.eq.1 (by
    rw [map_pow, hρ]; simpa using congrArg Units.val hk)
  have h2 := hgm h1
  have h3 : (g • ρ) ^ k - ρ ^ k ∈ m := m.mem_of_dvd (sub_dvd_pow_sub_pow _ _ k) H
  rw [smul_sub, smul_pow'] at h2
  have : g • x - x = ((g • ρ) ^ k - ρ ^ k) - ((g • ρ) ^ k - g • x) + (ρ ^ k - x) := by ring
  rw [this]
  exact m.add_mem (m.sub_mem h3 h2) h1

/-- Let `N` be a subgroup of a nilpotent group `Γ` acting on a finite commutative ring `R`, where
the orders of the elements of `Γ` are invertible modulo every maximal ideal, and let `m` be a
maximal ideal. Some `ρ : R` has the following property: an element of `N` that fixes `ρ` modulo
every ideal of the `N`-orbit of `m` fixes all of `R` modulo these ideals. -/
private theorem exists_regular_on_orbit [Finite Γ] [Finite R] [Group.IsNilpotent Γ]
    (hcop : ∀ (g : Γ) (m : Ideal R), m.IsMaximal → (orderOf g : R) ∉ m)
    {m : Ideal R} (hm : m.IsMaximal) (N : Subgroup Γ) :
    ∃ ρ : R, ∀ h ∈ N, (∀ g ∈ N, h • ρ - ρ ∈ g • m) → ∀ g ∈ N, ∀ x : R, h • x - x ∈ g • m := by
  classical
  induction N using WellFoundedLT.induction with
  | _ N ih =>
  by_cases hfix : N ≤ MulAction.stabilizer Γ m
  · obtain ⟨ρ, hρ⟩ := exists_regular_mod Γ hm
    refine ⟨ρ, fun h hh H g hg => ?_⟩
    rw [MulAction.mem_stabilizer_iff.1 (hfix hg)]
    exact hρ h (hfix hh) (by simpa using H 1 N.one_mem)
  -- the stabilizer of `m` in `N` lies in a proper normal subgroup `M` of `N`
  obtain ⟨M, hMN, hstab, hnorm⟩ := exists_lt_of_not_le hfix
  obtain ⟨ρ₀, hρ₀⟩ := ih M hMN
  -- `r t` represents the coset `t M`, and `ε` vanishes exactly on `M`
  let r : Γ → Γ := fun t => Quotient.out (t : Γ ⧸ M)
  let ε : Γ → R := fun t => if t ∈ M then 0 else 1
  have hr (t : Γ) : t⁻¹ * r t ∈ M := QuotientGroup.eq.1 (QuotientGroup.out_eq' (t : Γ ⧸ M)).symm
  have hreq {s t : Γ} (h : s⁻¹ * t ∈ M) : r s = r t := congrArg Quotient.out (QuotientGroup.eq.2 h)
  have hεeq {s t : Γ} (h : s⁻¹ * t ∈ M) : ε s = ε t := by
    have : s ∈ M ↔ t ∈ M :=
      ⟨fun hs => by simpa using M.mul_mem hs h, fun ht => by
        simpa using M.mul_mem ht (M.inv_mem h)⟩
    simp only [ε, this]
  have hεsm (h t : Γ) : h • ε t = ε t := by simp only [ε]; split_ifs <;> simp
  have hrN {t : Γ} (ht : t ∈ N) : r t ∈ N := by simpa using N.mul_mem ht (hMN.le (hr t))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : R, ∀ t ∈ N, ρ - (r t • ρ₀ + ε t) ∈ t • m := by
    obtain ⟨ρ, hρ⟩ := exists_sub_mem_of_isMaximal fun I =>
      if h : ∃ t ∈ N, t • m = I then r h.choose • ρ₀ + ε h.choose else 0
    refine ⟨ρ, fun t ht => ?_⟩
    have h1 := hρ (t • m) (smul_isMaximal t hm)
    have hex : ∃ s ∈ N, s • m = t • m := ⟨t, ht, rfl⟩
    have h2 : hex.choose⁻¹ * t ∈ M := by
      refine hstab _ (N.mul_mem (N.inv_mem hex.choose_spec.1) ht) ?_
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact hex.choose_spec.2.symm
    simp only [dite_eq_left hex, hreq h2, hεeq h2] at h1
    exact h1
  refine ⟨ρ, fun h hh H => ?_⟩
  -- compare `h • ρ` and `ρ` modulo the ideals `(r s * g) • m`
  have key {s t : Γ} (hs : s ∈ N) (ht : t⁻¹ * (h⁻¹ * s) ∈ M) (g : Γ) (hg : g ∈ M) :
      ((r s)⁻¹ * h * r t) • ρ₀ + ε t - (ρ₀ + ε s) ∈ g • m := by
    have hsg : s⁻¹ * (r s * g) ∈ M := by rw [← mul_assoc]; exact M.mul_mem (hr s) hg
    have htg : t⁻¹ * (h⁻¹ * (r s * g)) ∈ M := by
      have : t⁻¹ * (h⁻¹ * (r s * g)) = t⁻¹ * (h⁻¹ * s) * (s⁻¹ * (r s * g)) := by group
      rw [this]; exact M.mul_mem ht hsg
    have hsN : r s * g ∈ N := N.mul_mem (hrN hs) (hMN.le hg)
    have h1 := Ideal.smul_mem_pointwise_smul h _ _ (hρ _ (N.mul_mem (N.inv_mem hh) hsN))
    have h2 := hρ _ hsN
    rw [← hreq hsg, ← hεeq hsg] at h2
    rw [← hreq htg, ← hεeq htg, ← mul_smul, mul_inv_cancel_left, smul_sub, smul_add, hεsm] at h1
    have h3 := Ideal.smul_mem_pointwise_smul (r s)⁻¹ _ _
      (Ideal.add_mem _ (Ideal.sub_mem _ (H _ hsN) h1) h2)
    have h4 : h • ρ - ρ - (h • ρ - (h • r t • ρ₀ + ε t)) + (ρ - (r s • ρ₀ + ε s)) =
      (h • r t • ρ₀ + ε t) - (r s • ρ₀ + ε s) := by ring
    rw [h4, smul_sub, smul_add, smul_add, hεsm, hεsm] at h3
    simpa only [← mul_smul, inv_mul_cancel, one_smul, inv_mul_cancel_left, mul_assoc] using h3
  -- otherwise some `n ∈ M` satisfies `n • ρ₀ = ρ₀ + 1` modulo `m`, so that `orderOf n ∈ m`
  have hhM : h ∈ M := by
    by_contra hhM
    let n := (r h)⁻¹ * h * r 1
    have hn : n ∈ M := M.mul_mem (by simpa using M.inv_mem (hr h)) (by simpa using hr 1)
    have h1 (g : Γ) (hg : g ∈ M) : n • ρ₀ - (ρ₀ + 1) ∈ g • m := by
      simpa [ε, hhM] using key hh (t := 1) (by simp) g hg
    have h2 (k : ℕ) : ∀ g ∈ M, n ^ k • ρ₀ - (ρ₀ + k) ∈ g • m := by
      induction k with
      | zero => intro g _; simp
      | succ k ihk =>
        intro g hg
        have h3 := Ideal.smul_mem_pointwise_smul n _ _
          (ihk (n⁻¹ * g) (M.mul_mem (M.inv_mem hn) hg))
        have e : n • (k : R) = k := map_natCast (MulSemiringAction.toRingHom Γ R n) k
        rw [← mul_smul, mul_inv_cancel_left, smul_sub, smul_add, ← mul_smul, ← pow_succ', e] at h3
        have : n ^ (k + 1) • ρ₀ - (ρ₀ + ((k + 1 : ℕ) : R)) =
          n ^ (k + 1) • ρ₀ - (n • ρ₀ + k) + (n • ρ₀ - (ρ₀ + 1)) := by push_cast; ring
        rw [this]
        exact Ideal.add_mem _ h3 (h1 g hg)
    have h3 := h2 (orderOf n) 1 M.one_mem
    rw [pow_orderOf_eq_one, one_smul, one_smul] at h3
    exact hcop n m hm (by simpa using h3)
  intro t ht x
  have h1 := hρ₀ _ (hnorm _ (hrN ht) _ hhM) (fun g hg => by
      rw [← add_sub_add_right_eq_sub _ _ (ε t)]
      exact key ht (by simpa [mul_assoc] using hnorm t ht _ (M.inv_mem hhM)) g hg)
    ((r t)⁻¹ * t) (by simpa using M.inv_mem (hr t)) ((r t)⁻¹ • x)
  have h2 := Ideal.smul_mem_pointwise_smul (r t) _ _ h1
  rw [smul_sub, ← mul_smul, ← mul_smul, ← mul_smul] at h2
  simpa [mul_assoc] using h2

/-- Let a nilpotent group `Γ` act on a finite reduced commutative ring `R`, where the orders of the
elements of `Γ` are invertible modulo every maximal ideal. Then some element of `R` is fixed only by
the elements of `Γ` that act trivially. -/
private theorem exists_regular [Finite Γ] [Finite R] [IsReduced R] [Group.IsNilpotent Γ]
    (hcop : ∀ (g : Γ) (m : Ideal R), m.IsMaximal → (orderOf g : R) ∉ m) :
    ∃ ρ : R, ∀ g : Γ, g • ρ = ρ → ∀ x : R, g • x = x := by
  have h1 : ∀ m : Ideal R, m.IsMaximal → ∃ ρ : R, ∀ h : Γ, (∀ g : Γ, h • ρ - ρ ∈ g • m) →
      ∀ g : Γ, ∀ x : R, h • x - x ∈ g • m := fun m hm => by
    simpa using exists_regular_on_orbit hcop hm ⊤
  choose! f hf using h1
  -- `rep I` represents the orbit of `I`
  let rep : Ideal R → Ideal R := fun I =>
    (Quotient.mk'' I : MulAction.orbitRel.Quotient Γ (Ideal R)).out
  have hrep (I : Ideal R) : ∃ t : Γ, t • I = rep I :=
    Quotient.exact' (Quotient.out_eq' (Quotient.mk'' I : MulAction.orbitRel.Quotient Γ (Ideal R)))
  have hrepeq (t : Γ) (I : Ideal R) : rep (t • I) = rep I :=
    congrArg Quotient.out (Quotient.sound' ⟨t, rfl⟩)
  obtain ⟨ρ, hρ⟩ := exists_sub_mem_of_isMaximal fun I => f (rep I)
  refine ⟨ρ, fun g hg x => ?_⟩
  have key (I : Ideal R) (hI : I.IsMaximal) : g • x - x ∈ I := by
    obtain ⟨t, ht⟩ := hrep I
    have hI' : (rep I).IsMaximal := ht ▸ smul_isMaximal t hI
    have h2 := hf (rep I) hI' g (fun s => ?_) t⁻¹ x
    · rwa [← ht, inv_smul_smul] at h2
    · have h3 (s : Γ) : ρ - f (rep I) ∈ s • rep I := by
        have h4 := hρ (s • rep I) (smul_isMaximal s hI')
        rwa [hrepeq, ← ht, hrepeq, ht] at h4
      have h5 := Ideal.smul_mem_pointwise_smul g _ _ (h3 (g⁻¹ * s))
      rw [← mul_smul, mul_inv_cancel_left, smul_sub, hg] at h5
      have : g • f (rep I) - f (rep I) = (ρ - f (rep I)) - (ρ - g • f (rep I)) := by ring
      rw [this]
      exact Ideal.sub_mem _ (h3 s) h5
  have hnil : IsNilpotent (g • x - x) := nilpotent_iff_mem_prime.2 fun J hJ =>
    key J (IsArtinianRing.isMaximal_of_isPrime J)
  exact sub_eq_zero.1 hnil.eq_zero

end Ring

/-! ### Two vectors with trivial common stabilizer -/

section Vectors

/-- A finite nilpotent group has an abelian normal subgroup that contains its centralizer. -/
private theorem exists_self_centralizing {S : Type*} [Group S] [Finite S] [Group.IsNilpotent S] :
    ∃ A : Subgroup S, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∀ s, (∀ a ∈ A, a * s = s * a) → s ∈ A := by
  obtain ⟨A, hA⟩ := Set.Finite.exists_maximal
    (s := {A : Subgroup S | A.Normal ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a}) (Set.toFinite _)
    ⟨⊥, inferInstance, by simp⟩
  have hAn := hA.prop.1
  refine ⟨A, hAn, hA.prop.2, fun s₀ hs₀ => ?_⟩
  by_contra hs₀A
  -- some `s` outside `A` centralizes `A` and is central modulo `A`
  have hne : (Subgroup.centralizer (A : Set S)).map (QuotientGroup.mk' A) ≠ ⊥ := fun h =>
    hs₀A ((QuotientGroup.eq_one_iff s₀).1 (Subgroup.mem_bot.1
      (h ▸ ⟨s₀, Subgroup.mem_centralizer_iff.2 hs₀, rfl⟩)))
  have _ := (Subgroup.normal_centralizer (H := A)).map _ (QuotientGroup.mk'_surjective A)
  obtain ⟨⟨_, ⟨s, hsA, rfl⟩, hsc⟩, hs1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  replace hsA := Subgroup.mem_centralizer_iff.1 hsA
  have hconj (t : S) : s * t * s⁻¹ * t⁻¹ ∈ A := by
    rw [← QuotientGroup.eq_one_iff]
    have := Subgroup.mem_center_iff.1 hsc (QuotientGroup.mk' A t)
    simp only [QuotientGroup.mk'_apply] at this
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← this]
    group
  -- so `A` and `s` generate an abelian normal subgroup
  have hs : s ∈ Subgroup.closure (insert s (A : Set S)) :=
    Subgroup.subset_closure (Set.mem_insert s _)
  have hAB {a : S} (ha : a ∈ A) : a ∈ Subgroup.closure (insert s (A : Set S)) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem s ha)
  have hB : Subgroup.closure (insert s (A : Set S)) ≤ A := by
    refine hA.le_of_ge ⟨⟨fun x hx t => ?_⟩, fun a ha b hb => ?_⟩ fun a ha => hAB ha
    · induction hx using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · have h1 : t * x * t⁻¹ = (x * t * x⁻¹ * t⁻¹)⁻¹ * x := by group
          rw [h1]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hAB (hconj t))) hs
        · exact hAB (hAn.conj_mem x hx t)
      | one => simp
      | mul x y _ _ hx hy => simpa [mul_assoc] using Subgroup.mul_mem _ hx hy
      | inv x _ hx => simpa [mul_assoc] using Subgroup.inv_mem _ hx
    · have _ := Subgroup.isMulCommutative_closure (k := insert s (A : Set S)) (by
        rintro x (rfl | hx) y (rfl | hy) _
        · rfl
        · exact (hsA y hy).symm
        · exact hsA x hx
        · exact hA.prop.2 x hx y hy)
      exact setLike_mul_comm ha hb
  exact hs1 (Subtype.ext ((QuotientGroup.eq_one_iff s).2 (hB hs)))

/-- In a ring of prime characteristic `p`, a power of the Frobenius map that fixes generators of a
commutative subring fixes the whole subring. -/
private theorem pow_eq_self_of_mem_closure {E : Type*} [Ring E] {p : ℕ} [Fact p.Prime] [CharP E p]
    {k : ℕ} {s : Set E}
    (hs : ∀ x ∈ Subring.closure s, ∀ y ∈ Subring.closure s, x * y = y * x)
    (h : ∀ x ∈ s, x ^ p ^ k = x) : ∀ x ∈ Subring.closure s, x ^ p ^ k = x := by
  have hp : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : p.Prime).ne_zero
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact zero_pow hp
  | one => exact one_pow _
  | add x y hx hy ihx ihy => rw [add_pow_char_pow_of_commute p k (hs x hx y hy), ihx, ihy]
  | neg x _ ihx =>
    have h1 := add_pow_char_pow_of_commute p k (Commute.neg_right (Commute.refl x))
    rw [add_neg_cancel, zero_pow hp, ihx] at h1
    exact (neg_eq_of_add_eq_zero_right h1.symm).symm
  | mul x y hx hy ihx ihy => rw [Commute.mul_pow (hs x hx y hy), ihx, ihy]

/-- A commutative ring `R` of endomorphisms of a finite abelian group in which every `x` satisfies
`x ^ (n + 2) = x` has a vector that no nonzero element of `R` annihilates. -/
private theorem exists_separating_vector {V : Type*} [AddCommGroup V] [Finite V]
    (R : Subring (AddMonoid.End V)) (hcomm : ∀ x ∈ R, ∀ y ∈ R, x * y = y * x) (n : ℕ)
    (hn : ∀ x ∈ R, x ^ (n + 2) = x) : ∃ u : V, ∀ x ∈ R, x u = 0 → x = 0 := by
  have _ : Finite (AddMonoid.End V) := DFunLike.finite _
  have hmul (x y : AddMonoid.End V) (v : V) : (x * y) v = x (y v) := rfl
  obtain ⟨u, hu⟩ := Finite.exists_min
    (fun v : V => Set.ncard {x : AddMonoid.End V | x ∈ R ∧ x v = 0})
  refine ⟨u, fun x hx hxu => ?_⟩
  by_contra hx0
  -- the idempotent generated by `x`
  let e := x ^ (n + 1)
  have heR : e ∈ R := R.pow_mem hx _
  have hex : e * x = x := by rw [← pow_succ]; exact hn x hx
  have hee : e * e = e := by
    have : e * e = x ^ n * x ^ (n + 2) := by rw [← pow_add, ← pow_add]; congr 1; ring
    rw [this, hn x hx, ← pow_succ]
  have heu : e u = 0 := by
    have : e = x ^ n * x := pow_succ x n
    rw [this, hmul, hxu, map_zero]
  have he0 : e ≠ 0 := fun h => hx0 (by rw [← hex, h, zero_mul])
  obtain ⟨w, hw⟩ : ∃ w, e w ≠ 0 := by
    by_contra! h
    exact he0 (AddMonoidHom.ext h)
  have hew : e (e w) = e w := by rw [← hmul, hee]
  refine absurd (hu (u + e w)) (not_le.2 (Set.ncard_lt_ncard ?_ (Set.toFinite _)))
  refine ⟨fun y hy => ⟨hy.1, ?_⟩, fun h => hw ?_⟩
  · have h1 : e (y (u + e w)) = 0 := by rw [hy.2, map_zero]
    rw [← hmul, hcomm e heR y hy.1, hmul, map_add, heu, zero_add, hew] at h1
    have := hy.2
    rwa [map_add, h1, add_zero] at this
  · have := (h ⟨heR, heu⟩).2
    rwa [map_add, heu, zero_add, hew] at this

/-- A finite nilpotent group `S` acting faithfully on a finite elementary abelian `p`-group `V`,
where `p` does not divide the order of `S`, has two vectors with trivial common stabilizer. -/
private theorem exists_two_vectors {S V : Type*} [Group S] [Finite S] [Group.IsNilpotent S]
    [AddCommGroup V] [Finite V] (φ : S →* AddMonoid.End V) (hφ : Function.Injective φ) {p : ℕ}
    (hp : p.Prime) (hV : ∀ v : V, p • v = 0) (hcop : (Nat.card S).Coprime p) :
    ∃ u v : V, ∀ s : S, φ s u = u → φ s v = v → s = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Finite (AddMonoid.End V) := DFunLike.finite _
  have hmul (x y : AddMonoid.End V) (v : V) : (x * y) v = x (y v) := rfl
  have hsub (x y : AddMonoid.End V) (v : V) : (x - y) v = x v - y v := rfl
  have hinv (s : S) : φ s * φ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hinv' (s : S) : φ s⁻¹ * φ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rcases subsingleton_or_nontrivial V with hV' | hV'
  · exact ⟨0, 0, fun s _ _ => hφ (AddMonoidHom.ext fun v => Subsingleton.elim _ _)⟩
  have _ : Nontrivial (AddMonoid.End V) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨0, 1, fun h => hv (DFunLike.congr_fun h v).symm⟩
  have _ : CharP (AddMonoid.End V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    ext v; simpa using hV v)
  -- the ring generated by a self-centralizing abelian normal subgroup
  obtain ⟨A, hAn, hAc, hAA⟩ := exists_self_centralizing (S := S)
  let R : Subring (AddMonoid.End V) := Subring.closure (φ '' A)
  have hAR {a : S} (ha : a ∈ A) : φ a ∈ R := Subring.subset_closure ⟨a, ha, rfl⟩
  have _ : IsMulCommutative R := Subring.isMulCommutative_closure (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
    exact (by rw [← map_mul, hAc a ha b hb, map_mul] : φ a * φ b = φ b * φ a))
  have hcomm : ∀ x ∈ R, ∀ y ∈ R, x * y = y * x := fun x hx y hy => setLike_mul_comm hx hy
  let _ : CommRing R :=
    { (inferInstance : Ring R) with
      mul_comm := fun x y => Subtype.ext (hcomm x x.2 y y.2) }
  -- `S` acts on `R` by conjugation
  have hconj_mul (s : S) (x y : AddMonoid.End V) :
      φ s * (x * y) * φ s⁻¹ = (φ s * x * φ s⁻¹) * (φ s * y * φ s⁻¹) := by
    simp only [mul_assoc]
    rw [← mul_assoc (φ s⁻¹) (φ s), hinv', one_mul]
  have hconj (s : S) : ∀ x ∈ R, φ s * x * φ s⁻¹ ∈ R := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← map_mul, ← map_mul]
      exact hAR (hAn.conj_mem a ha s)
    | zero => simp
    | one => rw [mul_one, hinv]; exact R.one_mem
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact R.add_mem hx hy
    | neg x _ hx => rw [mul_neg, neg_mul]; exact R.neg_mem hx
    | mul x y _ _ hx hy => rw [hconj_mul]; exact R.mul_mem hx hy
  let _ : MulSemiringAction S R :=
    { smul := fun s x => ⟨φ s * x * φ s⁻¹, hconj s x x.2⟩
      one_smul := fun x => Subtype.ext (by
        change φ 1 * (x : AddMonoid.End V) * φ 1⁻¹ = x
        simp)
      mul_smul := fun s t x => Subtype.ext (by
        change φ (s * t) * (x : AddMonoid.End V) * φ (s * t)⁻¹ =
          φ s * (φ t * (x : AddMonoid.End V) * φ t⁻¹) * φ s⁻¹
        simp [mul_assoc])
      smul_zero := fun s => Subtype.ext (by
        change φ s * (0 : AddMonoid.End V) * φ s⁻¹ = 0
        simp)
      smul_add := fun s x y => Subtype.ext (by
        change φ s * ((x : AddMonoid.End V) + y) * φ s⁻¹ =
          φ s * (x : AddMonoid.End V) * φ s⁻¹ + φ s * (y : AddMonoid.End V) * φ s⁻¹
        rw [mul_add, add_mul])
      smul_one := fun s => Subtype.ext (by
        change φ s * (1 : AddMonoid.End V) * φ s⁻¹ = 1
        rw [mul_one, hinv])
      smul_mul := fun s x y => Subtype.ext (hconj_mul s x y) }
  have hsmul (s : S) (x : R) : ((s • x : R) : AddMonoid.End V) = φ s * x * φ s⁻¹ := rfl
  -- a power of the Frobenius map is the identity of `R`, so `R` is reduced
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ R, x ^ (n + 2) = x := by
    let k := Nat.totient (Nat.card S)
    have hk : k ≠ 0 := (Nat.totient_pos.2 Nat.card_pos).ne'
    refine ⟨p ^ k - 2, ?_⟩
    rw [Nat.sub_add_cancel (hp.two_le.trans (Nat.le_self_pow hk p))]
    refine pow_eq_self_of_mem_closure hcomm ?_
    rintro _ ⟨a, -, rfl⟩
    rw [← map_pow]
    congr 1
    have h3 : p ^ k ≡ 1 [MOD orderOf a] :=
      (Nat.ModEq.pow_totient hcop.symm).of_dvd (orderOf_dvd_natCard a)
    simpa using (pow_eq_pow_iff_modEq (x := a)).2 h3
  have _ : IsReduced R := ⟨fun x hx => by
    refine ((hx.pow_succ n).isUnit_one_sub.mul_left_eq_zero).1 ?_
    rw [mul_sub, mul_one, ← pow_succ', sub_eq_zero]
    exact Subtype.ext (hn x x.2).symm⟩
  obtain ⟨ρ, hρ⟩ := exists_regular (Γ := S) (R := R) (fun g m hm hg => by
    have h1 : (orderOf g).Coprime p := hcop.coprime_dvd_left (orderOf_dvd_natCard g)
    obtain ⟨a, b, hab⟩ := h1.isCoprime
    have h2 : ((a * (orderOf g : ℤ) + b * (p : ℤ) : ℤ) : R) = 1 := by rw [hab, Int.cast_one]
    have h3 : ((p : ℕ) : R) = 0 := Subtype.ext (by
      rw [Subring.coe_natCast]; exact CharP.cast_eq_zero _ p)
    push_cast at h2
    rw [h3, mul_zero, add_zero] at h2
    exact (Ideal.ne_top_iff_one m).1 hm.ne_top (h2 ▸ m.mul_mem_left _ hg))
  obtain ⟨u, hu⟩ := exists_separating_vector R hcomm n hn
  -- an element fixing `u` and `ρ u` centralizes `ρ`, hence `A`, so it lies in `A`
  refine ⟨u, (ρ : AddMonoid.End V) u, fun s hsu hsv => ?_⟩
  have hsu' : φ s⁻¹ u = u := by
    conv_lhs => rw [← hsu]
    rw [← hmul, hinv']; rfl
  have h1 : s • ρ = ρ := by
    refine Subtype.ext (sub_eq_zero.1 (hu _ (R.sub_mem (s • ρ).2 ρ.2) ?_))
    rw [hsub, hsmul, hmul, hmul, hsu', hsv, sub_self]
  have h2 : s ∈ A := hAA s fun a ha => by
    have h3 := congrArg Subtype.val (hρ s h1 ⟨φ a, hAR ha⟩)
    rw [hsmul, ← map_mul, ← map_mul] at h3
    have h4 : s * a * s⁻¹ = a := hφ h3
    exact (mul_inv_eq_iff_eq_mul.1 h4).symm
  have h3 : φ s - 1 = 0 := hu _ (R.sub_mem (hAR h2) R.one_mem) (by
    rw [hsub, hsu]; exact sub_self u)
  exact hφ (by rw [map_one]; exact sub_eq_zero.1 h3)

end Vectors

/-! ### Quotients and the Frattini subgroup -/

section Quotient

private theorem isChiefFactor_comap {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) {A B : Subgroup Q} (h : IsChiefFactor A B) :
    IsChiefFactor (A.comap f) (B.comap f) := by
  obtain ⟨hA, hB, hlt, hN⟩ := h
  refine ⟨hA.comap f, hB.comap f, (Subgroup.comap_lt_comap_of_surjective hf).2 hlt,
    fun N hNn hBN hNA => ?_⟩
  have hNN : (N.map f).comap f = N :=
    Subgroup.comap_map_eq_self ((Subgroup.ker_le_comap f B).trans hBN)
  rcases hN (N.map f) (hNn.map f hf) (by
      rw [← Subgroup.map_comap_eq_self_of_surjective hf B]; exact Subgroup.map_mono hBN)
    (Subgroup.map_le_iff_le_comap.2 hNA) with h | h
  · left; rw [← hNN, h]
  · right; rw [← hNN, h]

private theorem isCoatom_map {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) {M : Subgroup G} (hM : IsCoatom M) (hker : f.ker ≤ M) :
    IsCoatom (M.map f) := by
  have hMM : (M.map f).comap f = M := Subgroup.comap_map_eq_self hker
  refine ⟨fun h => hM.1 (by rw [← hMM, h, Subgroup.comap_top]), fun K hK => ?_⟩
  have h1 := hM.2 (K.comap f) (by
    rw [← hMM]; exact (Subgroup.comap_lt_comap_of_surjective hf).2 hK)
  rw [← Subgroup.map_comap_eq_self_of_surjective hf K, h1, Subgroup.map_top_of_surjective f hf]

/-- Covering the Frattini chief factors passes to homomorphic images. -/
private theorem covers_map {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) {H : Subgroup G}
    (h : ∀ A B : Subgroup G, IsFrattiniChiefFactor A B → A ≤ H ⊔ B) :
    ∀ A B : Subgroup Q, IsFrattiniChiefFactor A B → A ≤ H.map f ⊔ B := by
  rintro A B ⟨hAB, hM⟩
  have h1 := h (A.comap f) (B.comap f) ⟨isChiefFactor_comap hf hAB, fun M hMc hBM => ?_⟩
  · have h2 := Subgroup.map_mono (f := f) h1
    rwa [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hf,
      Subgroup.map_comap_eq_self_of_surjective hf] at h2
  · have hker : f.ker ≤ M := (Subgroup.ker_le_comap f B).trans hBM
    rw [← Subgroup.comap_map_eq_self hker]
    refine Subgroup.comap_mono (hM _ (isCoatom_map hf hMc hker) ?_)
    rw [← Subgroup.map_comap_eq_self_of_surjective hf B]
    exact Subgroup.map_mono hBM

/-- Avoiding the complemented chief factors passes to homomorphic images. -/
private theorem avoids_map {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) {H : Subgroup G}
    (h : ∀ A B : Subgroup G, IsComplementedChiefFactor A B → H ⊓ A ≤ B) :
    ∀ A B : Subgroup Q, IsComplementedChiefFactor A B → H.map f ⊓ A ≤ B := by
  rintro A B ⟨hAB, M, hM1, hM2⟩
  have h1 := h (A.comap f) (B.comap f) ⟨isChiefFactor_comap hf hAB, M.comap f, ?_, ?_⟩
  · rintro _ ⟨⟨g, hg, rfl⟩, hgA⟩
    exact h1 ⟨hg, hgA⟩
  · rw [Subgroup.comap_sup_eq f M A hf, hM1, Subgroup.comap_top]
  · rw [← Subgroup.comap_inf, hM2]

/-- A subgroup covering the Frattini chief factors contains the Frattini subgroup. -/
private theorem frattini_le_of_covers {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (h : ∀ A B : Subgroup G, IsFrattiniChiefFactor A B → A ≤ H ⊔ B) : frattini G ≤ H := by
  obtain ⟨B, hB⟩ := Set.Finite.exists_maximal
    (s := {B : Subgroup G | B.Normal ∧ B ≤ frattini G ∧ B ≤ H}) (Set.toFinite _)
    ⟨⊥, inferInstance, bot_le, bot_le⟩
  by_cases hBF : B = frattini G
  · exact hBF ▸ hB.prop.2.2
  obtain ⟨A, hA⟩ := Set.Finite.exists_minimal
    (s := {A : Subgroup G | A.Normal ∧ B < A ∧ A ≤ frattini G}) (Set.toFinite _)
    ⟨frattini G, inferInstance, lt_of_le_of_ne hB.prop.2.1 hBF, le_rfl⟩
  have hAH := h A B ⟨⟨hA.prop.1, hB.prop.1, hA.prop.2.1, fun N hN hBN hNA => ?_⟩,
    fun M hM _ => hA.prop.2.2.trans (frattini_le_coatom hM)⟩
  · rw [sup_eq_left.2 hB.prop.2.2] at hAH
    exact absurd (hB.le_of_ge ⟨hA.prop.1, hA.prop.2.2, hAH⟩ hA.prop.2.1.le) hA.prop.2.1.not_ge
  · rcases eq_or_lt_of_le hBN with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm hNA (hA.le_of_le ⟨hN, h, hNA.trans hA.prop.2.2⟩ hNA))

end Quotient

/-! ### A minimal normal subgroup of a group with trivial Frattini subgroup -/

section MinimalNormal

variable {G : Type} [Group G]

private theorem exists_isMinimalNormal [Finite G] (K : Subgroup G) [hK : K.Normal] (hK0 : K ≠ ⊥) :
    ∃ N ≤ K, IsMinimalNormal N := by
  obtain ⟨N, hN⟩ := Set.Finite.exists_minimal
    (s := {N : Subgroup G | N ≤ K ∧ N.Normal ∧ N ≠ ⊥}) (Set.toFinite _) ⟨K, le_rfl, hK, hK0⟩
  refine ⟨N, hN.prop.1, hN.prop.2.1, hN.prop.2.2, fun L hL hLN => ?_⟩
  by_cases h : L = ⊥
  · exact Or.inl h
  · exact Or.inr (le_antisymm hLN (hN.le_of_le ⟨hLN.trans hN.prop.1, hL, h⟩ hLN))

private theorem comm_of_isMinimalNormal [Group.IsSolvable G] {N : Subgroup G}
    (hN : IsMinimalNormal N) : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
  have _ := hN.1
  have h1 : ⁅N, N⁆ = ⊥ :=
    (hN.2.2 _ inferInstance (Subgroup.commutator_le_left N N)).resolve_right
      (Group.IsSolvable.commutator_lt_of_ne_bot hN.2.1).ne
  rintro a ha b hb
  exact commutatorElement_eq_one_iff_mul_comm.1
    (Subgroup.mem_bot.1 (h1 ▸ Subgroup.commutator_mem_commutator ha hb))

private theorem exists_prime_pow_eq_one [Finite G] {N : Subgroup G}
    (hN : IsMinimalNormal N) (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    ∃ p : ℕ, p.Prime ∧ ∀ a ∈ N, a ^ p = 1 := by
  have hcard : Nat.card N ≠ 1 := fun h => hN.2.1 (Subgroup.card_eq_one.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hcard
  have _ : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_⟩
  let L : Subgroup G :=
    { carrier := {a | a ∈ N ∧ a ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow p⟩
      mul_mem' := fun {a b} ha hb => ⟨N.mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (hNc a ha.1 b hb.1), ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨N.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hL : L = N := by
    refine (hN.2.2 L ⟨fun a ha g => ⟨hN.1.conj_mem a ha.1 g, ?_⟩⟩ fun a ha => ha.1).resolve_left ?_
    · rw [conj_pow, ha.2, mul_one, mul_inv_cancel]
    · obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hpd
      intro h
      have h1 : (a : G) ∈ L := ⟨a.2, by
        rw [← SubmonoidClass.coe_pow, ← ha, pow_orderOf_eq_one]; rfl⟩
      rw [h, Subgroup.mem_bot] at h1
      have h2 : a = 1 := Subtype.ext h1
      rw [h2, orderOf_one] at ha
      exact hp.one_lt.ne ha
  intro a ha
  rw [← hL] at ha
  exact ha.2

private theorem normal_of_sup_eq_top {N M L : Subgroup G} [N.Normal] (hsup : N ⊔ M = ⊤)
    (h1 : ∀ n ∈ N, ∀ l ∈ L, n * l * n⁻¹ ∈ L) (h2 : ∀ m ∈ M, ∀ l ∈ L, m * l * m⁻¹ ∈ L) :
    L.Normal := ⟨fun l hl g => by
  obtain ⟨n, hn, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (hsup ▸ Subgroup.mem_top g)
  simpa [mul_assoc] using h1 n hn _ (h2 m hm l hl)⟩

/-- An abelian minimal normal subgroup is complemented when the Frattini subgroup is trivial. -/
private theorem exists_complement {N : Subgroup G} (hN : IsMinimalNormal N)
    (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hfr : frattini G = ⊥) :
    ∃ M : Subgroup G, N ⊔ M = ⊤ ∧ N ⊓ M = ⊥ := by
  have _ := hN.1
  obtain ⟨M, hM, hNM⟩ : ∃ M : Subgroup G, IsCoatom M ∧ ¬ N ≤ M := by
    by_contra! h
    refine hN.2.1 (le_bot_iff.1 (hfr ▸ ?_))
    exact le_iInf₂ fun M hM => h M hM
  have hsup : N ⊔ M = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_right fun h => hNM (h ▸ le_sup_left))
  refine ⟨M, hsup, (hN.2.2 (N ⊓ M) (normal_of_sup_eq_top hsup ?_ ?_) inf_le_left).resolve_right
    fun h => hNM (h ▸ inf_le_right)⟩
  · intro n hn l hl
    rw [hNc n hn l hl.1, mul_inv_cancel_right]; exact hl
  · intro m hm l hl
    exact ⟨hN.1.conj_mem l hl.1 m, M.mul_mem (M.mul_mem hm hl.2) (M.inv_mem hm)⟩

/-- If the Frattini subgroup of `G` is trivial, then the preimage of the Frattini subgroup of
`G ⧸ N` acts on an abelian minimal normal subgroup `N` with kernel inside `N`. -/
private theorem centralizer_inf_le [Finite G] {N : Subgroup G} [N.Normal]
    (hN : IsMinimalNormal N) (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hfr : frattini G = ⊥) :
    Subgroup.centralizer (N : Set G) ⊓ (frattini (G ⧸ N)).comap (QuotientGroup.mk' N) ≤ N := by
  obtain ⟨M, hsup, hNM⟩ := exists_complement hN hNc hfr
  set K := (frattini (G ⧸ N)).comap (QuotientGroup.mk' N) with hK
  have hKn : K.Normal := inferInstance
  have hmk {n : G} (hn : n ∈ N) : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).2 hn
  have hdec (g : G) : ∃ n ∈ N, ∃ m ∈ M, n * m = g :=
    Subgroup.mem_sup_of_normal_left.1 (hsup ▸ Subgroup.mem_top g)
  set L := Subgroup.centralizer (N : Set G) ⊓ K ⊓ M with hL
  have hLn : L.Normal := by
    refine normal_of_sup_eq_top hsup ?_ ?_
    · intro n hn l hl
      rw [(Subgroup.mem_centralizer_iff.1 hl.1.1 n hn), mul_inv_cancel_right]; exact hl
    · intro m hm l hl
      exact ⟨⟨(Subgroup.normal_centralizer).conj_mem l hl.1.1 m, hKn.conj_mem l hl.1.2 m⟩,
        M.mul_mem (M.mul_mem hm hl.2) (M.inv_mem hm)⟩
  -- `L` lies in every maximal subgroup `U`: otherwise `U ⊓ M` maps onto `G ⧸ N`, so `M ≤ U`
  have hLbot : L = ⊥ := by
    refine le_bot_iff.1 (hfr ▸ le_iInf₂ fun U (hU : IsCoatom U) => ?_)
    by_contra hLU
    have hsup' : L ⊔ U = ⊤ := hU.2 _ (lt_of_le_of_ne le_sup_right fun h => hLU (h ▸ le_sup_left))
    have h1 : (U ⊓ M).map (QuotientGroup.mk' N) = ⊤ := by
      refine frattini_nongenerating (eq_top_iff.2 fun q _ => ?_)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      obtain ⟨n, hn, m, hm, rfl⟩ := hdec g
      obtain ⟨l, hl, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (hsup' ▸ Subgroup.mem_top m)
      have huM : u ∈ M := by simpa using M.mul_mem (M.inv_mem hl.2) hm
      rw [map_mul, map_mul, hmk hn, one_mul]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hl.1.2)
        (Subgroup.mem_sup_left ⟨u, ⟨hu, huM⟩, rfl⟩)
    refine hLU (le_trans inf_le_right fun m hm => ?_ : L ≤ U)
    obtain ⟨u, hu, hum⟩ : QuotientGroup.mk' N m ∈ (U ⊓ M).map (QuotientGroup.mk' N) :=
      h1 ▸ Subgroup.mem_top _
    have h2 : u⁻¹ * m ∈ N ⊓ M := ⟨QuotientGroup.eq.1 hum, M.mul_mem (M.inv_mem hu.2) hm⟩
    rw [hNM, Subgroup.mem_bot, inv_mul_eq_one] at h2
    exact h2 ▸ hu.1
  intro k hk
  obtain ⟨n, hn, m, hm, rfl⟩ := hdec k
  have hnK : n ∈ K := by rw [hK, Subgroup.mem_comap, hmk hn]; exact Subgroup.one_mem _
  have hnC : n ∈ Subgroup.centralizer (N : Set G) ⊓ K :=
    ⟨Subgroup.mem_centralizer_iff.2 fun a ha => hNc a ha n hn, hnK⟩
  have hmL : m ∈ L := ⟨by simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ hnC) hk, hm⟩
  rw [hLbot, Subgroup.mem_bot] at hmL
  rwa [hmL, mul_one]

/-- If the Frattini subgroup of `G` is trivial and `N` is a minimal normal subgroup of exponent `p`,
then `p` does not divide the order of the Frattini subgroup of `G ⧸ N`. -/
private theorem coprime_card_frattini [Finite G] {N : Subgroup G} [N.Normal]
    (hN : IsMinimalNormal N) (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hfr : frattini G = ⊥)
    {p : ℕ} (hp : p.Prime) (hNp : ∀ a ∈ N, a ^ p = 1) :
    (Nat.card (frattini (G ⧸ N))).Coprime p := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Group.IsNilpotent (frattini (G ⧸ N)) := frattini_nilpotent
  by_contra hcop
  have hdvd : p ∣ Nat.card (frattini (G ⧸ N)) := by
    rwa [Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not] at hcop
  -- the preimage `P'` of the Sylow `p`-subgroup is a normal `p`-subgroup, so it centralizes `N`
  obtain ⟨P⟩ : Nonempty (Sylow p (frattini (G ⧸ N))) := inferInstance
  have hP0 : (P : Subgroup (frattini (G ⧸ N))) ≠ ⊥ := P.ne_bot_of_dvd_card hdvd
  have hPn : (P : Subgroup (frattini (G ⧸ N))).Normal := by
    have := (Group.isNilpotent_of_finite_tfae (G := frattini (G ⧸ N))).out 1 4
    exact this.1 inferInstance p ⟨hp⟩ P
  have hPc : (P : Subgroup (frattini (G ⧸ N))).Characteristic := P.characteristic_of_normal hPn
  let P' : Subgroup G := ((P : Subgroup (frattini (G ⧸ N))).map (frattini (G ⧸ N)).subtype).comap
    (QuotientGroup.mk' N)
  have hP'n : P'.Normal := by
    have : ((P : Subgroup (frattini (G ⧸ N))).map (frattini (G ⧸ N)).subtype).Normal :=
      inferInstance
    exact this.comap _
  have hNP' : N ≤ P' := fun n hn => by
    rw [Subgroup.mem_comap, show QuotientGroup.mk' N n = 1 from (QuotientGroup.eq_one_iff n).2 hn]
    exact Subgroup.one_mem _
  have hP'p : IsPGroup p P' := by
    rintro ⟨g, a, ha, hag⟩
    obtain ⟨k, hk⟩ := P.isPGroup ⟨a, ha⟩
    refine ⟨k + 1, Subtype.ext ?_⟩
    have h1 : g ^ p ^ k ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      have h2 : a ^ p ^ k = 1 := congrArg Subtype.val hk
      have h3 : (g : G ⧸ N) = (a : G ⧸ N) := hag.symm
      rw [h3, ← SubmonoidClass.coe_pow, h2]; rfl
    change g ^ p ^ (k + 1) = 1
    rw [pow_succ, pow_mul]
    exact hNp _ h1
  have _ : Group.IsNilpotent P' := hP'p.isNilpotent
  have h1 : N ⊓ Subgroup.centralizer (P' : Set G) ≠ ⊥ := by
    have h2 : N.subgroupOf P' ≠ ⊥ := by
      rw [Ne, Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.2 hNP']; exact hN.2.1
    obtain ⟨⟨z, hz⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1
      (Group.IsNilpotent.inf_center_ne_bot_of_normal h2)
    refine fun h => hz1 (Subtype.ext (Subtype.ext ?_))
    refine (Subgroup.mem_bot.1 (h ▸ ⟨hz.1, ?_⟩) : (z : G) = 1)
    exact Subgroup.mem_centralizer_iff.2 fun a ha =>
      congrArg Subtype.val (Subgroup.mem_center_iff.1 hz.2 ⟨a, ha⟩)
  have h2 := (hN.2.2 _ inferInstance inf_le_left).resolve_left h1
  have h3 : P' ≤ N := by
    refine le_trans (le_inf ?_ ?_) (centralizer_inf_le hN hNc hfr)
    · exact Subgroup.le_centralizer_iff.1 (h2 ▸ inf_le_right)
    · exact Subgroup.comap_mono (Subgroup.map_subtype_le _)
  refine hP0 (le_bot_iff.1 fun a ha => ?_)
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N (a : G ⧸ N)
  have h4 : g ∈ N := h3 ⟨a, ha, hg.symm⟩
  rw [Subgroup.mem_bot]
  refine Subtype.ext ?_
  rw [← hg]
  exact (QuotientGroup.eq_one_iff g).2 h4

end MinimalNormal

/-! ### The theorem -/

section Main

/-- Let `N ≤ K` be normal subgroups of a finite soluble group with `|N|` prime to `|K : N|`, and let
`H` be a subgroup with `H ⊓ N = ⊥` and `K ≤ H ⊔ N`. Then every conjugate of `H` meets `K` inside a
conjugate of `H` by an element of `N`. -/
private theorem exists_conj_mem {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {N K H : Subgroup G} [hNn : N.Normal] [hKn : K.Normal] (hNK : N ≤ K)
    (hcop : (Nat.card N).Coprime (N.relIndex K)) (hHN : H ⊓ N = ⊥) (hKH : K ≤ H ⊔ N) (g : G) :
    ∃ n ∈ N, ∀ s ∈ K, g⁻¹ * s * g ∈ H → n⁻¹ * s * n ∈ H := by
  let T : G → Subgroup K := fun g => (H.comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf K
  have hT (g : G) (s : K) : s ∈ T g ↔ g⁻¹ * s * g ∈ H := by
    simp [T, Subgroup.mem_subgroupOf]
  have hcompl (g : G) : (N.subgroupOf K).IsComplement' (T g) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ (Set.eq_univ_of_forall fun s => ?_)
    · rw [Subgroup.disjoint_def]
      intro s hs hsT
      have h1 : g⁻¹ * s * g ∈ H ⊓ N :=
        ⟨(hT g s).1 hsT, by simpa using hNn.conj_mem _ (Subgroup.mem_subgroupOf.1 hs) g⁻¹⟩
      rw [hHN, Subgroup.mem_bot] at h1
      refine Subtype.ext ?_
      have h2 : (s : G) = g * (g⁻¹ * s * g) * g⁻¹ := by group
      rw [h2, h1]; simp
    · have h1 : g⁻¹ * s * g ∈ N ⊔ H := by
        rw [sup_comm]; exact hKH (by simpa using hKn.conj_mem _ s.2 g⁻¹)
      obtain ⟨n, hn, h, hh, hnh⟩ := Subgroup.mem_sup_of_normal_left.1 h1
      have hs : g * n * g⁻¹ * (g * h * g⁻¹) = s := by
        have : g * n * g⁻¹ * (g * h * g⁻¹) = g * (n * h) * g⁻¹ := by group
        rw [this, hnh]; group
      have h2 : g * n * g⁻¹ ∈ N := hNn.conj_mem n hn g
      have h3 : g * h * g⁻¹ ∈ K := by
        rw [← inv_mul_eq_iff_eq_mul.2 hs.symm]
        exact K.mul_mem (K.inv_mem (hNK h2)) s.2
      refine Set.mem_mul.2 ⟨⟨g * n * g⁻¹, hNK h2⟩, h2, ⟨g * h * g⁻¹, h3⟩, (hT g _).2 ?_,
        Subtype.ext hs⟩
      simpa [mul_assoc] using hh
  obtain ⟨n, hn, hnT⟩ := SchurZassenhausWanted.schur_zassenhaus_conjugate_complements
    (N.subgroupOf K) (by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv]; exact hcop)
    (T 1) (T g) (hcompl 1) (hcompl g)
  refine ⟨n, hn, fun s hs hsg => ?_⟩
  obtain ⟨t, ht, hts⟩ := hnT.symm ▸ (hT g ⟨s, hs⟩).2 hsg
  have h1 : (n : G) * t * (n : G)⁻¹ = s := congrArg Subtype.val hts
  have h2 := (hT 1 t).1 ht
  rw [← h1]
  simpa [mul_assoc] using h2

/-- Let `N` be a minimal normal subgroup of a finite soluble group `G` with trivial Frattini
subgroup, and `H` a subgroup that avoids `N` and covers the Frattini subgroup of `G ⧸ N`. If some
two conjugates of `H N / N` meet it inside this Frattini subgroup, then some two conjugates of `H`
meet `H` trivially. -/
private theorem exists_inter_eq_bot {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {N : Subgroup G} [hNn : N.Normal] (hN : IsMinimalNormal N) (hfr : frattini G = ⊥)
    {H : Subgroup G} (hHN : H ⊓ N = ⊥)
    (hKH : (frattini (G ⧸ N)).comap (QuotientGroup.mk' N) ≤ H ⊔ N) {x y : G}
    (hxy : ∀ g : G, QuotientGroup.mk' N g ∈ H.map (QuotientGroup.mk' N) →
      QuotientGroup.mk' N (x⁻¹ * g * x) ∈ H.map (QuotientGroup.mk' N) →
      QuotientGroup.mk' N (y⁻¹ * g * y) ∈ H.map (QuotientGroup.mk' N) →
      QuotientGroup.mk' N g ∈ frattini (G ⧸ N)) :
    ∃ x' y' : G, ∀ g ∈ H, x'⁻¹ * g * x' ∈ H → y'⁻¹ * g * y' ∈ H → g = 1 := by
  have hNc := comm_of_isMinimalNormal hN
  obtain ⟨p, hp, hNp⟩ := exists_prime_pow_eq_one hN hNc
  have hcopF := coprime_card_frattini hN hNc hfr hp hNp
  have hcent := centralizer_inf_le hN hNc hfr
  set π := QuotientGroup.mk' N with hπ
  set K := (frattini (G ⧸ N)).comap π with hK
  have hKn : K.Normal := inferInstance
  have hπN {n : G} (hn : n ∈ N) : π n = 1 := (QuotientGroup.eq_one_iff n).2 hn
  have hNK : N ≤ K := fun n hn => by
    rw [hK, Subgroup.mem_comap, hπN hn]; exact Subgroup.one_mem _
  have hcopN : (Nat.card N).Coprime (N.relIndex K) := by
    have _ : Fact p.Prime := ⟨hp⟩
    have h1 : IsPGroup p N := fun a => ⟨1, Subtype.ext (by simpa using hNp a a.2)⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 h1
    have h2 : N.relIndex K = Nat.card (frattini (G ⧸ N)) := by
      have h3 : N = (⊥ : Subgroup (G ⧸ N)).comap π := by
        rw [MonoidHom.comap_bot, hπ, QuotientGroup.ker_mk']
      conv_lhs => rw [h3]
      rw [Subgroup.relIndex_comap, Subgroup.relIndex_bot_left, hK,
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]
    rw [hk, h2]
    exact hcopF.symm.pow_left k
  -- `S` is a nilpotent `p'`-group that acts faithfully on `N` by conjugation
  let S : Subgroup G := H ⊓ K
  let ψ : S →* frattini (G ⧸ N) := (π.comp S.subtype).codRestrict _ fun s => s.2.2
  have hψ : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro s hs
    have h1 : π s = 1 := congrArg Subtype.val hs
    have h2 : (s : G) ∈ H ⊓ N := ⟨s.2.1, (QuotientGroup.eq_one_iff _).1 h1⟩
    rw [hHN, Subgroup.mem_bot] at h2
    exact Subgroup.mem_bot.2 (Subtype.ext h2)
  have _ : Group.IsNilpotent (frattini (G ⧸ N)) := frattini_nilpotent
  have _ : Group.IsNilpotent S := Subgroup.isNilpotent_of_ker_le_center ψ (by
    rw [(MonoidHom.ker_eq_bot_iff ψ).2 hψ]; exact bot_le)
  have hcopS : (Nat.card S).Coprime p :=
    hcopF.coprime_dvd_left (Subgroup.card_dvd_of_injective ψ hψ)
  let _ : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := fun a b => Subtype.ext (hNc a a.2 b b.2) }
  let φ : S →* AddMonoid.End (Additive N) :=
    { toFun := fun s => MonoidHom.toAdditive (MulAut.conjNormal (s : G) : MulAut N).toMonoidHom
      map_one' := by rw [Subgroup.coe_one, map_one]; rfl
      map_mul' := fun s t => by rw [Subgroup.coe_mul, map_mul]; rfl }
  have hφ1 (s : S) (a : N) : φ s (Additive.ofMul a) = Additive.ofMul a ↔ (s : G) * a = a * s := by
    rw [← mul_inv_eq_iff_eq_mul]
    exact ⟨fun h => congrArg (fun b : Additive N => ((Additive.toMul b : N) : G)) h,
      fun h => congrArg Additive.ofMul (Subtype.ext h)⟩
  have hφ : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro s hs
    have h1 (a : N) : (s : G) * a = a * s :=
      (hφ1 s a).1 (DFunLike.congr_fun (MonoidHom.mem_ker.1 hs) (Additive.ofMul a))
    have h2 : (s : G) ∈ H ⊓ N := ⟨s.2.1, hcent ⟨Subgroup.mem_centralizer_iff.2 fun a ha =>
      (h1 ⟨a, ha⟩).symm, s.2.2⟩⟩
    rw [hHN, Subgroup.mem_bot] at h2
    exact Subgroup.mem_bot.2 (Subtype.ext h2)
  obtain ⟨u, v, huv⟩ := exists_two_vectors φ hφ hp (fun a =>
    congrArg Additive.ofMul (Subtype.ext (by simpa using hNp _ (Additive.toMul a).2) :
      (Additive.toMul a : N) ^ p = 1)) hcopS
  -- modify a conjugating element by `N` so that its conjugate meets `S` in the centralizer of `w`
  have key (z : G) (w : N) :
      ∃ a ∈ N, ∀ g ∈ H, g ∈ K → (a * z)⁻¹ * g * (a * z) ∈ H → g * w = w * g := by
    obtain ⟨n, hn, h1⟩ := exists_conj_mem hNK hcopN hHN hKH z
    refine ⟨w * n⁻¹, N.mul_mem w.2 (N.inv_mem hn), fun g hg hgK hgz => ?_⟩
    have h2 := h1 ((w * n⁻¹)⁻¹ * g * (w * n⁻¹)) (by simpa using hKn.conj_mem g hgK (w * n⁻¹)⁻¹)
      (by simpa [mul_assoc] using hgz)
    have h3 : (w : G)⁻¹ * g * w ∈ H := by simpa [mul_assoc] using h2
    have h4 : g⁻¹ * ((w : G)⁻¹ * g * w) ∈ H ⊓ N := by
      refine ⟨H.mul_mem (H.inv_mem hg) h3, ?_⟩
      have : g⁻¹ * ((w : G)⁻¹ * g * w) = (g⁻¹ * (w : G)⁻¹ * g) * w := by group
      rw [this]
      exact N.mul_mem (by simpa using hNn.conj_mem _ (N.inv_mem w.2) g⁻¹) w.2
    rw [hHN, Subgroup.mem_bot, inv_mul_eq_one] at h4
    symm
    conv_lhs => rw [h4]
    group
  obtain ⟨a, ha, ha'⟩ := key x (Additive.toMul u)
  obtain ⟨b, hb, hb'⟩ := key y (Additive.toMul v)
  refine ⟨a * x, b * y, fun g hg hgx hgy => ?_⟩
  have hgK : g ∈ K := by
    refine hxy g ⟨g, hg, rfl⟩ ⟨_, hgx, ?_⟩ ⟨_, hgy, ?_⟩
    · simp [hπN ha]
    · simp [hπN hb]
  have h1 := huv ⟨g, hg, hgK⟩ ((hφ1 _ (Additive.toMul u)).2 (ha' g hg hgK hgx))
    ((hφ1 _ (Additive.toMul v)).2 (hb' g hg hgK hgy))
  exact congrArg Subtype.val h1

/-- A subgroup covering the Frattini chief factors and avoiding the complemented ones meets some two
of its conjugates inside the Frattini subgroup. -/
private theorem exists_inter_le_frattini (n : ℕ) :
    ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G = n → ∀ H : Subgroup G,
    (∀ A B : Subgroup G, IsFrattiniChiefFactor A B → A ≤ H ⊔ B) →
    (∀ A B : Subgroup G, IsComplementedChiefFactor A B → H ⊓ A ≤ B) →
    ∃ x y : G, ∀ g ∈ H, x⁻¹ * g * x ∈ H → y⁻¹ * g * y ∈ H → g ∈ frattini G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro G _ _ _ rfl H hcov hav
  have quot (N : Subgroup G) [N.Normal] (hN0 : N ≠ ⊥) : ∃ x y : G, ∀ g : G,
      QuotientGroup.mk' N g ∈ H.map (QuotientGroup.mk' N) →
      QuotientGroup.mk' N (x⁻¹ * g * x) ∈ H.map (QuotientGroup.mk' N) →
      QuotientGroup.mk' N (y⁻¹ * g * y) ∈ H.map (QuotientGroup.mk' N) →
      QuotientGroup.mk' N g ∈ frattini (G ⧸ N) := by
    have hlt : Nat.card (G ⧸ N) < Nat.card G := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.2 hN0)
    obtain ⟨x, y, h⟩ := ih _ hlt (G ⧸ N) rfl (H.map (QuotientGroup.mk' N))
      (covers_map (QuotientGroup.mk'_surjective N) hcov)
      (avoids_map (QuotientGroup.mk'_surjective N) hav)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨x, y, fun g h1 h2 h3 => h _ h1 (by simpa using h2) (by simpa using h3)⟩
  by_cases hfr : frattini G = ⊥
  · rcases subsingleton_or_nontrivial G with _ | _
    · exact ⟨1, 1, fun g _ _ _ => by rw [Subsingleton.elim g 1]; exact Subgroup.one_mem _⟩
    obtain ⟨N, -, hN⟩ := exists_isMinimalNormal (⊤ : Subgroup G) top_ne_bot
    have _ := hN.1
    obtain ⟨x, y, hxy⟩ := quot N hN.2.1
    obtain ⟨M, hM1, hM2⟩ := exists_complement hN (comm_of_isMinimalNormal hN) hfr
    have hHN : H ⊓ N = ⊥ := le_bot_iff.1 (hav N ⊥
      ⟨⟨hN.1, inferInstance, bot_lt_iff_ne_bot.2 hN.2.1, fun L hL _ hLN => hN.2.2 L hL hLN⟩, M,
        by rw [sup_comm, hM1], by rw [inf_comm, hM2]⟩)
    have hKH : (frattini (G ⧸ N)).comap (QuotientGroup.mk' N) ≤ H ⊔ N := by
      have h1 := Subgroup.comap_mono (f := QuotientGroup.mk' N)
        (frattini_le_of_covers (covers_map (QuotientGroup.mk'_surjective N) hcov))
      rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at h1
    obtain ⟨x, y, h⟩ := exists_inter_eq_bot hN hfr hHN hKH hxy
    exact ⟨x, y, fun g hg h1 h2 => by rw [h g hg h1 h2]; exact Subgroup.one_mem _⟩
  · obtain ⟨N, hNle, hN⟩ := exists_isMinimalNormal (frattini G) hfr
    have _ := hN.1
    obtain ⟨x, y, hxy⟩ := quot N hN.2.1
    refine ⟨x, y, fun g hg h1 h2 => ?_⟩
    have h3 := hxy g ⟨g, hg, rfl⟩ ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩
    refine Subgroup.mem_iInf.2 fun M => Subgroup.mem_iInf.2 fun hM => ?_
    have hker : (QuotientGroup.mk' N).ker ≤ M := by
      rw [QuotientGroup.ker_mk']; exact hNle.trans (frattini_le_coatom hM)
    rw [← Subgroup.comap_map_eq_self hker]
    exact frattini_le_coatom (isCoatom_map (QuotientGroup.mk'_surjective N) hM hker) h3

end Main

/-- **Kamornikov–Shemetkova theorem (Kourovka Problem 19.38).** Let $G$ be a finite soluble group
and $H$ a subgroup of $G$ such that $A \le \langle H, B \rangle$ for each Frattini chief factor
$A/B$ of $G$ ($H$ covers $A/B$; as $B$ is normal, $\langle H, B \rangle = HB$) and $H \cap A \le B$
for each complemented chief factor $A/B$ of $G$ ($H$ avoids $A/B$). Then some two conjugates of $H$
cut $H$ down to its normal core $H_G = \bigcap_{g \in G} gHg^{-1}$: there are $x, y \in G$ such that
$H \cap xHx^{-1} \cap yHy^{-1} = H_G$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 19.38 (S. F. Kamornikov), recorded there as answered in the
affirmative (not read; unverified); resolution: S. F. Kamornikov and O. L. Shemetkova, On a question
concerning the intersection of Φ-isolators of finite soluble groups, J. Algebra 641 (2024), 1-8,
doi:10.1016/j.jalgebra.2023.11.029.
-/
theorem coverAvoidTripleIntersectionCore_holds : coverAvoidTripleIntersectionCore := by
  intro G _ _ hG H hcov hav
  obtain ⟨x, y, h⟩ := exists_inter_le_frattini _ G rfl H hcov hav
  have hmem (z g : G) : g ∈ H.map (MulAut.conj z).toMonoidHom ↔ z⁻¹ * g * z ∈ H := by
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  refine ⟨x, y, le_antisymm ?_ fun g hg => ?_⟩
  · rintro g ⟨⟨hg, hgx⟩, hgy⟩
    exact Subgroup.normal_le_normalCore.2 (frattini_le_of_covers hcov)
      (h g hg ((hmem x g).1 hgx) ((hmem y g).1 hgy))
  · have hcore (z : G) : z⁻¹ * g * z ∈ H := H.normalCore_le (by
      simpa using H.normalCore_normal.conj_mem g hg z⁻¹)
    exact ⟨⟨H.normalCore_le hg, (hmem x g).2 (hcore x)⟩, (hmem y g).2 (hcore y)⟩

end MathlibExt.GroupTheory.CoverAvoidIntersectionCoreKourovka19Problem38Wanted
