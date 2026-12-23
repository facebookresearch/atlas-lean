/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A locality criterion for hereditary formations

Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 11.91 (V. N. Semenchuk) (not read; unverified).

Can one recognise locality of a hereditary formation of finite soluble groups from the groups
minimal outside it? Skiba proved that it suffices for every finite soluble group minimal in
this sense to be either simple or a Shmidt group.
-/

module

public import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Group

@[expose] public section

namespace MathlibExt.GroupTheory.HereditaryFormationShmidtLocalKourovka11Problem91Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 11.91 (V. N.
Semenchuk) (not read; unverified). UnsolvedMath record UM-00700783 (`KOU-11.91`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Here `GroupClass` assigns a proposition to each group in `Type`. In the minimality test,
we compare a group with its proper subgroups, not with its proper quotients. The conclusion
`IsSaturated` uses the Frattini subgroup. For a nonempty formation of finite soluble groups,
this is the locality criterion of Gaschütz and Lubeseder. The definitions allow the empty
class, which is saturated but not local. It is excluded by the hypothesis: the trivial group
would be a minimal non-member, yet it is neither simple nor a Shmidt group.
-/

/-- **Classes of groups.** A class of groups is a property of groups: for each group $G$ it gives
a proposition, read as "$G$ belongs to the class". No closure under isomorphism is required. -/
abbrev GroupClass : Type 1 := ∀ (G : Type) [Group G], Prop

/-- **Hereditary formations of finite soluble groups.** A class $\mathfrak F$ of groups is a
hereditary formation of finite soluble groups if every group in $\mathfrak F$ is finite and
soluble; $\mathfrak F$ is closed under isomorphisms, under taking subgroups and under taking
quotients by normal subgroups; and for every finite group $G$ with normal subgroups $M$ and $N$
such that $G/M$ and $G/N$ lie in $\mathfrak F$, also $G/(M \cap N)$ lies in $\mathfrak F$. -/
structure IsHereditarySolubleFormation (F : GroupClass) : Prop where
  finite_solvable : ∀ (G : Type) [Group G], F G → Finite G ∧ Group.IsSolvable G
  of_mulEquiv : ∀ (G H : Type) [Group G] [Group H], (G ≃* H) → F G → F H
  subgroup : ∀ (G : Type) [Group G] (H : Subgroup G), F G → F H
  quotient : ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], F G → F (G ⧸ N)
  subdirect : ∀ (G : Type) [Group G] [Finite G] (M N : Subgroup G) [M.Normal] [N.Normal],
    F (G ⧸ M) → F (G ⧸ N) → F (G ⧸ (M ⊓ N))

/-- **Saturated classes of groups.** A class $\mathfrak F$ of groups is saturated if every finite
soluble group $G$ such that $G/\Phi(G)$ lies in $\mathfrak F$, where $\Phi(G)$ is the Frattini
subgroup of $G$, itself lies in $\mathfrak F$.

By the Gaschütz–Lubeseder theorem, a nonempty formation of finite soluble groups is saturated if
and only if it is local. -/
def IsSaturated (F : GroupClass) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → F (G ⧸ frattini G) → F G

/-- **Minimal non-members of a class of groups.** Let $\mathfrak F$ be a class of groups. A group
$G$ is a minimal non-$\mathfrak F$-group if $G$ does not lie in $\mathfrak F$ but every proper
subgroup of $G$ lies in $\mathfrak F$. -/
def IsMinimalNon (F : GroupClass) (G : Type) [Group G] : Prop :=
  ¬ F G ∧ ∀ H : Subgroup G, H ≠ ⊤ → F H

/-- **Shmidt groups.** A group $G$ is a Shmidt group if it is finite and not nilpotent, but every
proper subgroup of $G$ is nilpotent. -/
def IsShmidtGroup (G : Type) [Group G] : Prop :=
  Finite G ∧ ¬ Group.IsNilpotent G ∧ ∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H

/-- **Locality question for hereditary formations.** Suppose $\mathfrak F$ is a hereditary
formation of finite soluble groups. Among the finite soluble groups not in $\mathfrak F$, look
at those minimal under subgroup inclusion. If only simple groups and Shmidt groups occur on
this list, must $\mathfrak F$ be local?

The proposition uses the equivalent saturation condition: for each finite soluble $G$, it is
enough to test membership of $G/\Phi(G)$ to conclude membership of $G$, where $\Phi(G)$ denotes
the Frattini subgroup. The hypothesis implies that the trivial group belongs to $\mathfrak F$,
so the nonemptiness condition in the Gaschütz–Lubeseder theorem is satisfied.

Source: Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 11.91 (V. N. Semenchuk) (not read; unverified). -/
def hereditaryFormationLocalOfShmidt : Prop :=
  ∀ F : GroupClass, IsHereditarySolubleFormation F →
    (∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ¬ IsSimpleGroup G → IsMinimalNon F G →
      IsShmidtGroup G) →
    IsSaturated F

open Subgroup Function
open Group (IsNilpotent isNilpotent_of_finite_tfae)

private abbrev Cycle (n : ℕ) := Multiplicative (ZMod n)

private def PrimaryNormals (p : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (A : Subgroup G) [A.Normal], IsNilpotent A → IsPGroup p A

private def CriticalCondition (F : GroupClass) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ¬ IsSimpleGroup G → IsMinimalNon F G →
    IsShmidtGroup G

-- The two ingredients needed to lift membership across a normal p-subgroup are membership
-- of C_p and of these regular wreath products, one for each other prime dividing the order.
private def Wreaths (F : GroupClass) (p : ℕ) (G : Type) [Group G] : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ p → q ∣ Nat.card G → F (Cycle p ≀ᵣ Cycle q)

section

variable {F : GroupClass} {G H : Type} [Group G] [Group H] {p q : ℕ}

private theorem mem_image (hf : IsHereditarySolubleFormation F) (hg : F G)
    (f : G →* H) (h : Surjective f) : F H :=
  hf.of_mulEquiv _ _ (QuotientGroup.quotientKerEquivOfSurjective f h) (hf.quotient G f.ker hg)

private theorem mem_emb (hf : IsHereditarySolubleFormation F) (hh : F H)
    (f : G →* H) (h : Injective f) : F G :=
  hf.of_mulEquiv _ _ (MonoidHom.ofInjective h).symm (hf.subgroup H f.range hh)

private theorem mem_factor (hf : IsHereditarySolubleFormation F) (f : G →* H)
    (h : Surjective f) (N : Subgroup G) [N.Normal] (hn : N ≤ f.ker) (hg : F (G ⧸ N)) : F H := by
  apply mem_image hf hg (QuotientGroup.lift N f hn)
  intro y
  obtain ⟨x, rfl⟩ := h y
  exact ⟨x, rfl⟩

private theorem mem_of_disjoint [Finite G] (hf : IsHereditarySolubleFormation F)
    (M N : Subgroup G) [M.Normal] [N.Normal] (hm : F (G ⧸ M)) (hn : F (G ⧸ N))
    (hd : Disjoint M N) : F G := by
  apply mem_factor hf (MonoidHom.id G) (fun x => ⟨x, rfl⟩) (M ⊓ N) _ (hf.subdirect G M N hm hn)
  rw [disjoint_iff.mp hd]
  exact bot_le

private theorem quotient_smaller [Finite G] (N : Subgroup G) [N.Normal] (h : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  have : Nontrivial N := (nontrivial_iff_ne_bot N).mpr h
  rw [← N.index_eq_card, ← N.index_mul_card]
  exact lt_mul_of_one_lt_right (by rw [N.index_eq_card]; exact Nat.card_pos)
    Finite.one_lt_card

private theorem cycle_card (n : ℕ) [NeZero n] : Nat.card (Cycle n) = n := by
  simp [Cycle, Nat.card_eq_fintype_card]

private theorem primary_of_sylow [Finite G]
    (h : ∀ r : ℕ, ∀ [Fact r.Prime], r ≠ p → ∀ (R : Subgroup G) [R.Normal],
      IsPGroup r R → R = ⊥) : PrimaryNormals p G := by
  intro A ha hn
  refine IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
  intro r hr hd
  by_contra hne
  have : Fact r.Prime := ⟨hr⟩
  let R : Sylow r A := default
  have ht := (isNilpotent_of_finite_tfae (G := A)).out 1 4
  rw [ht] at hn
  have hrn : (R : Subgroup A).Normal := hn r inferInstance R
  have hchar := R.characteristic_of_normal hrn
  have hnorm : ((R : Subgroup A).map A.subtype).Normal := by infer_instance
  have hh := h r hne _ (R.isPGroup.map A.subtype)
  exact R.ne_bot_of_dvd_card hd (map_subtype_inj.mp (by rwa [Subgroup.map_bot]))

private theorem disjoint_primary [Finite G] [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hne : q ≠ p) {P Q : Subgroup G} (hP : IsPGroup p P) (hQ : IsPGroup q Q) : Disjoint P Q := by
  apply disjoint_of_coprime_natCard
  obtain ⟨i, hi⟩ := hP.exists_card_eq
  obtain ⟨j, hj⟩ := hQ.exists_card_eq
  rw [hi, hj]
  exact ((Nat.coprime_primes hp.out hq.out).mpr (Ne.symm hne)).pow _ _

private theorem no_other_normal [Finite G] [Fact p.Prime] (hf : IsHereditarySolubleFormation F)
    (hG : ¬ F G) (hq : ∀ (M : Subgroup G) [M.Normal], M ≠ ⊥ → F (G ⧸ M))
    (N : Subgroup G) [N.Normal] (hn : IsPGroup p N) (hx : F (G ⧸ N)) : PrimaryNormals p G := by
  apply primary_of_sylow
  intro r hr hne R _ hR
  by_contra hr₀
  exact hG (mem_of_disjoint hf N R hx (hq R hr₀) (disjoint_primary hne hn hR))

-- A nontrivial normal r-subgroup of the quotient would lift to a normal r-subgroup:
-- in its preimage a Sylow r-subgroup supplements N, so its normalizer supplements N too.
private theorem quotient_primary [Finite G] [Fact p.Prime] (h : PrimaryNormals p G)
    (N : Subgroup G) [N.Normal] (hn : N ≤ frattini G) : PrimaryNormals p (G ⧸ N) := by
  apply primary_of_sylow
  intro r hr hne R _ hR
  let f := QuotientGroup.mk' N
  let A := R.comap f
  let g : A →* R := (f.domRestrict A).codRestrict R (fun a => a.2)
  have hg : Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact ⟨⟨z, hx⟩, rfl⟩
  let S : Sylow r A := default
  let T : Subgroup G := S.map A.subtype
  have hs : S.map g = ⊤ := by
    change ((S.mapSurjective hg : Sylow r R) : Subgroup R) = ⊤
    exact (S.mapSurjective hg).maximal_isPGroup.eq_of_ge
      (hR.to_subgroup ⊤) le_top |>.symm
  have he : T.map f = R := by
    change (Subgroup.map A.subtype S).map f = R
    rw [Subgroup.map_map, show f.comp A.subtype = R.subtype.comp g from rfl,
      ← Subgroup.map_map, hs, Subgroup.map_top, range_subtype]
  have ha : A = T ⊔ N := by
    have hh := comap_map_eq f T
    rwa [he, show f.ker = N from QuotientGroup.ker_mk' N] at hh
  have ht : T.Normal := by
    apply normalizer_eq_top_iff.mp
    apply frattini_nongenerating
    have hx : normalizer (T : Set G) ⊔ A = ⊤ := S.normalizer_sup_eq_top
    rw [ha, ← sup_assoc, sup_eq_left.mpr le_normalizer] at hx
    exact top_unique (hx.ge.trans (sup_le_sup_left hn _))
  have ht' : IsPGroup r T := S.isPGroup.map A.subtype
  have ht₀ := disjoint_primary hne (h T ht'.isNilpotent) ht'
  rw [disjoint_self] at ht₀
  exact he.symm.trans (by rw [ht₀, Subgroup.map_bot])

-- If all normal nilpotent subgroups are p-groups, the p-core contains its centralizer.
private theorem self_centralizing [Finite G] [Group.IsSolvable G] [Fact p.Prime]
    (h : PrimaryNormals p G) :
    ∃ P : Subgroup G, P.Normal ∧ IsPGroup p P ∧ centralizer (P : Set G) ≤ P := by
  let S : Set (Subgroup G) := {P | P.Normal ∧ IsPGroup p P}
  let P := sSup S
  have hn : P.Normal := sSup_normal _ fun _ hP => hP.1
  have hp : IsPGroup p P := Sylow.sSup_of_normal S (fun _ hP => hP.2) fun _ hP => hP.1
  suffices ∀ K : Subgroup G, K.Normal → K ≤ centralizer (P : Set G) → K ≤ P from
    ⟨P, hn, hp, this _ inferInstance le_rfl⟩
  intro K
  induction K using WellFoundedLT.induction with
  | ind K ih =>
    intro hK hle
    by_cases hbot : K = ⊥
    · exact hbot.le.trans bot_le
    have hd := ih ⁅K, K⁆ (Group.IsSolvable.commutator_lt_of_ne_bot hbot)
      (commutator_normal K K) (K.commutator_le_self.trans hle)
    have hk : IsNilpotent K := by
      apply (Subgroup.isNilpotent_iff_lowerCentralSeries K).mpr
      refine ⟨2, ?_⟩
      change ⁅⁅K, K⁆, K⁆ = ⊥
      rw [commutator_comm, commutator_eq_bot_iff_le_centralizer]
      exact hle.trans (centralizer_le hd)
    exact le_sSup (s := S) ⟨hK, h K hk⟩

private theorem prime_mem [Finite G] [Fact p.Prime]
    (hf : IsHereditarySolubleFormation F) (hg : F G) (hd : p ∣ Nat.card G) : F (Cycle p) := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  exact hf.of_mulEquiv _ _ (mulEquivOfPrimeCardEq ((Nat.card_zpowers x).trans hx) (cycle_card p))
    (hf.subgroup _ _ hg)

-- Subdirect closure in separation form: images in F must detect every element outside
-- the kernel of the desired quotient. A minimal kernel gives a finite intersection at once.
private theorem separate [Finite G] (hf : IsHereditarySolubleFormation F)
    (f : G →* H) (hs : Surjective f) (h₀ : ∃ A : Type, ∃ _ : Group A, F A)
    (sep : ∀ x, f x ≠ 1 → ∃ A : Type, ∃ _ : Group A, F A ∧ ∃ g : G →* A, g x ≠ 1) : F H := by
  classical
  let good (N : Subgroup G) := ∃ _ : N.Normal, F (G ⧸ N)
  have ex : ∃ M, good M := by
    obtain ⟨A, _, ha⟩ := h₀
    let g : G →* A := 1
    exact ⟨g.ker, inferInstance, hf.of_mulEquiv _ _ (QuotientGroup.quotientKerEquivRange g).symm
      (hf.subgroup _ g.range ha)⟩
  obtain ⟨M, ⟨hm, hM⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Subgroup G))
    {M | good M} ex
  apply mem_factor hf f hs M _ hM
  intro x hxm
  by_contra hx
  obtain ⟨A, _, ha, g, hg⟩ := sep x hx
  have hq := hf.of_mulEquiv _ _ (QuotientGroup.quotientKerEquivRange g).symm
    (hf.subgroup _ g.range ha)
  exact hmin (M ⊓ g.ker) ⟨inferInstance, hf.subdirect G M g.ker hM hq⟩
    (inf_lt_left.mpr fun h => hg (h hxm))

private theorem simple_prime [Group.IsSolvable G] [IsSimpleGroup G] : (Nat.card G).Prime := by
  have : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance⟩⟩
  exact Group.is_simple_iff_prime_card.mp inferInstance

private theorem cycle_of_prime [Fact p.Prime] [Finite G] (hd : p ∣ Nat.card G) :
    ∃ y : Cycle p →* G, Injective y := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let e := mulEquivOfPrimeCardEq (cycle_card p) ((Nat.card_zpowers x).trans hx)
  exact ⟨(zpowers x).subtype.comp e.toMonoidHom, (zpowers x).subtype_injective.comp e.injective⟩

private theorem prime_quotient [Finite G] [IsNilpotent G] [Fact p.Prime] (hd : p ∣ Nat.card G) :
    ∃ f : G →* Cycle p, Surjective f := by
  obtain ⟨A, ha, hA⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hd
  let e := mulEquivOfPrimeCardEq (A.index_eq_card.symm.trans ha) (cycle_card p)
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' A),
    e.surjective.comp (QuotientGroup.mk'_surjective A)⟩

private theorem coprime_card [Finite G] [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hne : q ≠ p) (h : IsPGroup p G) : q.Coprime (Nat.card G) := by
  obtain ⟨k, he⟩ := h.exists_card_eq
  rw [he]
  exact ((Nat.coprime_primes hq.out hp.out).mpr hne).pow_right k

open scoped commutatorElement

private theorem commute_lift [Finite G] [Fact p.Prime] [Fact q.Prime]
    (hne : q ≠ p) {y x : G} (hy : y ^ q = 1) {A : Subgroup G} (hp : IsPGroup p A)
    (hxy : ⁅y, x⁆ ∈ A) (hc : Commute y ⁅y, x⁆) : Commute y x := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← orderOf_eq_one_iff, ← Nat.dvd_one, ← (coprime_card hne hp).gcd_eq_one]
  apply Nat.dvd_gcd _ (A.orderOf_dvd_natCard hxy)
  rw [orderOf_dvd_iff_pow_eq_one, hc.commutatorElement_pow_left, hy]
  simp

open RegularWreathProduct

private def wreathMap {D E Q : Type} [Group D] [Group E] [Group Q] (f : D →* E) :
    D ≀ᵣ Q →* E ≀ᵣ Q where
  toFun x := ⟨fun i => f (x.left i), x.right⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp

private theorem wreathMap_surj {D E Q : Type} [Group D] [Group E] [Group Q] {f : D →* E}
    (hf : Surjective f) : Surjective (wreathMap (Q := Q) f) := by
  rintro ⟨a, b⟩
  choose t ht using fun i => hf (a i)
  exact ⟨⟨t, b⟩, RegularWreathProduct.ext (funext ht) rfl⟩

private def scalarHom (s : ZMod q) : Cycle q →* Cycle q where
  toFun i := Multiplicative.ofAdd (s * i.toAdd)
  map_one' := by simp
  map_mul' a b := by simp [mul_add]

section Orbits

variable {A D Q : Type} [CommGroup A] [Group D] [Group Q] [Fintype Q]

private def orbitProd (α : Q →* MulAut A) (u : D →* A) (v : Q →* Q) : (Q → D) →* A where
  toFun f := ∏ i, α (v i) (u (f i))
  map_one' := by simp
  map_mul' f g := by simp [Finset.prod_mul_distrib]

private def orbitHom (α : Q →* MulAut A) (u : D →* A) (v : Q →* Q)
    (j : A →* G) (y : Q →* G) (hj : ∀ i a, j (α i a) = y i * j a * (y i)⁻¹) : D ≀ᵣ Q →* G where
  toFun x := j (orbitProd α u v x.left) * y (v x.right)
  map_one' := by simp
  map_mul' x z := by
    have shift : orbitProd α u v (fun i => z.left (x.right⁻¹ * i)) =
        α (v x.right) (orbitProd α u v z.left) := by
      simp only [orbitProd, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
      symm
      apply Fintype.prod_equiv (Equiv.mulLeft x.right)
      intro i
      simp [MulAut.mul_apply]
    rw [mul_left, mul_right, map_mul, shift, map_mul, hj, map_mul, map_mul]
    group

private theorem norm_coboundary (α : Q →* MulAut A) (z : Q) (a : A)
    (d : zpowers (α z a / a)) : (∏ i, α i (d : A)) = 1 := by
  obtain ⟨k, hk⟩ := d.2
  have h : (∏ i, α i (α z a)) = ∏ i, α i a := by
    apply Fintype.prod_equiv (Equiv.mulRight z)
    intro i
    simp [MulAut.mul_apply]
  rw [← hk]
  simp only [map_zpow, map_div]
  rw [Finset.prod_zpow, Finset.prod_div_distrib, h, div_self', one_zpow]

-- Shift the distinguished coordinate i to the identity. As the multiplier s runs over
-- the field, every other coordinate contributes a whole orbit product, hence contributes 1.
private theorem orbit_separates [Fact q.Prime] (α : Cycle q →* MulAut A) (u : D →* A)
    (hn : ∀ d, (∏ i, α i (u d)) = 1) (f : Cycle q → D)
    (hf : ∀ s : ZMod q, orbitProd α u (scalarHom s) f = 1) (i : Cycle q) : u (f i) ^ q = 1 := by
  have rel (s : ZMod q) : (∏ k, α (scalarHom s k) (u (f (i * k)))) = 1 := by
    have h := congrArg (α (scalarHom s i⁻¹)) (hf s)
    rw [map_one] at h
    refine Eq.trans ?_ h
    simp only [orbitProd, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft i)
    intro k
    rw [← MulAut.mul_apply, ← map_mul, ← map_mul]
    simp
  have hprod := congrArg (fun t : ZMod q → A => ∏ s, t s) (funext rel)
  rw [Finset.prod_comm, Finset.prod_const_one, Fintype.prod_eq_single (1 : Cycle q)] at hprod
  · simpa [ZMod.card] using hprod
  · intro k hk
    have hk' : k.toAdd ≠ 0 := fun h => hk (by simpa using congrArg Multiplicative.ofAdd h)
    let e : ZMod q ≃ Cycle q := (Equiv.mulRight₀ k.toAdd hk').trans Multiplicative.ofAdd
    exact (Fintype.prod_equiv e _ (fun j => α j (u (f (i * k)))) (fun _ => rfl)).trans (hn _)

end Orbits

private theorem wreath_of_action [Fact p.Prime] [Fact q.Prime] (hne : q ≠ p)
    (hf : IsHereditarySolubleFormation F) (hg : F G)
    {A : Type} [CommGroup A] [Finite A] (ha : IsPGroup p A)
    (α : Cycle q →* MulAut A) (j : A →* G) (hj : Injective j) (y : Cycle q →* G)
    (h : ∀ i a, j (α i a) = y i * j a * (y i)⁻¹) (z : Cycle q) (a : A) (hm : α z a ≠ a) :
    F (Cycle p ≀ᵣ Cycle q) := by
  let D := zpowers (α z a / a)
  have hd : D ≠ ⊥ := by
    intro hb
    exact hm (div_eq_one.mp (mem_bot.mp (hb ▸ (show α z a / a ∈ D from mem_zpowers _))))
  have hdp := (ha.to_subgroup D).card_eq_or_dvd.resolve_left (mt card_eq_one.mp hd)
  obtain ⟨f, hsur⟩ := prime_quotient hdp
  apply separate hf (wreathMap f) (wreathMap_surj hsur) ⟨G, inferInstance, hg⟩
  intro x hx
  have hright : F (Cycle q) := by
    have hinj : Injective y := by
      apply (MonoidHom.ker_eq_bot_iff y).mp
      have : IsSimpleGroup (Cycle q) := Group.is_simple_iff_prime_card.mpr
        ((cycle_card q).symm ▸ (Fact.out : q.Prime))
      apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal y.ker).resolve_right
      intro hb
      have hz : y z = 1 := MonoidHom.mem_ker.mp (hb.ge (mem_top _))
      exact hm (hj (by rw [h, hz, one_mul, inv_one, mul_one]))
    exact mem_emb hf hg y hinj
  by_cases hr : x.right = 1
  · suffices ∃ s : ZMod q, orbitHom α D.subtype (scalarHom s) j y h x ≠ 1 by
      obtain ⟨s, hs⟩ := this
      exact ⟨G, inferInstance, hg, _, hs⟩
    by_contra! hall
    have ho (s : ZMod q) : orbitProd α D.subtype (scalarHom s) x.left = 1 := by
      apply hj
      simpa [orbitHom, hr] using hall s
    apply hx
    apply RegularWreathProduct.ext _ hr
    funext i
    have hk := orbit_separates α D.subtype (norm_coboundary α z a) x.left ho i
    have ht : D.subtype (x.left i) = 1 := by
      rw [← orderOf_eq_one_iff, ← Nat.dvd_one, ← (coprime_card hne ha).gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hk) (_root_.orderOf_dvd_natCard _)
    exact (congrArg f (D.subtype_injective (ht.trans D.subtype.map_one.symm))).trans f.map_one
  · exact ⟨Cycle q, inferInstance, hright, rightHom, hr⟩

-- Work down the derived series until the action is visible on an abelian section.
private theorem wreath_of_moved [Finite G] [Group.IsSolvable G] [Fact p.Prime] [Fact q.Prime]
    (hne : q ≠ p) (hf : IsHereditarySolubleFormation F) (hg : F G) (y : Cycle q →* G)
    (z : Cycle q) (P : Subgroup G) (hP : P.Normal) (hp : IsPGroup p P)
    (hy : y z ∉ centralizer (P : Set G)) : F (Cycle p ≀ᵣ Cycle q) := by
  revert hP hp hy
  induction P using WellFoundedLT.induction with
  | ind P ih =>
    intro hP hp hy
    let M := ⁅P, P⁆
    have hm : M.Normal := commutator_normal P P
    rw [mem_centralizer_iff] at hy
    push Not at hy
    obtain ⟨x, hx, hne'⟩ := hy
    have ht : P ≠ ⊥ := by
      intro ht
      rw [ht, SetLike.mem_coe, mem_bot] at hx
      simp [hx] at hne'
    have hmp : IsPGroup p M := (hp.to_subgroup (M.subgroupOf P)).of_equiv
      (subgroupOfEquivOfLe P.commutator_le_self)
    by_cases hc : y z ∈ centralizer (M : Set G)
    · let f := QuotientGroup.mk' M
      let B := P.map f
      have hn : B.Normal := Subgroup.Normal.map inferInstance f (QuotientGroup.mk'_surjective M)
      have hb : ⁅B, B⁆ = ⊥ := by
        dsimp only [B]
        rw [← map_commutator, Subgroup.map_eq_bot_iff]
        exact (QuotientGroup.ker_mk' M).ge
      let : CommGroup B := { B.toGroup with
        mul_comm := fun a b => Subtype.ext (mem_centralizer_iff.mp
          (commutator_eq_bot_iff_le_centralizer.mp hb b.2) _ a.2) }
      let t := f.comp y
      let α : Cycle q →* MulAut B := MulAut.conjNormal.comp t
      let a : B := ⟨f x, mem_map_of_mem f hx⟩
      apply wreath_of_action hne hf (hf.quotient G M hg) (hp.map f) α B.subtype
        B.subtype_injective t (fun i b => MulAut.conjNormal_apply _ _) z a
      intro he
      have hcomm : Commute (f (y z)) (f x) := by
        have hval := congrArg B.subtype he
        change f (y z) * f x * (f (y z))⁻¹ = f x at hval
        exact mul_inv_eq_iff_eq_mul.mp hval
      have hm' : ⁅y z, x⁆ ∈ M := by
        rw [← QuotientGroup.ker_mk' M, MonoidHom.mem_ker, map_commutatorElement]
        exact commutatorElement_eq_one_iff_commute.mpr hcomm
      have hyq : y z ^ q = 1 := by
        have hz : z ^ q = 1 := by simpa only [cycle_card] using (pow_card_eq_one' (x := z))
        rw [← map_pow, hz, map_one]
      exact hne' (commute_lift hne hyq hmp hm' (mem_centralizer_iff.mp hc _ hm').symm).symm.eq
    · exact ih M (Group.IsSolvable.commutator_lt_of_ne_bot ht) hm hmp hc

private theorem wreaths_of_primary [Finite G] [Group.IsSolvable G] [Fact p.Prime]
    (hf : IsHereditarySolubleFormation F) (hg : F G) (h : PrimaryNormals p G) : Wreaths F p G := by
  intro q hq hne hdiv
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P, hn, hp, hcent⟩ := self_centralizing h
  obtain ⟨y, hy⟩ := cycle_of_prime hdiv
  have hm : ¬ y.range ≤ P := by
    intro hle
    have hd := card_dvd_of_le hle
    rw [← Nat.card_congr (MonoidHom.ofInjective hy).toEquiv, cycle_card] at hd
    exact hq.coprime_iff_not_dvd.mp (coprime_card hne hp) hd
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Set.not_subset.mp hm
  exact wreath_of_moved hne hf hg y z P hn hp (fun h => hz (hcent h))

-- Extend a map on the kernel to the whole group by recording it on translated cosets.
-- The normalized section makes the coordinate at 1 agree with the original map.
private theorem induced_char {D Q : Type} [Group D] [Group Q] (f : G →* Q) (hs : Surjective f)
    (χ : f.ker →* D) : ∃ g : G →* D ≀ᵣ Q, (∀ x, (g x).right = f x) ∧
      ∀ x : f.ker, (g x).left 1 = χ x := by
  choose t ht using hs
  let s (i : Q) := t i * (t 1)⁻¹
  have h (i : Q) : f (s i) = i := by simp [s, ht]
  let z (x : G) (i : Q) : f.ker := ⟨(s i)⁻¹ * x * s ((f x)⁻¹ * i), by
    simp [MonoidHom.mem_ker, h, mul_assoc]⟩
  let g : G →* D ≀ᵣ Q :=
    { toFun x := ⟨fun i => χ (z x i), f x⟩
      map_one' := by
        refine RegularWreathProduct.ext (funext fun i => ?_) f.map_one
        have hz : z 1 i = 1 := Subtype.ext (by simp [z])
        exact (congrArg χ hz).trans χ.map_one
      map_mul' x y := by
        refine RegularWreathProduct.ext (funext fun i => ?_) (f.map_mul _ _)
        have hz : z (x * y) i = z x i * z y ((f x)⁻¹ * i) := by
          apply Subtype.ext
          simp [z, mul_assoc]
        exact (congrArg χ hz).trans (χ.map_mul _ _) }
  refine ⟨g, fun _ => rfl, fun x => congrArg χ ?_⟩
  apply Subtype.ext
  simp [z, s, show f x = 1 from x.2]

private theorem nil_of_central_complement [Finite G] [Fact p.Prime]
    {K : Subgroup G} [K.Normal] (hp : IsPGroup p K) {y : G} (hs : K ⊔ zpowers y = ⊤)
    (hc : ∀ x ∈ K, Commute y x) : IsNilpotent G := by
  have hxy (x : G) : ∃ a ∈ K, ∃ b ∈ zpowers y, a * b = x :=
    mem_sup_of_normal_left.mp (hs.ge (mem_top x))
  have hy : zpowers y ≤ center G := by
    apply zpowers_le.mpr
    apply mem_center_iff.mpr
    intro x
    obtain ⟨a, ha, b, ⟨n, rfl⟩, rfl⟩ := hxy x
    exact ((hc a ha).mul_right ((Commute.refl y).zpow_right n)).symm.eq
  apply Group.of_quotient_center_nilpotent
  have := hp.isNilpotent
  apply Group.nilpotent_of_surjective ((QuotientGroup.mk' (center G)).domRestrict K)
  intro w
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center G) w
  obtain ⟨a, ha, b, hb, rfl⟩ := hxy x
  refine ⟨⟨a, ha⟩, ?_⟩
  change QuotientGroup.mk' (center G) a = QuotientGroup.mk' (center G) (a * b)
  rw [map_mul, show QuotientGroup.mk' (center G) b = 1 from
    (QuotientGroup.eq_one_iff _).mpr (hy hb), mul_one]

private theorem comm_in_proper [Finite G] [Fact p.Prime] [Fact q.Prime]
    (hne : q ≠ p) (hs : IsShmidtGroup G) {K : Subgroup G} [K.Normal] (hp : IsPGroup p K)
    {y : G} (hy : orderOf y = q) {L : Subgroup G} [L.Normal]
    (hl : L < K) : ∀ a ∈ L, Commute y a := by
  have hdis : Disjoint K (zpowers y) := disjoint_of_coprime_natCard (by
    rw [Nat.card_zpowers, hy]
    exact (coprime_card hne hp).symm)
  have hlt : L ⊔ zpowers y ≠ ⊤ := by
    intro he
    apply hl.ne
    refine le_antisymm hl.le fun k hk => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_left.mp (he.ge (mem_top k))
    have hb' := disjoint_def.mp hdis ((K.mul_mem_cancel_left (hl.le ha)).mp hk) hb
    rwa [hb', mul_one]
  have := hs.2.2 _ hlt
  intro a ha
  let u : ↥(L ⊔ zpowers y : Subgroup G) := ⟨y, mem_sup_right (mem_zpowers _)⟩
  let v : ↥(L ⊔ zpowers y : Subgroup G) := ⟨a, mem_sup_left ha⟩
  have hcop : (orderOf u).Coprime (orderOf v) := by
    rw [← Subgroup.orderOf_coe u, ← Subgroup.orderOf_coe v]
    change (orderOf y).Coprime (orderOf a)
    rw [hy]
    exact (coprime_card hne hp).coprime_dvd_right (K.orderOf_dvd_natCard (hl.le ha))
  exact congrArg Subtype.val (Group.IsNilpotent.commute_of_orderOf_coprime hcop).eq

private theorem reduce_pow [Fact p.Prime] {B : Type} [CommGroup B] [Finite B] [IsCyclic B]
    (f : B →* Cycle p) (hk : Nat.card f.ker = p) {x y : B} (h : x ^ p = y ^ p) :
    f x = f y := by
  have hl : zpowers (x / y) ≤ f.ker := by
    apply IsCyclic.subgroup_le_iff_card_dvd.mpr
    rw [hk, Nat.card_zpowers, orderOf_dvd_iff_pow_eq_one, div_pow, h, div_self']
  exact div_eq_one.mp ((map_div f x y).symm.trans (MonoidHom.mem_ker.mp (hl (mem_zpowers _))))

private theorem wreath_pow {B Q : Type} [Group B] [Group Q] {x : B ≀ᵣ Q} (hx : x.right = 1)
    (n : ℕ) : (x ^ n).left = x.left ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_left, hx, ih]
    funext i
    simp

private theorem reduce_commute [Fact p.Prime] {B Q : Type} [CommGroup B] [Finite B] [IsCyclic B]
    [Group Q] (f : B →* Cycle p) (hk : Nat.card f.ker = p) {x y : B ≀ᵣ Q} (hx : x.right = 1)
    (hc : Commute y (x ^ p)) : Commute (wreathMap f y) (wreathMap f x) := by
  have hx' : (x ^ p).right = 1 := by
    change rightHom (x ^ p) = 1
    rw [map_pow, rightHom_eq_right, hx, one_pow]
  apply RegularWreathProduct.ext
  · funext i
    have he := congrArg (fun a => a.left i) hc.eq
    simp only [mul_left, Pi.mul_apply, hx', inv_one, one_mul, wreath_pow hx, Pi.pow_apply] at he
    rw [mul_comm _ (y.left i), mul_left_cancel_iff] at he
    simp only [mul_left, Pi.mul_apply, wreathMap, MonoidHom.coe_mk, OneHom.coe_mk, hx,
      inv_one, one_mul, reduce_pow f hk he, mul_comm]
  · simp [wreathMap, hx]

-- In a Shmidt group mapping to C_{p²} wr C_q, reduction modulo p kills the p-kernel.
-- Otherwise its smaller kernel centralizes y and contains every p-th power from the
-- p-kernel. This forces all [y,a] into the smaller kernel, so y centralizes a as well.
private theorem reduction_on_kernel [Finite G] [Fact p.Prime] [Fact q.Prime]
    {B : Type} [CommGroup B] [Finite B] [IsCyclic B] (f : B →* Cycle p) (hk : Nat.card f.ker = p)
    (hne : q ≠ p) (hs : IsShmidtGroup G) (v : G →* B ≀ᵣ Cycle q)
    (hp : IsPGroup p (rightHom.comp v).ker) (hsur : Surjective (rightHom.comp v)) :
    (rightHom.comp v).ker ≤ ((wreathMap f).comp v).ker := by
  let π := rightHom.comp v
  let r := (wreathMap f).comp v
  have hd := card_dvd_of_surjective hsur
  rw [cycle_card] at hd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hd
  have hgen : π.ker ⊔ zpowers y = ⊤ := by
    apply IsComplement'.sup_eq_top
    apply isComplement'_of_coprime
    · have he := card_ker_mul_card_of_surjective hsur
      rw [cycle_card] at he
      rwa [Nat.card_zpowers, hy]
    · rw [Nat.card_zpowers, hy]
      exact (coprime_card hne hp).symm
  by_contra h
  have hl : r.ker < π.ker := lt_of_le_not_ge (fun x hx =>
    congrArg RegularWreathProduct.right (show r x = 1 from hx)) h
  have hc := comm_in_proper hne hs hp hy hl
  apply hs.2.1 (nil_of_central_complement hp hgen ?_)
  intro a ha
  have hm : a ^ p ∈ r.ker := by
    rw [MonoidHom.mem_ker, map_pow]
    have hra : (r a).right = 1 := ha
    apply RegularWreathProduct.ext
    · rw [wreath_pow hra]
      funext i
      simpa only [Pi.pow_apply, one_left, Pi.one_apply, cycle_card] using
        (pow_card_eq_one' (x := (r a).left i))
    · change rightHom (r a ^ p) = 1
      rw [map_pow, rightHom_eq_right, hra, one_pow]
  have hya : ⁅y, a⁆ ∈ r.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact reduce_commute f hk (show (v a).right = 1 from ha)
      (by simpa only [map_pow] using (hc _ hm).map v)
  exact commute_lift hne (orderOf_dvd_iff_pow_eq_one.mp hy.dvd) hp (hl.le hya) (hc _ hya)

private theorem minimal_subgroup [Finite G] (hf : IsHereditarySolubleFormation F) (hg : ¬ F G) :
    ∃ K : Subgroup G, IsMinimalNon F K := by
  have htop : ¬ F (⊤ : Subgroup G) := fun h => hg (hf.of_mulEquiv _ _ Subgroup.topEquiv h)
  obtain ⟨K, hk, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Subgroup G))
    {K | ¬ F K} ⟨⊤, htop⟩
  refine ⟨K, hk, ?_⟩
  intro L hl
  have hlt : L.map K.subtype < K := by
    have he : (⊤ : Subgroup K).map K.subtype = K := (Subgroup.map_top _).trans K.range_subtype
    exact lt_of_lt_of_eq (map_subtype_lt_map_subtype.mpr (lt_top_iff_ne_top.mpr hl)) he
  have hm : F (L.map K.subtype) := Classical.byContradiction fun h => hmin _ h hlt
  exact hf.of_mulEquiv _ _ (L.equivMapOfInjective K.subtype K.subtype_injective).symm hm

private theorem prime_group_mem [Fact p.Prime] [Finite G] [Group.IsSolvable G] [IsSimpleGroup G]
    (hf : IsHereditarySolubleFormation F) (hC : F (Cycle p)) (hp : IsPGroup p G) : F G := by
  have hprime := simple_prime (G := G)
  have he : Nat.card G = p :=
    ((Nat.prime_dvd_prime_iff_eq Fact.out hprime).mp
      (hp.card_eq_or_dvd.resolve_left hprime.ne_one)).symm
  exact hf.of_mulEquiv _ _ (mulEquivOfPrimeCardEq (cycle_card p) he) hC

private theorem onto_of_non_nil [Finite G] [Fact p.Prime] [Fact q.Prime]
    (hs : ¬ IsNilpotent G) (π : G →* Cycle q) (hp : IsPGroup p π.ker) : Surjective π := by
  have : IsSimpleGroup (Cycle q) := Group.is_simple_iff_prime_card.mpr
    (by rw [cycle_card]; exact Fact.out)
  apply MonoidHom.range_eq_top.mp
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal π.range).resolve_left
  intro h
  have he : π.ker = ⊤ := top_unique fun x _ => MonoidHom.mem_ker.mpr
    (mem_bot.mp (h.le ⟨x, rfl⟩))
  rw [he] at hp
  exact hs (Group.isNilpotent_top.mp hp.isNilpotent)

private def baseHom {B Q : Type} [Group B] [Group Q] (v : G →* B ≀ᵣ Q)
    (K : Subgroup G) (h : ∀ x ∈ K, (v x).right = 1) : K →* (Q → B) where
  toFun x := (v x).left
  map_one' := by simp
  map_mul' x y := by
    change (v (x.val * y.val)).left = _
    rw [map_mul, mul_left, h _ x.2]
    funext i
    simp

private theorem lift_kernel [Fact p.Prime] [Fact q.Prime]
    {B : Type} [Group B] (hb : Nat.card B = p ^ 2) (π : G →* Cycle q) (hp : IsPGroup p π.ker)
    (a : H →* G) (v : H →* B ≀ᵣ Cycle q) (h : ∀ x, (v x).right = π (a x))
    (hinj : ∀ x, a x = 1 → v x = 1 → x = 1) : IsPGroup p (rightHom.comp v).ker := by
  have ha : IsPGroup p a.ker := by
    have hc : IsPGroup p (Cycle q → B) := IsPGroup.of_card (n := 2 * Nat.card (Cycle q))
      (by rw [Nat.card_fun, hb, pow_mul])
    have hh (x : H) (hx : x ∈ a.ker) : (v x).right = 1 := by
      rw [h, MonoidHom.mem_ker.mp hx, map_one]
    apply hc.of_injective (baseHom v a.ker hh)
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply le_bot_iff.mp
    intro x hx
    exact Subtype.ext (hinj x x.2 (RegularWreathProduct.ext hx (hh _ x.2)))
  have he : (rightHom.comp v).ker = π.ker.comap a := by
    ext x
    change (v x).right = 1 ↔ π (a x) = 1
    rw [h]
  rw [he]
  exact hp.comap_of_ker_isPGroup a ha

private theorem lift_mem [Finite H] [Fact p.Prime] [Fact q.Prime]
    {B : Type} [CommGroup B] (f : B →* Cycle p) (hk : Nat.card f.ker = p)
    (hf : IsHereditarySolubleFormation F) (hw : F (Cycle p ≀ᵣ Cycle q))
    (a : H →* G) (v : H →* B ≀ᵣ Cycle q) (ha : F a.range)
    (hinj : ∀ x, a x = 1 → v x = 1 → x = 1) (hle : a.ker ≤ (rightHom.comp v).ker)
    (hs : Surjective (rightHom.comp v))
    (hred : (rightHom.comp v).ker ≤ ((wreathMap f).comp v).ker) : F H := by
  apply separate hf (MonoidHom.id H) (fun x => ⟨x, rfl⟩) ⟨_, _, ha⟩
  intro x hx
  by_cases hax : a x = 1
  · let ρ := rightHom.comp v
    have hker : x ∈ ρ.ker := hle hax
    have hbase : (v x).left ≠ 1 := fun he => hx (hinj x hax (RegularWreathProduct.ext he hker))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hbase
    let t := baseHom v ρ.ker (fun _ h => h)
    let φ : ρ.ker →* B := (Pi.evalMonoidHom _ i).comp t
    have hr (u : ρ.ker) : φ u ∈ f.ker :=
      congrArg (fun z : Cycle p ≀ᵣ Cycle q => z.left i)
        (show wreathMap f (v u) = 1 from hred u.2)
    let e := mulEquivOfPrimeCardEq hk (cycle_card p)
    let χ := e.toMonoidHom.comp (φ.codRestrict f.ker hr)
    obtain ⟨g, _, hχ⟩ := induced_char ρ hs χ
    refine ⟨_, _, hw, g, fun he => hi ?_⟩
    have h1 : χ ⟨x, hker⟩ = 1 := (hχ ⟨x, hker⟩).symm.trans
      (congrArg (fun z => z.left 1) he)
    exact congrArg Subtype.val (e.injective (h1.trans e.map_one.symm))
  · exact ⟨_, _, ha, a.rangeRestrict, fun he => hax (congrArg Subtype.val he)⟩

-- Pull g back along reduction modulo p. A minimal non-member of the pullback cannot
-- project onto G, since reduction kills its p-kernel. Its first projection therefore
-- belongs to F, and induced characters detect the kernel of that projection.
private theorem lift_contradiction [Finite G] [Fact p.Prime] [Fact q.Prime]
    (hf : IsHereditarySolubleFormation F) (hc : CriticalCondition F) (hm : IsMinimalNon F G)
    (hne : q ≠ p) (hC : F (Cycle p)) (hw : F (Cycle p ≀ᵣ Cycle q))
    (π : G →* Cycle q) (hp : IsPGroup p π.ker) (g : G →* Cycle p ≀ᵣ Cycle q)
    (hright : ∀ x, (g x).right = π x) (hmoved : ¬ π.ker ≤ g.ker) : False := by
  let B := Cycle (p ^ 2)
  have hb : Nat.card B = p ^ 2 := cycle_card _
  obtain ⟨f, hsur⟩ := prime_quotient (G := B) (p := p) (by
    rw [hb]
    exact dvd_pow_self _ (by decide))
  have hk : Nat.card f.ker = p := by
    have he := card_ker_mul_card_of_surjective hsur
    rw [cycle_card, hb] at he
    exact Nat.mul_right_cancel (Fact.out : p.Prime).pos (he.trans (sq p))
  let W := B ≀ᵣ Cycle q
  let E := (g.comp (MonoidHom.fst G W)).eqLocus ((wreathMap f).comp (MonoidHom.snd G W))
  let A := (MonoidHom.fst G W).domRestrict E
  have hs : Surjective A := by
    intro x
    obtain ⟨w, hw⟩ := wreathMap_surj hsur (g x)
    exact ⟨⟨(x, w), hw.symm⟩, rfl⟩
  obtain ⟨T, ht⟩ := minimal_subgroup hf (show ¬ F E from fun h => hm.1 (mem_image hf h A hs))
  let a := A.domRestrict T
  let v := ((MonoidHom.snd G W).domRestrict E).domRestrict T
  have hv (x : T) : g (a x) = wreathMap f (v x) := x.1.2
  have hr (x : T) : (v x).right = π (a x) :=
    (congrArg RegularWreathProduct.right (hv x).symm).trans (hright _)
  have hinj (x : T) (h1 : a x = 1) (h2 : v x = 1) : x = 1 :=
    Subtype.ext (Subtype.ext (Prod.ext h1 h2))
  let ρ := rightHom.comp v
  have htker : IsPGroup p ρ.ker := lift_kernel hb π hp a v hr hinj
  have hsol : Group.IsSolvable T := by
    have := htker.isNilpotent
    exact Group.isSolvable_of_ker_le_range ρ.ker.subtype ρ (by rw [range_subtype])
  have hns : ¬ IsSimpleGroup T := by
    intro h
    apply ht.1
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with hb | hb
    · have hq : F (Cycle q) := mem_image hf hw rightHom (fun x => ⟨inl x, rfl⟩)
      exact mem_emb hf hq ρ (ρ.ker_eq_bot_iff.mp hb)
    · rw [hb] at htker
      exact prime_group_mem hf hC (htker.of_equiv Subgroup.topEquiv)
  have hsh := hc T hsol hns ht
  have hρ := onto_of_non_nil hsh.2.1 ρ htker
  have hred := reduction_on_kernel f hk hne hsh v htker hρ
  have ha : a.range ≠ ⊤ := by
    intro he
    apply hmoved
    intro x hx
    obtain ⟨u, rfl⟩ := MonoidHom.range_eq_top.mp he x
    exact (hv u).trans (hred (show u ∈ ρ.ker from (hr u).trans hx))
  apply ht.1
  apply lift_mem f hk hf hw a v (hm.2 a.range ha) hinj _ hρ hred
  exact fun x hx => (hr x).trans ((congrArg π (MonoidHom.mem_ker.mp hx)).trans π.map_one)

private theorem boundary_elim [Finite G] [Group.IsSolvable G] [Fact p.Prime]
    (hf : IsHereditarySolubleFormation F) (hc : CriticalCondition F)
    (hb : IsMinimalNon F G) (hp : PrimaryNormals p G) (hC : F (Cycle p)) (hw : Wreaths F p G) :
    False := by
  have hns : ¬ IsSimpleGroup G := by
    intro h
    have hcomm : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance⟩⟩
    have hn : IsNilpotent G := inferInstance
    exact hb.1 (prime_group_mem hf hC ((hp ⊤ (Group.isNilpotent_top.mpr hn)).of_equiv
      Subgroup.topEquiv))
  have hs := hc G inferInstance hns hb
  have : Nontrivial G := by
    by_contra! h
    exact hs.2.1 inferInstance
  have hd : Nat.card (G ⧸ commutator G) ≠ 1 := by
    rw [← index_eq_card, Ne, index_eq_one]
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd hd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, ht⟩ := prime_quotient hdiv
  let π := t.comp (QuotientGroup.mk' (commutator G))
  have hsur : Surjective π := ht.comp (QuotientGroup.mk'_surjective _)
  have he := card_ker_mul_card_of_surjective hsur
  rw [cycle_card] at he
  have hk : π.ker ≠ ⊤ := by
    intro hh
    rw [hh, card_top] at he
    exact hq.ne_one (Nat.eq_of_mul_eq_mul_left Nat.card_pos (he.trans (mul_one _).symm))
  have hP := hp π.ker (hs.2.2 _ hk)
  have hne : q ≠ p := by
    intro heq
    obtain ⟨k, hk'⟩ := hP.exists_card_eq
    have hg : IsPGroup p G := IsPGroup.of_card (n := k + 1) (by rw [← he, hk', heq, pow_succ])
    exact hs.2.1 hg.isNilpotent
  have hn : π.ker ≠ ⊥ := by
    intro h
    apply hs.2.1
    have hg : IsPGroup q G := IsPGroup.of_card (n := 1) (by
      rw [← he, card_eq_one.mpr h, one_mul, pow_one])
    exact hg.isNilpotent
  have hnil := hP.isNilpotent
  obtain ⟨χ, hχ⟩ := prime_quotient (hP.card_eq_or_dvd.resolve_left (mt card_eq_one.mp hn))
  obtain ⟨g, hr, hg⟩ := induced_char π hsur χ
  have hwq := hw q hq hne (he ▸ dvd_mul_left _ _)
  apply lift_contradiction hf hc hb hne hC hwq π hP g hr
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : Cycle p)
  obtain ⟨u, rfl⟩ := hχ x
  apply hx
  rw [← hg, show g u = 1 from h u.2, one_left, Pi.one_apply]

-- The hypotheses descend to subgroups and quotients. In a smallest counterexample,
-- subdirect closure then forces all normal nilpotent subgroups to be p-groups.
private theorem mem_extension [Finite G] [Group.IsSolvable G] [Fact p.Prime]
    (hf : IsHereditarySolubleFormation F) (hc : CriticalCondition F)
    (hC : F (Cycle p)) (hw : Wreaths F p G) (N : Subgroup G) [N.Normal]
    (hn : IsPGroup p N) (hx : F (G ⧸ N)) : F G := by
  induction he : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_contra hout
    have sub : ∀ K : Subgroup G, K ≠ ⊤ → F K := by
      intro K hk
      have hlt : Nat.card K < n := by
        rw [← he, ← card_top (G := G)]
        exact card_lt_of_lt (lt_top_iff_ne_top.mpr hk)
      let f := (QuotientGroup.mk' N).domRestrict K
      have hp : IsPGroup p f.ker := by
        have heq : f.ker = N.comap K.subtype := by
          change ((QuotientGroup.mk' N).domRestrict K).ker = _
          rw [MonoidHom.ker_domRestrict, QuotientGroup.ker_mk']
          rfl
        rw [heq]
        exact hn.comap_of_ker_isPGroup K.subtype
          (IsPGroup.ker_isPGroup_of_injective K.subtype_injective)
      have hm := hf.of_mulEquiv _ _ (QuotientGroup.quotientKerEquivRange f).symm
        (hf.subgroup _ f.range hx)
      exact ih _ hlt (G := K) (fun q hq hne hd => hw q hq hne (hd.trans K.card_subgroup_dvd_card))
        f.ker hp hm rfl
    have quot : ∀ (M : Subgroup G) [M.Normal], M ≠ ⊥ → F (G ⧸ M) := by
      intro M hM hm
      let f := QuotientGroup.mk' M
      have hsur := QuotientGroup.mk'_surjective M
      have : (N.map f).Normal := Subgroup.Normal.map inferInstance f hsur
      let g := (QuotientGroup.mk' (N.map f)).comp f
      have hh : F ((G ⧸ M) ⧸ N.map f) := by
        refine mem_factor hf g ((QuotientGroup.mk'_surjective _).comp hsur) N ?_ hx
        intro x hx'
        exact (QuotientGroup.eq_one_iff _).mpr (mem_map_of_mem f hx')
      exact ih _ (he ▸ quotient_smaller M hm) (G := G ⧸ M)
        (fun q hq hne hd => hw q hq hne (hd.trans (card_dvd_of_surjective hsur)))
        (N.map f) (hn.map f) hh rfl
    exact boundary_elim hf hc ⟨hout, sub⟩ (no_other_normal hf hout quot N hn hx) hC hw

-- A nontrivial Sylow subgroup N of Φ(G) is normal. The quotient G/N supplies the
-- cyclic group and all the wreath products needed for the extension step.
private theorem saturation_step [Finite G] [Group.IsSolvable G]
    (hf : IsHereditarySolubleFormation F) (hc : CriticalCondition F)
    (hg : F (G ⧸ frattini G)) (hproper : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → F (G ⧸ N)) :
    F G := by
  by_contra hout
  have hphi : frattini G ≠ ⊥ := by
    intro he
    exact hout (mem_factor hf (MonoidHom.id G) (fun x => ⟨x, rfl⟩) _ (he.le.trans bot_le) hg)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt card_eq_one.mp hphi)
  have : Fact p.Prime := ⟨hp⟩
  let S : Sylow p (frattini G) := default
  let N : Subgroup G := S.map (frattini G).subtype
  have hn : N.Normal := normalizer_eq_top_iff.mp (frattini_nongenerating S.normalizer_sup_eq_top)
  have hn₀ : N ≠ ⊥ := fun h => S.ne_bot_of_dvd_card hd
    (map_subtype_inj.mp (by rw [Subgroup.map_bot]; exact h))
  have hnp : IsPGroup p N := S.isPGroup.map _
  have hfq := hproper N hn₀
  have hx := quotient_primary (no_other_normal hf hout hproper N hnp hfq) N (map_subtype_le _)
  have htop : N ≠ ⊤ := by
    intro h
    have h' : (⊥ : Subgroup G) = ⊤ := frattini_nongenerating
      (top_unique (h.ge.trans ((map_subtype_le _).trans le_sup_right)))
    exact hn₀ (h.trans h'.symm)
  obtain ⟨P, _, hP, hcent⟩ := self_centralizing hx
  have hP₀ : P ≠ ⊥ := by
    intro h
    have heq : (⊤ : Subgroup (G ⧸ N)) = ⊥ := by
      rw [h] at hcent
      apply le_bot_iff.mp
      apply le_trans _ hcent
      exact fun x _ => mem_centralizer_iff.mpr (by simp)
    have he : Nat.card (G ⧸ N) = 1 := card_top.symm.trans (card_eq_one.mpr heq)
    exact htop (index_eq_one.mp (N.index_eq_card.trans he))
  have hdiv := (hP.card_eq_or_dvd.resolve_left (mt card_eq_one.mp hP₀)).trans
    P.card_subgroup_dvd_card
  refine hout (mem_extension hf hc (prime_mem hf hfq hdiv) ?_ N hnp hfq)
  intro q hq hne hqG
  apply wreaths_of_primary hf hfq hx q hq hne
  rw [← N.card_mul_index, N.index_eq_card] at hqG
  apply (hq.dvd_mul.mp hqG).resolve_left
  obtain ⟨k, hk⟩ := hnp.exists_card_eq
  rw [hk]
  exact (hq.coprime_iff_not_dvd.mp (((Nat.coprime_primes hq hp).mpr hne).pow_right k))

end

/--
**Skiba's theorem.** Write $\Phi(G)$ for the Frattini subgroup of $G$. For a finite soluble
$G$, the implication
$$
G/\Phi(G)\in\mathfrak F\quad\Longrightarrow\quad G\in\mathfrak F
$$
holds under the following assumptions on $\mathfrak F$.

* The members of $\mathfrak F$ are finite soluble groups. Isomorphic copies, subgroups and
  quotients of members are again members. For every finite group $X$ and normal subgroups
  $M,N$ of $X$, membership of both $X/M$ and $X/N$ implies membership of $X/(M\cap N)$.
* Consider a finite soluble $H$ outside $\mathfrak F$ with $K\in\mathfrak F$ for all $K<H$.
  Unless $H$ is simple, nilpotence holds for every $K<H$ but fails for $H$ itself. In other
  words, each such non-simple $H$ is a Shmidt group.

This implication expresses saturation. The assumptions also put the trivial group in
$\mathfrak F$, so the Gaschütz–Lubeseder theorem identifies saturation with locality here.

Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 11.91 (V. N. Semenchuk) (not read; unverified);
resolution: A. N. Skiba, Dokl. Akad. Nauk Belorus. SSR 34, no. 11 (1990), 982-985 (Russian).
Skiba's result gives a positive answer to Kourovka Archive, Problem 11.91 (not read; unverified).
-/
public theorem hereditaryFormationLocalOfShmidt_holds : hereditaryFormationLocalOfShmidt := by
  intro F hf hc G _ _ hs hg
  induction he : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    apply saturation_step hf hc hg
    intro M hM hm
    apply ih (Nat.card (G ⧸ M)) (he ▸ quotient_smaller M hm) _ inferInstance _ rfl
    let f := (QuotientGroup.mk' (frattini (G ⧸ M))).comp (QuotientGroup.mk' M)
    refine mem_factor hf f ((QuotientGroup.mk'_surjective _).comp
      (QuotientGroup.mk'_surjective _)) (frattini G) ?_ hg
    exact fun x hx => (QuotientGroup.eq_one_iff _).mpr
      (frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective M) hx)

end MathlibExt.GroupTheory.HereditaryFormationShmidtLocalKourovka11Problem91Wanted
